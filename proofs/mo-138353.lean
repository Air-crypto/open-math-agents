import OMAStatements.S_mo_138353
import Mathlib

namespace HU13
open OMA.S_mo_138353

variable {D n : ℕ} (M : Fin n → Matrix (Fin D) (Fin D) ℂ)

lemma mono (a b : ℕ) (h : a ≤ b) : span_upto M a ≤ span_upto M b := by
  apply Submodule.span_mono
  rintro P ⟨l, h1, h2, rfl⟩
  exact ⟨l, h1, h2.trans h, rfl⟩

lemma mem_gen (l : List (Fin n)) (h1 : 1 ≤ l.length) (h2 : l.length ≤ N) :
    (l.map M).prod ∈ span_upto M N :=
  Submodule.subset_span ⟨l, h1, h2, rfl⟩

lemma recur (k : ℕ) : span_upto M (k + 1) =
    span_upto M 1 ⊔ ⨆ i, (span_upto M k).map (LinearMap.mulLeft ℂ (M i)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro P ⟨l, h1, h2, rfl⟩
    cases l with
    | nil => simp at h1
    | cons a l' =>
      by_cases hne : l' = []
      · subst hne
        exact Submodule.mem_sup_left (mem_gen M [a] (by simp) (by simp))
      · have hl : 1 ≤ l'.length := List.length_pos_iff.mpr hne
        have hl2 : l'.length ≤ k := by simp at h2; omega
        have := mem_gen M l' hl hl2
        refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem a ?_)
        exact ⟨_, this, by simp⟩
  · apply sup_le
    · exact mono M 1 (k + 1) (by omega)
    · apply iSup_le
      intro i
      rw [Submodule.map_le_iff_le_comap]
      apply Submodule.span_le.mpr
      rintro P ⟨l, h1, h2, rfl⟩
      show (M i) * (l.map M).prod ∈ span_upto M (k + 1)
      have := mem_gen (N := k + 1) M (i :: l) (by simp) (by simp; omega)
      simpa using this

lemma stab (k : ℕ) (h : span_upto M k = span_upto M (k + 1)) :
    span_upto M (k + 1) = span_upto M (k + 1 + 1) := by
  calc span_upto M (k + 1) = span_upto M 1 ⊔ ⨆ i, (span_upto M k).map (LinearMap.mulLeft ℂ (M i)) :=
        recur M k
    _ = span_upto M 1 ⊔ ⨆ i, (span_upto M (k + 1)).map (LinearMap.mulLeft ℂ (M i)) := by rw [← h]
    _ = span_upto M (k + 1 + 1) := (recur M (k + 1)).symm

lemma stab_all (k : ℕ) (h : span_upto M k = span_upto M (k + 1)) :
    ∀ m, k ≤ m → span_upto M m = span_upto M (m + 1) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m hm ih => exact stab M m ih

lemma stab_eq (k : ℕ) (h : span_upto M k = span_upto M (k + 1)) :
    ∀ m, k ≤ m → span_upto M m = span_upto M k := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [← stab_all M k h m hm, ih]

end HU13

open HU13 OMA.S_mo_138353 in
theorem OMA.solution : type_of% @OMA.S_mo_138353.main := by
  intro D n M l hl
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · have : (l.map M).prod = 0 := Subsingleton.elim _ _
    rw [this]; exact Submodule.zero_mem _
  set N := D ^ 2 with hN
  have hN1 : 1 ≤ N := Nat.one_le_pow _ _ hD
  by_cases hlen : l.length ≤ N
  · exact mem_gen M l hl hlen
  -- find stabilisation index
  have hex : ∃ i, 1 ≤ i ∧ i ≤ N ∧ span_upto M i = span_upto M (i + 1) := by
    by_contra hcon
    simp only [not_exists, not_and] at hcon
    have hlt : ∀ i, 1 ≤ i → i ≤ N → span_upto M i < span_upto M (i + 1) := fun i h1 h2 =>
      lt_of_le_of_ne (mono M i (i + 1) (by omega)) (hcon i h1 h2)
    have base : 1 ≤ Module.finrank ℂ (span_upto M 1) := by
      by_contra hb
      have h0 : Module.finrank ℂ (span_upto M 1) = 0 := by omega
      have hbot : span_upto M 1 = ⊥ := by
        rw [← Submodule.finrank_eq_zero]; exact h0
      have : span_upto M 1 = span_upto M 2 := by
        rw [hbot]
        have hr := recur M 1
        rw [hbot] at hr
        simp at hr
        simpa using hr.symm
      exact (hcon 1 le_rfl hN1) this
    have key : ∀ j, 1 ≤ j → j ≤ N + 1 → j ≤ Module.finrank ℂ (span_upto M j) := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => intro _; exact base
      | succ j hj ih =>
        intro hj2
        have := ih (by omega)
        have := Submodule.finrank_lt_finrank_of_lt (hlt j hj (by omega))
        omega
    have := key (N + 1) (by omega) le_rfl
    have h2 : Module.finrank ℂ (span_upto M (N + 1)) ≤ Module.finrank ℂ (Matrix (Fin D) (Fin D) ℂ) :=
      Submodule.finrank_le _
    rw [Module.finrank_matrix] at h2
    simp at h2
    nlinarith
  obtain ⟨i, hi1, hiN, hieq⟩ := hex
  have hle : span_upto M l.length ≤ span_upto M N := by
    rw [stab_eq M i hieq l.length (by omega)]
    exact mono M i N hiN
  exact hle (mem_gen M l hl le_rfl)
