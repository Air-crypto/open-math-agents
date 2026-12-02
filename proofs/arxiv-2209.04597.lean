import OMAStatements.S_arxiv_2209_04597
import Mathlib

namespace AC2209

open Finset

lemma block_sum (a q : ℕ) (ha : 0 < a) (G : ℕ → ℤ) :
    ∑ j ∈ range (a * q), (if a ∣ j then (a : ℤ) * G j else 0)
      = ∑ i ∈ range q, (a : ℤ) * G (a * i) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    rw [Finset.sum_eq_single 0]
    · simp
    · intro x hx hx0
      have hxa : x < a := Finset.mem_range.mp hx
      have : ¬ a ∣ a * q + x := by
        rw [Nat.dvd_add_right (dvd_mul_right a q)]
        exact fun h => hx0 (Nat.eq_zero_of_dvd_of_lt h hxa)
      simp [this]
    · intro h
      exact absurd (Finset.mem_range.mpr ha) h

lemma key (C : Finset ℕ) (hpos : ∀ c ∈ C, 0 < c) (hcop : (C : Set ℕ).Pairwise Nat.Coprime) :
    ∀ d : ℕ, 0 < d → (∀ c ∈ C, c ∣ d) →
      ∑ j ∈ range d, ∏ c ∈ C, (if c ∣ j then (c : ℤ) - 1 else -1)
        = if C = ∅ then (d : ℤ) else 0 := by
  induction C using Finset.induction_on with
  | empty => intro d _ _; simp
  | insert a s has ih =>
    intro d hd hdiv
    have hpos' : ∀ c ∈ s, 0 < c := fun c hc => hpos c (Finset.mem_insert_of_mem hc)
    have hcop' : (s : Set ℕ).Pairwise Nat.Coprime :=
      hcop.mono (by intro x hx; simp [hx])
    have ha : 0 < a := hpos a (Finset.mem_insert_self a s)
    have hca : ∀ c ∈ s, Nat.Coprime c a := by
      intro c hc
      have hne : c ≠ a := fun h => has (h ▸ hc)
      exact hcop (by simp [hc]) (by simp) hne
    obtain ⟨q, rfl⟩ := hdiv a (Finset.mem_insert_self a s)
    have hq : 0 < q := Nat.pos_of_mul_pos_left hd
    have hsq : ∀ c ∈ s, c ∣ q := by
      intro c hc
      exact (Nat.Coprime.dvd_mul_left (hca c hc)).mp (hdiv c (Finset.mem_insert_of_mem hc))
    set G : ℕ → ℤ := fun j => ∏ c ∈ s, (if c ∣ j then (c : ℤ) - 1 else -1) with hG
    have hGa : ∀ i, G (a * i) = G i := by
      intro i
      simp only [hG]
      apply Finset.prod_congr rfl
      intro c hc
      simp only [Nat.Coprime.dvd_mul_left (hca c hc)]
    have expand : ∀ j, ∏ c ∈ insert a s, (if c ∣ j then (c : ℤ) - 1 else -1)
        = (if a ∣ j then (a : ℤ) * G j else 0) - G j := by
      intro j
      rw [Finset.prod_insert has]
      split_ifs <;> simp [hG] <;> ring
    simp_rw [expand]
    rw [Finset.sum_sub_distrib, block_sum a q ha G]
    simp_rw [hGa]
    rw [← Finset.mul_sum, ih hpos' hcop' q hq hsq]
    have hne : insert a s ≠ ∅ := Finset.insert_ne_empty a s
    rw [if_neg hne]
    by_cases hs : s = ∅
    · subst hs
      simp [hG]
    · have h2 := ih hpos' hcop' (a * q) hd (fun c hc => dvd_mul_of_dvd_right (hsq c hc) a)
      rw [if_neg hs] at h2 ⊢
      simp only [hG] at h2 ⊢
      rw [h2]; simp

end AC2209

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_04597.main := by
  intro C d hne hpos hcop hd hdiv
  rw [AC2209.key C hpos hcop d hd hdiv, if_neg hne.ne_empty]
