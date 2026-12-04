import OMAStatements.S_mo_341331
import Mathlib

open Polynomial OMA.S_mo_341331

theorem OMA.solution : type_of% @OMA.S_mo_341331.main := by
  refine ⟨?_, ?_⟩
  · intro p hp n
    classical
    let F : Finset ℕ := p.roots.toFinset.biUnion (fun x => {⌊x⌋₊, ⌈x⌉₊ - 1})
    have hsub : hits p n ⊆ (F : Set ℕ) := by
      rintro k ⟨hk1, hkn, x, ⟨hx1, hx2⟩, hx⟩
      simp only [F, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Multiset.mem_toFinset]
      refine ⟨x, (mem_roots hp).mpr hx, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases lt_or_eq_of_le hx2 with h | h
      · left
        symm
        rw [Nat.floor_eq_iff (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])]
        exact ⟨hx1, h⟩
      · right
        have : ⌈x⌉₊ = k + 1 := by
          rw [h]
          exact_mod_cast Nat.ceil_natCast (k + 1)
        omega
    have hcard : F.card ≤ 2 * p.natDegree := by
      calc F.card ≤ ∑ x ∈ p.roots.toFinset, ({⌊x⌋₊, ⌈x⌉₊ - 1} : Finset ℕ).card := Finset.card_biUnion_le
        _ ≤ ∑ x ∈ p.roots.toFinset, 2 := Finset.sum_le_sum fun x _ => Finset.card_le_two
        _ = 2 * p.roots.toFinset.card := by simp [mul_comm]
        _ ≤ 2 * p.natDegree :=
          Nat.mul_le_mul_left 2 ((Multiset.toFinset_card_le _).trans (card_roots' p))
    calc (hits p n).ncard ≤ (F : Set ℕ).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet F)
      _ = F.card := Set.ncard_coe_finset F
      _ ≤ _ := hcard
  · intro h
    have := h (X - C 2) (X_sub_C_ne_zero 2) 3
    have hs : hits (X - C 2 : ℝ[X]) 3 = {1, 2} := by
      ext k
      simp only [hits, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, eval_sub, eval_X, eval_C]
      constructor
      · rintro ⟨h1, h3, x, ⟨hx1, hx2⟩, hx⟩
        have : x = 2 := by linarith
        subst this
        have a : (k:ℝ) ≤ 2 := hx1
        have b : (2:ℝ) ≤ k + 1 := hx2
        have a' : k ≤ 2 := by exact_mod_cast a
        have b' : 1 ≤ k := by
          have : (1:ℝ) ≤ k := by linarith
          exact_mod_cast this
        omega
      · rintro (rfl | rfl)
        · exact ⟨le_rfl, by norm_num, 2, ⟨by norm_num, by norm_num⟩, by norm_num⟩
        · exact ⟨by norm_num, by norm_num, 2, ⟨by norm_num, by norm_num⟩, by norm_num⟩
    rw [hs] at this
    simp [Set.ncard_pair, natDegree_X_sub_C] at this
