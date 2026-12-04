import OMAStatements.S_mo_345135
import Mathlib

open OMA.S_mo_345135

theorem OMA.solution : type_of% @OMA.S_mo_345135.main := by
  refine ⟨?_, ?_⟩
  · rintro ⟨k1, k2, k3⟩ hk
    simp only [S, Set.mem_setOf_eq] at hk
    exact ⟨k1 % 2, k1 / 2, k2 / 2, by simp only [Prod.mk.injEq]; omega⟩
  · rintro ⟨k1, k2, k3⟩ hk
    simp only [S, Set.mem_setOf_eq] at hk
    constructor
    · rintro ⟨hne, hirr⟩
      have hne' : ¬ (k1 = 0 ∧ k2 = 0 ∧ k3 = 0) := by
        intro h; apply hne; obtain ⟨h1, h2, h3⟩ := h; subst h1 h2 h3; rfl
      by_cases c1 : 2 ≤ k1
      · have := hirr (2, 0, 1) (by simp [S]) (k1 - 2, k2, k3 - 1) (by simp [S]; omega)
          (by ext <;> simp <;> omega)
        simp [Prod.ext_iff] at this
        simp [Prod.ext_iff]; omega
      by_cases c2 : 2 ≤ k2
      · have := hirr (0, 2, 1) (by simp [S]) (k1, k2 - 2, k3 - 1) (by simp [S]; omega)
          (by ext <;> simp <;> omega)
        simp [Prod.ext_iff] at this
        simp [Prod.ext_iff]; omega
      by_cases c3 : 1 ≤ k1 ∧ 1 ≤ k2
      · have := hirr (1, 1, 1) (by simp [S]) (k1 - 1, k2 - 1, k3 - 1) (by simp [S]; omega)
          (by ext <;> simp <;> omega)
        simp [Prod.ext_iff] at this
        simp [Prod.ext_iff]; omega
      · simp [Prod.ext_iff]; omega
    · intro hm
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hm
      refine ⟨by rcases hm with h | h | h <;> simp [Prod.ext_iff, h], ?_⟩
      rintro ⟨x1, x2, x3⟩ hx ⟨y1, y2, y3⟩ hy hxy
      simp only [S, Set.mem_setOf_eq] at hx hy
      simp only [Prod.mk_add_mk, Prod.mk.injEq] at hxy
      simp [Prod.ext_iff]
      omega
