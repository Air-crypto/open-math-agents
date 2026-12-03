import OMAStatements.S_mo_457634
import Mathlib

open OMA.S_mo_457634

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_457634.main) := by
  intro h
  let x : Fin 8 → ℝ := Pi.single 0 (-2)
  have hx : x ∈ E8 := by
    refine ⟨Or.inl fun i => ?_, -1, ?_⟩
    · by_cases hi : i = 0
      · subst hi; exact ⟨-2, by simp [x]⟩
      · exact ⟨0, by simp [x, hi]⟩
    · simp [x]
  have hn : ∑ i, x i ^ 2 ≤ 10 := by simp [x, Pi.single_apply, Finset.sum_ite_eq']; norm_num
  have := h x hx hn
  have hc : (Finset.univ.filter (fun i => x i < 0)) = {0} := by
    ext i
    by_cases hi : i = 0
    · subst hi; simp [x]
    · simp [x, hi]
  rw [hc] at this
  simp at this
