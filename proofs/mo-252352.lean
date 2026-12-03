import OMAStatements.S_mo_252352
import Mathlib

open Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_252352.main) := by
  intro h
  have hp : (X ^ 2 - 1 : ℝ[X]) = (X - C 1) * (X - C (-1)) := by
    simp only [map_one, map_neg]; ring
  have hdeg : (X ^ 2 - 1 : ℝ[X]).natDegree = 2 * 1 := by
    have := natDegree_X_pow_sub_C (n := 2) (r := (1 : ℝ))
    simpa using this
  have hcomp : (X ^ 2 - 1 : ℝ[X]).comp (-X) = X ^ 2 - 1 := by simp
  have hroots : (X ^ 2 - 1 : ℝ[X]).roots.card = (X ^ 2 - 1 : ℝ[X]).natDegree := by
    rw [hdeg, hp, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
      Multiset.card_add, roots_X_sub_C, roots_X_sub_C]
    simp
  obtain ⟨q, _, _, hq⟩ := h 1 (X ^ 2 - 1) one_pos hdeg hcomp hroots
  have := congrArg (fun r : ℝ[X] => r.eval 0) hq
  simp [eval_comp] at this
  nlinarith [sq_nonneg (q.eval 0)]
