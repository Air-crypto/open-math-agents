import OMAStatements.S_mo_510446
import Mathlib

open OMA.S_mo_510446 in
theorem OMA.solution : type_of% @OMA.S_mo_510446.main := by
  intro U hU
  have h := Matrix.mem_unitaryGroup_iff.mp hU
  have e : ∀ i j : Fin 3, U i 0 * (starRingEnd ℂ) (U j 0) + U i 1 * (starRingEnd ℂ) (U j 1) +
      U i 2 * (starRingEnd ℂ) (U j 2) = (1 : Matrix (Fin 3) (Fin 3) ℂ) i j := by
    intro i j
    have := congrFun (congrFun h i) j
    simpa [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply] using this
  have e00 := e 0 0
  have e01 := e 0 1
  have e10 := e 1 0
  have e11 := e 1 1
  simp at e00 e01 e10 e11
  by_cases hr : U 0 2 = 0 ∧ U 1 2 = 0
  · refine ⟨![1, 0], by simp [funext_iff], ?_⟩
    funext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, OMA.S_mo_510446.trunc, Matrix.mul_apply,
        Matrix.conjTranspose_apply]
      linear_combination e00 - ((starRingEnd ℂ) (U 0 2)) * hr.1
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, OMA.S_mo_510446.trunc, Matrix.mul_apply,
        Matrix.conjTranspose_apply]
      linear_combination e10 - ((starRingEnd ℂ) (U 0 2)) * hr.2
  · refine ⟨![(starRingEnd ℂ) (U 1 2), -(starRingEnd ℂ) (U 0 2)], ?_, ?_⟩
    · intro h0
      apply hr
      have h1 := congrFun h0 0
      have h2 := congrFun h0 1
      simp at h1 h2
      exact ⟨h2, h1⟩
    · funext i
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, OMA.S_mo_510446.trunc, Matrix.mul_apply,
          Matrix.conjTranspose_apply]
        linear_combination ((starRingEnd ℂ) (U 1 2)) * e00 - ((starRingEnd ℂ) (U 0 2)) * e01
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, OMA.S_mo_510446.trunc, Matrix.mul_apply,
          Matrix.conjTranspose_apply]
        linear_combination ((starRingEnd ℂ) (U 1 2)) * e10 - ((starRingEnd ℂ) (U 0 2)) * e11
