import OMAStatements.S_mo_98704
import Mathlib

open Matrix OMA.S_mo_98704
open scoped Kronecker

theorem OMA.solution : type_of% @OMA.S_mo_98704.main := by
  refine ⟨!![1, 0; 0, Complex.I], ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  · intro h
    have := congrFun (congrFun h (0, 1)) (0, 1)
    simp [averaged, Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two] at this
