import OMAStatements.S_mo_260424
import Mathlib

open Matrix ComplexOrder in
theorem OMA.solution : type_of% @OMA.S_mo_260424.main := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; simp
  let C : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 0]
  refine ⟨!![((Real.sqrt 2 : ℝ) : ℂ), ((Real.sqrt 2 : ℝ) : ℂ); 0, 0], !![1, 1; 1, 1], ?_, ?_, 0, ?_⟩
  · have h : (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℂ) = Cᴴ * C := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [C, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h]; exact Matrix.posSemidef_conjTranspose_mul_self C
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hs] <;> norm_num
  · simp
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [show (1:ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simpa [abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2))] using this
