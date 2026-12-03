import OMAStatements.S_mo_376639
import Mathlib

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
open Polynomial in
lemma HU15_char : OMA.S_mo_376639.cartanE6.charpoly =
    (X - 1) * (X - 3) * (X ^ 4 - 8 * X ^ 3 + 20 * X ^ 2 - 16 * X + 1) := by
  unfold Matrix.charpoly Matrix.charmatrix OMA.S_mo_376639.cartanE6
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.succAbove]
  ring

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_376639.main := by
  refine ⟨HU15_char, ?_⟩
  rw [Matrix.charpoly_map, HU15_char]
  have hs3 : (0:ℝ) ≤ √3 := Real.sqrt_nonneg _
  have hs3sq : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs3lt : √3 ≤ 2 := by nlinarith
  have hA : √(2 + √3) * √(2 + √3) = 2 + √3 := Real.mul_self_sqrt (by linarith)
  have hB : √(2 - √3) * √(2 - √3) = 2 - √3 := Real.mul_self_sqrt (by linarith)
  have e1 : (C (√(2 + √3)) : ℝ[X]) * C (√(2 + √3)) = 2 + C (√3) := by
    rw [← C_mul, hA, C_add, map_ofNat C 2]
  have e2 : (C (√(2 - √3)) : ℝ[X]) * C (√(2 - √3)) = 2 - C (√3) := by
    rw [← C_mul, hB, C_sub, map_ofNat C 2]
  have e3 : (C (√3) : ℝ[X]) * C (√3) = 3 := by
    rw [← C_mul, hs3sq]; exact map_ofNat C 3
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_ofNat, Polynomial.map_X, Polynomial.map_one, C_sub, C_add, C_1, C_ofNat]
  have hu : ((X : ℝ[X]) - 2) ^ 2 = (X - 2) ^ 2 := rfl
  linear_combination ((X - 1) * (X - 3) * ((X - 2) ^ 2 - C (√(2 - √3)) * C (√(2 - √3)))) * e1
    + ((X - 1) * (X - 3) * ((X - 2) ^ 2 - 2 - C (√3))) * e2 + ((X - 1) * (X - 3)) * e3
