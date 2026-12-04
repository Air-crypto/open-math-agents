import OMAStatements.S_mo_354390
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_354390.main := by
  intro α hα h n
  have e : α ^ (n + 3) = 2 * α ^ (n + 2) - α ^ (n + 1) + α ^ n := by
    have : α ^ (n + 3) - 2 * α ^ (n + 2) + α ^ (n + 1) - α ^ n = α ^ n * (α ^ 3 - 2 * α ^ 2 + α - 1) := by ring
    rw [h, mul_zero] at this
    linarith
  have f0 := Int.floor_le (α ^ n)
  have f1 := Int.floor_le (α ^ (n + 1))
  have f2 := Int.floor_le (α ^ (n + 2))
  have f3 := Int.floor_le (α ^ (n + 3))
  have g0 := Int.lt_floor_add_one (α ^ n)
  have g1 := Int.lt_floor_add_one (α ^ (n + 1))
  have g2 := Int.lt_floor_add_one (α ^ (n + 2))
  have g3 := Int.lt_floor_add_one (α ^ (n + 3))
  set S : ℤ := ⌊α ^ (n + 3)⌋ - 2 * ⌊α ^ (n + 2)⌋ + ⌊α ^ (n + 1)⌋ - ⌊α ^ n⌋ with hS
  have hSr : (S : ℝ) = ⌊α ^ (n + 3)⌋ - 2 * ⌊α ^ (n + 2)⌋ + ⌊α ^ (n + 1)⌋ - ⌊α ^ n⌋ := by
    simp [hS]
  have lo : (-2 : ℝ) < S := by rw [hSr]; linarith
  have hi : (S : ℝ) < 3 := by rw [hSr]; linarith
  have lo' : -2 < S := by exact_mod_cast lo
  have hi' : S < 3 := by exact_mod_cast hi
  apply Finset.prod_eq_zero (i := S)
  · simp only [Finset.mem_Icc]; omega
  · simp
