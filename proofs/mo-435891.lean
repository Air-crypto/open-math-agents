import OMAStatements.S_mo_435891
import Mathlib

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_435891.main := by
  constructor
  · ext n
    rcases n with _ | n
    · simp
    · rw [coeff_succ_X_mul, coeff_derivative, coeff_succ_X_mul]
      simp [Nat.factorial_succ]
      ring
  · ext n
    rcases n with _ | n
    · simp
    · rw [mul_assoc, show (2:ℚ⟦X⟧) = C (2:ℚ) from (map_ofNat C 2).symm, coeff_C_mul, coeff_succ_X_mul, coeff_rescale]
      simp only [map_sub, coeff_mk, coeff_one]
      simp
      rw [show (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 by ring, pow_add, pow_add, pow_mul]
      norm_num
      ring
