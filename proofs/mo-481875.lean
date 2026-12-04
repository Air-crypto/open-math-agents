import OMAStatements.S_mo_481875
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_481875.main := by
  set t : ℝ := (5 + Real.sqrt 29) / 2 with htdef
  have h29 : Real.sqrt 29 ^ 2 = 29 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 29 := Real.sqrt_nonneg _
  have ht : t ^ 2 = 5 * t + 1 := by rw [htdef]; nlinarith
  have htpos : 0 < t := by rw [htdef]; positivity
  have hg2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt htpos.le
  have h12 : Real.sqrt t ^ (12 : ℤ) = t ^ 6 := by
    rw [show (12 : ℤ) = ((12 : ℕ) : ℤ) by norm_num, zpow_natCast,
      show (12 : ℕ) = 2 * 6 by norm_num, pow_mul, hg2]
  have hm12 : Real.sqrt t ^ (-12 : ℤ) = (t ^ 6)⁻¹ := by
    rw [zpow_neg, h12]
  have hinv : t⁻¹ = t - 5 := by
    have h1 : t * (t - 5) = 1 := by linear_combination ht
    exact (eq_inv_of_mul_eq_one_right h1).symm
  have hsum : t ^ 6 + (t ^ 6)⁻¹ = 19602 := by
    rw [← inv_pow, hinv]
    linear_combination (2 * t ^ 4 - 20 * t ^ 3 + 277 * t ^ 2 - 1135 * t + 3977) * ht
  rw [h12, hm12, hsum]
  norm_num
