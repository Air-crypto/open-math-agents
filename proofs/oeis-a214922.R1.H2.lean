import OMAReductions.R_oeis_a214922_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a214922_R1.H2 := by
  rintro ⟨x, y, z, w, h⟩
  have hx : x ≤ 4 := by nlinarith [sq_nonneg y, Nat.zero_le (z ^ 3), Nat.zero_le (w ^ 3)]
  have hy : y ≤ 4 := by nlinarith [sq_nonneg x, Nat.zero_le (z ^ 3), Nat.zero_le (w ^ 3)]
  have hz : z ≤ 2 := by
    by_contra hc
    have : 27 ≤ z ^ 3 := by
      calc 27 = 3 ^ 3 := by norm_num
        _ ≤ z ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have hw : w ≤ 2 := by
    by_contra hc
    have : 27 ≤ w ^ 3 := by
      calc 27 = 3 ^ 3 := by norm_num
        _ ≤ w ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  interval_cases x <;> interval_cases y <;> interval_cases z <;> interval_cases w <;> omega
