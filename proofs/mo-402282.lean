import OMAStatements.S_mo_402282
import Mathlib

namespace HS402

lemma fermat4 (a b : ℚ) (h : a ^ 4 + b ^ 4 = 1) : a = 0 ∨ b = 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨ha, hb⟩ := hc
  have hd1 : (a.den : ℚ) ≠ 0 := by positivity
  have hd2 : (b.den : ℚ) ≠ 0 := by positivity
  have ea : (a.num : ℚ) = a * a.den := by
    rw [← Rat.num_div_den a]; simp [hd1]
  have eb : (b.num : ℚ) = b * b.den := by
    rw [← Rat.num_div_den b]; simp [hd2]
  have key : ((a.num * b.den : ℤ) : ℚ) ^ 4 + ((b.num * a.den : ℤ) : ℚ) ^ 4 = ((a.den * b.den : ℤ) : ℚ) ^ 4 := by
    push_cast
    rw [ea, eb]
    have : (a * ↑a.den * ↑b.den) ^ 4 + (b * ↑b.den * ↑a.den) ^ 4 = (a ^ 4 + b ^ 4) * ((a.den : ℚ) * b.den) ^ 4 := by ring
    rw [this, h, one_mul]
  have key' : (a.num * b.den : ℤ) ^ 4 + (b.num * a.den : ℤ) ^ 4 = (a.den * b.den : ℤ) ^ 4 := by
    exact_mod_cast key
  have n1 : (a.num * b.den : ℤ) ≠ 0 := mul_ne_zero (Rat.num_ne_zero.mpr ha) (by positivity)
  have n2 : (b.num * a.den : ℤ) ≠ 0 := mul_ne_zero (Rat.num_ne_zero.mpr hb) (by positivity)
  exact not_fermat_42 (c := ((a.den * b.den : ℤ)) ^ 2) n1 n2 (by rw [key']; ring)

end HS402

theorem OMA.solution : type_of% @OMA.S_mo_402282.main := by
  intro n hn h4 x y
  obtain ⟨k, rfl⟩ := h4
  have hk : k ≠ 0 := by omega
  have hev : Even (4 * k) := ⟨2 * k, by ring⟩
  constructor
  · intro h
    have e : (x ^ k) ^ 4 + (y ^ k) ^ 4 = 1 := by
      rw [← pow_mul, ← pow_mul, mul_comm k 4, ← h]
    rcases HS402.fermat4 _ _ e with h0 | h0
    · have hx : x = 0 := pow_eq_zero_iff hk |>.mp h0
      subst hx
      have : y ^ (4 * k) = 1 := by simpa [hn.ne'] using h
      have habs : |y| ^ (4 * k) = 1 := by rw [← abs_pow, this, abs_one]
      have : |y| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg y) (by omega)).mp habs
      left
      exact ⟨rfl, by rcases abs_eq (zero_le_one) |>.mp this with h | h <;> simp [h]⟩
    · have hy : y = 0 := pow_eq_zero_iff hk |>.mp h0
      subst hy
      have : x ^ (4 * k) = 1 := by simpa [hn.ne'] using h
      have habs : |x| ^ (4 * k) = 1 := by rw [← abs_pow, this, abs_one]
      have : |x| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg x) (by omega)).mp habs
      right
      exact ⟨rfl, by rcases abs_eq (zero_le_one) |>.mp this with h | h <;> simp [h]⟩
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩) <;> simp [hn.ne', hev.neg_pow]
