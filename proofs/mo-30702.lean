import OMAStatements.S_mo_30702
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_30702.main := by
  intro a b c ha hb hc
  have hbc : 0 < b + c := by linarith
  have hab : 0 < a + b := by linarith
  have key : (b * c * (1 - (a / (b + c)) ^ 2) = a * b * (1 - (c / (a + b)) ^ 2)) ↔
      (c - a) * (a * c ^ 2 + (a ^ 2 + 3 * a * b + b ^ 2) * c + b ^ 2 * (a + b)) = 0 := by
    have e : b * c * (1 - (a / (b + c)) ^ 2) - a * b * (1 - (c / (a + b)) ^ 2)
        = b * (c - a) * (a + b + c) * (a * c ^ 2 + (a ^ 2 + 3 * a * b + b ^ 2) * c + b ^ 2 * (a + b))
          / ((b + c) ^ 2 * (a + b) ^ 2) := by
      field_simp
      ring
    constructor
    · intro h
      have h0 := sub_eq_zero.mpr h
      rw [e, div_eq_zero_iff] at h0
      rcases h0 with h0 | h0
      · have hb' : b * (a + b + c) ≠ 0 := by positivity
        have : b * (a + b + c) * ((c - a) * (a * c ^ 2 + (a ^ 2 + 3 * a * b + b ^ 2) * c + b ^ 2 * (a + b))) = 0 := by
          linear_combination h0
        exact (mul_eq_zero.mp this).resolve_left hb'
      · exfalso; have : (0 : ℝ) < (b + c) ^ 2 * (a + b) ^ 2 := by positivity
        linarith
    · intro h
      apply sub_eq_zero.mp
      rw [e]
      have : b * (c - a) * (a + b + c) * (a * c ^ 2 + (a ^ 2 + 3 * a * b + b ^ 2) * c + b ^ 2 * (a + b)) = 0 := by
        linear_combination (b * (a + b + c)) * h
      rw [this, zero_div]
  refine ⟨key, fun h => ?_⟩
  have h2 := key.mp h
  have hpos : 0 < a * c ^ 2 + (a ^ 2 + 3 * a * b + b ^ 2) * c + b ^ 2 * (a + b) := by positivity
  have := (mul_eq_zero.mp h2).resolve_right hpos.ne'
  linarith
