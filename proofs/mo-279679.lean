import OMAStatements.S_mo_279679
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_279679.main := by
  intro E _ _ x c g r s hx hxc
  apply le_min
  · calc inner ℝ x g ≤ ‖x‖ * ‖g‖ := real_inner_le_norm x g
      _ ≤ r * ‖g‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg g)
  · have : inner ℝ x g = inner ℝ c g + inner ℝ (x - c) g := by
      rw [inner_sub_left]; ring
    rw [this]
    have h2 : inner ℝ (x - c) g ≤ s * ‖g‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hxc (norm_nonneg g))
    linarith
