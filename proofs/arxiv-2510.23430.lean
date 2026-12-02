import OMAStatements.S_arxiv_2510_23430
import Mathlib

open OMA.S_arxiv_2510_23430

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_23430.main := by
  intro p x y _ _ _ _ hy hxy
  have hy1 : (0 : ℝ) < 1 + y := by linarith
  refine ⟨?_, ?_⟩
  · intro z hz
    set r : ℝ := y / (1 + y) with hr
    have hr0 : 0 ≤ r := div_nonneg hy hy1.le
    have hr1 : r < 1 := by rw [hr, div_lt_one hy1]; linarith
    have hrz : ‖(r : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
      calc r * ‖z‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hz hr0
        _ < 1 := by linarith
    have hg := hasSum_geometric_of_norm_lt_one hrz
    have hy1c : (1 : ℂ) + (y : ℂ) ≠ 0 := by exact_mod_cast hy1.ne'
    have hc : ∀ m : ℕ, ((coeff x y m : ℝ) : ℂ) * z ^ (m + 1)
        = (((y - x) / (1 + y) ^ 2 : ℝ) : ℂ) * z * ((r : ℂ) * z) ^ m := by
      intro m
      simp only [coeff, hr]
      push_cast
      rw [mul_pow, div_pow]
      field_simp [hy1c]
      ring
    simp_rw [hc]
    have hne : (1 : ℂ) - (r : ℂ) * z ≠ 0 := by
      intro h
      have : (r : ℂ) * z = 1 := by linear_combination -h
      rw [this] at hrz; simp at hrz
    have hden : (1 : ℂ) - (y : ℂ) * (z - 1) = (1 + y) * (1 - r * z) := by
      simp only [hr]; push_cast; field_simp; ring
    have key : (1 - (x : ℂ) * (z - 1)) / (1 - (y : ℂ) * (z - 1)) - (1 + x) / (1 + y)
        = ((((y - x) / (1 + y) ^ 2 : ℝ) : ℂ) * z) * (1 - (r : ℂ) * z)⁻¹ := by
      have e : (1 - (x : ℂ) * (z - 1)) - (1 + x) * (1 - (r : ℂ) * z) = ((y - x) / (1 + y)) * z := by
        simp only [hr]; push_cast; field_simp; ring
      have split : (1 - (x : ℂ) * (z - 1)) / ((1 + y) * (1 - (r : ℂ) * z)) - (1 + x) / (1 + y)
          = ((1 - (x : ℂ) * (z - 1)) - (1 + x) * (1 - (r : ℂ) * z)) / ((1 + y) * (1 - (r : ℂ) * z)) := by
        have gen : ∀ a b c w : ℂ, b ≠ 0 → w ≠ 0 → a / (b * w) - c / b = (a - c * w) / (b * w) := by
          intro a b c w hb hw; field_simp
        exact gen _ _ _ _ hy1c hne
      rw [hden, split, e]
      push_cast
      field_simp
    rw [key]
    exact hg.mul_left _
  · intro m
    unfold coeff
    apply div_nonneg (mul_nonneg (by linarith) (pow_nonneg hy m)) (pow_nonneg hy1.le _)
