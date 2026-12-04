import OMAStatements.S_arxiv_2509_17590
import Mathlib

open MeasureTheory

namespace AC2509

/-- exp y ≥ e * y -/
lemma exp_ge (y : ℝ) : Real.exp 1 * y ≤ Real.exp y := by
  have h := Real.add_one_le_exp (y - 1)
  have : Real.exp y = Real.exp 1 * Real.exp (y - 1) := by
    rw [← Real.exp_add]; ring_nf
  rw [this]
  exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos 1).le

lemma pointwise (l t : ℝ) (hl : 0 < l) :
    (max t 0) ^ 2 ≤ 4 / (l ^ 2 * Real.exp 2) * Real.exp (l * t) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [max_eq_right ht]; simp; positivity
  · rw [max_eq_left ht.le]
    have hy : 0 ≤ l * t / 2 := by positivity
    have h1 := exp_ge (l * t / 2)
    have h2 : (Real.exp 1 * (l * t / 2)) ^ 2 ≤ Real.exp (l * t / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : Real.exp (l * t / 2) ^ 2 = Real.exp (l * t) := by
      rw [← Real.exp_nat_mul]; ring_nf
    have h4 : Real.exp 1 ^ 2 = Real.exp 2 := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [h3] at h2
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h5 : Real.exp 2 * (l * t / 2) ^ 2 ≤ Real.exp (l * t) := by
      rw [← h4, ← mul_pow]; exact h2
    linear_combination 4 * h5

end AC2509

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_17590.main := by
  intro Ω _ P _ X σ hX hσ hmgf a ha
  set v := σ ^ 2 with hv
  set sd := Real.sqrt v with hsd
  have hsd0 : 0 < sd := Real.sqrt_pos.mpr hσ
  have hsdv : sd ^ 2 = v := Real.sq_sqrt hσ.le
  set l := (a + sd) / v with hl
  have hl0 : 0 < l := by positivity
  set C := 4 / (l ^ 2 * Real.exp 2) with hC
  have hC0 : 0 ≤ C := by positivity
  calc ∫⁻ ω, ENNReal.ofReal ((max (X ω - a) 0) ^ 2) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (C * Real.exp (-(l * a))) * ENNReal.ofReal (Real.exp (l * X ω)) ∂P := by
        apply lintegral_mono
        intro ω
        dsimp only
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have := AC2509.pointwise l (X ω - a) hl0
        calc (max (X ω - a) 0) ^ 2 ≤ C * Real.exp (l * (X ω - a)) := this
          _ = C * Real.exp (-(l * a)) * Real.exp (l * X ω) := by
            rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ = ENNReal.ofReal (C * Real.exp (-(l * a))) * ∫⁻ ω, ENNReal.ofReal (Real.exp (l * X ω)) ∂P :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (C * Real.exp (-(l * a))) * ENNReal.ofReal (Real.exp (l ^ 2 * σ ^ 2 / 2)) :=
        by gcongr; exact hmgf l hl0
    _ = ENNReal.ofReal (C * Real.exp (-(l * a)) * Real.exp (l ^ 2 * σ ^ 2 / 2)) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ ENNReal.ofReal (2 * σ ^ 2 * Real.exp (-(a ^ 2 / (2 * σ ^ 2)))) := by
        apply ENNReal.ofReal_le_ofReal
        rw [← hv]
        have hv0 : 0 < v := hσ
        -- exponent identity
        have hexp : -(l * a) + l ^ 2 * v / 2 = 1 / 2 - a ^ 2 / (2 * v) := by
          rw [hl]; field_simp; rw [← hsdv]; ring
        have hE : C * Real.exp (-(l * a)) * Real.exp (l ^ 2 * v / 2)
            = C * Real.exp (1 / 2) * Real.exp (-(a ^ 2 / (2 * v))) := by
          rw [mul_assoc, ← Real.exp_add, hexp, mul_assoc, ← Real.exp_add]; ring_nf
        rw [hE]
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        -- C * exp(1/2) ≤ 2 v
        have hkey : 2 * Real.exp (1 / 2) ≤ Real.exp 2 := by
          have h1 : Real.exp 2 = Real.exp (1 / 2) * Real.exp (3 / 2) := by
            rw [← Real.exp_add]; norm_num
          have h2 : (3 / 2 : ℝ) + 1 ≤ Real.exp (3 / 2) := Real.add_one_le_exp _
          rw [h1]; nlinarith [Real.exp_pos (1 / 2)]
        have hl2 : v ≤ l ^ 2 * v ^ 2 := by
          rw [hl, div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          have : sd ^ 2 ≤ (a + sd) ^ 2 := by nlinarith
          have h5 := mul_le_mul_of_nonneg_right this (sq_nonneg v)
          rw [hsdv] at h5
          linarith
        rw [hC, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have he2 : 0 < Real.exp 2 := Real.exp_pos 2
        nlinarith [hkey, hl2, Real.exp_pos (1 / 2)]
