import OMAStatements.S_arxiv_2203_10025
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_10025.main := by
  intro k u a hk hu ha
  have hA : 0 < 1 + a * u := by positivity
  have hB : 0 < 1 + (1 + u) * a := by positivity
  have hAB : 1 + a * u ≤ 1 + (1 + u) * a := by nlinarith
  have hE : (1 + u) / (1 + a * u) ^ k * (1 + (1 + u) * a) ^ (k - 1)
      = (1 + u) / (1 + (1 + u) * a) * ((1 + (1 + u) * a) / (1 + a * u)) ^ k := by
    rw [Real.rpow_sub_one hB.ne', Real.div_rpow hB.le hA.le]
    field_simp
  rw [hE]
  have hr1 : 1 ≤ (1 + (1 + u) * a) / (1 + a * u) := by
    rw [le_div_iff₀ hA]; linarith
  have hr2 : (1 + (1 + u) * a) / (1 + a * u) ≤ 1 + a := by
    rw [div_le_iff₀ hA]; nlinarith [mul_nonneg ha.le hu, mul_nonneg (mul_nonneg ha.le ha.le) hu]
  have hp1 : 1 ≤ ((1 + (1 + u) * a) / (1 + a * u)) ^ k := Real.one_le_rpow hr1 hk
  have hp2 : ((1 + (1 + u) * a) / (1 + a * u)) ^ k ≤ (1 + a) ^ k :=
    Real.rpow_le_rpow (by linarith) hr2 hk
  have hq1 : 1 / (1 + a) ≤ (1 + u) / (1 + (1 + u) * a) := by
    rw [div_le_div_iff₀ (by linarith) hB]; nlinarith [mul_nonneg ha.le hu]
  have hq2 : (1 + u) / (1 + (1 + u) * a) ≤ 1 / a := by
    rw [div_le_div_iff₀ hB ha]; nlinarith
  have hq0 : 0 ≤ (1 + u) / (1 + (1 + u) * a) := by positivity
  constructor
  · calc 1 / (1 + a) ≤ (1 + u) / (1 + (1 + u) * a) := hq1
      _ = (1 + u) / (1 + (1 + u) * a) * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp1 hq0
  · calc (1 + u) / (1 + (1 + u) * a) * ((1 + (1 + u) * a) / (1 + a * u)) ^ k
        ≤ 1 / a * (1 + a) ^ k := mul_le_mul hq2 hp2 (by positivity) (by positivity)
      _ = (1 + a) ^ k / a := by ring
