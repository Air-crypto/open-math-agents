import OMAStatements.S_mo_283791
import Mathlib

namespace OMA.S_mo_283791.H
open MeasureTheory Set

theorem eq_union : OMA.S_mo_283791.triangleCuts =
    regionBetween (fun _ => (1:ℝ)/2) (fun x => x + 1/2) (Ioo 0 (1/2)) ∪
    regionBetween (fun x => x - 1/2) (fun _ => (1:ℝ)/2) (Ioo (1/2) 1) := by
  ext ⟨x, y⟩
  simp only [OMA.S_mo_283791.triangleCuts, mem_setOf_eq, mem_union, regionBetween, mem_Ioo, mem_Icc]
  rcases lt_trichotomy x y with h | h | h
  · rw [min_eq_left h.le, max_eq_right h.le]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, h1, h2, h3⟩
      left
      refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rintro (⟨⟨hx0, hx1⟩, h1, h2⟩ | ⟨⟨hx0, hx1⟩, h1, h2⟩)
      · refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩
      · exfalso; linarith
  · subst h
    constructor
    · rintro ⟨_, _, h1, h2, h3⟩
      rw [min_self, max_self] at *
      exfalso; linarith
    · rintro (⟨⟨hx0, hx1⟩, h1, h2⟩ | ⟨⟨hx0, hx1⟩, h1, h2⟩) <;> exfalso <;> linarith
  · rw [min_eq_right h.le, max_eq_left h.le]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, h1, h2, h3⟩
      right
      refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rintro (⟨⟨hx0, hx1⟩, h1, h2⟩ | ⟨⟨hx0, hx1⟩, h1, h2⟩)
      · exfalso; linarith
      · refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩

theorem area1 : volume (regionBetween (fun _ => (1:ℝ)/2) (fun x => x + 1/2) (Ioo 0 (1/2))) = ENNReal.ofReal (1/8) := by
  rw [Measure.volume_eq_prod, volume_regionBetween_eq_integral]
  · congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
    norm_num [integral_id]
  · exact (continuous_const.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  · exact ((continuous_id.add continuous_const).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  · exact measurableSet_Ioo
  · intro x hx; linarith [hx.1]

theorem area2 : volume (regionBetween (fun x => x - 1/2) (fun _ => (1:ℝ)/2) (Ioo (1/2) 1)) = ENNReal.ofReal (1/8) := by
  rw [Measure.volume_eq_prod, volume_regionBetween_eq_integral]
  · congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
    norm_num [integral_id]
  · exact ((continuous_id.sub continuous_const).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  · exact (continuous_const.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  · exact measurableSet_Ioo
  · intro x hx; linarith [hx.2]

end OMA.S_mo_283791.H

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_283791.main := by
  rw [OMA.S_mo_283791.H.eq_union, MeasureTheory.measure_union]
  · rw [OMA.S_mo_283791.H.area1, OMA.S_mo_283791.H.area2, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    rw [show (1:ℝ)/8 + 1/8 = 1/4 by norm_num]
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  · rw [Set.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [regionBetween, Set.mem_setOf_eq, mem_Ioo] at h1 h2
    linarith [h1.1.2, h2.1.1]
  · have : MeasurableSet (regionBetween (fun x : ℝ => x - 1/2) (fun _ => (1:ℝ)/2) (Ioo (1/2) 1)) :=
      measurableSet_regionBetween (by fun_prop) (by fun_prop) measurableSet_Ioo
    exact this
