import OMAStatements.S_mo_308475
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_308475.main := by
  have h : ((MeasureTheory.volume : MeasureTheory.Measure ℝ).prod (MeasureTheory.volume : MeasureTheory.Measure ℝ))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) = ⊤ := by
    rw [MeasureTheory.Measure.prod_prod]
    simp
  refine ⟨h, fun c hc => ?_⟩
  rw [h, ENNReal.mul_top hc]
  simp
