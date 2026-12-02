import OMAStatements.S_mo_371999
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_371999.main := by
  intro a b
  have h1 : deriv (fun t : ℝ => a * Real.cos t + b * Real.sin t) = fun t => -(a * Real.sin t) + b * Real.cos t := by
    funext t
    have := ((Real.hasDerivAt_cos t).const_mul a).add ((Real.hasDerivAt_sin t).const_mul b)
    exact this.deriv.trans (by ring)
  have h2 : deriv (fun t : ℝ => -(a * Real.sin t) + b * Real.cos t) = fun t => -(a * Real.cos t) - b * Real.sin t := by
    funext t
    have := (((Real.hasDerivAt_sin t).const_mul a).neg).add ((Real.hasDerivAt_cos t).const_mul b)
    exact this.deriv.trans (by ring)
  refine ⟨fun t => ?_, by simp, ?_⟩
  · rw [h1, h2]; ring
  · rw [h1]; simp
