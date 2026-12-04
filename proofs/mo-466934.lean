import OMAStatements.S_mo_466934
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_466934.main := by
  intro s r
  have hs := Real.sin_sq_add_cos_sq s
  have hr := Real.sin_sq_add_cos_sq r
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [hs, hr]
  · nlinarith [hs, hr]
  · nlinarith [hs, hr]
  · ring
  · simpa using ((Real.hasDerivAt_cos s).const_mul (Real.cos r))
  · simpa using ((Real.hasDerivAt_sin s).const_mul (Real.cos r))
  · simpa using ((Real.hasDerivAt_cos r).mul_const (Real.cos s))
  · simpa using ((Real.hasDerivAt_cos r).mul_const (Real.sin s))
  · exact Real.hasDerivAt_sin r
