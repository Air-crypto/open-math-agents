import OMAStatements.S_mo_307230
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_307230.main := by
  intro H _ _ K _ u F h v hv
  rw [Submodule.inner_starProjection_left_eq_right, (Submodule.starProjection_eq_self_iff).mpr hv]
  exact h v hv
