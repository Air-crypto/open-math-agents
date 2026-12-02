import OMAStatements.S_mo_190770
import Mathlib

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_190770.main := by
  refine ⟨?_, by decide⟩
  intro g h hg
  have h3 : ∀ g h : Equiv.Perm (Fin 3), (g * h * g⁻¹ * h⁻¹) ^ 3 = 1 := by decide
  have := orderOf_dvd_of_pow_eq_one (h3 g h)
  rw [hg] at this
  omega
