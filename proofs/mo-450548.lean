import OMAStatements.S_mo_450548
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_450548.main := by
  intro r hr0 hr1
  refine ⟨Real.exp_zero, fun t => Real.hasDerivAt_exp t, fun t ht => ?_⟩
  have := Real.add_one_le_exp t
  rw [abs_of_pos (Real.exp_pos t)]
  linarith
