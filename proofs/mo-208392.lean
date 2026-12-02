import OMAStatements.S_mo_208392
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_208392.main := by
  intro n A
  exact ⟨Matrix.det_eq_prod_roots_charpoly A, Matrix.trace_eq_sum_roots_charpoly A⟩
