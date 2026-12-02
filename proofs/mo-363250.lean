import OMAStatements.S_mo_363250
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_363250.main := by
  intro E _ _ _ _ _ μ _ L _ F s hF hsymm hconv hlt
  exact MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure hF hsymm hconv hlt
