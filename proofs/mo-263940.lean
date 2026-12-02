import OMAStatements.S_mo_263940
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_263940.main := by
  intro v
  exact GenContFract.of_convergence v
