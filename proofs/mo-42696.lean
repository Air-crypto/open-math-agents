import OMAStatements.S_mo_42696
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_42696.main := by
  intro n x
  exact Polynomial.bernoulli_eval_one_add n x
