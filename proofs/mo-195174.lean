import OMAStatements.S_mo_195174
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_195174.main := by
  intro ξ hξ
  exact Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hξ
