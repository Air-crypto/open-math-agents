import OMAStatements.S_mo_476334
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_476334.main := by
  intro n hn
  have h := ArithmeticFunction.coe_mul_zeta_apply (f := (ArithmeticFunction.moebius : ArithmeticFunction ℤ)) (x := n)
  rw [← h, ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply_ne (by omega)]
