import OMAStatements.S_mo_425996
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_425996.main := by
  intro A _ _ χ f hχ t
  rw [Finset.mul_sum]
  refine (Fintype.sum_equiv (Equiv.addRight t) _ _ fun k => ?_)
  simp only [Equiv.coe_addRight]
  rw [← mul_assoc, ← hχ, add_comm]
