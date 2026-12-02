import OMAStatements.S_mo_434832
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_434832.main := by
  intro n a
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · haveI : NeZero n := ⟨by omega⟩
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_totient a)
