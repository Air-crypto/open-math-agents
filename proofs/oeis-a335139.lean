import OMAStatements.S_oeis_a335139
import Mathlib

open OMA.S_oeis_a335139

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a335139.main) := by
  intro h
  have hsum : partialSum 2 = 2 := by
    norm_num [partialSum, Finset.sum_range_succ, a, p,
      Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]
  have hbound := h.2.2 2 (by omega)
  have hroot : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hbad : (2 : ℝ) < Real.sqrt 2 := by simpa [hsum] using hbound
  nlinarith
