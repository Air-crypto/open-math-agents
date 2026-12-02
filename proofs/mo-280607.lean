import OMAStatements.S_mo_280607
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_280607.main := by
  intro n h
  have h1 := congrArg (fun p => Polynomial.coeff p 3) h
  have : ((1 - Polynomial.X ^ 2 : Polynomial ℚ) ^ n).coeff 3 = 0 := by
    have : (1 - Polynomial.X ^ 2 : Polynomial ℚ) ^ n = Polynomial.expand ℚ 2 ((1 - Polynomial.X) ^ n) := by
      simp
    rw [this, Polynomial.coeff_expand (by norm_num)]
    simp
  rw [this] at h1
  simp [Polynomial.coeff_one, Polynomial.coeff_X] at h1
