import OMAStatements.S_mo_56144
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_56144.main := by
  intro q _ a ha n
  obtain ⟨p, hp, hpp, hmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod ha n
  exact ⟨p, hp, hpp, hmod⟩
