import OMAStatements.S_mo_423730
import Mathlib

open OMA.S_mo_423730 in
theorem OMA.solution : type_of% @OMA.S_mo_423730.main := by
  intro R _ D E c hcD hcE hcomm a b d
  have hD : ∀ x y : R, D (c * x - c * y) = c * (D x - D y) := by
    intro x y; simp [Derivation.leibniz, hcD, map_sub]; ring
  simp only [bracket, Derivation.leibniz, map_sub, map_add, hcD, hcE, hcomm, smul_eq_mul]
  ring
