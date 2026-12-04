import OMAStatements.S_mo_279514
import Mathlib

open OMA.S_mo_279514

theorem OMA.solution : type_of% @OMA.S_mo_279514.main := by
  intro a x y z
  refine ⟨?_, ?_, ?_⟩
  · unfold F; ring
  · unfold F; constructor <;> intro h <;> linear_combination h
  · have : (fun v : ℂ => F a v y 0) = fun v => 2 * v + (-3 * y - 1) := by
      funext v; unfold F; ring
    rw [this]
    have h := ((hasDerivAt_id x).const_mul 2).add_const (-3 * y - 1)
    simpa using h.deriv
