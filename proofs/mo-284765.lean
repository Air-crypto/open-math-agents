import OMAStatements.S_mo_284765
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_284765.main := by
  intro a b R n ha hb
  calc ‖a ^ n + b ^ n‖ ≤ ‖a ^ n‖ + ‖b ^ n‖ := norm_add_le _ _
    _ ≤ R ^ n + R ^ n := by
        rw [norm_pow, norm_pow]
        gcongr
    _ = 2 * R ^ n := by ring
