import OMAStatements.S_mo_86151
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_86151.main := by
  refine ⟨fun B _ M mem => ?_, ⟨Unit, fun _ _ => 1/2, fun _ _ => ⟨by norm_num, by norm_num⟩, ?_⟩⟩
  · apply le_antisymm _ bot_le
    refine iSup_le fun r => ?_
    refine (iInf_le _ r).trans ?_
    simp [himp_eq, inf_comm]
  · simp; norm_num
