import OMAStatements.S_mo_301738
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_301738.main := by
  intro f a b hab hf ha hb
  exact intermediate_value_Icc hab hf ⟨ha, hb⟩ |> fun ⟨c, hc, h⟩ => ⟨c, hc, h⟩
