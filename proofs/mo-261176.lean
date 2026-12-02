import OMAStatements.S_mo_261176
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_261176.main := by
  intro f hf hm
  exact MeasureTheory.lintegral_iSup hf hm
