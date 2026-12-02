import OMAStatements.S_mo_397320
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_397320.main := by
  intro V _ G _ h
  classical
  have := h.card_edgeFinset
  convert this
