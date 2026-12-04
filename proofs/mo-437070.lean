import OMAStatements.S_mo_437070
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_437070.main := by
  intro G _ _
  exact AddCommGroup.equiv_free_prod_directSum_zmod G
