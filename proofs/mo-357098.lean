import OMAStatements.S_mo_357098
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_357098.main := by
  intro F _ _ χ ψ hχ hψ
  exact gaussSum_mul_gaussSum_eq_card hχ hψ
