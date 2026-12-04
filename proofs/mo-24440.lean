import OMAStatements.S_mo_24440
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_24440.main := by
  intro E _ _ _ n T hT hn
  refine ⟨hT.eigenvectorBasis hn, fun i => (hT.eigenvalues hn i), fun i => ?_⟩
  exact hT.apply_eigenvectorBasis hn i
