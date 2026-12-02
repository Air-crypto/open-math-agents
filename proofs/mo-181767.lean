import OMAStatements.S_mo_181767
import Mathlib

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_181767.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · intro v; decide +revert
  · intro v w h; decide +revert
  · intro v w h h2; decide +revert
