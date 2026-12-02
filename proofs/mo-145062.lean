import OMAStatements.S_mo_145062
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_145062.main := by
  intro n v
  exact Matrix.det_vandermonde v
