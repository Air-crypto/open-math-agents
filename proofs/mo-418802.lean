import OMAStatements.S_mo_418802
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_418802.main := by
  intro α F h
  exact ⟨Ultrafilter.of F, Ultrafilter.of_le F⟩
