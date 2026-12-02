import OMAStatements.S_mo_272626
import Mathlib

open OMA.S_mo_272626 in
theorem OMA.solution : type_of% @OMA.S_mo_272626.main := by
  refine ⟨?_, ?_⟩
  · intro V _ H e
    ext v
    simp [incidence]
  · refine ⟨{{0, 1, 2}}, {{0, 1}, {1, 2}, {0, 2}}, by decide, ?_⟩
    ext a b
    simp only [twoSection]
    fin_cases a <;> fin_cases b <;> decide
