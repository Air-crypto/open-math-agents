import OMAStatements.S_mo_363036
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_363036.main := by
  have hf : ∀ x : ({0, 1} : Set ℝ), (1 - x.1) ∈ ({0, 1} : Set ℝ) := by
    rintro ⟨x, hx⟩
    rcases hx with rfl | hx
    · simp
    · simp at hx; subst hx; simp
  refine ⟨({0, 1} : Set ℝ), inferInstance, ⟨⟨0, by simp⟩⟩, isCompact_univ, fun x => ⟨1 - x.1, hf x⟩, ?_, ?_⟩
  · exact Continuous.subtype_mk (by fun_prop) _
  · rintro ⟨x, hx⟩ h
    have h1 : 1 - x = x := congrArg Subtype.val h
    have : x = 1 / 2 := by linarith
    rcases hx with h0 | h0
    · linarith
    · have : x = 1 := h0
      linarith
