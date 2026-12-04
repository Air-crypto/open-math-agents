import OMAStatements.S_mo_300704
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_300704.main := by
  intro A _ x y
  refine ⟨?_, by simp, ?_⟩
  · simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩; exact h2.symm
    · intro h; subst h; simp
  · intro a b h
    exact congrArg Prod.fst h
