import OMAStatements.S_mo_379473
import Mathlib

open CategoryTheory OMA.S_mo_379473 in
theorem OMA.solution : type_of% @OMA.S_mo_379473.main := by
  refine ⟨?_, ?_⟩
  · intro C _ x y f
    refine ⟨⟨⟨x, Iso.refl x, f⟩, by ext; simp⟩, ?_⟩
    intro p q
    constructor
    · intro h
      refine ⟨p.left.trans q.left.symm, ⟨?_, ?_⟩, ?_⟩
      · ext; simp
      · ext
        have := congrArg Iso.hom h
        simp at this ⊢
        rw [← this]; simp
      · rintro a ⟨ha1, _⟩
        ext
        have := congrArg Iso.hom ha1
        simp at this ⊢
        rw [← this]; simp
    · rintro ⟨a, ⟨h1, h2⟩, _⟩
      ext
      have e1 := congrArg Iso.hom h1
      have e2 := congrArg Iso.hom h2
      simp at e1 e2 ⊢
      have h3 : a.hom = p.left.hom ≫ q.left.inv := by rw [← e1]; simp
      have h4 : p.left.inv ≫ a.hom = q.left.inv := by rw [h3]; simp
      rw [← e2, ← h4]; simp
  · intro C D _ _ F x y p
    ext
    simp [restrictFiber]
