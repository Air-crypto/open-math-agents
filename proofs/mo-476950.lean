import OMAStatements.S_mo_476950
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_476950.main := by
  intro X _ f g hf hg hfg p
  have hff : ∀ x, f (f x) = f x := fun x => by simpa using DFunLike.congr_fun hf x
  have hgg : ∀ x, g (g x) = g x := fun x => by simpa using DFunLike.congr_fun hg x
  have hfg' : ∀ x, f (g x) = g (f x) := fun x => by simpa using DFunLike.congr_fun hfg x
  have hp : ∀ x, p x = f (g x) := fun x => rfl
  have h1 : ∀ x, g (f (g x)) = f (g x) := fun x => by rw [← hfg' (g x), hgg]
  have pp : ∀ x, p (p x) = p x := by
    intro x; rw [hp, hp, h1, hff]
  have pf : ∀ x, p (f x) = p x := by
    intro x; rw [hp, hp, ← hfg' x, hff]
  have pg : ∀ x, p (g x) = p x := by
    intro x; rw [hp, hp, hgg]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext x; exact pp x
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨?_, ?_⟩
      · show f (p y) = p y
        rw [hp, hff]
      · show g (p y) = p y
        rw [hp]; exact h1 y
    · rintro ⟨h1, h2⟩
      exact ⟨x, by rw [hp, h2, h1]⟩
  · ext x; exact pf x
  · ext x; exact pg x
  · intro Y _ q
    constructor
    · rintro ⟨h1, h2⟩
      ext x
      show q (p x) = q x
      rw [hp]
      have a := DFunLike.congr_fun h1 (g x)
      have b := DFunLike.congr_fun h2 x
      simp at a b
      rw [a, b]
    · intro h
      have key : ∀ x, q (p x) = q x := fun x => by simpa using DFunLike.congr_fun h x
      constructor
      · ext x; show q (f x) = q x
        rw [← key (f x), pf, key]
      · ext x; show q (g x) = q x
        rw [← key (g x), pg, key]
