import OMAStatements.S_mo_162901
import Mathlib

open OMA.S_mo_162901 in
theorem OMA.solution : type_of% @OMA.S_mo_162901.main := by
  intro X d d₀ α β hd hd₀ ⟨hα, hαβ, hrel⟩
  have dz : ∀ x, d x x = 0 := fun x => (hd.1 x x).2 rfl
  have dz₀ : ∀ x, d₀ x x = 0 := fun x => (hd₀.1 x x).2 rfl
  have nn : ∀ x y z, 0 ≤ defect d x y z := fun x y z => by
    have := hd.2.2 x y z; unfold defect; linarith
  have nn₀ : ∀ x y z, 0 ≤ defect d₀ x y z := fun x y z => by
    have := hd₀.2.2 x y z; unfold defect; linarith
  refine ⟨fun x y => ?_, fun x y z => ?_⟩
  · have h := hrel x y x
    unfold defect at h
    rw [dz, dz₀, hd.2.1 y x, hd₀.2.1 y x] at h
    constructor <;> nlinarith [h.1, h.2]
  · have h := hrel x y z
    have h1 := nn x y z
    have h2 := nn₀ x y z
    constructor
    · intro h0
      have : defect d₀ x y z ≤ 0 := by nlinarith [h.1]
      linarith
    · intro h0
      have : defect d x y z ≤ 0 := by rw [h0] at h; nlinarith [h.2]
      linarith
