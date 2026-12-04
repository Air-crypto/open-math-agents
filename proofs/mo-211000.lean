import OMAStatements.S_mo_211000
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_211000.main := by
  intro G _ _
  constructor
  · intro h χ
    ext g
    have hg : g ∈ commutator G := by rw [h]; trivial
    have := Abelianization.commutator_subset_ker χ hg
    simpa using this
  · intro h
    by_contra hne
    obtain ⟨g, hg⟩ : ∃ g : G, g ∉ commutator G := by
      by_contra hall
      push Not at hall
      exact hne (eq_top_iff.mpr (fun x _ => hall x))
    have ha : Abelianization.of g ≠ 1 := by
      intro h1
      apply hg
      exact (QuotientGroup.eq_one_iff (N := commutator G) g).mp h1
    have : Finite (Abelianization G) := Quotient.finite _
    obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Abelianization G) ℂ ha
    have := h (φ.comp Abelianization.of)
    apply hφ
    have := congrArg (fun f : G →* ℂˣ => f g) this
    simpa using this
