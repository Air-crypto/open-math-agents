import OMAStatements.S_mo_257424
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_257424.main := by
  intro R _ _ _ a b c f g hex
  set L : ℕ∞ := Module.length R R with hL
  have hpos : 0 < L := Module.length_pos
  have hfin : L ≠ ⊤ := Module.length_ne_top
  have hp : ∀ n : ℕ, Module.length R (Fin n → R) = n * L := by
    intro n
    rw [Module.length_pi_of_fintype]
    simp [hL]
  have h1 : Module.length R (Fin b → R) =
      Module.length R (LinearMap.ker g) + Module.length R (LinearMap.range g) :=
    Module.length_eq_add_of_exact (LinearMap.ker g).subtype g.rangeRestrict
      (Submodule.subtype_injective _) g.surjective_rangeRestrict
      (by
        intro x
        constructor
        · intro h
          have := congrArg Subtype.val h
          exact ⟨⟨x, by simpa using this⟩, rfl⟩
        · rintro ⟨y, rfl⟩
          ext
          simpa using y.2)
  have h2 : Module.length R (LinearMap.range g) ≤ c * L := by
    rw [← hp c]
    exact Module.length_le_of_injective (LinearMap.range g).subtype (Submodule.subtype_injective _)
  have h3 : Module.length R (LinearMap.ker g) ≤ a * L := by
    rw [← hp a, LinearMap.exact_iff.mp hex]
    exact Module.length_le_of_surjective f.rangeRestrict f.surjective_rangeRestrict
  have h4 : (b : ℕ∞) * L ≤ (a + c : ℕ) * L := by
    rw [← hp b, h1]; push_cast; rw [add_mul]
    exact add_le_add h3 h2
  have := (ENat.mul_le_mul_right_iff hpos.ne' hfin).mp h4
  exact_mod_cast this
