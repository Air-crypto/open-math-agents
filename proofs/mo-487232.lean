import OMAStatements.S_mo_487232
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_487232.main := by
  intro n u hu
  have h : {p : EuclideanSpace ℝ (Fin n) × ℝ | p.2 = u p.1} =
      (fun x => (x, u x)) '' Set.univ := by
    ext ⟨x, t⟩
    simp only [Set.mem_setOf_eq, Set.image_univ, Set.mem_range, Prod.mk.injEq]
    constructor
    · intro h; exact ⟨x, rfl, h.symm⟩
    · rintro ⟨y, rfl, rfl⟩; rfl
  rw [h]
  exact isPathConnected_univ.image (continuous_id.prodMk hu)
