import OMAStatements.S_mo_512584
import Mathlib

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_512584

private structure C where
  val : ℕ

private instance : Preorder C where
  le x y := (x.val = 0 ↔ y.val = 0) ∧ x.val ≤ y.val
  le_refl x := ⟨Iff.rfl, Nat.le_refl x.val⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, Nat.le_trans h.2 h'.2⟩

private def point (n : ℕ) : C := ⟨n⟩

private def obj (a : Fin 2 × C) : C :=
  if (a.2).val = 0 then point 0 else point ((a.2).val + (a.1 : ℕ))

private theorem obj_mono {x y : Fin 2 × C} (h₀ : x.1 ≤ y.1) (h₁ : x.2 ≤ y.2) :
    obj x ≤ obj y := by
  change (((x.2).val = 0 ↔ (y.2).val = 0) ∧ (x.2).val ≤ (y.2).val) at h₁
  by_cases h : (x.2).val = 0
  · simp only [obj, if_pos h, if_pos (h₁.1.mp h)]
    exact le_refl _
  · simp only [obj, if_neg h, if_neg (h₁.1.not.mp h)]
    change (((x.2).val + (x.1 : ℕ) = 0 ↔ (y.2).val + (y.1 : ℕ) = 0) ∧
      (x.2).val + (x.1 : ℕ) ≤ (y.2).val + (y.1 : ℕ))
    exact ⟨by omega, Nat.add_le_add h₁.2 h₀⟩

private def F : Fin 2 × C ⥤ C where
  obj := obj
  map g := homOfLE (obj_mono (leOfHom g.1) (leOfHom g.2))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def singletonDiagram : Fin 2 ⥤ C := (Functor.const _).obj (point 0)

private def M : Endofunctor.Algebra (globalEndofunctor F) where
  a := singletonDiagram
  str :=
    { app := fun a => homOfLE (show obj (a, point 0) ≤ point 0 by
        change obj (a, point 0) ≤ point 0
        rw [show obj (a, point 0) = point 0 by simp [obj, point]])
      naturality := fun _ _ _ => Subsingleton.elim _ _ }

private theorem global_components (N : Endofunctor.Algebra (globalEndofunctor F))
    (a : Fin 2) : N.a.obj a = point 0 := by
  have atLast := leOfHom (N.str.app (1 : Fin 2))
  change obj (1, N.a.obj 1) ≤ N.a.obj 1 at atLast
  have hLast : (N.a.obj 1).val = 0 := by
    by_contra h
    have ha := atLast.2
    simp only [obj, if_neg h, Fin.val_one, point] at ha
    omega
  have hle : a ≤ (1 : Fin 2) := Fin.le_last a
  have ha := leOfHom (N.a.map (homOfLE hle))
  exact C.mk.injEq _ _ |>.mpr (ha.1.mpr hLast)

private def globalInitial : IsInitial M := by
  refine IsInitial.ofUniqueHom (fun N => ?_) ?_
  ·
    exact
      { f :=
          { app := fun a => eqToHom (global_components N a).symm
            naturality := fun _ _ _ => Subsingleton.elim _ _ }
        h := by apply NatTrans.ext; funext a; exact Subsingleton.elim _ _ }
  · intro N g
    apply Endofunctor.Algebra.Hom.ext
    apply NatTrans.ext
    funext a
    exact Subsingleton.elim _ _

private def N₀ : Endofunctor.Algebra (pointwiseEndofunctor F (0 : Fin 2)) where
  a := point 1
  str := homOfLE (show obj (0, point 1) ≤ point 1 by
    rw [show obj (0, point 1) = point 1 by rfl])

private theorem not_pointwiseInitial : ¬ Nonempty (IsInitial (pointwiseAlgebra F M 0)) := by
  rintro ⟨h⟩
  have he : point 0 ≤ point 1 := leOfHom (h.to N₀).f
  have e : (0 : ℕ) = 1 := he.1.mp rfl |>.symm
  exact Nat.zero_ne_one e

/-- The pointwise universal property always implies the global universal property. -/
private def initialOfPointwise {A D : Type} [SmallCategory A] [SmallCategory D]
    (G : A × D ⥤ D) (P : Endofunctor.Algebra (globalEndofunctor G))
    (hP : ∀ a, IsInitial (pointwiseAlgebra G P a)) : IsInitial P := by
  let strAt (X : Endofunctor.Algebra (globalEndofunctor G)) (a : A) :
      G.obj (a, X.a.obj a) ⟶ X.a.obj a := X.str.app a
  let component (Q : Endofunctor.Algebra (globalEndofunctor G)) (a : A) :=
    (hP a).to (pointwiseAlgebra G Q a)
  let morphism (Q : Endofunctor.Algebra (globalEndofunctor G)) : P ⟶ Q :=
    { f :=
        { app := fun a => (component Q a).f
          naturality := by
            intro a b u
            let transport (X : Endofunctor.Algebra (globalEndofunctor G)) :
                Endofunctor.Algebra (pointwiseEndofunctor G a) :=
              ⟨X.a.obj b, G.map ((u, 𝟙 (X.a.obj b)) : (a, X.a.obj b) ⟶ (b, X.a.obj b)) ≫
                strAt X b⟩
            let along (X : Endofunctor.Algebra (globalEndofunctor G)) :
                pointwiseAlgebra G X a ⟶ transport X :=
              { f := X.a.map u
                h := by
                  change G.map ((𝟙 a, X.a.map u) : (a, X.a.obj a) ⟶ (a, X.a.obj b)) ≫
                    (G.map ((u, 𝟙 (X.a.obj b)) : (a, X.a.obj b) ⟶ (b, X.a.obj b)) ≫
                      strAt X b) = strAt X a ≫ X.a.map u
                  rw [← Category.assoc, ← G.map_comp]
                  have hi := X.str.naturality u
                  change G.map ((u, X.a.map u) : (a, X.a.obj a) ⟶ (b, X.a.obj b)) ≫
                    strAt X b = strAt X a ≫ X.a.map u at hi
                  convert hi using 2
                  simp }
            let lifted : transport P ⟶ transport Q :=
              { f := (component Q b).f
                h := by
                  let g : P.a.obj b ⟶ Q.a.obj b := (component Q b).f
                  change G.map ((𝟙 a, g) : (a, P.a.obj b) ⟶ (a, Q.a.obj b)) ≫
                    (G.map ((u, 𝟙 (Q.a.obj b)) : (a, Q.a.obj b) ⟶ (b, Q.a.obj b)) ≫
                      strAt Q b) =
                    (G.map ((u, 𝟙 (P.a.obj b)) : (a, P.a.obj b) ⟶ (b, P.a.obj b)) ≫
                      strAt P b) ≫ g
                  have hh := (component Q b).h
                  change G.map ((𝟙 b, g) : (b, P.a.obj b) ⟶ (b, Q.a.obj b)) ≫
                    strAt Q b = strAt P b ≫ g at hh
                  rw [Category.assoc, ← hh, ← Category.assoc, ← Category.assoc,
                    ← G.map_comp, ← G.map_comp]
                  simp }
            have he := (hP a).hom_ext (along P ≫ lifted) (component Q a ≫ along Q)
            exact congrArg Endofunctor.Algebra.Hom.f he }
      h := by
        apply NatTrans.ext
        funext a
        exact (component Q a).h }
  refine IsInitial.ofUniqueHom morphism ?_
  intro Q g
  apply Endofunctor.Algebra.Hom.ext
  apply NatTrans.ext
  funext a
  let ga : pointwiseAlgebra G P a ⟶ pointwiseAlgebra G Q a :=
    { f := g.f.app a
      h := NatTrans.congr_app g.h a }
  exact congrArg Endofunctor.Algebra.Hom.f ((hP a).hom_ext ga (component Q a))

end OMA.S_mo_512584

open OMA.S_mo_512584 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_512584.main) := by
  intro h
  have H := (h (Fin 2) C F M).mp ⟨globalInitial⟩
  exact not_pointwiseInitial (H 0)
