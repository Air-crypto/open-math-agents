import Mathlib

/-!
Conjecture 1.1 of Ambrosi and de Gaay Fortman, On the topology of real
algebraic stacks, arXiv:2504.02720. The conjecture compares total ordinary
mod-two Betti numbers of the topological real locus of a separated real
Deligne–Mumford stack of finite type and of its complex inertia locus.

A finite type separated Deligne–Mumford stack has an affine étale atlas.
The relation is affine since its map to the square of the atlas is finite
(the diagonal is proper and unramified). The affine groupoid below is
specified on all real test algebras. Complex points have the topology of
pointwise evaluation. The real locus is the orbit space of descent
cocycles, and the inertia locus is the orbit space of loops. These are the
point-space presentations of the authors' companion paper, arXiv:2504.02760.
We also allow the usual finite group quotient presentation directly.

Ordinary homology may be computed by singular chains or by characteristic
cells of a homotopy equivalent finite Hausdorff cell space. A geometric
facet contributes one mod two to the coefficient of the cell that it maps
onto by a reparametrization. Standard simplices are available in all dimensions.
-/


namespace RealDMPresentations

/-- The graph of composition is written in order of application. -/
structure PointGroupoid (U A : Type) where
  src : A → U
  tgt : A → U
  unit : U → A
  inv : A → A
  comp : A → A → A → Prop
  src_unit : ∀ x, src (unit x) = x
  tgt_unit : ∀ x, tgt (unit x) = x
  src_inv : ∀ a, src (inv a) = tgt a
  tgt_inv : ∀ a, tgt (inv a) = src a
  composable : ∀ a b, tgt a = src b ↔ ∃! c, comp a b c
  endpoints : ∀ {a b c}, comp a b c → tgt a = src b ∧ src c = src a ∧ tgt c = tgt b
  unit_left : ∀ a, comp (unit (src a)) a a
  unit_right : ∀ a, comp a (unit (tgt a)) a
  inv_left : ∀ a, comp (inv a) a (unit (tgt a))
  inv_right : ∀ a, comp a (inv a) (unit (src a))
  assoc : ∀ {a b c d e f}, comp a b d → comp b c e → (comp d c f ↔ comp a e f)

structure RealStructure {U A : Type} (C : PointGroupoid U A) where
  obj : U → U
  arr : A → A
  obj_sq : Function.Involutive obj
  arr_sq : Function.Involutive arr
  src_arr : ∀ a, C.src (arr a) = obj (C.src a)
  tgt_arr : ∀ a, C.tgt (arr a) = obj (C.tgt a)
  unit_obj : ∀ x, arr (C.unit x) = C.unit (obj x)
  comp_arr : ∀ {a b c}, C.comp a b c → C.comp (arr a) (arr b) (arr c)

variable {U A : Type}

def InertiaObjects (C : PointGroupoid U A) := {a : A // C.src a = C.tgt a}

/-- A cocycle arrow goes from the conjugate of an object to the object. -/
def DescentObjects (C : PointGroupoid U A) (τ : RealStructure C) :=
  {a : A // C.src a = τ.obj (C.tgt a) ∧ C.comp (τ.arr a) a (C.unit (C.tgt a))}

def inertiaIso (C : PointGroupoid U A) (a b : InertiaObjects C) : Prop :=
  ∃ h k : A, C.comp a.val h k ∧ C.comp h b.val k

def descentIso (C : PointGroupoid U A) (τ : RealStructure C) (a b : DescentObjects C τ) : Prop :=
  ∃ h k : A, C.comp a.val h k ∧ C.comp (τ.arr h) b.val k

abbrev InertiaSpace (C : PointGroupoid U A) := Quot (inertiaIso C)
abbrev DescentSpace (C : PointGroupoid U A) (τ : RealStructure C) := Quot (descentIso C τ)

instance [TopologicalSpace A] (C : PointGroupoid U A) : TopologicalSpace (InertiaObjects C) :=
  inferInstanceAs (TopologicalSpace (Subtype _))
instance [TopologicalSpace A] (C : PointGroupoid U A) (τ : RealStructure C) :
    TopologicalSpace (DescentObjects C τ) := inferInstanceAs (TopologicalSpace (Subtype _))

/-- Affine groupoid in functors of points. The source and target are étale,
and the diagonal is finite, as required for a separated Deligne–Mumford stack.
Functoriality of the composition graph gives a morphism on the fiber product. -/
structure AffineDM where
  U : Type
  A : Type
  [objRing : CommRing U]
  [arrRing : CommRing A]
  [objAlg : Algebra ℝ U]
  [arrAlg : Algebra ℝ A]
  [objFT : Algebra.FiniteType ℝ U]
  [arrFT : Algebra.FiniteType ℝ A]
  s : U →ₐ[ℝ] A
  t : U →ₐ[ℝ] A
  etale_s : s.toRingHom.Etale
  etale_t : t.toRingHom.Etale
  finite_diag : (Algebra.TensorProduct.lift s t (fun _ _ => mul_comm _ _)).toRingHom.Finite
  points (T : Type) [CommRing T] [Algebra ℝ T] :
    PointGroupoid (U →ₐ[ℝ] T) (A →ₐ[ℝ] T)
  src_eq (T : Type) [CommRing T] [Algebra ℝ T] (a : A →ₐ[ℝ] T) :
    (points T).src a = a.comp s
  tgt_eq (T : Type) [CommRing T] [Algebra ℝ T] (a : A →ₐ[ℝ] T) :
    (points T).tgt a = a.comp t
  unit_nat {T S : Type} [CommRing T] [Algebra ℝ T] [CommRing S] [Algebra ℝ S]
      (f : T →ₐ[ℝ] S) (x : U →ₐ[ℝ] T) :
    f.comp ((points T).unit x) = (points S).unit (f.comp x)
  inv_nat {T S : Type} [CommRing T] [Algebra ℝ T] [CommRing S] [Algebra ℝ S]
      (f : T →ₐ[ℝ] S) (a : A →ₐ[ℝ] T) :
    f.comp ((points T).inv a) = (points S).inv (f.comp a)
  comp_nat {T S : Type} [CommRing T] [Algebra ℝ T] [CommRing S] [Algebra ℝ S]
      (f : T →ₐ[ℝ] S) {a b c : A →ₐ[ℝ] T} :
    (points T).comp a b c → (points S).comp (f.comp a) (f.comp b) (f.comp c)

instance (P : AffineDM) : CommRing P.U := P.objRing
instance (P : AffineDM) : CommRing P.A := P.arrRing
instance (P : AffineDM) : Algebra ℝ P.U := P.objAlg
instance (P : AffineDM) : Algebra ℝ P.A := P.arrAlg

noncomputable def complexDescent (P : AffineDM) : RealStructure (P.points ℂ) where
  obj x := Complex.conjAe.toAlgHom.comp x
  arr a := Complex.conjAe.toAlgHom.comp a
  obj_sq _ := by ext; simp
  arr_sq _ := by ext; simp
  src_arr a := by rw [P.src_eq, P.src_eq]; rfl
  tgt_arr a := by rw [P.tgt_eq, P.tgt_eq]; rfl
  unit_obj x := P.unit_nat _ x
  comp_arr := P.comp_nat _

end RealDMPresentations

namespace RealDMPresentations

/-- Polynomial equations for a closed subscheme of finite dimensional affine space. -/
structure AffineEquations where
  Var : Type
  [finiteVar : Fintype Var]
  equations : Set (MvPolynomial Var ℝ)

instance (E : AffineEquations) : Fintype E.Var := E.finiteVar

abbrev AffineEquations.Valued (E : AffineEquations) (T : Type) [CommRing T] [Algebra ℝ T] :=
  {v : E.Var → T // ∀ p ∈ E.equations, MvPolynomial.aeval v p = 0}

noncomputable def AffineEquations.map (E : AffineEquations) {R T : Type}
    [CommRing R] [Algebra ℝ R] [CommRing T] [Algebra ℝ T]
    (f : R →ₐ[ℝ] T) (x : E.Valued R) : E.Valued T :=
  ⟨f ∘ x.val, fun p hp => by
    exact (MvPolynomial.comp_aeval_apply x.val f p).symm.trans (by rw [x.property p hp, map_zero])⟩

/-- A finite étale real group is given by its geometric elements and Galois
involution. These actions are presented by real polynomial coordinate maps. -/
structure FiniteQuotient where
  chart : AffineEquations
  G : Type
  [group : Group G]
  [finiteG : Fintype G]
  σ : G ≃* G
  involutive : Function.Involutive σ
  coord : G → chart.Var → MvPolynomial chart.Var ℝ
  preserves (T : Type) [CommRing T] [Algebra ℝ T] (g : G) (x : chart.Valued T) :
    ∀ p ∈ chart.equations, MvPolynomial.aeval (fun i => MvPolynomial.aeval x.val (coord g i)) p = 0
  identity (T : Type) [CommRing T] [Algebra ℝ T] (x : chart.Valued T) (i : chart.Var) :
    MvPolynomial.aeval x.val (coord 1 i) = x.val i
  multiplication (T : Type) [CommRing T] [Algebra ℝ T] (g h : G)
      (x : chart.Valued T) (i : chart.Var) :
    MvPolynomial.aeval x.val (coord (g * h) i) =
      MvPolynomial.aeval (fun j => MvPolynomial.aeval x.val (coord h j)) (coord g i)
  descends (T : Type) [CommRing T] [Algebra ℝ T] (g : G) (x : chart.Valued T) (i : chart.Var) :
    MvPolynomial.aeval x.val (coord (σ g) i) = MvPolynomial.aeval x.val (coord g i)

instance (P : FiniteQuotient) : Group P.G := P.group
instance (P : FiniteQuotient) : Fintype P.G := P.finiteG

namespace FiniteQuotient

variable (P : FiniteQuotient)

noncomputable def act (g : P.G) (x : P.chart.Valued ℂ) : P.chart.Valued ℂ :=
  ⟨fun i => MvPolynomial.aeval x.val (P.coord g i), P.preserves ℂ g x⟩

abbrev IObj := {q : P.chart.Valued ℂ × P.G // P.act q.2 q.1 = q.1}
abbrev RObj := {q : P.chart.Valued ℂ × P.G //
  P.chart.map Complex.conjAe.toAlgHom q.1 = P.act (P.σ q.2) q.1 ∧ q.2 * P.σ q.2 = 1}

def IRel (x y : P.IObj) : Prop := ∃ h : P.G,
    P.act h x.val.1 = y.val.1 ∧ h * x.val.2 * h⁻¹ = y.val.2

def RRel (x y : P.RObj) : Prop := ∃ h : P.G,
    P.act h x.val.1 = y.val.1 ∧ h * x.val.2 * (P.σ h)⁻¹ = y.val.2

noncomputable def inertiaTop : TopCat := by
  letI : TopologicalSpace P.G := ⊥
  exact TopCat.of (Quot P.IRel)

noncomputable def realTop : TopCat := by
  letI : TopologicalSpace P.G := ⊥
  exact TopCat.of (Quot P.RRel)

end FiniteQuotient

/-- An arbitrary real affine étale presentation, or the polynomial action
presentation of a finite étale real group. -/
inductive Presentation where
  | groupoid (P : AffineDM)
  | quotient (P : FiniteQuotient)

noncomputable def Presentation.realPoints : Presentation → TopCat
  | .groupoid P => by
    letI : TopologicalSpace (P.A →ₐ[ℝ] ℂ) := TopologicalSpace.induced (fun f => (f : P.A → ℂ)) inferInstance
    exact TopCat.of (DescentSpace (P.points ℂ) (complexDescent P))
  | .quotient P => P.realTop

noncomputable def Presentation.inertiaPoints : Presentation → TopCat
  | .groupoid P => by
    letI : TopologicalSpace (P.A →ₐ[ℝ] ℂ) := TopologicalSpace.induced (fun f => (f : P.A → ℂ)) inferInstance
    exact TopCat.of (InertiaSpace (P.points ℂ))
  | .quotient P => P.inertiaTop

end RealDMPresentations
open scoped BigOperators

namespace SmithThomCells

variable (n : ℕ)

abbrev Coordinates := Fin (n + 1) → ℝ

def squareSum (x : Coordinates n) : ℝ := ∑ i, x i ^ 2

abbrev RealSphere := {x : Coordinates n // squareSum n x = 1}

/-- A closed globe is a closed disk in the lower coordinate subspace. -/
abbrev ClosedGlobe (j : Fin (n+1)) := {x : Coordinates n //
  squareSum n x ≤ 1 ∧ ∀ i, j ≤ i → x i = 0}

def putCoord (x : Coordinates n) (j : Fin (n+1)) (a : ℝ) : Coordinates n :=
  fun i => if i = j then a else x i

noncomputable def chartHeight (s : Bool) (x : Coordinates n) : ℝ :=
  if s then Real.sqrt (1 - squareSum n x) else -(Real.sqrt (1 - squareSum n x))

/-- The closed j-ball maps to one of the two closed spherical j-hemispheres. -/
noncomputable def globeChart (j : Fin (n+1)) (s : Bool) : C(ClosedGlobe n j, RealSphere n) where
  toFun x := ⟨putCoord n x.val j (chartHeight n s x.val), by
    have hsum : squareSum n (putCoord n x.val j (chartHeight n s x.val)) =
        squareSum n x.val - (x.val j)^2 + (chartHeight n s x.val)^2 := by
      unfold squareSum
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
        ← Finset.sum_erase_add Finset.univ (fun i => x.val i ^ 2) (Finset.mem_univ j)]
      have h : (∑ i ∈ Finset.univ.erase j, putCoord n x.val j (chartHeight n s x.val) i ^ 2) =
          ∑ i ∈ Finset.univ.erase j, x.val i ^ 2 := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        simp [putCoord, Finset.ne_of_mem_erase hi]
      rw [h]
      simp only [putCoord, if_true]
      ring
    have hheight : (chartHeight n s x.val)^2 = 1 - squareSum n x.val := by
      have h := Real.sq_sqrt (sub_nonneg.mpr x.property.1)
      cases s <;> simpa [chartHeight] using h
    rw [hsum, x.property.2 j le_rfl, hheight]
    ring⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    change Continuous (fun x : ClosedGlobe n j => putCoord n x.val j (chartHeight n s x.val) i)
    by_cases hi : i = j
    · have hsum : Continuous (squareSum n) := by
        unfold squareSum
        fun_prop
      have h : Continuous (fun x : ClosedGlobe n j => Real.sqrt (1-squareSum n x.val)) :=
        (continuous_const.sub (hsum.comp continuous_subtype_val)).sqrt
      subst i
      simp only [putCoord, if_true]
      cases s
      · change Continuous (fun x : ClosedGlobe n j => -(Real.sqrt (1-squareSum n x.val)))
        exact h.neg
      · exact h
    · have h : Continuous (fun x : ClosedGlobe n j => x.val i) :=
        (continuous_apply i).comp continuous_subtype_val
      simpa [putCoord,hi] using h

/-- A lower globe lies in the equator of any globe at a higher coordinate. -/
noncomputable def globeFacet (k j : Fin (n+1)) (hkj : k < j) (s : Bool) :
    C(ClosedGlobe n k, ClosedGlobe n j) where
  toFun x := ⟨(globeChart n k s x).val, (globeChart n k s x).property.le,
    fun i hi => by
      have hki := hkj.trans_le hi
      change putCoord n x.val k (chartHeight n s x.val) i = 0
      simp [putCoord, hki.ne', x.property.2 i hki.le]⟩
  continuous_toFun := (continuous_subtype_val.comp (globeChart n k s).continuous).subtype_mk _

abbrev GlobeDegree := Fin 3 → Fin (n+1)
abbrev GlobeWord := Fin 3 → Bool
abbrev GlobeDisk (d : GlobeDegree n) := (i : Fin 3) → ClosedGlobe n (d i)

/-- The lower chart for a single factor, with its coordinates reinserted
in the original product disk. -/
noncomputable def productFacetDisk (d : GlobeDegree n) (i : Fin 3) (k : Fin (n+1))
    (hk : k < d i) (t : Bool) (x : GlobeDisk n (Function.update d i k)) :
    GlobeDisk n d :=
  fun j => if h : j = i then by
    subst j
    exact globeFacet n k (d i) hk t ⟨(x i).val, by
      simpa only [Function.update_self] using (x i).property⟩
  else ⟨(x j).val, by simpa only [Function.update_of_ne h] using (x j).property⟩

end SmithThomCells

namespace SmithThomCells

/-- Standard geometric cells. The globe product has the usual two
hemisphere facets on each positive-dimensional factor, and simplices
supply the ordinary finite simplicial models. -/
inductive PolyDiskShape where
  | simplex (degree : ℕ)
  | globeProduct (n : ℕ) (degree : GlobeDegree n)

namespace PolyDiskShape

def domain : PolyDiskShape → Type
  | .simplex d => stdSimplex ℝ (Fin (d+1))
  | .globeProduct n d => GlobeDisk n d

instance (p : PolyDiskShape) : TopologicalSpace p.domain := by
  cases p <;> dsimp [domain] <;> infer_instance

def dimension : PolyDiskShape → ℕ
  | .simplex d => d
  | .globeProduct _ d => ∑ i, (d i).val

def interior (p : PolyDiskShape) : p.domain → Prop :=
  match p with
  | .simplex _ => fun x => ∀ i, 0 < x.val i
  | .globeProduct n _ => fun x => ∀ i, squareSum n (x i).val < 1

def Facet : PolyDiskShape → Type
  | .simplex 0 => Empty
  | .simplex (d+1) => Fin (d+2)
  | .globeProduct _ d => {i : Fin 3 // 0 < (d i).val} × Bool

instance (p : PolyDiskShape) : Fintype p.Facet := by
  cases p with
  | simplex d => cases d <;> dsimp [Facet] <;> infer_instance
  | globeProduct => dsimp [Facet]; infer_instance

def previous {n : ℕ} (j : Fin (n+1)) : Fin (n+1) := ⟨j.val-1, (Nat.sub_le _ _).trans_lt j.isLt⟩

def facetShape (p : PolyDiskShape) : p.Facet → PolyDiskShape :=
  match p with
  | .simplex 0 => Empty.elim
  | .simplex (d+1) => fun _ => .simplex d
  | .globeProduct n d => fun f =>
    .globeProduct n (Function.update d f.1.val (previous (d f.1.val)))

noncomputable def faceMap (p : PolyDiskShape) (f : p.Facet) :
    (p.facetShape f).domain → p.domain :=
  match p with
  | .simplex 0 => Empty.elim f
  | .simplex (_d+1) => fun x => stdSimplex.map (Fin.succAbove f) x
  | .globeProduct n d =>
    productFacetDisk n d f.1 (previous (d f.1)) (by have h := f.1.property; change (d f.1).val - 1 < (d f.1).val; omega) f.2

end PolyDiskShape

/-- A finite collection of actual characteristic charts. Interior
coordinates give the open cells, and the listed facets come from the
geometric disk shapes. The characteristic maps agree on facets after
the listed reparametrizations. -/
structure FiniteCellModel (X : Type) [TopologicalSpace X] where
  Cell : Type
  fintypeCell : Fintype Cell
  shape : Cell → PolyDiskShape
  chart (c : Cell) : C((shape c).domain, X)
  covers (x : X) : ∃ (c : Cell) (p : (shape c).domain),
    (shape c).interior p ∧ chart c p = x
  internalsInjective (c : Cell) :
    Set.InjOn (chart c) {p | (shape c).interior p}
  internalsDisjoint (c d : Cell) (p : (shape c).domain) (q : (shape d).domain) :
    (shape c).interior p → (shape d).interior q → chart c p = chart d q → c = d
  lowerCell (c : Cell) : (shape c).Facet → Cell
  lowerReparam (c : Cell) (f : (shape c).Facet) :
    ((shape c).facetShape f).domain ≃ₜ (shape (lowerCell c f)).domain
  lowerInterior (c : Cell) (f : (shape c).Facet) (p : ((shape c).facetShape f).domain) :
    ((shape c).facetShape f).interior p ↔ (shape (lowerCell c f)).interior (lowerReparam c f p)
  lowerAgreement (c : Cell) (f : (shape c).Facet) (p : ((shape c).facetShape f).domain) :
    chart c ((shape c).faceMap f p) = chart (lowerCell c f) (lowerReparam c f p)

instance {X : Type} [TopologicalSpace X] (M : FiniteCellModel X) : Fintype M.Cell :=
  M.fintypeCell

namespace FiniteCellModel

open Topology

def disjointChart {X : Type} [TopologicalSpace X] (M : FiniteCellModel X) :
    (Σ c : M.Cell, (M.shape c).domain) → X := fun p => M.chart p.1 p.2

/-- The summed mod-two cellular differential, with one contribution from each
actual geometric facet. -/
noncomputable def boundary {X : Type} [TopologicalSpace X] (M : FiniteCellModel X) :
    (M.Cell → ZMod 2) →ₗ[ZMod 2] (M.Cell → ZMod 2) := by
  classical
  let coefficient (target source : M.Cell) : ZMod 2 :=
    ∑ f : (M.shape source).Facet, if M.lowerCell source f = target then 1 else 0
  exact Matrix.toLin' (fun a b => coefficient a b)

/-- Total mod-two cellular Betti number, using the entire finite grading. -/
noncomputable def totalBetti {X : Type} [TopologicalSpace X] (M : FiniteCellModel X) : ℕ :=
  let d := M.boundary
  Module.finrank (ZMod 2) (d.ker ⧸ d.range.comap d.ker.subtype)

end FiniteCellModel

end SmithThomCells

namespace RealDMPresentations

open SmithThomCells

/-- Two presentations for computing ordinary mod-two Betti numbers. The singular complex is available on every space. A cellular
presentation uses a finite Hausdorff cell space and a homotopy equivalence
to the specified space. -/
inductive HomologyModel (X : TopCat.{0}) where
  | singular
  | cellular (Y : TopCat.{0}) (hausdorff : T2Space Y)
      (equiv : ContinuousMap.HomotopyEquiv X Y) (cells : FiniteCellModel Y)

/-- Total ordinary cohomology dimension over all degrees. Over a field, the
universal coefficient theorem identifies degreewise singular cohomology with
the dual of homology. A finite cellular chain complex and its dual have the
same total homology dimension. -/
noncomputable def HomologyModel.totalDimension {X : TopCat.{0}} :
    HomologyModel X → Cardinal.{0}
  | .singular => Cardinal.sum fun i : ℕ =>
      Module.rank (ZMod 2) (Module.Dual (ZMod 2) (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) i).obj
        (ModuleCat.of (ZMod 2) (ZMod 2))).obj X))
  | .cellular _ _ _ cells => (cells.totalBetti : Cardinal)

/-- Conjecture 1.1 of Ambrosi and de Gaay Fortman. Over the field with two
elements the total cohomology dimension of a finite-homology-type space is
its total homology dimension. Both loci carry the coarse point-space topology. -/
def SmithThom : Prop :=
  ∀ (P : Presentation) (realModel : HomologyModel P.realPoints)
      (inertiaModel : HomologyModel P.inertiaPoints),
    realModel.totalDimension ≤ inertiaModel.totalDimension

end RealDMPresentations

namespace OMA.S_arxiv_2504_02720

theorem main : RealDMPresentations.SmithThom := by sorry

end OMA.S_arxiv_2504_02720
