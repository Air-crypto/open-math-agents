import OMAStatements.S_arxiv_2504_02720
import Mathlib


namespace SmithThomCells

variable (n : ℕ)

theorem continuous_squareSum : Continuous (squareSum n) := by
  unfold squareSum
  fun_prop

theorem squareSum_putCoord (x : Coordinates n) (j : Fin (n+1)) (a : ℝ) :
    squareSum n (putCoord n x j a) = squareSum n x - (x j)^2 + a^2 := by
  unfold squareSum
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
    ← Finset.sum_erase_add Finset.univ (fun i => x i ^ 2) (Finset.mem_univ j)]
  have h : (∑ i ∈ Finset.univ.erase j, putCoord n x j a i ^ 2) =
      ∑ i ∈ Finset.univ.erase j, x i ^ 2 := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    simp [putCoord, Finset.ne_of_mem_erase hi]
  rw [h]
  simp only [putCoord, if_true]
  ring

theorem chartHeight_square (s : Bool) {x : Coordinates n} (hx : squareSum n x ≤ 1) :
    (chartHeight n s x)^2 = 1 - squareSum n x := by
  have h := Real.sq_sqrt (sub_nonneg.mpr hx)
  cases s <;> simpa [chartHeight] using h

theorem globeChart_higher_zero (j : Fin (n+1)) (s : Bool) (x : ClosedGlobe n j)
    (i : Fin (n+1)) (hi : j < i) : (globeChart n j s x).val i = 0 := by
  change putCoord n x.val j (chartHeight n s x.val) i = 0
  simp [putCoord, hi.ne', x.property.2 i hi.le]

theorem closedGlobe_compact (j : Fin (n+1)) :
    IsCompact {x : Coordinates n | squareSum n x ≤ 1 ∧ ∀ i, j ≤ i → x i = 0} := by
  have hcube : IsCompact (Set.pi Set.univ (fun _ : Fin (n+1) => Set.Icc (-1 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  apply hcube.of_isClosed_subset
  · refine (isClosed_le (continuous_squareSum n) continuous_const).inter ?_
    have he : {x : Coordinates n | ∀ i, j ≤ i → x i = 0} =
        ⋂ i : {i : Fin (n+1) // j ≤ i}, {x : Coordinates n | x i.val = 0} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h i => h _ i.property, fun h i hi => h ⟨i,hi⟩⟩
    change IsClosed {x : Coordinates n | ∀ i, j ≤ i → x i = 0}
    rw [he]
    exact isClosed_iInter fun i => isClosed_eq (continuous_apply i.val) continuous_const
  · intro x hx
    simp only [Set.mem_pi, Set.mem_univ, true_implies]
    intro i
    change -1 ≤ x i ∧ x i ≤ 1
    have hi : x i ^ 2 ≤ squareSum n x :=
      Finset.single_le_sum (f := fun l => x l ^ 2) (fun l _ => sq_nonneg (x l)) (Finset.mem_univ i)
    constructor <;> nlinarith [hx.1,hi]

instance (j : Fin (n+1)) : CompactSpace (ClosedGlobe n j) :=
  isCompact_iff_compactSpace.mp (closedGlobe_compact n j)

namespace PolyDiskShape

instance (p : PolyDiskShape) : CompactSpace p.domain := by
  cases p <;> dsimp [domain] <;> infer_instance

theorem previous_lt {n : ℕ} {j : Fin (n+1)} (h : 0 < j.val) : previous j < j := by
  change j.val-1 < j.val
  omega

end PolyDiskShape

namespace FiniteCellModel

open Topology

/-- The topology of the finite charts is their geometric quotient topology. -/
theorem disjointChart_isQuotient {X : Type} [TopologicalSpace X] [T2Space X]
    (M : FiniteCellModel X) : IsQuotientMap M.disjointChart := by
  have hc : Continuous M.disjointChart :=
    continuous_sigma (fun c => (M.chart c).continuous)
  have hs : Function.Surjective M.disjointChart := by
    intro x
    obtain ⟨c,p,_,he⟩ := M.covers x
    exact ⟨⟨c,p⟩,he⟩
  exact hc.isClosedMap.isQuotientMap hc hs

end FiniteCellModel

end SmithThomCells

namespace SmithThomCells

/-- The first coordinate is the direction of every shear. -/
abbrev Fiber := Bool × Bool × Bool × Bool
abbrev Deck := Bool × Bool × Bool

def shear (g : Deck) (v : Fiber) : Fiber :=
  (v.1 ^^ (g.1 && v.2.1) ^^ (g.2.1 && v.2.2.1) ^^ (g.2.2 && v.2.2.2),
    v.2)

def sigma : Fiber → Fiber := shear (true, false, false)

def add (u v : Fiber) : Fiber :=
  (u.1 ^^ v.1, u.2.1 ^^ v.2.1, u.2.2.1 ^^ v.2.2.1, u.2.2.2 ^^ v.2.2.2)

def neutral : Fiber := (false, false, false, false)

def deckAdd (g h : Deck) : Deck :=
  (g.1 ^^ h.1, g.2.1 ^^ h.2.1, g.2.2 ^^ h.2.2)

theorem shear_add : ∀ g : Deck, ∀ u v : Fiber,
    shear g (add u v) = add (shear g u) (shear g v) := by decide

theorem shear_action : ∀ g h : Deck, ∀ v : Fiber,
    shear g (shear h v) = shear (deckAdd g h) v := by decide

theorem shear_zero : ∀ v : Fiber, shear (false, false, false) v = v := by decide

theorem sigma_involutive : ∀ v : Fiber, sigma (sigma v) = v := by decide

theorem shear_sigma : ∀ g : Deck, ∀ v : Fiber, shear g (sigma v) = sigma (shear g v) := by decide

abbrev cocycle (v : Fiber) : Prop := add v (sigma v) = neutral

abbrev cohomologous (u v : Fiber) : Prop :=
  ∃ t : Fiber, u = add v (add t (sigma t))

def representative (v : Fiber) : Fiber := (false, false, v.2.2)

theorem cocycle_iff : ∀ v : Fiber, cocycle v ↔ v.2.1 = false := by decide

theorem representative_classifies : ∀ u v : Fiber,
    cocycle u → cocycle v → (cohomologous u v ↔ representative u = representative v) := by decide

theorem representative_is_cocycle : ∀ v : Fiber, cocycle (representative v) := by decide

theorem representative_surjective : ∀ w : Bool × Bool,
    ∃ v : Fiber, cocycle v ∧ (representative v).2.2 = w := by decide

theorem cocycle_class_fixed : ∀ g : Deck, ∀ v : Fiber,
    cocycle v → cocycle (shear g v) ∧ cohomologous (shear g v) v := by decide

def orbit (v : Fiber) : Finset Fiber := Finset.univ.image fun g : Deck => shear g v

def stabilizer (v : Fiber) : Finset Deck :=
  Finset.univ.filter fun g => shear g v = v

def fullFixed : Finset Fiber := Finset.univ.filter fun v => (orbit v).card = 1

def orbitReps : Finset Fiber := Finset.univ.filter fun v => !v.1

theorem fixed_count : fullFixed.card = 2 := by decide

theorem paired_count : (orbitReps.filter fun v => (orbit v).card = 2).card = 7 := by decide

theorem orbit_description : ∀ v : Fiber, orbit v =
    if v.2 = (false, false, false) then {v} else {v, (!v.1, v.2)} := by decide

theorem stabilizer_size : ∀ v : Fiber,
    (stabilizer v).card = if v.2 = (false, false, false) then 8 else 4 := by decide

def deckProjection (axis : Fin 3) (g : Deck) : Bool × Bool :=
  if axis = 0 then (g.2.1, g.2.2)
  else if axis = 1 then (g.1, g.2.2)
  else (g.1, g.2.1)

def pivot (v : Fiber) : Fin 3 := if v.2.1 then 0 else if v.2.2.1 then 1 else 2

theorem pivot_projection : ∀ v : Fiber, v.2 ≠ (false, false, false) →
    ∀ x : Bool × Bool, ∃ g : Deck, (g ∈ stabilizer v ∧ deckProjection (pivot v) g = x) ∧
      ∀ h : Deck, h ∈ stabilizer v → deckProjection (pivot v) h = x → h = g := by
  decide

theorem betti_upper_strict (n : ℕ) (hn : 7 ≤ n) :
    2 * (n+1)^3 + 14 * (n+1)^2 < 4 * (n+1)^3 := by
  have h : 14 < 2 * (n+1) := by omega
  calc
    2 * (n+1)^3 + 14 * (n+1)^2 < 2 * (n+1)^3 + (2 * (n+1)) * (n+1)^2 := by
      gcongr
    _ = 4 * (n+1)^3 := by ring

end SmithThomCells

open scoped BigOperators

namespace SmithThomCells

variable (n : ℕ)

def coordinatePairing (x y : Coordinates n) : ℝ := ∑ i, x i * y i

/-- Real and imaginary coordinates of a point of the complex quadric. -/
def Quadric := {z : Coordinates n × Coordinates n //
  squareSum n z.1 - squareSum n z.2 = 1 ∧ coordinatePairing n z.1 z.2 = 0}

instance : TopologicalSpace (Quadric n) := inferInstanceAs (TopologicalSpace (Subtype _))

theorem squareSum_nonneg (x : Coordinates n) : 0 ≤ squareSum n x := by
  unfold squareSum
  positivity

theorem squareSum_smul (a : ℝ) (x : Coordinates n) :
    squareSum n (a • x) = a^2 * squareSum n x := by
  unfold squareSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  change (a * x i)^2 = a^2 * (x i)^2
  ring

theorem pairing_smul_both (a b : ℝ) (x y : Coordinates n) :
    coordinatePairing n (a • x) (b • y) = (a*b) * coordinatePairing n x y := by
  unfold coordinatePairing
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  change (a * x i) * (b * y i) = (a*b) * (x i * y i)
  ring

theorem quadric_real_norm_pos (z : Quadric n) : 0 < squareSum n z.val.1 := by
  have hp := z.property.1
  have hy := squareSum_nonneg n z.val.2
  linarith

noncomputable def realScale (t : ℝ) (z : Quadric n) : ℝ :=
  Real.sqrt ((1 + t^2 * squareSum n z.val.2) / squareSum n z.val.1)

noncomputable def contractImaginary (t : ℝ) (z : Quadric n) : Quadric n :=
  ⟨(realScale n t z • z.val.1, t • z.val.2), by
    change squareSum n (realScale n t z • z.val.1) - squareSum n (t • z.val.2) = 1 ∧
      coordinatePairing n (realScale n t z • z.val.1) (t • z.val.2) = 0
    constructor
    · rw [squareSum_smul, squareSum_smul, realScale, Real.sq_sqrt]
      · rw [div_mul_cancel₀ _ (quadric_real_norm_pos n z).ne']
        ring
      · exact div_nonneg (add_nonneg zero_le_one (mul_nonneg (sq_nonneg t)
          (squareSum_nonneg n z.val.2))) (quadric_real_norm_pos n z).le
    · rw [pairing_smul_both, z.property.2, mul_zero]⟩

def antipodal (z : Quadric n) : Quadric n :=
  ⟨(-z.val.1, -z.val.2), by
    change squareSum n (-z.val.1) - squareSum n (-z.val.2) = 1 ∧
      coordinatePairing n (-z.val.1) (-z.val.2) = 0
    rw [← neg_one_smul ℝ z.val.1, ← neg_one_smul ℝ z.val.2]
    simpa only [squareSum_smul, pairing_smul_both, neg_sq, one_pow, one_mul, neg_mul_neg] using
      z.property⟩

theorem contractImaginary_antipodal (t : ℝ) (z : Quadric n) :
    contractImaginary n t (antipodal n z) = antipodal n (contractImaginary n t z) := by
  have hs (x : Coordinates n) : squareSum n (-x) = squareSum n x := by
    rw [← neg_one_smul ℝ x, squareSum_smul]
    ring
  have he : realScale n t (antipodal n z) = realScale n t z := by
    unfold realScale antipodal
    rw [hs, hs]
  apply Subtype.ext
  change (realScale n t (antipodal n z) • (-z.val.1), t • (-z.val.2)) =
    (-(realScale n t z • z.val.1), -(t • z.val.2))
  rw [he, smul_neg, smul_neg]

theorem contractImaginary_one (z : Quadric n) : contractImaginary n 1 z = z := by
  have he : realScale n 1 z = 1 := by
    have hv : 1 + squareSum n z.val.2 = squareSum n z.val.1 := by
      linarith [z.property.1]
    unfold realScale
    rw [one_pow, one_mul, hv, div_self (quadric_real_norm_pos n z).ne', Real.sqrt_one]
  apply Subtype.ext
  change (realScale n 1 z • z.val.1, (1 : ℝ) • z.val.2) = z.val
  rw [he, one_smul, one_smul]

theorem contractImaginary_zero_imaginary (z : Quadric n) :
    (contractImaginary n 0 z).val.2 = 0 := by
  change (0 : ℝ) • z.val.2 = 0
  exact zero_smul ℝ _

theorem contractImaginary_real_fixed (t : ℝ) (z : Quadric n) (hy : z.val.2 = 0) :
    contractImaginary n t z = z := by
  have hsy : squareSum n z.val.2 = 0 := by simp [hy, squareSum]
  have hx : squareSum n z.val.1 = 1 := by linarith [z.property.1]
  have hs : realScale n t z = 1 := by simp [realScale, hsy, hx]
  apply Subtype.ext
  change (realScale n t z • z.val.1, t • z.val.2) = z.val
  rw [hs, one_smul]
  exact Prod.ext rfl (by simp [hy])

theorem continuous_contractImaginary :
    Continuous (fun tz : ℝ × Quadric n => contractImaginary n tz.1 tz.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun tz : ℝ × Quadric n =>
    (realScale n tz.1 tz.2 • tz.2.val.1, tz.1 • tz.2.val.2))
  have hx : Continuous (fun tz : ℝ × Quadric n => tz.2.val.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have hy : Continuous (fun tz : ℝ × Quadric n => tz.2.val.2) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
  have ht : Continuous (fun tz : ℝ × Quadric n => tz.1) := continuous_fst
  have hs : Continuous (fun tz : ℝ × Quadric n => realScale n tz.1 tz.2) := by
    unfold realScale
    apply Continuous.sqrt
    exact (continuous_const.add ((ht.pow 2).mul ((continuous_squareSum n).comp hy))).div
      ((continuous_squareSum n).comp hx) (fun z => (quadric_real_norm_pos n z.2).ne')
  exact (hs.smul hx).prodMk (ht.smul hy)

/-- The complex points of the affine unit quadric with their analytic topology. -/
abbrev ComplexQuadric := {z : Fin (n + 1) → ℂ // ∑ i, z i ^ 2 = 1}

theorem complexEquation_iff (z : Fin (n + 1) → ℂ) :
    (∑ i, z i ^ 2) = 1 ↔
      squareSum n (fun i => (z i).re) - squareSum n (fun i => (z i).im) = 1 ∧
      coordinatePairing n (fun i => (z i).re) (fun i => (z i).im) = 0 := by
  have hRe : (∑ i, z i ^ 2).re =
      squareSum n (fun i => (z i).re) - squareSum n (fun i => (z i).im) := by
    simp [squareSum, Complex.re_sum, pow_two, Complex.mul_re, Finset.sum_sub_distrib]
  have hIm : (∑ i, z i ^ 2).im =
      2 * coordinatePairing n (fun i => (z i).re) (fun i => (z i).im) := by
    simp only [coordinatePairing, Complex.im_sum, pow_two, Complex.mul_im,
      Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  constructor
  · intro h
    rw [h] at hRe hIm
    simp only [Complex.one_re, Complex.one_im] at hRe hIm
    exact ⟨hRe.symm, by linarith⟩
  · rintro ⟨h₁,h₂⟩
    apply Complex.ext
    · simp [hRe, h₁]
    · simp [hIm, h₂]

/-- The real and imaginary coordinate model agrees with the analytic quadric. -/
def complexCoordinates : ComplexQuadric n ≃ₜ Quadric n where
  toFun z := ⟨(fun i => (z.val i).re, fun i => (z.val i).im),
    (complexEquation_iff n z.val).mp z.property⟩
  invFun z := ⟨fun i => ⟨z.val.1 i, z.val.2 i⟩,
    (complexEquation_iff n _).mpr z.property⟩
  left_inv z := by apply Subtype.ext; funext i; cases z.val i; rfl
  right_inv z := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_pi fun i => Complex.continuous_re.comp
      ((continuous_apply i).comp continuous_subtype_val)).prodMk
      (continuous_pi fun i => Complex.continuous_im.comp
        ((continuous_apply i).comp continuous_subtype_val))
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    have hr : Continuous (fun z : Quadric n => z.val.1 i) :=
      (continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)
    have hi : Continuous (fun z : Quadric n => z.val.2 i) :=
      (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)
    change Continuous (fun z : Quadric n =>
      Complex.equivRealProdCLM.symm (z.val.1 i, z.val.2 i))
    exact Complex.equivRealProdCLM.symm.continuous.comp (hr.prodMk hi)


open scoped unitInterval

def realInclusion : C(RealSphere n, Quadric n) where
  toFun x := ⟨(x.val, 0), by
    change squareSum n x.val - squareSum n 0 = 1 ∧ coordinatePairing n x.val 0 = 0
    rw [x.property]
    simp [squareSum, coordinatePairing]⟩
  continuous_toFun := by
    exact (continuous_subtype_val.prodMk continuous_const).subtype_mk _

noncomputable def retractReal : C(Quadric n, RealSphere n) where
  toFun z := ⟨(contractImaginary n 0 z).val.1, by
    have h := (contractImaginary n 0 z).property.1
    rwa [contractImaginary_zero_imaginary, show squareSum n 0 = 0 by simp [squareSum], sub_zero] at h⟩
  continuous_toFun := by
    have h : Continuous (fun z : Quadric n => contractImaginary n 0 z) :=
      (continuous_contractImaginary n).comp (continuous_const.prodMk continuous_id)
    exact (continuous_fst.comp (continuous_subtype_val.comp h)).subtype_mk _

noncomputable def contractionHomotopy :
    ((realInclusion n).comp (retractReal n)).Homotopy (ContinuousMap.id (Quadric n)) where
  toFun p := contractImaginary n (p.1 : ℝ) p.2
  continuous_toFun :=
    (continuous_contractImaginary n).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  map_zero_left z := by
    apply Subtype.ext
    exact Prod.ext rfl (contractImaginary_zero_imaginary n z)
  map_one_left z := contractImaginary_one n z

theorem retractReal_inclusion (x : RealSphere n) : retractReal n (realInclusion n x) = x := by
  apply Subtype.ext
  exact congrArg (fun z : Quadric n => z.val.1)
    (contractImaginary_real_fixed n 0 (realInclusion n x) rfl)

/-- The complex analytic quadric strongly retracts onto its real sphere. -/
noncomputable def quadricHomotopyEquiv : ContinuousMap.HomotopyEquiv (Quadric n) (RealSphere n) where
  toFun := retractReal n
  invFun := realInclusion n
  left_inv := ⟨contractionHomotopy n⟩
  right_inv := by
    have h : (retractReal n).comp (realInclusion n) = ContinuousMap.id (RealSphere n) :=
      ContinuousMap.ext (retractReal_inclusion n)
    rw [h]

end SmithThomCells



namespace SmithThomCells

open Topology
open scoped unitInterval

variable {G X Y : Type*} [Group G] [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G X] [MulAction G Y]

abbrev OrbitQuotient (G X : Type*) [Group G] [MulAction G X] :=
  Quotient (MulAction.orbitRel G X)

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem map_orbitRel (f : X → Y) (hf : ∀ g : G, ∀ x, f (g • x) = g • f x) :
    ∀ ⦃a b : X⦄, MulAction.orbitRel G X a b → MulAction.orbitRel G Y (f a) (f b) := by
  intro a b h
  obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
  apply MulAction.orbitRel_apply.mpr
  exact MulAction.mem_orbit_iff.mpr ⟨g, by rw [← hf, hg]⟩

def descendMap (f : C(X,Y)) (hf : ∀ g : G, ∀ x, f (g • x) = g • f x) :
    C(OrbitQuotient G X, OrbitQuotient G Y) where
  toFun := Quotient.map f (map_orbitRel f hf)
  continuous_toFun := by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    exact continuous_quotient_mk'.comp f.continuous

variable [ContinuousConstSMul G X]

/-- A homotopy equivariant at every time descends to the orbit spaces. -/
def descendHomotopy {f₀ f₁ : C(X,Y)}
    (hf₀ : ∀ g : G, ∀ x, f₀ (g • x) = g • f₀ x)
    (hf₁ : ∀ g : G, ∀ x, f₁ (g • x) = g • f₁ x)
    (H : f₀.Homotopy f₁)
    (hH : ∀ (t : I) (g : G) (x : X), H (t,g • x) = g • H (t,x)) :
    (descendMap f₀ hf₀).Homotopy (descendMap f₁ hf₁) := by
  let result (p : I × OrbitQuotient G X) : OrbitQuotient G Y :=
    Quotient.map (fun x => H (p.1,x)) (map_orbitRel _ (hH p.1)) p.2
  have hid : IsOpenQuotientMap (id : I → I) :=
    { continuous := continuous_id
      isOpenMap := IsOpenMap.id
      surjective := Function.surjective_id }
  have hq := hid.prodMap (MulAction.isOpenQuotientMap_quotientMk (Γ := G) (T := X))
  refine { toFun := result
           continuous_toFun := ?_
           map_zero_left := ?_
           map_one_left := ?_ }
  · apply hq.isQuotientMap.continuous_iff.mpr
    exact continuous_quotient_mk'.comp H.continuous
  · intro q
    induction q using Quotient.inductionOn
    exact congrArg (Quotient.mk (MulAction.orbitRel G Y)) (H.map_zero_left _)
  · intro q
    induction q using Quotient.inductionOn
    exact congrArg (Quotient.mk (MulAction.orbitRel G Y)) (H.map_one_left _)

end SmithThomCells

namespace SmithThomCells

open scoped unitInterval

structure DeckGroup where
  bits : Deck
  deriving DecidableEq, Fintype

instance : Group DeckGroup where
  mul g h := ⟨deckAdd g.bits h.bits⟩
  one := ⟨(false, false, false)⟩
  inv g := g
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul_cancel := by decide

instance : MulAction DeckGroup Fiber where
  smul g v := shear g.bits v
  one_smul := shear_zero
  mul_smul g h v := (shear_action g.bits h.bits v).symm

instance : ContinuousConstSMul DeckGroup Fiber where
  continuous_const_smul _ := continuous_of_discreteTopology

def coordinateSign (g : DeckGroup) (i : Fin 3) : Bool :=
  if i = 0 then g.bits.1 else if i = 1 then g.bits.2.1 else g.bits.2.2

theorem coordinateSign_one : ∀ i, coordinateSign 1 i = false := by decide

theorem coordinateSign_mul : ∀ g h i,
    coordinateSign (g*h) i = (coordinateSign g i ^^ coordinateSign h i) := by decide

theorem antipodal_involutive (n : ℕ) (z : Quadric n) :
    antipodal n (antipodal n z) = z := by
  apply Subtype.ext
  exact Prod.ext (neg_neg _) (neg_neg _)

theorem continuous_antipodal (n : ℕ) : Continuous (antipodal n) := by
  apply Continuous.subtype_mk
  exact (continuous_fst.comp continuous_subtype_val).neg.prodMk
    (continuous_snd.comp continuous_subtype_val).neg

def signQuadric (n : ℕ) (s : Bool) (z : Quadric n) : Quadric n :=
  if s then antipodal n z else z

theorem signQuadric_action (n : ℕ) (s t : Bool) (z : Quadric n) :
    signQuadric n (s ^^ t) z = signQuadric n s (signQuadric n t z) := by
  cases s <;> cases t <;> simp [signQuadric, antipodal_involutive]

theorem continuous_signQuadric (n : ℕ) (s : Bool) : Continuous (signQuadric n s) := by
  cases s
  · exact continuous_id
  · exact continuous_antipodal n

abbrev QuadricCover (n : ℕ) := Fin 3 → Quadric n

instance (n : ℕ) : MulAction DeckGroup (QuadricCover n) where
  smul g z i := signQuadric n (coordinateSign g i) (z i)
  one_smul z := by
    funext i
    change signQuadric n (coordinateSign 1 i) (z i) = z i
    rw [coordinateSign_one]
    rfl
  mul_smul g h z := by
    funext i
    change signQuadric n (coordinateSign (g*h) i) (z i) =
      signQuadric n (coordinateSign g i) (signQuadric n (coordinateSign h i) (z i))
    rw [coordinateSign_mul]
    exact signQuadric_action n _ _ _

instance (n : ℕ) : ContinuousConstSMul DeckGroup (QuadricCover n) where
  continuous_const_smul g := continuous_pi fun i =>
    (continuous_signQuadric n (coordinateSign g i)).comp (continuous_apply i)

variable (n : ℕ)

abbrev ComplexInertiaModel := OrbitQuotient DeckGroup (QuadricCover n × Fiber)

noncomputable def contractCover : C(I × (QuadricCover n × Fiber), QuadricCover n × Fiber) where
  toFun p := (fun i => contractImaginary n p.1 (p.2.1 i), p.2.2)
  continuous_toFun := by
    apply Continuous.prodMk
    · apply continuous_pi
      intro i
      have hi : Continuous (fun p : I × (QuadricCover n × Fiber) => p.2.1 i) :=
        (continuous_apply i).comp (continuous_fst.comp continuous_snd)
      have ht : Continuous (fun p : I × (QuadricCover n × Fiber) => (p.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      exact (continuous_contractImaginary n).comp (ht.prodMk hi)
    · exact continuous_snd.comp continuous_snd

theorem contractCover_equivariant (t : I) (g : DeckGroup) (p : QuadricCover n × Fiber) :
    contractCover n (t,g • p) = g • contractCover n (t,p) := by
  refine Prod.ext ?_ rfl
  funext i
  change contractImaginary n t (signQuadric n (coordinateSign g i) (p.1 i)) =
    signQuadric n (coordinateSign g i) (contractImaginary n t (p.1 i))
  cases coordinateSign g i
  · rfl
  · exact contractImaginary_antipodal n (t : ℝ) (p.1 i)

noncomputable def coverEndpoint : C(QuadricCover n × Fiber, QuadricCover n × Fiber) :=
  (contractCover n).comp ⟨fun x => (0,x), continuous_const.prodMk continuous_id⟩

noncomputable def coverHomotopy :
    (coverEndpoint n).Homotopy (ContinuousMap.id (QuadricCover n × Fiber)) where
  toFun := contractCover n
  continuous_toFun := (contractCover n).continuous
  map_zero_left _ := rfl
  map_one_left p := Prod.ext (funext fun i => contractImaginary_one n (p.1 i)) rfl

noncomputable def inertiaHomotopy :
    (descendMap (coverEndpoint n) (contractCover_equivariant n 0)).Homotopy
      (descendMap (ContinuousMap.id (QuadricCover n × Fiber)) (fun _ _ => rfl)) :=
  descendHomotopy (contractCover_equivariant n 0) (fun _ _ => rfl)
    (coverHomotopy n) (contractCover_equivariant n)

theorem coverEndpoint_real (z : QuadricCover n × Fiber) (i : Fin 3) :
    (((coverEndpoint n z).1 i).val).2 = 0 := contractImaginary_zero_imaginary n (z.1 i)

theorem coverHomotopy_real_fixed (t : I) (z : QuadricCover n × Fiber)
    (hz : ∀ i, ((z.1 i).val).2 = 0) : coverHomotopy n (t,z) = z :=
  Prod.ext (funext fun i => contractImaginary_real_fixed n t (z.1 i) (hz i)) rfl


/-- Complex conjugation on the coordinates of the quadric. -/
def conjugateQuadric (z : Quadric n) : Quadric n :=
  ⟨(z.val.1, -z.val.2), by
    change squareSum n z.val.1 - squareSum n (-z.val.2) = 1 ∧
      coordinatePairing n z.val.1 (-z.val.2) = 0
    have hx : squareSum n (-z.val.2) = squareSum n z.val.2 := by
      rw [← neg_one_smul ℝ z.val.2, squareSum_smul]
      ring
    have hp : coordinatePairing n z.val.1 (-z.val.2) = 0 := by
      rw [← neg_one_smul ℝ z.val.2, ← one_smul ℝ z.val.1, pairing_smul_both,
        z.property.2, mul_zero]
    exact ⟨hx.symm ▸ z.property.1, hp⟩⟩

/-- A real orbit of the antipodal action cannot have purely imaginary lifts. -/
theorem conjugateQuadric_ne_antipodal (z : Quadric n) :
    conjugateQuadric n z ≠ antipodal n z := by
  intro h
  have hx : z.val.1 = -z.val.1 := congrArg (fun q : Quadric n => q.val.1) h
  have hzero : z.val.1 = 0 := by
    funext i
    have hh := congrFun hx i
    change z.val.1 i = -(z.val.1 i) at hh
    change z.val.1 i = 0
    linarith
  have hpos := quadric_real_norm_pos n z
  simp [hzero, squareSum] at hpos

theorem conjugateQuadric_eq_self_iff (z : Quadric n) :
    conjugateQuadric n z = z ↔ z.val.2 = 0 := by
  constructor
  · intro h
    have hy : -z.val.2 = z.val.2 := congrArg (fun q : Quadric n => q.val.2) h
    funext i
    have hh := congrFun hy i
    change -(z.val.2 i) = z.val.2 i at hh
    change z.val.2 i = 0
    linarith
  · intro h
    apply Subtype.ext
    exact Prod.ext rfl (by change -z.val.2 = z.val.2; simp [h])

theorem real_lifts_iff (z : QuadricCover n) :
    (∃ g : DeckGroup, (fun i => conjugateQuadric n (z i)) = g • z) ↔
      ∀ i, (z i).val.2 = 0 := by
  constructor
  · rintro ⟨g, hg⟩ i
    have hi := congrFun hg i
    change conjugateQuadric n (z i) = signQuadric n (coordinateSign g i) (z i) at hi
    cases hs : coordinateSign g i
    · apply (conjugateQuadric_eq_self_iff n _).mp
      simpa [signQuadric, hs] using hi
    · exact (conjugateQuadric_ne_antipodal n (z i)
        (by simpa [signQuadric, hs] using hi)).elim
  · intro h
    refine ⟨1, ?_⟩
    rw [one_smul]
    funext i
    exact (conjugateQuadric_eq_self_iff n _).mpr (h i)

end SmithThomCells


namespace SmithThomCells


/-- Elements of the semidirect product V ⋊ Γ acting on Q³ through the sign part. -/
abbrev StackElement := Fiber × Deck

def deckNeutral : Deck := (false, false, false)

def elementMul (x y : StackElement) : StackElement :=
  (add x.1 (shear x.2 y.1), deckAdd x.2 y.2)

def elementInv (x : StackElement) : StackElement :=
  (shear x.2 x.1, x.2)

def elementSigma (x : StackElement) : StackElement := (sigma x.1, x.2)

def elementConjugate (x y : StackElement) : StackElement :=
  elementMul (elementMul x y) (elementInv x)

def elementTwist (x y : StackElement) : StackElement :=
  elementMul (elementMul x y) (elementInv (elementSigma x))

theorem fiber_add_assoc (u v w : Fiber) : add (add u v) w = add u (add v w) := by
  simp [add]

theorem fiber_add_comm (u v : Fiber) : add u v = add v u := by
  simp [add, Bool.xor_comm]

theorem fiber_add_zero : ∀ v : Fiber, add v neutral = v := by decide

theorem fiber_add_self : ∀ v : Fiber, add v v = neutral := by decide

theorem deck_add_zero : ∀ g : Deck, deckAdd g deckNeutral = g := by decide

theorem deck_add_self : ∀ g : Deck, deckAdd g g = deckNeutral := by decide

theorem elementSigma_mul (x y : StackElement) :
    elementSigma (elementMul x y) = elementMul (elementSigma x) (elementSigma y) := by
  apply Prod.ext
  · change sigma (add x.1 (shear x.2 y.1)) = add (sigma x.1) (shear x.2 (sigma y.1))
    change shear (true,false,false) (add x.1 (shear x.2 y.1)) = _
    rw [shear_add]
    exact congrArg (add (sigma x.1)) (shear_sigma x.2 y.1).symm
  · rfl

theorem element_neutral_conjugate (x : StackElement) (v : Fiber) :
      elementConjugate x (v, deckNeutral) = (shear x.2 v, deckNeutral) := by
  apply Prod.ext
  · change add (add x.1 (shear x.2 v)) (shear (deckAdd x.2 deckNeutral) (shear x.2 x.1)) = _
    rw [deck_add_zero, shear_action, deck_add_self, show shear deckNeutral x.1 = x.1 from shear_zero x.1,
      fiber_add_comm x.1 (shear x.2 v), fiber_add_assoc, fiber_add_self, fiber_add_zero]
  · change deckAdd (deckAdd x.2 deckNeutral) x.2 = deckNeutral
    rw [deck_add_zero, deck_add_self]

theorem element_neutral_twist (x : StackElement) (v : Fiber) :
      elementTwist x (v, deckNeutral) = (add (shear x.2 v) (add x.1 (sigma x.1)), deckNeutral) := by
  apply Prod.ext
  · change add (add x.1 (shear x.2 v))
      (shear (deckAdd x.2 deckNeutral) (shear x.2 (sigma x.1))) = _
    rw [deck_add_zero, shear_action, deck_add_self,
      show shear deckNeutral (sigma x.1) = sigma x.1 from shear_zero (sigma x.1),
      fiber_add_comm x.1 (shear x.2 v), fiber_add_assoc]
  · change deckAdd (deckAdd x.2 deckNeutral) x.2 = deckNeutral
    rw [deck_add_zero, deck_add_self]

theorem element_neutral_cocycle :
    ∀ v : Fiber,
      elementMul (v, deckNeutral) (elementSigma (v, deckNeutral)) = (neutral,deckNeutral) ↔
        cocycle v := by
  decide

/-- Once the sign part is excluded by the quadric equation, real labels have
exactly the four displayed representatives. -/
theorem element_neutral_twist_orbits :
    ∀ u v : Fiber, cocycle u → cocycle v →
      ((∃ x : StackElement, elementTwist x (u,deckNeutral) = (v,deckNeutral)) ↔
        representative u = representative v) := by
  intro u v hu hv
  rw [← representative_classifies u v hu hv]
  constructor
  · rintro ⟨x, hx⟩
    rw [element_neutral_twist] at hx
    have hfirst := congrArg Prod.fst hx
    obtain ⟨hcu, hcu'⟩ := cocycle_class_fixed x.2 u hu
    have he := (representative_classifies (shear x.2 u) u hcu hu).mp hcu'
    have hv' : cohomologous v (shear x.2 u) := ⟨x.1, hfirst.symm⟩
    have hve := (representative_classifies v (shear x.2 u) hv hcu).mp hv'
    exact (representative_classifies u v hu hv).mpr (hve.trans he).symm
  · intro huv
    have h := (representative_classifies u v hu hv).mp huv
    obtain ⟨t, ht⟩ := (representative_classifies v u hv hu).mpr h.symm
    refine ⟨(t,deckNeutral), ?_⟩
    rw [element_neutral_twist]
    exact Prod.ext (by change add (shear deckNeutral u) (add t (sigma t)) = v
                       rw [show shear deckNeutral u = u from shear_zero u, ← ht]) rfl

theorem add_cancel_right : ∀ u v : Fiber, add (add u v) v = u := by decide

/-- A representative's twisted centralizer projects onto all deck transformations. -/
theorem element_real_deck_full :
    ∀ v : Fiber, cocycle v → ∀ g : Deck,
      ∃ w : Fiber, elementTwist (w,g) (v,deckNeutral) = (v,deckNeutral) := by
  intro v hv g
  obtain ⟨_, t, ht⟩ := cocycle_class_fixed g v hv
  refine ⟨t, ?_⟩
  rw [element_neutral_twist]
  exact Prod.ext (by change add (shear g v) (add t (sigma t)) = v
                     rw [ht, add_cancel_right]) rfl

/-- Inertia stabilizers act through exactly the ordinary shear stabilizer. -/
theorem element_complex_deck_image :
    ∀ v : Fiber, ∀ g : Deck,
      (∃ w : Fiber, elementConjugate (w,g) (v,deckNeutral) = (v,deckNeutral)) ↔
        g ∈ stabilizer v := by
  intro v g
  constructor
  · rintro ⟨x,hx⟩
    rw [element_neutral_conjugate] at hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.fst hx⟩
  · intro h
    refine ⟨neutral, ?_⟩
    rw [element_neutral_conjugate]
    exact Prod.ext (Finset.mem_filter.mp h).2 rfl


theorem deck_add_assoc (u v w : Deck) : deckAdd (deckAdd u v) w = deckAdd u (deckAdd v w) := by
  simp [deckAdd]

theorem deck_add_comm (u v : Deck) : deckAdd u v = deckAdd v u := by
  simp [deckAdd, Bool.xor_comm]

theorem element_mul_assoc (x y z : StackElement) :
    elementMul (elementMul x y) z = elementMul x (elementMul y z) := by
  apply Prod.ext
  · change add (add x.1 (shear x.2 y.1)) (shear (deckAdd x.2 y.2) z.1) =
      add x.1 (shear x.2 (add y.1 (shear y.2 z.1)))
    rw [shear_add, shear_action, fiber_add_assoc]
  · exact deck_add_assoc x.2 y.2 z.2

theorem element_one_mul (x : StackElement) : elementMul (neutral,deckNeutral) x = x := by
  apply Prod.ext
  · change add neutral (shear deckNeutral x.1) = x.1
    rw [show shear deckNeutral x.1 = x.1 from shear_zero x.1, fiber_add_comm, fiber_add_zero]
  · change deckAdd deckNeutral x.2 = x.2
    rw [deck_add_comm, deck_add_zero]

theorem element_mul_one (x : StackElement) : elementMul x (neutral,deckNeutral) = x := by
  apply Prod.ext
  · change add x.1 (shear x.2 neutral) = x.1
    have hz : ∀ g : Deck, shear g neutral = neutral := by decide
    rw [hz, fiber_add_zero]
  · exact deck_add_zero x.2

theorem element_inv_mul (x : StackElement) : elementMul (elementInv x) x = (neutral,deckNeutral) := by
  apply Prod.ext
  · change add (shear x.2 x.1) (shear x.2 x.1) = neutral
    exact fiber_add_self _
  · exact deck_add_self x.2

theorem elementSigma_involutive (x : StackElement) :
    elementSigma (elementSigma x) = x := Prod.ext (sigma_involutive x.1) rfl

/-- The checked semidirect product underlying the finite étale real group. -/
structure StackGroup where
  element : StackElement
  deriving DecidableEq, Fintype

instance : Group StackGroup where
  mul u v := ⟨elementMul u.element v.element⟩
  one := ⟨(neutral,deckNeutral)⟩
  inv u := ⟨elementInv u.element⟩
  mul_assoc u v w := congrArg StackGroup.mk (element_mul_assoc u.element v.element w.element)
  one_mul u := congrArg StackGroup.mk (element_one_mul u.element)
  mul_one u := congrArg StackGroup.mk (element_mul_one u.element)
  inv_mul_cancel u := congrArg StackGroup.mk (element_inv_mul u.element)

def descentGroupAutomorphism : StackGroup ≃* StackGroup where
  toFun u := ⟨elementSigma u.element⟩
  invFun u := ⟨elementSigma u.element⟩
  left_inv u := congrArg StackGroup.mk (elementSigma_involutive u.element)
  right_inv u := congrArg StackGroup.mk (elementSigma_involutive u.element)
  map_mul' u v := congrArg StackGroup.mk (elementSigma_mul u.element v.element)

end SmithThomCells


namespace SmithThomCells

variable (n : ℕ)

theorem coordinateSign_detect : ∀ g : DeckGroup,
    (∀ i, coordinateSign g i = false) → g = 1 := by decide

theorem antipodal_ne_self (z : Quadric n) : antipodal n z ≠ z := by
  intro h
  have he : -z.val.1 = z.val.1 := congrArg (fun q : Quadric n => q.val.1) h
  have hz : z.val.1 = 0 := by
    funext i
    have hi := congrFun he i
    change -(z.val.1 i) = z.val.1 i at hi
    change z.val.1 i = 0
    linarith
  have hp := quadric_real_norm_pos n z
  simp [hz,squareSum] at hp

theorem deck_free (z : QuadricCover n) (g : DeckGroup) (h : g • z = z) : g = 1 := by
  apply coordinateSign_detect
  intro i
  have hi := congrFun h i
  change signQuadric n (coordinateSign g i) (z i) = z i at hi
  cases hs : coordinateSign g i
  · rfl
  · exact (antipodal_ne_self n (z i) (by simpa [signQuadric,hs] using hi)).elim

theorem real_deck_neutral (z : QuadricCover n) (g : DeckGroup)
    (h : (fun i => conjugateQuadric n (z i)) = g • z) : g = 1 := by
  apply coordinateSign_detect
  intro i
  have hi := congrFun h i
  change conjugateQuadric n (z i) = signQuadric n (coordinateSign g i) (z i) at hi
  cases hs : coordinateSign g i
  · rfl
  · exact (conjugateQuadric_ne_antipodal n (z i)
      (by simpa [signQuadric, hs] using hi)).elim

/-- Point and stabilizer before quotienting in the complex inertia groupoid. -/
abbrev InertiaObject :=
  {q : QuadricCover n × StackElement // (⟨q.2.2⟩ : DeckGroup) • q.1 = q.1}

theorem inertia_neutral (q : InertiaObject n) : q.val.2.2 = deckNeutral :=
  congrArg DeckGroup.bits (deck_free n q.val.1 ⟨q.val.2.2⟩ q.property)

def inertiaObjects : InertiaObject n ≃ₜ (QuadricCover n × Fiber) where
  toFun q := (q.val.1, q.val.2.1)
  invFun p := ⟨(p.1,(p.2,deckNeutral)), one_smul _ _⟩
  left_inv q := by
    apply Subtype.ext
    exact Prod.ext rfl (Prod.ext rfl (inertia_neutral n q).symm)
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_fst.comp continuous_snd).comp continuous_subtype_val)
  continuous_invFun := (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).subtype_mk _

/-- The real descent equation and the Galois cocycle condition in the affine action groupoid. -/
abbrev RealObject :=
  {q : QuadricCover n × StackElement //
    (fun i => conjugateQuadric n (q.1 i)) = (⟨q.2.2⟩ : DeckGroup) • q.1 ∧
    elementMul q.2 (elementSigma q.2) = (neutral,deckNeutral)}

abbrev RealCover := {p : QuadricCover n // ∀ i, (p i).val.2 = 0}
abbrev CocycleFiber := {v : Fiber // cocycle v}

theorem real_neutral (q : RealObject n) : q.val.2.2 = deckNeutral :=
  congrArg DeckGroup.bits (real_deck_neutral n q.val.1 ⟨q.val.2.2⟩ q.property.1)

theorem real_cocycle (q : RealObject n) : cocycle q.val.2.1 := by
  have he : (q.val.2.1,deckNeutral) = q.val.2 :=
    Prod.ext rfl (real_neutral n q).symm
  apply (element_neutral_cocycle q.val.2.1).mp
  exact he.symm ▸ q.property.2

def realObjects : RealObject n ≃ₜ (RealCover n × CocycleFiber) where
  toFun q := (⟨q.val.1,(real_lifts_iff n _).mp ⟨_,q.property.1⟩⟩,
    ⟨q.val.2.1,real_cocycle n q⟩)
  invFun p := ⟨(p.1.val,(p.2.val,deckNeutral)),
    ⟨by
       change (fun i => conjugateQuadric n (p.1.val i)) = (1 : DeckGroup) • p.1.val
       rw [one_smul]
       exact funext fun i => (conjugateQuadric_eq_self_iff n _).mpr (p.1.property i),
     (element_neutral_cocycle p.2.val).mpr p.2.property⟩⟩
  left_inv q := by
    apply Subtype.ext
    exact Prod.ext rfl (Prod.ext rfl (real_neutral n q).symm)
  right_inv _ := rfl
  continuous_toFun :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (((continuous_fst.comp continuous_snd).comp continuous_subtype_val).subtype_mk _)
  continuous_invFun :=
    ((continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_subtype_val.comp continuous_snd).prodMk continuous_const)).subtype_mk _

end SmithThomCells

namespace SmithThomCells

open Topology

variable (n : ℕ)

theorem real_cover_stable (g : DeckGroup) (p : RealCover n) :
    ∀ i, (((g • p.val) i).val).2 = 0 := by
  intro i
  change (signQuadric n (coordinateSign g i) (p.val i)).val.2 = 0
  cases h : coordinateSign g i
  · exact p.property i
  · change -(p.val i).val.2 = 0
    simp [p.property i]

instance : MulAction DeckGroup (RealCover n) where
  smul g p := ⟨g • p.val, real_cover_stable n g p⟩
  one_smul p := by apply Subtype.ext; exact one_smul _ _
  mul_smul g h p := by apply Subtype.ext; exact mul_smul g h p.val

instance : ContinuousConstSMul DeckGroup (RealCover n) where
  continuous_const_smul g := ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _

abbrev RealBase := OrbitQuotient DeckGroup (RealCover n)

abbrev CohomologyClass := Bool × Bool

def labelClass (v : CocycleFiber) : CohomologyClass := (representative v.val).2.2

theorem labelClass_surjective : Function.Surjective labelClass := by
  intro w
  obtain ⟨v,hv,he⟩ := representative_surjective w
  exact ⟨⟨v,hv⟩,he⟩

def realObjectRelation (x y : RealObject n) : Prop :=
  ∃ h : StackElement, (⟨h.2⟩ : DeckGroup) • x.val.1 = y.val.1 ∧
    elementTwist h x.val.2 = y.val.2

def realObjectMap (q : RealObject n) : RealBase n × CohomologyClass :=
  let p := realObjects n q
  (Quotient.mk (MulAction.orbitRel DeckGroup (RealCover n)) p.1, labelClass p.2)

theorem realObjectMap_openQuotient : IsOpenQuotientMap (realObjectMap n) := by
  have hL : IsOpenQuotientMap labelClass :=
    { continuous := continuous_of_discreteTopology
      isOpenMap := fun _ _ => isOpen_discrete _
      surjective := labelClass_surjective }
  exact (MulAction.isOpenQuotientMap_quotientMk.prodMap hL).comp
    (realObjects n).isOpenQuotientMap

theorem rep_eq_of_label_eq (u v : CocycleFiber) (h : labelClass u = labelClass v) :
    representative u.val = representative v.val :=
  Prod.ext rfl (Prod.ext rfl h)

theorem realObjectRelation_iff (x y : RealObject n) :
    realObjectRelation n x y ↔ realObjectMap n x = realObjectMap n y := by
  have hx : x.val.2 = (x.val.2.1,deckNeutral) := Prod.ext rfl (real_neutral n x)
  have hy : y.val.2 = (y.val.2.1,deckNeutral) := Prod.ext rfl (real_neutral n y)
  constructor
  · rintro ⟨w,hw,hlabel⟩
    apply Prod.ext
    · exact (Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr
        ⟨⟨w.2⟩, Subtype.ext hw⟩))).symm
    · rw [hx,hy] at hlabel
      exact congrArg (fun v : Fiber => v.2.2)
        ((element_neutral_twist_orbits _ _ (real_cocycle n x) (real_cocycle n y)).mp
          ⟨w,hlabel⟩)
  · intro h
    have hbase := congrArg Prod.fst h
    have hlabel := congrArg Prod.snd h
    have horb := MulAction.orbitRel_apply.mp (Quotient.exact (s := MulAction.orbitRel
      DeckGroup (RealCover n)) hbase.symm)
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp horb
    have hbase' : g • x.val.1 = y.val.1 :=
      congrArg (fun p : RealCover n => p.val) hg
    obtain ⟨hcs,hshare⟩ := cocycle_class_fixed g.bits x.val.2.1 (real_cocycle n x)
    have he : representative (shear g.bits x.val.2.1) = representative x.val.2.1 :=
      (representative_classifies _ _ hcs (real_cocycle n x)).mp hshare
    have hre := (rep_eq_of_label_eq (realObjects n x).2 (realObjects n y).2 hlabel)
    obtain ⟨u,hu⟩ := (representative_classifies y.val.2.1 (shear g.bits x.val.2.1)
      (real_cocycle n y) hcs).mpr (hre.symm.trans he.symm)
    refine ⟨(u,g.bits),hbase',?_⟩
    rw [hx,hy,element_neutral_twist]
    exact Prod.ext hu.symm rfl

/-- The relation is defined by the real twisted groupoid, and the proven fiber criterion
gives a compact way to state the quotient topology. -/
def realCoarseSetoid : Setoid (RealObject n) where
  r := realObjectRelation n
  iseqv := by
    constructor
    · intro x; exact (realObjectRelation_iff n x x).mpr rfl
    · intro x y h
      exact (realObjectRelation_iff n y x).mpr ((realObjectRelation_iff n x y).mp h).symm
    · intro x y z h₁ h₂
      exact (realObjectRelation_iff n x z).mpr
        (((realObjectRelation_iff n x y).mp h₁).trans ((realObjectRelation_iff n y z).mp h₂))

def realCoarseMap : Quotient (realCoarseSetoid n) → RealBase n × CohomologyClass :=
  Quotient.lift (realObjectMap n) (fun x y h => (realObjectRelation_iff n x y).mp h)

theorem realCoarseMap_homeomorph : IsHomeomorph (realCoarseMap n) := by
  apply isHomeomorph_iff_isQuotientMap_injective.mpr
  constructor
  · apply (isQuotientMap_quotient_mk' (s := realCoarseSetoid n)).of_comp_iff.mp
    exact (realObjectMap_openQuotient n).isQuotientMap
  · intro x y
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    intro h
    exact Quotient.sound ((realObjectRelation_iff n _ _).mpr h)


def inertiaObjectRelation (x y : InertiaObject n) : Prop :=
  ∃ h : StackElement, (⟨h.2⟩ : DeckGroup) • x.val.1 = y.val.1 ∧
    elementConjugate h x.val.2 = y.val.2

def inertiaObjectMap (q : InertiaObject n) : ComplexInertiaModel n :=
  Quotient.mk (MulAction.orbitRel DeckGroup (QuadricCover n × Fiber)) (inertiaObjects n q)

theorem inertiaObjectMap_openQuotient : IsOpenQuotientMap (inertiaObjectMap n) :=
  MulAction.isOpenQuotientMap_quotientMk.comp (inertiaObjects n).isOpenQuotientMap

theorem inertiaObjectRelation_iff (x y : InertiaObject n) :
    inertiaObjectRelation n x y ↔ inertiaObjectMap n x = inertiaObjectMap n y := by
  have hx : x.val.2 = (x.val.2.1,deckNeutral) := Prod.ext rfl (inertia_neutral n x)
  have hy : y.val.2 = (y.val.2.1,deckNeutral) := Prod.ext rfl (inertia_neutral n y)
  constructor
  · rintro ⟨w,hw,hlabel⟩
    rw [hx,hy, element_neutral_conjugate] at hlabel
    exact (Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr
      ⟨(⟨w.2⟩ : DeckGroup), Prod.ext hw (congrArg Prod.fst hlabel)⟩))).symm
  · intro h
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp
      (Quotient.exact (s := MulAction.orbitRel DeckGroup (QuadricCover n × Fiber)) h.symm))
    refine ⟨(neutral,g.bits),congrArg Prod.fst hg,?_⟩
    rw [hx,hy,element_neutral_conjugate]
    exact Prod.ext (congrArg Prod.snd hg) rfl

def inertiaCoarseSetoid : Setoid (InertiaObject n) where
  r := inertiaObjectRelation n
  iseqv := by
    constructor
    · intro x; exact (inertiaObjectRelation_iff n x x).mpr rfl
    · intro x y h
      exact (inertiaObjectRelation_iff n y x).mpr ((inertiaObjectRelation_iff n x y).mp h).symm
    · intro x y z h₁ h₂
      exact (inertiaObjectRelation_iff n x z).mpr
        (((inertiaObjectRelation_iff n x y).mp h₁).trans ((inertiaObjectRelation_iff n y z).mp h₂))

def inertiaCoarseMap : Quotient (inertiaCoarseSetoid n) → ComplexInertiaModel n :=
  Quotient.lift (inertiaObjectMap n) (fun x y h => (inertiaObjectRelation_iff n x y).mp h)

theorem inertiaCoarseMap_homeomorph : IsHomeomorph (inertiaCoarseMap n) := by
  apply isHomeomorph_iff_isQuotientMap_injective.mpr
  constructor
  · apply (isQuotientMap_quotient_mk' (s := inertiaCoarseSetoid n)).of_comp_iff.mp
    exact (inertiaObjectMap_openQuotient n).isQuotientMap
  · intro x y
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    intro h
    exact Quotient.sound ((inertiaObjectRelation_iff n _ _).mpr h)

end SmithThomCells


namespace SmithThomCells

open scoped unitInterval

variable (n : ℕ)

abbrev RetractedInertia := OrbitQuotient DeckGroup (RealCover n × Fiber)

def parallelInclude : C(RealCover n × Fiber, QuadricCover n × Fiber) where
  toFun p := (p.1.val,p.2)
  continuous_toFun := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd

noncomputable def parallelRetract : C(QuadricCover n × Fiber, RealCover n × Fiber) where
  toFun p := (⟨(coverEndpoint n p).1,coverEndpoint_real n p⟩,p.2)
  continuous_toFun :=
    ((continuous_fst.comp (coverEndpoint n).continuous).subtype_mk _).prodMk continuous_snd

theorem parallelInclude_equivariant (g : DeckGroup) (p : RealCover n × Fiber) :
    parallelInclude n (g • p) = g • parallelInclude n p := rfl

theorem parallelRetract_equivariant (g : DeckGroup) (p : QuadricCover n × Fiber) :
    parallelRetract n (g • p) = g • parallelRetract n p := by
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg Prod.fst (contractCover_equivariant n 0 g p)
  · rfl

noncomputable def orbitInclude : C(RetractedInertia n, ComplexInertiaModel n) :=
  descendMap (parallelInclude n) (parallelInclude_equivariant n)

noncomputable def orbitRetract : C(ComplexInertiaModel n, RetractedInertia n) :=
  descendMap (parallelRetract n) (parallelRetract_equivariant n)

theorem orbitRetract_include :
    (orbitRetract n).comp (orbitInclude n) = ContinuousMap.id (RetractedInertia n) := by
  ext p
  induction p using Quotient.inductionOn with
  | _ p =>
    apply congrArg (Quotient.mk (MulAction.orbitRel DeckGroup (RealCover n × Fiber)))
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst (coverHomotopy_real_fixed n 0
        (parallelInclude n p) p.1.property)
    · rfl

noncomputable def inertiaRetractEquiv :
    ContinuousMap.HomotopyEquiv (ComplexInertiaModel n) (RetractedInertia n) where
  toFun := orbitRetract n
  invFun := orbitInclude n
  left_inv := by
    have hleft : (orbitInclude n).comp (orbitRetract n) =
        descendMap (coverEndpoint n) (contractCover_equivariant n 0) := by
      ext p
      induction p using Quotient.inductionOn
      rfl
    have hright : descendMap (ContinuousMap.id (QuadricCover n × Fiber)) (fun _ _ => rfl) =
        ContinuousMap.id (ComplexInertiaModel n) := by
      ext p
      induction p using Quotient.inductionOn
      rfl
    rw [hleft, ← hright]
    exact ⟨inertiaHomotopy n⟩
  right_inv := by rw [orbitRetract_include]

end SmithThomCells

namespace SmithThomCells

open scoped BigOperators

variable (n : ℕ)

theorem globeChart_on_boundary (j : Fin (n+1)) (s : Bool) (x : ClosedGlobe n j) :
    (globeChart n j s x).val j = 0 ↔ squareSum n x.val = 1 := by
  change putCoord n x.val j (chartHeight n s x.val) j = 0 ↔ _
  rw [show putCoord n x.val j (chartHeight n s x.val) j = chartHeight n s x.val from by simp [putCoord]]
  constructor
  · intro h
    have hs := chartHeight_square n s x.property.1
    rw [h] at hs
    linarith
  · intro h
    cases s <;> simp [chartHeight, h]

theorem globeChart_same_boundary (j : Fin (n+1)) (x : ClosedGlobe n j)
    (h : squareSum n x.val = 1) :
    globeChart n j true x = globeChart n j false x := by
  apply Subtype.ext
  funext i
  change putCoord n x.val j (chartHeight n true x.val) i =
    putCoord n x.val j (chartHeight n false x.val) i
  simp [chartHeight,h]

/-- Forget the top coordinate to recover the disk parameter. -/
def dropTop (j : Fin (n+1)) (x : RealSphere n) (hx : ∀ i, j < i → x.val i = 0) :
    ClosedGlobe n j :=
  ⟨putCoord n x.val j 0, by
    constructor
    · rw [squareSum_putCoord, x.property]
      nlinarith [sq_nonneg (x.val j)]
    · intro i hj
      rcases hj.eq_or_lt with he | hl
      · simp [putCoord, he]
      · simp [putCoord, hl.ne', hx i hl]⟩

theorem dropTop_globeChart (j : Fin (n+1)) (s : Bool) (x : ClosedGlobe n j) :
    dropTop n j (globeChart n j s x) (globeChart_higher_zero n j s x) = x := by
  apply Subtype.ext
  funext i
  change putCoord n (putCoord n x.val j (chartHeight n s x.val)) j 0 i = x.val i
  by_cases hi : i = j
  · subst i
    simpa [putCoord] using (x.property.2 j le_rfl).symm
  · simp [putCoord,hi]

theorem globeChart_dropTop (j : Fin (n+1)) (x : RealSphere n)
    (hx : ∀ i, j < i → x.val i = 0) :
    globeChart n j (decide (0 ≤ x.val j)) (dropTop n j x hx) = x := by
  apply Subtype.ext
  funext i
  change putCoord n (putCoord n x.val j 0) j
    (chartHeight n (decide (0 ≤ x.val j)) (putCoord n x.val j 0)) i = x.val i
  by_cases hi : i = j
  · subst i
    have he : 1 - squareSum n (putCoord n x.val j 0) = (x.val j)^2 := by
      rw [squareSum_putCoord, x.property]
      ring
    rw [show putCoord n (putCoord n x.val j 0) j
        (chartHeight n (decide (0 ≤ x.val j)) (putCoord n x.val j 0)) j =
        chartHeight n (decide (0 ≤ x.val j)) (putCoord n x.val j 0) from by simp [putCoord]]
    unfold chartHeight
    rw [he, Real.sqrt_sq_eq_abs]
    by_cases h : 0 ≤ x.val j
    · simp [h, abs_of_nonneg h]
    · simp [h, abs_of_neg (lt_of_not_ge h)]
  · simp [putCoord,hi]

/-- The closed globes cover the sphere, with an explicit choice at the last coordinate. -/
theorem globeChart_cover (x : RealSphere n) :
    ∃ (j : Fin (n+1)) (s : Bool) (z : ClosedGlobe n j), globeChart n j s z = x := by
  have hx : ∀ i, Fin.last n < i → x.val i = 0 := by
    intro i hi
    exact (not_lt_of_ge (Fin.le_last i) hi).elim
  exact ⟨Fin.last n, _, dropTop n _ x hx, globeChart_dropTop n _ x hx⟩


theorem globeFacet_boundary (k j : Fin (n+1)) (hkj : k < j) (s : Bool)
    (x : ClosedGlobe n k) : squareSum n (globeFacet n k j hkj s x).val = 1 :=
  (globeChart n k s x).property

theorem globeChart_facet (k j : Fin (n+1)) (hkj : k < j) (s t : Bool)
    (x : ClosedGlobe n k) :
    globeChart n j t (globeFacet n k j hkj s x) = globeChart n k s x := by
  let y := globeFacet n k j hkj s x
  have hy := globeFacet_boundary n k j hkj s x
  have h0 : y.val j = 0 := y.property.2 j le_rfl
  apply Subtype.ext
  funext i
  change putCoord n y.val j (chartHeight n t y.val) i = y.val i
  have hh : chartHeight n t y.val = 0 := by
    change squareSum n y.val = 1 at hy
    cases t <;> simp [chartHeight, hy]
  by_cases hi : i=j
  · simpa [putCoord, hi, hh] using h0.symm
  · simp [putCoord, hi]

/-- For successive coordinates, the two signed lower globes cover the complete equator. -/
theorem globeFacet_cover_equator (k j : Fin (n+1)) (hlt : k < j)
    (hkj : k.val+1 = j.val) (x : ClosedGlobe n j) (hx : squareSum n x.val = 1) :
    ∃ (s : Bool) (z : ClosedGlobe n k), (globeFacet n k j hlt s z).val = x.val := by
  let y : RealSphere n := ⟨x.val,hx⟩
  have hy : ∀ i, k < i → y.val i = 0 := by
    intro i hi
    apply x.property.2 i
    change k.val < i.val at hi
    change j.val ≤ i.val
    omega
  refine ⟨decide (0 ≤ y.val k), dropTop n k y hy, ?_⟩
  exact congrArg (fun p : RealSphere n => p.val) (globeChart_dropTop n k y hy)

/-- The interiors of the signed globes are distinguished by the greatest
nonzero coordinate and by its sign. -/
theorem globeChart_interior_label (j : Fin (n+1)) (s : Bool) (x : ClosedGlobe n j)
    (hx : squareSum n x.val < 1) :
    (globeChart n j s x).val j ≠ 0 ∧
      decide (0 ≤ (globeChart n j s x).val j) = s ∧
      ∀ i, j < i → (globeChart n j s x).val i = 0 := by
  refine ⟨fun h => hx.ne ((globeChart_on_boundary n j s x).mp h), ?_,
    globeChart_higher_zero n j s x⟩
  change decide (0 ≤ putCoord n x.val j (chartHeight n s x.val) j) = s
  have hpos : 0 < Real.sqrt (1-squareSum n x.val) := Real.sqrt_pos.2 (sub_pos.mpr hx)
  cases s <;> simp [putCoord, chartHeight, hpos.le, hpos.not_ge]


theorem squareSum_neg (x : Coordinates n) : squareSum n (-x) = squareSum n x := by
  rw [← neg_one_smul ℝ x, squareSum_smul]
  ring

def negateGlobe (j : Fin (n+1)) (x : ClosedGlobe n j) : ClosedGlobe n j :=
  ⟨-x.val, by rw [squareSum_neg]; exact x.property.1, by
    intro i hi
    change -(x.val i) = 0
    rw [x.property.2 i hi, neg_zero]⟩

def negateSphere (x : RealSphere n) : RealSphere n :=
  ⟨-x.val, by rw [squareSum_neg]; exact x.property⟩

theorem globeChart_negate (j : Fin (n+1)) (s : Bool) (x : ClosedGlobe n j) :
    globeChart n j (!s) (negateGlobe n j x) = negateSphere n (globeChart n j s x) := by
  apply Subtype.ext
  funext i
  change putCoord n (-x.val) j (chartHeight n (!s) (-x.val)) i =
    -(putCoord n x.val j (chartHeight n s x.val) i)
  by_cases hi : i=j
  · simp only [putCoord, hi, if_true]
    unfold chartHeight
    rw [squareSum_neg]
    cases s <;> simp
  · simp [putCoord,hi]

/-- Each sphere point belongs to one open hemisphere cell. -/
theorem globeInterior_cover (x : RealSphere n) :
    ∃ (j : Fin (n+1)) (s : Bool) (z : ClosedGlobe n j),
      squareSum n z.val < 1 ∧ globeChart n j s z = x := by
  let support : Finset (Fin (n+1)) := Finset.univ.filter fun i => x.val i ≠ 0
  have hs : support.Nonempty := by
    by_contra! hn
    have hzero (i : Fin (n+1)) : x.val i = 0 := by
      by_contra! hh
      have hm : i ∈ support := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩
      rw [hn] at hm
      exact Finset.notMem_empty i hm
    have he := x.property
    simp [squareSum, hzero] at he
  let j := support.max' hs
  have hj : x.val j ≠ 0 := (Finset.mem_filter.mp (support.max'_mem hs)).2
  have hx : ∀ i, j < i → x.val i = 0 := by
    intro i hi
    by_contra! hne
    exact (not_lt_of_ge (support.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩))) hi
  refine ⟨j, decide (0 ≤ x.val j), dropTop n j x hx, ?_, globeChart_dropTop n j x hx⟩
  change squareSum n (putCoord n x.val j 0) < 1
  rw [squareSum_putCoord, x.property]
  nlinarith [sq_pos_of_ne_zero hj]

/-- Distinct labels cannot describe the same point in the open cells. -/
theorem globeInterior_label_unique (j k : Fin (n+1)) (s t : Bool)
    (x : ClosedGlobe n j) (y : ClosedGlobe n k)
    (hx : squareSum n x.val < 1) (hy : squareSum n y.val < 1)
    (he : globeChart n j s x = globeChart n k t y) : j = k ∧ s = t := by
  obtain ⟨hj,hs,hxzero⟩ := globeChart_interior_label n j s x hx
  obtain ⟨hk,ht,hyzero⟩ := globeChart_interior_label n k t y hy
  have hjk : j ≤ k := by
    apply le_of_not_gt
    intro hl
    exact hj (he.symm ▸ hyzero j hl)
  have hkj : k ≤ j := by
    apply le_of_not_gt
    intro hl
    exact hk (he ▸ hxzero k hl)
  have hk' := le_antisymm hjk hkj
  subst k
  refine ⟨rfl, hs.symm.trans ?_⟩
  rwa [he]

end SmithThomCells



namespace SmithThomCells

variable (n : ℕ)

/-- Characteristic map of a product of three actual hemispheres. -/
noncomputable def productGlobe (d : GlobeDegree n) (s : GlobeWord) :
    C(GlobeDisk n d, RealCover n) where
  toFun x := ⟨fun i => realInclusion n (globeChart n (d i) (s i) (x i)), fun _ => rfl⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact (realInclusion n).continuous.comp
      ((globeChart n (d i) (s i)).continuous.comp (continuous_apply i))

theorem productGlobe_interior_cover (p : RealCover n) :
    ∃ (d : GlobeDegree n) (s : GlobeWord) (x : GlobeDisk n d),
      (∀ i, squareSum n (x i).val < 1) ∧ productGlobe n d s x = p := by
  classical
  let v (i : Fin 3) : RealSphere n := ⟨(p.val i).val.1, by
    have h := (p.val i).property.1
    rwa [p.property i, show squareSum n 0 = 0 by simp [squareSum], sub_zero] at h⟩
  choose d s x hInterior hChart using fun i => globeInterior_cover n (v i)
  refine ⟨d,s,x,hInterior,?_⟩
  apply Subtype.ext
  funext i
  apply Subtype.ext
  change (realInclusion n (globeChart n (d i) (s i) (x i))).val = (p.val i).val
  rw [hChart i]
  exact Prod.ext rfl (p.property i).symm

theorem productGlobe_antipodal (g : DeckGroup) (d : GlobeDegree n) (s : GlobeWord)
    (x : GlobeDisk n d) :
    productGlobe n d (fun i => s i ^^ coordinateSign g i)
      (fun i => if coordinateSign g i then negateGlobe n (d i) (x i) else x i) =
    g • productGlobe n d s x := by
  apply Subtype.ext
  funext i
  change realInclusion n (globeChart n (d i) (s i ^^ coordinateSign g i)
      (if coordinateSign g i then negateGlobe n (d i) (x i) else x i)) =
    signQuadric n (coordinateSign g i) (realInclusion n (globeChart n (d i) (s i) (x i)))
  cases h : coordinateSign g i
  · cases h' : s i <;> rfl
  · have he : (s i ^^ true) = !(s i) := by cases s i <;> decide
    simp only [if_true, he, signQuadric, globeChart_negate]
    apply Subtype.ext
    change (-(globeChart n (d i) (s i) (x i)).val, (0 : Coordinates n)) =
      (-(globeChart n (d i) (s i) (x i)).val, -(0 : Coordinates n))
    simp

theorem productGlobe_interior_labels_unique (d e : GlobeDegree n) (s t : GlobeWord)
    (x : GlobeDisk n d) (y : GlobeDisk n e)
    (hx : ∀ i, squareSum n (x i).val < 1) (hy : ∀ i, squareSum n (y i).val < 1)
    (he : productGlobe n d s x = productGlobe n e t y) :
    d = e ∧ s = t := by
  have h (i : Fin 3) :
      globeChart n (d i) (s i) (x i) = globeChart n (e i) (t i) (y i) := by
    apply Subtype.ext
    exact congrArg (fun p : RealCover n => (p.val i).val.1) he
  exact ⟨funext fun i => (globeInterior_label_unique n _ _ _ _ _ _ (hx i) (hy i) (h i)).1,
    funext fun i => (globeInterior_label_unique n _ _ _ _ _ _ (hx i) (hy i) (h i)).2⟩


theorem globeChart_congr_parameter (j k : Fin (n+1)) (s t : Bool)
    (x : ClosedGlobe n j) (y : ClosedGlobe n k) (hj : j = k) (hs : s = t)
    (hx : x.val = y.val) : globeChart n j s x = globeChart n k t y := by
  subst k
  subst t
  exact congrArg (globeChart n j s) (Subtype.ext hx)

theorem productGlobe_facet (d : GlobeDegree n) (s : GlobeWord) (i : Fin 3)
    (k : Fin (n+1)) (hk : k < d i) (t : Bool)
    (x : GlobeDisk n (Function.update d i k)) :
    productGlobe n d s (productFacetDisk n d i k hk t x) =
      productGlobe n (Function.update d i k) (Function.update s i t) x := by
  apply Subtype.ext
  funext j
  change realInclusion n (globeChart n (d j) (s j) (productFacetDisk n d i k hk t x j)) =
    realInclusion n (globeChart n (Function.update d i k j) (Function.update s i t j) (x j))
  apply congrArg (realInclusion n)
  by_cases h : j = i
  · subst j
    let xi : ClosedGlobe n k := ⟨(x i).val, by
      simpa only [Function.update_self] using (x i).property⟩
    have hxi : productFacetDisk n d i k hk t x i = globeFacet n k (d i) hk t xi := by
      simp [productFacetDisk,xi]
    rw [hxi, globeChart_facet]
    exact globeChart_congr_parameter n _ _ _ _ _ _
      (Function.update_self i k d).symm (Function.update_self i t s).symm rfl
  · exact globeChart_congr_parameter n _ _ _ _ _ _
      (Function.update_of_ne h k d).symm (Function.update_of_ne h t s).symm
      (by simp [productFacetDisk,h])

end SmithThomCells

namespace SmithThomCells

open Topology

variable (n : ℕ)

def deckOfWord (s : GlobeWord) : DeckGroup := ⟨(s 0,s 1,s 2)⟩

theorem coordinateSign_deckOfWord (s : GlobeWord) (i : Fin 3) :
    coordinateSign (deckOfWord s) i = s i := by
  fin_cases i <;> rfl

def noSign : GlobeWord := fun _ => false

def flipProductDisk (g : DeckGroup) (d : GlobeDegree n) (x : GlobeDisk n d) :
    GlobeDisk n d :=
  fun i => if coordinateSign g i then negateGlobe n (d i) (x i) else x i

/-- The coordinate sphere charts on the real quotient, one cell per degree triple. -/
noncomputable def realGlobe (d : GlobeDegree n) : C(GlobeDisk n d, RealBase n) where
  toFun x := Quotient.mk (MulAction.orbitRel DeckGroup (RealCover n)) (productGlobe n d noSign x)
  continuous_toFun := continuous_quotient_mk'.comp (productGlobe n d noSign).continuous

/-- The coordinate sphere charts on the retracted inertia space, one cell per
degree triple and sheet label. -/
noncomputable def inertiaGlobe (d : GlobeDegree n) (v : Fiber) :
    C(GlobeDisk n d, RetractedInertia n) where
  toFun x := Quotient.mk (MulAction.orbitRel DeckGroup (RealCover n × Fiber))
    (productGlobe n d noSign x,v)
  continuous_toFun := continuous_quotient_mk'.comp
    ((productGlobe n d noSign).continuous.prodMk continuous_const)

theorem signedProduct_normalize (d : GlobeDegree n) (s : GlobeWord) (x : GlobeDisk n d) :
    productGlobe n d noSign (flipProductDisk n (deckOfWord s) d x) =
      deckOfWord s • productGlobe n d s x := by
  have he : (fun i => s i ^^ coordinateSign (deckOfWord s) i) = noSign := by
    funext i
    rw [coordinateSign_deckOfWord]
    cases s i <;> rfl
  change productGlobe n d noSign
    (fun i => if coordinateSign (deckOfWord s) i then negateGlobe n (d i) (x i) else x i) =
      deckOfWord s • productGlobe n d s x
  rw [← he]
  exact productGlobe_antipodal n (deckOfWord s) d s x

theorem flipProductDisk_interior (g : DeckGroup) (d : GlobeDegree n) (x : GlobeDisk n d)
    (hx : ∀ i, squareSum n (x i).val < 1) :
    ∀ i, squareSum n (flipProductDisk n g d x i).val < 1 := by
  intro i
  unfold flipProductDisk
  by_cases h : coordinateSign g i
  · simpa [h,negateGlobe,squareSum_neg] using hx i
  · simpa [h] using hx i

theorem inertiaGlobe_interior_cover (q : RetractedInertia n) :
    ∃ (d : GlobeDegree n) (v : Fiber) (x : GlobeDisk n d),
      (∀ i, squareSum n (x i).val < 1) ∧ inertiaGlobe n d v x = q := by
  induction q using Quotient.inductionOn with
  | _ p =>
    obtain ⟨d,s,x,hx,hp⟩ := productGlobe_interior_cover n p.1
    refine ⟨d,deckOfWord s • p.2,flipProductDisk n (deckOfWord s) d x,
      flipProductDisk_interior n _ _ _ hx, ?_⟩
    apply Quotient.sound
    apply MulAction.orbitRel_apply.mpr
    exact MulAction.mem_orbit_iff.mpr ⟨deckOfWord s,
      Prod.ext (by change deckOfWord s • p.1 =
                            productGlobe n d noSign (flipProductDisk n (deckOfWord s) d x)
                   rw [← hp, signedProduct_normalize]) rfl⟩

theorem realGlobe_interior_cover (q : RealBase n) :
    ∃ (d : GlobeDegree n) (x : GlobeDisk n d),
      (∀ i, squareSum n (x i).val < 1) ∧ realGlobe n d x = q := by
  induction q using Quotient.inductionOn with
  | _ p =>
    obtain ⟨d,s,x,hx,hp⟩ := productGlobe_interior_cover n p
    refine ⟨d,flipProductDisk n (deckOfWord s) d x,
      flipProductDisk_interior n _ _ _ hx, ?_⟩
    apply Quotient.sound
    apply MulAction.orbitRel_apply.mpr
    exact MulAction.mem_orbit_iff.mpr ⟨deckOfWord s, by rw [← hp, signedProduct_normalize]⟩

theorem normalized_cell_equiv (d e : GlobeDegree n) (x : GlobeDisk n d) (y : GlobeDisk n e)
    (hx : ∀ i, squareSum n (x i).val < 1) (hy : ∀ i, squareSum n (y i).val < 1)
    (g : DeckGroup) (he : g • productGlobe n d noSign x = productGlobe n e noSign y) :
    d = e ∧ g = 1 := by
  have hflip := productGlobe_antipodal n g d noSign x
  rw [he] at hflip
  have heq := productGlobe_interior_labels_unique n d e _ _ _ _
    (flipProductDisk_interior n g d x hx) hy hflip
  refine ⟨heq.1,coordinateSign_detect g ?_⟩
  intro i
  have hh := congrFun heq.2 i
  simpa [noSign] using hh

theorem inertiaGlobe_interior_labels (d e : GlobeDegree n) (v w : Fiber)
    (x : GlobeDisk n d) (y : GlobeDisk n e)
    (hx : ∀ i, squareSum n (x i).val < 1) (hy : ∀ i, squareSum n (y i).val < 1)
    (h : inertiaGlobe n d v x = inertiaGlobe n e w y) : d = e ∧ v = w := by
  obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp
    (Quotient.exact (s := MulAction.orbitRel DeckGroup (RealCover n × Fiber)) h.symm))
  obtain ⟨hd,hg1⟩ := normalized_cell_equiv n d e x y hx hy g (congrArg Prod.fst hg)
  exact ⟨hd,by simpa [hg1] using congrArg Prod.snd hg⟩

theorem realGlobe_interior_labels (d e : GlobeDegree n) (x : GlobeDisk n d) (y : GlobeDisk n e)
    (hx : ∀ i, squareSum n (x i).val < 1) (hy : ∀ i, squareSum n (y i).val < 1)
    (h : realGlobe n d x = realGlobe n e y) : d = e := by
  obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp
    (Quotient.exact (s := MulAction.orbitRel DeckGroup (RealCover n)) h.symm))
  exact (normalized_cell_equiv n d e x y hx hy g hg).1


theorem flipProductDisk_involution (g : DeckGroup) (d : GlobeDegree n) :
    Function.Involutive (flipProductDisk n g d) := by
  intro x
  funext i
  unfold flipProductDisk
  by_cases h : coordinateSign g i
  · simp only [h, if_true]
    apply Subtype.ext
    exact neg_neg _
  · simp [h]

theorem flipProductDisk_continuous (g : DeckGroup) (d : GlobeDegree n) :
    Continuous (flipProductDisk n g d) := by
  apply continuous_pi
  intro i
  change Continuous (fun p : GlobeDisk n d =>
    if coordinateSign g i then negateGlobe n (d i) (p i) else p i)
  by_cases h : coordinateSign g i
  · simp only [h,if_true]
    exact ((continuous_subtype_val.comp (continuous_apply i)).neg).subtype_mk _
  · simpa [h] using (continuous_apply i :
      Continuous (fun p : GlobeDisk n d => p i))

/-- The positive section reparametrizes the indicated signed facet by a
homeomorphism of its product of disks. -/
noncomputable def normalizedFacetCoordinates (i : Fin 3) (t : Bool) (d : GlobeDegree n) :
    GlobeDisk n d ≃ₜ GlobeDisk n d where
  toFun := flipProductDisk n (deckOfWord (Function.update noSign i t)) d
  invFun := flipProductDisk n (deckOfWord (Function.update noSign i t)) d
  left_inv := flipProductDisk_involution n _ d
  right_inv := flipProductDisk_involution n _ d
  continuous_toFun := flipProductDisk_continuous n _ d
  continuous_invFun := flipProductDisk_continuous n _ d

/-- The actual complex inertia facet attaches in the same sheet for the
negative face and is transported by the axis shear for the positive face. -/
theorem inertiaGlobe_facet (d : GlobeDegree n) (v : Fiber) (i : Fin 3)
    (k : Fin (n+1)) (hk : k < d i) (t : Bool)
    (x : GlobeDisk n (Function.update d i k)) :
    inertiaGlobe n d v (productFacetDisk n d i k hk t x) =
      inertiaGlobe n (Function.update d i k)
        (deckOfWord (Function.update noSign i t) • v)
        (normalizedFacetCoordinates n i t (Function.update d i k) x) := by
  apply Eq.symm
  apply Quotient.sound
  apply MulAction.orbitRel_apply.mpr
  refine MulAction.mem_orbit_iff.mpr ⟨deckOfWord (Function.update noSign i t),?_⟩
  apply Prod.ext
  · change deckOfWord (Function.update noSign i t) •
      productGlobe n d noSign (productFacetDisk n d i k hk t x) =
        productGlobe n (Function.update d i k) noSign
          (flipProductDisk n (deckOfWord (Function.update noSign i t)) _ x)
    rw [productGlobe_facet]
    exact (signedProduct_normalize n _ _ _).symm
  · rfl

/-- Both geometric facets attach to the same real cell. -/
theorem realGlobe_facet (d : GlobeDegree n) (i : Fin 3)
    (k : Fin (n+1)) (hk : k < d i) (t : Bool)
    (x : GlobeDisk n (Function.update d i k)) :
    realGlobe n d (productFacetDisk n d i k hk t x) =
      realGlobe n (Function.update d i k)
        (normalizedFacetCoordinates n i t (Function.update d i k) x) := by
  apply Eq.symm
  apply Quotient.sound
  apply MulAction.orbitRel_apply.mpr
  refine MulAction.mem_orbit_iff.mpr ⟨deckOfWord (Function.update noSign i t),?_⟩
  change deckOfWord (Function.update noSign i t) •
    productGlobe n d noSign (productFacetDisk n d i k hk t x) =
      productGlobe n (Function.update d i k) noSign
        (flipProductDisk n (deckOfWord (Function.update noSign i t)) _ x)
  rw [productGlobe_facet]
  exact (signedProduct_normalize n _ _ _).symm

theorem negativeFacet_sign (i : Fin 3) :
    deckOfWord (Function.update noSign i false) = 1 := by
  apply coordinateSign_detect
  intro j
  rw [coordinateSign_deckOfWord]
  by_cases h : j=i
  · simp [h]
  · simp [Function.update_of_ne h, noSign]

theorem positiveFacet_sign (i j : Fin 3) :
    coordinateSign (deckOfWord (Function.update noSign i true)) j = decide (j=i) := by
  rw [coordinateSign_deckOfWord]
  by_cases h : j=i
  · subst j
    simp
  · simp [noSign, h]

end SmithThomCells


namespace SmithThomCells

open Topology

variable (n : ℕ)

theorem globeChart_injective (j : Fin (n+1)) (s : Bool) :
    Function.Injective (globeChart n j s) := by
  intro x y h
  have hx := dropTop_globeChart n j s x
  have hy := dropTop_globeChart n j s y
  apply Subtype.ext
  rw [← hx, ← hy]
  exact congrArg (fun q : RealSphere n => putCoord n q.val j 0) h

theorem productGlobe_injective (d : GlobeDegree n) (s : GlobeWord) :
    Function.Injective (productGlobe n d s) := by
  intro x y h
  funext i
  apply globeChart_injective n (d i) (s i)
  apply Subtype.ext
  exact congrArg (fun z : RealCover n => (z.val i).val.1) h

theorem inertiaGlobe_interior_injective (d : GlobeDegree n) (v : Fiber) :
    Set.InjOn (inertiaGlobe n d v) {x | ∀ i, squareSum n (x i).val < 1} := by
  intro x hx y hy h
  obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp
    (Quotient.exact (s := MulAction.orbitRel DeckGroup (RealCover n × Fiber)) h.symm))
  have hp : g • productGlobe n d noSign x = productGlobe n d noSign y :=
    congrArg Prod.fst hg
  obtain ⟨_,he⟩ := normalized_cell_equiv n d d x y hx hy g hp
  rw [he, one_smul] at hp
  exact productGlobe_injective n d noSign hp

theorem realGlobe_interior_injective (d : GlobeDegree n) :
    Set.InjOn (realGlobe n d) {x | ∀ i, squareSum n (x i).val < 1} := by
  intro x hx y hy h
  obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp
    (Quotient.exact (s := MulAction.orbitRel DeckGroup (RealCover n)) h.symm))
  obtain ⟨_,he⟩ := normalized_cell_equiv n d d x y hx hy g hg
  rw [he, one_smul] at hg
  exact productGlobe_injective n d noSign hg

theorem quadricRealSubset_closed :
    IsClosed {p : QuadricCover n | ∀ i, (p i).val.2 = 0} := by
  have he : {p : QuadricCover n | ∀ i, (p i).val.2 = 0} =
      ⋂ i : Fin 3, {p : QuadricCover n | (p i).val.2 = 0} := by
    ext q
    simp
  rw [he]
  exact isClosed_iInter fun i => isClosed_eq
    (continuous_snd.comp (continuous_subtype_val.comp (continuous_apply i))) continuous_const

end SmithThomCells

namespace SmithThomCells

open Topology

instance (n : ℕ) : T2Space (Quadric n) :=
  inferInstanceAs (T2Space {z : Coordinates n × Coordinates n //
    squareSum n z.1 - squareSum n z.2 = 1 ∧ coordinatePairing n z.1 z.2 = 0})

theorem compact_realCover (n : ℕ) : IsCompact (Set.univ : Set (RealCover n)) := by
  have hc (v : GlobeDegree n × GlobeWord) :
      IsCompact (Set.range (productGlobe n v.1 v.2)) :=
    isCompact_range (productGlobe n v.1 v.2).continuous
  have he :
      (⋃ v : GlobeDegree n × GlobeWord, Set.range (productGlobe n v.1 v.2)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨d,s,z,_,hz⟩ := productGlobe_interior_cover n x
    exact Set.mem_iUnion.mpr ⟨(d,s),⟨z,hz⟩⟩
  rw [← he]
  exact isCompact_iUnion hc

instance (n : ℕ) : CompactSpace (RealCover n) := ⟨compact_realCover n⟩

theorem realCellSpace_t2 (n : ℕ) : T2Space (RealBase n × CohomologyClass) :=
  inferInstance

theorem inertiaCellSpace_t2 (n : ℕ) : T2Space (RetractedInertia n) :=
  inferInstance

end SmithThomCells

namespace SmithThomCells

open PolyDiskShape

variable (n : ℕ)

abbrev NextFacet (d : GlobeDegree n) := {i : Fin 3 // 0 < (d i).val} × Bool

def loweredDegree (d : GlobeDegree n) (i : Fin 3) : GlobeDegree n :=
  Function.update d i (PolyDiskShape.previous (d i))

theorem normalizedFacet_interior_iff (d : GlobeDegree n) (i : Fin 3) (t : Bool)
    (x : GlobeDisk n d) :
    (∀ j, squareSum n (x j).val < 1) ↔
      ∀ j, squareSum n ((normalizedFacetCoordinates n i t d x) j).val < 1 := by
  constructor
  · exact flipProductDisk_interior n _ d x
  · intro h
    have hp := flipProductDisk_interior n (deckOfWord (Function.update noSign i t)) d
      (normalizedFacetCoordinates n i t d x) h
    exact (normalizedFacetCoordinates n i t d).left_inv x ▸ hp

/-- The four real components with their finite globe cell structures. -/
noncomputable def actualRealCells : FiniteCellModel (RealBase n × CohomologyClass) where
  Cell := GlobeDegree n × CohomologyClass
  fintypeCell := inferInstance
  shape c := .globeProduct n c.1
  chart c := (realGlobe n c.1).prodMk ⟨fun _ => c.2,continuous_const⟩
  covers x := by
    obtain ⟨d,v,hv,he⟩ := realGlobe_interior_cover n x.1
    exact ⟨(d,x.2),v,hv,Prod.ext he rfl⟩
  internalsInjective c _ hx _ hy he :=
    realGlobe_interior_injective n c.1 hx hy (congrArg Prod.fst he)
  internalsDisjoint c d x y hx hy he :=
    Prod.ext (realGlobe_interior_labels n c.1 d.1 x y hx hy (congrArg Prod.fst he))
      (congrArg (fun p : RealBase n × CohomologyClass => p.2) he)
  lowerCell c f := (loweredDegree n c.1 f.1,c.2)
  lowerReparam c f := normalizedFacetCoordinates n f.1 f.2 (loweredDegree n c.1 f.1)
  lowerInterior c f := normalizedFacet_interior_iff n _ f.1 f.2
  lowerAgreement c f x :=
    Prod.ext (realGlobe_facet n c.1 f.1 _ (PolyDiskShape.previous_lt f.1.property) f.2 x) rfl

def lowerSheet (i : Fin 3) (s : Bool) (v : Fiber) : Fiber :=
  deckOfWord (Function.update noSign i s) • v

/-- The retracted complex inertia with its finite globe cells and the actual
normalizations forced by the two geometric facets. -/
noncomputable def actualInertiaCells : FiniteCellModel (RetractedInertia n) where
  Cell := GlobeDegree n × Fiber
  fintypeCell := inferInstance
  shape c := .globeProduct n c.1
  chart c := inertiaGlobe n c.1 c.2
  covers x := by
    obtain ⟨d,v,p,hp,he⟩ := inertiaGlobe_interior_cover n x
    exact ⟨(d,v),p,hp,he⟩
  internalsInjective c := inertiaGlobe_interior_injective n c.1 c.2
  internalsDisjoint c d x y hx hy he := by
    obtain ⟨hdeg,hv⟩ := inertiaGlobe_interior_labels n c.1 d.1 c.2 d.2 x y hx hy he
    exact Prod.ext hdeg hv
  lowerCell c f := (loweredDegree n c.1 f.1,lowerSheet f.1 f.2 c.2)
  lowerReparam c f := normalizedFacetCoordinates n f.1 f.2 (loweredDegree n c.1 f.1)
  lowerInterior c f := normalizedFacet_interior_iff n _ f.1 f.2
  lowerAgreement c f x :=
    inertiaGlobe_facet n c.1 c.2 f.1 _ (PolyDiskShape.previous_lt f.1.property) f.2 x

theorem lowerSheet_false (i : Fin 3) (v : Fiber) : lowerSheet i false v = v := by
  unfold lowerSheet
  rw [negativeFacet_sign, one_smul]

theorem lowerSheet_fiberProjection (i : Fin 3) (s : Bool) (v : Fiber) :
    (lowerSheet i s v).2 = v.2 := rfl

theorem lowerSheet_true_by_axis (v : Fiber) (i : Fin 3) :
    (lowerSheet i true v).1 = (v.1 ^^ coordinateSign ⟨v.2⟩ i) := by
  revert v i
  decide

end SmithThomCells

namespace SmithThomCells

open scoped BigOperators Classical
open Module


variable (n : ℕ)

/-- Matrix coefficient from the geometric facet list. -/
noncomputable def FiniteCellModel.coefficient {X : Type} [TopologicalSpace X]
    (M : FiniteCellModel X) (target source : M.Cell) : ZMod 2 := by
  classical
  exact ∑ f : (M.shape source).Facet, if M.lowerCell source f = target then 1 else 0

theorem FiniteCellModel.boundary_apply {X : Type} [TopologicalSpace X] (M : FiniteCellModel X)
    (f : M.Cell → ZMod 2) (target : M.Cell) :
    M.boundary f target = ∑ source, M.coefficient target source * f source := by
  classical
  rfl

theorem actualReal_coefficient_zero (target source : GlobeDegree n × CohomologyClass) :
    (actualRealCells n).coefficient target source = 0 := by
  classical
  unfold FiniteCellModel.coefficient
  refine (Fintype.sum_equiv (Equiv.refl (NextFacet n source.1))
      (fun f => @ite (ZMod 2) ((actualRealCells n).lowerCell source f = target)
        (Classical.propDecidable _) 1 0)
      (fun f => if (loweredDegree n source.1 f.1.val, source.2) = target
        then (1 : ZMod 2) else 0) ?_).trans ?_
  · intro f
    change @ite (ZMod 2) ((loweredDegree n source.1 f.1.val,source.2) = target)
        (Classical.propDecidable _) 1 0 = _
    split <;> simp_all
  ·
    rw [Fintype.sum_prod_type]
    apply Finset.sum_eq_zero
    intro i _
    rw [Fintype.sum_bool]
    split <;> simp [one_add_one_eq_two, CharTwo.two_eq_zero]

theorem actualReal_boundary_zero : (actualRealCells n).boundary = 0 := by
  apply LinearMap.ext
  intro f
  funext target
  rw [FiniteCellModel.boundary_apply]
  apply Finset.sum_eq_zero
  intro source _
  rw [actualReal_coefficient_zero n target source, zero_mul]

theorem actualReal_totalBetti_seven : (actualRealCells 7).totalBetti = 2048 := by
  dsimp only [FiniteCellModel.totalBetti]
  rw [actualReal_boundary_zero, LinearMap.ker_zero, LinearMap.range_zero]
  let V := (GlobeDegree 7 × CohomologyClass → ZMod 2)
  let T : Submodule (ZMod 2) V := ⊤
  have hz : Submodule.comap T.subtype (⊥ : Submodule (ZMod 2) V) = ⊥ := by
    rw [Submodule.comap_bot, LinearMap.ker_eq_bot]
    exact Subtype.val_injective
  change finrank (ZMod 2) (T ⧸ Submodule.comap T.subtype ⊥) = 2048
  rw [hz]
  have hr := Submodule.finrank_quotient_add_finrank (⊥ : Submodule (ZMod 2) T)
  rw [finrank_bot, add_zero] at hr
  rw [hr]
  change finrank (ZMod 2) (⊤ : Submodule (ZMod 2) V) = 2048
  rw [finrank_top]
  simp [V,GlobeDegree,CohomologyClass]

theorem actualInertia_coefficient (target source : GlobeDegree n × Fiber) :
    (actualInertiaCells n).coefficient target source =
      ∑ i : Fin 3, if 0 < (source.1 i).val then
        ((if (loweredDegree n source.1 i,source.2) = target then 1 else 0) +
        (if (loweredDegree n source.1 i,lowerSheet i true source.2) = target then 1 else 0))
      else 0 := by
  classical
  unfold FiniteCellModel.coefficient
  refine (Fintype.sum_equiv (Equiv.refl (NextFacet n source.1))
    (fun f => @ite (ZMod 2) ((actualInertiaCells n).lowerCell source f = target)
      (Classical.propDecidable _) 1 0)
    (fun f => if (loweredDegree n source.1 f.1.val, lowerSheet f.1.val f.2 source.2) = target
      then (1 : ZMod 2) else 0) ?_).trans ?_
  · intro f
    change @ite (ZMod 2)
        ((loweredDegree n source.1 f.1.val,lowerSheet f.1.val f.2 source.2) = target)
        (Classical.propDecidable _) 1 0 = _
    split <;> simp_all
  ·
    let g (i : Fin 3) : ZMod 2 :=
      (if (loweredDegree n source.1 i,source.2) = target then 1 else 0) +
      (if (loweredDegree n source.1 i,lowerSheet i true source.2) = target then 1 else 0)
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ i : {i : Fin 3 // 0 < (source.1 i).val}, g i.val := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Fintype.sum_bool, lowerSheet_false, add_comm]
      _ = ∑ i : Fin 3, if 0 < (source.1 i).val then g i else 0 := by
        rw [← Finset.sum_filter]
        exact (Finset.sum_subtype _ (by simp) _).symm

end SmithThomCells

namespace SmithThomCells

open scoped BigOperators Classical
open Module


variable (n : ℕ)

def flipLeading (v : Fiber) : Fiber := (!v.1,v.2)

theorem flipLeading_ne : ∀ v : Fiber, flipLeading v ≠ v := by decide

theorem flipLeading_involution : ∀ v : Fiber, flipLeading (flipLeading v) = v := by decide

theorem lowerSheet_axis : ∀ (i : Fin 3) (v : Fiber),
    lowerSheet i true v = if coordinateSign ⟨v.2⟩ i then flipLeading v else v := by decide

abbrev InertiaCell := GlobeDegree n × Fiber

noncomputable def pairIndicator (i : Fin 3) (source target : Fiber) : ZMod 2 := by
  classical
  exact (if source = target then 1 else 0) + (if lowerSheet i true source = target then 1 else 0)

theorem pairIndicator_false_axis (i : Fin 3) (source target : Fiber)
    (h : coordinateSign ⟨source.2⟩ i = false) : pairIndicator i source target = 0 := by
  unfold pairIndicator
  simp only [lowerSheet_axis, h]
  by_cases he : source = target <;> simp [he, one_add_one_eq_two, CharTwo.two_eq_zero]

theorem pairIndicator_diff_mask (i : Fin 3) (source target : Fiber) (h : source.2 ≠ target.2) :
    pairIndicator i source target = 0 := by
  have hne : source ≠ target := fun e => h (congrArg Prod.snd e)
  have hn' : lowerSheet i true source ≠ target :=
    fun e => h ((lowerSheet_fiberProjection i true source).symm.trans (congrArg Prod.snd e))
  simp [pairIndicator,hne,hn']

theorem pairIndicator_flip_source (i : Fin 3) (source target : Fiber) :
    pairIndicator i (flipLeading source) target = pairIndicator i source target := by
  cases h : coordinateSign ⟨source.2⟩ i
  · have h' : coordinateSign ⟨(flipLeading source).2⟩ i = false := h
    rw [pairIndicator_false_axis _ _ _ h, pairIndicator_false_axis _ _ _ h']
  · have h' : coordinateSign ⟨(flipLeading source).2⟩ i = true := h
    simp [pairIndicator, lowerSheet_axis, h, h', flipLeading_involution, add_comm]

theorem pairIndicator_flip_target (i : Fin 3) (source target : Fiber) :
    pairIndicator i source (flipLeading target) = pairIndicator i source target := by
  cases h : coordinateSign ⟨source.2⟩ i
  · rw [pairIndicator_false_axis _ _ _ h, pairIndicator_false_axis _ _ _ h]
  · have he : source = flipLeading target ↔ flipLeading source = target := by
      constructor
      · intro hx; rw [hx, flipLeading_involution]
      · intro hx; rw [←hx, flipLeading_involution]
    have hd : flipLeading source = flipLeading target ↔ source = target :=
      (show Function.Involutive flipLeading from flipLeading_involution).injective.eq_iff
    simp [pairIndicator, lowerSheet_axis, h, he, hd, add_comm]

theorem pairIndicator_diag_active (i : Fin 3) (v : Fiber)
    (h : coordinateSign ⟨v.2⟩ i = true) : pairIndicator i v v = 1 := by
  simp [pairIndicator,lowerSheet_axis,h,flipLeading_ne]

theorem actualInertia_coeff_paired (d e : GlobeDegree n) (v w : Fiber) :
    (actualInertiaCells n).coefficient (e,w) (d,v) =
      ∑ i : Fin 3, if 0 < (d i).val ∧ loweredDegree n d i = e then pairIndicator i v w else 0 := by
  rw [actualInertia_coefficient]
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases hp : 0 < (d i).val <;> by_cases he : loweredDegree n d i = e <;>
    simp [hp,he,pairIndicator,Prod.mk.injEq]

theorem actualInertia_coeff_flip_source (d e : GlobeDegree n) (v w : Fiber) :
    (actualInertiaCells n).coefficient (e,w) (d,flipLeading v) =
      (actualInertiaCells n).coefficient (e,w) (d,v) := by
  simp [actualInertia_coeff_paired, pairIndicator_flip_source]

theorem actualInertia_coeff_flip_target (d e : GlobeDegree n) (v w : Fiber) :
    (actualInertiaCells n).coefficient (e,flipLeading w) (d,v) =
      (actualInertiaCells n).coefficient (e,w) (d,v) := by
  simp [actualInertia_coeff_paired, pairIndicator_flip_target]

theorem actualInertia_coeff_diff_mask (d e : GlobeDegree n) (v w : Fiber) (h : v.2 ≠ w.2) :
    (actualInertiaCells n).coefficient (e,w) (d,v) = 0 := by
  rw [actualInertia_coeff_paired]
  simp [pairIndicator_diff_mask _ _ _ h]

theorem actualInertia_boundary_flip (f : (actualInertiaCells n).Cell → ZMod 2)
    (e : GlobeDegree n) (w : Fiber) :
    (actualInertiaCells n).boundary f (e,flipLeading w) =
      (actualInertiaCells n).boundary f (e,w) := by
  calc
    _ = ∑ x, (actualInertiaCells n).coefficient (e,flipLeading w) x * f x :=
      FiniteCellModel.boundary_apply (actualInertiaCells n) f (e,flipLeading w)
    _ = ∑ x, (actualInertiaCells n).coefficient (e,w) x * f x :=
      Finset.sum_congr rfl fun x _ => congrArg (fun c : ZMod 2 => c * f x)
        (actualInertia_coeff_flip_target n x.1 e x.2 w)
    _ = _ := (FiniteCellModel.boundary_apply (actualInertiaCells n) f (e,w)).symm

theorem actualInertia_boundary_eq_zero_of_paired (f : (actualInertiaCells n).Cell → ZMod 2)
    (hf : ∀ (d : GlobeDegree n) (v : Fiber), f (d,flipLeading v) = f (d,v)) :
    (actualInertiaCells n).boundary f = 0 := by
  ext x
  rw [FiniteCellModel.boundary_apply]
  change (∑ source : GlobeDegree n × (Bool × Deck),
    (actualInertiaCells n).coefficient x source * f source) = 0
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro d _
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro w _
  have hcol := actualInertia_coeff_flip_source n d x.1 (false,w) x.2
  have hval := hf d (false,w)
  change (actualInertiaCells n).coefficient x (d,(true,w)) =
    (actualInertiaCells n).coefficient x (d,(false,w)) at hcol
  change f (d,(true,w)) = f (d,(false,w)) at hval
  rw [hcol,hval, ← two_mul]
  let a := (actualInertiaCells n).coefficient x (d,(false,w)) * f (d,(false,w))
  change (2 : ZMod 2) * a = 0
  exact (congrArg (fun k : ZMod 2 => k*a) CharTwo.two_eq_zero).trans (zero_mul _)

theorem actualInertia_boundary_square_zero :
    (actualInertiaCells n).boundary ∘ₗ (actualInertiaCells n).boundary = 0 := by
  apply LinearMap.ext
  intro f
  funext x
  exact congrFun (actualInertia_boundary_eq_zero_of_paired n ((actualInertiaCells n).boundary f)
    (actualInertia_boundary_flip n f)) x

end SmithThomCells

namespace SmithThomCells

open scoped BigOperators Classical
open Module


variable (n : ℕ)

def activePivot (w : Deck) : Fin 3 := pivot (false,w)

theorem activePivot_spec : ∀ w : Deck, w ≠ deckNeutral →
    coordinateSign ⟨w⟩ (activePivot w) = true := by decide

theorem loweredDegree_at (d : GlobeDegree n) (i : Fin 3) :
    (loweredDegree n d i i).val = (d i).val - 1 := by
  simp [loweredDegree,PolyDiskShape.previous]

theorem loweredDegree_off (d : GlobeDegree n) (i j : Fin 3) (h : j ≠ i) :
    loweredDegree n d i j = d j := by simp [loweredDegree,h]

theorem loweredDegree_eq_inj (d e : GlobeDegree n) (i : Fin 3)
    (hd : 0 < (d i).val) (he : 0 < (e i).val)
    (h : loweredDegree n d i = loweredDegree n e i) : d = e := by
  funext j
  have hj := congrFun h j
  by_cases hn : j=i
  · subst j
    have hv := congrArg Fin.val hj
    rw [loweredDegree_at,loweredDegree_at] at hv
    exact Fin.ext (by omega)
  · rwa [loweredDegree_off n _ i j hn,loweredDegree_off n _ i j hn] at hj

abbrev SelectedCell := {x : GlobeDegree n × Deck //
  x.2 ≠ deckNeutral ∧ 0 < (x.1 (activePivot x.2)).val}

def columnCell (s : SelectedCell n) : GlobeDegree n × Fiber :=
  (s.val.1,(false,s.val.2))

def testCell (s : SelectedCell n) : GlobeDegree n × Fiber :=
  (loweredDegree n s.val.1 (activePivot s.val.2),(false,s.val.2))

def pivotHeight (s : SelectedCell n) : ℕ :=
  (s.val.1 (activePivot s.val.2)).val

theorem lower_axis_distinct (s : SelectedCell n) (i : Fin 3) (hi : i ≠ activePivot s.val.2) :
    loweredDegree n s.val.1 i ≠ loweredDegree n s.val.1 (activePivot s.val.2) := by
  intro he
  let p := activePivot s.val.2
  have ht := congrArg Fin.val (congrFun he p)
  rw [loweredDegree_off n _ i p (Ne.symm hi), loweredDegree_at] at ht
  have hp := s.property.2
  change 0 < (s.val.1 p).val at hp
  change (s.val.1 p).val = (s.val.1 p).val - 1 at ht
  omega

theorem selected_coeff_diagonal (s : SelectedCell n) :
    (actualInertiaCells n).coefficient (testCell n s) (columnCell n s) = 1 := by
  rw [actualInertia_coeff_paired]
  rw [Finset.sum_eq_single (activePivot s.val.2)]
  · have ha := activePivot_spec s.val.2 s.property.1
    simp only [testCell,columnCell,s.property.2, and_self, if_true]
    exact pairIndicator_diag_active _ (false,s.val.2) ha
  · intro i _ hi
    simp only [testCell,columnCell,lower_axis_distinct n s i hi, and_false, if_false]
  · simp

theorem selected_coeff_off_diagonal (s t : SelectedCell n) (hne : t ≠ s)
    (horder : s.val.2 = t.val.2 → pivotHeight n s ≤ pivotHeight n t) :
    (actualInertiaCells n).coefficient (testCell n s) (columnCell n t) = 0 := by
  by_cases hmask : t.val.2 = s.val.2
  · rw [actualInertia_coeff_paired]
    apply Finset.sum_eq_zero
    intro i _
    change (if 0 < (t.val.1 i).val ∧ loweredDegree n t.val.1 i =
      loweredDegree n s.val.1 (activePivot s.val.2) then
      pairIndicator i (false,t.val.2) (false,s.val.2) else 0) = 0
    split
    · rename_i h
      exfalso
      let p := activePivot s.val.2
      have hpt : p = activePivot t.val.2 := by simp [p,hmask]
      by_cases hi : i = p
      · subst i
        apply hne
        apply Subtype.ext
        exact Prod.ext (loweredDegree_eq_inj n _ _ p h.1 s.property.2 h.2) hmask
      · have hv := congrArg Fin.val (congrFun h.2 p)
        rw [loweredDegree_off n _ i p (Ne.symm hi),loweredDegree_at] at hv
        have hh := horder hmask.symm
        change (s.val.1 p).val ≤ (t.val.1 (activePivot t.val.2)).val at hh
        rw [← hpt] at hh
        have hs := s.property.2
        change 0 < (s.val.1 p).val at hs
        change (t.val.1 p).val = (s.val.1 p).val - 1 at hv
        omega
    · rfl
  · exact actualInertia_coeff_diff_mask n _ _ _ _ hmask

noncomputable def selectedColumn (s : SelectedCell n) :
    (actualInertiaCells n).Cell → ZMod 2 :=
  fun x => (actualInertiaCells n).coefficient x (columnCell n s)

theorem selectedColumns_independent :
    LinearIndependent (ZMod 2) (selectedColumn n) := by
  rw [linearIndependent_iff']
  intro A weights hsum s hs
  by_contra hweight
  let B := A.filter fun t => t.val.2 = s.val.2 ∧ weights t ≠ 0
  have hB : B.Nonempty := ⟨s,Finset.mem_filter.mpr ⟨hs,rfl,hweight⟩⟩
  obtain ⟨r,hr,hmin⟩ := Finset.exists_min_image B (pivotHeight n) hB
  obtain ⟨hrA,hrmask,hrweight⟩ := Finset.mem_filter.mp hr
  let evaluation : ((actualInertiaCells n).Cell → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    LinearMap.proj (testCell n r)
  have heval : (∑ t ∈ A, weights t * selectedColumn n t (testCell n r)) = 0 := by
    have he := congrArg evaluation hsum
    rw [map_sum, map_zero] at he
    simp only [map_smul, smul_eq_mul] at he
    exact he
  rw [Finset.sum_eq_single r] at heval
  · change weights r * (actualInertiaCells n).coefficient (testCell n r) (columnCell n r) = 0 at heval
    rw [selected_coeff_diagonal, mul_one] at heval
    exact hrweight heval
  · intro t ht htr
    by_cases hw : weights t = 0
    · simp [hw]
    · change weights t * (actualInertiaCells n).coefficient (testCell n r) (columnCell n t) = 0
      rw [selected_coeff_off_diagonal n r t htr]
      · ring
      · intro hm
        exact hmin t (Finset.mem_filter.mpr ⟨ht,hm.symm.trans hrmask,hw⟩)
  · exact fun h => (h hrA).elim

end SmithThomCells

namespace SmithThomCells

open scoped BigOperators Classical
open Module


variable (n : ℕ)

abbrev NonzeroDeck := {w : Deck // w ≠ deckNeutral}

theorem nonzeroDeck_card : Fintype.card NonzeroDeck = 7 := by decide

def rotatedDegree (i : Fin 3) (z : Fin n × Fin (n+1) × Fin (n+1)) : GlobeDegree n :=
  fun j => if j = i then z.1.succ else if j = i+1 then z.2.1 else z.2.2

theorem pivot_not_next : ∀ i : Fin 3, i+1 ≠ i := by decide
theorem pivot_not_last : ∀ i : Fin 3, i+2 ≠ i := by decide
theorem next_not_last : ∀ i : Fin 3, i+2 ≠ i+1 := by decide

theorem rotatedDegree_injective (i : Fin 3) : Function.Injective (rotatedDegree n i) := by
  intro x y h
  apply Prod.ext
  · exact Fin.succ_injective _ (by simpa [rotatedDegree] using congrFun h i)
  · exact Prod.ext
      (by simpa [rotatedDegree,pivot_not_next] using congrFun h (i+1))
      (by simpa [rotatedDegree,pivot_not_last,next_not_last] using congrFun h (i+2))

def selectedParameters (p : NonzeroDeck × Fin n × Fin (n+1) × Fin (n+1)) : SelectedCell n :=
  ⟨(rotatedDegree n (activePivot p.1.val) p.2,p.1.val), p.1.property, by
    change 0 < (rotatedDegree n (activePivot p.1.val) p.2 (activePivot p.1.val)).val
    simp [rotatedDegree]⟩

theorem selectedParameters_injective : Function.Injective (selectedParameters n) := by
  rintro ⟨w,p⟩ ⟨u,q⟩ h
  have hw : w = u := Subtype.ext (congrArg (fun x : SelectedCell n => x.val.2) h)
  subst u
  refine Prod.ext rfl ?_
  apply rotatedDegree_injective n (activePivot w.val)
  exact congrArg (fun x : SelectedCell n => x.val.1) h

theorem selectedCell_card_seven : 3136 ≤ Fintype.card (SelectedCell 7) := by
  have h := Fintype.card_le_of_injective (selectedParameters 7) (selectedParameters_injective 7)
  simpa [Fintype.card_prod,nonzeroDeck_card] using h

theorem selectedColumn_mem_range (s : SelectedCell n) :
    selectedColumn n s ∈ (actualInertiaCells n).boundary.range := by
  refine ⟨fun x => if x = columnCell n s then 1 else 0, ?_⟩
  funext x
  rw [FiniteCellModel.boundary_apply]
  simp only [mul_ite,mul_one,mul_zero]
  have h := Finset.sum_ite_eq' (Finset.univ : Finset (actualInertiaCells n).Cell)
    (columnCell n s) (fun source => (actualInertiaCells n).coefficient x source)
  have hm : columnCell n s ∈ (Finset.univ : Finset (actualInertiaCells n).Cell) :=
    Finset.mem_univ _
  refine h.trans ?_
  split
  · rfl
  · rename_i hn
    exact (hn hm).elim

theorem actualInertia_rank_seven :
    3136 ≤ finrank (ZMod 2) (actualInertiaCells 7).boundary.range := by
  let lifted (s : SelectedCell 7) : (actualInertiaCells 7).boundary.range :=
    ⟨selectedColumn 7 s,selectedColumn_mem_range 7 s⟩
  have hi : LinearIndependent (ZMod 2) lifted :=
    LinearIndependent.of_comp (actualInertiaCells 7).boundary.range.subtype
      (selectedColumns_independent 7)
  exact selectedCell_card_seven.trans hi.fintype_card_le_finrank

theorem total_homology_rank_add_double_range {V : Type}
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (d : V →ₗ[ZMod 2] V) (hD : d ∘ₗ d = 0) :
    finrank (ZMod 2) (d.ker ⧸ d.range.comap d.ker.subtype) + 2 * finrank (ZMod 2) d.range =
      finrank (ZMod 2) V := by
  have hl : d.range ≤ d.ker := by
    rintro _ ⟨v,rfl⟩
    change (d ∘ₗ d) v = 0
    rw [hD, LinearMap.zero_apply]
  have hdim := d.finrank_range_add_finrank_ker
  have hsub : finrank (ZMod 2) (d.range.comap d.ker.subtype) = finrank (ZMod 2) d.range :=
    LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hl)
  have hquot := Submodule.finrank_quotient_add_finrank (d.range.comap d.ker.subtype)
  omega

theorem actualInertia_totalBetti_seven : (actualInertiaCells 7).totalBetti ≤ 1920 := by
  have hdim := total_homology_rank_add_double_range (actualInertiaCells 7).boundary
    (actualInertia_boundary_square_zero 7)
  have hr := actualInertia_rank_seven
  change (actualInertiaCells 7).totalBetti + 2 * finrank (ZMod 2) (actualInertiaCells 7).boundary.range =
    finrank (ZMod 2) (GlobeDegree 7 × Fiber → ZMod 2) at hdim
  have hsize : finrank (ZMod 2) (GlobeDegree 7 × Fiber → ZMod 2) = 8192 := by
    simp [GlobeDegree,Fiber]
  rw [hsize] at hdim
  omega

theorem actual_globe_models_reverse :
    (actualInertiaCells 7).totalBetti < (actualRealCells 7).totalBetti := by
  rw [actualReal_totalBetti_seven]
  exact actualInertia_totalBetti_seven.trans_lt (by decide)

end SmithThomCells

namespace SmithThomCells

open PolyDiskShape

variable (n : ℕ)

theorem previous_succ {j : Fin (n+1)} (h : 0 < j.val) :
    (PolyDiskShape.previous j).val + 1 = j.val := by
  change j.val-1+1=j.val
  omega

theorem positive_degree_of_boundary_coordinate (j : Fin (n+1)) (x : ClosedGlobe n j)
    (hx : squareSum n x.val = 1) : 0 < j.val := by
  by_contra! hz
  have hzero : x.val = 0 := by
    funext i
    apply x.property.2 i
    change j.val ≤ i.val
    omega
  simp [squareSum,hzero] at hx

/-- Each boundary point of a product disk lies on one of the stated
geometric facets. -/
theorem boxFacets_exhaust_boundary (d : GlobeDegree n) (x : GlobeDisk n d)
    (hx : ¬ ∀ i, squareSum n (x i).val < 1) :
    ∃ (f : (PolyDiskShape.globeProduct n d).Facet)
      (y : ((PolyDiskShape.globeProduct n d).facetShape f).domain),
      (PolyDiskShape.globeProduct n d).faceMap f y = x := by
  classical
  push Not at hx
  obtain ⟨i,hi⟩ := hx
  have hsq : squareSum n (x i).val = 1 := le_antisymm (x i).property.1 hi
  have hpos := positive_degree_of_boundary_coordinate n (d i) (x i) hsq
  let k := PolyDiskShape.previous (d i)
  have hk : k < d i := PolyDiskShape.previous_lt hpos
  have hs : k.val+1 = (d i).val := previous_succ n hpos
  obtain ⟨t,z,hz⟩ := globeFacet_cover_equator n k (d i) hk hs (x i) hsq
  let y : GlobeDisk n (Function.update d i k) := fun j =>
    if h : j = i then by
      subst j
      exact ⟨z.val,by simpa only [Function.update_self] using z.property⟩
    else ⟨(x j).val, by simpa only [Function.update_of_ne h] using (x j).property⟩
  refine ⟨(⟨i,hpos⟩,t),y,?_⟩
  change productFacetDisk n d i k hk t y = x
  funext j
  by_cases h : j=i
  · subst j
    have hparam : (⟨(y i).val, by
        simpa only [Function.update_self] using (y i).property⟩ : ClosedGlobe n k) = z := by
      apply Subtype.ext
      simp [y]
    have he : productFacetDisk n d i k hk t y i =
        globeFacet n k (d i) hk t ⟨(y i).val, by
          simpa only [Function.update_self] using (y i).property⟩ := by
      simp [productFacetDisk]
    rw [he,hparam]
    exact Subtype.ext hz
  · apply Subtype.ext
    simp [productFacetDisk,h,y]

theorem boxFacet_is_boundary (d : GlobeDegree n)
    (f : (PolyDiskShape.globeProduct n d).Facet)
    (y : ((PolyDiskShape.globeProduct n d).facetShape f).domain) :
    ¬ (PolyDiskShape.globeProduct n d).interior
      ((PolyDiskShape.globeProduct n d).faceMap f y) := by
  intro h
  let i := f.1.val
  let k := PolyDiskShape.previous (d i)
  have hk : k < d i := PolyDiskShape.previous_lt f.1.property
  have hlt := h i
  change squareSum n ((productFacetDisk n d i k hk f.2 y) i).val < 1 at hlt
  have he : productFacetDisk n d i k hk f.2 y i = globeFacet n k (d i) hk f.2
      ⟨(y i).val, by
        have hp := (y i).property
        change squareSum n (y i).val ≤ 1 ∧
          ∀ j, Function.update d i k i ≤ j → (y i).val j = 0 at hp
        exact ⟨hp.1, fun j hj => hp.2 j (by
          calc Function.update d i k i = k := Function.update_self i k d
               _ ≤ j := hj)⟩⟩ := by
    simp [productFacetDisk]
  rw [he,globeFacet_boundary] at hlt
  exact (lt_irrefl _ hlt)

end SmithThomCells

namespace SmithThomCells

open RealDMPresentations

noncomputable section

variable (n : ℕ)

abbrev QuadricVariable := Fin 3 × Fin (n+1)

def quadricPolynomial (k : Fin 3) : MvPolynomial (QuadricVariable n) ℝ :=
  ∑ j : Fin (n+1), MvPolynomial.X (k,j) ^ 2 - 1

abbrev quadricChart : AffineEquations where
  Var := QuadricVariable n
  equations := Set.range (quadricPolynomial n)

theorem quadric_valued_iff (T : Type) [CommRing T] [Algebra ℝ T]
    (v : QuadricVariable n → T) :
    (∀ p ∈ (quadricChart n).equations, MvPolynomial.aeval v p = 0) ↔
      ∀ k, ∑ j : Fin (n+1), v (k,j)^2 = 1 := by
  change (∀ p ∈ Set.range (quadricPolynomial n), _) ↔ _
  simp [quadricPolynomial,sub_eq_zero]

def groupDeck (g : StackGroup) : DeckGroup := ⟨g.element.2⟩

theorem groupDeck_mul (g h : StackGroup) : groupDeck (g*h) = groupDeck g * groupDeck h := rfl
theorem groupDeck_one : groupDeck 1 = 1 := rfl

def signPolynomial (g : StackGroup) (i : QuadricVariable n) : MvPolynomial (QuadricVariable n) ℝ :=
  if coordinateSign (groupDeck g) i.1 then -MvPolynomial.X i else MvPolynomial.X i

theorem eval_signPolynomial (T : Type) [CommRing T] [Algebra ℝ T] (v : QuadricVariable n → T)
    (g : StackGroup) (i : QuadricVariable n) : MvPolynomial.aeval v (signPolynomial n g i) =
    if coordinateSign (groupDeck g) i.1 then -(v i) else v i := by
  cases h : coordinateSign (groupDeck g) i.1 <;> simp [signPolynomial,h]

abbrev stackPresentation : FiniteQuotient where
  chart := quadricChart n
  G := StackGroup
  σ := descentGroupAutomorphism
  involutive g := congrArg StackGroup.mk (elementSigma_involutive g.element)
  coord := signPolynomial n
  preserves T _ _ g x := by
    apply (quadric_valued_iff n T _).mpr
    intro k
    have hx := (quadric_valued_iff n T x.val).mp x.property k
    cases h : coordinateSign (groupDeck g) k <;>
      simpa only [eval_signPolynomial,h,Bool.false_eq_true,if_false,if_true,neg_sq] using hx
  identity T _ _ x i := by simp [eval_signPolynomial,groupDeck_one,coordinateSign_one]
  multiplication T _ _ g h x i := by
    simp only [eval_signPolynomial,groupDeck_mul,coordinateSign_mul]
    cases coordinateSign (groupDeck g) i.1 <;> cases coordinateSign (groupDeck h) i.1 <;> simp
  descends _ _ _ _ _ _ := rfl

/-- Standard affine coordinates identify the polynomial presentation with the
three analytic quadrics. -/
def witnessCoordinates : (quadricChart n).Valued ℂ ≃ₜ QuadricCover n where
  toFun z k := complexCoordinates n ⟨fun j => z.val (k,j), (quadric_valued_iff n ℂ z.val).mp z.property k⟩
  invFun z := ⟨fun p => ((complexCoordinates n).symm (z p.1)).val p.2, (quadric_valued_iff n ℂ _).mpr
    (fun i => ((complexCoordinates n).symm (z i)).property)⟩
  left_inv z := by
    apply Subtype.ext
    funext ⟨k,j⟩
    exact congrArg (fun u : ComplexQuadric n => u.val j) ((complexCoordinates n).left_inv _)
  right_inv z := funext fun k => (complexCoordinates n).right_inv (z k)
  continuous_toFun := by
    apply continuous_pi
    intro k
    apply (complexCoordinates n).continuous.comp
    apply Continuous.subtype_mk
    exact continuous_pi fun j => (continuous_apply (k,j)).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro p
    exact (continuous_apply p.2).comp (continuous_subtype_val.comp
      ((complexCoordinates n).symm.continuous.comp (continuous_apply p.1)))

theorem witnessCoordinates_act (g : StackGroup) (x : (quadricChart n).Valued ℂ) :
    witnessCoordinates n ((stackPresentation n).act g x) =
      groupDeck g • witnessCoordinates n x := by
  funext k
  change complexCoordinates n _ = signQuadric n (coordinateSign (groupDeck g) k) _
  cases h : coordinateSign (groupDeck g) k
  · apply Subtype.ext
    apply Prod.ext <;> funext j
    · change (MvPolynomial.aeval x.val (signPolynomial n g (k,j))).re = (x.val (k,j)).re
      rw [eval_signPolynomial]; simp [h]
    · change (MvPolynomial.aeval x.val (signPolynomial n g (k,j))).im = (x.val (k,j)).im
      rw [eval_signPolynomial]; simp [h]
  · apply Subtype.ext
    apply Prod.ext <;> funext j
    · change (MvPolynomial.aeval x.val (signPolynomial n g (k,j))).re = -(x.val (k,j)).re
      rw [eval_signPolynomial]; simp [h]
    · change (MvPolynomial.aeval x.val (signPolynomial n g (k,j))).im = -(x.val (k,j)).im
      rw [eval_signPolynomial]; simp [h]

theorem witnessCoordinates_conj (x : (quadricChart n).Valued ℂ) :
    witnessCoordinates n ((quadricChart n).map Complex.conjAe.toAlgHom x) =
      fun k => conjugateQuadric n ((witnessCoordinates n x) k) := by
  funext k
  apply Subtype.ext
  apply Prod.ext <;> funext j
  · change (Complex.conjAe (x.val (k,j))).re = (x.val (k,j)).re
    simp
  · change (Complex.conjAe (x.val (k,j))).im = -(x.val (k,j)).im
    simp

end
end SmithThomCells

namespace SmithThomCells

open RealDMPresentations

noncomputable section

local instance : TopologicalSpace StackGroup := ⊥
local instance : DiscreteTopology StackGroup := ⟨rfl⟩

def labelCoordinates : StackGroup ≃ₜ StackElement where
  toFun := StackGroup.element
  invFun := StackGroup.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

variable (n : ℕ)

def witnessAmbient := (witnessCoordinates n).prodCongr labelCoordinates

def witnessIObj : (stackPresentation n).IObj ≃ₜ InertiaObject n :=
  (witnessAmbient n).subtype (fun q => by
    change (stackPresentation n).act q.2 q.1 = q.1 ↔
      groupDeck q.2 • witnessCoordinates n q.1 = witnessCoordinates n q.1
    rw [← witnessCoordinates_act]
    exact (witnessCoordinates n).injective.eq_iff.symm)

def witnessRObj : (stackPresentation n).RObj ≃ₜ RealObject n :=
  (witnessAmbient n).subtype (fun q => by
    constructor
    · rintro ⟨h,c⟩
      refine ⟨?_,congrArg StackGroup.element c⟩
      have e := congrArg (witnessCoordinates n) h
      rw [witnessCoordinates_act, witnessCoordinates_conj] at e
      exact e
    · rintro ⟨h,c⟩
      refine ⟨(witnessCoordinates n).injective ?_,congrArg StackGroup.mk c⟩
      rw [witnessCoordinates_act, witnessCoordinates_conj]
      exact h)

theorem witness_action_iff (h : StackGroup) (x y : (quadricChart n).Valued ℂ) :
    (stackPresentation n).act h x = y ↔
    groupDeck h • witnessCoordinates n x = witnessCoordinates n y := by
  rw [← witnessCoordinates_act]
  exact (witnessCoordinates n).injective.eq_iff.symm

theorem witnessIRel (x y : (stackPresentation n).IObj) :
    (stackPresentation n).IRel x y ↔ inertiaObjectRelation n (witnessIObj n x) (witnessIObj n y) := by
  constructor
  · rintro ⟨h,hx,he⟩
    exact ⟨h.element,(witness_action_iff n h _ _).mp hx,congrArg StackGroup.element he⟩
  · rintro ⟨h,hx,he⟩
    exact ⟨⟨h⟩,(witness_action_iff n ⟨h⟩ _ _).mpr hx,congrArg StackGroup.mk he⟩

theorem witnessRRel (x y : (stackPresentation n).RObj) :
    (stackPresentation n).RRel x y ↔ realObjectRelation n (witnessRObj n x) (witnessRObj n y) := by
  constructor
  · rintro ⟨h,hx,he⟩
    exact ⟨h.element,(witness_action_iff n h _ _).mp hx,congrArg StackGroup.element he⟩
  · rintro ⟨h,hx,he⟩
    exact ⟨⟨h⟩,(witness_action_iff n ⟨h⟩ _ _).mpr hx,congrArg StackGroup.mk he⟩

def witnessInertiaHomeomorph :
    (Presentation.quotient (stackPresentation n)).inertiaPoints ≃ₜ Quotient (inertiaCoarseSetoid n) :=
  Homeomorph.Quot.congr (witnessIObj n) (witnessIRel n)

def witnessRealHomeomorph :
    (Presentation.quotient (stackPresentation n)).realPoints ≃ₜ Quotient (realCoarseSetoid n) :=
  Homeomorph.Quot.congr (witnessRObj n) (witnessRRel n)

end
end SmithThomCells

namespace SmithThomCells

open RealDMPresentations

theorem smithThom_counterexample : ¬ SmithThom := by
  intro h
  let P := Presentation.quotient (stackPresentation 7)
  let eR := (witnessRealHomeomorph 7).trans
    (IsHomeomorph.homeomorph (realCoarseMap 7) (realCoarseMap_homeomorph 7))
  let eI := (witnessInertiaHomeomorph 7).trans
    (IsHomeomorph.homeomorph (inertiaCoarseMap 7) (inertiaCoarseMap_homeomorph 7))
  have hb := h P (.cellular (TopCat.of (RealBase 7 × CohomologyClass))
      (realCellSpace_t2 7) eR.toHomotopyEquiv (actualRealCells 7))
    (.cellular (TopCat.of (RetractedInertia 7))
      (inertiaCellSpace_t2 7) (eI.toHomotopyEquiv.trans (inertiaRetractEquiv 7)) (actualInertiaCells 7))
  change ((actualRealCells 7).totalBetti : Cardinal) ≤ ((actualInertiaCells 7).totalBetti : Cardinal) at hb
  exact (Nat.not_le_of_lt actual_globe_models_reverse) (by exact_mod_cast hb)

end SmithThomCells

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2504_02720.main) :=
  SmithThomCells.smithThom_counterexample
