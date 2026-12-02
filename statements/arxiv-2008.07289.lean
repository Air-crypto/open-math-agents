import Mathlib

/-!
Borisov and Golovina, On finitely many resonances emerging under distant
perturbations in multi-dimensional cylinders (arXiv:2008.07289), conjecture
following Theorem 2.2. For the elliptic Dirichlet
operator obtained by gluing cylinder profiles with matching periodic outlets,
the authors predict a growing number of distinct nearby resonances whenever
the selected interior energy belongs to an intervening periodic essential
spectrum. Resonances use the outgoing solutions of equation (2.8).
-/

open MeasureTheory Set
open scoped ContDiff

namespace BorisovGolovina

/-- Ambient coordinates for an elliptic-cylinder domain. -/
abbrev Point (d : ℕ) := Fin d → ℝ

/-- Local square integrability up to the boundary, using arbitrary compact ambient windows. -/
def LocallyL2On {d : ℕ} (Ω : Set (Point d)) (u : Point d → ℂ) : Prop :=
  ∀ K : Set (Point d), IsCompact K → MemLp u 2 (volume.restrict (Ω ∩ K))

/-- One weak coordinate derivative, tested against smooth compactly supported real functions. -/
def WeakPartial {d : ℕ} (Ω : Set (Point d)) (j : Fin d)
    (u v : Point d → ℂ) : Prop :=
  ∀ φ : Point d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ Ω →
      (∫ x in Ω, ((fderiv ℝ φ x (Pi.single j 1) : ℝ) : ℂ) * u x) =
      -(∫ x in Ω, (φ x : ℂ) * v x)

/-- Form-domain zero trace is encoded by the first weak derivatives of extension by zero.
This is local in the longitudinal direction. -/
def ZeroTrace {d : ℕ} (Ω : Set (Point d)) (u : Point d → ℂ) : Prop :=
  ∃ v : Fin d → Point d → ℂ,
    LocallyL2On univ (Ω.indicator u) ∧
    ∀ j, LocallyL2On univ (v j) ∧ WeakPartial univ j (Ω.indicator u) (v j)

/-- Dirichlet local Sobolev functions of order two with explicit weak jets. -/
structure DirichletJet {d : ℕ} (Ω : Set (Point d)) where
  value : Point d → ℂ
  first : Fin d → Point d → ℂ
  second : Fin d → Fin d → Point d → ℂ
  locallyL2 : LocallyL2On Ω value
  first_locallyL2 : ∀ j, LocallyL2On Ω (first j)
  second_locallyL2 : ∀ j k, LocallyL2On Ω (second j k)
  is_first : ∀ j, WeakPartial Ω j value (first j)
  is_second : ∀ j k, WeakPartial Ω j (first k) (second j k)
  zero_trace : ZeroTrace Ω value

/-- The real principal, magnetic and zeroth-order coefficients in the source expression (2.1). -/
structure Coefficients (d : ℕ) where
  principal : Fin d → Fin d → Point d → ℝ
  magnetic : Fin d → Point d → ℝ
  scalar : Point d → ℝ

/-- Weak testing of (2.1), expressed without differentiating coefficients pointwise. -/
noncomputable def testAction {d : ℕ} {Ω : Set (Point d)} (A : Coefficients d)
    (u : DirichletJet Ω) (φ : Point d → ℂ) (x : Point d) : ℂ :=
  (∑ i, ∑ j, (A.principal i j x : ℂ) * u.first j x *
      (star (fderiv ℝ φ x (Pi.single i 1)) : ℂ)) +
  Complex.I * (∑ j, (A.magnetic j x : ℂ) *
      (u.first j x * star (φ x) - u.value x * star (fderiv ℝ φ x (Pi.single j 1)))) +
  (A.scalar x : ℂ) * u.value x * star (φ x)

/-- The weak action of the source differential expression on its Dirichlet local domain. -/
def WeakApplies {d : ℕ} {Ω : Set (Point d)} (A : Coefficients d)
    (u : DirichletJet Ω) (v : Point d → ℂ) : Prop :=
  ∀ φ : Point d → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ x in Ω, testAction A u φ x - v x * star (φ x)) = 0

/-- The homogeneous equation in (2.8). -/
def SolvesWeakly {d : ℕ} {Ω : Set (Point d)} (A : Coefficients d)
    (u : DirichletJet Ω) (z : ℂ) : Prop :=
  WeakApplies A u (fun x => z * u.value x)

/-- Square norm on the cylinder. -/
noncomputable def cylinderNormSq {d : ℕ} (Ω : Set (Point d)) (u : Point d → ℂ) : ℝ :=
  ∫ x in Ω, ‖u x‖ ^ 2

/-- A singular Weyl sequence for the Dirichlet operator. The domain condition requires global
square integrability of the two weak jets as well as the function itself. -/
structure SingularWeyl {d : ℕ} (Ω : Set (Point d)) (A : Coefficients d) (energy : ℝ) where
  trial : ℕ → DirichletJet Ω
  residual : ℕ → Point d → ℂ
  trialL2 : ∀ n, MemLp (trial n).value 2 (volume.restrict Ω)
  firstL2 : ∀ n i, MemLp ((trial n).first i) 2 (volume.restrict Ω)
  secondL2 : ∀ n i j, MemLp ((trial n).second i j) 2 (volume.restrict Ω)
  errorL2 : ∀ n, MemLp (residual n) 2 (volume.restrict Ω)
  operator_eq : ∀ n, WeakApplies A (trial n) (fun x => (energy : ℂ) * (trial n).value x + residual n x)
  unit_norm : ∀ n, cylinderNormSq Ω (trial n).value = 1
  error_tendsto : Filter.Tendsto (fun n => cylinderNormSq Ω (residual n)) Filter.atTop (nhds 0)
  trial_weak_tendsto : ∀ v : Point d → ℂ, MemLp v 2 (volume.restrict Ω) →
    Filter.Tendsto (fun n => ∫ x in Ω, (trial n).value x * star (v x)) Filter.atTop (nhds 0)

end BorisovGolovina

namespace BorisovGolovina

open Set MeasureTheory Finset
open scoped ContDiff

/-- A bounded, connected open cross-section with locally C² boundary. -/
structure CrossSection (d : ℕ) where
  carrier : Set (Point d)
  nonempty : carrier.Nonempty
  isOpen : IsOpen carrier
  connected : IsConnected carrier
  bounded : Bornology.IsBounded carrier
  boundary : ∀ y ∈ frontier carrier,
    ∃ U : Set (Point d), IsOpen U ∧ y ∈ U ∧
      ∃ g : Point d → ℝ, ContDiffOn ℝ 2 g U ∧ g y = 0 ∧
        fderiv ℝ g y ≠ 0 ∧ carrier ∩ U = {x | g x < 0} ∩ U

/-- The ambient first coordinate of the infinite straight cylinder is longitudinal. -/
def CrossSection.cylinder {d : ℕ} (cross : CrossSection d) : Set (Point (d + 1)) :=
  {x | Fin.tail x ∈ cross.carrier}

def along {d : ℕ} (s : ℝ) (x : Point (d + 1)) : Point (d + 1) :=
  Fin.cons (x 0 + s) (Fin.tail x)

def EssentiallyBoundedOn {d : ℕ} (Ω : Set (Point d)) (f : Point d → ℝ) : Prop :=
  AEStronglyMeasurable f (volume.restrict Ω) ∧
  ∃ C : ℝ, ∀ᵐ x ∂volume.restrict Ω, |f x| ≤ C

def W1InfinityOn {d : ℕ} (Ω : Set (Point d)) (f : Point d → ℝ) : Prop :=
  EssentiallyBoundedOn Ω f ∧
  ∀ j : Fin d, ∃ g : Point d → ℝ, EssentiallyBoundedOn Ω g ∧
    WeakPartial Ω j (fun x => (f x : ℂ)) (fun x => (g x : ℂ))

/-- The regularity, reality, symmetry, and ellipticity of Section 2.1. -/
def Coefficients.Admissible {d : ℕ} (A : Coefficients d) (Ω : Set (Point d)) : Prop :=
  (∀ i j, W1InfinityOn Ω (A.principal i j)) ∧
  (∀ i, W1InfinityOn Ω (A.magnetic i)) ∧
  EssentiallyBoundedOn Ω A.scalar ∧
  (∀ i j, A.principal i j =ᵐ[volume.restrict Ω] A.principal j i) ∧
  ∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂volume.restrict Ω, ∀ v : Point d,
    c * (∑ j, (v j)^2) ≤ ∑ i, ∑ j, v i * A.principal i j x * v j

def Coefficients.sameAt {d : ℕ} (A B : Coefficients d)
    (x y : Point d) : Prop :=
  (∀ i j, A.principal i j x = B.principal i j y) ∧
  (∀ i, A.magnetic i x = B.magnetic i y) ∧ A.scalar x = B.scalar y

/-- Equality with a longitudinal translate, interpreted on the coefficient representatives. -/
def Coefficients.PeriodicOnCylinder {d : ℕ} (A : Coefficients (d + 1))
    (Ω : Set (Point (d + 1))) (T : ℝ) : Prop :=
  0 < T ∧ ∀ x ∈ Ω, A.sameAt A x (along T x)

/-- The original single profiles and the periodic background on each intervening outlet. -/
structure CylinderProfiles (d n : ℕ) where
  dim_pos : 0 < d
  count_pos : 0 < n
  crossSection : CrossSection d
  localCoefficient : Fin (n + 1) → Coefficients (d + 1)
  leftBackground : Fin (n + 1) → Coefficients (d + 1)
  rightBackground : Fin (n + 1) → Coefficients (d + 1)
  period : Fin (n + 2) → ℝ
  leftRadius : Fin (n + 1) → ℝ
  rightRadius : Fin (n + 1) → ℝ
  leftRadius_pos : ∀ i, 0 < leftRadius i
  rightRadius_pos : ∀ i, 0 < rightRadius i
  local_admissible : ∀ i, (localCoefficient i).Admissible crossSection.cylinder
  left_background_admissible : ∀ i, (leftBackground i).Admissible crossSection.cylinder
  right_background_admissible : ∀ i, (rightBackground i).Admissible crossSection.cylinder
  left_periodic : ∀ i, (leftBackground i).PeriodicOnCylinder crossSection.cylinder (period i.castSucc)
  right_periodic : ∀ i, (rightBackground i).PeriodicOnCylinder crossSection.cylinder (period i.succ)
  left_agreement : ∀ i x, x ∈ crossSection.cylinder → x 0 < -leftRadius i →
    (localCoefficient i).sameAt (leftBackground i) x x
  right_agreement : ∀ i x, x ∈ crossSection.cylinder → rightRadius i < x 0 →
    (localCoefficient i).sameAt (rightBackground i) x x
  matching_origins : ∀ i : Fin n, ∀ x ∈ crossSection.cylinder,
    (rightBackground i.castSucc).sameAt (leftBackground i.succ)
      (along (rightRadius i.castSucc) x) (along (-leftRadius i.succ) x)

/-- Two nonnegative distances in units of the common period, for each neighboring pair. -/
abbrev Separation (n : ℕ) := Fin n → Bool → ℕ

/-- The center increments and seam locations in the gluing construction of Section 2.1. -/
structure Gluing {d n : ℕ} (P : CylinderProfiles d n) (L : Separation n) where
  center : Fin (n + 1) → ℝ
  seam : Fin n → ℝ
  next_center : ∀ i,
    center i.succ - center i.castSucc =
      P.rightRadius i.castSucc + P.leftRadius i.succ +
        ((L i true : ℝ) + (L i false : ℝ)) * P.period i.castSucc.succ
  seam_eq : ∀ i, seam i =
    center i.castSucc + P.rightRadius i.castSucc +
      (L i true : ℝ) * P.period i.castSucc.succ
  coefficients : Coefficients (d + 1)
  agreement : ∀ i x, x ∈ P.crossSection.cylinder →
    (∀ j : Fin n, j.castSucc < i → seam j ≤ x 0) →
    (∀ j : Fin n, i ≤ j.castSucc → x 0 < seam j) →
    coefficients.sameAt (P.localCoefficient i) x (along (-center i) x)

end BorisovGolovina

namespace BorisovGolovina

open Set Filter MeasureTheory
open scoped Topology

/-- A point of the outlet Floquet pencil can be represented by a nonzero quasiperiodic
solution on the full cylinder. Changing quasi-momentum by 2π/T gives the same multiplier. -/
def IsBlochWave {d : ℕ} (cross : CrossSection d) (A : Coefficients (d + 1))
    (T : ℝ) (z τ : ℂ) (w : DirichletJet cross.cylinder) : Prop :=
  SolvesWeakly A w z ∧
  ¬ (w.value =ᵐ[volume.restrict cross.cylinder] 0) ∧
  ∀ᵐ x ∂volume.restrict cross.cylinder,
    w.value (along T x) = Complex.exp (Complex.I * τ * (T : ℂ)) * w.value x

/-- An analytically continued quasi-momentum and its Bloch wave near a real energy. -/
structure BlochBranch {d : ℕ} (cross : CrossSection d) (A : Coefficients (d + 1))
    (T energy : ℝ) (U : Set ℂ) where
  momentum : ℂ → ℂ
  wave : ℂ → DirichletJet cross.cylinder
  valid : ∀ z ∈ U, IsBlochWave cross A T z (momentum z) (wave z)
  analyticMomentum : AnalyticOnNhd ℂ momentum U
  real_at_center : (momentum energy).im = 0
  slope_real : (deriv momentum (energy : ℂ)).im = 0
  slope_ne_zero : (deriv momentum (energy : ℂ)).re ≠ 0
  weak_analytic_wave : ∀ φ : Point (d + 1) → ℂ, Continuous φ → HasCompactSupport φ →
    AnalyticOnNhd ℂ (fun z => ∫ x in cross.cylinder, (wave z).value x * star (φ x)) U

/-- The propagating branches are exhaustive in a fixed horizontal strip, as in §2.2. -/
structure OutletChart {d : ℕ} (cross : CrossSection d) (A : Coefficients (d + 1))
    (T energy : ℝ) (U : Set ℂ) where
  gammaMinus : ℝ
  gammaPlus : ℝ
  gammaMinus_neg : gammaMinus < 0
  gammaPlus_pos : 0 < gammaPlus
  count : ℕ
  branch : Fin count → BlochBranch cross A T energy U
  inside_strip : ∀ i z, z ∈ U →
    gammaMinus < ((branch i).momentum z).im ∧ ((branch i).momentum z).im < gammaPlus
  spans_pencil : ∀ z ∈ U, ∀ τ : ℂ, -(Real.pi / T) < τ.re → τ.re ≤ Real.pi / T →
    gammaMinus < τ.im → τ.im < gammaPlus →
    ∀ w : DirichletJet cross.cylinder, IsBlochWave cross A T z τ w →
    ∃ c : Fin count → ℂ,
      (∀ i,
        Complex.exp (Complex.I * (branch i).momentum z * (T : ℂ)) ≠
          Complex.exp (Complex.I * τ * (T : ℂ)) → c i = 0) ∧
      ∀ᵐ x ∂volume.restrict cross.cylinder, w.value x = ∑ i, c i * ((branch i).wave z).value x

/-- The weighted two-jet condition of (2.8). It is equivalent by the product rule to having
the exponential weight times the field in H². The strict half-line avoids seams. -/
def WeightedJet {d : ℕ} {Ω : Set (Point (d + 1))} (u : DirichletJet Ω)
    (E : Set (Point (d + 1))) (γ : ℝ) : Prop :=
  let w : Point (d + 1) → ℂ := fun x => (Real.exp (γ * x 0) : ℂ)
  MemLp (fun x => w x * u.value x) 2 (volume.restrict E) ∧
  (∀ i, MemLp (fun x => w x * u.first i x) 2 (volume.restrict E)) ∧
  (∀ i j, MemLp (fun x => w x * u.second i j x) 2 (volume.restrict E))

/-- All definitions use the source's homogeneous outgoing criterion, rather than a selected
finite collection of transverse modes. -/
def ResonanceAt {d n : ℕ} {P : CylinderProfiles d n} {L : Separation n}
    (G : Gluing P L) {energy : ℝ} {U : Set ℂ}
    (left : OutletChart P.crossSection (P.leftBackground 0) (P.period 0) energy U)
    (right : OutletChart P.crossSection (P.rightBackground (Fin.last n))
      (P.period (Fin.last (n + 1))) energy U) (z : ℂ) : Prop :=
  let Ω := P.crossSection.cylinder
  let Eleft := Ω ∩ {x | x 0 < G.center 0 - P.leftRadius 0}
  let Eright := Ω ∩ {x | G.center (Fin.last n) + P.rightRadius (Fin.last n) < x 0}
  z ∈ U ∧ ∃ v wleft wright : DirichletJet Ω,
    SolvesWeakly G.coefficients v z ∧
    ¬ (v.value =ᵐ[volume.restrict Ω] 0) ∧
    WeightedJet wleft Eleft left.gammaMinus ∧ WeightedJet wright Eright right.gammaPlus ∧
    (∃ c : Fin left.count → ℂ,
      (∀ i, 0 ≤ (deriv (left.branch i).momentum (energy : ℂ)).re → c i = 0) ∧
      ∀ᵐ x ∂volume.restrict Eleft, v.value x = wleft.value x +
        ∑ i, c i * ((left.branch i).wave z).value (along (-G.center 0) x)) ∧
    (∃ c : Fin right.count → ℂ,
      (∀ i, (deriv (right.branch i).momentum (energy : ℂ)).re ≤ 0 → c i = 0) ∧
      ∀ᵐ x ∂volume.restrict Eright, v.value x = wright.value x +
        ∑ i, c i * ((right.branch i).wave z).value (along (-G.center (Fin.last n)) x))

/-- Uniformly finitely many resonances in a fixed neighborhood as all distances go to infinity. -/
def UniformlyFiniteResonances {n : ℕ} (energy : ℝ)
    (isResonance : Separation n → ℂ → Prop) : Prop :=
  ∃ radius : ℝ, 0 < radius ∧ ∃ N : ℕ,
    ∀ᶠ L in (atTop : Filter (Separation n)),
      ∀ z : Fin (N + 1) → ℂ,
        (∀ i, z i ∈ Metric.ball (energy : ℂ) radius) →
        (∀ i, isResonance L (z i)) → ¬ Function.Injective z

/-- The published necessity assertion, in outgoing-solution and singular-Weyl form. -/
def NecessityConjecture : Prop :=
  ∀ (d n : ℕ) (P : CylinderProfiles d n) (energy : ℝ) (U : Set ℂ),
    IsOpen U → (energy : ℂ) ∈ U →
    ∀ (left : OutletChart P.crossSection (P.leftBackground 0) (P.period 0) energy U)
      (right : OutletChart P.crossSection (P.rightBackground (Fin.last n))
        (P.period (Fin.last (n + 1))) energy U)
      (glue : ∀ L, Gluing P L),
    (∀ᶠ L in (atTop : Filter (Separation n)), ∀ᶠ E in 𝓝 energy,
      Nonempty (SingularWeyl P.crossSection.cylinder (glue L).coefficients E)) →
    (∃ i : Fin n, Nonempty (SingularWeyl P.crossSection.cylinder
      (P.rightBackground i.castSucc) energy)) →
    ¬ UniformlyFiniteResonances energy (fun L z => ResonanceAt (glue L) left right z)

end BorisovGolovina

namespace OMA.S_arxiv_2008_07289

theorem main : BorisovGolovina.NecessityConjecture := by sorry

end OMA.S_arxiv_2008_07289
