import OMAStatements.S_arxiv_2008_07289
import Mathlib

open MeasureTheory Set
open scoped ContDiff

namespace BorisovGolovina

open Set MeasureTheory
open scoped Real ContDiff

private def transverseCoordinate : Point 1 ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ

private theorem transverseCoordinate_apply (y : Point 1) : transverseCoordinate y = y 0 := rfl

private theorem coordinate_fderiv (y : Point 1) :
    fderiv ℝ transverseCoordinate y = transverseCoordinate.toContinuousLinearMap :=
  transverseCoordinate.toContinuousLinearMap.fderiv

private theorem coordinate_nonzero :
    transverseCoordinate.toContinuousLinearMap ≠ 0 := by
  intro he
  have hh := DFunLike.congr_fun he (transverseCoordinate.symm 1)
  simp at hh

/-- The strip (0,π) is within the source's general C² cross-section class. -/
noncomputable def stripSection : CrossSection 1 := by
  let Y : Set (Point 1) := transverseCoordinate ⁻¹' Ioo 0 π
  have hY : Y = transverseCoordinate.symm '' Ioo 0 π := by
    ext x
    constructor
    · intro hx
      exact ⟨transverseCoordinate x, hx, transverseCoordinate.symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      exact mem_preimage.mpr (by simpa using hy)
  refine ⟨Y, ?_, isOpen_Ioo.preimage transverseCoordinate.continuous, ?_, ?_, ?_⟩
  · refine ⟨transverseCoordinate.symm (π / 2), ?_⟩
    change transverseCoordinate (transverseCoordinate.symm (π / 2)) ∈ Ioo 0 π
    simpa using (show π / 2 ∈ Ioo (0 : ℝ) π by constructor <;> linarith [Real.pi_pos])
  · rw [hY]
    exact (isConnected_Ioo Real.pi_pos).image _ transverseCoordinate.symm.continuous.continuousOn
  · rw [hY]
    exact (isCompact_Icc.image transverseCoordinate.symm.continuous).isBounded.subset
      (image_mono Ioo_subset_Icc_self)
  · intro y hy
    change y ∈ frontier (transverseCoordinate.toHomeomorph ⁻¹' Ioo 0 π) at hy
    rw [← transverseCoordinate.toHomeomorph.preimage_frontier,
      frontier_Ioo Real.pi_pos] at hy
    have hEnd : transverseCoordinate y = 0 ∨ transverseCoordinate y = π := by
      simpa using hy
    have hcd : ContDiff ℝ 2 (fun x => transverseCoordinate x) :=
      transverseCoordinate.toContinuousLinearMap.contDiff
    rcases hEnd with h0 | hπ
    · let U : Set (Point 1) := {x | transverseCoordinate x < π}
      let g : Point 1 → ℝ := fun x => -transverseCoordinate x
      have hg : ContDiff ℝ 2 g := hcd.neg
      refine ⟨U, isOpen_lt transverseCoordinate.continuous continuous_const, ?_, g,
        hg.contDiffOn, by simp [g,h0], ?_, ?_⟩
      · show transverseCoordinate y < π
        simpa [h0] using Real.pi_pos
      · rw [show fderiv ℝ g y = -transverseCoordinate.toContinuousLinearMap from
          (transverseCoordinate.toContinuousLinearMap.hasFDerivAt.neg).fderiv]
        exact neg_ne_zero.mpr coordinate_nonzero
      · ext x
        change (0 < transverseCoordinate x ∧ transverseCoordinate x < π) ∧
          transverseCoordinate x < π ↔ -transverseCoordinate x < 0 ∧ transverseCoordinate x < π
        simp
    · let U : Set (Point 1) := {x | 0 < transverseCoordinate x}
      let g : Point 1 → ℝ := fun x => transverseCoordinate x - π
      have hg : ContDiff ℝ 2 g := hcd.sub contDiff_const
      refine ⟨U, isOpen_lt continuous_const transverseCoordinate.continuous, ?_, g,
        hg.contDiffOn, by simp [g,hπ], ?_, ?_⟩
      · show 0 < transverseCoordinate y
        simpa [hπ] using Real.pi_pos
      · rw [show fderiv ℝ g y = transverseCoordinate.toContinuousLinearMap from
          (transverseCoordinate.toContinuousLinearMap.hasFDerivAt.sub_const π).fderiv]
        exact coordinate_nonzero
      · ext x
        change (0 < transverseCoordinate x ∧ transverseCoordinate x < π) ∧
          0 < transverseCoordinate x ↔ transverseCoordinate x - π < 0 ∧ 0 < transverseCoordinate x
        simp [sub_neg, and_comm]

theorem mem_strip_cylinder (x : Point 2) :
    x ∈ stripSection.cylinder ↔ x 1 ∈ Ioo (0 : ℝ) π := Iff.rfl

end BorisovGolovina

namespace BorisovGolovina

open MeasureTheory Set Filter Topology
open scoped ContDiff Real

/-- A separated longitudinal/transverse test, in the original ambient coordinates. -/
def stripTest (φ ψ : ℝ → ℝ) (x : Point 2) : ℝ := φ (x 0) * ψ (x 1)

theorem stripTest_smooth {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (stripTest φ ψ) := by
  let L₀ : Point 2 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let L₁ : Point 2 →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  exact (hφ.comp L₀.contDiff).mul (hψ.comp L₁.contDiff)

private theorem stripTest_support {φ ψ : ℝ → ℝ} :
    tsupport (stripTest φ ψ) ⊆ {x | x 0 ∈ tsupport φ ∧ x 1 ∈ tsupport ψ} := by
  apply closure_minimal
  · intro x hx
    change stripTest φ ψ x ≠ 0 at hx
    exact ⟨subset_closure (mul_ne_zero_iff.mp hx).1, subset_closure (mul_ne_zero_iff.mp hx).2⟩
  · have h₀ : Continuous (fun x : Point 2 => x 0) := continuous_apply 0
    have h₁ : Continuous (fun x : Point 2 => x 1) := continuous_apply 1
    exact ((isClosed_tsupport φ).preimage h₀).inter ((isClosed_tsupport ψ).preimage h₁)

theorem stripTest_compactSupport {φ ψ : ℝ → ℝ}
    (hφ : HasCompactSupport φ) (hψ : HasCompactSupport ψ) :
    HasCompactSupport (stripTest φ ψ) := by
  let e := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  have hp : IsCompact (tsupport φ ×ˢ tsupport ψ) := hφ.prod hψ
  have h : IsCompact (e ⁻¹' (tsupport φ ×ˢ tsupport ψ)) :=
    e.toHomeomorph.isCompact_preimage.mpr hp
  exact h.of_isClosed_subset (isClosed_tsupport _) stripTest_support

theorem stripTest_supported_inside {φ ψ : ℝ → ℝ}
    (hψ : tsupport ψ ⊆ Ioo (0 : ℝ) π) :
    tsupport (stripTest φ ψ) ⊆ stripSection.cylinder := by
  intro x hx
  exact (mem_strip_cylinder x).mpr (hψ (stripTest_support hx).2)

theorem stripTest_derivative {φ ψ : ℝ → ℝ}
    (hφ : Differentiable ℝ φ) (hψ : Differentiable ℝ ψ) (x : Point 2) :
    fderiv ℝ (stripTest φ ψ) x (Pi.single 0 1) = deriv φ (x 0) * ψ (x 1) ∧
      fderiv ℝ (stripTest φ ψ) x (Pi.single 1 1) = φ (x 0) * deriv ψ (x 1) := by
  have hφx := (hφ (x 0)).hasDerivAt.comp_hasFDerivAt x
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).hasFDerivAt
  have hψx := (hψ (x 1)).hasDerivAt.comp_hasFDerivAt x
    (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).hasFDerivAt
  have h : HasFDerivAt (stripTest φ ψ) _ x := hφx.mul hψx
  rw [h.fderiv]
  constructor <;>
    simp [smul_eq_mul, mul_comm]

end BorisovGolovina

namespace BorisovGolovina

open MeasureTheory Set
open scoped ContDiff

private theorem LocallyL2On.locallyIntegrable {d : ℕ} {Ω : Set (Point d)}
    {u : Point d → ℂ} (hu : LocallyL2On Ω u) :
    LocallyIntegrable u (volume.restrict Ω) := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  have hM : IsFiniteMeasure (volume.restrict (Ω ∩ K)) :=
    MeasureTheory.isFiniteMeasure_restrict.mpr
      ((measure_mono inter_subset_right).trans_lt hK.measure_lt_top).ne
  rw [IntegrableOn, Measure.restrict_restrict hK.measurableSet, inter_comm]
  exact (hu K hK).integrable (by norm_num)

/-- Locally square-integrable weak coordinate derivatives are unique almost everywhere. -/
theorem weakPartial_unique {d : ℕ} {Ω : Set (Point d)} (hΩ : IsOpen Ω)
    {u v w : Point d → ℂ} (j : Fin d)
    (hv : LocallyL2On Ω v) (hw : LocallyL2On Ω w)
    (h₁ : WeakPartial Ω j u v) (h₂ : WeakPartial Ω j u w) :
    v =ᵐ[volume.restrict Ω] w := by
  have hvi := hv.locallyIntegrable
  have hwi := hw.locallyIntegrable
  have hz := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((hvi.sub hwi).locallyIntegrableOn Ω) (by
      intro φ hφ hsφ hsub
      have hvφ := hvi.integrable_smul_left_of_hasCompactSupport hφ.continuous hsφ
      have hwφ := hwi.integrable_smul_left_of_hasCompactSupport hφ.continuous hsφ
      have hI := (h₁ φ hφ hsφ hsub).symm.trans (h₂ φ hφ hsφ hsub)
      change (∫ x in Ω, φ x • (v x - w x)) = 0
      simp_rw [smul_sub]
      rw [integral_sub hvφ hwφ]
      apply sub_eq_zero.mpr
      exact neg_injective hI)
  filter_upwards [hz, ae_restrict_mem hΩ.measurableSet] with x hx hxΩ
  exact sub_eq_zero.mp (hx hxΩ)

private lemma weakPartial_restrict {d : ℕ} {Ω U : Set (Point d)}
    {u v : Point d → ℂ} {j : Fin d} (hU : U ⊆ Ω) (h : WeakPartial Ω j u v) :
    WeakPartial U j u v := by
  intro φ hφ hs hSupp
  have hLeft {B : Set (Point d)} (hB : U ⊆ B) :
      (∫ x in B, ((fderiv ℝ φ x (Pi.single j 1) : ℝ) : ℂ) * u x) =
      ∫ x, ((fderiv ℝ φ x (Pi.single j 1) : ℝ) : ℂ) * u x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      have hn : x ∉ tsupport φ := fun hxφ => hx (hB (hSupp hxφ))
      simp [fderiv_of_notMem_tsupport ℝ hn]
  have hRight {B : Set (Point d)} (hB : U ⊆ B) :
      (∫ x in B, (φ x : ℂ) * v x) = ∫ x, (φ x : ℂ) * v x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      have hn : x ∉ tsupport φ := fun hxφ => hx (hB (hSupp hxφ))
      simp [image_eq_zero_of_notMem_tsupport hn]
  have hTest := h φ hφ hs (hSupp.trans hU)
  rw [hLeft hU, hRight hU] at hTest
  rw [hLeft Subset.rfl, hRight Subset.rfl]
  exact hTest

private theorem LocallyL2On.mono {d : ℕ} {Ω U : Set (Point d)}
    {f : Point d → ℂ} (hU : U ⊆ Ω) (h : LocallyL2On Ω f) : LocallyL2On U f := by
  intro K hK
  exact (h K hK).mono_measure (Measure.restrict_mono (inter_subset_inter_left K hU) le_rfl)

/-- The weak derivative of a Dirichlet function extended by zero agrees with its interior weak
derivative inside and vanishes on the open exterior. No normal derivative trace is used. -/
theorem zeroExtension_derivative {d : ℕ} {Ω : Set (Point d)} (hΩ : IsOpen Ω)
    (u : DirichletJet Ω) (j : Fin d) {w : Point d → ℂ}
    (hw : LocallyL2On univ w)
    (h : WeakPartial univ j (Ω.indicator u.value) w) :
    w =ᵐ[volume.restrict Ω] u.first j ∧
      w =ᵐ[volume.restrict (interior Ωᶜ)] 0 := by
  have hz1 : WeakPartial Ω j (Ω.indicator u.value) (u.first j) := by
    intro φ hφ hs hφΩ
    rw [show (∫ x in Ω, ((fderiv ℝ φ x (Pi.single j 1) : ℝ) : ℂ) * Ω.indicator u.value x) =
        ∫ x in Ω, ((fderiv ℝ φ x (Pi.single j 1) : ℝ) : ℂ) * u.value x by
      apply setIntegral_congr_fun hΩ.measurableSet
      intro x hx
      simp only [indicator_of_mem hx]]
    exact u.is_first j φ hφ hs hφΩ
  have hz2 : WeakPartial (interior Ωᶜ) j (Ω.indicator u.value) 0 := by
    intro φ _ _ _
    have hI : (∫ x in interior Ωᶜ, ((fderiv ℝ φ x (Pi.single j 1) : ℝ) : ℂ) *
        Ω.indicator u.value x) = 0 := by
      rw [← integral_zero]
      apply setIntegral_congr_fun isOpen_interior.measurableSet
      intro x hx
      simp only [indicator_of_notMem (interior_subset hx), mul_zero]
    simp only [hI, Pi.zero_apply, mul_zero, integral_zero, neg_zero]
  refine ⟨weakPartial_unique hΩ j (hw.mono (subset_univ _)) (u.first_locallyL2 j)
    (weakPartial_restrict (subset_univ _) h) hz1, ?_⟩
  have hzero : LocallyL2On (d := d) (interior Ωᶜ) (fun _ => (0 : ℂ)) :=
    fun _ _ => MemLp.zero'
  exact weakPartial_unique isOpen_interior j (hw.mono (subset_univ _)) hzero
    (weakPartial_restrict (subset_univ _) h) hz2

end BorisovGolovina

open Filter Set Topology
open scoped Real ContDiff

namespace BorisovGolovina

/-- A transverse Dirichlet sine cut off in two ε-neighborhoods of the endpoints. -/
noncomputable def sineCutoff (n : ℤ) (ε x : ℝ) : ℝ :=
  Real.smoothTransition (x / ε - 1) * Real.smoothTransition ((π - x) / ε - 1) *
    Real.sin (n * x)

theorem sineCutoff_smooth (n : ℤ) (ε : ℝ) :
    ContDiff ℝ ∞ (sineCutoff n ε) := by
  unfold sineCutoff
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop)) |>.mul (by fun_prop)

theorem sineCutoff_support (n : ℤ) {ε : ℝ} (hε : 0 < ε) :
    tsupport (sineCutoff n ε) ⊆ Icc ε (π - ε) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  change sineCutoff n ε x ≠ 0 at hx
  unfold sineCutoff at hx
  have hLeft := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hx).1).1
  have hRight := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hx).1).2
  have hL : 0 < x / ε - 1 := lt_of_not_ge fun h => hLeft (Real.smoothTransition.zero_of_nonpos h)
  have hR : 0 < (π - x) / ε - 1 :=
    lt_of_not_ge fun h => hRight (Real.smoothTransition.zero_of_nonpos h)
  exact ⟨by
      have hh := (lt_div_iff₀ hε).mp (show 1 < x / ε by linarith)
      linarith,
    by
      have hh := (lt_div_iff₀ hε).mp (show 1 < (π - x) / ε by linarith)
      linarith⟩

theorem sineCutoff_test (n : ℤ) {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (sineCutoff n ε) ∧ tsupport (sineCutoff n ε) ⊆ Ioo (0 : ℝ) π := by
  refine ⟨isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (sineCutoff_support n hε), ?_⟩
  intro x hx
  have hx' := sineCutoff_support n hε hx
  exact ⟨hε.trans_le hx'.1, by linarith [hx'.2]⟩

theorem sineCutoff_eq_sine_on_middle (n : ℤ) {ε x : ℝ} (hε : 0 < ε)
    (h₁ : 2 * ε ≤ x) (h₂ : x ≤ π - 2 * ε) :
    sineCutoff n ε x = Real.sin (n * x) := by
  unfold sineCutoff
  rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, one_mul, one_mul]
  · have hh := (le_div_iff₀ hε).mpr (show 2 * ε ≤ π - x by linarith)
    linarith
  · have hh := (le_div_iff₀ hε).mpr h₁
    linarith

/-- A sufficiently thin cutoff also preserves the sine derivative exactly in the interior. -/
theorem sineCutoff_deriv_on_middle (n : ℤ) {ε x : ℝ} (hε : 0 < ε)
    (h₁ : 2 * ε < x) (h₂ : x < π - 2 * ε) :
    deriv (sineCutoff n ε) x = (n : ℝ) * Real.cos (n * x) := by
  have hE : sineCutoff n ε =ᶠ[𝓝 x] fun x => Real.sin (n * x) := by
    filter_upwards [Ioo_mem_nhds h₁ h₂] with y hy
    exact sineCutoff_eq_sine_on_middle n hε hy.1.le hy.2.le
  rw [hE.deriv_eq]
  have h := (Real.hasDerivAt_sin ((n : ℝ) * x)).comp x
    ((hasDerivAt_id x).const_mul (n : ℝ))
  simp [mul_comm]

private theorem transition_deriv_zero {x : ℝ} (hx : x ∉ Icc (0 : ℝ) 1) :
    deriv Real.smoothTransition x = 0 := by
  by_cases h : x < 0
  · have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h] with y hy
      exact Real.smoothTransition.zero_of_nonpos hy.le
    rw [he.deriv_eq, deriv_const]
  · have h' : 1 < x := lt_of_not_ge fun hx' => hx ⟨le_of_not_gt h, hx'⟩
    have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds h'] with y hy
      exact Real.smoothTransition.one_of_one_le hy.le
    rw [he.deriv_eq, deriv_const]

private theorem transition_deriv_bounded :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |deriv Real.smoothTransition x| ≤ M := by
  have hc : Continuous (fun x => |deriv Real.smoothTransition x|) :=
    ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by norm_num)).abs
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image hc.continuousOn
  refine ⟨max M 0, le_max_right M 0, ?_⟩
  intro x
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (hM (mem_image_of_mem _ hx)).trans (le_max_left M 0)
  · rw [transition_deriv_zero hx, abs_zero]
    exact le_max_right M 0

private theorem sine_abs_near_right (n : ℤ) (x : ℝ) :
    |Real.sin (n * x)| ≤ |(n : ℝ)| * |π - x| := by
  have hs : Real.sin ((n : ℝ) * (π - x)) = -((-1 : ℝ) ^ n) * Real.sin (n * x) := by
    rw [mul_sub, Real.sin_int_mul_pi_sub, neg_mul]
  have h := Real.abs_sin_le_abs (x := (n : ℝ) * (π - x))
  rw [hs, abs_mul, abs_neg, abs_zpow, abs_neg, abs_one, one_zpow, one_mul, abs_mul] at h
  exact h

/-- Uniformly bounded derivatives for the truncated sine tests.
The reciprocal width is canceled by the sine vanishing at each endpoint. -/
theorem sineCutoff_derivatives_bounded (n : ℤ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε, 0 < ε → ∀ x, |deriv (sineCutoff n ε) x| ≤ K := by
  obtain ⟨M, hM0, hM⟩ := transition_deriv_bounded
  refine ⟨2 * (2 * M * |(n : ℝ)|) + |(n : ℝ)|, by positivity, ?_⟩
  intro ε hε x
  let L := x / ε - 1
  let R := (π - x) / ε - 1
  let s := Real.sin ((n : ℝ) * x)
  let c := Real.cos ((n : ℝ) * x)
  have hleft : HasDerivAt (fun y => Real.smoothTransition (y / ε - 1))
      (deriv Real.smoothTransition L * (1 / ε)) x := by
    apply ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)).differentiableAt.hasDerivAt.comp
    exact ((hasDerivAt_id x).div_const ε).sub_const 1
  have hright : HasDerivAt (fun y => Real.smoothTransition ((π - y) / ε - 1))
      (deriv Real.smoothTransition R * (-1 / ε)) x := by
    apply ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)).differentiableAt.hasDerivAt.comp
    exact (((hasDerivAt_id x).const_sub π).div_const ε).sub_const 1
  have hs : HasDerivAt (fun y => Real.sin ((n : ℝ) * y)) (c * (n : ℝ)) x := by
    simpa only [mul_one, Function.comp_def, c] using (Real.hasDerivAt_sin ((n : ℝ) * x)).comp x
      ((hasDerivAt_id x).const_mul (n : ℝ))
  have hD : HasDerivAt (sineCutoff n ε) _ x := (hleft.mul hright).mul hs
  let a := deriv Real.smoothTransition L * (1 / ε) * Real.smoothTransition R * s
  let b := Real.smoothTransition L * (deriv Real.smoothTransition R * (-1 / ε)) * s
  let d := Real.smoothTransition L * Real.smoothTransition R * (c * (n : ℝ))
  have hEq : deriv (sineCutoff n ε) x = a + b + d := by
    rw [hD.deriv]
    dsimp only [a, b, d, L, R, s, c, Pi.mul_apply]
    ring
  have hθ (t : ℝ) : |Real.smoothTransition t| ≤ 1 := by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg t)]
    exact Real.smoothTransition.le_one t
  have hA : |a| ≤ 2 * M * |(n : ℝ)| := by
    by_cases hL : L ∈ Icc (0 : ℝ) 1
    · have hBounds : ε ≤ x ∧ x ≤ 2 * ε := by
        have hh₁ := (le_div_iff₀ hε).mp (show 1 ≤ x / ε by dsimp only [L] at hL; linarith [hL.1])
        have hh₂ := (div_le_iff₀ hε).mp (show x / ε ≤ 2 by dsimp only [L] at hL; linarith [hL.2])
        exact ⟨by simpa only [one_mul] using hh₁, hh₂⟩
      have hS : |s| ≤ |(n : ℝ)| * (2 * ε) := by
        unfold s
        apply Real.abs_sin_le_abs.trans
        rw [abs_mul, abs_of_nonneg (hε.le.trans hBounds.1)]
        exact mul_le_mul_of_nonneg_left hBounds.2 (abs_nonneg _)
      have hC : |1 / ε| = 1 / ε := abs_of_nonneg (by positivity)
      dsimp only [a]
      simp only [abs_mul, hC]
      calc
        _ ≤ M * (1 / ε) * 1 * (|(n : ℝ)| * (2 * ε)) := by gcongr; exact hM L; exact hθ R
        _ = _ := by field_simp
    · dsimp only [a]
      rw [transition_deriv_zero hL, zero_mul, zero_mul, zero_mul, abs_zero]
      positivity
  have hB : |b| ≤ 2 * M * |(n : ℝ)| := by
    by_cases hR : R ∈ Icc (0 : ℝ) 1
    · have hBounds : ε ≤ π - x ∧ π - x ≤ 2 * ε := by
        have hh₁ := (le_div_iff₀ hε).mp (show 1 ≤ (π - x) / ε by dsimp only [R] at hR; linarith [hR.1])
        have hh₂ := (div_le_iff₀ hε).mp (show (π - x) / ε ≤ 2 by dsimp only [R] at hR; linarith [hR.2])
        exact ⟨by simpa only [one_mul] using hh₁, hh₂⟩
      have hS : |s| ≤ |(n : ℝ)| * (2 * ε) := by
        unfold s
        apply (sine_abs_near_right n x).trans
        rw [abs_of_nonneg (hε.le.trans hBounds.1)]
        exact mul_le_mul_of_nonneg_left hBounds.2 (abs_nonneg _)
      have hC : |-1 / ε| = 1 / ε := by rw [abs_div, abs_neg, abs_one, abs_of_pos hε]
      dsimp only [b]
      simp only [abs_mul, hC]
      calc
        _ ≤ 1 * (M * (1 / ε)) * (|(n : ℝ)| * (2 * ε)) := by gcongr; exact hθ L; exact hM R
        _ = _ := by field_simp
    · dsimp only [b]
      rw [transition_deriv_zero hR, zero_mul, mul_zero, zero_mul, abs_zero]
      positivity
  have hd : |d| ≤ |(n : ℝ)| := by
    dsimp only [d]
    simp only [abs_mul]
    calc
      _ ≤ 1 * 1 * (1 * |(n : ℝ)|) := by
        gcongr
        · exact hθ L
        · exact hθ R
        · exact Real.abs_cos_le_one _
      _ = _ := by ring
  rw [hEq]
  exact (abs_add_le (a + b) d).trans (by linarith [abs_add_le a b])

end BorisovGolovina

namespace BorisovGolovina

open Filter Set Topology MeasureTheory
open scoped Real ContDiff

private theorem testIntegralLimit {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {field : α → ℂ} (hf : Integrable field μ) {coord : α → ℝ}
    (hc : Measurable coord) {test : ℝ → ℝ → ℝ} {target : ℝ → ℝ} {K : ℝ}
    (hm : ∀ ε, Continuous (test ε))
    (hK : ∀ ε, 0 < ε → ∀ x, |test ε x| ≤ K)
    (hL : ∀ᵐ x ∂μ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), test ε (coord x) = target (coord x)) :
    Tendsto (fun ε => ∫ x, test ε (coord x) • field x ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x, target (coord x) • field x ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x => K * ‖field x‖)
  · exact Eventually.of_forall fun ε =>
      ((hm ε).measurable.comp hc).aestronglyMeasurable.smul hf.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact Eventually.of_forall fun x => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hK ε hε (coord x)) (norm_nonneg _)
  · exact (hf.norm.const_mul K)
  · filter_upwards [hL] with x hx
    exact tendsto_const_nhds.congr' (hx.mono fun _ hε =>
      congrArg (fun a : ℝ => a • field x) hε.symm)

/-- The derivative of a smoothly truncated sine converges under any integrable pairing
concentrated in the interior of the Dirichlet interval. -/
theorem tendsto_sineCutoff_deriv_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (n : ℤ) {field : α → ℂ} (hf : Integrable field μ) {coord : α → ℝ}
    (hc : Measurable coord) (hΩ : ∀ᵐ x ∂μ, coord x ∈ Ioo (0 : ℝ) π) :
    Tendsto (fun ε => ∫ x, deriv (sineCutoff n ε) (coord x) • field x ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x, ((n : ℝ) * Real.cos (n * coord x)) • field x ∂μ)) := by
  obtain ⟨K, _, hK⟩ := sineCutoff_derivatives_bounded n
  refine testIntegralLimit (target := fun x => (n : ℝ) * Real.cos (n * x))
    hf hc (fun ε => (sineCutoff_smooth n ε).continuous_deriv (by norm_num))
    hK ?_
  filter_upwards [hΩ] with x hx
  have hδ : 0 < min (coord x / 2) ((π - coord x) / 2) := by
    exact lt_min (by linarith [hx.1]) (by linarith [hx.2])
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with ε hε hδ'
  change ε < min (coord x / 2) ((π - coord x) / 2) at hδ'
  exact sineCutoff_deriv_on_middle n hε (by linarith [lt_min_iff.mp hδ' |>.1])
    (by linarith [lt_min_iff.mp hδ' |>.2])

/-- The smoothly truncated sine converges under any integrable pairing in the interior. -/
theorem tendsto_sineCutoff_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (n : ℤ) {field : α → ℂ} (hf : Integrable field μ) {coord : α → ℝ}
    (hc : Measurable coord) (hΩ : ∀ᵐ x ∂μ, coord x ∈ Ioo (0 : ℝ) π) :
    Tendsto (fun ε => ∫ x, sineCutoff n ε (coord x) • field x ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x, Real.sin (n * coord x) • field x ∂μ)) := by
  refine testIntegralLimit (K := 1) (target := fun x => Real.sin (n * x)) hf hc (fun ε => (sineCutoff_smooth n ε).continuous) ?_ ?_
  · intro ε _ x
    unfold sineCutoff
    simp only [abs_mul]
    have ht (y : ℝ) : |Real.smoothTransition y| ≤ 1 :=
      (abs_of_nonneg (Real.smoothTransition.nonneg y)).trans_le (Real.smoothTransition.le_one y)
    calc
      _ ≤ (1 : ℝ) * 1 * 1 := by
        gcongr
        · exact ht _
        · exact ht _
        · exact Real.abs_sin_le_one _
      _ = _ := by norm_num
  · filter_upwards [hΩ] with x hx
    have hδ : 0 < min (coord x / 2) ((π - coord x) / 2) := by
      exact lt_min (by linarith [hx.1]) (by linarith [hx.2])
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with ε hε hδ'
    change ε < min (coord x / 2) ((π - coord x) / 2) at hδ'
    exact sineCutoff_eq_sine_on_middle n hε (by linarith [lt_min_iff.mp hδ' |>.1])
      (by linarith [lt_min_iff.mp hδ' |>.2])

end BorisovGolovina

namespace BorisovGolovina

open MeasureTheory Set Filter Topology
open scoped Real ContDiff

private theorem ae_transverse_in_strip :
    ∀ᵐ p : Point 2 ∂volume.restrict stripSection.cylinder, p 1 ∈ Ioo (0 : ℝ) π := by
  have hs : MeasurableSet stripSection.cylinder := by
    suffices h : stripSection.cylinder = (fun x : Point 2 => x 1) ⁻¹' Ioo (0 : ℝ) π by
      rw [h]
      exact measurableSet_Ioo.preimage (measurable_pi_apply 1)
    ext p
    exact mem_strip_cylinder p
  exact (ae_restrict_mem hs).mono fun p hp => (mem_strip_cylinder p).mp hp

private theorem weighted_strip_integrable {f : Point 2 → ℂ}
    (hf : LocallyL2On stripSection.cylinder f)
    {φ : ℝ → ℝ} (hc : Continuous φ) (hs : HasCompactSupport φ) :
    Integrable (fun p => φ (p 0) • f p) (volume.restrict stripSection.cylinder) := by
  let bump : ContDiffBump (π / 2) :=
    ⟨π, 2 * π, Real.pi_pos, by linarith [Real.pi_pos]⟩
  let η : ℝ → ℝ := bump
  have hη : Continuous η := bump.continuous
  have hηs : HasCompactSupport η := bump.hasCompactSupport
  have hC : Continuous (stripTest φ η) := by
    unfold stripTest
    exact (hc.comp (continuous_apply 0)).mul (hη.comp (continuous_apply 1))
  have hi := hf.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hC
    (stripTest_compactSupport hs hηs)
  apply hi.congr
  filter_upwards [ae_transverse_in_strip] with p hp
  have h1 : η (p 1) = 1 := by
    apply bump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> linarith [hp.1, hp.2, Real.pi_pos]
  change ((φ (p 0)) * η (p 1)) • f p = φ (p 0) • f p
  rw [h1, mul_one]

/-- A weak x derivative on the physical strip can be paired with an untruncated transverse sine. -/
theorem weak_x_against_sine (n : ℤ) {u v : Point 2 → ℂ}
    (hu : LocallyL2On stripSection.cylinder u) (hv : LocallyL2On stripSection.cylinder v)
    (h : WeakPartial stripSection.cylinder 0 u v)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsφ : HasCompactSupport φ) :
    (∫ p in stripSection.cylinder, Real.sin (n * p 1) • (deriv φ (p 0) • u p)) =
      -(∫ p in stripSection.cylinder, Real.sin (n * p 1) • (φ (p 0) • v p)) := by
  have hD : Continuous (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2.continuous
  have hLu := tendsto_sineCutoff_integral n (weighted_strip_integrable hu hD hsφ.deriv)
    (measurable_pi_apply 1) ae_transverse_in_strip
  have hLv := tendsto_sineCutoff_integral n (weighted_strip_integrable hv hφ.continuous hsφ)
    (measurable_pi_apply 1) ae_transverse_in_strip
  have hE : (fun ε : ℝ => ∫ p in stripSection.cylinder,
      sineCutoff n ε (p 1) • (deriv φ (p 0) • u p)) =ᶠ[𝓝[>] 0]
      fun ε : ℝ => -(∫ p in stripSection.cylinder,
      sineCutoff n ε (p 1) • (φ (p 0) • v p)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hψ := sineCutoff_smooth n ε
    obtain ⟨hcompact, hsupport⟩ := sineCutoff_test n hε
    have hT := h (stripTest φ (sineCutoff n ε)) (stripTest_smooth hφ hψ)
      (stripTest_compactSupport hsφ hcompact) (stripTest_supported_inside hsupport)
    simp_rw [(fun p => (stripTest_derivative (hφ.differentiable (by norm_num)) (hψ.differentiable
      (by norm_num)) p).1), stripTest, ← Complex.real_smul, mul_comm _ (sineCutoff n ε _),
      mul_smul] at hT
    exact hT
  exact tendsto_nhds_unique hLu (hLv.neg.congr' hE.symm)

/-- A weak y derivative paired with sine vanishes tangential boundary artifacts through the
uniform derivative bound of the cutoff sequence. -/
theorem weak_y_against_sine (n : ℤ) {u v : Point 2 → ℂ}
    (hu : LocallyL2On stripSection.cylinder u) (hv : LocallyL2On stripSection.cylinder v)
    (h : WeakPartial stripSection.cylinder 1 u v)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsφ : HasCompactSupport φ) :
    (∫ p in stripSection.cylinder, ((n : ℝ) * Real.cos (n * p 1)) • (φ (p 0) • u p)) =
      -(∫ p in stripSection.cylinder, Real.sin (n * p 1) • (φ (p 0) • v p)) := by
  have hLu := tendsto_sineCutoff_deriv_integral n
    (weighted_strip_integrable hu hφ.continuous hsφ) (measurable_pi_apply 1) ae_transverse_in_strip
  have hLv := tendsto_sineCutoff_integral n
    (weighted_strip_integrable hv hφ.continuous hsφ) (measurable_pi_apply 1) ae_transverse_in_strip
  have hE : (fun ε : ℝ => ∫ p in stripSection.cylinder,
      deriv (sineCutoff n ε) (p 1) • (φ (p 0) • u p)) =ᶠ[𝓝[>] 0]
      fun ε : ℝ => -(∫ p in stripSection.cylinder,
      sineCutoff n ε (p 1) • (φ (p 0) • v p)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hψ := sineCutoff_smooth n ε
    obtain ⟨hcompact, hsupport⟩ := sineCutoff_test n hε
    have hT := h (stripTest φ (sineCutoff n ε)) (stripTest_smooth hφ hψ)
      (stripTest_compactSupport hsφ hcompact) (stripTest_supported_inside hsupport)
    simp_rw [(fun p => (stripTest_derivative (hφ.differentiable (by norm_num)) (hψ.differentiable
      (by norm_num)) p).2), stripTest, ← Complex.real_smul,
      mul_comm _ (deriv (sineCutoff n ε) _), mul_comm _ (sineCutoff n ε _), mul_smul] at hT
    exact hT
  exact tendsto_nhds_unique hLu (hLv.neg.congr' hE.symm)

end BorisovGolovina

namespace BorisovGolovina

open MeasureTheory Set Filter Topology
open scoped Real

private theorem strip_isOpen : IsOpen stripSection.cylinder := by
  have h : stripSection.cylinder = (fun x : Point 2 => x 1) ⁻¹' Ioo (0 : ℝ) π := by
    ext x
    exact mem_strip_cylinder x
  rw [h]
  exact isOpen_Ioo.preimage (continuous_apply 1)

private theorem strip_horizontal_measure_zero (y : ℝ) :
    volume {p : Point 2 | p 1 = y} = 0 := by
  let e := @MeasurableEquiv.finTwoArrow ℝ _
  let A : Set (ℝ × ℝ) := univ ×ˢ {y}
  have hA : {p : Point 2 | p 1 = y} = e ⁻¹' A := by
    ext p
    simp [e, A, MeasurableEquiv.finTwoArrow]
  have he : MeasurePreserving e volume volume := volume_preserving_finTwoArrow ℝ
  rw [hA, he.measure_preimage (MeasurableSet.prod MeasurableSet.univ (measurableSet_singleton y)).nullMeasurableSet]
  change ((volume : Measure ℝ).prod volume) (univ ×ˢ {y}) = 0
  rw [Measure.prod_prod, measure_singleton, mul_zero]

/-- The zero-extension derivative of a strip Dirichlet jet is the zero extension of the
corresponding interior derivative, as an equality of measurable representatives. -/
theorem strip_zeroExtension_deriv_ae (u : DirichletJet stripSection.cylinder) (j : Fin 2)
    {w : Point 2 → ℂ} (hw : LocallyL2On univ w)
    (h : WeakPartial univ j (stripSection.cylinder.indicator u.value) w) :
    w =ᵐ[volume] stripSection.cylinder.indicator (u.first j) := by
  let Ω := stripSection.cylinder
  obtain ⟨hi, ho⟩ := zeroExtension_derivative strip_isOpen u j hw h
  have hi' := (ae_restrict_iff' strip_isOpen.measurableSet).mp hi
  have ho' := (ae_restrict_iff' isOpen_interior.measurableSet).mp ho
  have hb (y : ℝ) : ∀ᵐ p : Point 2 ∂volume, p 1 ≠ y := by
    rw [ae_iff]
    simpa only [not_not] using strip_horizontal_measure_zero y
  filter_upwards [hi', ho', hb 0, hb π] with p hpi hpo h0 hπ
  change w p = Ω.indicator (u.first j) p
  by_cases hp : p ∈ Ω
  · rw [indicator_of_mem hp]
    exact hpi hp
  · rw [indicator_of_notMem hp]
    have hDisj : p 1 < 0 ∨ π < p 1 := by
      by_contra hn
      push Not at hn
      have hlow := lt_of_le_of_ne hn.1 (Ne.symm h0)
      have hhigh := lt_of_le_of_ne hn.2 hπ
      exact hp ((mem_strip_cylinder p).mpr ⟨hlow, hhigh⟩)
    rcases hDisj with hl | hr
    · apply hpo
      apply mem_interior_iff_mem_nhds.mpr
      refine mem_of_superset ((isOpen_lt (continuous_apply 1) continuous_const).mem_nhds hl) ?_
      intro q hq hqΩ
      exact (not_lt_of_ge ((mem_strip_cylinder q).mp hqΩ).1.le) hq
    · apply hpo
      apply mem_interior_iff_mem_nhds.mpr
      refine mem_of_superset ((isOpen_lt continuous_const (continuous_apply 1)).mem_nhds hr) ?_
      intro q hq hqΩ
      exact (not_lt_of_ge ((mem_strip_cylinder q).mp hqΩ).2.le) hq

end BorisovGolovina

namespace BorisovGolovina

open MeasureTheory Set Filter Topology
open scoped Real ContDiff

/-- Test the actual weak transverse second derivative against a sine, using only the
Dirichlet condition on the original function. -/
theorem weak_y_second_against_sine (n : ℤ) (u : DirichletJet stripSection.cylinder)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsφ : HasCompactSupport φ) :
    (∫ p in stripSection.cylinder, Real.sin (n * p 1) • (φ (p 0) • u.second 1 1 p)) =
    -(n : ℝ)^2 •
      (∫ p in stripSection.cylinder, Real.sin (n * p 1) • (φ (p 0) • u.value p)) := by
  let Ω := stripSection.cylinder
  let a : ℝ → ℝ := fun y => (n : ℝ) * Real.cos (n * y)
  let b : ℝ → ℝ := fun y => -(n : ℝ)^2 * Real.sin (n * y)
  let bump : ContDiffBump (π / 2) := ⟨π, 2 * π, Real.pi_pos, by linarith [Real.pi_pos]⟩
  let J : ℝ → ℝ := fun y => bump y * a y
  have ha : ContDiff ℝ ∞ a := by unfold a; fun_prop
  have hJ : ContDiff ℝ ∞ J := bump.contDiff.mul ha
  have hJs : HasCompactSupport J := by
    exact (show HasCompactSupport ((bump : ℝ → ℝ) * a) from bump.hasCompactSupport.mul_right)
  have hEq (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) π) : J y = a y := by
    have hB : bump y = 1 := by
      apply bump.one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> linarith [hy.1, hy.2, Real.pi_pos]
    change bump y * a y = a y
    rw [hB, one_mul]
  have hdEq (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) π) : deriv J y = b y := by
    have he : J =ᶠ[𝓝 y] a := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with t ht
      exact hEq t ht
    rw [he.deriv_eq]
    have h := ((Real.hasDerivAt_cos ((n : ℝ) * y)).comp y
      ((hasDerivAt_id y).const_mul (n : ℝ))).const_mul (n : ℝ)
    exact h.deriv.trans (by dsimp [b]; ring)
  obtain ⟨w, _, hw⟩ := u.zero_trace
  have hglobal := (hw 1).2 (stripTest φ J) (stripTest_smooth hφ hJ)
    (stripTest_compactSupport hsφ hJs) (subset_univ _)
  have hW := strip_zeroExtension_deriv_ae u 1 (hw 1).1 (hw 1).2
  have hLeft :
      (∫ p in univ, ((fderiv ℝ (stripTest φ J) p (Pi.single 1 1) : ℝ) : ℂ) *
        Ω.indicator u.value p) =
      ∫ p in Ω, b (p 1) • (φ (p 0) • u.value p) := by
    rw [Measure.restrict_univ, ← integral_indicator strip_isOpen.measurableSet]
    apply integral_congr_ae
    filter_upwards [] with p
    change ((fderiv ℝ (stripTest φ J) p (Pi.single 1 1) : ℝ) : ℂ) *
      Ω.indicator u.value p = Ω.indicator _ p
    by_cases hp : p ∈ Ω
    · simp only [indicator_of_mem hp]
      rw [(stripTest_derivative (hφ.differentiable (by norm_num))
        (hJ.differentiable (by norm_num)) p).2,
        hdEq (p 1) ((mem_strip_cylinder p).mp hp), ← Complex.real_smul, mul_comm, mul_smul]
    · simp only [indicator_of_notMem hp, mul_zero]
  have hRight :
      (∫ p in univ, (stripTest φ J p : ℂ) * w 1 p) =
      ∫ p in Ω, a (p 1) • (φ (p 0) • u.first 1 p) := by
    rw [Measure.restrict_univ, ← integral_indicator strip_isOpen.measurableSet]
    apply integral_congr_ae
    filter_upwards [hW] with p hpW
    change w 1 p = Ω.indicator (u.first 1) p at hpW
    change (stripTest φ J p : ℂ) * w 1 p = Ω.indicator _ p
    rw [hpW]
    by_cases hp : p ∈ Ω
    · simp only [indicator_of_mem hp, stripTest]
      rw [hEq (p 1) ((mem_strip_cylinder p).mp hp), ← Complex.real_smul, mul_comm, mul_smul]
    · simp only [indicator_of_notMem hp, mul_zero]
  change (∫ p in univ, ((fderiv ℝ (stripTest φ J) p (Pi.single 1 1) : ℝ) : ℂ) *
        Ω.indicator u.value p) = -(∫ p in univ, (stripTest φ J p : ℂ) * w 1 p) at hglobal
  rw [hLeft, hRight] at hglobal
  have hloc := weak_y_against_sine n (u.first_locallyL2 1) (u.second_locallyL2 1 1)
    (u.is_second 1 1) hφ hsφ
  change (∫ p in Ω, a (p 1) • (φ (p 0) • u.first 1 p)) =
    -(∫ p in Ω, Real.sin (n * p 1) • (φ (p 0) • u.second 1 1 p)) at hloc
  calc
    _ = -(∫ p in Ω, a (p 1) • (φ (p 0) • u.first 1 p)) := by rw [hloc, neg_neg]
    _ = ∫ p in Ω, b (p 1) • (φ (p 0) • u.value p) := hglobal.symm
    _ = _ := by simp_rw [b, mul_smul, integral_smul]; rfl

end BorisovGolovina

namespace BorisovGolovina

open MeasureTheory Set
open scoped Real

/-- Coordinate change and Fubini on the actual ambient cylinder measure. -/
theorem integral_strip_eq_iterated {F : Point 2 → ℂ}
    (hF : IntegrableOn F stripSection.cylinder) :
    (∫ p in stripSection.cylinder, F p) =
      ∫ x : ℝ, ∫ y in Ioo (0 : ℝ) π, F ![x, y] := by
  let e := @MeasurableEquiv.finTwoArrow ℝ _
  have he : MeasurePreserving e volume volume := volume_preserving_finTwoArrow ℝ
  let A : Set (ℝ × ℝ) := univ ×ˢ Ioo 0 π
  have hA : e ⁻¹' A = stripSection.cylinder := by
    ext p
    rw [mem_strip_cylinder]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  have hr : MeasurePreserving e (volume.restrict stripSection.cylinder) (volume.restrict A) := by
    simpa only [hA] using he.restrict_preimage_emb e.measurableEmbedding A
  let H : ℝ × ℝ → ℂ := F ∘ e.symm
  have hHi : Integrable H (volume.restrict A) :=
    (hr.symm e).integrable_comp_emb e.symm.measurableEmbedding |>.2 hF
  have hI : (∫ p in stripSection.cylinder, F p) = ∫ q in A, H q :=
    ((hr.symm e).integral_comp e.symm.measurableEmbedding F).symm
  have hp : (volume : Measure (ℝ × ℝ)).restrict A =
      (volume : Measure ℝ).prod (volume.restrict (Ioo (0 : ℝ) π)) := by
    change ((volume : Measure ℝ).prod volume).restrict (univ ×ˢ Ioo (0 : ℝ) π) = _
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hI]
  change (∫ q, H q ∂(volume.restrict A)) = _
  rw [hp]
  simpa [H, e] using integral_prod H (hp ▸ hHi)

end BorisovGolovina

namespace BorisovGolovina

open MeasureTheory Set
open scoped Real ContDiff

noncomputable def modeCoeff (n : ℤ) (f : Point 2 → ℂ) (x : ℝ) : ℂ :=
  ∫ y in Ioo (0 : ℝ) π, Real.sin ((n : ℝ) * y) • f ![x, y]

private theorem integrable_sine_weighted {f : Point 2 → ℂ} (n : ℤ)
    (hf : LocallyL2On stripSection.cylinder f) {φ : ℝ → ℝ}
    (hc : Continuous φ) (hs : HasCompactSupport φ) :
    Integrable (fun p => Real.sin ((n : ℝ) * p 1) • (φ (p 0) • f p))
      (volume.restrict stripSection.cylinder) := by
  apply (weighted_strip_integrable hf hc hs).bdd_smul 1
    ((Real.continuous_sin.comp (continuous_const.mul (continuous_apply 1))).aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun p => by simpa using Real.abs_sin_le_one ((n : ℝ) * p 1)

theorem integral_modeCoeff_test (n : ℤ) {f : Point 2 → ℂ}
    (hf : LocallyL2On stripSection.cylinder f) {φ : ℝ → ℝ}
    (hc : Continuous φ) (hs : HasCompactSupport φ) :
    (∫ x : ℝ, φ x • modeCoeff n f x) =
      ∫ p in stripSection.cylinder, Real.sin ((n : ℝ) * p 1) • (φ (p 0) • f p) := by
  rw [integral_strip_eq_iterated (integrable_sine_weighted n hf hc hs)]
  congr 1
  ext x
  rw [modeCoeff, ← integral_smul]
  congr 1
  ext y
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact smul_comm _ _ _

/-- Projection onto an actual transverse sine commutes with the weak longitudinal derivative. -/
theorem modeCoeff_weak_derivative (n : ℤ) {f g : Point 2 → ℂ}
    (hf : LocallyL2On stripSection.cylinder f)
    (hg : LocallyL2On stripSection.cylinder g)
    (hfg : WeakPartial stripSection.cylinder 0 f g)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    (∫ x : ℝ, deriv φ x • modeCoeff n f x) =
      -(∫ x : ℝ, φ x • modeCoeff n g x) := by
  rw [integral_modeCoeff_test n hf (contDiff_infty_iff_deriv.mp hφ).2.continuous hs.deriv,
    integral_modeCoeff_test n hg hφ.continuous hs]
  exact weak_x_against_sine n hf hg hfg hφ hs

/-- Projecting the transverse Dirichlet weak derivative gives the exact sine eigenvalue. -/
theorem modeCoeff_transverse_second (n : ℤ) (u : DirichletJet stripSection.cylinder)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    (∫ x : ℝ, φ x • modeCoeff n (u.second 1 1) x) =
      (-(n : ℝ)^2) • (∫ x : ℝ, φ x • modeCoeff n u.value x) := by
  rw [integral_modeCoeff_test n (u.second_locallyL2 1 1) hφ.continuous hs,
    integral_modeCoeff_test n u.locallyL2 hφ.continuous hs]
  exact weak_y_second_against_sine n u hφ hs

end BorisovGolovina

namespace BorisovGolovina

open MeasureTheory Set Filter
open scoped Real ContDiff

private theorem strip_mode_integrable_pullback {F : Point 2 → ℂ}
    (hF : IntegrableOn F stripSection.cylinder) :
    Integrable (fun q : ℝ × ℝ => F ![q.1, q.2])
      ((volume : Measure ℝ).prod (volume.restrict (Ioo (0 : ℝ) π))) := by
  let e := @MeasurableEquiv.finTwoArrow ℝ _
  have he : MeasurePreserving e volume volume := volume_preserving_finTwoArrow ℝ
  let A : Set (ℝ × ℝ) := univ ×ˢ Ioo 0 π
  have hA : e ⁻¹' A = stripSection.cylinder := by
    ext p
    rw [mem_strip_cylinder]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  have hr : MeasurePreserving e (volume.restrict stripSection.cylinder) (volume.restrict A) := by
    simpa only [hA] using he.restrict_preimage_emb e.measurableEmbedding A
  have hp : (volume : Measure (ℝ × ℝ)).restrict A =
      (volume : Measure ℝ).prod (volume.restrict (Ioo (0 : ℝ) π)) := by
    change ((volume : Measure ℝ).prod volume).restrict (univ ×ˢ Ioo (0 : ℝ) π) = _
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [← hp]
  exact (hr.symm e).integrable_comp_emb e.symm.measurableEmbedding |>.2 hF

theorem modeCoeff_locallyIntegrable (n : ℤ) {f : Point 2 → ℂ}
    (hf : LocallyL2On stripSection.cylinder f) : LocallyIntegrable (modeCoeff n f) volume := by
  intro x
  let bump : ContDiffBump x := ⟨1, 2, by norm_num, by norm_num⟩
  have h := strip_mode_integrable_pullback
    (integrable_sine_weighted n hf bump.continuous bump.hasCompactSupport)
  have hmode : Integrable (fun x => bump x • modeCoeff n f x) := by
    apply h.integral_prod_left.congr
    exact Eventually.of_forall fun t => by
      change (∫ y in Ioo (0 : ℝ) π, Real.sin ((n : ℝ) * (![t, y] : Point 2) 1) •
        (bump ((![t, y] : Point 2) 0) • f ![t, y])) = bump t • modeCoeff n f t
      rw [modeCoeff, ← integral_smul]
      congr 1
      ext y
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact smul_comm _ _ _
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x (by norm_num), ?_⟩
  apply hmode.integrableOn.congr
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with t ht
  rw [bump.one_of_mem_closedBall (Metric.ball_subset_closedBall ht), one_smul]

/-- For a weak H² Dirichlet function the transverse sine coefficient of its second
derivative agrees almost everywhere with the expected eigenvalue times its coefficient. -/
theorem modeCoeff_transverse_second_ae (n : ℤ) (u : DirichletJet stripSection.cylinder) :
    modeCoeff n (u.second 1 1) =ᵐ[volume] fun x => (-(n : ℝ)^2) • modeCoeff n u.value x := by
  let D := fun x => modeCoeff n (u.second 1 1) x - (-(n : ℝ)^2) • modeCoeff n u.value x
  have hD : LocallyIntegrable D volume :=
    (modeCoeff_locallyIntegrable n (u.second_locallyL2 1 1)).sub
      ((modeCoeff_locallyIntegrable n u.locallyL2).smul (-(n : ℝ)^2))
  have h0 := isOpen_univ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hD.locallyIntegrableOn univ) (by
      intro φ hφ hs _
      have ha := (modeCoeff_locallyIntegrable n (u.second_locallyL2 1 1)).integrable_smul_left_of_hasCompactSupport hφ.continuous hs
      have hb := (modeCoeff_locallyIntegrable n u.locallyL2).integrable_smul_left_of_hasCompactSupport hφ.continuous hs
      simp_rw [D, smul_sub, smul_comm (φ _) (-(n : ℝ)^2)]
      have hSub := integral_sub ha (hb.smul (-(n : ℝ)^2))
      change (∫ x, φ x • modeCoeff n (u.second 1 1) x - (-(n : ℝ)^2) •
        (φ x • modeCoeff n u.value x)) =
        (∫ x, φ x • modeCoeff n (u.second 1 1) x) -
        (∫ x, (-(n : ℝ)^2) • (φ x • modeCoeff n u.value x)) at hSub
      rw [hSub, integral_smul, modeCoeff_transverse_second n u hφ hs, sub_self])
  exact h0.mono fun x hx => sub_eq_zero.mp (hx (mem_univ _))

end BorisovGolovina

namespace BorisovGolovina

open MeasureTheory Set Filter
open scoped ContDiff

/-- Identity principal coefficients and a longitudinal scalar potential on the strip. -/
def scalarStripCoefficients (V : ℝ → ℝ) : Coefficients 2 where
  principal i j _ := if i = j then 1 else 0
  magnetic _ _ := 0
  scalar p := V (p 0)

private theorem complex_test_derivative (φ : Point 2 → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (p : Point 2) (j : Fin 2) :
    fderiv ℝ (fun x => (φ x : ℂ)) p (Pi.single j 1) =
      (fderiv ℝ φ p (Pi.single j 1) : ℂ) := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp p
    (hφ.differentiable (by norm_num) p).hasFDerivAt
  have he : HasFDerivAt (fun x => (φ x : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ φ p)) p := h
  rw [he.fderiv]
  rfl

/-- The divergence-form weak equation becomes the scalar-potential PDE in its actual weak jets. -/
theorem strip_scalar_pde_ae {V : ℝ → ℝ} {z : ℂ}
    (u : DirichletJet stripSection.cylinder)
    (hqu : LocallyL2On stripSection.cylinder (fun p => ((V (p 0) : ℂ) - z) * u.value p))
    (h : SolvesWeakly (scalarStripCoefficients V) u z) :
    ∀ᵐ p ∂volume.restrict stripSection.cylinder,
      u.second 0 0 p = -u.second 1 1 p + ((V (p 0) : ℂ) - z) * u.value p := by
  let Ω := stripSection.cylinder
  let q (p : Point 2) := ((V (p 0) : ℂ) - z) * u.value p
  let D (p : Point 2) := -u.second 0 0 p - u.second 1 1 p + q p
  have hL₂₀ := (u.second_locallyL2 0 0).locallyIntegrable
  have hL₂₁ := (u.second_locallyL2 1 1).locallyIntegrable
  have hLq := hqu.locallyIntegrable
  have hD : LocallyIntegrable D (volume.restrict Ω) :=
    (hL₂₀.neg.sub hL₂₁).add hLq
  have hzero := strip_isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hD.locallyIntegrableOn Ω) (by
    intro φ hφ hs hsub
    have hφC : ContDiff ℝ ∞ (fun p => (φ p : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ
    have hSupport : Function.support (fun p => (φ p : ℂ)) = Function.support φ := by
      ext p
      simp [Function.mem_support]
    have hφHs : HasCompactSupport (fun p => (φ p : ℂ)) := by
      change IsCompact (closure (Function.support (fun p => (φ p : ℂ))))
      rw [hSupport]
      exact hs
    have hφSub : tsupport (fun p => (φ p : ℂ)) ⊆ Ω := by
      change closure (Function.support (fun p => (φ p : ℂ))) ⊆ Ω
      rw [hSupport]
      exact hsub
    have hE := h (fun p => (φ p : ℂ)) hφC hφHs hφSub
    have hEq (p : Point 2) :
        testAction (scalarStripCoefficients V) u (fun p => (φ p : ℂ)) p -
          (z * u.value p) * star ((φ p : ℂ)) =
        (fderiv ℝ φ p (Pi.single 0 1)) • u.first 0 p +
        (fderiv ℝ φ p (Pi.single 1 1)) • u.first 1 p + φ p • q p := by
      simp only [testAction, scalarStripCoefficients, Fin.sum_univ_two, ite_true,
        Fin.zero_ne_one, (show (1 : Fin 2) ≠ 0 by decide), ite_false, zero_mul, zero_add, add_zero, Complex.ofReal_zero,
        complex_test_derivative φ hφ, Complex.conj_ofReal, Complex.star_def, Complex.real_smul]
      unfold q
      push_cast
      ring
    change (∫ p in Ω, testAction (scalarStripCoefficients V) u (fun p => (φ p : ℂ)) p -
      (z * u.value p) * star ((φ p : ℂ))) = 0 at hE
    simp_rw [hEq] at hE
    have hI (j : Fin 2) : Integrable (fun p => (fderiv ℝ φ p (Pi.single j 1)) • u.first j p)
        (volume.restrict Ω) :=
      (u.first_locallyL2 j).locallyIntegrable.integrable_smul_left_of_hasCompactSupport
        ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const)
        (hs.fderiv_apply ℝ _)
    have hQ : Integrable (fun p => φ p • q p) (volume.restrict Ω) :=
      hLq.integrable_smul_left_of_hasCompactSupport hφ.continuous hs
    have hJ₀ := hL₂₀.integrable_smul_left_of_hasCompactSupport hφ.continuous hs
    have hJ₁ := hL₂₁.integrable_smul_left_of_hasCompactSupport hφ.continuous hs
    have secondTest (j : Fin 2) :
        (∫ p in Ω, (fderiv ℝ φ p (Pi.single j 1)) • u.first j p) =
          -(∫ p in Ω, φ p • u.second j j p) := by
      simp only [Complex.real_smul]
      exact u.is_second j j φ hφ hs hsub
    have hStep := integral_add ((hI 0).add (hI 1)) hQ
    change (∫ p in Ω, (fderiv ℝ φ p) (Pi.single 0 1) • u.first 0 p +
      (fderiv ℝ φ p) (Pi.single 1 1) • u.first 1 p + φ p • q p) =
      (∫ p in Ω, (fderiv ℝ φ p) (Pi.single 0 1) • u.first 0 p +
        (fderiv ℝ φ p) (Pi.single 1 1) • u.first 1 p) +
      (∫ p in Ω, φ p • q p) at hStep
    rw [hStep, integral_add (hI 0) (hI 1), secondTest, secondTest] at hE
    change (∫ p in Ω, φ p • D p) = 0
    simp_rw [D, smul_add, smul_sub, smul_neg]
    have hFinal := integral_add (hJ₀.neg.sub hJ₁) hQ
    have hSub := integral_sub hJ₀.neg hJ₁
    change (∫ p in Ω, -(φ p • u.second 0 0 p) - φ p • u.second 1 1 p) =
      (∫ p in Ω, -(φ p • u.second 0 0 p)) - (∫ p in Ω, φ p • u.second 1 1 p) at hSub
    rw [integral_neg] at hSub
    change (∫ p in Ω, -(φ p • u.second 0 0 p) - φ p • u.second 1 1 p + φ p • q p) =
      (∫ p in Ω, -(φ p • u.second 0 0 p) - φ p • u.second 1 1 p) +
      (∫ p in Ω, φ p • q p) at hFinal
    rw [hFinal, hSub]
    simpa only [sub_eq_add_neg] using hE)
  filter_upwards [hzero, ae_restrict_mem strip_isOpen.measurableSet] with p hp hpΩ
  have hh := hp hpΩ
  change -u.second 0 0 p - u.second 1 1 p + q p = 0 at hh
  change u.second 0 0 p = -u.second 1 1 p + q p
  linear_combination -hh

end BorisovGolovina

open Set Filter MeasureTheory Function Topology
open scoped ContDiff

namespace BorisovGolovina

private lemma smooth_primitive_of_zero_integral {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (hi : ∫ x, g x = 0) :
    ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧ deriv G = g := by
  obtain ⟨a, ha⟩ := hc.bddBelow
  obtain ⟨b, hb⟩ := hc.bddAbove
  let A := min a b - 1
  let B := max a b + 1
  have hab : A < B := by dsimp [A, B]; linarith [min_le_left a b, le_max_left a b]
  have hSupp : support g ⊆ Ioo A B := by
    intro x hx
    have ht : x ∈ tsupport g := subset_closure hx
    have ha' := ha ht
    have hb' := hb ht
    exact ⟨by dsimp [A]; linarith [min_le_left a b],
      by dsimp [B]; linarith [le_max_right a b]⟩
  let G : ℝ → ℝ := fun x => ∫ y in A..x, g y
  have hD (x : ℝ) : HasDerivAt G (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable A x)
      hg.continuous.stronglyMeasurable.stronglyMeasurableAtFilter (hg.continuous.continuousAt)
  have hD' : deriv G = g := funext fun x => (hD x).deriv
  refine ⟨G, contDiff_infty_iff_deriv.mpr ⟨fun x => (hD x).differentiableAt, hD' ▸ hg⟩, ?_, hD'⟩
  apply HasCompactSupport.intro' (K := Icc A B) isCompact_Icc isClosed_Icc
  intro x hx
  have hzero (t : ℝ) (ht : t ∉ Ioo A B) : g t = 0 := by
    by_contra hn
    exact ht (hSupp hn)
  by_cases h : x < A
  · change (∫ y in A..x, g y) = 0
    calc
      (∫ y in A..x, g y) = ∫ _ in A..x, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [uIcc_of_ge h.le] at hy
        exact hzero y (by intro ht; exact not_lt_of_ge hy.2 ht.1)
      _ = 0 := by simp
  · have hbx : B < x := by
      by_contra hn
      exact hx ⟨le_of_not_gt h, le_of_not_gt hn⟩
    change (∫ y in A..x, g y) = 0
    rw [intervalIntegral.integral_eq_integral_of_support_subset]
    · exact hi
    · intro y hy
      exact ⟨(hSupp hy).1, (hSupp hy).2.le.trans hbx.le⟩

/-- A locally integrable line function with zero weak derivative is constant almost everywhere. -/
theorem ae_eq_const_of_zero_weak_deriv {f : ℝ → ℂ}
    (hf : LocallyIntegrable f volume)
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, deriv φ x • f x = 0) :
    ∃ c : ℂ, ∀ᵐ x ∂volume, f x = c := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let η := b.normed volume
  have hcη : ContDiff ℝ ∞ η := b.contDiff_normed
  have hsη : HasCompactSupport η := b.hasCompactSupport_normed
  have hiη : ∫ x, η x = 1 := b.integral_normed
  let c : ℂ := ∫ x, η x • f x
  refine ⟨c, ae_eq_of_integral_contDiff_smul_eq hf (locallyIntegrable_const c) ?_⟩
  intro φ hφ hsφ
  let m : ℝ := ∫ x, φ x
  let ψ : ℝ → ℝ := fun x => φ x - m * η x
  have hψ : ContDiff ℝ ∞ ψ := hφ.sub (contDiff_const.mul hcη)
  have hsprod : HasCompactSupport (fun x => m * η x) :=
    (show HasCompactSupport (((fun _ : ℝ => m) : ℝ → ℝ) * η) from hsη.mul_left)
  have hsψ : HasCompactSupport ψ := hsφ.sub hsprod
  have hφi : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hsφ
  have hηi : Integrable η := hcη.continuous.integrable_of_hasCompactSupport hsη
  have hψi : ∫ x, ψ x = 0 := by
    change (∫ x, φ x - m * η x) = 0
    rw [integral_sub hφi (hηi.const_mul m), integral_const_mul, hiη, mul_one, sub_self]
  obtain ⟨G, hG, hsG, hD⟩ := smooth_primitive_of_zero_integral hψ hsψ hψi
  have hzero := h G hG hsG
  rw [hD] at hzero
  have hfi := hf.integrable_smul_left_of_hasCompactSupport hφ.continuous hsφ
  have hgi := hf.integrable_smul_left_of_hasCompactSupport hcη.continuous hsη
  have hdecomp : (fun x => ψ x • f x) =
      fun x => φ x • f x - m • (η x • f x) := by
    funext x
    simp [ψ, sub_smul, mul_smul]
  have hgm : Integrable (fun x => m • (η x • f x)) := hgi.smul m
  rw [hdecomp, integral_sub hfi hgm, integral_smul, sub_eq_zero] at hzero
  rw [integral_smul_const]
  exact hzero

/-- Indefinite integration realizes the weak derivative of a locally integrable real function. -/
theorem integral_mul_deriv_primitive {g : ℝ → ℝ} (hg : LocallyIntegrable g volume)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsφ : HasCompactSupport φ) :
    (∫ x, deriv φ x * (∫ y in (0 : ℝ)..x, g y)) = -(∫ x, φ x * g x) := by
  obtain ⟨a, ha⟩ := hsφ.bddBelow
  obtain ⟨b, hb⟩ := hsφ.bddAbove
  let A := min a 0 - 1
  let B := max b 0 + 1
  have hA : A < 0 := by dsimp [A]; linarith [min_le_right a 0]
  have hB : 0 < B := by dsimp [B]; linarith [le_max_right b 0]
  have hab : A ≤ B := by linarith
  have hSupp : tsupport φ ⊆ Ioo A B := by
    intro x hx
    exact ⟨by dsimp [A]; linarith [min_le_left a 0, ha hx],
      by dsimp [B]; linarith [le_max_left b 0, hb hx]⟩
  have hgt : IntervalIntegrable g volume A B :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (hg.integrableOn_isCompact isCompact_Icc)
  let G : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, g y
  have hG : AbsolutelyContinuousOnInterval G A B :=
    hgt.absolutelyContinuousOnInterval_intervalIntegral (by
      rw [uIcc_of_le hab]
      exact ⟨hA.le, hB.le⟩)
  have hφac : AbsolutelyContinuousOnInterval φ A B :=
    (hφ.of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)).contDiffOn.absolutelyContinuousOnInterval
  have hi := hG.integral_mul_deriv_eq_deriv_mul hφac
  have hφA : φ A = 0 := by
    by_contra hh
    exact lt_irrefl A (hSupp (subset_closure hh)).1
  have hφB : φ B = 0 := by
    by_contra hh
    exact lt_irrefl B (hSupp (subset_closure hh)).2
  have hGI : (∫ x in A..B, deriv G x * φ x) = ∫ x in A..B, φ x * g x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hg] with x hx _
    rw [(hx 0).deriv, mul_comm]
  simp only [hφA, hφB, mul_zero, sub_self, zero_sub, hGI] at hi
  have hsD : support (deriv φ) ⊆ tsupport φ :=
    support_deriv_subset
  have hI₁ : support (fun x => deriv φ x * G x) ⊆ Ioc A B := by
    intro x hx
    have hx' : deriv φ x ≠ 0 := fun h => hx (show deriv φ x * G x = 0 by rw [h, zero_mul])
    have ht := hSupp (hsD hx')
    exact ⟨ht.1, ht.2.le⟩
  have hI₂ : support (fun x => φ x * g x) ⊆ Ioc A B := by
    intro x hx
    have hx' : φ x ≠ 0 := fun h => hx (show φ x * g x = 0 by rw [h, zero_mul])
    have ht := hSupp (subset_closure hx')
    exact ⟨ht.1, ht.2.le⟩
  have hrev : (∫ x in A..B, deriv φ x * G x) = ∫ x in A..B, G x * deriv φ x := by
    simp only [mul_comm (deriv φ _) (G _)]
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hI₁,
    ← intervalIntegral.integral_eq_integral_of_support_subset hI₂, hrev]
  exact hi

private lemma locallyIntegrable_comp_clm {g : ℝ → ℂ} (hg : LocallyIntegrable g volume)
    (L : ℂ →L[ℝ] ℝ) : LocallyIntegrable (fun x => L (g x)) volume := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  exact L.integrable_comp (hg.integrableOn_isCompact hK)

/-- Every locally integrable weak first derivative on the line gives an integral representative. -/
theorem ae_eq_integral_of_weak_deriv {f g : ℝ → ℂ}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, deriv φ x • f x) = -(∫ x, φ x • g x)) :
    ∃ c : ℂ, ∀ᵐ x ∂volume, f x = c + ∫ y in (0 : ℝ)..x, g y := by
  let G : ℝ → ℂ := fun x => ∫ y in (0 : ℝ)..x, g y
  have hgI (a b : ℝ) : IntervalIntegrable g volume a b :=
    intervalIntegrable_iff.mpr (hg.integrableOn_isCompact isCompact_uIcc |>.mono_set uIoc_subset_uIcc)
  have hGC : Continuous G := intervalIntegral.continuous_primitive hgI 0
  have hGi : LocallyIntegrable G volume := hGC.locallyIntegrable
  have hbyParts (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hsφ : HasCompactSupport φ) :
      (∫ x, deriv φ x • G x) = -(∫ x, φ x • g x) := by
    have hDφ : Continuous (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2.continuous
    have hleft := hGi.integrable_smul_left_of_hasCompactSupport hDφ hsφ.deriv
    have hright := hg.integrable_smul_left_of_hasCompactSupport hφ.continuous hsφ
    suffices hL : ∀ L : ℂ →L[ℝ] ℝ,
        L (∫ x, deriv φ x • G x) = L (-(∫ x, φ x • g x)) by
      exact Complex.ext (hL Complex.reCLM) (hL Complex.imCLM)
    intro L
    rw [map_neg, ← L.integral_comp_comm hleft, ← L.integral_comp_comm hright]
    simp only [map_smul, smul_eq_mul]
    have hLG (x : ℝ) : L (G x) = ∫ y in (0 : ℝ)..x, L (g y) :=
      (L.intervalIntegral_comp_comm (hgI 0 x)).symm
    simp_rw [hLG]
    exact integral_mul_deriv_primitive (locallyIntegrable_comp_clm hg L) hφ hsφ
  obtain ⟨c, hc⟩ := ae_eq_const_of_zero_weak_deriv (hf.sub hGi) (by
    intro φ hφ hsφ
    have hDφ : Continuous (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2.continuous
    have hfi := hf.integrable_smul_left_of_hasCompactSupport hDφ hsφ.deriv
    have hGi' := hGi.integrable_smul_left_of_hasCompactSupport hDφ hsφ.deriv
    change (∫ x, deriv φ x • (f x - G x)) = 0
    simp_rw [smul_sub]
    rw [integral_sub hfi hGi', h φ hφ hsφ, hbyParts φ hφ hsφ, sub_self])
  refine ⟨c, hc.mono fun x hx => ?_⟩
  change f x - G x = c at hx
  exact sub_eq_iff_eq_add.mp hx

/-- A locally integrable weak solution of a scalar second-order equation has a C¹
representative and satisfies the classical equation at continuity points of the potential. -/
theorem weak_second_order_regular {f g V : ℝ → ℂ}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (hVf : LocallyIntegrable (fun x => V x * f x) volume)
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, deriv φ x • f x) = -(∫ x, φ x • g x))
    (h' : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, deriv φ x • g x) = -(∫ x, φ x • (V x * f x))) :
    ∃ F G : ℝ → ℂ, f =ᵐ[volume] F ∧ g =ᵐ[volume] G ∧ Continuous F ∧ Continuous G ∧
      (∀ x, HasDerivAt F (G x) x) ∧
      (∀ x, ContinuousAt V x → HasDerivAt G (V x * F x) x) := by
  obtain ⟨C, hc⟩ := ae_eq_integral_of_weak_deriv hf hg h
  obtain ⟨D, hd⟩ := ae_eq_integral_of_weak_deriv hg hVf h'
  let F : ℝ → ℂ := fun x => C + ∫ y in (0 : ℝ)..x, g y
  let G : ℝ → ℂ := fun x => D + ∫ y in (0 : ℝ)..x, V y * f y
  have hII {q : ℝ → ℂ} (hq : LocallyIntegrable q volume) (a b : ℝ) :
      IntervalIntegrable q volume a b :=
    intervalIntegrable_iff.mpr ((hq.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have hFC : Continuous F := continuous_const.add (intervalIntegral.continuous_primitive (hII hg) 0)
  have hGC : Continuous G := continuous_const.add (intervalIntegral.continuous_primitive (hII hVf) 0)
  refine ⟨F, G, hc, hd, hFC, hGC, ?_, ?_⟩
  · intro x
    have hFE : F = fun t => C + ∫ y in (0 : ℝ)..t, G y := by
      funext t
      unfold F
      congr 1
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hd] with y hy _
      exact hy
    rw [hFE]
    exact (intervalIntegral.integral_hasDerivAt_right (hGC.intervalIntegrable 0 x)
      hGC.stronglyMeasurable.stronglyMeasurableAtFilter hGC.continuousAt).const_add C
  · intro x hv
    have hEq : (fun y => V y * f y) =ᵐ[volume] (fun y => V y * F y) :=
      hc.mono fun y hy => congrArg (fun a : ℂ => V y * a) hy
    have hGE : G = fun t => D + ∫ y in (0 : ℝ)..t, V y * F y := by
      funext t
      unfold G
      congr 1
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hEq] with y hy _
      exact hy
    have hprodI := (hII hVf 0 x).congr_ae (ae_restrict_of_ae hEq)
    have hVM := (locallyIntegrable_iff.mp hVf _ isCompact_Icc :
      IntegrableOn (fun y => V y * f y) (Icc (x-1) (x+1)) volume).congr (ae_restrict_of_ae hEq)
    have hVM' : StronglyMeasurableAtFilter (fun y => V y * F y) (𝓝 x) volume :=
      ⟨_, Icc_mem_nhds (by linarith) (by linarith), hVM.aestronglyMeasurable⟩
    rw [hGE]
    exact (intervalIntegral.integral_hasDerivAt_right hprodI hVM'
      (hv.mul hFC.continuousAt)).const_add D

end BorisovGolovina

namespace BorisovGolovina

open MeasureTheory Set Filter
open scoped Real ContDiff

private theorem strip_ae_pullback {P : Point 2 → Prop}
    (h : ∀ᵐ p ∂volume.restrict stripSection.cylinder, P p) :
    ∀ᵐ x : ℝ, ∀ᵐ y ∂volume.restrict (Ioo (0 : ℝ) π), P ![x, y] := by
  let e := @MeasurableEquiv.finTwoArrow ℝ _
  have he : MeasurePreserving e volume volume := volume_preserving_finTwoArrow ℝ
  let A : Set (ℝ × ℝ) := univ ×ˢ Ioo 0 π
  have hA : e ⁻¹' A = stripSection.cylinder := by
    ext p
    rw [mem_strip_cylinder]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  have hr : MeasurePreserving e (volume.restrict stripSection.cylinder) (volume.restrict A) := by
    simpa only [hA] using he.restrict_preimage_emb e.measurableEmbedding A
  have hp : (volume : Measure (ℝ × ℝ)).restrict A =
      (volume : Measure ℝ).prod (volume.restrict (Ioo (0 : ℝ) π)) := by
    change ((volume : Measure ℝ).prod volume).restrict (univ ×ˢ Ioo (0 : ℝ) π) = _
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hh := (hr.symm e).quasiMeasurePreserving.ae h
  rw [hp] at hh
  exact Measure.ae_ae_of_ae_prod hh

theorem modeCoeff_scalar_pde_ae (n : ℤ) {V : ℝ → ℝ} {z : ℂ}
    (u : DirichletJet stripSection.cylinder)
    (hqu : LocallyL2On stripSection.cylinder (fun p => ((V (p 0) : ℂ) - z) * u.value p))
    (h : SolvesWeakly (scalarStripCoefficients V) u z) :
    modeCoeff n (u.second 0 0) =ᵐ[volume]
      fun x => (((n : ℝ)^2 : ℂ) + V x - z) * modeCoeff n u.value x := by
  let Q : Point 2 → ℂ := fun p => ((V (p 0) : ℂ) - z) * u.value p
  have h₂ := strip_ae_pullback (strip_scalar_pde_ae u hqu h)
  have hI (g : Point 2 → ℂ) (hg : LocallyL2On stripSection.cylinder g) :
      ∀ᵐ x : ℝ, Integrable (fun y => Real.sin ((n : ℝ) * y) • g ![x, y])
        (volume.restrict (Ioo (0 : ℝ) π)) := by
    let b (k : ℕ) : ContDiffBump (0 : ℝ) := ⟨k + 1, k + 2, by positivity, by linarith⟩
    have hC (k : ℕ) : ∀ᵐ x : ℝ, Integrable
        (fun y => Real.sin ((n : ℝ) * y) • (b k x • g ![x, y]))
          (volume.restrict (Ioo (0 : ℝ) π)) := by
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using
        (strip_mode_integrable_pullback (integrable_sine_weighted n hg
          (b k).continuous (b k).hasCompactSupport)).prod_right_ae
    have hAll := ae_all_iff.2 hC
    filter_upwards [hAll] with x hx
    obtain ⟨k, hk⟩ := exists_nat_gt |x|
    have hb : b k x = 1 := by
      apply (b k).one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      change |x| ≤ (k : ℝ) + 1
      linarith
    simpa only [hb, one_smul] using hx k
  filter_upwards [h₂, hI (u.second 1 1) (u.second_locallyL2 1 1), hI Q hqu,
    modeCoeff_transverse_second_ae n u] with x hx hInt₂ hIntQ hTrans
  have hCoeff : modeCoeff n (u.second 0 0) x =
      -modeCoeff n (u.second 1 1) x + modeCoeff n Q x := by
    unfold modeCoeff
    rw [← integral_neg]
    have hAdd := integral_add hInt₂.neg hIntQ
    change (∫ y in Ioo (0 : ℝ) π, -(Real.sin ((n : ℝ) * y) • u.second 1 1 ![x, y]) +
      Real.sin ((n : ℝ) * y) • Q ![x, y]) =
      (∫ y in Ioo (0 : ℝ) π, -(Real.sin ((n : ℝ) * y) • u.second 1 1 ![x, y])) +
      (∫ y in Ioo (0 : ℝ) π, Real.sin ((n : ℝ) * y) • Q ![x, y]) at hAdd
    rw [← hAdd]
    apply integral_congr_ae
    filter_upwards [hx] with y hy
    change u.second 0 0 ![x, y] = -u.second 1 1 ![x, y] + Q ![x, y] at hy
    rw [hy, smul_add, smul_neg]
  have hQ : modeCoeff n Q x = ((V x : ℂ) - z) * modeCoeff n u.value x := by
    unfold modeCoeff
    rw [← integral_const_mul]
    congr 1
    ext y
    simp only [Q, Matrix.cons_val_zero, Complex.real_smul]
    ring
  rw [hCoeff, hTrans, hQ, Complex.real_smul]
  push_cast
  ring

/-- Weak Dirichlet solutions induce classical one-dimensional mode representatives away
from discontinuities of the bounded scalar potential. -/
theorem scalar_mode_regular (n : ℤ) {V : ℝ → ℝ} {z : ℂ}
    (u : DirichletJet stripSection.cylinder)
    (hqu : LocallyL2On stripSection.cylinder (fun p => ((V (p 0) : ℂ) - z) * u.value p))
    (h : SolvesWeakly (scalarStripCoefficients V) u z) :
    let W (x : ℝ) := (((n : ℝ)^2 : ℂ) + V x - z)
    ∃ F G : ℝ → ℂ, modeCoeff n u.value =ᵐ[volume] F ∧
      modeCoeff n (u.first 0) =ᵐ[volume] G ∧ Continuous F ∧ Continuous G ∧
      (∀ x, HasDerivAt F (G x) x) ∧
      (∀ x, ContinuousAt W x → HasDerivAt G (W x * F x) x) := by
  intro W
  have hAE := modeCoeff_scalar_pde_ae n u hqu h
  refine weak_second_order_regular (modeCoeff_locallyIntegrable n u.locallyL2)
    (modeCoeff_locallyIntegrable n (u.first_locallyL2 0))
    ((modeCoeff_locallyIntegrable n (u.second_locallyL2 0 0)).congr hAE)
    (fun φ hφ hs => modeCoeff_weak_derivative n u.locallyL2
      (u.first_locallyL2 0) (u.is_first 0) hφ hs) ?_
  intro φ hφ hs
  rw [modeCoeff_weak_derivative n (u.first_locallyL2 0)
    (u.second_locallyL2 0 0) (u.is_second 0 0) hφ hs]
  congr 1
  exact integral_congr_ae (hAE.mono fun x hx => congrArg (φ x • ·) hx)

end BorisovGolovina

open MeasureTheory Set
open scoped Real

namespace BorisovGolovina

private lemma fourier_ext_zero {T : ℝ} [Fact (0 < T)] (f : C(AddCircle T, ℂ))
    (hf : ∀ n, fourierCoeff f n = 0) : f = 0 := by
  have hs : Summable (fourierCoeff f) := by
    rw [show fourierCoeff f = (fun _ : ℤ => (0 : ℂ)) from funext hf]
    exact summable_zero
  have hsum := hasSum_fourier_series_of_summable hs
  simp only [hf, zero_smul] at hsum
  exact hsum.unique hasSum_zero

private noncomputable def oddExtension (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  if x ≤ 0 then -f (-x) else f x

private lemma continuous_oddExtension {f : ℝ → ℂ}
    (hf : Continuous f) (h0 : f 0 = 0) : Continuous (oddExtension f) := by
  apply Continuous.if_le (hf.comp continuous_neg).neg hf continuous_id continuous_const
  intro x hx
  change x = 0 at hx
  simp [hx, h0]

private lemma oddExtension_neg {f : ℝ → ℂ} (h0 : f 0 = 0) (x : ℝ) :
    oddExtension f (-x) = -oddExtension f x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · simp [oddExtension, hx.le, show ¬ -x ≤ 0 by linarith]
  · simp [oddExtension, hx, h0]
  · simp [oddExtension, show ¬ x ≤ 0 by linarith, show -x ≤ 0 by linarith]

private lemma oddExtension_of_nonneg {f : ℝ → ℂ} (h0 : f 0 = 0)
    {x : ℝ} (hx : 0 ≤ x) : oddExtension f x = f x := by
  rcases hx.eq_or_lt with h | h
  · simp [← h, oddExtension, h0]
  · simp [oddExtension, not_le.mpr h]

private lemma harmonic_formula (n : ℤ) (x : ℝ) :
    @fourier (2 * π) n (x : AddCircle (2 * π)) =
      Complex.exp ((((n : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  field_simp [show (π : ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero]


private lemma harmonic_difference (n : ℤ) (x : ℝ) :
    @fourier (2 * π) (-n) (x : AddCircle (2 * π)) -
      @fourier (2 * π) (-n) ((-x : ℝ) : AddCircle (2 * π)) =
      (-2 * Complex.I) * (Real.sin (n * x) : ℂ) := by
  rw [harmonic_formula, harmonic_formula]
  have ha : ((↑((↑(-n) : ℝ) * x) : ℂ) * Complex.I) =
      (↑(-((n : ℝ) * x)) : ℂ) * Complex.I := by push_cast; ring
  have hb : ((↑((↑(-n) : ℝ) * -x) : ℂ) * Complex.I) =
      (↑((n : ℝ) * x) : ℂ) * Complex.I := by push_cast; ring
  rw [ha, hb, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
    Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- Integer sine coefficients determine a continuous Dirichlet function on the interval. -/
theorem eq_zero_of_sine_integral {f : ℝ → ℂ} (hf : Continuous f)
    (h0 : f 0 = 0) (hπ : f π = 0)
    (hs : ∀ n : ℤ, (∫ x in (0 : ℝ)..π, (Real.sin (n * x) : ℂ) * f x) = 0) :
    ∀ x ∈ Icc (0 : ℝ) π, f x = 0 := by
  let T : ℝ := 2 * π
  let : Fact (0 < T) := ⟨by dsimp [T]; positivity⟩
  let g := oddExtension f
  have hg : Continuous g := continuous_oddExtension hf h0
  have hright : -π + T = π := by dsimp [T]; ring
  have hgπ : g π = 0 := (oddExtension_of_nonneg h0 Real.pi_pos.le).trans hπ
  have hend : g (-π) = g (-π + T) := by
    rw [hright, show g (-π) = -g π from oddExtension_neg h0 π, hgπ, neg_zero]
  let F : C(AddCircle T, ℂ) :=
    ⟨AddCircle.liftIoc T (-π) g, AddCircle.liftIoc_continuous hend hg.continuousOn⟩
  have hF (x : ℝ) (hx : x ∈ Icc (-π) π) : F (x : AddCircle T) = g x := by
    change AddCircle.liftIoc T (-π) g (x : AddCircle T) = g x
    by_cases h : -π < x
    · exact AddCircle.liftIoc_coe_apply ⟨h, hright.symm ▸ hx.2⟩
    · have h' : x = -π := le_antisymm (le_of_not_gt h) hx.1
      rw [h', ← AddCircle.coe_add_period, AddCircle.liftIoc_coe_apply, ← hend]
      exact ⟨by rw [hright]; linarith [Real.pi_pos], le_rfl⟩
  have hcoeff (n : ℤ) : fourierCoeff F n = 0 := by
    rw [fourierCoeff_eq_intervalIntegral F n (-π), hright]
    have he : (∫ x in -π..π, fourier (-n) (x : AddCircle T) • F (x : AddCircle T)) =
        ∫ x in -π..π, fourier (-n) (x : AddCircle T) * g x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at hx
      change fourier (-n) (x : AddCircle T) • F (x : AddCircle T) = _
      rw [smul_eq_mul, hF x hx]
    rw [he]
    let q : ℝ → ℂ := fun x => fourier (-n) (x : AddCircle T) * g x
    change (1 / T) • (∫ x in -π..π, q x) = 0
    have hq : Continuous q := by
      exact ((fourier (-n)).continuous.comp (AddCircle.continuous_mk' T)).mul hg
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hq.intervalIntegrable (-π) 0) (hq.intervalIntegrable 0 π)]
    have hneg : (∫ x in -π..(0 : ℝ), q x) = ∫ x in (0 : ℝ)..π, q (-x) := by
      simpa only [neg_zero] using (intervalIntegral.integral_comp_neg (f := q) (a := 0) (b := π)).symm
    have hqneg : IntervalIntegrable (fun x => q (-x)) volume 0 π :=
      (hq.comp continuous_neg).intervalIntegrable 0 π
    rw [hneg, ← intervalIntegral.integral_add hqneg (hq.intervalIntegrable 0 π)]
    have hp : (∫ x in (0 : ℝ)..π, q (-x) + q x) =
        ∫ x in (0 : ℝ)..π, (-2 * Complex.I) * ((Real.sin (n * x) : ℂ) * f x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le Real.pi_pos.le] at hx
      dsimp only [q]
      rw [show g (-x) = -g x from oddExtension_neg h0 x,
        show g x = f x from oddExtension_of_nonneg h0 hx.1]
      calc
        _ = (fourier (-n) (x : AddCircle T) -
            fourier (-n) ((-x : ℝ) : AddCircle T)) * f x := by ring
        _ = _ := by rw [harmonic_difference, mul_assoc]
    rw [hp, intervalIntegral.integral_const_mul, hs, mul_zero, smul_zero]
  have hzero := fourier_ext_zero F hcoeff
  intro x hx
  have hfx := hF x ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  rw [show g x = f x from oddExtension_of_nonneg h0 hx.1, hzero] at hfx
  exact hfx.symm

end BorisovGolovina

namespace BorisovGolovina

open MeasureTheory Set Filter
open scoped Real

/-- Completeness of the sine projections for an odd L² function on the doubled Dirichlet interval.
No continuity assumption is needed. -/
theorem ae_eq_zero_of_odd_sine_integral {g : ℝ → ℂ}
    (hg : MemLp g 2 (volume.restrict (Ioc (-π) π)))
    (ho : ∀ x : ℝ, g (-x) = -g x)
    (hs : ∀ n : ℤ, (∫ x in (0 : ℝ)..π, (Real.sin (n * x) : ℂ) * g x) = 0) :
    g =ᵐ[volume.restrict (Ioc (-π) π)] 0 := by
  let hπ : -π < π := by linarith [Real.pi_pos]
  have hlength : π - -π = 2 * π := by ring
  let μ := volume.restrict (Ioc (-π) π)
  have hfin : IsFiniteMeasure μ := MeasureTheory.isFiniteMeasure_restrict.mpr
    (measure_Ioc_lt_top (μ := volume)).ne
  have hgi : IntervalIntegrable g volume (-π) π :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hπ.le).mpr (hg.integrable (by norm_num))
  have hcoef (n : ℤ) : fourierCoeffOn hπ g n = 0 := by
    rw [fourierCoeffOn_eq_integral g n hπ, hlength]
    let B : ℝ → ℂ := fun x => fourier (-n) (x : AddCircle (2 * π))
    let q : ℝ → ℂ := fun x => B x * g x
    have hB : Continuous B := ((fourier (-n)).continuous.comp
      (AddCircle.continuous_mk' (2 * π)))
    have hq₁ : IntervalIntegrable q volume (-π) 0 :=
      (hgi.mono_set (by rw [uIcc_of_le (by linarith [Real.pi_pos]), uIcc_of_le hπ.le]
                        exact Icc_subset_Icc_right Real.pi_pos.le)).continuousOn_mul hB.continuousOn
    have hq₂ : IntervalIntegrable q volume 0 π :=
      (hgi.mono_set (by rw [uIcc_of_le Real.pi_pos.le, uIcc_of_le hπ.le]
                        exact Icc_subset_Icc_left (by linarith [Real.pi_pos]))).continuousOn_mul hB.continuousOn
    have hsplit : (∫ x in -π..π, q x) =
        (∫ x in (0 : ℝ)..π, q (-x)) + ∫ x in (0 : ℝ)..π, q x := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hq₁ hq₂,
        intervalIntegral.integral_comp_neg]
      rw [neg_zero]
    have hnegInt : IntervalIntegrable (fun x => q (-x)) volume 0 π := by
      simpa only [neg_neg, neg_zero] using (IntervalIntegrable.iff_comp_neg (by finiteness)).mp hq₁.symm
    have hcombine : (∫ x in -π..π, q x) =
        ∫ x in (0 : ℝ)..π, (-2 * Complex.I) * ((Real.sin (n * x) : ℂ) * g x) := by
      rw [hsplit, ← intervalIntegral.integral_add hnegInt hq₂]
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only [q, B]
      rw [ho]
      calc
        _ = (fourier (-n) (x : AddCircle (2 * π)) -
            fourier (-n) ((-x : ℝ) : AddCircle (2 * π))) * g x := by ring
        _ = _ := by rw [harmonic_difference, mul_assoc]
    change _ • (∫ x in -π..π, q x) = 0
    rw [hcombine, intervalIntegral.integral_const_mul, hs, mul_zero, smul_zero]
  have hSum := hasSum_sq_fourierCoeffOn hπ hg
  simp only [hcoef, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hSum
  have hNorm := hSum.unique (hasSum_zero : HasSum (fun _ : ℤ => (0 : ℝ)) 0)
  rw [smul_eq_mul] at hNorm
  have hNorm0 := (mul_eq_zero.mp hNorm).resolve_left (by rw [hlength]; positivity)
  rw [intervalIntegral.integral_of_le hπ.le] at hNorm0
  have hg2 : Integrable (fun x => ‖g x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hz := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg ‖g x‖) hg2).mp hNorm0
  filter_upwards [hz] with x hx
  exact norm_eq_zero.mp (by simpa using hx)

/-- All sine projections determine an L² function on the open Dirichlet interval. -/
theorem ae_eq_zero_of_sine_integral_L2 {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) π)))
    (hs : ∀ n : ℤ, (∫ x in (0 : ℝ)..π, (Real.sin (n * x) : ℂ) * f x) = 0) :
    f =ᵐ[volume.restrict (Ioc (0 : ℝ) π)] 0 := by
  let fp : ℝ → ℂ := fun x => if x = 0 then 0 else f x
  let g := oddExtension fp
  have h0 : fp 0 = 0 := by simp [fp]
  let μplus := volume.restrict (Ioc (0 : ℝ) π)
  let μminus := volume.restrict (Ioc (-π) 0)
  have he : g =ᵐ[μplus] f := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := π))] with x hx
    exact (oddExtension_of_nonneg h0 hx.1.le).trans (if_neg hx.1.ne')
  have hpos : MemLp g 2 μplus := hf.ae_eq he.symm
  have hμ : (fun x : ℝ => -x) ⁻¹' Ico 0 π = Ioc (-π) 0 := by
    ext x
    simp only [mem_preimage, mem_Ico, mem_Ioc]
    constructor <;> intro hx <;> constructor <;> linarith [hx.1, hx.2]
  have hMP : MeasurePreserving (fun x : ℝ => -x) μminus μplus := by
    have hNeg : MeasurePreserving (fun x : ℝ => -x) volume volume :=
      ⟨measurable_neg, by
        simp⟩
    have h := hNeg.restrict_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (Ico 0 π)
    rw [hμ, restrict_Ico_eq_restrict_Ioc] at h
    exact h
  have hneg : MemLp g 2 μminus := by
    apply (hpos.comp_measurePreserving hMP).neg.ae_eq
    exact Eventually.of_forall fun x => by
      change -g (-x) = g x
      rw [show g (-x) = -g x from oddExtension_neg h0 x, neg_neg]
  have hsumμ : volume.restrict (Ioc (-π) π) = μminus + μplus := by
    rw [← Ioc_union_Ioc_eq_Ioc (by linarith [Real.pi_pos] : -π ≤ 0) Real.pi_pos.le,
      Measure.restrict_union]
    · exact disjoint_left.mpr fun x hx hy => not_lt_of_ge hx.2 hy.1
    · exact measurableSet_Ioc
  have hg : MemLp g 2 (volume.restrict (Ioc (-π) π)) := by
    rw [hsumμ]
    apply (memLp_two_iff_integrable_sq_norm
      (hneg.aestronglyMeasurable.add_measure hpos.aestronglyMeasurable)).mpr
    exact ((memLp_two_iff_integrable_sq_norm hneg.aestronglyMeasurable).mp hneg).add_measure
      ((memLp_two_iff_integrable_sq_norm hpos.aestronglyMeasurable).mp hpos)
  have hS (n : ℤ) : (∫ x in (0 : ℝ)..π, (Real.sin (n * x) : ℂ) * g x) = 0 := by
    rw [← hs n, intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_of_le Real.pi_pos.le]
    exact integral_congr_ae (he.mono fun x hx => congrArg (fun z : ℂ => (Real.sin (n * x) : ℂ) * z) hx)
  have hz := ae_eq_zero_of_odd_sine_integral hg (oddExtension_neg h0) hS
  apply he.symm.trans
  exact hz.filter_mono (ae_mono (Measure.restrict_mono
    (Ioc_subset_Ioc_left (by linarith [Real.pi_pos] : -π ≤ 0)) le_rfl))

end BorisovGolovina

namespace BorisovGolovina

open MeasureTheory Set Filter
open scoped Real ContDiff

private theorem strip_measure_equiv (S : Set ℝ) :
    MeasurePreserving ((@MeasurableEquiv.finTwoArrow ℝ _).symm)
      ((volume.restrict S).prod (volume.restrict (Ioo (0 : ℝ) π)))
      (volume.restrict (stripSection.cylinder ∩ (fun p : Point 2 => p 0) ⁻¹' S)) := by
  let e := @MeasurableEquiv.finTwoArrow ℝ _
  have he : MeasurePreserving e volume volume := volume_preserving_finTwoArrow ℝ
  let A : Set (ℝ × ℝ) := S ×ˢ Ioo 0 π
  have hA : e ⁻¹' A = stripSection.cylinder ∩ (fun p : Point 2 => p 0) ⁻¹' S := by
    ext p
    change p 0 ∈ S ∧ p 1 ∈ Ioo (0 : ℝ) π ↔ p ∈ _ ∧ p 0 ∈ S
    rw [mem_strip_cylinder, and_comm]
  have hr : MeasurePreserving e
      (volume.restrict (stripSection.cylinder ∩ (fun p : Point 2 => p 0) ⁻¹' S))
      (volume.restrict A) := by
    simpa only [hA] using he.restrict_preimage_emb e.measurableEmbedding A
  rw [Measure.prod_restrict]
  exact hr.symm e

private theorem modeCoeff_sq_le (n : ℤ) {g : ℝ → ℂ}
    (hg : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) π))) :
    ‖∫ y in Ioo (0 : ℝ) π, Real.sin ((n : ℝ) * y) • g y‖ ^ 2 ≤
      π * (∫ y in Ioo (0 : ℝ) π, ‖g y‖ ^ 2) := by
  let μ := (volume : Measure ℝ).restrict (Ioo 0 π)
  have hV : μ.real univ = π := by simp [μ, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal Real.pi_pos.le]
  have hA : MemLp (fun _ : ℝ => (1 : ℝ)) 2 μ := memLp_const 1
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (p := 2) (q := 2) (Real.holderConjugate_iff.mpr (by norm_num))
    (f := fun _ => (1 : ℝ)) (g := fun y => ‖g y‖)
    (Eventually.of_forall fun _ => zero_le_one) (Eventually.of_forall fun _ => norm_nonneg _)
    (by simpa using hA) (by simpa using hg.norm)
  simp only [one_mul, Real.one_rpow, integral_const, smul_eq_mul, mul_one, hV] at hH
  have hS := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  have hT := hg.integrable (by norm_num)
  have hNorm : ‖∫ y, Real.sin ((n : ℝ) * y) • g y ∂μ‖ ≤ ∫ y, ‖g y‖ ∂μ := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae ?_ hT.norm ?_)
    · exact (hT.bdd_smul 1 (by fun_prop : AEStronglyMeasurable
        (fun y : ℝ => Real.sin ((n : ℝ) * y)) μ)
        (Eventually.of_forall fun y => by simpa using Real.abs_sin_le_one ((n : ℝ) * y))).norm
    · exact Eventually.of_forall fun y => by
        change ‖Real.sin ((n : ℝ) * y) • g y‖ ≤ ‖g y‖
        rw [norm_smul]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
  have hB : 0 ≤ ∫ y, ‖g y‖ ^ 2 ∂μ :=
    integral_nonneg fun y => sq_nonneg _
  have hK : ‖∫ y, Real.sin ((n : ℝ) * y) • g y ∂μ‖ ≤
      Real.sqrt π * Real.sqrt (∫ y, ‖g y‖ ^ 2 ∂μ) := by
    apply hNorm.trans
    simpa [Real.sqrt_eq_rpow, one_div] using hH
  calc
    _ ≤ (Real.sqrt π * Real.sqrt (∫ y, ‖g y‖ ^ 2 ∂μ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hK 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt hB]

private theorem memLp_prod_section_ae {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    {f : ℝ × ℝ → ℂ} (hf : MemLp f 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y => f (x, y)) 2 ν := by
  have hInt := ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf).prod_right_ae
  have hMeas := hf.aestronglyMeasurable.prodMk_left
  filter_upwards [hInt, hMeas] with x hx hmx
  exact (memLp_two_iff_integrable_sq_norm hmx).2 hx

end BorisovGolovina

namespace BorisovGolovina

open MeasureTheory Set Filter
open scoped Real ContDiff

/-- The sine projection is bounded from L² over any measurable longitudinal window
of the actual cylinder to L² of the longitudinal window. -/
theorem modeCoeff_memLp {S : Set ℝ} (_hS : MeasurableSet S) (n : ℤ)
    {f : Point 2 → ℂ} (hf : MemLp f 2
      (volume.restrict (stripSection.cylinder ∩ (fun p : Point 2 => p 0) ⁻¹' S))) :
    MemLp (modeCoeff n f) 2 (volume.restrict S) := by
  let μ := volume.restrict S
  let ν := volume.restrict (Ioo (0 : ℝ) π)
  let F : ℝ × ℝ → ℂ := fun q => f ![q.1, q.2]
  have hF : MemLp F 2 (μ.prod ν) := hf.comp_measurePreserving (strip_measure_equiv S)
  have hFs : ∀ᵐ x ∂μ, MemLp (fun y => F (x, y)) 2 ν := memLp_prod_section_ae hF
  have hφ : AEStronglyMeasurable
      (fun q : ℝ × ℝ => Real.sin ((n : ℝ) * q.2)) (μ.prod ν) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_snd)).aestronglyMeasurable
  have hm : AEStronglyMeasurable (modeCoeff n f) μ := by
    exact (hφ.smul hF.aestronglyMeasurable).integral_prod_right'
  apply (memLp_two_iff_integrable_sq_norm hm).2
  have hJ := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).1 hF
  have hR := hJ.integral_prod_left.const_mul π
  refine hR.mono (hm.norm.pow 2) ?_
  filter_upwards [hFs] with x hx
  change |‖modeCoeff n f x‖ ^ 2| ≤ |π * ∫ y, ‖F (x, y)‖ ^ 2 ∂ν|
  rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg
    (mul_nonneg Real.pi_pos.le (integral_nonneg fun _ => sq_nonneg _))]
  exact modeCoeff_sq_le n hx

end BorisovGolovina

namespace BorisovGolovina

open MeasureTheory Set Filter
open scoped Real ContDiff

theorem modeCoeff_L2_slices_ae {f : Point 2 → ℂ}
    (hf : LocallyL2On stripSection.cylinder f) :
    ∀ᵐ x : ℝ, MemLp (fun y => f ![x, y]) 2 (volume.restrict (Ioo (0 : ℝ) π)) := by
  let ν := volume.restrict (Ioo (0 : ℝ) π)
  let F : ℝ × ℝ → ℂ := fun q => f ![q.1, q.2]
  have hRestriction (k : ℕ) :
      ∀ᵐ x : ℝ, |x| < (k : ℝ) → MemLp (fun y => F (x, y)) 2 ν := by
    let S := Ioo (-(k : ℝ)) (k : ℝ)
    let K := Metric.closedBall (0 : Point 2) ((k : ℝ) + π)
    have hsub : stripSection.cylinder ∩ (fun p : Point 2 => p 0) ⁻¹' S ⊆
        stripSection.cylinder ∩ K := by
      intro p hp
      refine ⟨hp.1, ?_⟩
      rw [Metric.mem_closedBall, dist_pi_le_iff (by positivity)]
      intro j
      fin_cases j
      · have hx := hp.2
        change p 0 ∈ S at hx
        change dist (p 0) 0 ≤ (k : ℝ) + π
        rw [Real.dist_eq, sub_zero, abs_le]
        exact ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩
      · have hy := (mem_strip_cylinder p).1 hp.1
        change dist (p 1) 0 ≤ (k : ℝ) + π
        rw [Real.dist_eq, sub_zero, abs_of_pos hy.1]
        linarith [hy.2, Nat.cast_nonneg (α := ℝ) k]
    have hL := (hf K (isCompact_closedBall _ _)).mono_measure (Measure.restrict_mono hsub le_rfl)
    have hP : MemLp F 2 ((volume.restrict S).prod ν) :=
      hL.comp_measurePreserving (strip_measure_equiv S)
    have hS := (ae_restrict_iff' measurableSet_Ioo).1 (memLp_prod_section_ae hP)
    exact hS.mono fun x hx hx' => hx (abs_lt.mp hx')
  have hAll := ae_all_iff.2 hRestriction
  filter_upwards [hAll] with x hx
  obtain ⟨k, hk⟩ := exists_nat_gt |x|
  exact hx k hk

/-- The slice-wise sine decomposition detects vanishing of a weak strip function. -/
theorem ae_eq_zero_of_all_modeCoeff {f : Point 2 → ℂ}
    (hf : LocallyL2On stripSection.cylinder f)
    (h : ∀ n : ℤ, modeCoeff n f =ᵐ[volume] 0) :
    f =ᵐ[volume.restrict stripSection.cylinder] 0 := by
  let ν := volume.restrict (Ioo (0 : ℝ) π)
  let F : ℝ × ℝ → ℂ := fun q => f ![q.1, q.2]
  let e := @MeasurableEquiv.finTwoArrow ℝ _
  have hE : MeasurePreserving e.symm ((volume : Measure ℝ).prod ν)
      (volume.restrict stripSection.cylinder) := by
    dsimp [e]
    simpa [ν] using strip_measure_equiv (univ : Set ℝ)
  have hM : AEStronglyMeasurable F ((volume : Measure ℝ).prod ν) :=
    hf.locallyIntegrable.aestronglyMeasurable.comp_quasiMeasurePreserving hE.quasiMeasurePreserving
  have hL := modeCoeff_L2_slices_ae hf
  have h0 : ∀ᵐ x : ℝ, ∀ᵐ y ∂ν, F (x, y) = 0 := by
    filter_upwards [hL, ae_all_iff.2 h] with x hx hz
    have ha : MemLp (fun y => F (x, y)) 2 (volume.restrict (Ioc (0 : ℝ) π)) := by
      rw [← restrict_Ioo_eq_restrict_Ioc]
      exact hx
    have hb := ae_eq_zero_of_sine_integral_L2 ha (by
      intro n
      rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
      simpa [modeCoeff, F, Complex.real_smul] using hz n)
    rw [← restrict_Ioo_eq_restrict_Ioc] at hb
    exact hb
  have hm := hM.ae_eq_mk
  have h0m : ∀ᵐ x : ℝ, ∀ᵐ y ∂ν, hM.mk F (x, y) = 0 := by
    have hm' := Measure.ae_ae_of_ae_prod hm
    filter_upwards [h0, hm'] with x hx hmx
    filter_upwards [hx, hmx] with y hy hmy
    exact hmy.symm.trans hy
  have hf0 : F =ᵐ[(volume : Measure ℝ).prod ν] 0 := by
    have hm0 := (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      hM.stronglyMeasurable_mk.measurable measurable_const)).2 h0m
    exact hm.trans hm0
  have hBack := (hE.symm e.symm).quasiMeasurePreserving.ae_eq hf0
  filter_upwards [hBack] with p hp
  change F (e p) = 0 at hp
  have hh : F (e p) = f p := congrArg f (e.symm_apply_apply p)
  exact hh.symm.trans hp

end BorisovGolovina

namespace BorisovGolovina

open MeasureTheory Set Filter
open scoped Real ContDiff

private theorem integral_cos_int (m : ℤ) :
    (∫ y in (0 : ℝ)..π, Real.cos ((m : ℝ) * y)) = if m = 0 then π else 0 := by
  by_cases h : m = 0
  · simp [h]
  · have hn : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h
    rw [if_neg h, intervalIntegral.integral_comp_mul_left _ hn, integral_cos]
    simp

/-- Exact overlap of the propagating transverse sine with any integer sine channel. -/
theorem sine_overlap (n : ℤ) :
    (∫ y in Ioo (0 : ℝ) π, Real.sin ((n : ℝ) * y) * Real.sin y) =
      if n = 1 then π / 2 else if n = -1 then -(π / 2) else 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le]
  have hEq (y : ℝ) : Real.sin ((n : ℝ) * y) * Real.sin y =
      (2 : ℝ)⁻¹ * (Real.cos (((n - 1 : ℤ) : ℝ) * y) -
        Real.cos (((n + 1 : ℤ) : ℝ) * y)) := by
    push_cast
    rw [sub_mul, add_mul, one_mul, Real.cos_sub, Real.cos_add]
    ring
  simp_rw [hEq]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),
    integral_cos_int, integral_cos_int]
  by_cases h1 : n = 1
  · subst n
    norm_num
    ring
  by_cases h2 : n = -1
  · subst n
    norm_num
    ring
  have h3 : n - 1 ≠ 0 := by omega
  have h4 : n + 1 ≠ 0 := by omega
  simp [h1, h2, h3, h4]

/-- Projecting a separated open-channel wave uses its actual sine normalization. -/
theorem modeCoeff_separated_sine (n : ℤ) (A : ℝ → ℂ) (x : ℝ) :
    modeCoeff n (fun p => A (p 0) * (Real.sin (p 1) : ℂ)) x =
      A x * (if n = 1 then (π / 2 : ℝ) else if n = -1 then -(π / 2) else 0 : ℝ) := by
  unfold modeCoeff
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.real_smul]
  have hEq (y : ℝ) : (Real.sin ((n : ℝ) * y) : ℂ) * (A x * Real.sin y) =
      A x * ((Real.sin ((n : ℝ) * y) * Real.sin y : ℝ) : ℂ) := by push_cast; ring
  simp_rw [hEq, integral_const_mul]
  rw [integral_complex_ofReal, sine_overlap]

end BorisovGolovina

namespace BorisovGolovina

open MeasureTheory Set Filter
open scoped Real ContDiff

/-- An actual outgoing separated open-channel term projects to the required scalar
radiation expression. The weighted remainder stays in L² after projection. -/
theorem modeCoeff_weighted_remainder {S : Set ℝ} (hS : MeasurableSet S) (n : ℤ)
    {f w : Point 2 → ℂ} {e a : ℝ → ℂ}
    (hw : MemLp (fun p => e (p 0) * w p) 2
      (volume.restrict (stripSection.cylinder ∩ (fun p : Point 2 => p 0) ⁻¹' S)))
    (hf : ∀ᵐ p ∂volume.restrict (stripSection.cylinder ∩ (fun p : Point 2 => p 0) ⁻¹' S),
      f p = w p + a (p 0) * (Real.sin (p 1) : ℂ)) :
    MemLp (fun x => e x * (modeCoeff n f x -
      a x * (if n = 1 then (π / 2 : ℝ) else if n = -1 then -(π / 2) else 0 : ℝ)))
      2 (volume.restrict S) := by
  let μ := volume.restrict S
  let ν := volume.restrict (Ioo (0 : ℝ) π)
  let W : Point 2 → ℂ := fun p => e (p 0) * w p
  have hM := strip_measure_equiv S
  have hL := modeCoeff_memLp hS n hw
  have hW := memLp_prod_section_ae (hw.comp_measurePreserving hM)
  have hAE := Measure.ae_ae_of_ae_prod (hM.quasiMeasurePreserving.ae hf)
  refine MemLp.ae_eq ?_ hL
  filter_upwards [hW, hAE] with x hx hfx
  have hI : Integrable (fun y => Real.sin ((n : ℝ) * y) • W ![x, y]) ν :=
    (hx.integrable (by norm_num)).bdd_smul 1 (by fun_prop : AEStronglyMeasurable (fun y : ℝ => Real.sin ((n : ℝ) * y)) ν)
      (Eventually.of_forall fun y => by simpa using Real.abs_sin_le_one ((n : ℝ) * y))
  let A : Point 2 → ℂ := fun p => a (p 0) * (Real.sin (p 1) : ℂ)
  have hJ : Integrable (fun y : ℝ => Real.sin ((n : ℝ) * y) • (e x * A ![x, y])) ν := by
    have ht : Continuous (fun y : ℝ => Real.sin ((n : ℝ) * y) • (e x * A ![x, y])) := by
      simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one]
      fun_prop
    apply (ht.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hfactor (g : Point 2 → ℂ) : modeCoeff n (fun p => e (p 0) * g p) x =
      e x * modeCoeff n g x := by
    unfold modeCoeff
    rw [← integral_const_mul]
    congr 1
    ext y
    simp only [Matrix.cons_val_zero, Complex.real_smul]
    ring
  have hE : modeCoeff n (fun p => e (p 0) * f p) x =
      modeCoeff n W x + modeCoeff n (fun p => e (p 0) * A p) x := by
    unfold modeCoeff
    have hAdd := integral_add hI hJ
    change (∫ y, (Real.sin ((n : ℝ) * y) • W ![x, y]) +
      Real.sin ((n : ℝ) * y) • (e x * A ![x, y]) ∂ν) =
      (∫ y, Real.sin ((n : ℝ) * y) • W ![x, y] ∂ν) +
      (∫ y, Real.sin ((n : ℝ) * y) • (e x * A ![x, y]) ∂ν) at hAdd
    simp only [Matrix.cons_val_zero]
    rw [← hAdd]
    apply integral_congr_ae
    filter_upwards [hfx] with y hy
    change f ![x, y] = w ![x, y] + A ![x, y] at hy
    rw [hy]; dsimp only [W]; rw [Matrix.cons_val_zero, mul_add, smul_add]
  rw [hfactor f, hfactor A, modeCoeff_separated_sine n a x] at hE
  change modeCoeff n W x = e x * (modeCoeff n f x -
    a x * (if n = 1 then (π / 2 : ℝ) else if n = -1 then -(π / 2) else 0 : ℝ))
  linear_combination -hE

end BorisovGolovina

open Filter Topology
open scoped Real

namespace BorisovGolovina

/-- The square root branch that is positive on the positive real axis. -/
noncomputable def outgoingSqrt (z : ℂ) : ℂ := z ^ (1 / 2 : ℂ)

noncomputable def evenMatching (q r : ℂ) : ℂ :=
  -q * Complex.sin (q * (π / 4 : ℝ)) - r * Complex.cos (q * (π / 4 : ℝ))

noncomputable def oddMatching (q r : ℂ) : ℂ :=
  q * Complex.cos (q * (π / 4 : ℝ)) - r * Complex.sin (q * (π / 4 : ℝ))

private lemma outgoingSqrt_ofReal {x : ℝ} (hx : 0 ≤ x) :
    outgoingSqrt (x : ℂ) = (√x : ℝ) := by
  rw [outgoingSqrt, Real.sqrt_eq_rpow]
  simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
    (Complex.ofReal_cpow hx (1 / 2 : ℝ)).symm

private lemma sqrt_sub_deriv : HasDerivAt (fun z : ℂ => outgoingSqrt (z - 2)) (1 / 2) 3 := by
  have h := ((hasDerivAt_id (3 : ℂ)).sub_const 2).cpow_const
    (c := (1 / 2 : ℂ)) (by rw [Complex.mem_slitPlane_iff]; left; norm_num)
  simpa [outgoingSqrt, id_eq, show (3 : ℂ) - 2 = 1 by norm_num] using h

private lemma sqrt_four_sub_deriv :
    HasDerivAt (fun z : ℂ => outgoingSqrt (4 - z)) (-1 / 2) 3 := by
  have h := ((hasDerivAt_id (3 : ℂ)).const_sub 4).cpow_const
    (c := (1 / 2 : ℂ)) (by rw [Complex.mem_slitPlane_iff]; left; norm_num)
  simpa [outgoingSqrt, id_eq, show (4 : ℂ) - 3 = 1 by norm_num, neg_div] using h

private lemma half_sin_cos :
    Complex.sin ((π / 4 : ℝ) : ℂ) = Complex.cos ((π / 4 : ℝ) : ℂ) := by
  rw [← Complex.ofReal_sin, ← Complex.ofReal_cos, Real.sin_pi_div_four, Real.cos_pi_div_four]

private lemma half_sin_pos : 0 < Real.sin (π / 4) := by
  rw [Real.sin_pi_div_four]
  positivity

private lemma closed_even_deriv :
    HasDerivAt (fun z : ℂ => evenMatching (outgoingSqrt (z - 2)) (-outgoingSqrt (4 - z)))
      (-(1 + ((π / 4 : ℝ) : ℂ)) * Complex.sin ((π / 4 : ℝ) : ℂ)) 3 := by
  let q := fun z : ℂ => outgoingSqrt (z - 2)
  let r := fun z : ℂ => -outgoingSqrt (4 - z)
  have hq : HasDerivAt q (1 / 2) 3 := sqrt_sub_deriv
  have hr : HasDerivAt r (1 / 2) 3 := by
    convert sqrt_four_sub_deriv.neg using 1 <;> try rfl
    ring
  have hq3 : q 3 = 1 := by
    norm_num [q, outgoingSqrt]
  have hr3 : r 3 = -1 := by
    norm_num [r, outgoingSqrt]
  have hqa := hq.mul_const (((π / 4 : ℝ) : ℂ))
  have hd := (hq.neg.mul hqa.csin).sub (hr.mul hqa.ccos)
  change HasDerivAt (fun z => evenMatching (q z) (r z)) _ 3
  convert hd using 1 <;> try rfl
  simp only [Pi.neg_apply, hq3, hr3, one_mul]
  rw [← half_sin_cos]
  ring

theorem closed_even_at_three : evenMatching (outgoingSqrt ((3 : ℂ) - 2)) (-outgoingSqrt (4 - 3)) = 0 := by
  rw [show outgoingSqrt ((3 : ℂ) - 2) = 1 by norm_num [outgoingSqrt],
    show outgoingSqrt ((4 : ℂ) - 3) = 1 by norm_num [outgoingSqrt], evenMatching, one_mul,
    ← half_sin_cos]
  ring

/-- In the first two transverse modes, the outgoing matching factors of the square well have
no zeros sufficiently close to 3 other than the even factor of the second mode at 3 itself. -/
theorem squareWell_factors_nonzero_near_three :
    ∀ᶠ z : ℂ in 𝓝[≠] (3 : ℂ),
      evenMatching (outgoingSqrt (z + 1)) (Complex.I * outgoingSqrt (z - 1)) ≠ 0 ∧
      oddMatching (outgoingSqrt (z + 1)) (Complex.I * outgoingSqrt (z - 1)) ≠ 0 ∧
      evenMatching (outgoingSqrt (z - 2)) (-outgoingSqrt (4 - z)) ≠ 0 ∧
      oddMatching (outgoingSqrt (z - 2)) (-outgoingSqrt (4 - z)) ≠ 0 := by
  have hq : outgoingSqrt ((3 : ℂ) + 1) = 2 := by
    rw [show (3 : ℂ) + 1 = ((4 : ℝ) : ℂ) by norm_num, outgoingSqrt_ofReal (by norm_num)]
    norm_num
  have hr : outgoingSqrt ((3 : ℂ) - 1) = ((√2 : ℝ) : ℂ) := by
    rw [show (3 : ℂ) - 1 = ((2 : ℝ) : ℂ) by norm_num, outgoingSqrt_ofReal (by norm_num)]
  have hqa : ((2 : ℂ) * ((π / 4 : ℝ) : ℂ)) = ((π / 2 : ℝ) : ℂ) := by push_cast; ring
  have he : evenMatching (outgoingSqrt ((3 : ℂ) + 1)) (Complex.I * outgoingSqrt (3 - 1)) ≠ 0 := by
    rw [evenMatching, hq, hr, hqa, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
    norm_num
  have ho : oddMatching (outgoingSqrt ((3 : ℂ) + 1)) (Complex.I * outgoingSqrt (3 - 1)) ≠ 0 := by
    rw [oddMatching, hq, hr, hqa, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
    simp [ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))]
  have hqC : ContinuousAt (fun z : ℂ => outgoingSqrt (z + 1)) 3 :=
    (continuousAt_cpow_const (by rw [Complex.mem_slitPlane_iff]; left; norm_num)).comp
      (continuousAt_id.add continuousAt_const)
  have hrC : ContinuousAt (fun z : ℂ => Complex.I * outgoingSqrt (z - 1)) 3 :=
    continuousAt_const.mul ((continuousAt_cpow_const
      (by rw [Complex.mem_slitPlane_iff]; left; norm_num)).comp
      (continuousAt_id.sub continuousAt_const))
  have heC : ContinuousAt (fun z => evenMatching (outgoingSqrt (z + 1))
      (Complex.I * outgoingSqrt (z - 1))) 3 :=
    (hqC.neg.mul (Complex.continuous_sin.continuousAt.comp (hqC.mul continuousAt_const))).sub
      (hrC.mul (Complex.continuous_cos.continuousAt.comp (hqC.mul continuousAt_const)))
  have hoC : ContinuousAt (fun z => oddMatching (outgoingSqrt (z + 1))
      (Complex.I * outgoingSqrt (z - 1))) 3 :=
    (hqC.mul (Complex.continuous_cos.continuousAt.comp (hqC.mul continuousAt_const))).sub
      (hrC.mul (Complex.continuous_sin.continuousAt.comp (hqC.mul continuousAt_const)))
  have hceD : -(1 + ((π / 4 : ℝ) : ℂ)) * Complex.sin ((π / 4 : ℝ) : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sin, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_neg,
      ← Complex.ofReal_mul, Ne, Complex.ofReal_eq_zero]
    exact ne_of_lt (mul_neg_of_neg_of_pos (by linarith [Real.pi_pos]) half_sin_pos)
  have hco0 : oddMatching (outgoingSqrt ((3 : ℂ) - 2)) (-outgoingSqrt (4 - 3)) ≠ 0 := by
    rw [show outgoingSqrt ((3 : ℂ) - 2) = 1 by norm_num [outgoingSqrt],
      show outgoingSqrt ((4 : ℂ) - 3) = 1 by norm_num [outgoingSqrt], oddMatching, one_mul, one_mul,
      ← half_sin_cos]
    have hh : Complex.sin ((π / 4 : ℝ) : ℂ) -
        -1 * Complex.sin ((π / 4 : ℝ) : ℂ) = (2 : ℂ) * Complex.sin ((π / 4 : ℝ) : ℂ) := by ring
    rw [hh]
    exact mul_ne_zero (by norm_num) (by rw [← Complex.ofReal_sin]; exact_mod_cast half_sin_pos.ne')
  have hqcC := sqrt_sub_deriv.continuousAt
  have hrcC := sqrt_four_sub_deriv.neg.continuousAt
  have hcoC : ContinuousAt (fun z => oddMatching (outgoingSqrt (z - 2))
      (-outgoingSqrt (4 - z))) 3 :=
    (hqcC.mul (Complex.continuous_cos.continuousAt.comp (hqcC.mul continuousAt_const))).sub
      (hrcC.mul (Complex.continuous_sin.continuousAt.comp (hqcC.mul continuousAt_const)))
  have hce := closed_even_deriv.eventually_ne (c := 0) hceD
  filter_upwards [heC.eventually_ne he |>.filter_mono nhdsWithin_le_nhds,
    hoC.eventually_ne ho |>.filter_mono nhdsWithin_le_nhds, hce,
    hcoC.eventually_ne hco0 |>.filter_mono nhdsWithin_le_nhds] with z hz₁ hz₂ hz₃ hz₄
  exact ⟨hz₁, hz₂, hz₃, hz₄⟩

end BorisovGolovina

namespace BorisovGolovina

open Set
open scoped Real

/-- Matching a constant-coefficient interior to opposite outgoing Robin conditions. -/
theorem eq_zero_of_nonzero_matching {q r : ℂ} (hq : q ≠ 0)
    {f f' : ℝ → ℂ} (hf : Continuous f) (hf' : Continuous f')
    (hd : ∀ x ∈ Ioo (-(π / 4)) (π / 4), HasDerivAt f (f' x) x)
    (hd' : ∀ x ∈ Ioo (-(π / 4)) (π / 4), HasDerivAt f' (-q ^ 2 * f x) x)
    (ha : f' (-(π / 4)) = -r * f (-(π / 4)))
    (hb : f' (π / 4) = r * f (π / 4))
    (he : evenMatching q r ≠ 0) (ho : oddMatching q r ≠ 0) :
    EqOn f 0 (Icc (-(π / 4)) (π / 4)) := by
  let a : ℝ := π / 4
  have ha0 : 0 < a := by dsimp [a]; positivity
  let s : ℝ → ℂ := fun x => Complex.sin (q * (x : ℂ))
  let c : ℝ → ℂ := fun x => Complex.cos (q * (x : ℂ))
  have hs (x : ℝ) : HasDerivAt s (c x * q) x := by
    have h := ((hasDerivAt_id (x : ℂ)).const_mul q).csin.comp_ofReal
    simpa [s, c] using h
  have hc (x : ℝ) : HasDerivAt c (-s x * q) x := by
    have h := ((hasDerivAt_id (x : ℂ)).const_mul q).ccos.comp_ofReal
    simpa [s, c] using h
  let A : ℝ → ℂ := fun x => c x * f x - s x * f' x / q
  let B : ℝ → ℂ := fun x => s x * f x + c x * f' x / q
  have hA (x : ℝ) (hx : x ∈ Ioo (-a) a) : HasDerivAt A 0 x := by
    convert ((hc x).mul (hd x hx)).sub (((hs x).mul (hd' x hx)).div_const q) using 1 <;> try rfl
    field_simp
    ring
  have hB (x : ℝ) (hx : x ∈ Ioo (-a) a) : HasDerivAt B 0 x := by
    convert ((hs x).mul (hd x hx)).add (((hc x).mul (hd' x hx)).div_const q) using 1 <;> try rfl
    field_simp
    ring
  have hconst (g : ℝ → ℂ) (hg : Continuous g)
      (h : ∀ x ∈ Ioo (-a) a, HasDerivAt g 0 x) : EqOn g (fun _ => g 0) (Icc (-a) a) := by
    have hEq : EqOn g (fun _ => g 0) (Ioo (-a) a) := by
      intro x hx
      exact isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-a) a).isPreconnected
        (fun y hy => (h y hy).differentiableAt.differentiableWithinAt)
        (fun y hy => (h y hy).deriv) hx ⟨by linarith, ha0⟩
    have hClosure := hEq.closure hg continuous_const
    rwa [closure_Ioo (by linarith)] at hClosure
  have hAs := hconst A (by dsimp [A]; fun_prop (disch := assumption)) hA
  have hBs := hconst B (by dsimp [B]; fun_prop (disch := assumption)) hB
  have hrepr (x : ℝ) (hx : x ∈ Icc (-a) a) :
      f x = A 0 * c x + B 0 * s x ∧
      f' x = A 0 * (-q * s x) + B 0 * (q * c x) := by
    rw [← show A x = A 0 from hAs hx, ← show B x = B 0 from hBs hx]
    have ht : c x ^ 2 + s x ^ 2 = 1 := by
      dsimp [s, c]
      rw [add_comm, Complex.sin_sq_add_cos_sq]
    constructor
    · calc
        f x = (c x ^ 2 + s x ^ 2) * f x := by rw [ht, one_mul]
        _ = _ := by dsimp only [A, B]; ring
    · calc
        f' x = (c x ^ 2 + s x ^ 2) * f' x := by rw [ht, one_mul]
        _ = _ := by dsimp only [A, B]; field_simp; ring
  have hr := hrepr a ⟨by linarith, le_rfl⟩
  have hl := hrepr (-a) ⟨le_rfl, by linarith⟩
  have hsneg : s (-a) = -s a := by
    simp only [s, Complex.ofReal_neg, mul_neg, Complex.sin_neg]
  have hcneg : c (-a) = c a := by
    simp only [c, Complex.ofReal_neg, mul_neg, Complex.cos_neg]
  have hright : A 0 * evenMatching q r + B 0 * oddMatching q r = 0 := by
    change f' a = r * f a at hb
    rw [hr.1, hr.2] at hb
    change A 0 * (-q * s a - r * c a) + B 0 * (q * c a - r * s a) = 0
    linear_combination hb
  have hleft : -(A 0 * evenMatching q r) + B 0 * oddMatching q r = 0 := by
    change f' (-a) = -r * f (-a) at ha
    rw [hl.1, hl.2, hsneg, hcneg] at ha
    change -(A 0 * (-q * s a - r * c a)) + B 0 * (q * c a - r * s a) = 0
    linear_combination ha
  have hA0 : A 0 = 0 := by
    have hp : A 0 * evenMatching q r = 0 := by linear_combination (hright - hleft) / 2
    exact (mul_eq_zero.mp hp).resolve_right he
  have hB0 : B 0 = 0 := by
    have hp : B 0 * oddMatching q r = 0 := by linear_combination (hright + hleft) / 2
    exact (mul_eq_zero.mp hp).resolve_right ho
  intro x hx
  rw [(hrepr x hx).1, hA0, hB0]
  simp

end BorisovGolovina

namespace BorisovGolovina

open Set Filter Topology
open scoped Real

theorem outgoingSqrt_sq (z : ℂ) : outgoingSqrt z ^ 2 = z := by
  rw [outgoingSqrt, ← Complex.cpow_nat_mul, show ((2 : ℕ) : ℂ) * (1 / 2) = 1 by norm_num,
    Complex.cpow_one]

theorem outgoingSqrt_re_nonneg (z : ℂ) : 0 ≤ (outgoingSqrt z).re := by
  by_cases hz : z = 0
  · simp [hz, outgoingSqrt]
  rw [outgoingSqrt, Complex.cpow_def, if_neg hz, Complex.exp_re]
  apply mul_nonneg (Real.exp_pos _).le
  apply Real.cos_nonneg_of_mem_Icc
  have hIm : ((Complex.log z) * (1 / 2 : ℂ)).im = z.arg / 2 := by
    rw [Complex.mul_im]
    norm_num [Complex.div_im, Complex.div_re, Complex.log_im]
    ring
  rw [hIm]
  exact ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith [Complex.arg_le_pi z]⟩

theorem outgoingSqrt_re_gt_quarter {z : ℂ} (hz : (1 / 2 : ℝ) ≤ z.re) :
    1 / 4 < (outgoingSqrt z).re := by
  let w := outgoingSqrt z
  have hP := outgoingSqrt_re_nonneg z
  have hEq : w.re * w.re - w.im * w.im = z.re := by
    change (w * w).re = z.re
    rw [← pow_two, outgoingSqrt_sq]
  by_contra! h
  have hh : w.re * w.re ≤ (1 / 4 : ℝ) * (1 / 4) :=
    mul_le_mul h h hP (by norm_num)
  nlinarith [sq_nonneg w.im]

noncomputable def openMomentum (z : ℂ) : ℂ := outgoingSqrt (z - 1)

theorem openMomentum_center : openMomentum 3 = ((√2 : ℝ) : ℂ) := by
  unfold openMomentum
  rw [show (3 : ℂ) - 1 = ((2 : ℝ) : ℂ) by norm_num, outgoingSqrt_ofReal (by norm_num)]

theorem openMomentum_analytic {z : ℂ} (hz : 1 < z.re) :
    AnalyticAt ℂ openMomentum z := by
  unfold openMomentum outgoingSqrt
  have hs : z - 1 ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    simpa using sub_pos.mpr hz
  have ha : AnalyticAt ℂ (fun w : ℂ => w - 1) z := analyticAt_id.sub analyticAt_const
  exact ha.cpow analyticAt_const hs

theorem momentum_window :
    ∀ᶠ z : ℂ in 𝓝 (3 : ℂ), |(openMomentum z).im| < 1 / 4 := by
  have h := (Complex.continuous_im.continuousAt.comp (openMomentum_analytic (z := 3) (by norm_num)).continuousAt).abs
  have hC : |(openMomentum 3).im| < 1 / 4 := by rw [openMomentum_center]; norm_num
  exact h.eventually_lt continuousAt_const hC

end BorisovGolovina

open Set Filter Topology
open scoped ComplexConjugate

namespace BorisovGolovina

private lemma conjugate_mul_re (u v : ℂ) :
    (conj u * (v * u)).re = v.re * Complex.normSq u := by
  rw [mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.normSq_eq_norm_sq]

/-- A positive-real-part potential precludes a nonzero mode with decaying Robin data.
Only the equation in the interval interior and continuous first derivative at the endpoints
are needed, so this applies to interfaces of piecewise constant potentials. -/
theorem eq_zero_on_interior_of_coercive_robin {a b : ℝ} (hab : a < b)
    {f f' : ℝ → ℂ} {V : ℝ → ℂ} {r : ℂ}
    (hf : Continuous f) (hf' : Continuous f')
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hd' : ∀ x ∈ Ioo a b, HasDerivAt f' (V x * f x) x)
    (hV : ∀ x ∈ Ioo a b, 0 < (V x).re)
    (hr : r.re ≤ 0)
    (ha : f' a = -r * f a) (hb : f' b = r * f b) :
    EqOn f 0 (Ioo a b) := by
  let P : ℝ → ℝ := fun x => (conj (f x) * f' x).re
  have hPc : Continuous P := Complex.continuous_re.comp ((Complex.continuous_conj.comp hf).mul hf')
  have hP (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt P (Complex.normSq (f' x) + (V x).re * Complex.normSq (f x)) x := by
    have hj : HasDerivAt (fun t => conj (f t)) (conj (f' x)) x :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (hd x hx)
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hj.mul (hd' x hx))
    convert h using 1 <;> try rfl
    change _ = (conj (f' x) * f' x + conj (f x) * (V x * f x)).re
    rw [Complex.add_re, Complex.conj_mul', conjugate_mul_re, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_pow, Complex.ofReal_re]
  have hmono : MonotoneOn P (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hPc.continuousOn
    · rw [interior_Icc]
      exact fun x hx => (hP x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hP x hx).deriv]
      exact add_nonneg (Complex.normSq_nonneg _) (mul_nonneg (hV x hx).le (Complex.normSq_nonneg _))
  have hPa : 0 ≤ P a := by
    change 0 ≤ (conj (f a) * f' a).re
    rw [ha, conjugate_mul_re, Complex.neg_re]
    exact mul_nonneg (neg_nonneg.mpr hr) (Complex.normSq_nonneg _)
  have hPb : P b ≤ 0 := by
    change (conj (f b) * f' b).re ≤ 0
    rw [hb, conjugate_mul_re]
    exact mul_nonpos_of_nonpos_of_nonneg hr (Complex.normSq_nonneg _)
  have hPzero (x : ℝ) (hx : x ∈ Icc a b) : P x = 0 :=
    le_antisymm ((hmono hx ⟨hab.le, le_rfl⟩ hx.2).trans hPb)
      (hPa.trans (hmono ⟨le_rfl, hab.le⟩ hx hx.1))
  intro x hx
  have hLoc : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 x] P := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
    exact (hPzero y hy).symm
  have hz := ((hP x hx).congr_of_eventuallyEq hLoc).deriv
  rw [deriv_const] at hz
  have hns : Complex.normSq (f x) = 0 := by
    have hp := Complex.normSq_nonneg (f' x)
    have hq := Complex.normSq_nonneg (f x)
    have hpos := hV x hx
    nlinarith
  exact (Complex.normSq_eq_zero.mp hns)

end BorisovGolovina

namespace BorisovGolovina

private lemma const_of_hasDerivAt_zero {f : ℝ → ℂ}
    (hf : ∀ x, HasDerivAt f 0 x) (x y : ℝ) : f x = f y :=
  is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt) (fun t => (hf t).deriv) x y

private lemma hasDerivAt_exp_mul_ofReal (r : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => Complex.exp (r * (y : ℂ)))
      (Complex.exp (r * (x : ℂ)) * r) x := by
  have h := ((hasDerivAt_id x).ofReal_comp.const_mul r).cexp
  simpa using h

/-- A nonthreshold free channel cannot be outgoing at both ends. -/
theorem eq_zero_of_free_outgoing {r : ℂ} (hr : r ≠ 0) {f f' : ℝ → ℂ}
    (h : ∀ x, HasDerivAt f (f' x) x)
    (h' : ∀ x, HasDerivAt f' (r^2 * f x) x)
    {a b : ℝ} (ha : f' a = -r * f a) (hb : f' b = r * f b) : f = 0 := by
  let p : ℝ → ℂ := fun x => Complex.exp (r * (x : ℂ)) * (f' x - r * f x)
  let m : ℝ → ℂ := fun x => Complex.exp (-r * (x : ℂ)) * (f' x + r * f x)
  have hp (x : ℝ) : HasDerivAt p 0 x := by
    convert (hasDerivAt_exp_mul_ofReal r x).mul ((h' x).sub ((h x).const_mul r)) using 1
    all_goals try rfl
    simp only [Pi.sub_apply]
    ring
  have hm (x : ℝ) : HasDerivAt m 0 x := by
    convert (hasDerivAt_exp_mul_ofReal (-r) x).mul ((h' x).add ((h x).const_mul r)) using 1
    all_goals try rfl
    simp only [Pi.add_apply]
    ring
  have hpb : p b = 0 := by simp [p, hb]
  have hma : m a = 0 := by simp [m, ha]
  ext x
  have hpx : p x = 0 := (const_of_hasDerivAt_zero hp x b).trans hpb
  have hmx : m x = 0 := (const_of_hasDerivAt_zero hm x a).trans hma
  have h1 : f' x - r * f x = 0 :=
    (mul_eq_zero.mp hpx).resolve_left (Complex.exp_ne_zero _)
  have h2 : f' x + r * f x = 0 :=
    (mul_eq_zero.mp hmx).resolve_left (Complex.exp_ne_zero _)
  have hrx : r * f x = 0 := by linear_combination (h2 - h1) / 2
  exact (mul_eq_zero.mp hrx).resolve_left hr

/-- On any connected exterior interval every free scalar mode is a sum of the two
exponentials, with no asymptotic approximation. -/
theorem free_mode_exponentials {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    {x₀ : ℝ} (hx₀ : x₀ ∈ s) {r : ℂ} (hr : r ≠ 0) {f f' : ℝ → ℂ}
    (h : ∀ x ∈ s, HasDerivAt f (f' x) x)
    (h' : ∀ x ∈ s, HasDerivAt f' (r^2 * f x) x) :
    ∃ Cpos Cneg : ℂ, ∀ x ∈ s,
      f x = Cpos * Complex.exp (r * (x : ℂ)) + Cneg * Complex.exp (-r * (x : ℂ)) ∧
      f' x = r * (Cpos * Complex.exp (r * (x : ℂ)) - Cneg * Complex.exp (-r * (x : ℂ))) := by
  let p : ℝ → ℂ := fun x => Complex.exp (r * (x : ℂ)) * (f' x - r * f x)
  let m : ℝ → ℂ := fun x => Complex.exp (-r * (x : ℂ)) * (f' x + r * f x)
  have hp (x : ℝ) (hx : x ∈ s) : HasDerivAt p 0 x := by
    convert (hasDerivAt_exp_mul_ofReal r x).mul ((h' x hx).sub ((h x hx).const_mul r))
      using 1 <;> try rfl
    simp only [Pi.sub_apply]
    ring
  have hm (x : ℝ) (hx : x ∈ s) : HasDerivAt m 0 x := by
    convert (hasDerivAt_exp_mul_ofReal (-r) x).mul ((h' x hx).add ((h x hx).const_mul r))
      using 1 <;> try rfl
    simp only [Pi.add_apply]
    ring
  have hconst {g : ℝ → ℂ} (hg : ∀ x ∈ s, HasDerivAt g 0 x) (x : ℝ) (hx : x ∈ s) :
      g x = g x₀ :=
    hs.is_const_of_deriv_eq_zero hs' (fun t ht => (hg t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hg t ht).deriv) hx hx₀
  refine ⟨m x₀ / (2 * r), -p x₀ / (2 * r), fun x hx => ?_⟩
  rw [← hconst hp x hx, ← hconst hm x hx]
  have hE : Complex.exp (r * (x : ℂ)) * Complex.exp (-r * (x : ℂ)) = 1 := by
    rw [← Complex.exp_add, show r * (x : ℂ) + -r * (x : ℂ) = 0 by ring, Complex.exp_zero]
  have hE' : Complex.exp (-r * (x : ℂ)) * Complex.exp (r * (x : ℂ)) = 1 := by
    rw [mul_comm, hE]
  have hh₁ : (m x / (2 * r)) * Complex.exp (r * (x : ℂ)) = (f' x + r * f x) / (2 * r) := by
    calc
      _ = (Complex.exp (-r * (x : ℂ)) * Complex.exp (r * (x : ℂ))) *
          (f' x + r * f x) / (2 * r) := by dsimp only [m]; ring
      _ = _ := by rw [hE', one_mul]
  have hh₂ : (-p x / (2 * r)) * Complex.exp (-r * (x : ℂ)) = -(f' x - r * f x) / (2 * r) := by
    calc
      _ = -((Complex.exp (r * (x : ℂ)) * Complex.exp (-r * (x : ℂ))) *
          (f' x - r * f x)) / (2 * r) := by dsimp only [p]; ring
      _ = _ := by rw [hE, one_mul]
  rw [hh₁, hh₂]
  constructor <;> field_simp <;> ring

end BorisovGolovina

namespace BorisovGolovina

open Set Filter Topology
open scoped Real

noncomputable def exteriorRoot (n : ℤ) (z : ℂ) : ℂ :=
  if n.natAbs = 1 then Complex.I * openMomentum z else
    -outgoingSqrt (((n : ℝ)^2 : ℂ) - z)

theorem exteriorRoot_sq (n : ℤ) (z : ℂ) :
    exteriorRoot n z ^ 2 = ((n : ℝ)^2 : ℂ) - z := by
  by_cases h : n.natAbs = 1
  · have h' : n = 1 ∨ n = -1 := by omega
    rcases h' with hj | hj <;>
      subst n <;>
      simp [exteriorRoot, mul_pow, Complex.I_sq, openMomentum, outgoingSqrt_sq]
  · simp [exteriorRoot, h, outgoingSqrt_sq]

theorem modeRoot_closed {n : ℤ} (hn : n ≠ 0) (h : n.natAbs ≠ 1) {z : ℂ}
    (hz : z.re < 7 / 2) : (exteriorRoot n z).re < -(1 / 4) := by
  have hCases : n ≤ -2 ∨ 2 ≤ n := by omega
  have hSq : 4 ≤ (n : ℝ)^2 := by
    rcases hCases with hl | hr
    · have h' : (n : ℝ) ≤ -2 := by exact_mod_cast hl
      nlinarith
    · have h' : (2 : ℝ) ≤ n := by exact_mod_cast hr
      nlinarith
  have hRe : (1 / 2 : ℝ) ≤ ((((n : ℝ)^2 : ℂ) - z)).re := by
    rw [Complex.sub_re, ← Complex.ofReal_pow, Complex.ofReal_re]
    linarith
  rw [exteriorRoot, if_neg h, Complex.neg_re]
  linarith [outgoingSqrt_re_gt_quarter hRe]

theorem exteriorRoot_open {n : ℤ} (hn : n.natAbs = 1) {z : ℂ}
    (h : |(openMomentum z).im| < 1 / 4) :
    |(exteriorRoot n z).re| < 1 / 4 := by
  simpa [exteriorRoot, hn, Complex.mul_re] using h

/-- Given exact Robin conditions on either exterior ray, all nontrivial square-well modes
have energy 3 in a sufficiently small neighborhood of 3. -/
theorem no_nonzero_squareWell_mode :
    ∀ᶠ z : ℂ in 𝓝[≠] (3 : ℂ),
    ∀ n : ℤ, n ≠ 0 → ∀ F G : ℝ → ℂ,
      Continuous F → Continuous G →
      (∀ x, HasDerivAt F (G x) x) →
      (∀ x ∈ Ioo (-(π / 4)) (π / 4),
        HasDerivAt G ((((n : ℝ)^2 : ℂ) - 2 - z) * F x) x) →
      (∃ k : ℂ, ∀ x ≤ -(π / 4), F x = k * Complex.exp (-exteriorRoot n z * (x : ℂ)) ∧
        G x = -(exteriorRoot n z) * F x) →
      (∃ k : ℂ, ∀ x ≥ π / 4, F x = k * Complex.exp (exteriorRoot n z * (x : ℂ)) ∧
        G x = exteriorRoot n z * F x) →
      F = 0 := by
  have zLo : ∀ᶠ z : ℂ in 𝓝[≠] (3 : ℂ), 5 / 2 < z.re :=
    (continuousAt_const.eventually_lt Complex.continuous_re.continuousAt (by norm_num :
      (5 / 2 : ℝ) < (3 : ℂ).re)).filter_mono nhdsWithin_le_nhds
  have zHi : ∀ᶠ z : ℂ in 𝓝[≠] (3 : ℂ), z.re < 7 / 2 :=
    (Complex.continuous_re.continuousAt.eventually_lt continuousAt_const (by norm_num :
      (3 : ℂ).re < (7 / 2 : ℝ))).filter_mono nhdsWithin_le_nhds
  filter_upwards [squareWell_factors_nonzero_near_three, zLo, zHi] with z hFactor hLo hHi
  intro n hn F G hF hG hD hD' hLeft hRight
  obtain ⟨kL, hLeft⟩ := hLeft
  obtain ⟨kR, hRight⟩ := hRight
  let a : ℝ := π / 4
  let r := exteriorRoot n z
  have ha : 0 < a := by dsimp [a]; positivity
  have hInside : EqOn F 0 (Ioo (-a) a) := by
    by_cases h1 : n.natAbs = 1
    · have hs : (n : ℝ)^2 = 1 := by
        have hm : n = 1 ∨ n = -1 := by omega
        rcases hm with h | h <;> simp [h]
      let q := outgoingSqrt (z + 1)
      have hq : q ≠ 0 := by
        intro hz
        have hc := congrArg (fun w : ℂ => w ^ 2) hz
        rw [show q ^ 2 = z + 1 from outgoingSqrt_sq (z + 1), zero_pow (by decide)] at hc
        have hcR := congrArg Complex.re hc
        simp at hcR
        linarith
      have hd x (hx : x ∈ Ioo (-a) a) : HasDerivAt G (-q ^ 2 * F x) x := by
        rw [show q ^ 2 = z + 1 from outgoingSqrt_sq (z + 1)]
        convert hD' x hx using 1
        rw [← Complex.ofReal_pow, hs]
        push_cast
        ring
      have hr : exteriorRoot n z = Complex.I * outgoingSqrt (z - 1) := by simp [exteriorRoot, h1, openMomentum]
      exact (eq_zero_of_nonzero_matching hq hF hG (fun x _ => hD x) hd
        (hLeft _ le_rfl).2 (hRight _ le_rfl).2 (by rw [hr]; exact hFactor.1)
        (by rw [hr]; exact hFactor.2.1)).mono Ioo_subset_Icc_self
    · by_cases h2 : n.natAbs = 2
      · have hs : (n : ℝ)^2 = 4 := by
          have hm : n = 2 ∨ n = -2 := by omega
          rcases hm with h | h <;> norm_num [h]
        let q := outgoingSqrt (z - 2)
        have hq : q ≠ 0 := by
          intro hz
          have hc := congrArg (fun w : ℂ => w ^ 2) hz
          rw [show q ^ 2 = z - 2 from outgoingSqrt_sq (z - 2), zero_pow (by decide)] at hc
          have hcR := congrArg Complex.re hc
          simp at hcR
          linarith
        have hd x (hx : x ∈ Ioo (-a) a) : HasDerivAt G (-q ^ 2 * F x) x := by
          rw [show q ^ 2 = z - 2 from outgoingSqrt_sq (z - 2)]
          convert hD' x hx using 1
          rw [← Complex.ofReal_pow, hs]
          push_cast
          ring
        have hr : exteriorRoot n z = -outgoingSqrt (4 - z) := by
          rw [exteriorRoot, if_neg h1, ← Complex.ofReal_pow, hs]
          norm_num
        exact (eq_zero_of_nonzero_matching hq hF hG (fun x _ => hD x) hd
          (hLeft _ le_rfl).2 (hRight _ le_rfl).2 (by rw [hr]; exact hFactor.2.2.1)
          (by rw [hr]; exact hFactor.2.2.2)).mono Ioo_subset_Icc_self
      · have hs : 9 ≤ (n : ℝ)^2 := by
          have hm : n ≤ -3 ∨ 3 ≤ n := by omega
          rcases hm with h | h
          · have h' : (n : ℝ) ≤ -3 := by exact_mod_cast h
            nlinarith
          · have h' : (3 : ℝ) ≤ n := by exact_mod_cast h
            nlinarith
        apply eq_zero_on_interior_of_coercive_robin (by linarith : -a < a) hF hG
          (fun x _ => hD x) hD' _ (by linarith [modeRoot_closed hn h1 hHi])
          (hLeft _ le_rfl).2 (hRight _ le_rfl).2
        intro x _
        rw [Complex.sub_re, Complex.sub_re, ← Complex.ofReal_pow, Complex.ofReal_re]
        norm_num
        linarith
  have hClosure := hInside.closure hF continuous_const
  have hClosed : EqOn F 0 (Icc (-a) a) := by
    rwa [closure_Ioo (by linarith : -a ≠ a)] at hClosure
  have hL (x : ℝ) (hx : x ≤ -a) : F x = 0 := by
    have h0 := (hLeft (-a) le_rfl).1
    rw [show F (-a) = 0 from hClosed ⟨le_rfl, by linarith⟩] at h0
    have hk : kL = 0 := (mul_eq_zero.mp h0.symm).resolve_right (Complex.exp_ne_zero _)
    simpa [hk] using (hLeft x hx).1
  have hR (x : ℝ) (hx : a ≤ x) : F x = 0 := by
    have h0 := (hRight a le_rfl).1
    rw [show F a = 0 from hClosed ⟨by linarith, le_rfl⟩] at h0
    have hk : kR = 0 := (mul_eq_zero.mp h0.symm).resolve_right (Complex.exp_ne_zero _)
    simpa [hk] using (hRight x hx).1
  funext x
  by_cases hl : x ≤ -a
  · exact hL x hl
  by_cases hr : a ≤ x
  · exact hR x hr
  exact hInside ⟨lt_of_not_ge hl, lt_of_not_ge hr⟩

end BorisovGolovina

open MeasureTheory Set

namespace BorisovGolovina

/-- A nondecaying complex exponential cannot be square integrable on a right ray. -/
theorem coeff_eq_zero_of_exp_memLp_right {r c : ℂ} {b : ℝ} (hr : 0 ≤ r.re)
    (h : MemLp (fun x : ℝ => c * Complex.exp (r * (x : ℂ))) 2
      (volume.restrict (Ioi b))) : c = 0 := by
  let a := max b 0
  have ha : 0 ≤ a := le_max_right b 0
  have htail : MemLp (fun x : ℝ => c * Complex.exp (r * (x : ℂ))) 2
      (volume.restrict (Ioi a)) :=
    h.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi (le_max_left b 0)) le_rfl)
  have hc : MemLp (fun _ : ℝ => c) 2 (volume.restrict (Ioi a)) := by
    apply htail.of_le aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := a))] with x hx
    have hx0 : 0 ≤ x := ha.trans hx.le
    rw [norm_mul, Complex.norm_exp, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    nth_rw 1 [← mul_one ‖c‖]
    exact mul_le_mul_of_nonneg_left (Real.one_le_exp (mul_nonneg hr hx0)) (norm_nonneg c)
  rcases (memLp_const_iff (by norm_num) (by simp)).mp hc with h0 | hinf
  · exact h0
  · rw [Measure.restrict_apply_univ, Real.volume_Ioi] at hinf
    exact False.elim (lt_irrefl _ hinf)

/-- A nondecaying complex exponential cannot be square integrable on a left ray. -/
theorem coeff_eq_zero_of_exp_memLp_left {r c : ℂ} {b : ℝ} (hr : r.re ≤ 0)
    (h : MemLp (fun x : ℝ => c * Complex.exp (r * (x : ℂ))) 2
      (volume.restrict (Iio b))) : c = 0 := by
  let a := min b 0
  have ha : a ≤ 0 := min_le_right b 0
  have htail : MemLp (fun x : ℝ => c * Complex.exp (r * (x : ℂ))) 2
      (volume.restrict (Iio a)) :=
    h.mono_measure (Measure.restrict_mono (Iio_subset_Iio (min_le_left b 0)) le_rfl)
  have hc : MemLp (fun _ : ℝ => c) 2 (volume.restrict (Iio a)) := by
    apply htail.of_le aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Iio (a := a))] with x hx
    have hx0 : x ≤ 0 := hx.le.trans ha
    rw [norm_mul, Complex.norm_exp, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    nth_rw 1 [← mul_one ‖c‖]
    exact mul_le_mul_of_nonneg_left (Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos hr hx0))
      (norm_nonneg c)
  rcases (memLp_const_iff (by norm_num) (by simp)).mp hc with h0 | hinf
  · exact h0
  · rw [Measure.restrict_apply_univ, Real.volume_Iio] at hinf
    exact False.elim (lt_irrefl _ hinf)

end BorisovGolovina

namespace BorisovGolovina

open MeasureTheory Set Filter

private theorem weighted_incoming_memLp {μ : Measure ℝ} {r a b c : ℂ} (hr : r ≠ 0)
    {γ : ℝ} {f g : ℝ → ℂ}
    (h0 : ∀ᵐ x ∂μ, f x = a * Complex.exp (r * (x : ℂ)) + b * Complex.exp (-r * (x : ℂ)))
    (h1 : ∀ᵐ x ∂μ, g x = r * (a * Complex.exp (r * (x : ℂ)) - b * Complex.exp (-r * (x : ℂ))))
    (hf : MemLp (fun x : ℝ => Complex.exp ((γ : ℂ) * (x : ℂ)) *
      (f x - c * Complex.exp (r * (x : ℂ)))) 2 μ)
    (hg : MemLp (fun x : ℝ => Complex.exp ((γ : ℂ) * (x : ℂ)) *
      (g x - r * (c * Complex.exp (r * (x : ℂ))))) 2 μ) :
    MemLp (fun x : ℝ => b * Complex.exp (((γ : ℂ) - r) * (x : ℂ))) 2 μ := by
  refine MemLp.ae_eq ?_ ((hg.sub (hf.const_mul r)).const_mul (-1 / (2 * r)))
  filter_upwards [h0, h1] with x hx h'x
  simp only [Pi.sub_apply]
  rw [hx, h'x, show ((γ : ℂ) - r) * (x : ℂ) = (γ : ℂ) * (x : ℂ) + -r * (x : ℂ) by ring,
    Complex.exp_add]
  field_simp; ring

/-- The weighted remainder forces the incoming coefficient to vanish, including for an
oscillatory open mode. -/
theorem incoming_eq_zero_right {r a b c : ℂ} (hr : r ≠ 0) {γ B : ℝ}
    (hγ : r.re ≤ γ) {f g : ℝ → ℂ}
    (h0 : ∀ᵐ x ∂volume.restrict (Ioi B),
      f x = a * Complex.exp (r * (x : ℂ)) + b * Complex.exp (-r * (x : ℂ)))
    (h1 : ∀ᵐ x ∂volume.restrict (Ioi B),
      g x = r * (a * Complex.exp (r * (x : ℂ)) - b * Complex.exp (-r * (x : ℂ))))
    (hf : MemLp (fun x : ℝ => Complex.exp ((γ : ℂ) * (x : ℂ)) *
      (f x - c * Complex.exp (r * (x : ℂ)))) 2 (volume.restrict (Ioi B)))
    (hg : MemLp (fun x : ℝ => Complex.exp ((γ : ℂ) * (x : ℂ)) *
      (g x - r * (c * Complex.exp (r * (x : ℂ))))) 2 (volume.restrict (Ioi B))) : b = 0 := by
  apply coeff_eq_zero_of_exp_memLp_right _ (weighted_incoming_memLp hr h0 h1 hf hg)
  simpa using sub_nonneg.mpr hγ

/-- Left-outgoing exclusion, with the sign of the exponential weight as in (2.8). -/
theorem incoming_eq_zero_left {r a b c : ℂ} (hr : r ≠ 0) {γ B : ℝ}
    (hγ : γ ≤ r.re) {f g : ℝ → ℂ}
    (h0 : ∀ᵐ x ∂volume.restrict (Iio B),
      f x = a * Complex.exp (r * (x : ℂ)) + b * Complex.exp (-r * (x : ℂ)))
    (h1 : ∀ᵐ x ∂volume.restrict (Iio B),
      g x = r * (a * Complex.exp (r * (x : ℂ)) - b * Complex.exp (-r * (x : ℂ))))
    (hf : MemLp (fun x : ℝ => Complex.exp ((γ : ℂ) * (x : ℂ)) *
      (f x - c * Complex.exp (r * (x : ℂ)))) 2 (volume.restrict (Iio B)))
    (hg : MemLp (fun x : ℝ => Complex.exp ((γ : ℂ) * (x : ℂ)) *
      (g x - r * (c * Complex.exp (r * (x : ℂ))))) 2 (volume.restrict (Iio B))) : b = 0 := by
  apply coeff_eq_zero_of_exp_memLp_left _ (weighted_incoming_memLp hr h0 h1 hf hg)
  simpa using sub_nonpos.mpr hγ

end BorisovGolovina

namespace BorisovGolovina

open Set MeasureTheory Filter

/-- A right exterior weak mode with the source's weighted remainder satisfies the exact
outgoing Robin equation all the way to its seam. -/
theorem right_robin_of_weighted_ray {a B γ : ℝ} (haB : a ≤ B) {r c : ℂ}
    (hr : r ≠ 0) (hγ : r.re ≤ γ) {F G : ℝ → ℂ}
    (hF : Continuous F) (hG : Continuous G)
    (h : ∀ x > a, HasDerivAt F (G x) x)
    (h' : ∀ x > a, HasDerivAt G (r^2 * F x) x)
    (hf : MemLp (fun x : ℝ => Complex.exp ((γ : ℂ) * (x : ℂ)) *
      (F x - c * Complex.exp (r * (x : ℂ)))) 2 (volume.restrict (Ioi B)))
    (hg : MemLp (fun x : ℝ => Complex.exp ((γ : ℂ) * (x : ℂ)) *
      (G x - r * (c * Complex.exp (r * (x : ℂ))))) 2 (volume.restrict (Ioi B))) :
    ∃ k : ℂ, ∀ x ≥ a, F x = k * Complex.exp (r * (x : ℂ)) ∧ G x = r * F x := by
  obtain ⟨k, b, he⟩ := free_mode_exponentials isOpen_Ioi (convex_Ioi a).isPreconnected
    (x₀ := a + 1) (by simp) hr h h'
  have ht : ∀ᵐ x ∂volume.restrict (Ioi B), x ∈ Ioi a :=
    (ae_restrict_mem measurableSet_Ioi).mono fun x hx => haB.trans_lt hx
  have hz := incoming_eq_zero_right hr hγ (ht.mono fun x hx => (he x hx).1)
    (ht.mono fun x hx => (he x hx).2) hf hg
  have hh : EqOn F (fun x : ℝ => k * Complex.exp (r * (x : ℂ))) (Ioi a) := by
    intro x hx
    simpa [hz] using (he x hx).1
  have hhG : EqOn G (fun x => r * F x) (Ioi a) := by
    intro x hx
    simpa [hh hx, hz] using (he x hx).2
  refine ⟨k, fun x hx => ?_⟩
  have hxc : x ∈ closure (Ioi a) := by rw [closure_Ioi]; exact hx
  exact ⟨hh.closure hF (by fun_prop) hxc, hhG.closure hG (continuous_const.mul hF) hxc⟩

/-- The reflected exact Robin condition for the left exterior ray. -/
theorem left_robin_of_weighted_ray {a B γ : ℝ} (haB : B ≤ a) {r c : ℂ}
    (hr : r ≠ 0) (hγ : γ ≤ r.re) {F G : ℝ → ℂ}
    (hF : Continuous F) (hG : Continuous G)
    (h : ∀ x < a, HasDerivAt F (G x) x)
    (h' : ∀ x < a, HasDerivAt G (r^2 * F x) x)
    (hf : MemLp (fun x : ℝ => Complex.exp ((γ : ℂ) * (x : ℂ)) *
      (F x - c * Complex.exp (r * (x : ℂ)))) 2 (volume.restrict (Iio B)))
    (hg : MemLp (fun x : ℝ => Complex.exp ((γ : ℂ) * (x : ℂ)) *
      (G x - r * (c * Complex.exp (r * (x : ℂ))))) 2 (volume.restrict (Iio B))) :
    ∃ k : ℂ, ∀ x ≤ a, F x = k * Complex.exp (r * (x : ℂ)) ∧ G x = r * F x := by
  obtain ⟨k, b, he⟩ := free_mode_exponentials isOpen_Iio (convex_Iio a).isPreconnected
    (x₀ := a - 1) (by simp) hr h h'
  have ht : ∀ᵐ x ∂volume.restrict (Iio B), x ∈ Iio a :=
    (ae_restrict_mem measurableSet_Iio).mono fun x hx => hx.trans_le haB
  have hz := incoming_eq_zero_left hr hγ (ht.mono fun x hx => (he x hx).1)
    (ht.mono fun x hx => (he x hx).2) hf hg
  have hh : EqOn F (fun x : ℝ => k * Complex.exp (r * (x : ℂ))) (Iio a) := by
    intro x hx
    simpa [hz] using (he x hx).1
  have hhG : EqOn G (fun x => r * F x) (Iio a) := by
    intro x hx
    simpa [hh hx, hz] using (he x hx).2
  refine ⟨k, fun x hx => ?_⟩
  have hxc : x ∈ closure (Iio a) := by rw [closure_Iio]; exact hx
  exact ⟨hh.closure hF (by fun_prop) hxc, hhG.closure hG (continuous_const.mul hF) hxc⟩

end BorisovGolovina

open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace OMA.StripSquareWell

def cut : ℝ := π / 4
def stitch (b : ℝ) (f g : ℝ → ℝ) (x : ℝ) : ℝ := if x ≤ b then f x else g x

private theorem stitch_deriv {b : ℝ} {f g df dg : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (df x) x) (hg : ∀ x, HasDerivAt g (dg x) x)
    (hv : f b = g b) (hd : df b = dg b) (x : ℝ) :
    HasDerivAt (stitch b f g) (stitch b df dg x) x := by
  obtain h | heq | h := lt_trichotomy x b
  · rw [stitch, if_pos h.le]
    apply (hf x).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with y hy
    simp [stitch, hy.le]
  · subst x
    have hl : HasDerivWithinAt (stitch b f g) (df b) (Iic b) b :=
      (hf b).hasDerivWithinAt.congr (fun y hy => if_pos hy) (if_pos le_rfl)
    have hr : HasDerivWithinAt (stitch b f g) (dg b) (Ici b) b := by
      apply (hg b).hasDerivWithinAt.congr
      · intro y hy
        change b ≤ y at hy
        rcases eq_or_lt_of_le hy with rfl | h
        · simpa [stitch] using hv
        · simp [stitch,not_le.mpr h]
      · simpa [stitch] using hv
    rw [← hd] at hr
    have hh := hl.union hr
    have hu : Iic b ∪ Ici b = univ := by ext y; simp
    simpa [hu, stitch] using hh
  · rw [stitch, if_neg (not_le.mpr h)]
    apply (hg x).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with y hy
    simp [stitch, not_le.mpr hy]

def leftTail (x : ℝ) := cos cut * exp (x + cut)
def rightTail (x : ℝ) := cos cut * exp (cut - x)
def profile := stitch (-cut) leftTail (stitch cut cos rightTail)
def slope := stitch (-cut) leftTail (stitch cut (fun x => -sin x) (fun x => -rightTail x))
def potential (x : ℝ) : ℝ := if |x| < cut then -2 else 0

theorem cut_pos : 0 < cut := by unfold cut; positivity
theorem sin_cut_eq_cos_cut : sin cut = cos cut := by
  rw [cut, sin_pi_div_four, cos_pi_div_four]

private theorem left_diff (x : ℝ) : HasDerivAt leftTail (leftTail x) x := by
  unfold leftTail
  simpa using (((hasDerivAt_id x).add_const cut).exp.const_mul (cos cut))
private theorem right_diff (x : ℝ) : HasDerivAt rightTail (-rightTail x) x := by
  unfold rightTail
  simpa using (((hasDerivAt_id x).const_sub cut).exp.const_mul (cos cut))

theorem profile_deriv (x : ℝ) : HasDerivAt profile (slope x) x := by
  have inner : ∀ y, HasDerivAt (stitch cut cos rightTail)
       (stitch cut (fun z => -sin z) (fun z => -rightTail z) y) y :=
    stitch_deriv Real.hasDerivAt_cos right_diff (by simp [rightTail])
      (by simp [rightTail,sin_cut_eq_cos_cut])
  exact stitch_deriv left_diff inner
    (by simp [leftTail,stitch,show -cut ≤ cut by linarith [cut_pos]])
    (by simp [leftTail,stitch,sin_cut_eq_cos_cut,show -cut ≤ cut by linarith [cut_pos]]) x

theorem profile_zero : profile 0 = 1 := by
  simp [profile,stitch,cut_pos.le,show ¬(0 ≤ -cut) by linarith [cut_pos]]

theorem profile_ode_off_seams (x : ℝ) (h₁ : x ≠ -cut) (h₂ : x ≠ cut) :
    HasDerivAt slope ((potential x + 1) * profile x) x := by
  rcases lt_or_gt_of_ne h₁ with h | h
  · have ha : ¬ |x| < cut := by rw [abs_of_neg (by linarith [cut_pos] : x < 0)]; linarith
    simp only [profile,stitch,if_pos h.le,potential,if_neg ha,zero_add,one_mul]
    apply (left_diff x).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with y hy
    simp [slope,stitch,hy.le]
  · rcases lt_or_gt_of_ne h₂ with h' | h'
    · have ha : |x| < cut := abs_lt.mpr ⟨h,h'⟩
      simp only [profile,stitch,if_neg (not_le.mpr h),if_pos h'.le,potential,if_pos ha]
      rw [show ((-2 : ℝ) + 1) * cos x = -cos x by ring]
      apply (Real.hasDerivAt_sin x).neg.congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds h, gt_mem_nhds h'] with y hy hy'
      simp [slope,stitch,not_le.mpr hy,hy'.le]
    · have ha : ¬ |x| < cut := by rw [abs_of_pos (lt_trans cut_pos h')]; linarith
      simp only [profile,stitch,if_neg (not_le.mpr h),if_neg (not_le.mpr h'),potential,if_neg ha,zero_add,one_mul]
      have hx := (right_diff x).neg
      simp only [neg_neg] at hx
      apply hx.congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds h,lt_mem_nhds h'] with y hy hy'
      simp [slope,stitch,not_le.mpr hy,not_le.mpr hy']

theorem profile_memLp : MemLp profile 2 (volume : Measure ℝ) := by
  have hc : Continuous profile := continuous_iff_continuousAt.mpr
    (fun x => (profile_deriv x).continuousAt)
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
  let C : ℝ := (cos cut)^2 * exp (2*cut)
  have hl : IntegrableOn (fun x => (profile x)^2) (Iic (-cut)) := by
    apply IntegrableOn.congr_fun ((integrableOn_exp_mul_Iic (a:=2) (by norm_num) (-cut)).const_mul C) _ measurableSet_Iic
    intro x hx
    change x ≤ -cut at hx
    simp only [profile,stitch,if_pos hx,leftTail,C,mul_pow, sq (exp (x + cut))]
    rw [← exp_add, mul_assoc, ← exp_add]
    congr 2
    ring
  have hr : IntegrableOn (fun x => (profile x)^2) (Ioi cut) := by
    apply IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (a:=(-2)) (by norm_num) cut).const_mul C) _ measurableSet_Ioi
    intro x hx
    change cut < x at hx
    have hy : -cut < x := by linarith [cut_pos]
    simp only [profile,stitch,if_neg (not_le.mpr hy),if_neg (not_le.mpr hx),rightTail,C,mul_pow,sq (exp (cut - x))]
    rw [← exp_add, mul_assoc, ← exp_add]
    congr 2
    ring
  have hm : IntegrableOn (fun x => (profile x)^2) (Icc (-cut) cut) :=
    (hc.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have h := (hl.union hm).union hr
  rwa [Iic_union_Icc_eq_Iic (show -cut ≤ cut by linarith [cut_pos]), Iic_union_Ioi,
       integrableOn_univ] at h

private theorem continuous_stitch {b : ℝ} {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (h : f b = g b) : Continuous (stitch b f g) := by
  apply hf.if _ hg
  intro x hx
  have he : x = b := frontier_Iic_subset b hx
  simpa [he] using h

theorem slope_continuous : Continuous slope := by
  apply continuous_stitch (continuous_iff_continuousAt.mpr (fun x => (left_diff x).continuousAt))
  · apply continuous_stitch (continuous_sin.neg)
      ((continuous_iff_continuousAt.mpr (fun x => (right_diff x).continuousAt)).neg)
    simp [rightTail,sin_cut_eq_cos_cut]
  · simp [leftTail,stitch,sin_cut_eq_cos_cut,show -cut ≤ cut by linarith [cut_pos]]

/-- Distributional Schrödinger equation, tested against compactly supported
smooth scalar functions whose value and first derivative vanish at ±L. -/
theorem weak_equation (L : ℝ) (hL : cut < L) {f df ddf : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (df x) x) (hdf : ∀ x, HasDerivAt df (ddf x) x)
    (hddf : Continuous ddf) (hfL : f (-L) = 0) (hfR : f L = 0)
    (hdL : df (-L) = 0) (hdR : df L = 0) :
    (∫ x in (-L)..L, (potential x + 1) * profile x * f x - profile x * ddf x) = 0 := by
  let w := fun x => slope x * f x - profile x * df x
  let density := fun x => (potential x + 1) * profile x * f x - profile x * ddf x
  have hc : Continuous profile := continuous_iff_continuousAt.mpr fun x => (profile_deriv x).continuousAt
  have hc₁ : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hc₂ : Continuous df := continuous_iff_continuousAt.mpr fun x => (hdf x).continuousAt
  have hw : Continuous w := (slope_continuous.mul hc₁).sub (hc.mul hc₂)
  have hi (a b : ℝ) : IntervalIntegrable density volume a b := by
    rw [intervalIntegrable_iff]
    let s : Set ℝ := {x | |x| < cut}
    have hs : MeasurableSet s := isOpen_lt continuous_abs continuous_const |>.measurableSet
    have hi1 : Continuous (fun x => ((-2 : ℝ) + 1) * profile x * f x - profile x * ddf x) :=
      ((continuous_const.mul hc).mul hc₁).sub (hc.mul hddf)
    have hi2 : Continuous (fun x => ((0 : ℝ) + 1) * profile x * f x - profile x * ddf x) :=
      ((continuous_const.mul hc).mul hc₁).sub (hc.mul hddf)
    have h₁ := (intervalIntegrable_iff.mp (hi1.intervalIntegrable a b (μ:=volume)))
    have h₂ := (intervalIntegrable_iff.mp (hi2.intervalIntegrable a b (μ:=volume)))
    apply (Integrable.piecewise hs (Integrable.integrableOn h₁) (Integrable.integrableOn h₂)).congr
    filter_upwards with x
    by_cases hx : |x| < cut <;> simp [density,Set.piecewise,s,potential,hx]
  have part (a b : ℝ) (hab : a ≤ b)
      (h : ∀ x ∈ Ioo a b, x ≠ -cut ∧ x ≠ cut) :
      ∫ x in a..b, density x = w b - w a := by
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hw.continuousOn _ (hi _ _)
    intro x hx
    have hstep := (((profile_ode_off_seams x (h x hx).1 (h x hx).2).mul (hf x)).sub
      ((profile_deriv x).mul (hdf x))).hasDerivWithinAt (s:=Ioi x)
    convert hstep using 1 <;> first | rfl | (dsimp [density]; ring)
  have hleft := part (-L) (-cut) (by linarith) (by
    intro x hx; exact ⟨hx.2.ne,ne_of_lt (lt_trans hx.2 (by linarith [cut_pos]))⟩)
  have hmid := part (-cut) cut (by linarith [cut_pos]) (by intro x hx; exact ⟨hx.1.ne',hx.2.ne⟩)
  have hright := part cut L hL.le (by
    intro x hx; exact ⟨ne_of_gt (lt_trans (by linarith [cut_pos]) hx.1),hx.1.ne'⟩)
  change (∫ x in (-L)..L, density x) = 0
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-L) cut) (hi cut L),
      ← intervalIntegral.integral_add_adjacent_intervals (hi (-L) (-cut)) (hi (-cut) cut),
      hleft,hmid,hright]
  simp [w,hfL,hfR,hdL,hdR]

end OMA.StripSquareWell

namespace BorisovGolovina

open Set Filter MeasureTheory Topology
open scoped Real ContDiff

private def raySubstrip (S : Set ℝ) : Set (Point 2) :=
  stripSection.cylinder ∩ (fun p : Point 2 => p 0) ⁻¹' S

/-- The scalar strip form of the radiation remainder, with exact weak first jets.
The wave term is allowed to have arbitrary amplitude and origin. -/
def StripRadiatesOn (u : DirichletJet stripSection.cylinder)
    (S : Set ℝ) (γ : ℝ) (r : ℂ) : Prop :=
  ∃ c : ℂ, ∃ w : DirichletJet stripSection.cylinder,
    MemLp (fun p => Complex.exp ((γ : ℂ) * (p 0 : ℂ)) * w.value p)
      2 (volume.restrict (raySubstrip S)) ∧
    MemLp (fun p => Complex.exp ((γ : ℂ) * (p 0 : ℂ)) * w.first 0 p)
      2 (volume.restrict (raySubstrip S)) ∧
    (∀ᵐ p ∂volume.restrict (raySubstrip S),
      u.value p = w.value p + (c * Complex.exp (r * (p 0 : ℂ))) * (Real.sin (p 1) : ℂ)) ∧
    (∀ᵐ p ∂volume.restrict (raySubstrip S),
      u.first 0 p = w.first 0 p + (r * (c * Complex.exp (r * (p 0 : ℂ)))) *
        (Real.sin (p 1) : ℂ))

set_option maxHeartbeats 1000000 in
private theorem modeCoeff_radiation {u : DirichletJet stripSection.cylinder} {γ : ℝ}
    {r : ℂ} {S : Set ℝ} (hS : MeasurableSet S) (hRad : StripRadiatesOn u S γ r)
    (n : ℤ) {F G : ℝ → ℂ} (hf : modeCoeff n u.value =ᵐ[volume] F)
    (hg : modeCoeff n (u.first 0) =ᵐ[volume] G) :
    ∃ c : ℂ, (n.natAbs ≠ 1 → c = 0) ∧
      MemLp (fun x : ℝ => Complex.exp ((γ : ℂ) * (x : ℂ)) *
        (F x - c * Complex.exp (r * (x : ℂ)))) 2 (volume.restrict S) ∧
      MemLp (fun x : ℝ => Complex.exp ((γ : ℂ) * (x : ℂ)) *
        (G x - r * (c * Complex.exp (r * (x : ℂ))))) 2 (volume.restrict S) := by
  obtain ⟨c, w, hW, hWx, h₀, h₁⟩ := hRad
  let K : ℝ := if n = 1 then π / 2 else if n = -1 then -(π / 2) else 0
  refine ⟨c * (K : ℂ), ?_, ?_, ?_⟩
  · intro hn
    have h1 : n ≠ 1 := fun h => hn (by simp [h])
    have h2 : n ≠ -1 := fun h => hn (by simp [h])
    simp [K, h1, h2]
  · have hh := modeCoeff_weighted_remainder hS n (f := u.value) (w := w.value)
      (e := fun x => Complex.exp ((γ : ℂ) * (x : ℂ)))
      (a := fun x => c * Complex.exp (r * (x : ℂ))) hW h₀
    refine MemLp.ae_eq ?_ hh
    filter_upwards [ae_mono Measure.restrict_le_self hf] with x hx
    change Complex.exp ((γ : ℂ) * (x : ℂ)) *
      (modeCoeff n u.value x - (c * Complex.exp (r * (x : ℂ))) * (K : ℂ)) =
      Complex.exp ((γ : ℂ) * (x : ℂ)) * (F x - (c * (K : ℂ)) * Complex.exp (r * (x : ℂ)))
    rw [hx]
    ring
  · have hh := modeCoeff_weighted_remainder hS n (f := u.first 0) (w := w.first 0)
      (e := fun x => Complex.exp ((γ : ℂ) * (x : ℂ)))
      (a := fun x => r * (c * Complex.exp (r * (x : ℂ)))) hWx h₁
    refine MemLp.ae_eq ?_ hh
    filter_upwards [ae_mono Measure.restrict_le_self hg] with x hx
    change Complex.exp ((γ : ℂ) * (x : ℂ)) *
      (modeCoeff n (u.first 0) x - (r * (c * Complex.exp (r * (x : ℂ)))) * (K : ℂ)) =
      Complex.exp ((γ : ℂ) * (x : ℂ)) * (G x - r * ((c * (K : ℂ)) * Complex.exp (r * (x : ℂ))))
    rw [hx]
    ring

private theorem squareWell_near_three :
    ∀ᶠ z : ℂ in 𝓝[≠] (3 : ℂ), 5 / 2 < z.re ∧ z.re < 7 / 2 ∧ |(openMomentum z).im| < 1 / 4 := by
  apply Filter.Eventually.filter_mono (nhdsWithin_le_nhds : 𝓝[≠] (3 : ℂ) ≤ 𝓝 (3 : ℂ))
  have hlo := continuousAt_const.eventually_lt Complex.continuous_re.continuousAt
    (by norm_num : (5 / 2 : ℝ) < (3 : ℂ).re)
  have hhi := Complex.continuous_re.continuousAt.eventually_lt continuousAt_const
    (by norm_num : (3 : ℂ).re < (7 / 2 : ℝ))
  exact hlo.and (hhi.and momentum_window)

theorem strip_squareWell_nonresonant_off_three :
    ∀ᶠ z : ℂ in 𝓝[≠] (3 : ℂ), ∀ u : DirichletJet stripSection.cylinder,
      LocallyL2On stripSection.cylinder
        (fun p => ((OMA.StripSquareWell.potential (p 0) : ℂ) - z) * u.value p) →
      SolvesWeakly (scalarStripCoefficients OMA.StripSquareWell.potential) u z →
      ∀ BLeft BRight : ℝ, BLeft ≤ -(π / 4) → π / 4 ≤ BRight →
        StripRadiatesOn u (Iio BLeft) (-(1 / 4)) (-(Complex.I * openMomentum z)) →
        StripRadiatesOn u (Ioi BRight) (1 / 4) (Complex.I * openMomentum z) →
        u.value =ᵐ[volume.restrict stripSection.cylinder] 0 := by
  filter_upwards [no_nonzero_squareWell_mode, squareWell_near_three] with z hMode hz
  intro u hq h BLeft BRight hBL hBR hL hR
  apply ae_eq_zero_of_all_modeCoeff u.locallyL2
  intro n
  by_cases hn : n = 0
  · subst n
    exact Eventually.of_forall fun x => by simp [modeCoeff]
  obtain ⟨F, G, hF, hG, hFc, hGc, hD, hD'⟩ := scalar_mode_regular n u hq h
  let a : ℝ := π / 4
  let r := exteriorRoot n z
  let V := OMA.StripSquareWell.potential
  obtain ⟨cL, hcL, hFL, hGL⟩ := modeCoeff_radiation measurableSet_Iio hL n hF hG
  obtain ⟨cR, hcR, hFR, hGR⟩ := modeCoeff_radiation measurableSet_Ioi hR n hF hG
  have ha : 0 < a := by dsimp [a]; positivity
  have hRad : r.re ≤ 1 / 4 := by
    by_cases h1 : n.natAbs = 1
    · exact (abs_lt.mp (exteriorRoot_open h1 hz.2.2)).2.le
    · linarith [modeRoot_closed hn h1 hz.2.1]
  have hRadL : -(1 / 4 : ℝ) ≤ (-r).re := by
    rw [Complex.neg_re]
    linarith
  have hr : r ≠ 0 := by
    by_cases h1 : n.natAbs = 1
    · intro h0
      have hh := exteriorRoot_sq n z
      change r ^ 2 = _ at hh
      have hs : (n : ℝ)^2 = 1 := by
        have hCases : n = 1 ∨ n = -1 := by omega
        rcases hCases with hh | hh <;> simp [hh]
      rw [h0, zero_pow (by decide), ← Complex.ofReal_pow, hs, Complex.ofReal_one] at hh
      have hhR := congrArg Complex.re hh
      simp at hhR
      linarith [hz.1]
    · intro h0
      have hh := modeRoot_closed hn h1 hz.2.1
      change r.re < -(1 / 4) at hh
      rw [h0, Complex.zero_re] at hh
      linarith
  have hconvert {x : ℝ} {v : ℝ} (hv : ∀ᶠ t in 𝓝 x, V t = v) :
      HasDerivAt G ((((n : ℝ)^2 : ℂ) + v - z) * F x) x := by
    have hc : ContinuousAt (fun t : ℝ => (((n : ℝ)^2 : ℂ) + V t - z)) x := by
      apply continuousAt_const.congr
      filter_upwards [hv] with t ht
      change ((n : ℝ)^2 : ℂ) + v - z = ((n : ℝ)^2 : ℂ) + V t - z
      rw [ht]
    have hVx := hv.self_of_nhds
    have hh := hD' x hc
    change HasDerivAt G ((((n : ℝ)^2 : ℂ) + V x - z) * F x) x at hh
    rwa [hVx] at hh
  have hLeftDeriv (x : ℝ) (hx : x < -a) : HasDerivAt G ((-r)^2 * F x) x := by
    rw [neg_sq, exteriorRoot_sq]
    have hh := hconvert (v := 0) (x := x) (by
      filter_upwards [Iio_mem_nhds hx] with t ht
      change t < -a at ht
      change (if |t| < a then (-2 : ℝ) else 0) = 0
      exact if_neg (by intro hi; linarith [(abs_lt.mp hi).1]))
    simpa using hh
  have hRightDeriv (x : ℝ) (hx : a < x) : HasDerivAt G (r^2 * F x) x := by
    rw [exteriorRoot_sq]
    have hh := hconvert (v := 0) (x := x) (by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      change a < t at ht
      change (if |t| < a then (-2 : ℝ) else 0) = 0
      exact if_neg (by intro hi; linarith [(abs_lt.mp hi).2]))
    simpa using hh
  have hInnerDeriv (x : ℝ) (hx : x ∈ Ioo (-a) a) :
      HasDerivAt G ((((n : ℝ)^2 : ℂ) - 2 - z) * F x) x := by
    have hh := hconvert (v := -2) (x := x) (by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
      change (if |t| < a then (-2 : ℝ) else 0) = -2
      exact if_pos (abs_lt.mpr ht))
    simpa [sub_eq_add_neg] using hh
  have hLeft : ∃ k : ℂ, ∀ x ≤ -(π / 4), F x = k * Complex.exp (-r * (x : ℂ)) ∧ G x = -r * F x := by
    refine left_robin_of_weighted_ray hBL (neg_ne_zero.mpr hr) hRadL hFc hGc
      (fun x _ => hD x) hLeftDeriv (c := cL) ?_ ?_
    all_goals
      first
      | by_cases h1 : n.natAbs = 1
        · have he : r = Complex.I * openMomentum z := if_pos h1
          simpa only [he] using hFL
        · simpa [hcL h1] using hFL
      | by_cases h1 : n.natAbs = 1
        · have he : r = Complex.I * openMomentum z := if_pos h1
          simpa only [he] using hGL
        · simpa [hcL h1] using hGL
  have hRight : ∃ k : ℂ, ∀ x ≥ π / 4, F x = k * Complex.exp (r * (x : ℂ)) ∧ G x = r * F x := by
    refine right_robin_of_weighted_ray hBR hr hRad hFc hGc (fun x _ => hD x) hRightDeriv
      (c := cR) ?_ ?_
    all_goals
      first
      | by_cases h1 : n.natAbs = 1
        · have he : r = Complex.I * openMomentum z := if_pos h1
          simpa only [he] using hFR
        · simpa [hcR h1] using hFR
      | by_cases h1 : n.natAbs = 1
        · have he : r = Complex.I * openMomentum z := if_pos h1
          simpa only [he] using hGR
        · simpa [hcR h1] using hGR
  simpa [hMode n hn F G hFc hGc hD hInnerDeriv hLeft hRight] using hF

end BorisovGolovina

namespace BorisovGolovina

/-- A global free channel with multiplier M can use only the exponentials whose
multiplier over a period actually equals M. -/
theorem free_floquet_exponentials {r M : ℂ} (hr : r ≠ 0) {T : ℝ} {F G : ℝ → ℂ}
    (hF : ∀ x, HasDerivAt F (G x) x)
    (hG : ∀ x, HasDerivAt G (r^2 * F x) x)
    (hFloquet : ∀ x, F (x + T) = M * F x) :
    ∃ a b : ℂ, (Complex.exp (r * (T : ℂ)) ≠ M → a = 0) ∧
      (Complex.exp (-r * (T : ℂ)) ≠ M → b = 0) ∧
      ∀ x, F x = a * Complex.exp (r * (x : ℂ)) + b * Complex.exp (-r * (x : ℂ)) := by
  obtain ⟨a, b, h⟩ := free_mode_exponentials isOpen_univ
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)).isPreconnected (x₀ := 0) (Set.mem_univ _) hr
    (fun x _ => hF x) (fun x _ => hG x)
  have h₁ (x : ℝ) : F x = a * Complex.exp (r * (x : ℂ)) + b * Complex.exp (-r * (x : ℂ)) :=
    (h x (Set.mem_univ _)).1
  have h₂ (x : ℝ) : G x = r * (a * Complex.exp (r * (x : ℂ)) - b * Complex.exp (-r * (x : ℂ))) :=
    (h x (Set.mem_univ _)).2
  have hFM (x : ℝ) : G (x + T) = M * G x := by
    have hS : HasDerivAt (fun t : ℝ => t + T) 1 x := (hasDerivAt_id x).add_const T
    have hL := (hF (x + T)).scomp x hS
    have hR := (hF x).const_mul M
    have hh : (F ∘ fun t : ℝ => t + T) = fun t => M * F t := funext hFloquet
    rw [hh] at hL
    simpa using hL.unique hR
  have h0 := hFloquet 0
  have h0' := hFM 0
  rw [zero_add, h₁ T, h₁ 0] at h0
  rw [zero_add, h₂ T, h₂ 0] at h0'
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h0 h0'
  have h0'' : a * Complex.exp (r * (T : ℂ)) - b * Complex.exp (-r * (T : ℂ)) =
      M * (a - b) := by
    apply (mul_right_inj' hr).mp
    calc
      _ = M * (r * (a - b)) := h0'
      _ = _ := by ring
  refine ⟨a, b, fun ha => ?_, fun hb => ?_, h₁⟩
  · have hA : a * (Complex.exp (r * (T : ℂ)) - M) = 0 := by
      linear_combination (h0 + h0'') / 2
    exact (mul_eq_zero.mp hA).resolve_right (sub_ne_zero.mpr ha)
  · have hB : b * (Complex.exp (-r * (T : ℂ)) - M) = 0 := by
      linear_combination (h0 - h0'') / 2
    exact (mul_eq_zero.mp hB).resolve_right (sub_ne_zero.mpr hb)

end BorisovGolovina

namespace BorisovGolovina

open MeasureTheory Set Filter

private theorem modeCoeff_floquet {f : Point 2 → ℂ} {T : ℝ} {M : ℂ}
    (h : ∀ᵐ p ∂volume.restrict stripSection.cylinder, f (along T p) = M * f p)
    (n : ℤ) {F : ℝ → ℂ} (hF : Continuous F) (hf : modeCoeff n f =ᵐ[volume] F) :
    ∀ x, F (x + T) = M * F x := by
  have hP := strip_ae_pullback h
  have hShift := (measurePreserving_add_right (volume : Measure ℝ) T).quasiMeasurePreserving.ae hf
  have hEq : (fun x : ℝ => F (x + T)) =ᵐ[volume] fun x => M * F x := by
    filter_upwards [hf, hShift, hP] with x hx hxt hEq
    change modeCoeff n f (x + T) = F (x + T) at hxt
    rw [← hxt, ← hx]
    unfold modeCoeff
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hEq] with y hy
    have ht : along T (![x, y] : Point 2) = ![x + T, y] := by
      ext i
      fin_cases i <;> rfl
    rw [ht] at hy
    rw [hy, Complex.real_smul, Complex.real_smul]
    ring
  exact congrFun ((Continuous.ae_eq_iff_eq volume
    (hF.comp (continuous_id.add continuous_const)) (continuous_const.mul hF)).mp hEq)

/-- Each nonzero transverse channel of a free Floquet mode has only the exponentials
with the same multiplier as the full solution. -/
theorem free_strip_floquet_mode {u : DirichletJet stripSection.cylinder} {z : ℂ}
    {T : ℝ} {M : ℂ} (h : SolvesWeakly (scalarStripCoefficients (fun _ => 0)) u z)
    (hT : ∀ᵐ p ∂volume.restrict stripSection.cylinder, u.value (along T p) = M * u.value p)
    (n : ℤ) {r : ℂ} (hr : r ≠ 0) (hsq : r ^ 2 = ((n : ℝ)^2 : ℂ) - z) :
    ∃ a b : ℂ, (Complex.exp (r * (T : ℂ)) ≠ M → a = 0) ∧
      (Complex.exp (-r * (T : ℂ)) ≠ M → b = 0) ∧
      modeCoeff n u.value =ᵐ[volume]
        fun x => a * Complex.exp (r * (x : ℂ)) + b * Complex.exp (-r * (x : ℂ)) := by
  have hq : LocallyL2On stripSection.cylinder (fun p => (((0 : ℝ) : ℂ) - z) * u.value p) :=
    fun K hK => (u.locallyL2 K hK).const_mul (0 - z)
  obtain ⟨F, G, hF, _, hC, _, hF', hG'⟩ := scalar_mode_regular n u hq h
  have hFx := modeCoeff_floquet hT n hC hF
  have hGx (x : ℝ) : HasDerivAt G (r^2 * F x) x := by
    rw [hsq]
    simpa using hG' x (continuousAt_const)
  obtain ⟨a, b, ha, hb, hab⟩ := free_floquet_exponentials hr hF' hGx hFx
  exact ⟨a, b, ha, hb, hF.trans (Eventually.of_forall hab)⟩

end BorisovGolovina

namespace BorisovGolovina

open Set Filter MeasureTheory

private theorem modeCoeff_neg (n : ℤ) (f : Point 2 → ℂ) (x : ℝ) :
    modeCoeff (-n) f x = -modeCoeff n f x := by
  unfold modeCoeff
  simp only [Int.cast_neg, neg_mul, Real.sin_neg, neg_smul, integral_neg]

private theorem modeCoeff_sub_wave_ae (n : ℤ) {f : Point 2 → ℂ}
    (hf : LocallyL2On stripSection.cylinder f) (A : ℝ → ℂ) :
    modeCoeff n (fun p => f p - A (p 0) * (Real.sin (p 1) : ℂ)) =ᵐ[volume]
      fun x => modeCoeff n f x -
        A x * (if n = 1 then (Real.pi / 2 : ℝ) else if n = -1 then -(Real.pi / 2) else 0 : ℝ) := by
  filter_upwards [modeCoeff_L2_slices_ae hf] with x hx
  let ν := volume.restrict (Ioo (0 : ℝ) Real.pi)
  let a (y : ℝ) := Real.sin ((n : ℝ) * y) • f ![x, y]
  let b (y : ℝ) := Real.sin ((n : ℝ) * y) • (A x * (Real.sin y : ℂ))
  have ha : Integrable a ν :=
    (hx.integrable (by norm_num)).bdd_smul 1
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun y => by simpa using Real.abs_sin_le_one ((n : ℝ) * y))
  have hb : Integrable b ν := by
    apply (ContinuousOn.integrableOn_compact (f := b) isCompact_Icc ?_).mono_set Ioo_subset_Icc_self
    unfold b
    fun_prop
  have hB : (∫ y, b y ∂ν) =
      A x * (if n = 1 then (Real.pi / 2 : ℝ) else if n = -1 then -(Real.pi / 2) else 0 : ℝ) := by
    have he := modeCoeff_separated_sine n A x
    simpa only [modeCoeff, b, Matrix.cons_val_zero, Matrix.cons_val_one] using he
  unfold modeCoeff
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_sub]
  rw [← hB]
  exact integral_sub ha hb

private theorem multiplier_eq_imp_re {r τ : ℂ} {T : ℝ} (hT : 0 < T)
    (h : Complex.exp (r * (T : ℂ)) = Complex.exp (Complex.I * τ * (T : ℂ))) :
    r.re = -τ.im := by
  have hExp := congrArg norm h
  simp only [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, mul_zero,
    sub_zero] at hExp
  exact (mul_left_inj' hT.ne').mp (Real.exp_injective hExp)

/-- Exhaustion of free strip Bloch solutions whose momentum lies in the outlet strip. -/
theorem free_strip_floquet_exhaustive {u : DirichletJet stripSection.cylinder} {z τ : ℂ}
    {T : ℝ} (hT : 0 < T) (hzL : 5 / 2 < z.re) (hzR : z.re < 7 / 2)
    (hτL : -(1 / 4 : ℝ) < τ.im) (hτR : τ.im < 1 / 4)
    (h : SolvesWeakly (scalarStripCoefficients (fun _ => 0)) u z)
    (hShift : ∀ᵐ p ∂volume.restrict stripSection.cylinder,
      u.value (along T p) = Complex.exp (Complex.I * τ * (T : ℂ)) * u.value p) :
    ∃ a b : ℂ,
      (Complex.exp (Complex.I * openMomentum z * (T : ℂ)) ≠
         Complex.exp (Complex.I * τ * (T : ℂ)) → a = 0) ∧
      (Complex.exp (Complex.I * (-openMomentum z) * (T : ℂ)) ≠
         Complex.exp (Complex.I * τ * (T : ℂ)) → b = 0) ∧
      ∀ᵐ p ∂volume.restrict stripSection.cylinder,
        u.value p =
          (a * Complex.exp (Complex.I * openMomentum z * (p 0 : ℂ)) +
          b * Complex.exp (Complex.I * (-openMomentum z) * (p 0 : ℂ))) *
            (Real.sin (p 1) : ℂ) := by
  let r := Complex.I * openMomentum z
  have hr : r ≠ 0 := by
    intro h0
    have he : r ^ 2 = 1 - z := by
      simpa [r, exteriorRoot] using exteriorRoot_sq 1 z
    rw [h0, zero_pow (by norm_num)] at he
    have hR := congrArg Complex.re he
    simp at hR
    linarith
  have hsq : r ^ 2 = (((1 : ℤ) : ℝ)^2 : ℂ) - z := by
    simpa [r, exteriorRoot] using exteriorRoot_sq 1 z
  obtain ⟨a, b, hA, hB, hOpen⟩ := free_strip_floquet_mode h hShift 1 hr hsq
  let K : ℂ := ((Real.pi / 2 : ℝ) : ℂ)
  have hK : K ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  let A (x : ℝ) := a / K * Complex.exp (r * (x : ℂ)) + b / K * Complex.exp (-r * (x : ℂ))
  have hNormalize (x : ℝ) : A x * K = a * Complex.exp (r * (x : ℂ)) +
      b * Complex.exp (-r * (x : ℂ)) := by
    unfold A
    field_simp
  have hClosed (n : ℤ) (h0 : n ≠ 0) (hn : n.natAbs ≠ 1) :
      modeCoeff n u.value =ᵐ[volume] 0 := by
    have hnR := modeRoot_closed h0 hn hzR
    have hn0 : exteriorRoot n z ≠ 0 := by
      intro he
      rw [he, Complex.zero_re] at hnR
      linarith
    obtain ⟨q, s, hq, hs, hRep⟩ := free_strip_floquet_mode h hShift n hn0 (exteriorRoot_sq n z)
    have hq0 := hq (fun he => by linarith [multiplier_eq_imp_re hT he])
    have hs0 := hs (fun he => by
      have hh := multiplier_eq_imp_re hT he
      rw [Complex.neg_re] at hh
      linarith)
    filter_upwards [hRep] with x hx
    simp [hq0, hs0] at hx
    exact hx
  let w : Point 2 → ℂ := fun p => u.value p - A (p 0) * (Real.sin (p 1) : ℂ)
  have hw : LocallyL2On stripSection.cylinder w := by
    have hc : Continuous (fun p : Point 2 => A (p 0) * (Real.sin (p 1) : ℂ)) := by
      unfold A
      fun_prop
    intro D hD
    have hC := (memLp_two_iff_integrable_sq_norm (μ := volume.restrict D) hc.aestronglyMeasurable).2
      ((hc.norm.pow 2).continuousOn.integrableOn_compact hD)
    exact (u.locallyL2 D hD).sub (hC.mono_measure
      (Measure.restrict_mono inter_subset_right le_rfl))
  have hW : w =ᵐ[volume.restrict stripSection.cylinder] 0 := by
    apply ae_eq_zero_of_all_modeCoeff hw
    intro n
    have he := modeCoeff_sub_wave_ae n u.locallyL2 A
    by_cases h₀ : n = 0
    · subst n
      exact Eventually.of_forall fun x => by simp [modeCoeff]
    by_cases h₁ : n = 1
    · subst n
      filter_upwards [he, hOpen] with x hx hxp
      change modeCoeff 1 w x = 0
      change modeCoeff 1 w x = modeCoeff 1 u.value x - A x * K at hx
      rw [hx, hxp, hNormalize, sub_self]
    by_cases h₂ : n = -1
    · subst n
      have hh : modeCoeff 1 w =ᵐ[volume] 0 := by
        filter_upwards [modeCoeff_sub_wave_ae 1 u.locallyL2 A, hOpen] with x hx hxp
        change modeCoeff 1 w x = 0
        change modeCoeff 1 w x = modeCoeff 1 u.value x - A x * K at hx
        rw [hx, hxp, hNormalize, sub_self]
      filter_upwards [hh] with x hx
      simp [modeCoeff_neg, hx]
    have hn : n.natAbs ≠ 1 := by omega
    filter_upwards [hClosed n h₀ hn, he] with x hx hx'
    simpa [w, h₁, h₂, hx] using hx'
  have hrNeg : -r = Complex.I * (-openMomentum z) := by unfold r; ring
  refine ⟨a / K, b / K, fun h => by rw [hA h, zero_div], fun h => by
    rw [hB (by simpa only [hrNeg] using h), zero_div], ?_⟩
  filter_upwards [hW] with p hp
  change u.value p - A (p 0) * (Real.sin (p 1) : ℂ) = 0 at hp
  simpa only [A, hrNeg, r] using sub_eq_zero.mp hp

end BorisovGolovina

open MeasureTheory Real Complex Filter
open scoped Topology ContDiff
noncomputable section
namespace BorisovGolovina.WeylLine

def phase (k x : ℝ) : ℂ := Complex.exp ((k*x : ℝ) * Complex.I)

def packet (ψ : ℝ → ℝ) (a L k x : ℝ) : ℂ :=
  ((Real.sqrt L)⁻¹ : ℝ) * phase k x * (ψ ((x-a)/L) : ℝ)

def errorPacket (dψ ddψ : ℝ → ℝ) (a L k x : ℝ) : ℂ :=
  ((Real.sqrt L)⁻¹ : ℝ) * phase k x *
    (((-ddψ ((x-a)/L) / L^2 : ℝ) : ℂ) +
     ((-2*k*dψ ((x-a)/L) / L : ℝ) : ℂ) * Complex.I)

theorem translated_scale_integral (f : ℝ → ℝ) (a L : ℝ) (h : 0 < L) :
    (∫ x : ℝ, f ((x-a)/L)) = L * ∫ t : ℝ, f t := by
  calc
    _ = (∫ x : ℝ, f (x/L)) :=
      integral_sub_right_eq_self (f:=fun x : ℝ => f (x/L)) a
    _ = _ := by simpa [abs_of_pos h, smul_eq_mul] using Measure.integral_comp_div f L

private theorem norm_factor {L k x : ℝ} (hL : 0 < L) :
    ‖(((Real.sqrt L)⁻¹ : ℝ) : ℂ) * phase k x‖^2 = L⁻¹ := by
  rw [norm_mul,phase,Complex.norm_exp_ofReal_mul_I, mul_one,Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hL)), inv_pow,
    Real.sq_sqrt hL.le]

theorem packet_normSq {L : ℝ} (hL : 0 < L) (a k : ℝ) (ψ : ℝ → ℝ) :
    (∫ x : ℝ, ‖packet ψ a L k x‖^2) = ∫ x : ℝ, (ψ x)^2 := by
  have h (x : ℝ) : ‖packet ψ a L k x‖^2 = L⁻¹ * (ψ ((x-a)/L))^2 := by
    rw [packet, norm_mul,mul_pow,norm_factor hL,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  simp_rw [h]
  rw [integral_const_mul, translated_scale_integral (fun t => (ψ t)^2) a L hL]
  field_simp

private theorem sq_norm_pair (r i : ℝ) : ‖(r : ℂ) + (i : ℂ) * I‖^2 = r^2 + i^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]; simp [pow_two]

theorem error_normSq {L : ℝ} (hL : 0 < L) (a k : ℝ) (dψ ddψ : ℝ → ℝ)
    (h₁ : Integrable (fun x : ℝ => (dψ x)^2))
    (h₂ : Integrable (fun x : ℝ => (ddψ x)^2)) :
    (∫ x : ℝ, ‖errorPacket dψ ddψ a L k x‖^2) =
      L⁻¹^4 * (∫ x : ℝ, (ddψ x)^2) + (2*k)^2 * L⁻¹^2 * (∫ x : ℝ, (dψ x)^2) := by
  let f := fun t => L⁻¹^4 * (ddψ t)^2 + ((2*k)^2 * L⁻¹^2) * (dψ t)^2
  have h (x : ℝ) : ‖errorPacket dψ ddψ a L k x‖^2 = L⁻¹ * f ((x-a)/L) := by
    rw [errorPacket,norm_mul,mul_pow,norm_factor hL,sq_norm_pair]
    dsimp [f]; ring
  simp_rw [h]
  rw [integral_const_mul, translated_scale_integral f a L hL]
  rw [← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]
  unfold f
  rw [integral_add (h₂.const_mul _) (h₁.const_mul _),integral_const_mul,integral_const_mul]

private theorem phase_deriv (x k : ℝ) :
    HasDerivAt (phase k) (phase k x * ((k : ℂ)*I)) x := by
  have h := (((hasDerivAt_id x).const_mul k).ofReal_comp.mul_const I).cexp
  unfold phase
  simpa using h

theorem packet_deriv (a L k : ℝ) {ψ dψ : ℝ → ℝ} (h : ∀ t, HasDerivAt ψ (dψ t) t)
    (x : ℝ) : HasDerivAt (packet ψ a L k)
    (((k : ℂ)*I) * packet ψ a L k x + (L : ℂ)⁻¹ * packet dψ a L k x) x := by
  have hu := ((h ((x-a)/L)).comp x (((hasDerivAt_id x).sub_const a).div_const L)).ofReal_comp
  have hd := ((phase_deriv x k).const_mul (((Real.sqrt L)⁻¹ : ℝ) : ℂ)).mul hu
  convert hd using 1 <;> first | rfl | (simp [packet,div_eq_mul_inv]; ring)

theorem packet_second (a L k : ℝ) {ψ dψ ddψ : ℝ → ℝ}
    (h : ∀ t, HasDerivAt ψ (dψ t) t) (hd : ∀ t, HasDerivAt dψ (ddψ t) t)
    (x : ℝ) : HasDerivAt
    (fun z => ((k : ℂ)*I) * packet ψ a L k z + (L : ℂ)⁻¹ * packet dψ a L k z)
    (-((k : ℂ)^2)*packet ψ a L k x - errorPacket dψ ddψ a L k x) x := by
  have hx := ((packet_deriv a L k h x).const_mul ((k : ℂ)*I)).add
      ((packet_deriv a L k hd x).const_mul ((L : ℂ)⁻¹))
  convert hx using 1 <;> first | rfl | skip
  simp [packet, errorPacket, div_eq_mul_inv]
  ring_nf
  simp [Complex.I_sq]
  ring

theorem error_normSq_tendsto (a : ℕ → ℝ) (k : ℝ) (dψ ddψ : ℝ → ℝ)
    (h₁ : Integrable (fun x : ℝ => (dψ x)^2)) (h₂ : Integrable (fun x : ℝ => (ddψ x)^2)) :
    Tendsto (fun n : ℕ => (∫ x : ℝ, ‖errorPacket dψ ddψ (a n) (n+1) k x‖^2)) atTop (nhds 0) := by
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have ht := ((hinv.pow 4).mul_const (∫ t : ℝ, (ddψ t)^2)).add
     (((hinv.pow 2).const_mul ((2*k)^2)).mul_const (∫ t : ℝ, (dψ t)^2))
  simp only [zero_pow (by decide : 4 ≠ 0), zero_pow (by decide : 2 ≠ 0), mul_zero,
    zero_mul, add_zero] at ht
  apply ht.congr
  intro n
  exact (error_normSq (by positivity : 0 < (n : ℝ)+1) (a n) k dψ ddψ h₁ h₂).symm

theorem inner_toLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℂ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    inner ℂ (hv.toLp v) (hu.toLp u) = ∫ x, u x * star (v x) ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hx hy
  rw [hx,hy]
  rfl

theorem weak_zero_of_disjoint {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : ℕ → α → ℂ) (h : ∀ n, MemLp (u n) 2 μ)
    (hunit : ∀ n, ∫ x, ‖u n x‖^2 ∂μ = 1)
    (hdis : ∀ m n, m ≠ n → ∀ x, u m x = 0 ∨ u n x = 0)
    {v : α → ℂ} (hv : MemLp v 2 μ) :
    Tendsto (fun n => ∫ x, u n x * star (v x) ∂μ) atTop (nhds 0) := by
  let U := fun n => (h n).toLp (u n)
  have ho : Orthonormal ℂ U := orthonormal_iff_ite.mpr (by
    intro n m
    change inner ℂ ((h n).toLp _) ((h m).toLp _) = _
    rw [inner_toLp]
    split_ifs with he
    · subst m
      calc
        _ = ∫ x, ((‖u n x‖^2 : ℝ) : ℂ) ∂μ := by
          apply integral_congr_ae
          filter_upwards with x
          rw [Complex.sq_norm]
          exact Complex.mul_conj _
        _ = 1 := by rw [integral_complex_ofReal, hunit]; norm_num
    · have hz (x : α) : u m x * star (u n x) = 0 := by
        rcases hdis n m he x with hm | hn <;> simp [*]
      calc
        _ = ∫ _ : α, (0 : ℂ) ∂μ := integral_congr_ae (Filter.Eventually.of_forall hz)
        _ = 0 := by simp)
  have ht := (ho.inner_products_summable (hv.toLp v)).tendsto_atTop_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hs := (Real.continuous_sqrt.tendsto 0).comp ht
  have heq (n : ℕ) : (∫ x, u n x * star (v x) ∂μ) =
      inner ℂ (hv.toLp v) (U n) := (inner_toLp (h n) hv).symm
  simp_rw [heq]
  simpa [Function.comp_def,Real.sqrt_sq_eq_abs,abs_norm,norm_inner_symm] using hs

private def baseBump : ContDiffBump (1/2 : ℝ) := ⟨1/8,1/4,by norm_num,by norm_num⟩
private def mass : ℝ := ∫ x : ℝ, (baseBump x)^2

private theorem integ_sq_of_compact {f : ℝ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    Integrable (fun x => (f x)^2) := by
  apply (hf.pow 2).integrable_of_hasCompactSupport
  simpa only [pow_two] using (hs.mul_right (f':=f))

private theorem mass_pos : 0 < mass := by
  apply integral_pos_of_integrable_nonneg_nonzero (x:=1/2) (baseBump.continuous.pow 2)
    (integ_sq_of_compact baseBump.continuous baseBump.hasCompactSupport) (fun x => sq_nonneg _)
  have hb : baseBump (1/2 : ℝ) = 1 := baseBump.one_of_mem_closedBall (by
    simp [Metric.mem_closedBall,baseBump.rIn_pos.le])
  change (baseBump (1/2 : ℝ))^2 ≠ 0
  rw [hb]; norm_num

def cutoff (x : ℝ) : ℝ := (Real.sqrt mass)⁻¹ * baseBump x

theorem cutoff_smooth : ContDiff ℝ ∞ cutoff :=
  contDiff_const.mul baseBump.contDiff

theorem cutoff_compact : HasCompactSupport cutoff :=
  HasCompactSupport.mul_left (f := fun _ : ℝ => (Real.sqrt mass)⁻¹) baseBump.hasCompactSupport

theorem cutoff_unit : (∫ x : ℝ, (cutoff x)^2) = 1 := by
  simp only [cutoff,mul_pow,integral_const_mul,inv_pow,Real.sq_sqrt mass_pos.le]
  exact inv_mul_cancel₀ mass_pos.ne'

theorem cutoff_zero {x : ℝ} (hx : x ∉ Set.Icc (0:ℝ) 1) : cutoff x = 0 := by
  have hb : baseBump.rOut ≤ dist x (1/2:ℝ) := by
    change (1/4:ℝ) ≤ dist x (1/2:ℝ)
    rw [Real.dist_eq]
    simp only [Set.mem_Icc,not_and_or,not_le] at hx
    rcases hx with h | h
    · rw [abs_of_nonpos (by linarith : x - 1/2 ≤ 0)]; linarith
    · rw [abs_of_nonneg (by linarith : 0 ≤ x - 1/2)]; linarith
  simp [cutoff,baseBump.zero_of_le_dist hb]

def lengthAt (n : ℕ) : ℝ := n + 1
def startAt (n : ℕ) : ℝ := (n+1 : ℝ)^2

theorem packet_nonzero_interval {n : ℕ} {x k : ℝ} (h : packet cutoff (startAt n) (lengthAt n) k x ≠ 0) :
    startAt n ≤ x ∧ x ≤ startAt n + lengthAt n := by
  have hn : 0 < lengthAt n := by dsimp [lengthAt]; positivity
  have hx : (x-startAt n)/lengthAt n ∈ Set.Icc (0:ℝ) 1 := by
    by_contra hg
    exact h (by simp [packet,cutoff_zero hg])
  have hx₁ := (le_div_iff₀ hn).1 hx.1
  have hx₂ := (div_le_iff₀ hn).1 hx.2
  constructor <;> linarith

theorem packet_disjoint {n m : ℕ} (h : n ≠ m) (x k : ℝ) :
    packet cutoff (startAt n) (lengthAt n) k x = 0 ∨
    packet cutoff (startAt m) (lengthAt m) k x = 0 := by
  by_contra! hp
  obtain ⟨hn₁,hn₂⟩ := packet_nonzero_interval hp.1
  obtain ⟨hm₁,hm₂⟩ := packet_nonzero_interval hp.2
  have hsep {i j : ℕ} (hij : i < j) : startAt i+lengthAt i < startAt j := by
    have hh : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    have hp : 0 ≤ (j : ℝ) - (i+1) := by linarith
    unfold startAt lengthAt
    nlinarith [mul_nonneg hp (show 0 ≤ (j : ℝ) + i+3 by positivity)]
  rcases lt_or_gt_of_ne h with hnm | hmn
  · linarith [hsep hnm]
  · linarith [hsep hmn]

def strip : Set (Fin 2 → ℝ) := {x | x 1 ∈ Set.Ioo 0 Real.pi}
def transverse (y : ℝ) : ℝ := (Real.sqrt (Real.pi/2))⁻¹ * Real.sin y
def liftToStrip (u : ℝ → ℂ) (x : Fin 2 → ℝ) : ℂ := u (x 0) * (transverse (x 1) : ℝ)

theorem strip_integral (f g : ℝ → ℝ) :
    (∫ x in strip, f (x 0) * g (x 1)) = (∫ t : ℝ, f t) * ∫ y in Set.Ioo 0 Real.pi, g y := by
  let e : (Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.finTwoArrow
  let T : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioo 0 Real.pi
  have hh := (volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb
    e.measurableEmbedding (fun z => f z.1 * g z.2) T
  have hset : strip = e ⁻¹' T := by ext x; simp [T,e,strip,MeasurableEquiv.finTwoArrow]
  rw [hset]
  change (∫ x in e ⁻¹' T, f (e x).1 * g (e x).2) = _
  rw [hh]
  simpa [T,Measure.volume_eq_prod] using (setIntegral_prod_mul (μ:=volume) (ν:=volume) f g Set.univ (Set.Ioo 0 Real.pi))

theorem transverse_unit : (∫ y in Set.Ioo 0 Real.pi, (transverse y)^2) = 1 := by
  have hπ : 0 < Real.pi/2 := by positivity
  have h : (∫ y in Set.Ioo 0 Real.pi, Real.sin y ^ 2) = Real.pi/2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le,
      integral_sin_sq]
    simp
  simp only [transverse,mul_pow,integral_const_mul,inv_pow,Real.sq_sqrt hπ.le,h,
    inv_mul_cancel₀ hπ.ne']

theorem strip_normSq (u : ℝ → ℂ) :
    (∫ x in strip, ‖liftToStrip u x‖^2) = ∫ t : ℝ, ‖u t‖^2 := by
  simp only [liftToStrip,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [strip_integral (fun t => ‖u t‖^2) (fun y => (transverse y)^2),transverse_unit,mul_one]


theorem strip_memLp {u : ℝ → ℂ} {v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    (h : MemLp u 2 (volume : Measure ℝ)) :
    MemLp (fun x : Fin 2 → ℝ => u (x 0) * (v (x 1) : ℝ)) 2 (volume.restrict strip) := by
  have hc : Continuous (fun x : Fin 2 → ℝ => u (x 0) * (v (x 1) : ℝ)) :=
    (hu.comp (continuous_apply 0)).mul (Complex.continuous_ofReal.comp (hv.comp (continuous_apply 1)))
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2
  let e : (Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.finTwoArrow
  let T : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioo 0 Real.pi
  have h₁ := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 h
  have h₂ : IntegrableOn (fun y => (v y)^2) (Set.Ioo 0 Real.pi) :=
    ((hv.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
  have hp := h₁.mul_prod h₂
  have hT : IntegrableOn (fun z : ℝ × ℝ => ‖u z.1‖^2 * (v z.2)^2) T := by
    simpa only [T,IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ] using hp
  have hh := ((volume_preserving_finTwoArrow ℝ).integrableOn_comp_preimage
    (s:=T) (f:=fun z : ℝ × ℝ => ‖u z.1‖^2 * (v z.2)^2) e.measurableEmbedding).2 hT
  have hset : strip = e ⁻¹' T := by ext x; simp [T,e,strip,MeasurableEquiv.finTwoArrow]
  simp only [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [hset]
  exact hh

theorem strip_packet_unit (n : ℕ) (k : ℝ) :
    (∫ x in strip, ‖liftToStrip (packet cutoff (startAt n) (lengthAt n) k) x‖^2) = 1 := by
  rw [strip_normSq,packet_normSq (by dsimp [lengthAt]; positivity),cutoff_unit]

theorem strip_packet_weak (k : ℝ) (v : (Fin 2 → ℝ) → ℂ) (hv : MemLp v 2 (volume.restrict strip)) :
    Tendsto (fun n => ∫ x in strip, liftToStrip (packet cutoff (startAt n) (lengthAt n) k) x * star (v x))
      atTop (nhds 0) := by
  apply weak_zero_of_disjoint _ _ (fun n => strip_packet_unit n k) _ hv
  · intro n
    have hc : Continuous (liftToStrip (packet cutoff (startAt n) (lengthAt n) k)) := by
      unfold liftToStrip packet phase transverse
      have := cutoff_smooth.continuous
      fun_prop
    exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2
      (.of_integral_ne_zero (by rw [strip_packet_unit]; norm_num))
  · intro m n h x
    rcases packet_disjoint h (x 0) k with hh | hh
    · exact Or.inl (by simp [liftToStrip,hh])
    · exact Or.inr (by simp [liftToStrip,hh])

theorem strip_packet_error (k : ℝ) :
    Tendsto (fun n => ∫ x in strip, ‖liftToStrip
      (errorPacket (deriv cutoff) (deriv (deriv cutoff)) (startAt n) (lengthAt n) k) x‖^2)
      atTop (nhds 0) := by
  simp_rw [strip_normSq]
  apply error_normSq_tendsto
  · exact integ_sq_of_compact (cutoff_smooth.continuous_deriv (by simp)) cutoff_compact.deriv
  · exact integ_sq_of_compact ((contDiff_infty_iff_deriv.mp cutoff_smooth).2.continuous_deriv (by simp))
      cutoff_compact.deriv.deriv

end BorisovGolovina.WeylLine
namespace BorisovGolovina
open MeasureTheory Set Filter
open scoped ContDiff Topology

private theorem cont_partial {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Point d → E} (hu : ContDiff ℝ ∞ u) (j : Fin d) :
    Continuous (fun x => fderiv ℝ u x (Pi.single j 1)) :=
  (hu.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)

private theorem compact_real_test_mul {d : ℕ} {φ : Point d → ℝ} {u : Point d → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) (hu : Continuous u) :
    Integrable (fun x => (φ x : ℂ) * u x) := by
  apply ((Complex.continuous_ofReal.comp hφ).mul hu).integrable_of_hasCompactSupport
  exact (hs.comp_left (g:=Complex.ofReal) (by simp)).mul_right

theorem smooth_weakPartial {d : ℕ} (Ω : Set (Point d)) (j : Fin d) {u : Point d → ℂ}
    (hu : ContDiff ℝ ∞ u) :
    WeakPartial Ω j u (fun x => fderiv ℝ u x (Pi.single j 1)) := by
  intro φ hφ hs hΩ
  let b : Point d := Pi.single j 1
  have h₁ := compact_real_test_mul (cont_partial hφ j) (hs.fderiv_apply ℝ b) hu.continuous
  have h₂ := compact_real_test_mul hφ.continuous hs (cont_partial hu j)
  have h₃ := compact_real_test_mul hφ.continuous hs hu.continuous
  have ht := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (μ:=volume) (f:=φ) (g:=u) (v:=b)
    (by simpa only [Complex.real_smul] using h₁)
    (by simpa only [Complex.real_smul] using h₂)
    (by simpa only [Complex.real_smul] using h₃)
    (fun x _ => hφ.differentiable (by simp) x)
    (fun x _ => hu.differentiable (by simp) x)
  have hleft : (∫ x in Ω, (fderiv ℝ φ x b : ℂ) * u x) =
      ∫ x, (fderiv ℝ φ x b : ℂ) * u x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [fderiv_of_notMem_tsupport ℝ (fun h => hx (hΩ h))]
  have hright : (∫ x in Ω, (φ x : ℂ) * fderiv ℝ u x b) =
      ∫ x, (φ x : ℂ) * fderiv ℝ u x b :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hΩ h))]
  change (∫ x in Ω, (fderiv ℝ φ x b : ℂ) * u x) = -(∫ x in Ω, (φ x : ℂ) * fderiv ℝ u x b)
  rw [hleft,hright]
  simpa only [Complex.real_smul,neg_neg] using congrArg Neg.neg ht.symm

theorem localL2_continuous {d : ℕ} {u : Point d → ℂ} (hu : Continuous u) (Ω : Set (Point d)) :
    LocallyL2On Ω u := by
  intro K hK
  have h : MemLp u 2 (volume.restrict K) :=
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).2
      ((hu.norm.pow 2).continuousOn.integrableOn_compact hK)
  exact h.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)

noncomputable def coordinateD {d : ℕ} (j : Fin d) (u : Point d → ℂ) (x : Point d) : ℂ :=
  fderiv ℝ u x (Pi.single j 1)

theorem smooth_coordinateD {d : ℕ} {u : Point d → ℂ} (hu : ContDiff ℝ ∞ u) (j : Fin d) :
    ContDiff ℝ ∞ (coordinateD j u) := by
  exact (hu.contDiff_fderiv_apply (m:=∞) (by simp)).comp (contDiff_id.prodMk contDiff_const)

noncomputable def smoothDirichletJet {d : ℕ} {Ω : Set (Point d)} (u : Point d → ℂ)
    (hu : ContDiff ℝ ∞ u) (htrace : ZeroTrace Ω u) : DirichletJet Ω where
  value := u
  first j := coordinateD j u
  second j k := coordinateD j (coordinateD k u)
  locallyL2 := localL2_continuous hu.continuous Ω
  first_locallyL2 j := localL2_continuous (cont_partial hu j) Ω
  second_locallyL2 j k := localL2_continuous (cont_partial (smooth_coordinateD hu k) j) Ω
  is_first j := smooth_weakPartial Ω j hu
  is_second j k := smooth_weakPartial Ω j (smooth_coordinateD hu k)
  zero_trace := htrace

private theorem strip_iterated {f : Point 2 → ℂ} (hf : IntegrableOn f WeylLine.strip) :
    ((∫ p in WeylLine.strip, f p) = ∫ t : ℝ, ∫ y in Ioo 0 Real.pi, f ![t,y]) ∧
    ((∫ p in WeylLine.strip, f p) = ∫ y in Ioo 0 Real.pi, ∫ t : ℝ, f ![t,y]) := by
  let e := @MeasurableEquiv.finTwoArrow ℝ _
  let A : Set (ℝ × ℝ) := univ ×ˢ Ioo 0 Real.pi
  have hA : e ⁻¹' A = WeylLine.strip := by ext x; simp [A,e,WeylLine.strip,MeasurableEquiv.finTwoArrow]
  have hres := (volume_preserving_finTwoArrow ℝ).restrict_preimage_emb e.measurableEmbedding A
  rw [hA] at hres
  let h := f ∘ e.symm
  have hi : Integrable h (volume.restrict A) := ((hres.symm e).integrable_comp_emb e.symm.measurableEmbedding).2 hf
  have heq := ((hres.symm e).integral_comp e.symm.measurableEmbedding f).symm
  have hp : (volume : Measure (ℝ × ℝ)).restrict A =
      (volume : Measure ℝ).prod (volume.restrict (Ioo (0:ℝ) Real.pi)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  change (∫ p in WeylLine.strip, f p) = ∫ q, h q ∂volume.restrict A at heq
  rw [hp] at heq hi
  rw [heq]
  exact ⟨by simpa [h,e] using integral_prod h hi, by simpa [h,e] using integral_prod_symm h hi⟩

private theorem slice₀ (y : ℝ) :
    (fun t : ℝ => (![t,y] : Point 2)) = Function.update (![0,y] : Point 2) 0 := by
  funext t i
  fin_cases i <;> simp [Function.update]

private theorem slice₁ (t : ℝ) :
    (fun y : ℝ => (![t,y] : Point 2)) = Function.update (![t,0] : Point 2) 1 := by
  funext y i
  fin_cases i <;> simp [Function.update]

private theorem strip_compact_derivative_zero {f : Point 2 → ℂ} (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) (h0 : ∀ t, f ![t,0] = 0) (hπ : ∀ t, f ![t,Real.pi] = 0)
    (j : Fin 2) : (∫ p in WeylLine.strip, coordinateD j f p) = 0 := by
  have hd := hf.differentiable (by simp)
  have hi : Integrable (coordinateD j f) := (cont_partial hf j).integrable_of_hasCompactSupport
    (hs.fderiv_apply ℝ (Pi.single j 1))
  have hiter := strip_iterated hi.integrableOn
  fin_cases j
  · rw [hiter.2]
    have hz (y : ℝ) : (∫ t : ℝ, coordinateD 0 f ![t,y]) = 0 := by
      let c : ℝ → Point 2 := fun t => ![t,y]
      have hclosed : Topology.IsClosedEmbedding c := by rw [show c = _ from slice₀ y]; exact isClosedEmbedding_update (![0,y] : Point 2) 0
      have hder (t : ℝ) : HasDerivAt c (Pi.single 0 1) t := by rw [show c = _ from slice₀ y]; exact hasDerivAt_update (![0,y] : Point 2) 0 t
      apply integral_eq_zero_of_hasDerivAt_of_integrable (f:=f ∘ c)
      · intro t
        exact (hd (c t)).hasFDerivAt.comp_hasDerivAt t (hder t)
      · exact ((cont_partial hf 0).comp hclosed.continuous).integrable_of_hasCompactSupport
          ((hs.fderiv_apply ℝ (Pi.single 0 1)).comp_isClosedEmbedding hclosed)
      · exact (hf.continuous.comp hclosed.continuous).integrable_of_hasCompactSupport
          (hs.comp_isClosedEmbedding hclosed)
    exact (integral_congr_ae (Filter.Eventually.of_forall hz)).trans (by simp)
  · rw [hiter.1]
    have hz (t : ℝ) : (∫ y in Ioo 0 Real.pi, coordinateD 1 f ![t,y]) = 0 := by
      let c : ℝ → Point 2 := fun y => ![t,y]
      have hclosed : Topology.IsClosedEmbedding c := by rw [show c = _ from slice₁ t]; exact isClosedEmbedding_update (![t,0] : Point 2) 1
      have hder (y : ℝ) : HasDerivAt c (Pi.single 1 1) y := by rw [show c = _ from slice₁ t]; exact hasDerivAt_update (![t,0] : Point 2) 1 y
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le]
      have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=f ∘ c)
        (f':=fun y => coordinateD 1 f (c y))
        (a:=0) (b:=Real.pi) (fun y _ => (hd (c y)).hasFDerivAt.comp_hasDerivAt y (hder y))
        (((cont_partial hf 1).comp hclosed.continuous).intervalIntegrable _ _)
      simpa [c,h0,hπ] using hh
    exact (integral_congr_ae (Filter.Eventually.of_forall hz)).trans (by simp)

theorem smooth_strip_zeroTrace {u : Point 2 → ℂ} (hu : ContDiff ℝ ∞ u)
    (h0 : ∀ t, u ![t,0] = 0) (hπ : ∀ t, u ![t,Real.pi] = 0) :
    ZeroTrace WeylLine.strip u := by
  let Ω := WeylLine.strip
  have hm : MeasurableSet Ω := measurableSet_Ioo.preimage (continuous_apply (1 : Fin 2)).measurable
  have hloc {v : Point 2 → ℂ} (hv : Continuous v) : LocallyL2On univ (Ω.indicator v) := by
    intro K hK
    exact ((localL2_continuous hv univ) K hK).indicator hm
  refine ⟨fun j => Ω.indicator (coordinateD j u), hloc hu.continuous,
    fun j => ⟨hloc (cont_partial hu j), ?_⟩⟩
  intro φ hφ hs _
  let f : Point 2 → ℂ := fun x => (φ x : ℂ) * u x
  have hcφ : ContDiff ℝ ∞ (fun x => (φ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ
  have hf : ContDiff ℝ ∞ f := hcφ.mul hu
  have hfs : HasCompactSupport f := (hs.comp_left (g:=Complex.ofReal) (by simp)).mul_right
  have h := strip_compact_derivative_zero hf hfs (fun t => by simp [f,h0]) (fun t => by simp [f,hπ]) j
  let b : Point 2 := Pi.single j 1
  have hprod (x : Point 2) : coordinateD j f x =
      ((fderiv ℝ φ x b : ℝ) : ℂ) * u x + (φ x : ℂ) * coordinateD j u x := by
    have hc := Complex.ofRealCLM.hasFDerivAt.comp x ((hφ.differentiable (by simp) x).hasFDerivAt)
    have hu' := (hu.differentiable (by simp) x).hasFDerivAt
    have hf' : HasFDerivAt f _ x := hc.mul hu'
    simp [coordinateD,hf'.fderiv,b,add_comm,mul_comm]
  simp_rw [hprod] at h
  have hL : IntegrableOn (fun p => ((fderiv ℝ φ p b : ℝ) : ℂ) * u p) WeylLine.strip :=
    (compact_real_test_mul (cont_partial hφ j) (hs.fderiv_apply ℝ b) hu.continuous).integrableOn
  have hR : IntegrableOn (fun p => (φ p : ℂ) * coordinateD j u p) WeylLine.strip :=
    (compact_real_test_mul hφ.continuous hs (cont_partial hu j)).integrableOn
  rw [integral_add hL hR] at h
  have heq (g v : Point 2 → ℂ) : (∫ x in univ, g x * Ω.indicator v x) = ∫ x in Ω, g x * v x := by
    rw [setIntegral_univ, ← integral_indicator hm]
    apply integral_congr_ae
    filter_upwards with p
    by_cases hp : p ∈ Ω <;> simp [hp]
  rw [heq,heq]
  exact eq_neg_of_add_eq_zero_left h

end BorisovGolovina
namespace BorisovGolovina
open MeasureTheory Set Filter
open scoped ContDiff Topology

private theorem local_test_product {d : ℕ} {Ω : Set (Point d)} {v : Point d → ℂ}
    (hv : LocallyL2On Ω v) {φ : Point d → ℂ} (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    IntegrableOn (fun p => φ p * v p) Ω := by
  apply hv.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hφ hs

theorem weak_complex_test {d : ℕ} {Ω : Set (Point d)} {u v : Point d → ℂ} {j : Fin d}
    (hu : LocallyL2On Ω u) (hv : LocallyL2On Ω v) (hw : WeakPartial Ω j u v)
    {φ : Point d → ℂ} (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (hsub : tsupport φ ⊆ Ω) :
    (∫ p in Ω, star (coordinateD j φ p) * u p + star (φ p) * v p) = 0 := by
  let b : Point d := Pi.single j 1
  let R := fun p => (φ p).re
  let J := fun p => (φ p).im
  have hR : ContDiff ℝ ∞ R := Complex.reCLM.contDiff.comp hφ
  have hJ : ContDiff ℝ ∞ J := Complex.imCLM.contDiff.comp hφ
  have htest (ψ : Point d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
      (ht : tsupport ψ ⊆ Ω) :
      IntegrableOn (fun p => ((fderiv ℝ ψ p b : ℝ) : ℂ) * u p + (ψ p : ℂ) * v p) Ω ∧
      (∫ p in Ω, ((fderiv ℝ ψ p b : ℝ) : ℂ) * u p + (ψ p : ℂ) * v p) = 0 := by
    have h1 := local_test_product hu (Complex.continuous_ofReal.comp (cont_partial hψ j))
      ((hc.fderiv_apply ℝ b).comp_left (g:=Complex.ofReal) (by simp))
    have h2 := local_test_product hv (Complex.continuous_ofReal.comp hψ.continuous)
      (hc.comp_left (g:=Complex.ofReal) (by simp))
    change IntegrableOn (fun p => ((fderiv ℝ ψ p b : ℝ) : ℂ) * u p) Ω at h1
    change IntegrableOn (fun p => (ψ p : ℂ) * v p) Ω at h2
    exact ⟨h1.add h2, by rw [integral_add h1 h2]; exact eq_neg_iff_add_eq_zero.mp (hw ψ hψ hc ht)⟩
  have r := htest R hR (hs.comp_left (g:=Complex.re) rfl) ((tsupport_comp_subset (g:=Complex.re) rfl φ).trans hsub)
  have i := htest J hJ (hs.comp_left (g:=Complex.im) rfl) ((tsupport_comp_subset (g:=Complex.im) rfl φ).trans hsub)
  let L := fun (ψ : Point d → ℝ) p => ((fderiv ℝ ψ p b : ℝ) : ℂ) * u p + (ψ p : ℂ) * v p
  have hr : IntegrableOn (L R) Ω := r.1
  have hi : IntegrableOn (L J) Ω := i.1
  have hstar (w : ℂ) : star w = (w.re : ℂ) - Complex.I * (w.im : ℂ) := by
    apply Complex.ext <;> simp
  have hprod (p : Point d) :
      star (coordinateD j φ p) * u p + star (φ p) * v p = L R p - Complex.I * L J p := by
    have hp := (hφ.differentiable (by simp) p).hasFDerivAt
    have h₁ : HasFDerivAt R _ p := Complex.reCLM.hasFDerivAt.comp p hp
    have h₂ : HasFDerivAt J _ p := Complex.imCLM.hasFDerivAt.comp p hp
    simp only [L,h₁.fderiv,h₂.fderiv,ContinuousLinearMap.comp_apply,Complex.reCLM_apply,Complex.imCLM_apply]
    rw [hstar,hstar]
    dsimp [coordinateD,R,J,b]; ring
  simp_rw [hprod]
  rw [integral_sub hr (hi.const_mul _),integral_const_mul]
  change (∫ p in Ω, L R p) - Complex.I * (∫ p in Ω, L J p) = 0
  rw [show (∫ p in Ω, L R p) = 0 from r.2, show (∫ p in Ω, L J p) = 0 from i.2]
  simp

theorem scalar_weakApplies_of_strong {Ω : Set (Point 2)} (V : ℝ → ℝ) (u : DirichletJet Ω)
    (w : Point 2 → ℂ) (hw : ∀ᵐ p ∂volume.restrict Ω, w p =
      -u.second 0 0 p - u.second 1 1 p + (V (p 0) : ℂ) * u.value p) :
    WeakApplies (scalarStripCoefficients V) u w := by
  intro φ hφ hs hsub
  let F := fun (j : Fin 2) (p : Point 2) =>
    star (coordinateD j φ p) * u.first j p + star (φ p) * u.second j j p
  have hF (j : Fin 2) : IntegrableOn (F j) Ω := by
    apply Integrable.add
    · apply local_test_product (u.first_locallyL2 j)
      · exact Complex.continuous_conj.comp (cont_partial hφ j)
      · exact (hs.fderiv_apply ℝ _).comp_left (g:=fun z : ℂ => star z) (by simp)
    · apply local_test_product (u.second_locallyL2 j j)
      · exact Complex.continuous_conj.comp hφ.continuous
      · exact hs.comp_left (g:=fun z : ℂ => star z) (by simp)
  have hz (j : Fin 2) : (∫ p in Ω, F j p) = 0 :=
    weak_complex_test (u.first_locallyL2 j) (u.second_locallyL2 j j) (u.is_second j j) hφ hs hsub
  calc
    _ = ∫ p in Ω, F 0 p + F 1 p := by
      apply integral_congr_ae
      filter_upwards [hw] with p hp
      rw [hp]
      simp only [testAction,scalarStripCoefficients,Fin.sum_univ_two,ite_true,Fin.zero_ne_one,
        (show (1 : Fin 2) ≠ 0 by decide),ite_false,Complex.ofReal_zero,Complex.ofReal_one,
        zero_mul,one_mul,zero_add,add_zero,F,coordinateD]
      ring
    _ = 0 := by rw [integral_add (hF 0) (hF 1),hz,hz,add_zero]

end BorisovGolovina
namespace BorisovGolovina
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace WeylLine

def separated (u : ℝ → ℂ) (v : ℝ → ℝ) (p : Point 2) : ℂ := u (p 0) * (v (p 1) : ℂ)

private theorem sep_smooth {u : ℝ → ℂ} {v : ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (separated u v) := by
  unfold separated
  exact (hu.comp (ContinuousLinearMap.proj (0 : Fin 2) : Point 2 →L[ℝ] ℝ).contDiff).mul
    (Complex.ofRealCLM.contDiff.comp (hv.comp (ContinuousLinearMap.proj (1 : Fin 2) : Point 2 →L[ℝ] ℝ).contDiff))

private theorem sep_diff {u : ℝ → ℂ} {v : ℝ → ℝ} (hu : Differentiable ℝ u)
    (hv : Differentiable ℝ v) :
    coordinateD 0 (separated u v) = separated (deriv u) v ∧
    coordinateD 1 (separated u v) = separated u (deriv v) := by
  have hboth (p : Point 2) : coordinateD 0 (separated u v) p = separated (deriv u) v p ∧
      coordinateD 1 (separated u v) p = separated u (deriv v) p := by
    have ha := (hu (p 0)).hasDerivAt.hasFDerivAt.comp p (ContinuousLinearMap.proj (0 : Fin 2) : Point 2 →L[ℝ] ℝ).hasFDerivAt
    have hb := (hv (p 1)).hasDerivAt.ofReal_comp.hasFDerivAt.comp p
      (ContinuousLinearMap.proj (1 : Fin 2) : Point 2 →L[ℝ] ℝ).hasFDerivAt
    have hh : HasFDerivAt (separated u v) _ p := ha.mul hb
    constructor <;> simp [coordinateD, hh.fderiv,separated,smul_eq_mul,mul_comm]
  exact ⟨funext (fun p => (hboth p).1), funext (fun p => (hboth p).2)⟩

private theorem sep_L2 {u : ℝ → ℂ} {v : ℝ → ℝ} (hu : Continuous u) (hs : HasCompactSupport u)
    (hv : Continuous v) : MemLp (separated u v) 2 (volume.restrict strip) :=
  strip_memLp hu hv (hu.memLp_of_hasCompactSupport hs)

private theorem sep_all_L2 {u : ℝ → ℂ} {v : ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    (hs : HasCompactSupport u) (hv : ContDiff ℝ ∞ v) :
    (∀ j, MemLp (coordinateD j (separated u v)) 2 (volume.restrict strip)) ∧
    (∀ j l, MemLp (coordinateD j (coordinateD l (separated u v))) 2 (volume.restrict strip)) := by
  have hu' := (contDiff_infty_iff_deriv.mp hu).2
  have hv' := (contDiff_infty_iff_deriv.mp hv).2
  have h₀ := sep_diff (hu.differentiable (by simp)) (hv.differentiable (by simp))
  have h₁ := sep_diff (hu'.differentiable (by simp)) (hv.differentiable (by simp))
  have h₂ := sep_diff (hu.differentiable (by simp)) (hv'.differentiable (by simp))
  have hfin (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  constructor
  · intro j
    rcases hfin j with rfl | rfl
    · rw [h₀.1]; exact sep_L2 hu'.continuous hs.deriv hv.continuous
    · rw [h₀.2]; exact sep_L2 hu.continuous hs hv'.continuous
  · intro j l
    rcases hfin l with rfl | rfl <;> rcases hfin j with rfl | rfl
    · rw [h₀.1,h₁.1]; exact sep_L2 (hu'.continuous_deriv (by simp)) hs.deriv.deriv hv.continuous
    · rw [h₀.1,h₁.2]; exact sep_L2 hu'.continuous hs.deriv hv'.continuous
    · rw [h₀.2,h₂.1]; exact sep_L2 hu'.continuous hs.deriv hv'.continuous
    · rw [h₀.2,h₂.2]; exact sep_L2 hu.continuous hs (hv'.continuous_deriv (by simp))

private theorem packet_smooth (n : ℕ) (k : ℝ) : ContDiff ℝ ∞ (packet cutoff (startAt n) (lengthAt n) k) := by
  unfold packet phase
  have hr : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  have hk : ContDiff ℝ ∞ (fun x : ℝ => ((k*x : ℝ) : ℂ)) := hr.comp (contDiff_const.mul contDiff_id)
  have hc : ContDiff ℝ ∞ (fun x : ℝ => (cutoff ((x-startAt n)/lengthAt n) : ℂ)) :=
    hr.comp (cutoff_smooth.comp ((contDiff_id.sub contDiff_const).div_const _))
  fun_prop

private theorem packet_compact (n : ℕ) (k : ℝ) : HasCompactSupport (packet cutoff (startAt n) (lengthAt n) k) := by
  apply isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
  exact closure_minimal (fun x hx => packet_nonzero_interval hx) isClosed_Icc

private theorem transverse_smooth : ContDiff ℝ ∞ transverse := by unfold transverse; fun_prop

private theorem transverse_second : deriv (deriv transverse) = -transverse := by
  have hd : deriv transverse = fun y => (Real.sqrt (Real.pi/2))⁻¹ * Real.cos y := by
    funext y; exact ((Real.hasDerivAt_sin y).const_mul _).deriv
  funext y
  rw [hd, ((Real.hasDerivAt_cos y).const_mul _).deriv]
  simp [transverse]

private theorem packet_dderiv (n : ℕ) (k : ℝ) :
    deriv (deriv (packet cutoff (startAt n) (lengthAt n) k)) = fun x =>
      -((k : ℂ)^2)*packet cutoff (startAt n) (lengthAt n) k x -
        errorPacket (deriv cutoff) (deriv (deriv cutoff)) (startAt n) (lengthAt n) k x := by
  have h := (contDiff_infty_iff_deriv.mp cutoff_smooth).1
  have h' := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp cutoff_smooth).2).1
  have heq := funext fun x => (packet_deriv (startAt n) (lengthAt n) k (fun t => (h t).hasDerivAt) x).deriv
  rw [heq]
  exact funext (fun x => (packet_second (startAt n) (lengthAt n) k
    (fun t => (h t).hasDerivAt) (fun t => (h' t).hasDerivAt) x).deriv)

private theorem packet_error_L2 (n : ℕ) (k : ℝ) :
    MemLp (liftToStrip (errorPacket (deriv cutoff) (deriv (deriv cutoff)) (startAt n) (lengthAt n) k))
      2 (volume.restrict strip) := by
  let u := packet cutoff (startAt n) (lengthAt n) k
  have hs : ContDiff ℝ ∞ u := packet_smooth n k
  have hc : HasCompactSupport u := packet_compact n k
  have hsu := (contDiff_infty_iff_deriv.mp hs).2
  have herr : errorPacket (deriv cutoff) (deriv (deriv cutoff)) (startAt n) (lengthAt n) k =
      fun x => -((k : ℂ)^2) * u x - deriv (deriv u) x := by
    funext x
    have ht := congrFun (packet_dderiv n k) x
    change deriv (deriv u) x = -((k : ℂ)^2)*u x - _ at ht
    rw [ht]; ring
  rw [herr]
  exact sep_L2 ((continuous_const.mul hs.continuous).sub (hsu.continuous_deriv (by simp)))
    ((hc.mul_left (f:=fun _ => -((k:ℂ)^2))).sub hc.deriv.deriv) transverse_smooth.continuous

private noncomputable def trialAt (n : ℕ) (k : ℝ) : DirichletJet strip :=
  let u := packet cutoff (startAt n) (lengthAt n) k
  let h := sep_smooth (packet_smooth n k) transverse_smooth
  smoothDirichletJet (separated u transverse) h
    (smooth_strip_zeroTrace h (fun t => by simp [separated,transverse]) (fun t => by simp [separated,transverse]))

theorem singularWeyl_strip (V : ℝ → ℝ) (hV : ∀ x, 1 ≤ x → V x = 0) (k : ℝ) :
    Nonempty (SingularWeyl strip (scalarStripCoefficients V) (k^2+1)) := by
  let t := fun n => trialAt n k
  let r := fun n => liftToStrip (errorPacket (deriv cutoff) (deriv (deriv cutoff)) (startAt n) (lengthAt n) k)
  refine ⟨⟨t,r,fun n => sep_L2 (packet_smooth n k).continuous (packet_compact n k) transverse_smooth.continuous,
    fun n => (sep_all_L2 (packet_smooth n k) (packet_compact n k) transverse_smooth).1,
    fun n => (sep_all_L2 (packet_smooth n k) (packet_compact n k) transverse_smooth).2,
    fun n => packet_error_L2 n k, ?_, fun n => strip_packet_unit n k, strip_packet_error k, strip_packet_weak k⟩⟩
  intro n
  apply scalar_weakApplies_of_strong
  apply Filter.Eventually.of_forall
  intro x
  let u := packet cutoff (startAt n) (lengthAt n) k
  have hsu : ContDiff ℝ ∞ u := packet_smooth n k
  have hv := transverse_smooth
  have h₀ := sep_diff (hsu.differentiable (by simp)) (hv.differentiable (by simp))
  have h₁ := sep_diff ((contDiff_infty_iff_deriv.mp hsu).2.differentiable (by simp)) (hv.differentiable (by simp))
  have h₂ := sep_diff (hsu.differentiable (by simp)) ((contDiff_infty_iff_deriv.mp hv).2.differentiable (by simp))
  have hVu : (V (x 0) : ℂ) * u (x 0) = 0 := by
    by_cases hn : u (x 0) = 0
    · simp [hn]
    · have hx := (packet_nonzero_interval hn).1
      have hn' : 1 ≤ startAt n := by dsimp [startAt]; nlinarith [sq_nonneg (n:ℝ), Nat.cast_nonneg (α:=ℝ) n]
      simp [hV (x 0) (hn'.trans hx)]
  change ((k^2+1 : ℝ) : ℂ) * separated u transverse x + r n x =
    -coordinateD 0 (coordinateD 0 (separated u transverse)) x -
    coordinateD 1 (coordinateD 1 (separated u transverse)) x + (V (x 0) : ℂ) * separated u transverse x
  rw [h₀.1,h₁.1,h₀.2,h₂.2,transverse_second]
  have hd : deriv (deriv u) (x 0) = _ := congrFun (packet_dderiv n k) (x 0)
  simp only [separated, Pi.neg_apply,Complex.ofReal_neg,Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_one]
  rw [hd,← mul_assoc (V (x 0) : ℂ),hVu,zero_mul,add_zero]
  change _ = -((-((k:ℂ)^2)*u (x 0) - _) * _) - _
  dsimp only [r,liftToStrip]
  ring

end WeylLine
end BorisovGolovina


namespace BorisovGolovina

open Set MeasureTheory Filter
open scoped ContDiff Real
namespace WeylLine

private noncomputable def lineExp (r : ℂ) (x : ℝ) : ℂ := Complex.exp (r * (x : ℂ))

private theorem lineExp_smooth (r : ℂ) : ContDiff ℝ ∞ (lineExp r) := by
  unfold lineExp
  exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

noncomputable def outletWave (r : ℂ) : DirichletJet stripSection.cylinder :=
  let u := separated (lineExp r) Real.sin
  let h := sep_smooth (lineExp_smooth r) Real.contDiff_sin
  smoothDirichletJet u h (smooth_strip_zeroTrace h (fun t => by simp [u, separated])
    (fun t => by simp [u, separated]))

theorem outletWave_value (r : ℂ) (p : Point 2) :
    (outletWave r).value p = Complex.exp (r * (p 0 : ℂ)) * (Real.sin (p 1) : ℂ) := rfl

theorem outletWave_x (r : ℂ) (p : Point 2) :
    (outletWave r).first 0 p = r * (outletWave r).value p := by
  have h := sep_diff ((lineExp_smooth r).differentiable (by simp)) Real.differentiable_sin
  change coordinateD 0 (separated (lineExp r) Real.sin) p = _
  rw [h.1]
  unfold separated lineExp
  rw [(hasDerivAt_exp_mul_ofReal r (p 0)).deriv, outletWave_value]
  ring

theorem outletWave_solves (r z : ℂ) (hr : r ^ 2 = 1 - z) :
    SolvesWeakly (scalarStripCoefficients fun _ => 0) (outletWave r) z := by
  apply scalar_weakApplies_of_strong
  refine Eventually.of_forall fun p => ?_
  have h₁ := sep_diff ((lineExp_smooth r).differentiable (by simp)) Real.differentiable_sin
  have h₂ := sep_diff
    (((contDiff_infty_iff_deriv.mp (lineExp_smooth r)).2).differentiable (by simp))
    Real.differentiable_sin
  have h₃ := sep_diff ((lineExp_smooth r).differentiable (by simp))
    (v := deriv Real.sin) (by rw [Real.deriv_sin]; exact Real.differentiable_cos)
  have hx : deriv (lineExp r) = fun x => lineExp r x * r :=
    funext fun x => (hasDerivAt_exp_mul_ofReal r x).deriv
  have hxx (x : ℝ) : deriv (deriv (lineExp r)) x = lineExp r x * r ^ 2 := by
    rw [hx]
    unfold lineExp
    rw [((hasDerivAt_exp_mul_ofReal r x).mul_const r).deriv]
    ring
  have hyy : deriv (deriv Real.sin) = fun y => -Real.sin y := by
    funext y
    rw [Real.deriv_sin, Real.deriv_cos]
  change z * (outletWave r).value p =
    -coordinateD 0 (coordinateD 0 (separated (lineExp r) Real.sin)) p -
    coordinateD 1 (coordinateD 1 (separated (lineExp r) Real.sin)) p +
      (0 : ℂ) * (outletWave r).value p
  rw [h₁.1, h₁.2, h₂.1, h₃.2, hyy]
  simp only [separated, hxx, hr, outletWave_value, Complex.ofReal_neg]
  unfold lineExp
  ring

theorem outletWave_nonzero (r : ℂ) :
    ¬ ((outletWave r).value =ᵐ[volume.restrict stripSection.cylinder] 0) := by
  intro h
  have hc := (sep_smooth (lineExp_smooth r) Real.contDiff_sin).continuous
  have hp : (![0, π / 2] : Point 2) ∈ stripSection.cylinder := by
    rw [mem_strip_cylinder]
    change (π / 2 : ℝ) ∈ Ioo 0 π
    exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hh := Measure.eqOn_open_of_ae_eq h strip_isOpen hc.continuousOn continuousOn_const hp
  change (outletWave r).value ![0, π / 2] = 0 at hh
  rw [outletWave_value] at hh
  change Complex.exp (r * ((0 : ℝ) : ℂ)) * (Real.sin (π / 2) : ℂ) = 0 at hh
  simp at hh

theorem outletWave_translate (r : ℂ) (T : ℝ) (p : Point 2) :
    (outletWave r).value (along T p) = Complex.exp (r * (T : ℂ)) * (outletWave r).value p := by
  rw [outletWave_value, outletWave_value]
  have h₀ : (along T p) 0 = p 0 + T := rfl
  have h₁ : (along T p) 1 = p 1 := rfl
  rw [h₀, h₁, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

end WeylLine
end BorisovGolovina

namespace BorisovGolovina

open Set MeasureTheory Filter Topology
open scoped ContDiff Real
namespace WeylLine

private theorem outletPairing_entire (φ : Point 2 → ℂ) (hφ : Continuous φ)
    (hs : HasCompactSupport φ) (r : ℂ) :
    AnalyticAt ℂ (fun q => ∫ p in stripSection.cylinder, (outletWave q).value p * star (φ p)) r := by
  let μ := volume.restrict stripSection.cylinder
  let B (p : Point 2) := (Real.sin (p 1) : ℂ) * star (φ p)
  let F (q : ℂ) (p : Point 2) := Complex.exp (q * (p 0 : ℂ)) * B p
  let G (q : ℂ) (p : Point 2) := Complex.exp (q * (p 0 : ℂ)) * (p 0 : ℂ) * B p
  have hB : Continuous B := ((Complex.ofRealCLM.continuous.comp (Real.continuous_sin.comp
    (show Continuous (fun p : Point 2 => p 1) from continuous_apply 1))).mul
    (Complex.continuous_conj.comp hφ))
  have hSupport : ∀ p ∉ tsupport φ, B p = 0 := by
    intro p hp
    have hv : φ p = 0 := by
      by_contra h
      exact hp (subset_closure (Function.mem_support.mpr h))
    simp [B, hv]
  have hF (q : ℂ) : Continuous (F q) := by
    unfold F
    exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.ofRealCLM.continuous.comp
      (show Continuous (fun p : Point 2 => p 0) from continuous_apply 0)))).mul hB
  have hG : Continuous (fun qp : ℂ × Point 2 => G qp.1 qp.2) := by
    unfold G
    have hp : Continuous (fun qp : ℂ × Point 2 => (qp.2 0 : ℂ)) :=
      Complex.ofRealCLM.continuous.comp ((show Continuous (fun p : Point 2 => p 0) from
        continuous_apply 0).comp continuous_snd)
    exact ((Complex.continuous_exp.comp (continuous_fst.mul hp)).mul hp).mul (hB.comp continuous_snd)
  have hIdent (q : ℂ) (p : Point 2) : (outletWave q).value p * star (φ p) = F q p := by
    rw [outletWave_value]
    dsimp only [F, B]
    rw [mul_assoc]
  simp_rw [hIdent]
  apply analyticAt_iff_eventually_differentiableAt.mpr
  refine Eventually.of_forall ?_
  intro q
  let C : Set (ℂ × Point 2) := Metric.closedBall q 1 ×ˢ tsupport φ
  have hC : IsCompact C := (isCompact_closedBall _ _).prod hs
  obtain ⟨K, hK⟩ := (hC.image hG.norm).bddAbove
  let bound : Point 2 → ℝ := (tsupport φ).indicator (fun _ => K)
  have hb' : Integrable bound μ := by
    exact IntegrableOn.integrable_indicator
      (integrableOn_const (hs.measure_lt_top (μ := μ)).ne) (isClosed_tsupport φ).measurableSet
  have hbd : ∀ p : Point 2, ∀ v ∈ Metric.ball q 1, ‖G v p‖ ≤ bound p := by
    intro p v hv
    by_cases hp : p ∈ tsupport φ
    · dsimp only [bound]
      rw [indicator_of_mem hp]
      exact hK ⟨(v, p), ⟨Metric.ball_subset_closedBall hv, hp⟩, rfl⟩
    · simp [G, bound, hp, hSupport p hp]
  have hI (v : ℂ) : Integrable (F v) μ := by
    have hc : HasCompactSupport (F v) := by
      apply hs.mono'
      intro p hp
      exact by contrapose! hp; exact Function.notMem_support.mpr (by simp [F, hSupport p hp])
    exact (hF v).integrable_of_hasCompactSupport hc
  have hD (p : Point 2) (v : ℂ) : HasDerivAt (F · p) (G v p) v := by
    simpa only [F, G, id_eq, one_mul] using
      (((hasDerivAt_id v).mul_const (p 0 : ℂ)).cexp).mul_const (B p)
  obtain ⟨_, hDiff⟩ :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := G)
      (Metric.ball_mem_nhds q (by norm_num : (0 : ℝ) < 1))
      (Eventually.of_forall fun v => (hF v).aestronglyMeasurable) (hI q)
      (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Eventually.of_forall hbd) hb' (Eventually.of_forall fun p v _ => hD p v)
  exact hDiff.differentiableAt

end WeylLine
end BorisovGolovina

namespace BorisovGolovina

open Set Filter MeasureTheory Topology
open scoped Real

def stripEnergyWindow : Set ℂ :=
  {z | 5 / 2 < z.re ∧ z.re < 7 / 2 ∧ |(openMomentum z).im| < 1 / 4}

theorem stripEnergyWindow_open : IsOpen stripEnergyWindow := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨hl, hh, hi⟩ := hz
  have hM := (openMomentum_analytic (by linarith : (1 : ℝ) < z.re)).continuousAt
  have hI := (Complex.continuous_im.continuousAt.comp hM).abs
  exact (continuousAt_const.eventually_lt Complex.continuous_re.continuousAt hl).and
    ((Complex.continuous_re.continuousAt.eventually_lt continuousAt_const hh).and
      (hI.eventually_lt continuousAt_const hi))

theorem three_mem_stripEnergyWindow : (3 : ℂ) ∈ stripEnergyWindow := by
  change 5 / 2 < (3 : ℂ).re ∧ (3 : ℂ).re < 7 / 2 ∧ |(openMomentum 3).im| < 1 / 4
  rw [openMomentum_center]
  norm_num

private theorem deriv_openMomentum_center :
    deriv openMomentum 3 = (((2 * √2)⁻¹ : ℝ) : ℂ) := by
  have hd := (openMomentum_analytic (z := 3) (by norm_num)).differentiableAt.hasDerivAt
  have h := hd.pow 2
  have hFun : (fun z => openMomentum z ^ 2) = fun z => z - 1 := by
    funext z
    exact outgoingSqrt_sq (z - 1)
  change HasDerivAt (fun z => openMomentum z ^ 2) _ 3 at h
  rw [hFun] at h
  have he := h.unique ((hasDerivAt_id (3 : ℂ)).sub_const 1)
  rw [openMomentum_center] at he
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  norm_num at he
  rw [Complex.ofReal_inv, Complex.ofReal_mul]
  push_cast
  have hcoef : (2 * (Real.sqrt 2 : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) hne
  apply (mul_right_inj' hcoef).mp
  rwa [mul_inv_cancel₀ hcoef]

private theorem deriv_openMomentum_neg_center :
    deriv (fun z => -openMomentum z) 3 = -deriv openMomentum 3 :=
  ((openMomentum_analytic (z := 3) (by norm_num)).differentiableAt.hasDerivAt.neg).deriv

private def momentumSign (i : Fin 2) : ℂ := if i = 0 then 1 else -1

noncomputable def stripMomentum (i : Fin 2) (z : ℂ) : ℂ := momentumSign i * openMomentum z

theorem stripMomentum_real_zero (z : ℂ) : stripMomentum 0 z = openMomentum z := by
  simp [stripMomentum, momentumSign]

theorem stripMomentum_real_one (z : ℂ) : stripMomentum 1 z = -openMomentum z := by
  norm_num [stripMomentum, momentumSign]

theorem stripMomentum_slope_zero : 0 < (deriv (stripMomentum 0) (3 : ℂ)).re := by
  have hh : stripMomentum 0 = openMomentum := funext stripMomentum_real_zero
  rw [hh, deriv_openMomentum_center, Complex.ofReal_re]
  positivity

theorem stripMomentum_slope_one : (deriv (stripMomentum 1) (3 : ℂ)).re < 0 := by
  have hh : stripMomentum 1 = fun z => -openMomentum z := funext stripMomentum_real_one
  rw [hh, deriv_openMomentum_neg_center, deriv_openMomentum_center, Complex.neg_re, Complex.ofReal_re]
  exact neg_neg_of_pos (by positivity)

noncomputable def stripOutletBranch (T : ℝ) (i : Fin 2) :
    BlochBranch stripSection (scalarStripCoefficients fun _ => 0) T 3 stripEnergyWindow where
  momentum := stripMomentum i
  wave z := WeylLine.outletWave (Complex.I * stripMomentum i z)
  valid z hz := by
    have hr : (Complex.I * stripMomentum i z) ^ 2 = 1 - z := by
      fin_cases i
      · change (Complex.I * stripMomentum 0 z) ^ 2 = _
        rw [stripMomentum_real_zero]
        simp [mul_pow, Complex.I_sq, openMomentum, outgoingSqrt_sq]
      · change (Complex.I * stripMomentum 1 z) ^ 2 = _
        rw [stripMomentum_real_one]
        simp [mul_pow, Complex.I_sq, openMomentum, outgoingSqrt_sq]
    exact ⟨WeylLine.outletWave_solves _ _ hr, WeylLine.outletWave_nonzero _,
      Eventually.of_forall fun p => WeylLine.outletWave_translate _ T p⟩
  analyticMomentum := by
    intro z hz
    exact analyticAt_const.mul (openMomentum_analytic (by linarith [hz.1]))
  real_at_center := by
    fin_cases i
    · change (stripMomentum 0 3).im = _
      simp [stripMomentum_real_zero, openMomentum_center]
    · change (stripMomentum 1 3).im = _
      simp [stripMomentum_real_one, openMomentum_center]
  slope_real := by
    fin_cases i
    · have hh : stripMomentum 0 = openMomentum := funext stripMomentum_real_zero
      change (deriv (stripMomentum 0) 3).im = _
      rw [hh, deriv_openMomentum_center, Complex.ofReal_im]
    · have hh : stripMomentum 1 = fun z => -openMomentum z := funext stripMomentum_real_one
      change (deriv (stripMomentum 1) 3).im = _
      rw [hh, deriv_openMomentum_neg_center, deriv_openMomentum_center, Complex.neg_im, Complex.ofReal_im, neg_zero]
  slope_ne_zero := by
    fin_cases i
    · exact ne_of_gt stripMomentum_slope_zero
    · exact ne_of_lt stripMomentum_slope_one
  weak_analytic_wave := by
    intro φ hφ hs z hz
    have ha : AnalyticAt ℂ (fun k => Complex.I * stripMomentum i k) z := by
      exact analyticAt_const.mul (analyticAt_const.mul (openMomentum_analytic (by linarith [hz.1])))
    exact (WeylLine.outletPairing_entire φ hφ hs _).comp ha

noncomputable def stripOutletChart (T : ℝ) (hT : 0 < T) :
    OutletChart stripSection (scalarStripCoefficients fun _ => 0) T 3 stripEnergyWindow where
  gammaMinus := -(1 / 4)
  gammaPlus := 1 / 4
  gammaMinus_neg := by norm_num
  gammaPlus_pos := by norm_num
  count := 2
  branch := stripOutletBranch T
  inside_strip i z hz := by
    change -(1 / 4 : ℝ) < (stripMomentum i z).im ∧ (stripMomentum i z).im < 1 / 4
    have h := abs_lt.mp hz.2.2
    fin_cases i
    · change -(1 / 4 : ℝ) < (stripMomentum 0 z).im ∧ (stripMomentum 0 z).im < 1 / 4
      simpa only [stripMomentum_real_zero] using h
    · change -(1 / 4 : ℝ) < (stripMomentum 1 z).im ∧ (stripMomentum 1 z).im < 1 / 4
      rw [stripMomentum_real_one, Complex.neg_im]
      exact ⟨by linarith [h.2], by linarith [h.1]⟩
  spans_pencil z hz τ _ _ hτL hτR w h := by
    obtain ⟨a, b, ha, hb, hw⟩ :=
      free_strip_floquet_exhaustive hT hz.1 hz.2.1 hτL hτR h.1 h.2.2
    refine ⟨![a, b], ?_, ?_⟩
    · intro i
      fin_cases i
      · change Complex.exp (Complex.I * stripMomentum 0 z * (T : ℂ)) ≠
          Complex.exp (Complex.I * τ * (T : ℂ)) → a = 0
        simpa only [stripMomentum_real_zero] using ha
      · change Complex.exp (Complex.I * stripMomentum 1 z * (T : ℂ)) ≠
          Complex.exp (Complex.I * τ * (T : ℂ)) → b = 0
        simpa only [stripMomentum_real_one] using hb
    · filter_upwards [hw] with p hp
      rw [Fin.sum_univ_two]
      change w.value p = a * (WeylLine.outletWave (Complex.I * stripMomentum 0 z)).value p +
        b * (WeylLine.outletWave (Complex.I * stripMomentum 1 z)).value p
      rw [stripMomentum_real_zero, stripMomentum_real_one, WeylLine.outletWave_value,
        WeylLine.outletWave_value, hp]
      ring

end BorisovGolovina

namespace BorisovGolovina

open Set Filter MeasureTheory
open scoped ContDiff Real

private theorem weakPartial_restrict_open {d : ℕ} {A B : Set (Point d)}
    (hA : IsOpen A) (hBA : B ⊆ A) {j : Fin d} {u v : Point d → ℂ}
    (h : WeakPartial A j u v) : WeakPartial B j u v := by
  intro φ hφ hs hφB
  have hT := h φ hφ hs (hφB.trans hBA)
  have h₁ : (∫ x in A, ((fderiv ℝ φ x (Pi.single j 1) : ℝ) : ℂ) * u x) =
      ∫ x in B, ((fderiv ℝ φ x (Pi.single j 1) : ℝ) : ℂ) * u x := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hA.measurableSet hBA
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (fun hh => hx.2 (hφB hh))]
    simp
  have h₂ : (∫ x in A, (φ x : ℂ) * v x) = ∫ x in B, (φ x : ℂ) * v x := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hA.measurableSet hBA
    intro x hx
    have h0 : φ x = 0 := Function.notMem_support.mp (fun h => hx.2 (hφB (subset_closure h)))
    simp [h0]
  rwa [h₁, h₂] at hT

private theorem locallyL2_shrink {d : ℕ} {A B : Set (Point d)} (hBA : B ⊆ A)
    {u : Point d → ℂ} (hu : LocallyL2On A u) : LocallyL2On B u :=
  fun K hK => (hu K hK).mono_measure (Measure.restrict_mono (inter_subset_inter_left K hBA) le_rfl)

private theorem weakPartial_add {d : ℕ} {A : Set (Point d)} {j : Fin d}
    {u₁ u₂ v₁ v₂ : Point d → ℂ}
    (hu₁ : LocallyL2On A u₁) (hu₂ : LocallyL2On A u₂)
    (hv₁ : LocallyL2On A v₁) (hv₂ : LocallyL2On A v₂)
    (h₁ : WeakPartial A j u₁ v₁) (h₂ : WeakPartial A j u₂ v₂) :
    WeakPartial A j (fun p => u₁ p + u₂ p) (fun p => v₁ p + v₂ p) := by
  intro φ hφ hs hsub
  let D (p : Point d) := fderiv ℝ φ p (Pi.single j 1)
  have hc : Continuous D := (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hDs : HasCompactSupport D := hs.fderiv_apply ℝ _
  have hi {f : Point d → ℂ} (hf : LocallyL2On A f)
      {g : Point d → ℝ} (hg : Continuous g) (hgs : HasCompactSupport g) :
      Integrable (fun p => (g p : ℂ) * f p) (volume.restrict A) := by
    exact hf.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hg hgs
  simp_rw [mul_add]
  rw [integral_add (hi hu₁ hc hDs) (hi hu₂ hc hDs),
    integral_add (hi hv₁ hφ.continuous hs) (hi hv₂ hφ.continuous hs),
    h₁ φ hφ hs hsub, h₂ φ hφ hs hsub]
  ring

/-- Equality of radiation remainders as fields is enough. Their first weak derivatives
agree automatically on the open tail. -/
theorem stripRadiatesOn_of_value {S : Set ℝ} (hS : IsOpen S)
    {u w : DirichletJet stripSection.cylinder} {r c : ℂ} {γ : ℝ}
    (hw : WeightedJet w (raySubstrip S) γ)
    (h : ∀ᵐ p ∂volume.restrict (raySubstrip S),
       u.value p = w.value p + (c * Complex.exp (r * (p 0 : ℂ))) * (Real.sin (p 1) : ℂ)) :
    StripRadiatesOn u S γ r := by
  refine ⟨c, w, ?_, ?_, h, ?_⟩
  · simpa only [WeightedJet, ← Complex.ofReal_mul, Complex.ofReal_exp] using hw.1
  · simpa only [WeightedJet, ← Complex.ofReal_mul, Complex.ofReal_exp] using hw.2.1 0
  let A := raySubstrip S
  have hA : IsOpen A := strip_isOpen.inter (hS.preimage (continuous_apply 0))
  have hsub : A ⊆ stripSection.cylinder := inter_subset_left
  let wave := WeylLine.outletWave r
  have hh : ∀ᵐ p ∂volume.restrict A, u.value p = w.value p + c * wave.value p := by
    filter_upwards [h] with p hp
    change u.value p = w.value p + c * (WeylLine.outletWave r).value p
    rw [WeylLine.outletWave_value, ← mul_assoc]
    exact hp
  have hWaveL {f : Point 2 → ℂ} (hf : LocallyL2On stripSection.cylinder f) :
      LocallyL2On A (fun p => c * f p) :=
    fun K hK => ((locallyL2_shrink hsub hf) K hK).const_mul c
  have hWave : WeakPartial A 0 (fun p => c * wave.value p) (fun p => c * wave.first 0 p) := by
    have he := weakPartial_restrict_open strip_isOpen hsub (wave.is_first 0)
    intro φ hφ hs hφSub
    have hi := he φ hφ hs hφSub
    have hL (f : Point 2 → ℂ) (g : Point 2 → ℝ) :
        (∫ p in A, (g p : ℂ) * (c * f p)) = c * (∫ p in A, (g p : ℂ) * f p) := by
      rw [← integral_const_mul]
      congr 1
      ext p
      ring
    rw [hL, hL, hi, mul_neg]
  have hL₂ : LocallyL2On A (fun p => w.first 0 p + c * wave.first 0 p) := by
    intro K hK
    exact ((locallyL2_shrink hsub (w.first_locallyL2 0)) K hK).add (hWaveL (wave.first_locallyL2 0) K hK)
  have hv := weakPartial_add
    (locallyL2_shrink hsub w.locallyL2) (hWaveL wave.locallyL2)
    (locallyL2_shrink hsub (w.first_locallyL2 0)) (hWaveL (wave.first_locallyL2 0))
    (weakPartial_restrict_open strip_isOpen hsub (w.is_first 0)) hWave
  have hw' : WeakPartial A 0 u.value (fun p => w.first 0 p + c * wave.first 0 p) := by
    intro φ hφ hs hφSub
    have he := hv φ hφ hs hφSub
    have hEq : (∫ p in A, ((fderiv ℝ φ p (Pi.single (0 : Fin 2) 1) : ℝ) : ℂ) * u.value p) =
      ∫ p in A, ((fderiv ℝ φ p (Pi.single (0 : Fin 2) 1) : ℝ) : ℂ) *
        (w.value p + c * wave.value p) := by
      apply integral_congr_ae
      filter_upwards [hh] with p hp
      rw [hp]
    rw [hEq]
    exact he
  have hDeriv := weakPartial_unique hA 0
    (locallyL2_shrink hsub (u.first_locallyL2 0)) hL₂
    (weakPartial_restrict_open strip_isOpen hsub (u.is_first 0)) hw'
  filter_upwards [hDeriv] with p hp
  change u.first 0 p = w.first 0 p + c * (WeylLine.outletWave r).first 0 p at hp
  rw [hp, WeylLine.outletWave_x, WeylLine.outletWave_value]
  ring

end BorisovGolovina

namespace BorisovGolovina

open Set Filter MeasureTheory
open scoped Real

private theorem shifted_outletWave (r : ℂ) (s : ℝ) (p : Point 2) :
    (WeylLine.outletWave r).value (along s p) =
      Complex.exp (r * (s : ℂ)) * (Complex.exp (r * (p 0 : ℂ)) * (Real.sin (p 1) : ℂ)) := by
  rw [WeylLine.outletWave_translate, WeylLine.outletWave_value]

theorem stripOutletChart_rightRadiation {T B center : ℝ} {z : ℂ}
    {u w : DirichletJet stripSection.cylinder}
    (hw : WeightedJet w (raySubstrip (Ioi B)) (1 / 4)) (c : Fin 2 → ℂ)
    (hc : ∀ i, (deriv (stripMomentum i) (3 : ℂ)).re ≤ 0 → c i = 0)
    (h : ∀ᵐ p ∂volume.restrict (raySubstrip (Ioi B)), u.value p = w.value p +
      ∑ i, c i * ((stripOutletBranch T i).wave z).value (along (-center) p)) :
    StripRadiatesOn u (Ioi B) (1 / 4) (Complex.I * openMomentum z) := by
  let r := Complex.I * openMomentum z
  apply stripRadiatesOn_of_value isOpen_Ioi hw (c := c 0 * Complex.exp (r * ((-center : ℝ) : ℂ)))
  have hZero := hc 1 (le_of_lt stripMomentum_slope_one)
  filter_upwards [h] with p hp
  rw [Fin.sum_univ_two, hZero, zero_mul, add_zero] at hp
  change u.value p = w.value p + c 0 *
    (WeylLine.outletWave (Complex.I * stripMomentum 0 z)).value (along (-center) p) at hp
  rw [stripMomentum_real_zero, shifted_outletWave] at hp
  rw [hp]
  change _ = w.value p + (c 0 * Complex.exp (r * ((-center : ℝ) : ℂ)) *
    Complex.exp (r * (p 0 : ℂ))) * (Real.sin (p 1) : ℂ)
  ring

theorem stripOutletChart_leftRadiation {T B center : ℝ} {z : ℂ}
    {u w : DirichletJet stripSection.cylinder}
    (hw : WeightedJet w (raySubstrip (Iio B)) (-(1 / 4))) (c : Fin 2 → ℂ)
    (hc : ∀ i, 0 ≤ (deriv (stripMomentum i) (3 : ℂ)).re → c i = 0)
    (h : ∀ᵐ p ∂volume.restrict (raySubstrip (Iio B)), u.value p = w.value p +
      ∑ i, c i * ((stripOutletBranch T i).wave z).value (along (-center) p)) :
    StripRadiatesOn u (Iio B) (-(1 / 4)) (-(Complex.I * openMomentum z)) := by
  let r := -(Complex.I * openMomentum z)
  apply stripRadiatesOn_of_value isOpen_Iio hw (c := c 1 * Complex.exp (r * ((-center : ℝ) : ℂ)))
  have hZero := hc 0 (le_of_lt stripMomentum_slope_zero)
  filter_upwards [h] with p hp
  rw [Fin.sum_univ_two, hZero, zero_mul, zero_add] at hp
  change u.value p = w.value p + c 1 *
    (WeylLine.outletWave (Complex.I * stripMomentum 1 z)).value (along (-center) p) at hp
  rw [stripMomentum_real_one, mul_neg, shifted_outletWave] at hp
  rw [hp]
  change _ = w.value p + (c 1 * Complex.exp (r * ((-center : ℝ) : ℂ)) *
    Complex.exp (r * (p 0 : ℂ))) * (Real.sin (p 1) : ℂ)
  ring

theorem squareWell_times_locallyL2 (u : DirichletJet stripSection.cylinder) (z : ℂ) :
    LocallyL2On stripSection.cylinder
      (fun p => ((OMA.StripSquareWell.potential (p 0) : ℂ) - z) * u.value p) := by
  intro K hK
  let P (p : Point 2) := (OMA.StripSquareWell.potential (p 0) : ℂ) - z
  have hCut : MeasurableSet {p : Point 2 | |p 0| < OMA.StripSquareWell.cut} :=
    measurableSet_lt (continuous_abs.comp (continuous_apply 0)).measurable measurable_const
  have hV : Measurable (fun p : Point 2 => OMA.StripSquareWell.potential (p 0)) :=
    measurable_const.piecewise hCut measurable_const
  have hP : Measurable P := (Complex.continuous_ofReal.measurable.comp hV).sub measurable_const
  refine ((u.locallyL2 K hK).const_mul ((2 + ‖z‖ : ℝ) : ℂ)).of_le
    (hP.aestronglyMeasurable.mul (u.locallyL2 K hK).aestronglyMeasurable) ?_
  exact Eventually.of_forall fun p => by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (norm_sub_le _ _).trans
    apply add_le_add_left
    unfold OMA.StripSquareWell.potential
    split <;> norm_num

end BorisovGolovina

namespace BorisovGolovina

open Set Filter MeasureTheory Topology
open scoped Real

theorem squareWell_unique_near_three :
    ∃ radius : ℝ, 0 < radius ∧
      ∀ z ∈ Metric.ball (3 : ℂ) radius, ∀ u : DirichletJet stripSection.cylinder,
        SolvesWeakly (scalarStripCoefficients OMA.StripSquareWell.potential) u z →
        ¬ (u.value =ᵐ[volume.restrict stripSection.cylinder] 0) →
        ∀ BLeft BRight : ℝ, BLeft ≤ -(π / 4) → π / 4 ≤ BRight →
          StripRadiatesOn u (Iio BLeft) (-(1 / 4)) (-(Complex.I * openMomentum z)) →
          StripRadiatesOn u (Ioi BRight) (1 / 4) (Complex.I * openMomentum z) → z = 3 := by
  have hNear := strip_squareWell_nonresonant_off_three
  rw [eventually_nhdsWithin_iff] at hNear
  obtain ⟨radius, hpos, hball⟩ := Metric.eventually_nhds_iff.mp hNear
  refine ⟨radius, hpos, ?_⟩
  intro z hz u hu hU BLeft BRight hBL hBR hL hR
  by_contra hn
  exact hU (hball (Metric.mem_ball.mp hz) (by simpa using hn)
    u (squareWell_times_locallyL2 u z) hu BLeft BRight hBL hBR hL hR)

/-- A single possible resonance value at each separation is a uniform count bound. -/
theorem uniformFinite_of_unique_near {n : ℕ} (energy : ℝ)
    {R : Separation n → ℂ → Prop} {radius : ℝ} (hpos : 0 < radius)
    (hRes : ∀ (L : Separation n) z, z ∈ Metric.ball (energy : ℂ) radius → R L z → z = energy) :
    UniformlyFiniteResonances energy R := by
  refine ⟨radius, hpos, 1, Eventually.of_forall fun L z hz hR hI => ?_⟩
  have hh : z 0 = z 1 := (hRes L _ (hz 0) (hR 0)).trans (hRes L _ (hz 1) (hR 1)).symm
  exact (show (0 : Fin 2) ≠ 1 by decide) (hI hh)

end BorisovGolovina
namespace BorisovGolovina
open MeasureTheory Set Filter
open scoped ContDiff Topology

private abbrev freeV : ℝ → ℝ := fun _ => 0
private abbrev wellV := OMA.StripSquareWell.potential

private theorem well_tail {t : ℝ} (h : 1 ≤ |t|) : wellV t = 0 := by
  have hcut : OMA.StripSquareWell.cut < 1 := by
    unfold OMA.StripSquareWell.cut
    linarith [Real.pi_lt_four]
  simp [wellV,OMA.StripSquareWell.potential,not_lt.mpr (hcut.le.trans h)]

theorem campaign_weyl_well {E : ℝ} (hE : 1 < E) :
    Nonempty (SingularWeyl stripSection.cylinder (scalarStripCoefficients OMA.StripSquareWell.potential) E) := by
  have hk : (Real.sqrt (E-1))^2+1 = E := by rw [Real.sq_sqrt (by linarith)]; ring
  rw [← hk]
  exact WeylLine.singularWeyl_strip _ (fun t ht => well_tail (ht.trans (le_abs_self t))) _

theorem campaign_weyl_free {E : ℝ} (hE : 1 < E) :
    Nonempty (SingularWeyl stripSection.cylinder (scalarStripCoefficients (fun _ => 0)) E) := by
  have hk : (Real.sqrt (E-1))^2+1 = E := by rw [Real.sq_sqrt (by linarith)]; ring
  rw [← hk]
  exact WeylLine.singularWeyl_strip _ (by simp) _

private theorem scalar_admissible (V : ℝ → ℝ) (h : EssentiallyBoundedOn stripSection.cylinder (fun x => V (x 0))) :
    (scalarStripCoefficients V).Admissible stripSection.cylinder := by
  let Ω := stripSection.cylinder
  have hess (c : ℝ) : EssentiallyBoundedOn Ω (fun _ => c) :=
    ⟨aestronglyMeasurable_const,|c|,Filter.Eventually.of_forall (fun _ => le_rfl)⟩
  have hreg (c : ℝ) : W1InfinityOn Ω (fun _ => c) := by
    refine ⟨hess c,fun j => ⟨fun _ => 0,hess 0,?_⟩⟩
    simpa [fderiv_const] using (smooth_weakPartial Ω j (show ContDiff ℝ ∞ (fun _ : Point 2 => (c : ℂ)) from contDiff_const))
  refine ⟨fun i j => hreg (if i=j then 1 else 0), fun _ => hreg 0, h, ?_, 1, by norm_num, ?_⟩
  · intro i j
    apply Filter.Eventually.of_forall
    intro p
    simp [scalarStripCoefficients,eq_comm]
  · apply Filter.Eventually.of_forall
    intro x v
    simp [scalarStripCoefficients,Fin.sum_univ_two,pow_two]

private theorem free_bdd : EssentiallyBoundedOn stripSection.cylinder (fun _ => (0:ℝ)) :=
  ⟨aestronglyMeasurable_const,0, Filter.Eventually.of_forall (fun _ => by simp)⟩

private theorem well_bdd : EssentiallyBoundedOn stripSection.cylinder (fun x => wellV (x 0)) := by
  have hm : MeasurableSet {p : Point 2 | |p 0| < OMA.StripSquareWell.cut} :=
    isOpen_lt (continuous_apply 0).abs continuous_const |>.measurableSet
  refine ⟨(Measurable.ite hm measurable_const measurable_const).aestronglyMeasurable, 2, ?_⟩
  apply Filter.Eventually.of_forall
  intro p
  change |(if |p 0| < OMA.StripSquareWell.cut then (-2 : ℝ) else 0)| ≤ 2
  split_ifs <;> norm_num

private theorem scalar_same (V W : ℝ → ℝ) (p q : Point 2) (h : V (p 0) = W (q 0)) :
    (scalarStripCoefficients V).sameAt (scalarStripCoefficients W) p q :=
  ⟨fun _ _ => rfl, fun _ => rfl, h⟩

noncomputable def campaignProfiles : CylinderProfiles 1 2 where
  dim_pos := by decide
  count_pos := by decide
  crossSection := stripSection
  localCoefficient i := scalarStripCoefficients (if i=1 then wellV else freeV)
  leftBackground _ := scalarStripCoefficients freeV
  rightBackground _ := scalarStripCoefficients freeV
  period _ := 1
  leftRadius _ := 1
  rightRadius _ := 1
  leftRadius_pos _ := by norm_num
  rightRadius_pos _ := by norm_num
  local_admissible i := by
    split_ifs
    · exact scalar_admissible _ well_bdd
    · exact scalar_admissible _ free_bdd
  left_background_admissible _ := scalar_admissible _ free_bdd
  right_background_admissible _ := scalar_admissible _ free_bdd
  left_periodic _ := ⟨by norm_num, fun _ _ => scalar_same _ _ _ _ rfl⟩
  right_periodic _ := ⟨by norm_num, fun _ _ => scalar_same _ _ _ _ rfl⟩
  left_agreement i p _ hp := by
    apply scalar_same
    split_ifs
    · exact well_tail (by rw [abs_of_neg (by linarith : p 0 < 0)]; linarith)
    · rfl
  right_agreement i p _ hp := by
    apply scalar_same
    split_ifs
    · exact well_tail (hp.le.trans (le_abs_self _))
    · rfl
  matching_origins _ p _ := scalar_same _ _ _ _ rfl

private def distCenters (L : Separation 2) (j : Fin 2) : ℝ := 2 + ((L j true : ℕ) : ℝ) + L j false
private def centerFor (L : Separation 2) : Fin 3 → ℝ := ![-distCenters L 0,0,distCenters L 1]
private def seamFor (L : Separation 2) (j : Fin 2) : ℝ := centerFor L j.castSucc + 1 + L j true

noncomputable def campaignGlue (L : Separation 2) : Gluing campaignProfiles L where
  center := centerFor L
  seam := seamFor L
  next_center j := by
    fin_cases j <;> simp [centerFor,distCenters,campaignProfiles] <;> ring
  seam_eq j := by simp [seamFor,campaignProfiles]
  coefficients := scalarStripCoefficients wellV
  agreement i p _ hlo hhi := by
    change (scalarStripCoefficients wellV).sameAt
      (scalarStripCoefficients (if i=1 then wellV else freeV)) p (along (-centerFor L i) p)
    apply scalar_same
    have hs0 : seamFor L 0 ≤ -1 := by
      simp [seamFor,centerFor,distCenters]
      linarith [Nat.cast_nonneg (α:=ℝ) (L 0 false)]
    have hs1 : 1 ≤ seamFor L 1 := by
      simp [seamFor,centerFor,distCenters]
    fin_cases i
    · have hx := hhi 0 (by decide)
      have hx' : p 0 < -1 := lt_of_lt_of_le hx hs0
      exact well_tail (by rw [abs_of_neg (by linarith : p 0 < 0)]; linarith)
    · simp [centerFor,along]
    · have hx := hlo 1 (by decide)
      exact well_tail ((hs1.trans hx).trans (le_abs_self _))

theorem campaignGlue_middle (L : Separation 2) : (campaignGlue L).center 1 = 0 := rfl

end BorisovGolovina

namespace BorisovGolovina

open Set MeasureTheory Filter Topology
open scoped Real

private theorem campaign_outlet_bounds (L : Separation 2) :
    (campaignGlue L).center 0 - campaignProfiles.leftRadius 0 ≤ -(π / 4) ∧
    π / 4 ≤ (campaignGlue L).center (Fin.last 2) + campaignProfiles.rightRadius (Fin.last 2) := by
  have h01 := (campaignGlue L).next_center 0
  have h12 := (campaignGlue L).next_center 1
  have hm := campaignGlue_middle L
  change (campaignGlue L).center 1 - (campaignGlue L).center 0 =
    1 + 1 + ((L 0 true : ℝ) + (L 0 false : ℝ)) * 1 at h01
  change (campaignGlue L).center (Fin.last 2) - (campaignGlue L).center 1 =
    1 + 1 + ((L 1 true : ℝ) + (L 1 false : ℝ)) * 1 at h12
  change (campaignGlue L).center 0 - 1 ≤ -(π / 4) ∧
    π / 4 ≤ (campaignGlue L).center (Fin.last 2) + 1
  constructor
  · linarith [Real.pi_lt_four, Nat.cast_nonneg (α := ℝ) (L 0 true),
      Nat.cast_nonneg (α := ℝ) (L 0 false)]
  · linarith [Real.pi_lt_four, Nat.cast_nonneg (α := ℝ) (L 1 true),
      Nat.cast_nonneg (α := ℝ) (L 1 false)]

/-- A single middle square well between free profiles gives a uniform bound of one
outgoing resonance value near the embedded energy, for every pair of distances. -/
theorem campaign_uniformlyFinite :
    UniformlyFiniteResonances (n := 2) 3
      (fun L z => ResonanceAt (campaignGlue L) (stripOutletChart 1 zero_lt_one)
        (stripOutletChart 1 zero_lt_one) z) := by
  obtain ⟨radius, hr, hNear⟩ := squareWell_unique_near_three
  apply uniformFinite_of_unique_near 3 hr
  intro L z hz h
  obtain ⟨hzW, u, wLeft, wRight, hU, hU0, hWL, hWR, hLeft, hRight⟩ := h
  obtain ⟨cL, hcL, hL⟩ := hLeft
  obtain ⟨cR, hcR, hR⟩ := hRight
  obtain ⟨hLo, hHi⟩ := campaign_outlet_bounds L
  let BLeft := (campaignGlue L).center 0 - campaignProfiles.leftRadius 0
  let BRight := (campaignGlue L).center (Fin.last 2) + campaignProfiles.rightRadius (Fin.last 2)
  have hRadL := stripOutletChart_leftRadiation (T := 1) (B := BLeft)
    (center := (campaignGlue L).center 0) (z := z) hWL cL hcL hL
  have hRadR := stripOutletChart_rightRadiation (T := 1) (B := BRight)
    (center := (campaignGlue L).center (Fin.last 2)) (z := z) hWR cR hcR hR
  exact hNear z hz u hU hU0 BLeft BRight hLo hHi hRadL hRadR

/-- Counterexample to the necessity conjecture of Borisov and Golovina, arXiv:2008.07289. -/
theorem necessityConjecture_false : ¬ NecessityConjecture := by
  intro h
  have hMain : ∀ᶠ L in (atTop : Filter (Separation 2)), ∀ᶠ E in 𝓝 (3 : ℝ),
      Nonempty (SingularWeyl campaignProfiles.crossSection.cylinder (campaignGlue L).coefficients E) := by
    apply Eventually.of_forall
    intro L
    filter_upwards [Ioi_mem_nhds (by norm_num : (1 : ℝ) < 3)] with E hE
    exact campaign_weyl_well hE
  have hMid : ∃ i : Fin 2, Nonempty (SingularWeyl campaignProfiles.crossSection.cylinder
      (campaignProfiles.rightBackground i.castSucc) 3) :=
    ⟨0, campaign_weyl_free (by norm_num)⟩
  exact (h 1 2 campaignProfiles 3 stripEnergyWindow stripEnergyWindow_open
    three_mem_stripEnergyWindow (stripOutletChart 1 zero_lt_one) (stripOutletChart 1 zero_lt_one)
    campaignGlue hMain hMid) campaign_uniformlyFinite

end BorisovGolovina

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2008_07289.main) :=
  BorisovGolovina.necessityConjecture_false
