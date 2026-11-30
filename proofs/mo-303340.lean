import OMAStatements.S_mo_303340
import Mathlib

open Set Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace

namespace OMA.S_mo_303340

private abbrev H := lp (fun _ : ℕ => ℝ) 2
private abbrev Line := EuclideanSpace ℝ (Fin 1)
private noncomputable abbrev Target := Lp ℝ ∞ (volume : Measure Line)

private noncomputable def basisVec (n : ℕ) : H := lp.single 2 n 1
private noncomputable def witnessVec (n : ℕ) : H := basisVec 0 + basisVec (n+1)

private theorem unit_inner (n : ℕ) (x : H) : ⟪basisVec n, x⟫_ℝ = x n := by
  simp [basisVec, lp.inner_single_left, RCLike.inner_apply]

private theorem basis_norm (n : ℕ) : ‖basisVec n‖ = 1 := by
  rw [basisVec, lp.norm_single (by norm_num)]
  norm_num

private theorem witness_inner_self (n : ℕ) : ⟪witnessVec n, witnessVec n⟫_ℝ = 2 := by
  unfold witnessVec
  rw [inner_add_left, unit_inner, unit_inner]
  norm_num [basisVec]

private theorem witness_norm (n : ℕ) : ‖witnessVec n‖ = Real.sqrt 2 := by
  rw [← Real.sqrt_sq (norm_nonneg (witnessVec n)), ← real_inner_self_eq_norm_sq,
    witness_inner_self]

private noncomputable def coord (z : Line) : ℝ := z 0

private theorem continuous_coord : Continuous coord := PiLp.continuous_apply _ _ _

private noncomputable def row (x : H) (z : Line) : ℝ :=
  ⟪witnessVec ⌊coord z⌋₊, x⟫_ℝ

private theorem row_measurable (x : H) : Measurable (row x) :=
  (measurable_of_countable (fun n : ℕ => ⟪witnessVec n, x⟫_ℝ)).comp
    (Nat.measurable_floor.comp continuous_coord.measurable)

private theorem row_bound (x : H) (z : Line) : ‖row x z‖ ≤ Real.sqrt 2 * ‖x‖ := by
  unfold row
  rw [← witness_norm ⌊coord z⌋₊]
  exact norm_inner_le_norm _ _

private theorem row_mem (x : H) : MemLp (row x) ∞ (volume : Measure Line) :=
  memLp_top_of_bound (row_measurable x).aestronglyMeasurable _
    (Eventually.of_forall (row_bound x))

private noncomputable def rowLinear : H →ₗ[ℝ] Target where
  toFun x := (row_mem x).toLp (row x)
  map_add' x y := by
    have he : row (x+y) = row x + row y := by
      funext z
      exact inner_add_right _ _ _
    trans ((row_mem x).add (row_mem y)).toLp (row x + row y)
    · exact MemLp.toLp_congr _ _ (Eventually.of_forall fun z => congrFun he z)
    · exact MemLp.toLp_add _ _
  map_smul' c x := by
    have he : row (c • x) = c • row x := by
      funext z
      exact real_inner_smul_right _ _ _
    trans ((row_mem x).const_smul c).toLp (c • row x)
    · exact MemLp.toLp_congr _ _ (Eventually.of_forall fun z => congrFun he z)
    · exact MemLp.toLp_const_smul _ _

private theorem rowLinear_bound {x : H} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ z, ‖row x z‖ ≤ B) : ‖rowLinear x‖ ≤ B := by
  change ‖(row_mem x).toLp (row x)‖ ≤ _
  rw [Lp.norm_toLp, eLpNorm_exponent_top]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall h))).trans_eq
      (ENNReal.toReal_ofReal hB)

private noncomputable def operator : H →L[ℝ] Target :=
  rowLinear.mkContinuous (Real.sqrt 2) fun x =>
    rowLinear_bound (by positivity) (row_bound x)

private theorem operator_apply (x : H) : operator x = rowLinear x := rfl

private theorem operator_upper : ‖operator‖ ≤ Real.sqrt 2 :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

private theorem witness_image_lower (n : ℕ) : 2 ≤ ‖operator (witnessVec n)‖ := by
  let S := coord ⁻¹' Ioo (n : ℝ) ((n : ℝ)+1)
  have hs : IsOpen S := isOpen_Ioo.preimage continuous_coord
  have hne : S.Nonempty := by
    refine ⟨WithLp.toLp 2 (fun _ : Fin 1 => (n : ℝ)+1/2), ?_⟩
    change (n : ℝ) < (n : ℝ)+1/2 ∧ (n : ℝ)+1/2 < (n : ℝ)+1
    constructor <;> linarith
  have hS : (volume : Measure Line) S ≠ 0 := hs.measure_ne_zero _ hne
  have hev : ∀ᵐ z ∂(volume : Measure Line), ‖row (witnessVec n) z‖ₑ ≤
      eLpNormEssSup (row (witnessVec n)) volume := ae_le_eLpNormEssSup
  obtain ⟨z,hz,hzle⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hS
    (ae_restrict_of_ae hev)
  have hfloor : ⌊coord z⌋₊ = n := by
    change coord z ∈ Ioo (n : ℝ) ((n : ℝ)+1) at hz
    exact (Nat.floor_eq_iff (Nat.cast_nonneg n |>.trans hz.1.le)).mpr ⟨hz.1.le,hz.2⟩
  rw [row, hfloor, witness_inner_self, ← ofReal_norm] at hzle
  have hf := (row_mem (witnessVec n)).eLpNorm_lt_top.ne
  rw [eLpNorm_exponent_top] at hf
  have h := ENNReal.toReal_mono hf hzle
  rw [operator_apply]
  change _ ≤ ‖(row_mem (witnessVec n)).toLp (row (witnessVec n))‖
  rw [Lp.norm_toLp, eLpNorm_exponent_top]
  simpa using h

private theorem operator_norm : ‖operator‖ = Real.sqrt 2 := by
  have hp : 0 < Real.sqrt (2 : ℝ) := by positivity
  have ht := ContinuousLinearMap.le_opNorm operator (witnessVec 0)
  rw [witness_norm] at ht
  apply le_antisymm operator_upper
  apply (le_of_mul_le_mul_right ?_ hp)
  rw [Real.mul_self_sqrt (by norm_num)]
  exact (witness_image_lower 0).trans ht

private theorem witnesses_norming (n : ℕ) : ‖operator (witnessVec n)‖ =
    ‖operator‖ * ‖witnessVec n‖ := by
  refine le_antisymm (ContinuousLinearMap.le_opNorm _ _) ?_
  rw [operator_norm, witness_norm, Real.mul_self_sqrt (by norm_num)]
  exact witness_image_lower n

private theorem limit_not_norming : ‖operator (basisVec 0)‖ ≠ ‖operator‖ * ‖basisVec 0‖ := by
  have h : ‖operator (basisVec 0)‖ ≤ 1 := by
    rw [operator_apply]
    apply rowLinear_bound zero_le_one
    intro z
    unfold row witnessVec
    rw [inner_add_left, unit_inner, unit_inner]
    simp [basisVec]
  rw [operator_norm, basis_norm, mul_one]
  intro he
  rw [he] at h
  have hsq := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
  nlinarith [Real.sqrt_nonneg (2 : ℝ)]

private theorem separable_hilbert : TopologicalSpace.SeparableSpace H := by
  let S := Submodule.span ℚ (Set.range basisVec)
  have hcount : Countable S := by dsimp [S]; infer_instance
  refine ⟨⟨S, Set.countable_coe_iff.mp hcount, ?_⟩⟩
  intro x
  have hsingle (i : ℕ) : lp.single 2 i (x i) ∈ S.topologicalClosure := by
    let f : ℝ → H := fun r => r • basisVec i
    have hcont : Continuous f := continuous_id.smul continuous_const
    have hmap : f '' Set.range ((↑) : ℚ → ℝ) ⊆ S := by
      rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
      change (q : ℝ) • basisVec i ∈ S
      rw [Rat.cast_smul_eq_qsmul ℝ]
      exact S.smul_mem q (Submodule.subset_span ⟨i, rfl⟩)
    have hr : f (x i) ∈ closure (S : Set H) :=
      closure_mono hmap
        (image_closure_subset_closure_image hcont ⟨x i, Rat.denseRange_cast (x i), rfl⟩)
    have hf : f (x i) = lp.single 2 i (x i) := by
      change (x i) • lp.single (E := fun _ : ℕ => ℝ) 2 i 1 = lp.single (E := fun _ : ℕ => ℝ) 2 i (x i)
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [hf] at hr
    exact hr
  exact S.isClosed_topologicalClosure.mem_of_tendsto
    (lp.hasSum_single ENNReal.ofNat_ne_top x).tendsto_sum_nat
    (Eventually.of_forall fun n => S.topologicalClosure.sum_mem fun i _ => hsingle i)

private theorem weak_convergence :
    Tendsto (fun n => toWeakSpace ℝ H (witnessVec n)) atTop
      (𝓝 (toWeakSpace ℝ H (basisVec 0))) := by
  have hinj : Function.Injective (topDualPairing ℝ H).flip := by
    intro a b h
    by_contra hne
    obtain ⟨f, hf⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ) hne
    exact hf (DFunLike.congr_fun h f)
  apply (WeakBilin.tendsto_iff_forall_eval_tendsto (B := (topDualPairing ℝ H).flip) hinj).mpr
  intro f
  change Tendsto (fun n => f (witnessVec n)) atTop (𝓝 (f (basisVec 0)))
  obtain ⟨x, hx⟩ := (InnerProductSpace.toDual ℝ H).surjective f
  have hf (i : ℕ) : f (basisVec i) = x i := by
    rw [← hx, InnerProductSpace.toDual_apply_apply, real_inner_comm, unit_inner]
  have hsum : Summable (fun n : ℕ => (x n)^2) := by
    simpa [Real.rpow_natCast, Real.norm_eq_abs, sq_abs] using
      (lp.memℓp x).summable (show 0 < (2 : ℝ≥0∞).toReal by norm_num)
  have hsq : Tendsto (fun n : ℕ => (x n)^2) atTop (𝓝 0) := by
    simpa only [Nat.cofinite_eq_atTop] using hsum.tendsto_cofinite_zero
  have hn : Tendsto (fun n : ℕ => ‖x n‖) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
  have h := tendsto_zero_iff_norm_tendsto_zero.mpr hn
  have hh := (h.comp (tendsto_add_atTop_nat 1)).const_add (f (basisVec 0))
  simpa [Function.comp_def, witnessVec, map_add, hf] using hh

end OMA.S_mo_303340

open OMA.S_mo_303340 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_303340.main) := by
  intro h
  let _ := separable_hilbert
  let _ : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
  have hc := h H 1 ∞ one_pos le_top operator
  obtain ⟨x, hx, he⟩ := hc.mem_of_tendsto weak_convergence
    (Eventually.of_forall fun n => ⟨witnessVec n, witnesses_norming n, rfl⟩)
  have hxb := (toWeakSpace ℝ H).injective he
  subst x
  exact limit_not_norming hx
