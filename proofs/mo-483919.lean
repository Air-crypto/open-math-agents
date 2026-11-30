import OMAStatements.S_mo_483919
import Mathlib

namespace GaussianNormShift

open MeasureTheory ProbabilityTheory OMA.S_mo_483919 Filter
open scoped Topology

private noncomputable def γ : Measure ℝ := gaussianReal 0 1

local instance : IsProbabilityMeasure γ := by
  unfold γ
  infer_instance

private theorem tilt_gaussian (t : ℝ) :
    gaussianReal t 1 = γ.withDensity (fun z => ENNReal.ofReal (Real.exp (t * z - t ^ 2 / 2))) := by
  rw [γ, gaussianReal_of_var_ne_zero t one_ne_zero,
    gaussianReal_of_var_ne_zero 0 one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  congr 1
  funext z
  rw [Pi.mul_apply]
  simp only [gaussianPDF_def]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

private theorem shift_integral {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (N : (ℝ × E) → ℝ) (hN : Continuous N) (t : ℝ) :
    increment (γ.prod (stdGaussian E)) N (t, 0) =
      (∫ g, Real.exp (t * g.1 - t ^ 2 / 2) * N g ∂(γ.prod (stdGaussian E))) -
        ∫ g, N g ∂(γ.prod (stdGaussian E)) := by
  let μ := γ.prod (stdGaussian E)
  let τ : (ℝ × E) → (ℝ × E) := Prod.map (· + t) id
  have hτ : Measurable τ := by dsimp [τ]; fun_prop
  have hmap : μ.map τ = μ.withDensity
      (fun (g : ℝ × E) => ENNReal.ofReal (Real.exp (t * g.1 - t ^ 2 / 2))) := by
    dsimp only [μ, τ]
    rw [← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id]
    change ((gaussianReal 0 1).map (· + t)).prod (stdGaussian E) = _
    rw [gaussianReal_map_add_const, zero_add, tilt_gaussian,
      prod_withDensity_left (by fun_prop)]
  have hshift : ∀ g : ℝ × E, τ g = g + (t, 0) := by
    intro g
    rcases g with ⟨u, v⟩
    simp [τ, Prod.mk_add_mk]
  unfold increment
  change (∫ g, N (g + (t, 0)) ∂μ) - (∫ g, N g ∂μ) = _
  congr 1
  simp_rw [← hshift]
  rw [← integral_map hτ.aemeasurable hN.aestronglyMeasurable, hmap,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp [μ, smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]

private theorem directional_limit {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (N : (ℝ × E) → ℝ) (hN : IsNorm N) :
    let μ := γ.prod (stdGaussian E)
    Tendsto (fun t : ℝ => increment μ N (t, 0) / t ^ 2)
      (nhdsWithin 0 {0}ᶜ) (𝓝 ((∫ g, (g.1 ^ 2 - 1) * N g ∂μ) / 2)) := by
  let ν := stdGaussian E
  let μ := γ.prod ν
  let F (t : ℝ) (g : ℝ × E) := Real.exp (t * g.1 - t ^ 2 / 2) * N g
  let D (t : ℝ) (g : ℝ × E) := (g.1 - t) * F t g
  let H (t : ℝ) (g : ℝ × E) := ((g.1 - t) ^ 2 - 1) * F t g
  let J (t : ℝ) := ∫ g, F t g ∂μ
  let J' (t : ℝ) := ∫ g, D t g ∂μ
  let p : Seminorm ℝ (ℝ × E) := Seminorm.of N hN.2.2.2.1
    (fun a g => by simpa [Real.norm_eq_abs] using hN.2.2.2.2 a g)
  obtain ⟨C, hC, hnorm⟩ := p.bound_of_continuous_normedSpace hN.1
  let B (g : ℝ × E) := 2 * C * Real.exp (4 * |g.1|) * (1 + ‖g.2‖)
  have hB : Integrable B μ := by
    have hp : Integrable (fun z : ℝ => Real.exp (4 * z)) γ := integrable_exp_mul_gaussianReal 4
    have hm : Integrable (fun z : ℝ => Real.exp (-4 * z)) γ := integrable_exp_mul_gaussianReal (-4)
    have he : Integrable (fun z : ℝ => Real.exp (4 * |z|)) γ := by
      apply (hp.add hm).mono' (by fun_prop)
      apply ae_of_all _
      intro z
      simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rcases le_or_gt 0 z with hz | hz
      · rw [abs_of_nonneg hz]
        linarith [Real.exp_pos (-4 * z)]
      · rw [abs_of_neg hz, mul_neg, ← neg_mul]
        linarith [Real.exp_pos (4 * z)]
    have hv : Integrable (fun v : E => 1 + ‖v‖) ν :=
      (integrable_const 1).add (IsGaussian.integrable_id (μ := ν)).norm
    simpa only [B, μ, mul_assoc] using (he.mul_prod hv).const_mul (2 * C)
  have hb (t : ℝ) (ht : t ∈ Set.Ioo (-1 : ℝ) 1) (g : ℝ × E) :
      ‖F t g‖ ≤ B g ∧ ‖D t g‖ ≤ B g ∧ ‖H t g‖ ≤ B g := by
    let u := Real.exp |g.1|
    let v := 1 + ‖g.2‖
    have hu : 1 ≤ u := Real.one_le_exp (abs_nonneg _)
    have hv : 1 ≤ v := le_add_of_nonneg_right (norm_nonneg _)
    have hz : |g.1| + 1 ≤ u := by exact Real.add_one_le_exp _
    have hn : N g ≤ C * (u * v) := by
      have h := hnorm g
      change N g ≤ C * ‖g‖ at h
      rw [Prod.norm_def, Real.norm_eq_abs] at h
      refine h.trans (mul_le_mul_of_nonneg_left (max_le ?_ ?_) hC.le)
      · exact (by linarith : |g.1| ≤ u).trans (le_mul_of_one_le_right (by positivity) hv)
      · exact (by dsimp [v]; linarith : ‖g.2‖ ≤ v).trans (le_mul_of_one_le_left (by positivity) hu)
    have ht' : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
    have hzt : |g.1 - t| ≤ u := (abs_sub _ _).trans (by linarith)
    have hpow : |(g.1 - t) ^ 2 - 1| ≤ 2 * u ^ 2 := by
      calc
        _ ≤ |(g.1 - t) ^ 2| + |(1 : ℝ)| := abs_sub _ _
        _ = |g.1 - t| ^ 2 + 1 := by simp [abs_pow]
        _ ≤ u ^ 2 + 1 := by gcongr
        _ ≤ _ := by nlinarith
    have he : Real.exp (t * g.1 - t ^ 2 / 2) ≤ u := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ t * g.1 := by nlinarith [sq_nonneg t]
        _ ≤ |t * g.1| := le_abs_self _
        _ = |t| * |g.1| := abs_mul _ _
        _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) ht'
    have hF₀ : 0 ≤ F t g := mul_nonneg (Real.exp_pos _).le (hN.2.1 g)
    have hF : F t g ≤ C * u ^ 2 * v := by
      calc
        _ ≤ u * (C * (u * v)) := mul_le_mul he hn (hN.2.1 g) (by positivity)
        _ = _ := by ring
    have hB' : B g = 2 * C * u ^ 4 * v := by
      dsimp [B, u, v]
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hB']
    simp only [F, D, H, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (hN.2.1 g)]
    change F t g ≤ _ ∧ |g.1 - t| * F t g ≤ _ ∧ |(g.1 - t) ^ 2 - 1| * F t g ≤ _
    have hu2 : u ^ 2 ≤ u ^ 4 := pow_le_pow_right₀ hu (by norm_num)
    have hu3 : u ^ 3 ≤ u ^ 4 := pow_le_pow_right₀ hu (by norm_num)
    have hmain : C * u ^ 4 * v ≤ 2 * C * u ^ 4 * v := by
      have hh : 0 ≤ C * u ^ 4 * v := by positivity
      linarith
    refine ⟨hF.trans ((by gcongr : C * u ^ 2 * v ≤ C * u ^ 4 * v).trans hmain), ?_, ?_⟩
    · calc
        _ ≤ u * (C * u ^ 2 * v) := mul_le_mul hzt hF hF₀ (by positivity)
        _ = C * u ^ 3 * v := by ring
        _ ≤ _ := (by gcongr : C * u ^ 3 * v ≤ C * u ^ 4 * v).trans hmain
    · calc
        _ ≤ (2 * u ^ 2) * (C * u ^ 2 * v) := mul_le_mul hpow hF hF₀ (by positivity)
        _ = _ := by ring
  have hF_meas (t : ℝ) : Continuous (F t) := by
    dsimp [F]
    exact (Real.continuous_exp.comp (((continuous_const : Continuous (fun _ : ℝ × E => t)).mul
      continuous_fst).sub continuous_const)).mul hN.1
  have hD_meas (t : ℝ) : Continuous (D t) :=
    (continuous_fst.sub continuous_const).mul (hF_meas t)
  have hH_meas (t : ℝ) : Continuous (H t) :=
    (((continuous_fst.sub continuous_const).pow 2).sub continuous_const).mul (hF_meas t)
  have hF_diff (t : ℝ) (g : ℝ × E) : HasDerivAt (fun s => F s g) (D t g) t := by
    have hp : HasDerivAt (fun s : ℝ => s * g.1 - s ^ 2 / 2) (g.1 - t) t := by
      convert ((hasDerivAt_id t).mul_const g.1).sub (((hasDerivAt_id t).pow 2).div_const 2) using 1 <;> first | rfl | (simp [id] <;> ring) | ring
    convert hp.exp.mul_const (N g) using 1 <;> first | rfl | (simp [D, F] <;> ring) | ring
  have hD_diff (t : ℝ) (g : ℝ × E) : HasDerivAt (fun s => D s g) (H t g) t := by
    convert ((hasDerivAt_const t g.1).sub (hasDerivAt_id t)).mul (hF_diff t g) using 1 <;> first | rfl | (simp [H, D, id] <;> ring) | ring
  have hJ (t : ℝ) (ht : t ∈ Set.Ioo (-1 : ℝ) 1) : HasDerivAt J (J' t) t := by
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (isOpen_Ioo.mem_nhds ht) (Eventually.of_forall fun s => (hF_meas s).aestronglyMeasurable)
      (hB.mono' (hF_meas t).aestronglyMeasurable (ae_of_all _ fun g => (hb t ht g).1))
      (hD_meas t).aestronglyMeasurable (ae_of_all _ fun g s hs => (hb s hs g).2.1)
      hB (ae_of_all _ fun g s _ => hF_diff s g)).2
  have ht₀ : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
  have hJ' : HasDerivAt J' (∫ g, H 0 g ∂μ) 0 := by
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (isOpen_Ioo.mem_nhds ht₀) (Eventually.of_forall fun s => (hD_meas s).aestronglyMeasurable)
      (hB.mono' (hD_meas 0).aestronglyMeasurable (ae_of_all _ fun g => (hb 0 ht₀ g).2.1))
      (hH_meas 0).aestronglyMeasurable (ae_of_all _ fun g s hs => (hb s hs g).2.2)
      hB (ae_of_all _ fun g s _ => hD_diff s g)).2
  have hJ'₀ : J' 0 = 0 := by
    have hν : ν.map (fun x : E => -x) = ν := by
      exact stdGaussian_map (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E)
    have hγ : γ.map (fun x : ℝ => -x) = γ := by simp [γ, gaussianReal_map_neg]
    have hmap : μ.map (fun g : ℝ × E => -g) = μ := by
      change (γ.prod ν).map (Prod.map (fun x => -x) (fun x => -x)) = _
      rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), hγ, hν]
    have heven (g : ℝ × E) : N (-g) = N g := by
      simpa using hN.2.2.2.2 (-1) g
    have hodd (g : ℝ × E) : D 0 (-g) = -(D 0 g) := by
      simp [D, F, heven]
    have hneg : ∫ g, D 0 (-g) ∂μ = J' 0 := by
      rw [← integral_map (by fun_prop : Measurable (fun g : ℝ × E => -g)).aemeasurable
        (hD_meas 0).aestronglyMeasurable, hmap]
    simp_rw [hodd] at hneg
    rw [integral_neg] at hneg
    change -J' 0 = J' 0 at hneg
    linarith
  have hL : Tendsto (fun t : ℝ => J' t / (2 * t)) (𝓝[≠] 0)
      (𝓝 ((∫ g, H 0 g ∂μ) / 2)) := by
    have h := hJ'.tendsto_slope_zero.div_const 2
    apply h.congr'
    filter_upwards with t
    rw [zero_add, hJ'₀, sub_zero, smul_eq_mul]
    ring
  have hsq : ∀ t : ℝ, HasDerivAt (fun s => s ^ 2) (2 * t) t := by
    intro t
    convert hasDerivAt_pow 2 t using 1 <;> first | rfl | norm_num
  have hJn : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ∈ Set.Ioo (-1 : ℝ) 1 :=
    nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht₀)
  have hne : ∀ᶠ t : ℝ in 𝓝[≠] 0, 2 * t ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero (by norm_num) ht
  have hJ0 : Tendsto (fun t => J t - J 0) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (((hJ 0 ht₀).sub_const (J 0)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have ht20 : Tendsto (fun t : ℝ => t ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (hsq 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h := HasDerivAt.lhopital_zero_nhdsNE (hJn.mono fun t ht => (hJ t ht).sub_const (J 0))
    (Eventually.of_forall hsq) hne hJ0 ht20 hL
  have hJzero : J 0 = ∫ g, N g ∂μ := by simp [J, F]
  have hH0 : (∫ g, H 0 g ∂μ) = ∫ g, (g.1 ^ 2 - 1) * N g ∂μ := by simp [H, F]
  have hshift : ∀ t, increment μ N (t, 0) = J t - J 0 := by
    intro t
    rw [hJzero]
    exact shift_integral N hN.1 t
  simpa [← hshift, hH0] using h

private noncomputable def μ₃ : Measure (ℝ × ℝ × ℝ) := γ.prod (γ.prod γ)

local instance : IsProbabilityMeasure μ₃ := by
  unfold μ₃
  infer_instance

private def maxAxisNorm (M : ℝ) (g : ℝ × ℝ × ℝ) : ℝ :=
  |g.1| + max |g.2.1| (M * |g.2.2|)

private theorem gauge_norm {M : ℝ} (hM : 0 < M) : IsNorm (maxAxisNorm M) := by
  have hpos (g : ℝ × ℝ × ℝ) : 0 ≤ max |g.2.1| (M * |g.2.2|) :=
    (abs_nonneg _).trans (le_max_left _ _)
  refine ⟨by unfold maxAxisNorm; fun_prop, fun g => add_nonneg (abs_nonneg _) (hpos g),
    ?_, ?_, ?_⟩
  · intro g
    constructor
    · intro hg
      have h₁ : g.1 = 0 := abs_eq_zero.mp (by unfold maxAxisNorm at hg; linarith [hpos g, abs_nonneg g.1])
      have h₂ : g.2.1 = 0 := abs_eq_zero.mp (by
        unfold maxAxisNorm at hg
        linarith [le_max_left |g.2.1| (M * |g.2.2|), abs_nonneg g.1, abs_nonneg g.2.1])
      have h₃ : g.2.2 = 0 := abs_eq_zero.mp (by
        have h : M * |g.2.2| ≤ 0 := by
          unfold maxAxisNorm at hg
          linarith [le_max_right |g.2.1| (M * |g.2.2|), abs_nonneg g.1]
        exact le_antisymm (nonpos_of_mul_nonpos_right h hM) (abs_nonneg _))
      exact Prod.ext h₁ (Prod.ext h₂ h₃)
    · rintro rfl
      simp [maxAxisNorm]
  · intro g h
    have h₁ := abs_add_le g.1 h.1
    have h₂ := abs_add_le g.2.1 h.2.1
    have h₃ := mul_le_mul_of_nonneg_left (abs_add_le g.2.2 h.2.2) hM.le
    unfold maxAxisNorm
    change |g.1 + h.1| + max |g.2.1 + h.2.1| (M * |g.2.2 + h.2.2|) ≤ _
    have hm : max |g.2.1 + h.2.1| (M * |g.2.2 + h.2.2|) ≤
        max |g.2.1| (M * |g.2.2|) + max |h.2.1| (M * |h.2.2|) := by
      apply max_le
      · exact h₂.trans (add_le_add (le_max_left _ _) (le_max_left _ _))
      · rw [mul_add] at h₃
        exact h₃.trans (add_le_add (le_max_right _ _) (le_max_right _ _))
    linarith
  · intro a g
    unfold maxAxisNorm
    change |a * g.1| + max |a * g.2.1| (M * |a * g.2.2|) = _
    simp only [abs_mul]
    rw [show M * (|a| * |g.2.2|) = |a| * (M * |g.2.2|) by ring,
      ← mul_max_of_nonneg _ _ (abs_nonneg a), mul_add]

private theorem Gaussian_id : Integrable (fun z : ℝ => z) γ := by
  exact memLp_one_iff_integrable.mp (memLp_id_gaussianReal (μ := 0) (v := 1) 1)

private theorem coordinates :
    Integrable (fun g : ℝ × ℝ × ℝ => g.1) μ₃ ∧
      Integrable (fun g : ℝ × ℝ × ℝ => g.2.1) μ₃ ∧
      Integrable (fun g : ℝ × ℝ × ℝ => g.2.2) μ₃ := by
  exact ⟨(measurePreserving_fst (μ := γ) (ν := γ.prod γ)).integrable_comp_of_integrable Gaussian_id,
    ((measurePreserving_fst (μ := γ) (ν := γ)).comp
        (measurePreserving_snd (μ := γ) (ν := γ.prod γ))).integrable_comp_of_integrable Gaussian_id,
    ((measurePreserving_snd (μ := γ) (ν := γ)).comp
        (measurePreserving_snd (μ := γ) (ν := γ.prod γ))).integrable_comp_of_integrable Gaussian_id⟩

private theorem gaugeInt (M : ℝ) (s : ℝ × ℝ × ℝ) :
    Integrable (fun g => maxAxisNorm M (g + s)) μ₃ := by
  obtain ⟨h₁, h₂, h₃⟩ := coordinates
  have h₁' := (h₁.add (integrable_const s.1)).abs
  have h₂' := (h₂.add (integrable_const s.2.1)).abs
  have h₃' := (h₃.add (integrable_const s.2.2)).abs.const_mul M
  exact h₁'.add (h₂'.sup h₃')

private theorem gauge_increment (M : ℝ) (s : ℝ × ℝ × ℝ) :
    increment μ₃ (maxAxisNorm M) s = ∫ g, (maxAxisNorm M (g + s) - maxAxisNorm M g) ∂μ₃ := by
  rw [integral_sub (gaugeInt M s)]
  · rfl
  · simpa using gaugeInt M 0

private theorem gaussian_neg : γ.map (fun z => -z) = γ := by
  simp [γ, gaussianReal_map_neg]

private theorem first_constant (M t : ℝ) :
    increment μ₃ (maxAxisNorm M) (t, 0, 0) = ∫ z, (|z + t| - |z|) ∂γ := by
  rw [gauge_increment]
  have h : (fun g : ℝ × ℝ × ℝ => maxAxisNorm M (g + (t, 0, 0)) - maxAxisNorm M g) =
      fun g => |g.1 + t| - |g.1| := by
    funext g
    simp [maxAxisNorm]
  rw [h]
  have hp := measurePreserving_fst (μ := γ) (ν := γ.prod γ)
  change (∫ g, (fun z : ℝ => |z + t| - |z|) g.1 ∂(γ.prod (γ.prod γ))) = _
  rw [← integral_map hp.measurable.aemeasurable
    (by fun_prop : Measurable (fun z : ℝ => |z + t| - |z|)).aestronglyMeasurable, hp.map_eq]

private theorem first_positive {t : ℝ} (ht : 0 < t) :
    0 < ∫ z, (|z + t| - |z|) ∂γ := by
  let f := fun z : ℝ => |z + t| - |z|
  have hf : Integrable f γ := ((Gaussian_id.add (integrable_const t)).abs).sub Gaussian_id.abs
  have hneg := (⟨(by fun_prop : Measurable (fun z : ℝ => -z)), gaussian_neg⟩ :
    MeasurePreserving (fun z : ℝ => -z) γ γ)
  have hfneg : Integrable (fun z => f (-z)) γ := hneg.integrable_comp_of_integrable hf
  have hs : ∫ z, f (-z) ∂γ = ∫ z, f z ∂γ :=
    by rw [← integral_map hneg.measurable.aemeasurable (by fun_prop : Measurable f).aestronglyMeasurable, hneg.map_eq]
  have hpoint (z : ℝ) : f z + f (-z) = 2 * max (t - |z|) 0 := by
    dsimp [f]
    by_cases hp : 0 ≤ z
    · by_cases hzt : z ≤ t
      · rw [abs_of_nonneg hp, abs_of_nonneg (by linarith : 0 ≤ z + t),
          abs_of_nonneg (by linarith : 0 ≤ -z + t), abs_neg, abs_of_nonneg hp,
          max_eq_left (by linarith : 0 ≤ t - z)]
        ring
      · rw [abs_of_nonneg hp, abs_of_nonneg (by linarith : 0 ≤ z + t),
          abs_of_nonpos (by linarith : -z + t ≤ 0), abs_neg, abs_of_nonneg hp,
          max_eq_right (by linarith : t - z ≤ 0)]
        ring
    · by_cases hzt : -t ≤ z
      · rw [abs_of_nonpos (by linarith : z ≤ 0), abs_of_nonneg (by linarith : 0 ≤ z + t),
          abs_of_nonneg (by linarith : 0 ≤ -z + t), abs_neg, abs_of_nonpos (by linarith : z ≤ 0),
          max_eq_left (by linarith : 0 ≤ t - -z)]
        ring
      · rw [abs_of_nonpos (by linarith : z ≤ 0), abs_of_nonpos (by linarith : z + t ≤ 0),
          abs_of_nonneg (by linarith : 0 ≤ -z + t), abs_neg, abs_of_nonpos (by linarith : z ≤ 0),
          max_eq_right (by linarith : t - -z ≤ 0)]
        ring
  have hvol : 0 < γ (Set.Ioo (-t) t) := by
    have ht' : -t < t := by linarith
    by_contra! h
    have hac := gaussianReal_absolutelyContinuous' (μ := 0) (v := 1) one_ne_zero
    have hv := hac (show γ (Set.Ioo (-t) t) = 0 from le_antisymm h bot_le)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hv
    linarith
  have hsum : 0 < ∫ z, (f z + f (-z)) ∂γ := by
    change 0 < ∫ z, (f + fun z => f (-z)) z ∂γ
    rw [integral_pos_iff_support_of_nonneg (fun z => by
      change 0 ≤ f z + f (-z)
      rw [hpoint]
      positivity) (hf.add hfneg)]
    refine hvol.trans_le (measure_mono ?_)
    intro z hz
    rw [Function.mem_support, Pi.add_apply, hpoint]
    have hlt : |z| < t := abs_lt.mpr hz
    positivity
  change (0 : ℝ) < ∫ z, f z + f (-z) ∂γ at hsum
  rw [integral_add hf hfneg, hs] at hsum
  change 0 < ∫ z, f z ∂γ
  linarith

private theorem second_nonnegative (M t : ℝ) :
    0 ≤ increment μ₃ (maxAxisNorm M) (0, t, 0) := by
  rw [gauge_increment]
  let d := fun g : ℝ × ℝ × ℝ => maxAxisNorm M (g + (0, t, 0)) - maxAxisNorm M g
  let r : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun g => (g.1, -g.2.1, g.2.2)
  have hr : MeasurePreserving r μ₃ μ₃ := by
    refine ⟨by dsimp [r]; fun_prop, ?_⟩
    change (γ.prod (γ.prod γ)).map (Prod.map id (Prod.map (fun z => -z) id)) = _
    rw [← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id,
      ← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id, gaussian_neg]
    rfl
  have hd : Integrable d μ₃ := (gaugeInt M _).sub (by simpa using gaugeInt M 0)
  have hdr := hr.integrable_comp_of_integrable hd
  change 0 ≤ ∫ g, d g ∂μ₃
  have h : 0 ≤ ∫ g, (d g + d (r g)) ∂μ₃ := by
    apply integral_nonneg
    intro g
    dsimp [d, r, maxAxisNorm]
    simp only [add_zero, abs_neg]
    have hv : 2 * |g.2.1| ≤ |g.2.1 + t| + |-g.2.1 + t| := by
      calc
        _ = |(g.2.1 + t) - (-g.2.1 + t)| := by rw [show (g.2.1 + t) - (-g.2.1 + t) = 2 * g.2.1 by ring, abs_mul]; norm_num
        _ ≤ _ := abs_sub _ _
    have hm : 2 * max |g.2.1| (M * |g.2.2|) ≤
        max |g.2.1 + t| (M * |g.2.2|) + max |-g.2.1 + t| (M * |g.2.2|) := by
      rw [mul_max_of_nonneg _ _ (by norm_num : 0 ≤ (2 : ℝ))]
      apply max_le
      · exact hv.trans (add_le_add (le_max_left _ _) (le_max_left _ _))
      · linarith [le_max_right |g.2.1 + t| (M * |g.2.2|), le_max_right |-g.2.1 + t| (M * |g.2.2|)]
    linarith
  have hdmap : ∫ g, d (r g) ∂μ₃ = ∫ g, d g ∂μ₃ := by
    rw [← integral_map hr.measurable.aemeasurable (by dsimp [d, maxAxisNorm]; fun_prop : Measurable d).aestronglyMeasurable,
      hr.map_eq]
  change (0 : ℝ) ≤ ∫ g, d g + (d ∘ r) g ∂μ₃ at h
  rw [integral_add hd hdr] at h
  change (0 : ℝ) ≤ (∫ g, d g ∂μ₃) + ∫ g, d (r g) ∂μ₃ at h
  rw [hdmap] at h
  linarith

private theorem second_tendsto (t : ℝ) :
    Tendsto (fun n : ℕ => increment μ₃ (maxAxisNorm (n + 1)) (0, t, 0)) atTop (𝓝 0) := by
  simp_rw [gauge_increment]
  let d (n : ℕ) (g : ℝ × ℝ × ℝ) :=
    maxAxisNorm ((n : ℝ) + 1) (g + (0, t, 0)) - maxAxisNorm ((n : ℝ) + 1) g
  change Tendsto (fun n => ∫ g, d n g ∂μ₃) atTop (𝓝 0)
  have hnz : ∀ᵐ g : ℝ × ℝ × ℝ ∂μ₃, g.2.2 ≠ 0 := by
    letI : NullSingletonClass γ := nullSingletonClass_gaussianReal one_ne_zero
    have h : ∀ᵐ z : ℝ ∂γ, z ≠ 0 := by
      rw [ae_iff]
      change γ {z | ¬ z ≠ 0} = 0
      rw [show {z : ℝ | ¬ z ≠ 0} = {0} by ext z; simp]
      exact measure_singleton _
    exact ((measurePreserving_snd (μ := γ) (ν := γ)).comp
      (measurePreserving_snd (μ := γ) (ν := γ.prod γ))).quasiMeasurePreserving.ae h
  have hpoint : ∀ᵐ g ∂μ₃, Tendsto (fun n => d n g) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hnz] with g hg
    have hpos : 0 < |g.2.2| := abs_pos.mpr hg
    apply tendsto_const_nhds.congr'
    obtain ⟨k, hk⟩ := exists_nat_gt (max |g.2.1 + t| |g.2.1| / |g.2.2|)
    filter_upwards [eventually_ge_atTop k] with n hn
    have hnk : (k : ℝ) ≤ n := by exact_mod_cast hn
    have hbound : max |g.2.1 + t| |g.2.1| ≤ ((n : ℝ) + 1) * |g.2.2| :=
      (div_le_iff₀ hpos).mp (by linarith)
    simp only [d, maxAxisNorm, Prod.fst_add, Prod.snd_add, add_zero]
    rw [max_eq_right ((le_max_left _ _).trans hbound),
      max_eq_right ((le_max_right _ _).trans hbound), sub_self]
  have h := tendsto_integral_of_dominated_convergence (μ := μ₃)
    (F := d) (f := fun _ => (0 : ℝ)) (fun _ => |t|)
    (fun n => ((gaugeInt _ _).sub (by simpa using gaugeInt ((n : ℝ) + 1) 0)).aestronglyMeasurable)
    (integrable_const _) ?_ hpoint
  · simpa using h
  · intro n
    apply ae_of_all _
    intro g
    have h₁ := abs_add_le g.2.1 t
    have h₂ : |g.2.1| ≤ |g.2.1 + t| + |t| := by
      simpa using abs_sub (g.2.1 + t) t
    dsimp [d, maxAxisNorm]
    simp only [add_zero, Real.norm_eq_abs]
    rw [abs_le]
    have hb₁ : max |g.2.1 + t| (((n : ℝ) + 1) * |g.2.2|) ≤
        max |g.2.1| (((n : ℝ) + 1) * |g.2.2|) + |t| := by
      apply max_le
      · linarith [le_max_left |g.2.1| (((n : ℝ) + 1) * |g.2.2|)]
      · linarith [le_max_right |g.2.1| (((n : ℝ) + 1) * |g.2.2|), abs_nonneg t]
    have hb₂ : max |g.2.1| (((n : ℝ) + 1) * |g.2.2|) ≤
        max |g.2.1 + t| (((n : ℝ) + 1) * |g.2.2|) + |t| := by
      apply max_le
      · linarith [le_max_left |g.2.1 + t| (((n : ℝ) + 1) * |g.2.2|)]
      · linarith [le_max_right |g.2.1 + t| (((n : ℝ) + 1) * |g.2.2|), abs_nonneg t]
    constructor <;> linarith

end GaussianNormShift

open GaussianNormShift OMA.S_mo_483919 in
theorem OMA.solution : type_of% @OMA.S_mo_483919.main := by
  constructor
  · intro E _ _ _ _ _ N hN
    exact ⟨fun t => shift_integral N hN.1 t, directional_limit N hN⟩
  · intro t K ht hK
    let c := ∫ z, (|z + t| - |z|) ∂γ
    have hc : 0 < c := first_positive ht
    have hsmall := (second_tendsto t).eventually (gt_mem_nhds (div_pos hc hK))
    obtain ⟨n, hn⟩ := hsmall.exists
    let M : ℝ := (n : ℝ) + 1
    have hM : 0 < M := by dsimp [M]; positivity
    refine ⟨maxAxisNorm M, gauge_norm hM, ?_, ?_, ?_, second_nonnegative M t, ?_⟩
    · simp [maxAxisNorm, abs_of_pos ht]
    · simp [maxAxisNorm, abs_of_pos ht, max_eq_left ht.le]
    · change 0 < increment μ₃ (maxAxisNorm M) (t, 0, 0)
      rw [first_constant]
      exact hc
    · change K * increment μ₃ (maxAxisNorm M) (0, t, 0) < increment μ₃ (maxAxisNorm M) (t, 0, 0)
      rw [first_constant]
      have h := (lt_div_iff₀ hK).mp hn
      simpa [mul_comm] using h
