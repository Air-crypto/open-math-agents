import OMAStatements.S_mo_157888
import Mathlib

open Set Filter MeasureTheory Topology
open scoped Real

namespace OMA.S_mo_157888

private noncomputable def kernel (r u : ℝ) := Real.exp (-(u ^ r))
private noncomputable def input : ℝ → ℝ := (Ioi (1 : ℝ)).indicator (fun t => -Real.sin (Real.log t) / t)
private noncomputable def prim (t : ℝ) := Real.cos (Real.log t) - 1
private noncomputable def density (r x v : ℝ) :=
  Real.exp (-v) * (Real.cos (Real.log v / r - Real.log x) - 1)

private theorem input_cont : Continuous input := by
  apply continuous_indicator
  · intro t ht
    rw [frontier_Ioi] at ht
    obtain rfl : t = 1 := ht
    simp
  · rw [closure_Ioi]
    exact ((Real.continuous_sin.comp_continuousOn (Real.continuousOn_log.mono fun t ht =>
      ne_of_gt (lt_of_lt_of_le zero_lt_one ht))).neg).div continuous_id.continuousOn
        (fun t ht => ne_of_gt (lt_of_lt_of_le zero_lt_one ht))

private theorem ker_int {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    IntegrableOn (fun t => kernel r (x * t)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (by norm_num) hr
    (Real.rpow_pos_of_pos hx r)
  apply h.congr_fun _ measurableSet_Ioi
  intro t ht
  simp [kernel, Real.mul_rpow hx.le (mem_Ioi.mp ht).le]

private theorem kernel_ok {r : ℝ} (hr : 0 < r) : IsKernel (kernel r) := by
  refine ⟨(Real.continuous_rpow_const hr.le).neg.rexp.continuousOn, ?_,
    fun _ _ => (Real.exp_pos _).le, ?_, ?_⟩
  · intro a ha b hb hab
    exact Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_rpow ha hab hr.le))
  · simp [kernel, Real.zero_rpow hr.ne']
  · simpa using ker_int hr zero_lt_one

private theorem has_transform {r : ℝ} (hr : 0 < r) : HasTransform (kernel r) input := by
  intro x hx
  apply (ker_int hr hx).mono'
  · exact ((Real.continuous_rpow_const hr.le).neg.rexp.comp (continuous_const.mul continuous_id)
      |>.mul input_cont).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' := mem_Ioi.mp ht
    rw [kernel, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    apply mul_le_of_le_one_right (Real.exp_pos _).le
    by_cases ht1 : t ∈ Ioi (1 : ℝ)
    · rw [input, indicator_of_mem ht1, abs_div, abs_neg, abs_of_pos ht', div_le_one ht']
      exact (Real.abs_sin_le_one _).trans (mem_Ioi.mp ht1).le
    · simp [input, indicator_of_notMem ht1]

private theorem density_int (r x : ℝ) :
    IntegrableOn (density r x) (Ioi 0) := by
  apply ((integrableOn_exp_neg_Ioi 0).const_mul 2).mono'
  · exact ((Real.continuous_exp.comp continuous_neg).measurable.mul
      ((Real.measurable_log.div_const r |>.sub_const (Real.log x)).cos.sub_const 1)).aestronglyMeasurable
  · exact ae_of_all _ fun t => by
      rw [density, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h : |Real.cos (Real.log t / r - Real.log x) - 1| ≤ 2 :=
        abs_le.mpr ⟨by linarith [Real.neg_one_le_cos (Real.log t / r - Real.log x)],
          by linarith [Real.cos_le_one (Real.log t / r - Real.log x)]⟩
      nlinarith [mul_le_mul_of_nonneg_left h (Real.exp_pos (-t)).le]

private theorem transformed {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    transform (kernel r) input x = ∫ v in Ioi (x ^ r), density r x v := by
  let u : ℝ → ℝ := fun t => kernel r (x * t)
  let q : ℝ → ℝ := fun t => r * (x * t) ^ (r - 1) * x
  let du : ℝ → ℝ := fun t => -(u t * q t)
  let dv : ℝ → ℝ := fun t => -Real.sin (Real.log t) / t
  have hu : ∀ t ∈ Ici (1 : ℝ), HasDerivAt u (du t) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hinner : HasDerivAt (fun t => x * t) x t := by
      simpa using (hasDerivAt_id t).const_mul x
    have hp := (Real.hasDerivAt_rpow_const (p := r)
      (Or.inl (ne_of_gt (mul_pos hx ht0)))).comp t hinner
    convert hp.neg.exp using 1
    · rfl
    · change -(Real.exp (-((x * t) ^ r)) * (r * (x * t) ^ (r - 1) * x)) = _
      rw [mul_neg]
      rfl
  have hv : ∀ t ∈ Ici (1 : ℝ), HasDerivAt prim (dv t) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
    unfold prim dv
    rw [div_eq_mul_inv]
    exact (Real.hasDerivAt_log ht0.ne').cos.sub_const 1
  have ul : Tendsto u atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    exact tendsto_neg_atTop_atBot.comp ((tendsto_rpow_atTop hr).comp (tendsto_id.const_mul_atTop hx))
  have hdu : IntegrableOn du (Ioi 1) :=
    integrableOn_Ioi_deriv_of_nonpos' hu
      (fun t ht => neg_nonpos.mpr (mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (mul_nonneg hr.le (Real.rpow_nonneg (mul_nonneg hx.le
          (zero_le_one.trans (mem_Ioi.mp ht).le)) _)) hx.le))) ul
  have huv : IntegrableOn (u * dv) (Ioi (1 : ℝ)) := by
    apply ((has_transform hr x hx).mono_set (Ioi_subset_Ioi zero_le_one)).congr_fun _ measurableSet_Ioi
    intro t ht
    simp [u, dv, input, ht]
  have hdv : IntegrableOn (du * prim) (Ioi (1 : ℝ)) := by
    apply (hdu.norm.const_mul 2).mono'
    · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
      have hq : ContinuousOn q (Ioi 1) :=
        (continuousOn_const.mul ((continuous_const.mul continuous_id).continuousOn.rpow_const
          (fun t ht => Or.inl (ne_of_gt (mul_pos hx (zero_lt_one.trans (mem_Ioi.mp ht))))))).mul
            continuousOn_const
      have hu' : ContinuousOn u (Ioi 1) := fun t ht =>
        (hu t (mem_Ioi.mp ht).le).continuousAt.continuousWithinAt
      have hv' : ContinuousOn prim (Ioi 1) := fun t ht =>
        (hv t (mem_Ioi.mp ht).le).continuousAt.continuousWithinAt
      exact ((hu'.mul hq).neg.mul hv')
    · exact ae_of_all _ fun t => by
        rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs (prim t)]
        have h : |prim t| ≤ 2 := abs_le.mpr ⟨by
          dsimp [prim]; linarith [Real.neg_one_le_cos (Real.log t)], by
          dsimp [prim]; linarith [Real.cos_le_one (Real.log t)]⟩
        exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (mul_comm _ _)
  have bottom : Tendsto (u * prim) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    have h := (((hu 1 self_mem_Ici).continuousAt.mul
      (hv 1 self_mem_Ici).continuousAt).continuousWithinAt :
        ContinuousWithinAt (u * prim) (Ioi 1) 1).tendsto
    simpa [prim] using h
  have top : Tendsto (u * prim) atTop (𝓝 0) := by
    have hlim : Tendsto (fun t => 2 * ‖u t‖) atTop (𝓝 0) := by
      simpa using ul.norm.const_mul 2
    apply squeeze_zero_norm' _ hlim
    exact Eventually.of_forall fun t => by
      rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs (prim t)]
      have h : |prim t| ≤ 2 := abs_le.mpr ⟨by
          dsimp [prim]; linarith [Real.neg_one_le_cos (Real.log t)], by
          dsimp [prim]; linarith [Real.cos_le_one (Real.log t)]⟩
      simpa [mul_comm] using mul_le_mul_of_nonneg_left h (norm_nonneg (u t))
  have hb := integral_Ioi_mul_deriv_eq_deriv_mul
    (fun t ht => hu t (mem_Ioi.mp ht).le) (fun t ht => hv t (mem_Ioi.mp ht).le) huv hdv bottom top
  have hs : (x ^ r) ^ r⁻¹ = x := by
    rw [← Real.rpow_mul hx.le, mul_inv_cancel₀ hr.ne', Real.rpow_one]
  rw [← integral_comp_rpow_Ioi_of_pos' (g := density r x) hr (Real.rpow_nonneg hx.le _), hs]
  simp only [smul_eq_mul]
  have hsc := integral_comp_mul_left_Ioi' (fun v => r * v ^ (r - 1) * density r x (v ^ r)) 1 hx
  simp only [mul_one, smul_eq_mul] at hsc
  rw [← hsc, ← integral_const_mul]
  calc
    _ = ∫ t in Ioi (1 : ℝ), u t * dv t := by
      rw [transform, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      congr 1
      ext t
      by_cases ht : t ∈ Ioi (1 : ℝ)
      · simp [input, u, dv, ht, Ioi_subset_Ioi zero_le_one ht]
      · by_cases ht0 : t ∈ Ioi (0 : ℝ) <;> simp [input, ht, ht0]
    _ = ∫ t in Ioi (1 : ℝ), -(du t * prim t) := by
      rw [hb, integral_neg]
      ring
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have ht0 : 0 < t := zero_lt_one.trans (mem_Ioi.mp ht)
      have hlog : Real.log ((x * t) ^ r) / r - Real.log x = Real.log t := by
        rw [Real.log_rpow (mul_pos hx ht0), mul_div_cancel_left₀ _ hr.ne', Real.log_mul hx.ne' ht0.ne']
        ring
      simp [density, hlog, du, u, kernel, q, prim]
      ring

open Complex

private noncomputable def amplitude (r : ℝ) : ℂ := Gamma (1 + ((1 / r : ℝ) : ℂ) * I)

private theorem full_integral (r x : ℝ) :
    (∫ v in Ioi (0 : ℝ), density r x v) =
      (Complex.exp ((↑(-Real.log x) : ℂ) * I) * amplitude r).re - 1 := by
  let c := Complex.exp ((↑(-Real.log x) : ℂ) * I)
  let b : ℂ := 1 + ((1 / r : ℝ) : ℂ) * I
  let g : ℝ → ℂ := fun t => (Real.exp (-t) : ℂ) * (t : ℂ) ^ (b - 1)
  have hb : 0 < b.re := by simp [b, Complex.mul_re]
  have hg : IntegrableOn g (Ioi 0) := Complex.GammaIntegral_convergent hb
  have hcg := hg.const_mul c
  change _ = (c * amplitude r).re - 1
  have hre : (∫ t in Ioi (0 : ℝ), (c * g t).re) = (∫ t in Ioi (0 : ℝ), c * g t).re :=
    integral_re hcg
  rw [show amplitude r = (∫ t in Ioi (0 : ℝ), g t) from Complex.Gamma_eq_integral hb,
    ← integral_const_mul, ← hre, ← integral_exp_neg_Ioi_zero,
    ← integral_sub (show IntegrableOn (fun t => (c * g t).re) (Ioi 0) volume from Complex.reCLM.integrable_comp hcg) (integrableOn_exp_neg_Ioi 0)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht0 := mem_Ioi.mp ht
  have hp : (t : ℂ) ^ (b - 1) = Complex.exp ((↑(Real.log t / r) : ℂ) * I) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht0.ne'),
      show b - 1 = ((1 / r : ℝ) : ℂ) * I by dsimp [b]; ring,
      ← Complex.ofReal_log ht0.le]
    congr 1
    push_cast
    ring
  have he : c * Complex.exp ((↑(Real.log t / r) : ℂ) * I) =
      Complex.exp ((↑(Real.log t / r - Real.log x) : ℂ) * I) := by
    dsimp [c]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  change density r x t = (c * g t).re - Real.exp (-t)
  rw [show c * g t = (Real.exp (-t) : ℂ) *
      Complex.exp ((↑(Real.log t / r - Real.log x) : ℂ) * I) by
    dsimp [g]; rw [hp, mul_left_comm, he]]
  simp [density, Complex.mul_re, Complex.exp_re, Complex.exp_im, mul_sub]

private theorem integral_error {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    |transform (kernel r) input x - ((∫ v in Ioi (0 : ℝ), density r x v))| ≤
      2 * x ^ r := by
  rw [transformed hr hx]
  have hxr := Real.rpow_pos_of_pos hx r
  have hi := density_int r x
  have hm := (hi.mono_set (Ioc_subset_Ioi_self (b := 0) (a := x ^ r)))
  have hn := hi.mono_set (Ioi_subset_Ioi hxr.le)
  rw [← Ioc_union_Ioi_eq_Ioi hxr.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hm hn]
  rw [sub_add_eq_sub_sub_swap, sub_self, zero_sub]
  rw [abs_neg, ← Real.norm_eq_abs]
  have hbound : ∀ t ∈ Ioc (0 : ℝ) (x ^ r), ‖density r x t‖ ≤ 2 := by
    intro t ht
    rw [density, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1.le)
    have h2 : |Real.cos (Real.log t / r - Real.log x) - 1| ≤ 2 :=
      abs_le.mpr ⟨by linarith [Real.neg_one_le_cos (Real.log t / r - Real.log x)],
        by linarith [Real.cos_le_one (Real.log t / r - Real.log x)]⟩
    exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans (by simpa using h2)
  have h := norm_integral_le_of_norm_le_const (μ := volume.restrict (Ioc (0 : ℝ) (x ^ r)))
    (C := 2) (ae_restrict_iff' measurableSet_Ioc |>.mpr (ae_of_all _ hbound))
  simpa [Real.volume_Ioc, mul_comm, max_eq_left hxr.le, ENNReal.toReal_ofReal hxr.le] using h

private theorem transform_bound {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    |transform (kernel r) input x| ≤ 2 := by
  rw [transformed hr hx, ← Real.norm_eq_abs]
  let s := Ioi (x ^ r)
  have hi := (density_int r x).mono_set (Ioi_subset_Ioi (Real.rpow_nonneg hx.le r))
  have hmaj := (integrableOn_exp_neg_Ioi (x ^ r)).const_mul 2
  calc
    _ ≤ ∫ v in s, ‖density r x v‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ v in s, 2 * Real.exp (-v) := by
      refine setIntegral_mono_on hi.norm hmaj measurableSet_Ioi fun v _ => ?_
      rw [density, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have h : |Real.cos (Real.log v / r - Real.log x) - 1| ≤ 2 :=
        abs_le.mpr ⟨by linarith [Real.neg_one_le_cos (Real.log v / r - Real.log x)],
          by linarith [Real.cos_le_one (Real.log v / r - Real.log x)]⟩
      simpa [mul_comm] using mul_le_mul_of_nonneg_left h (Real.exp_pos (-v)).le
    _ = 2 * Real.exp (-(x ^ r)) := by rw [integral_const_mul, integral_exp_neg_Ioi]
    _ ≤ 2 := by
      have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg hx.le r))
      linarith


open scoped ComplexConjugate

private theorem gamma_norm {y : ℝ} (hy : 0 < y) :
    ‖Gamma (1 + (y : ℂ) * I)‖ ^ 2 = Real.pi * y / Real.sinh (Real.pi * y) := by
  let z : ℂ := (y : ℂ) * I
  have hz : z ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hy.ne') I_ne_zero
  have hz_norm : ‖z‖ = y := by simp [z, abs_of_pos hy]
  have hc : conj (1 + z) = 1 - z := by simp [z, sub_eq_add_neg]
  have hg := congrArg norm (Gamma_mul_Gamma_one_sub z)
  have hsin : Complex.sin ((Real.pi : ℂ) * z) =
      (Real.sinh (Real.pi * y) : ℂ) * I := by
    rw [show (Real.pi : ℂ) * z = ((Real.pi * y : ℝ) : ℂ) * I by simp [z, mul_assoc],
      Complex.sin_mul_I, Complex.ofReal_sinh]
  have hsinh := Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hy)
  rw [norm_mul, norm_div, hsin, norm_mul, norm_I, mul_one, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hsinh, ← hc, Gamma_conj, norm_conj] at hg
  have hr := congrArg norm (Gamma_add_one z hz)
  rw [norm_mul, hz_norm, add_comm z 1] at hr
  calc
    _ = (y * ‖Gamma z‖) * ‖Gamma (1 + z)‖ := by
      change ‖Gamma (1 + z)‖ ^ 2 = _
      rw [pow_two, ← hr]
    _ = Real.pi * y / Real.sinh (Real.pi * y) := by rw [mul_assoc, hg]; ring

private theorem amp_lt : ‖amplitude 1‖ < ‖amplitude 2‖ := by
  have h1 := gamma_norm (y := 1) zero_lt_one
  have h2 := gamma_norm (y := 1 / 2) (by norm_num)
  have hsq : ‖amplitude 1‖ ^ 2 < ‖amplitude 2‖ ^ 2 := by
    unfold amplitude
    norm_num only [div_one] at h1 ⊢
    rw [h1, h2, show Real.pi * 1 = 2 * (Real.pi * (1 / 2)) by ring,
      Real.sinh_two_mul]
    let t := Real.pi * (1 / 2)
    have ht : 0 < t := by dsimp [t]; positivity
    have hs := Real.sinh_pos_iff.mpr ht
    have hc := Real.one_lt_cosh.mpr ht.ne'
    change 2 * t / (2 * Real.sinh t * Real.cosh t) < t / Real.sinh t
    rw [div_lt_div_iff₀ (by positivity) hs]
    nlinarith [mul_pos (mul_pos ht hs) (sub_pos.mpr hc)]
  by_contra! hh
  exact (not_lt_of_ge (pow_le_pow_left₀ (norm_nonneg _) hh 2)) hsq


private theorem liminf_formula {r : ℝ} (hr : 0 < r) :
    Filter.liminf (transform (kernel r) input) (𝓝[>] (0 : ℝ)) = -‖amplitude r‖ - 1 := by
  let F := transform (kernel r) input
  let A := amplitude r
  let L := -‖A‖ - 1
  let phase : ℝ → ℝ := fun x => (Complex.exp ((↑(-Real.log x) : ℂ) * I) * A).re - 1
  have hh (x : ℝ) (hx : 0 < x) : |F x - phase x| ≤ 2 * x ^ r := by
    simpa only [F, A, phase, full_integral] using integral_error hr hx
  have hphase (x : ℝ) : phase x = ‖A‖ * Real.cos (A.arg - Real.log x) - 1 := by
    have he : (Complex.exp ((↑(-Real.log x) : ℂ) * I) * A) =
        (‖A‖ : ℂ) * Complex.exp ((↑(A.arg - Real.log x) : ℂ) * I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I A]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    change (Complex.exp ((↑(-Real.log x) : ℂ) * I) * A).re - 1 = _
    rw [he]
    simp [Complex.mul_re, Complex.exp_re]
  have hxpos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have hbb : (𝓝[>] (0 : ℝ)).IsBoundedUnder (· ≥ ·) F :=
    ⟨-2, hxpos.mono fun x hx => (abs_le.mp (transform_bound hr hx)).1⟩
  have hba : (𝓝[>] (0 : ℝ)).IsBoundedUnder (· ≤ ·) F :=
    ⟨2, hxpos.mono fun x hx => (abs_le.mp (transform_bound hr hx)).2⟩
  have lim_aux : ∀ {ι : Type} {l : Filter ι} {v : ι → ℝ},
      Tendsto v l (𝓝 0) → Tendsto (fun i => 2 * v i ^ r) l (𝓝 0) := by
    intro ι l v hv
    have hp := ((Real.continuous_rpow_const hr.le).continuousAt.tendsto.comp hv).const_mul 2
    simpa [Real.zero_rpow hr.ne'] using hp
  change Filter.liminf F (𝓝[>] 0) = L
  apply le_antisymm
  · let v : ℕ → ℝ := fun n => Real.exp (A.arg - Real.pi - 2 * Real.pi * n)
    have vpos (n : ℕ) : 0 < v n := Real.exp_pos _
    have vt0 : Tendsto v atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have h := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
        (show 0 < 2 * Real.pi by positivity)
      simpa only [sub_eq_add_neg, Function.comp_def] using tendsto_atBot_add_const_left _ (A.arg - Real.pi)
        (tendsto_neg_atTop_atBot.comp h)
    have vt : Tendsto v atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨vt0, Eventually.of_forall vpos⟩
    have hvphase (n : ℕ) : phase (v n) = L := by
      rw [hphase]
      unfold v L
      rw [Real.log_exp, show A.arg - (A.arg - Real.pi - 2 * Real.pi * (n : ℝ)) =
        Real.pi + n * (2 * Real.pi) by ring,
        Real.cos_add_nat_mul_two_pi, Real.cos_pi]
      simp
    have hdiff : Tendsto (fun n => F (v n) - L) atTop (𝓝 0) := by
      apply squeeze_zero_norm' _ (lim_aux vt0)
      exact Eventually.of_forall fun n => by simpa only [Real.norm_eq_abs, hvphase] using hh (v n) (vpos n)
    have hvF : Tendsto (F ∘ v) atTop (𝓝 L) := by
      simpa [Function.comp_def] using hdiff.add_const L
    have hcb : (Filter.map v atTop).IsCoboundedUnder (· ≥ ·) F :=
      (hba.mono vt).isCoboundedUnder_ge
    exact (vt.liminf_le_liminf_comp hcb hbb).trans_eq hvF.liminf_eq
  · apply le_of_forall_pos_le_add
    intro ε hε
    have hsmall : ∀ᶠ x : ℝ in 𝓝[>] 0, 2 * x ^ r < ε :=
      (lim_aux (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)).eventually
        (gt_mem_nhds hε)
    have hh' : L - ε ≤ Filter.liminf F (𝓝[>] 0) := by
      apply le_liminf_of_le hba.isCoboundedUnder_ge
      filter_upwards [hxpos, hsmall] with x hx hs
      have hl : L ≤ phase x := by
        rw [hphase]
        dsimp [L]
        nlinarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (A.arg - Real.log x))
          (norm_nonneg A)]
      linarith [(abs_le.mp (hh x hx)).1]
    linarith

private theorem literal_kernels :
    kernel 1 = (fun u => Real.exp (-u)) ∧
    kernel 2 = (fun u : ℝ => Real.exp (-(u ^ (2 : ℕ)))) := by
  constructor
  · funext u
    simp [kernel]
  · funext u
    rw [kernel, ← Real.rpow_natCast]
    norm_num

end OMA.S_mo_157888

/-- Even the two specified kernels give unequal lower limits on the same continuous input. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157888.main) := by
  open OMA.S_mo_157888 in
  intro h
  have hf := h (kernel 1) (kernel 2) input (kernel_ok zero_lt_one) (kernel_ok two_pos)
    input_cont.continuousOn (input_cont.continuousOn.locallyIntegrableOn measurableSet_Ioi)
    (has_transform zero_lt_one) (has_transform two_pos)
    ⟨2, fun _ => transform_bound zero_lt_one⟩ ⟨2, fun _ => transform_bound two_pos⟩
  rw [liminf_formula zero_lt_one, liminf_formula two_pos] at hf
  linarith [amp_lt]
