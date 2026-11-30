import OMAStatements.S_mo_464624
import Mathlib

namespace EntropyMoments
open MeasureTheory Set Filter OMA.S_mo_464624
open scoped Topology Interval

private lemma kernel_cont : Continuous kernel := by
  unfold kernel
  exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
    (Real.continuous_exp.comp (Real.continuous_mul_log.add (Real.continuous_mul_log.comp
      (continuous_const.sub continuous_id))))

private lemma mixed_swap (p q : ℕ) : mixed p q = mixed q p := by
  let f (x y : ℝ) := x^p * y^q * kernel (x*y)
  have hc : Continuous f.uncurry := ((continuous_fst.pow _).mul (continuous_snd.pow _)).mul
    (kernel_cont.comp (continuous_fst.mul continuous_snd))
  have h := (hc.continuousOn.integrableOn_compact (μ := volume)
    ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod (isCompact_Icc (a := (0:ℝ)) (b := 1))))
  change (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, f x y) = _
  rw [intervalIntegral_intervalIntegral_swap (h.mono_set (by
    simp only [uIoc_of_le zero_le_one]
    exact Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))]
  unfold f mixed
  simp only [mul_comm]

private lemma above (q k : ℕ) : mixed (q+k+1) q = divided (q+k+1) q := by
  let f (t : ℝ) := t^q * kernel t
  let F (x : ℝ) := ∫ t in (0:ℝ)..x, f t
  have hf : Continuous f := (continuous_id.pow _).mul kernel_cont
  have hd (x : ℝ) : HasDerivAt F (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable ..)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hinner (x : ℝ) : (∫ y in (0:ℝ)..1, x^(q+k+1)*y^q*kernel (x*y)) = x^k * F x := by
    calc
      _ = ∫ y in (0:ℝ)..1, (x^k*x) * f (x*y) := by
        apply intervalIntegral.integral_congr
        intro y _
        simp only [f, mul_pow, pow_succ, pow_add]
        ring
      _ = x^k * (x • ∫ y in (0:ℝ)..1, f (x*y)) := by
        rw [intervalIntegral.integral_const_mul]
        simp [mul_assoc]
      _ = _ := by rw [intervalIntegral.smul_integral_comp_mul_left]; simp [F]
  have H := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (u := fun x : ℝ => x^(k+1)) (v := F)
    (u' := fun x : ℝ => (k+1:ℝ)*x^k) (v' := f)
    ((continuous_id.pow _).continuousOn) ((continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).continuousOn)
    (fun x _ => by simpa using (hasDerivAt_pow (k+1) x))
    (fun x _ => hd x) ((continuous_const.mul (continuous_id.pow _)).intervalIntegrable ..)
    (hf.intervalIntegrable ..)
  have hleft : (∫ x in (0:ℝ)..1, x^(k+1)*f x) = moment (q+k+1) := by
    apply intervalIntegral.integral_congr
    intro x _
    simp only [f, pow_add, pow_one]
    ring
  rw [hleft] at H
  simp only [one_pow, one_mul, zero_pow (Nat.succ_ne_zero k), zero_mul, sub_zero] at H
  have hright : (∫ x in (0:ℝ)..1, (↑k+1)*x^k*F x) =
      (k+1:ℝ) * mixed (q+k+1) q := by
    unfold mixed
    simp_rw [hinner]
    rw [← intervalIntegral.integral_const_mul]
    simp only [mul_assoc]
  rw [hright] at H
  change moment (q+k+1) = moment q - _ at H
  unfold divided
  push_cast
  apply (eq_div_iff (by linarith : (q:ℝ)+k+1-q ≠ 0)).2
  linarith

private lemma off (p q : ℕ) (hpq : p ≠ q) : mixed p q = divided p q := by
  rcases lt_or_gt_of_ne hpq with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt h)
    rw [mixed_swap, show k + (p+1) = p+k+1 by omega, above]
    unfold divided
    rw [← neg_div_neg_eq]
    simp only [neg_sub]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt h)
    rw [show k + (q+1) = q+k+1 by omega, above]

private noncomputable def weight (p : ℕ) (x : ℝ) : ℝ :=
  ∫ y in (0:ℝ)..1, y^p * kernel (x*y)

private lemma weight_cont (p : ℕ) : Continuous (weight p) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x y : ℝ => y^p * kernel (x*y))
    ((continuous_snd.pow p).mul (kernel_cont.comp (continuous_fst.mul continuous_snd))) _ _

private lemma as_weight (a p : ℕ) : mixed a p = ∫ x in (0:ℝ)..1, x^a * weight p x := by
  unfold mixed weight
  simp_rw [mul_assoc, intervalIntegral.integral_const_mul]

private lemma differences (p j i : ℕ) :
    difference (fun i => divided (p+1+i) p) j i =
      ∫ x in (0:ℝ)..1, x^(p+1+i) * (1-x)^j * weight p x := by
  induction j generalizing i with
  | zero =>
    simp only [difference, pow_zero, mul_one]
    rw [← off (p+1+i) p (by omega), as_weight]
  | succ j ih =>
    simp only [difference, ih]
    rw [← intervalIntegral.integral_sub]
    · apply intervalIntegral.integral_congr
      intro x _
      simp only [pow_add, pow_succ]
      ring
    all_goals apply Continuous.intervalIntegrable
    all_goals exact (((continuous_id.pow _).mul ((continuous_const.sub continuous_id).pow _)).mul
      (weight_cont _))

private lemma geometric (p : ℕ) (w x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) :
    HasSum (fun j : ℕ => x^(p+1) * (1-x)^j * w) (x^p*w) := by
  have h := ((hasSum_geometric_of_lt_one (sub_nonneg.mpr hx.2)
    (show 1-x < 1 by linarith [hx.1])).mul_left (x^(p+1))).mul_right w
  rw [show 1-(1-x) = x by ring, pow_succ, mul_inv_cancel_right₀ hx.1.ne'] at h
  exact h

private lemma diagonal (p : ℕ) : HasSum
    (fun j => difference (fun i => divided (p+1+i) p) j 0) (mixed p p) := by
  simp_rw [differences, Nat.add_zero, as_weight]
  let b (j : ℕ) (x : ℝ) := x^(p+1) * (1-x)^j * |weight p x|
  have hb (x : ℝ) (hx : x ∈ Ι (0:ℝ) 1) :
      HasSum (fun j => b j x) (x^p * |weight p x|) :=
    geometric p _ x (by simpa only [uIoc_of_le zero_le_one] using hx)
  apply intervalIntegral.hasSum_integral_of_dominated_convergence b
  · intro j
    exact ((((continuous_id.pow _).mul ((continuous_const.sub continuous_id).pow _)).mul
      (weight_cont p)).aestronglyMeasurable)
  · intro j
    filter_upwards with x hx
    rw [uIoc_of_le zero_le_one] at hx
    simp only [b, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hx.1.le,
      abs_of_nonneg (sub_nonneg.mpr hx.2)]
    exact le_rfl
  · exact ae_of_all _ fun x hx => (hb x hx).summable
  · apply (((continuous_id.pow p).mul (weight_cont p).abs).intervalIntegrable (0:ℝ) 1).congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_uIoc (a := (0:ℝ)) (b := 1))] with x hx
    exact (hb x hx).tsum_eq.symm
  · exact ae_of_all _ fun x hx => geometric p _ x (by simpa only [uIoc_of_le zero_le_one] using hx)

end EntropyMoments

theorem OMA.solution : type_of% @OMA.S_mo_464624.main :=
  ⟨fun p q _ _ h => EntropyMoments.off p q h, fun p _ => EntropyMoments.diagonal p⟩
