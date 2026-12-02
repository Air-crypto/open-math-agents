import OMAStatements.S_arxiv_2002_01790
import Mathlib

namespace OMA.T2002
open MeasureTheory ProbabilityTheory Real Set Filter Topology

lemma ioi_int : ∫ t in Ioi (0:ℝ), t * Real.exp (-(1/2) * t ^ 2) = 1 := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0:ℝ)) (m := 0)
    (f := fun t : ℝ => -Real.exp (-(1/2) * t ^ 2)) (f' := fun t => t * Real.exp (-(1/2) * t ^ 2))
    ?_ ?_ ?_
  · simpa using h
  · intro x _
    have h1 : HasDerivAt (fun t : ℝ => -(1/2) * t ^ 2) (-x) x := by
      have := (hasDerivAt_pow 2 x).const_mul (-(1/2) : ℝ)
      exact this.congr_deriv (by simp)
    exact h1.exp.neg.congr_deriv (by ring)
  · exact (integrable_mul_exp_neg_mul_sq (b := 1/2) (by norm_num)).integrableOn
  · have : Tendsto (fun t : ℝ => Real.exp (-(1/2) * t ^ 2)) atTop (𝓝 0) := by
      apply Real.tendsto_exp_atBot.comp
      exact Tendsto.const_mul_atTop_of_neg (by norm_num) (tendsto_pow_atTop (by norm_num))
    simpa using this.neg

lemma gabs : ∫ x, |x| ∂(gaussianReal 0 1) = Real.sqrt (2 / Real.pi) := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  have e : ∀ x : ℝ, gaussianPDFReal 0 1 x • |x| =
      (fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * (t * Real.exp (-(1/2) * t ^ 2))) |x| := by
    intro x
    simp only [gaussianPDFReal, smul_eq_mul, sq_abs, NNReal.coe_one, mul_one]
    rw [show -(x - 0) ^ 2 / 2 = -(1/2) * x ^ 2 by ring]
    ring
  simp_rw [e]
  have h := integral_comp_abs (f := fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * (t * Real.exp (-(1/2) * t ^ 2)))
  beta_reduce at h
  rw [h, MeasureTheory.integral_const_mul, ioi_int]
  have hp := Real.pi_pos
  rw [show (2 / Real.pi) = (2 * (Real.sqrt (2 * Real.pi))⁻¹) ^ 2 by
    rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]; field_simp]
  rw [Real.sqrt_sq (by positivity)]
  ring

end OMA.T2002

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2002_01790.main := by
  intro F _ _ _ K hK
  obtain ⟨v0, hv0⟩ := exists_ne (0 : F)
  have hv : ‖(‖v0‖⁻¹ : ℝ) • v0‖ = 1 := norm_smul_inv_norm hv0
  set v : F := (‖v0‖⁻¹ : ℝ) • v0 with hvdef
  have h := hK 1 (fun _ _ => v)
  set γ : Measure ℝ := gaussianReal 0 1 with hγ
  haveI : IsProbabilityMeasure γ := by rw [hγ]; infer_instance
  letI u2 : Unique (Fin 1 × Fin 1) := ⟨⟨(0, 0)⟩, fun a => Subsingleton.elim _ _⟩
  have eL : ∫ g, ‖∑ i : Fin 1, ∑ j : Fin 1, g (i, j) • v‖
      ∂(Measure.pi fun _ : Fin 1 × Fin 1 => γ) = ∫ x, |x| ∂γ := by
    have := (measurePreserving_piUnique (fun _ : Fin 1 × Fin 1 => γ)).integral_comp'
      (g := fun x : ℝ => |x|)
    rw [← this]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall (fun g => ?_)
    simp [norm_smul, hv]
    rfl
  have eR : ∫ p, ‖∑ i : Fin 1, ∑ j : Fin 1, (p.1 i * p.2 j) • v‖
      ∂((Measure.pi fun _ : Fin 1 => γ).prod (Measure.pi fun _ : Fin 1 => γ))
      = (∫ x, |x| ∂γ) * ∫ x, |x| ∂γ := by
    have e1 := measurePreserving_piUnique (fun _ : Fin 1 => γ)
    have hprod := e1.prod e1
    have := hprod.integral_comp' (f := MeasurableEquiv.prodCongr (MeasurableEquiv.piUnique fun _ : Fin 1 => ℝ) (MeasurableEquiv.piUnique fun _ : Fin 1 => ℝ)) (g := fun q : ℝ × ℝ => |q.1| * |q.2|)
    rw [← integral_prod_mul (μ := γ) (ν := γ) (fun x : ℝ => |x|) (fun x : ℝ => |x|), ← this]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall (fun p => ?_)
    simp [norm_smul, hv, abs_mul]
    rfl
  rw [eL, eR, OMA.T2002.gabs] at h
  have hp := Real.pi_pos
  have hs : 0 < Real.sqrt (2 / Real.pi) := Real.sqrt_pos.2 (by positivity)
  have ht : Real.sqrt (Real.pi / 2) * Real.sqrt (2 / Real.pi) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [show Real.pi / 2 * (2 / Real.pi) = 1 by field_simp]
    simp
  have h3 : (3:ℝ) < Real.pi := Real.pi_gt_three
  refine ⟨?_, ?_⟩
  · have h1 : Real.sqrt (2 / Real.pi) * Real.sqrt (Real.pi / 2) ≤
        K * (Real.sqrt (2 / Real.pi) * Real.sqrt (2 / Real.pi)) * Real.sqrt (Real.pi / 2) :=
      mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)
    have e1 : Real.sqrt (2 / Real.pi) * Real.sqrt (Real.pi / 2) = 1 := by rw [mul_comm]; exact ht
    have e2 : 1 ≤ K * Real.sqrt (2 / Real.pi) := by
      calc (1:ℝ) = Real.sqrt (2 / Real.pi) * Real.sqrt (Real.pi / 2) := e1.symm
        _ ≤ _ := h1
        _ = K * Real.sqrt (2 / Real.pi) * (Real.sqrt (2 / Real.pi) * Real.sqrt (Real.pi / 2)) := by ring
        _ = _ := by rw [e1, mul_one]
    calc Real.sqrt (Real.pi / 2) = 1 * Real.sqrt (Real.pi / 2) := (one_mul _).symm
      _ ≤ K * Real.sqrt (2 / Real.pi) * Real.sqrt (Real.pi / 2) :=
          mul_le_mul_of_nonneg_right e2 (Real.sqrt_nonneg _)
      _ = K * (Real.sqrt (2 / Real.pi) * Real.sqrt (Real.pi / 2)) := by ring
      _ = K := by rw [e1, mul_one]
  · rw [show (1:ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
