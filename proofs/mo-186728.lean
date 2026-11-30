import OMAStatements.S_mo_186728
import Mathlib

namespace McDiarmidCenteredNorm

open MeasureTheory
open scoped ENNReal

private theorem two_point_counterexample :
    ¬ (type_of% @OMA.S_mo_186728.main) := by
  intro h
  let μ₀ : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  letI : IsProbabilityMeasure μ₀ := ⟨by simpa [μ₀] using (ENNReal.add_halves (1 : ℝ≥0∞))⟩
  let value (b : Bool) : ℝ := if b then 1 else -1
  let f (x : Fin 1 → Bool) : ℝ := value (x 0)
  let μ : Fin 1 → Measure Bool := fun _ => μ₀
  have hf : StronglyMeasurable f := StronglyMeasurable.of_discrete
  have hval : Measurable value := StronglyMeasurable.of_discrete.measurable
  have hμ₀ : ∫ b, value b ∂μ₀ = 0 := by
    unfold μ₀
    have hi (b : Bool) : Integrable value
        ((1 / 2 : ℝ≥0∞) • Measure.dirac b) :=
      (integrable_dirac (by finiteness)).smul_measure (by finiteness)
    rw [integral_add_measure (hi false) (hi true), integral_smul_measure, integral_smul_measure]
    norm_num [integral_dirac, value]
  have hμ : ∫ x, f x ∂(Measure.pi μ) = 0 := by
    have hp := measurePreserving_funUnique μ₀ (Fin 1)
    have he : ∫ x, value (MeasurableEquiv.funUnique (Fin 1) Bool x) ∂(Measure.pi μ) =
        ∫ b, value b ∂μ₀ := hp.integral_comp' value
    exact he.trans hμ₀
  have hb : ∀ (x : Fin 1 → Bool) (i : Fin 1) (y : Bool),
      ‖f x - f (Function.update x i y)‖ ≤ (fun _ : Fin 1 => (2 : ℝ)) i := by
    intro x i y
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    cases hx : x 0 <;> cases y <;> norm_num [f, value, hx]
  have he := h 1 Bool μ (fun _ => inferInstanceAs (IsProbabilityMeasure μ₀))
    ℝ f (fun _ => 2) hf hb (1 / 2) (by norm_num)
  rw [hμ] at he
  have hs : {x : Fin 1 → Bool | 1 / 2 < ‖f x - (0 : ℝ)‖} = Set.univ := by
    ext x
    cases hx : x 0 <;> norm_num [f, value, hx]
  rw [hs] at he
  letI (i : Fin 1) : IsProbabilityMeasure (μ i) := inferInstanceAs (IsProbabilityMeasure μ₀)
  rw [measure_univ] at he
  have hexp : Real.exp (-2 * (1 / 2 : ℝ) ^ 2 / ∑ _ : Fin 1, (2 : ℝ) ^ 2) < 1 :=
    Real.exp_lt_one_iff.mpr (by norm_num)
  have hk : ENNReal.ofReal (Real.exp (-2 * (1 / 2 : ℝ) ^ 2 / ∑ _ : Fin 1, (2 : ℝ) ^ 2)) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1) |>.mpr hexp
  exact (not_le_of_gt hk) he

end McDiarmidCenteredNorm

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_186728.main) :=
  McDiarmidCenteredNorm.two_point_counterexample
