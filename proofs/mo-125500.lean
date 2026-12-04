import OMAStatements.S_mo_125500
import Mathlib

open Real MeasureTheory

namespace MO125500

lemma odd_zero : ∫ y : ℝ, y * exp (-2 * y ^ 2) = 0 := by
  have h := integral_neg_eq_self (fun y : ℝ => y * exp (-2 * y ^ 2)) volume
  simp only [neg_mul, even_two, Even.neg_pow] at h
  rw [integral_neg] at h
  simp only [neg_mul] at h ⊢
  linarith

lemma hk_int (c : ℝ) : Integrable (fun y : ℝ => (y + c) * exp (-2 * y ^ 2)) := by
  have h1 := integrable_mul_exp_neg_mul_sq (b := 2) two_pos
  have h2 := (integrable_exp_neg_mul_sq (b := 2) two_pos).const_mul c
  have e : (fun y : ℝ => (y + c) * exp (-2 * y ^ 2))
      = fun y => y * exp (-2 * y ^ 2) + c * exp (-2 * y ^ 2) := by funext y; ring
  rw [e]; exact h1.add h2

lemma hk_val (c : ℝ) : ∫ y : ℝ, (y + c) * exp (-2 * y ^ 2) = c * √(π / 2) := by
  have h1 := integrable_mul_exp_neg_mul_sq (b := 2) two_pos
  have h2 := (integrable_exp_neg_mul_sq (b := 2) two_pos).const_mul c
  have e : (fun y : ℝ => (y + c) * exp (-2 * y ^ 2))
      = fun y => y * exp (-2 * y ^ 2) + c * exp (-2 * y ^ 2) := by funext y; ring
  rw [e, integral_add h1 h2, odd_zero, integral_const_mul, integral_gaussian]
  ring

/-- h x = x e^{2lx} e^{-2x²} -/
lemma h_eq (l x : ℝ) : x * exp (2 * l * x) * exp (-2 * x ^ 2)
    = exp (l ^ 2 / 2) * (((x - l / 2) + l / 2) * exp (-2 * (x - l / 2) ^ 2)) := by
  rw [show (x - l / 2) + l / 2 = x by ring, ← mul_assoc, mul_comm (exp _) x, mul_assoc x,
    mul_assoc x, ← exp_add, ← exp_add]
  congr 2; ring

lemma h_int (l : ℝ) : Integrable (fun x : ℝ => x * exp (2 * l * x) * exp (-2 * x ^ 2)) := by
  have := ((hk_int (l / 2)).comp_sub_right (l / 2)).const_mul (exp (l ^ 2 / 2))
  convert this using 1
  funext x; rw [h_eq]

lemma h_val (l : ℝ) : ∫ x : ℝ, x * exp (2 * l * x) * exp (-2 * x ^ 2)
    = exp (l ^ 2 / 2) * (l / 2 * √(π / 2)) := by
  simp_rw [h_eq]
  rw [integral_const_mul]
  congr 1
  rw [integral_sub_right_eq_self (fun y => (y + l / 2) * exp (-2 * y ^ 2)) (l / 2), hk_val]

lemma g_eq (l x : ℝ) : x * sinh (2 * l * x) * exp (-2 * x ^ 2)
    = (x * exp (2 * l * x) * exp (-2 * x ^ 2) + (-x) * exp (2 * l * (-x)) * exp (-2 * (-x) ^ 2)) / 2 := by
  rw [sinh_eq]
  have : 2 * l * (-x) = -(2 * l * x) := by ring
  rw [this, neg_sq]
  ring

lemma g_int (l : ℝ) : Integrable (fun x : ℝ => x * sinh (2 * l * x) * exp (-2 * x ^ 2)) := by
  have h := h_int l
  have hn := h.comp_neg
  convert (h.add hn).div_const 2 using 1
  funext x; rw [g_eq]; rfl

lemma g_val (l : ℝ) : ∫ x : ℝ, x * sinh (2 * l * x) * exp (-2 * x ^ 2)
    = exp (l ^ 2 / 2) * (l / 2 * √(π / 2)) := by
  simp_rw [g_eq]
  rw [integral_div, integral_add (h_int l) (h_int l).comp_neg]
  rw [integral_neg_eq_self (fun x => x * exp (2 * l * x) * exp (-2 * x ^ 2)), h_val]
  ring

end MO125500

open MO125500 in
theorem OMA.solution : type_of% @OMA.S_mo_125500.main := by
  intro l hl
  set K : ℝ := 4 * √2 / (l * √π) * exp (-(1 / 2) * l ^ 2) with hK
  have hf : OMA.S_mo_125500.f l = fun x => K * (x * sinh (2 * l * x) * exp (-2 * x ^ 2)) := by
    funext x; unfold OMA.S_mo_125500.f; rw [hK]; ring
  have hK0 : 0 < K := by rw [hK]; positivity
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [hf]
    have : 0 < sinh (2 * l * x) := sinh_pos_iff.mpr (by positivity)
    positivity
  · rw [hf]; exact ((g_int l).const_mul K).integrableOn
  · rw [hf, integral_const_mul]
    have heven : (fun x : ℝ => x * sinh (2 * l * x) * exp (-2 * x ^ 2))
        = fun x => (fun y => y * sinh (2 * l * y) * exp (-2 * y ^ 2)) |x| := by
      funext x
      rcases le_or_gt 0 x with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h]
        have : 2 * l * (-x) = -(2 * l * x) := by ring
        simp only [this, sinh_neg, neg_sq]; ring
    have hI : ∫ x in Set.Ioi (0 : ℝ), x * sinh (2 * l * x) * exp (-2 * x ^ 2)
        = (∫ x : ℝ, x * sinh (2 * l * x) * exp (-2 * x ^ 2)) / 2 := by
      have := integral_comp_abs (f := fun y => y * sinh (2 * l * y) * exp (-2 * y ^ 2))
      rw [← heven] at this
      linarith
    rw [hI, g_val, hK]
    have hpi : 0 < π := pi_pos
    have hs2 : √(π / 2) = √π / √2 := by rw [sqrt_div hpi.le]
    rw [hs2]
    have hsp : 0 < √π := sqrt_pos.mpr hpi
    have hs22 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
    have hexp : exp (-(1 / 2) * l ^ 2) * exp (l ^ 2 / 2) = 1 := by
      rw [← exp_add]; ring_nf; simp
    have hexp2 : exp (-(l ^ 2 / 2)) * exp (l ^ 2 / 2) = 1 := by
      rw [← exp_add]; simp
    field_simp
    nlinarith [hexp, hexp2, hs22]
