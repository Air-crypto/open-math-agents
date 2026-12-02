import OMAStatements.S_mo_277864
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_277864.main := by
  intro n k ℓ hk hkn
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set θ : ℝ := 2 * Real.pi * k / n with hθ
  have hw : Complex.exp (2 * Real.pi * Complex.I / n) ^ k = Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    simp only [hθ]
    push_cast
    ring
  have hsinB : 0 < Real.sin (θ / 2) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · have : 0 < θ := by
        simp only [hθ]; positivity
      linarith
    · have : θ / 2 = Real.pi * k / n := by simp only [hθ]; ring
      rw [this, div_lt_iff₀ hn]
      have : (k : ℝ) < n := by exact_mod_cast hkn
      nlinarith [Real.pi_pos]
  have hne : Complex.exp (Complex.I * (θ : ℂ)) ≠ 1 := by
    intro h
    have := Complex.norm_exp_I_mul_ofReal_sub_one θ
    rw [h, sub_self, norm_zero] at this
    have h2 : (2 : ℝ) * Real.sin (θ / 2) = 0 := by simpa using this.symm
    linarith
  have hsum : ∑ j ∈ Finset.range ℓ, Complex.exp (2 * Real.pi * Complex.I / n) ^ (j * k) =
      (Complex.exp (Complex.I * (θ : ℂ)) ^ ℓ - 1) / (Complex.exp (Complex.I * (θ : ℂ)) - 1) := by
    rw [← geom_sum_eq hne]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_mul', hw]
  rw [hsum, norm_div, ← Complex.exp_nat_mul]
  have e1 : (ℓ : ℂ) * (Complex.I * (θ : ℂ)) = Complex.I * ((ℓ * θ : ℝ) : ℂ) := by
    push_cast; ring
  rw [e1, Complex.norm_exp_I_mul_ofReal_sub_one, Complex.norm_exp_I_mul_ofReal_sub_one]
  have e2 : (ℓ : ℝ) * θ / 2 = Real.pi * ℓ * k / n := by simp only [hθ]; ring
  have e3 : θ / 2 = Real.pi * k / n := by simp only [hθ]; ring
  rw [e2, e3]
  have hB : Real.sin (Real.pi * k / n) ≠ 0 := by rw [← e3]; exact hsinB.ne'
  rw [Real.norm_eq_abs, Real.norm_eq_abs, div_pow, sq_abs, sq_abs]
  field_simp
