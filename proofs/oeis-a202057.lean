import OMAStatements.S_oeis_a202057

namespace OMA.S_oeis_a202057

/-- For every positive radicand, both coordinates can have integral coefficients
and nonzero square-root components, even with a positive right-hand side.
For nonsquare radicands both coordinates therefore lie outside the rationals. -/
theorem integralMordellFamily (k : ℕ) (hk : 0 < k) :
    ∃ d a b c e : ℤ, 0 < d ∧ b ≠ 0 ∧ e ≠ 0 ∧
      let x : QuadraticAlgebra ℚ (k : ℚ) 0 := ⟨a, b⟩
      let y : QuadraticAlgebra ℚ (k : ℚ) 0 := ⟨c, e⟩
      x ^ 3 - y ^ 2 = (d : QuadraticAlgebra ℚ (k : ℚ) 0) := by
  have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hk3 : (1 : ℤ) ≤ (k : ℤ) ^ 3 := by
    simpa using (pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 1) hk1 3)
  refine ⟨972 * (k : ℤ) ^ 3 - 324, 36 * (k : ℤ) ^ 2, 18,
    216 * (k : ℤ) ^ 3 + 18, 162 * (k : ℤ), by omega, by norm_num, ?_, ?_⟩
  · exact mul_ne_zero (by norm_num) (by omega)
  · dsimp only
    apply QuadraticAlgebra.ext
    all_goals
      simp only [pow_succ, pow_zero, one_mul, QuadraticAlgebra.re_sub,
        QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast]
      push_cast
      ring

theorem allPositiveRadicands (k : ℕ) (hk : 0 < k) : mordellExtension k := by
  obtain ⟨d, a, b, c, e, hd, hb, _, he⟩ := integralMordellFamily k hk
  exact ⟨d, ne_of_gt hd, ⟨a, b⟩, ⟨c, e⟩, he,
    Or.inl (by
      change (b : ℚ) ≠ 0
      exact_mod_cast hb)⟩

end OMA.S_oeis_a202057

open OMA.S_oeis_a202057

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a202057.main) := by
  intro h
  have hn : ¬ ∃ t : ℕ, t ^ 2 = 3 := by
    rintro ⟨t, ht⟩
    have ht2 : t < 2 := by
      by_contra! ht2
      have hb : (2 : ℕ) ^ 2 ≤ t ^ 2 := pow_le_pow_left' ht2 2
      omega
    interval_cases t <;> norm_num at ht
  obtain ⟨_, hpr⟩ := (h 3 (by decide) hn).mp (allPositiveRadicands 3 (by decide))
  exact (by decide : ¬ (3 % 4 = 1 ∨ 3 % 4 = 2)) (hpr 3 Nat.prime_three dvd_rfl)
