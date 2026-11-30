import OMAStatements.S_mo_376078

namespace ScaleDistortion

theorem collapse (η ε : ℝ) (hη : 0 < η) (hη₁ : η < 1) (_hε : 0 < ε) (hε₁ : ε < 1) :
    ∃ (d : ℝ) (α : ℕ) (f : ℕ → ℝ) (v : ℝ),
      0 < d ∧ η ^ (2 * α + 2) < d ∧ d ≤ η ^ (2 * α) ∧
      Filter.Tendsto f Filter.atTop (nhds v) ∧
      (∀ k : ℕ, |v - f k| ≤ η ^ (4 + 2 * (k : ℝ) * (1 - η))) ∧
      (∀ k : ℕ, η ^ (2 * k + 2) < d → d ≤ η ^ (2 * k) →
        (1 - η ^ 3) / (1 + η ^ 2) ^ k ≤ |f k| / d ∧
        |f k| / d ≤ (1 + η ^ 3) * (1 + η ^ 2) ^ k) ∧
      |v| / d < (1 - ε) * d ^ ε := by
  obtain ⟨α, hα⟩ := exists_nat_gt (3 / (2 * η))
  have hscale : 3 ≤ (α : ℝ) * (2 * η) := by
    exact ((div_lt_iff₀ (by positivity)).mp hα).le
  let d : ℝ := η ^ (2 * α + 1)
  have hd : 0 < d := pow_pos hη _
  have hlow : η ^ (2 * α + 2) < d := by
    dsimp [d]
    exact pow_lt_pow_right_of_lt_one₀ hη hη₁ (by omega)
  have hupp : d ≤ η ^ (2 * α) := by
    dsimp [d]
    exact pow_le_pow_of_le_one hη.le hη₁.le (by omega)
  have htail : d ≤ η ^ (4 + 2 * (α : ℝ) * (1 - η)) := by
    simp only [d, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_ge hη hη₁.le
    push_cast
    linarith
  let A : ℝ := (1 + η ^ 2) ^ α
  have hA : 1 ≤ A := one_le_pow₀ (by linarith [sq_nonneg η])
  have hA₀ : 0 < A := by linarith
  let f (k : ℕ) : ℝ := if k = α then d / A else 0
  refine ⟨d, α, f, 0, hd, hlow, hupp, ?_, ?_, ?_, ?_⟩
  · have he : f =ᶠ[Filter.atTop] (fun _ : ℕ => (0 : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop (α + 1)] with k hk
      have hn : k ≠ α := by omega
      simp [f, hn]
    exact (Filter.tendsto_congr' he).2 tendsto_const_nhds
  · intro k
    by_cases hk : k = α
    · subst k
      simp only [f, if_true, zero_sub, abs_neg, abs_of_pos (div_pos hd hA₀)]
      exact ((div_le_iff₀ hA₀).2 (le_mul_of_one_le_right hd.le hA)).trans htail
    · simp [f, hk, (Real.rpow_pos_of_pos hη _).le]
  · intro k hklo hkhi
    have hke : k = α := by
      rcases lt_trichotomy k α with h | h | h
      · have hp : d ≤ η ^ (2 * k + 2) := by
          dsimp [d]
          exact pow_le_pow_of_le_one hη.le hη₁.le (by omega)
        exact False.elim ((not_lt_of_ge hp) hklo)
      · exact h
      · have hp : η ^ (2 * k) ≤ η ^ (2 * α + 2) :=
          pow_le_pow_of_le_one hη.le hη₁.le (by omega)
        exact False.elim ((not_lt_of_ge (hkhi.trans hp)) hlow)
    subst k
    change (1 - η ^ 3) / A ≤ |f α| / d ∧ |f α| / d ≤ (1 + η ^ 3) * A
    have hf : |f α| / d = 1 / A := by
      simp only [f, if_true, abs_of_pos (div_pos hd hA₀)]
      field_simp
    rw [hf]
    constructor
    · apply div_le_div_of_nonneg_right _ hA₀.le
      have : 0 ≤ η ^ 3 := by positivity
      linarith
    · exact ((div_le_iff₀ hA₀).2 (by simpa using hA)).trans
        (one_le_mul_of_one_le_of_one_le (by linarith [pow_nonneg hη.le 3]) hA)
  · simp only [abs_zero, zero_div]
    positivity

private theorem logHalf {d : ℝ} (hd : 0 < d) (hd₂ : d ≤ 1 / 2) : Real.log d ≤ -(1 / 2) := by
  have h := Real.log_le_log hd hd₂
  rw [one_div, Real.log_inv] at h
  linarith [Real.log_two_gt_d9]

theorem repaired (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η ε d : ℝ) (α : ℕ) (T U : E →ₗ[ℝ] E) (x y x₀ y₀ : E)
    (hη : 0 < η) (hη₄ : η ≤ 1 / 4) (hηε : η ≤ ε / 8)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hd : 0 < d) (hd₂ : d ≤ 1 / 2)
    (hdlo : η ^ (2 * α + 2) < d) (hdhi : d ≤ η ^ (2 * α))
    (hT : ∀ w, ‖T w‖ ≤ (1 + η ^ 2) ^ α * ‖w‖)
    (hTi : ∀ w, ‖w‖ ≤ (1 + η ^ 2) ^ α * ‖T w‖)
    (hTU : ∀ w, ‖T w‖ ≤ 2 * ‖U w‖)
    (hstep : |‖T (x₀ - y₀)‖ - d| ≤ η ^ 6 * η ^ (2 * α))
    (hx : ‖T (x - x₀)‖ ≤ η ^ 4 * η ^ (2 * α))
    (hy : ‖U (y - y₀)‖ ≤ η ^ 4 * η ^ (2 * α)) :
    (1 - ε) * d ^ ε ≤ ‖x - y‖ / d ∧ ‖x - y‖ / d ≤ d ^ (-ε) := by
  let A : ℝ := (1 + η ^ 2) ^ α
  let q : ℝ := d ^ (ε / 2)
  have hq : 0 < q := Real.rpow_pos_of_pos hd _
  have hA : A ≤ q⁻¹ := by
    rw [show q⁻¹ = d ^ (-(ε / 2)) from (Real.rpow_neg hd.le _).symm]
    apply (Real.le_rpow_iff_log_le (show 0 < A by dsimp [A]; positivity) hd).2
    have hlogbase := Real.log_le_sub_one_of_pos (show 0 < 1 + η ^ 2 by positivity)
    have hlogscale := Real.log_le_log hd hdhi
    rw [Real.log_pow] at hlogscale
    push_cast at hlogscale
    have hlogη : Real.log η ≤ -(1 / 2) := logHalf hη (by linarith)
    have hηsq : η ^ 2 ≤ ε / 2 := by
      nlinarith [mul_nonneg hη.le (show 0 ≤ 1 - η by linarith)]
    have hα : 0 ≤ (α : ℝ) := by positivity
    calc
      Real.log A = (α : ℝ) * Real.log (1 + η ^ 2) := Real.log_pow _ _
      _ ≤ (α : ℝ) * (ε / 2) := by
        apply mul_le_mul_of_nonneg_left _ hα
        linarith
      _ ≤ -(ε / 2) * Real.log d := by
        have hlogd : Real.log d ≤ -(α : ℝ) := by
          calc
            _ ≤ 2 * (α : ℝ) * Real.log η := by simpa using hlogscale
            _ ≤ _ := by nlinarith [mul_nonneg hα (neg_nonneg.mpr
                (show Real.log η + 1 / 2 ≤ 0 by linarith))]
        nlinarith [mul_nonneg hε.le (show 0 ≤ -(α : ℝ) - Real.log d by linarith)]
  have hnear : 1 + ε / 4 ≤ q⁻¹ := by
    rw [show q⁻¹ = d ^ (-(ε / 2)) from (Real.rpow_neg hd.le _).symm]
    apply (Real.le_rpow_iff_log_le (by positivity) hd).2
    have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + ε / 4 by positivity)
    nlinarith [mul_nonneg hε.le (show 0 ≤ -(1 / 2) - Real.log d by
      linarith [logHalf hd hd₂])]
  have hdiff : T (x - y) - T (x₀ - y₀) = T (x - x₀) - T (y - y₀) := by
    simp only [map_sub]
    abel
  have hpert : |‖T (x - y)‖ - ‖T (x₀ - y₀)‖| ≤
      3 * η ^ 4 * η ^ (2 * α) := by
    calc
      _ ≤ ‖T (x - y) - T (x₀ - y₀)‖ := abs_norm_sub_norm_le _ _
      _ ≤ ‖T (x - x₀)‖ + ‖T (y - y₀)‖ := hdiff ▸ norm_sub_le _ _
      _ ≤ _ := by linarith [hTU (y - y₀)]
  have hsmall : (3 * η ^ 4 + η ^ 6) * η ^ (2 * α) ≤ (ε / 4) * d := by
    have hηsq : η ^ 2 ≤ 1 / 16 := by nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hη₄)]
    have hηone : 0 ≤ 1 - η ^ 2 := by linarith
    have hηfour : η ^ 4 ≤ η ^ 2 := by nlinarith [mul_nonneg (sq_nonneg η) hηone]
    have hhelper : 3 * η ^ 2 + η ^ 4 ≤ ε / 4 := by
      have hηsq' : η ^ 2 ≤ η / 4 := by nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hη₄)]
      linarith
    calc
      _ = (3 * η ^ 2 + η ^ 4) * (η ^ 2 * η ^ (2 * α)) := by ring
      _ ≤ (ε / 4) * (η ^ 2 * η ^ (2 * α)) := by gcongr
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← pow_add, add_comm]
        exact hdlo.le
  have hnormLo : (1 - ε / 4) * d ≤ ‖T (x - y)‖ := by
    linarith [(abs_le.mp hpert).1, (abs_le.mp hstep).1]
  have hnormHi : ‖T (x - y)‖ ≤ (1 + ε / 4) * d := by
    linarith [(abs_le.mp hpert).2, (abs_le.mp hstep).2]
  have hneg : q⁻¹ * q⁻¹ = d ^ (-ε) := by
    simp only [q, ← Real.rpow_neg hd.le, ← Real.rpow_add hd]
    congr 1
    ring
  constructor
  · apply (le_div_iff₀ hd).2
    have hre : d ^ ε ≤ q := Real.rpow_le_rpow_of_exponent_ge hd (by linarith) (by linarith)
    calc
      _ ≤ (1 - ε / 4) * q * d := by gcongr <;> linarith
      _ = ((1 - ε / 4) * d) * q := by ring
      _ ≤ ‖T (x - y)‖ * q := by gcongr
      _ ≤ q⁻¹ * ‖x - y‖ * q := by
        gcongr
        exact (hT _).trans (by gcongr)
      _ = _ := by field_simp
  · apply (div_le_iff₀ hd).2
    calc
      ‖x - y‖ ≤ A * ‖T (x - y)‖ := hTi _
      _ ≤ q⁻¹ * (q⁻¹ * d) := by gcongr; exact hnormHi.trans (by gcongr)
      _ = _ := by rw [← mul_assoc, hneg]

end ScaleDistortion

theorem OMA.solution : type_of% @OMA.S_mo_376078.main :=
  ⟨ScaleDistortion.collapse, ScaleDistortion.repaired⟩
