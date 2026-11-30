import OMAStatements.S_mo_403420
import Mathlib

namespace MO403420
open MeasureTheory Set Module

theorem vol {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (η N : ℝ) :
    volume {z : Fin m ⊕ Fin n → ℝ | ‖A.mulVec (fun j => z (Sum.inr j)) - fun i => z (Sum.inl i)‖ < η
      ∧ ‖fun j => z (Sum.inr j)‖ < N}
      = volume (Metric.ball (0 : Fin m → ℝ) η) * volume (Metric.ball (0 : Fin n → ℝ) N) := by
  have hc : Continuous fun y : Fin n → ℝ => A.mulVec y := A.mulVecLin.continuous_of_finiteDimensional
  have hS : MeasurableSet {w : (Fin m → ℝ) × (Fin n → ℝ) | ‖A.mulVec w.2 - w.1‖ < η ∧ ‖w.2‖ < N} := by
    refine ((isOpen_lt (g := fun _ => η) ?_ continuous_const).inter (isOpen_lt (g := fun _ => N) ?_ continuous_const)).measurableSet
    · exact ((hc.comp continuous_snd).sub continuous_fst).norm
    · exact continuous_snd.norm
  have h := (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => ℝ)).measure_preimage
    hS.nullMeasurableSet
  have e : (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => ℝ)) ⁻¹'
      {w : (Fin m → ℝ) × (Fin n → ℝ) | ‖A.mulVec w.2 - w.1‖ < η ∧ ‖w.2‖ < N}
      = {z : Fin m ⊕ Fin n → ℝ | ‖A.mulVec (fun j => z (Sum.inr j)) - fun i => z (Sum.inl i)‖ < η
      ∧ ‖fun j => z (Sum.inr j)‖ < N} := rfl
  rw [e] at h
  rw [h, Measure.volume_eq_prod, Measure.prod_apply_symm hS]
  have h2 : ∀ y : Fin n → ℝ, volume ((fun x => (x, y)) ⁻¹'
      {w : (Fin m → ℝ) × (Fin n → ℝ) | ‖A.mulVec w.2 - w.1‖ < η ∧ ‖w.2‖ < N})
      = (Metric.ball (0 : Fin n → ℝ) N).indicator
          (fun _ => volume (Metric.ball (0 : Fin m → ℝ) η)) y := by
    intro y
    by_cases hy : ‖y‖ < N
    · rw [indicator_of_mem (by simpa using hy)]
      rw [← Measure.addHaar_ball_center volume (A.mulVec y) η]
      congr 1
      ext x
      simp [hy, dist_eq_norm, norm_sub_rev]
    · rw [indicator_of_notMem (by simpa using hy)]
      have e0 : ((fun x => (x, y)) ⁻¹'
          {w : (Fin m → ℝ) × (Fin n → ℝ) | ‖A.mulVec w.2 - w.1‖ < η ∧ ‖w.2‖ < N}) = ∅ := by
        ext x; simp [hy]
      rw [e0, measure_empty]
  simp_rw [h2]
  rw [lintegral_indicator Metric.isOpen_ball.measurableSet, lintegral_const]
  simp

theorem mink {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (η : ℝ) (N : ℕ) (hη : 0 < η) (hN : 0 < (N : ℝ))
    (h : 1 < η ^ m * (N : ℝ) ^ n) :
    ∃ (p : Fin m → ℤ) (q : Fin n → ℤ), (p, q) ≠ (0, 0) ∧
      ‖A.mulVec (fun j => (q j : ℝ)) - (fun i => (p i : ℝ))‖ < η ∧ ‖(fun j => (q j : ℝ))‖ < N := by
  classical
  let b := Pi.basisFun ℝ (Fin m ⊕ Fin n)
  have fund := ZSpan.isAddFundamentalDomain b (volume : Measure (Fin m ⊕ Fin n → ℝ))
  set L := (Submodule.span ℤ (range b)).toAddSubgroup
  have : Countable L := inferInstanceAs (Countable (Submodule.span ℤ (range b)))
  obtain ⟨x, hx, hxS⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (L := L) (s := {z : Fin m ⊕ Fin n → ℝ | ‖A.mulVec (fun j => z (Sum.inr j)) - fun i => z (Sum.inl i)‖ < η
      ∧ ‖fun j => z (Sum.inr j)‖ < N}) fund (by
      rintro x ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · have : (A.mulVec (fun j => (-x) (Sum.inr j)) - fun i => (-x) (Sum.inl i))
            = -(A.mulVec (fun j => x (Sum.inr j)) - fun i => x (Sum.inl i)) := by
          have e : (fun j => (-x) (Sum.inr j)) = -(fun j => x (Sum.inr j)) := rfl
          rw [e, Matrix.mulVec_neg]; ext i; simp; ring
        rw [this, norm_neg]; exact h1
      · have : (fun j => (-x) (Sum.inr j)) = -(fun j => x (Sum.inr j)) := rfl
        rw [this, norm_neg]; exact h2) (by
      let f1 : (Fin m ⊕ Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
        A.mulVecLin ∘ₗ LinearMap.funLeft ℝ ℝ Sum.inr - LinearMap.funLeft ℝ ℝ Sum.inl
      let f2 : (Fin m ⊕ Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := LinearMap.funLeft ℝ ℝ Sum.inr
      have c1 := (convex_ball (0 : Fin m → ℝ) η).linear_preimage f1
      have c2 := (convex_ball (0 : Fin n → ℝ) (N : ℝ)).linear_preimage f2
      rw [ball_zero_eq] at c1 c2
      exact c1.inter c2) (by
      rw [vol, Real.volume_pi_ball _ hη, finrank_pi]
      have hf : volume (ZSpan.fundamentalDomain b) = 1 := by
        rw [ZSpan.fundamentalDomain_pi_basisFun]
        simp [Real.volume_pi_Ico]
      rw [hf]
      rw [Real.volume_pi_ball _ hN, ← ENNReal.ofReal_mul (by positivity), one_mul]
      rw [show (2 : ENNReal) ^ Fintype.card (Fin m ⊕ Fin n)
        = ENNReal.ofReal (2 ^ Fintype.card (Fin m ⊕ Fin n)) by
          rw [ENNReal.ofReal_pow (by norm_num)]; simp]
      rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      simp only [Fintype.card_sum, Fintype.card_fin, mul_pow, pow_add]
      have : (0 : ℝ) < 2 ^ m * 2 ^ n := by positivity
      nlinarith)
  have hz : ∀ i, ∃ k : ℤ, (k : ℝ) = (x : Fin m ⊕ Fin n → ℝ) i := by
    intro i
    have := (b.mem_span_iff_repr_mem ℤ (x : Fin m ⊕ Fin n → ℝ)).1 x.2 i
    simpa [b] using this
  choose k hk using hz
  refine ⟨fun i => k (Sum.inl i), fun j => k (Sum.inr j), ?_, ?_, ?_⟩
  · intro h0
    apply hx
    ext i
    rw [Prod.mk.injEq] at h0
    rw [← hk i]
    rcases i with i | j
    · have := congrFun h0.1 i; simp at this; simp [this]
    · have := congrFun h0.2 j; simp at this; simp [this]
  · simp only [hk]; exact hxS.1
  · simp only [hk]; exact hxS.2

theorem dir {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) (N : ℕ) (hc : 0 < c)
    (hm : 0 < m) (hN : 0 < N) (h : c ^ m * (N : ℝ) ^ n = 1) :
    ∃ (p : Fin m → ℤ) (q : Fin n → ℤ), (p, q) ≠ (0, 0) ∧
      ‖A.mulVec (fun j => (q j : ℝ)) - (fun i => (p i : ℝ))‖ ≤ c ∧ ‖(fun j => (q j : ℝ))‖ < N := by
  by_contra hcon
  push Not at hcon
  let S : Set ((Fin m → ℤ) × (Fin n → ℤ)) := {w | ‖(fun i => (w.1 i : ℝ))‖ ≤
    ‖A.mulVecLin.toContinuousLinearMap‖ * N + (c + 1) ∧ ‖(fun j => (w.2 j : ℝ))‖ ≤ N}
  have fin1 : ∀ (d : ℕ) (R : ℝ), {p : Fin d → ℤ | ‖(fun i => (p i : ℝ))‖ ≤ R}.Finite := by
    intro d R
    refine (Set.Finite.pi (fun _ : Fin d => Set.finite_Icc (-⌈R⌉) ⌈R⌉)).subset ?_
    intro p hp i _
    have h1 : |(p i : ℝ)| ≤ R := (norm_le_pi_norm (fun i => (p i : ℝ)) i).trans hp
    have h2 := abs_le.1 h1
    have h3 := Int.le_ceil R
    constructor
    · have : (-(⌈R⌉ : ℝ)) ≤ p i := by linarith
      exact_mod_cast this
    · have : (p i : ℝ) ≤ ⌈R⌉ := by linarith
      exact_mod_cast this
  have hSf : S.Finite := by
    refine ((fin1 m (‖A.mulVecLin.toContinuousLinearMap‖ * N + (c + 1))).prod (fin1 n N)).subset ?_
    intro w hw; exact hw
  have ev : ∀ᶠ η in nhdsWithin c (Ioi c), ∀ w ∈ S,
      c < ‖A.mulVec (fun j => (w.2 j : ℝ)) - (fun i => (w.1 i : ℝ))‖ →
      η < ‖A.mulVec (fun j => (w.2 j : ℝ)) - (fun i => (w.1 i : ℝ))‖ := by
    rw [Filter.eventually_all_finite hSf]
    intro w _
    by_cases hw : c < ‖A.mulVec (fun j => (w.2 j : ℝ)) - (fun i => (w.1 i : ℝ))‖
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hw)] with η hη _ using hη
    · exact Filter.Eventually.of_forall fun η hh => absurd hh hw
  have ev2 : ∀ᶠ η in nhdsWithin c (Ioi c), η < c + 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith))
  obtain ⟨η, ⟨h1, h2⟩, h3⟩ := ((ev.and ev2).and self_mem_nhdsWithin).exists
  have h3 : c < η := h3
  have hlt : 1 < η ^ m * (N : ℝ) ^ n := by
    rw [← h]
    have : (0 : ℝ) < (N : ℝ) ^ n := by positivity
    exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h3 hc.le hm.ne') this
  obtain ⟨p, q, h0, h4, h5⟩ := mink A η N (by linarith) (by exact_mod_cast hN) hlt
  have h6 : c < ‖A.mulVec (fun j => (q j : ℝ)) - (fun i => (p i : ℝ))‖ := by
    by_contra h7
    exact absurd (hcon p q h0 (not_lt.1 h7)) (not_le.2 h5)
  have hmem : (p, q) ∈ S := by
    refine ⟨?_, h5.le⟩
    have h8 : ‖A.mulVec (fun j => (q j : ℝ))‖ ≤ ‖A.mulVecLin.toContinuousLinearMap‖ * N := by
      refine (A.mulVecLin.toContinuousLinearMap.le_opNorm (fun j => (q j : ℝ))).trans ?_
      exact mul_le_mul_of_nonneg_left h5.le (norm_nonneg _)
    have h9 := norm_sub_norm_le (fun i => (p i : ℝ)) (A.mulVec (fun j => (q j : ℝ)))
    rw [norm_sub_rev] at h9
    change ‖(fun i => (p i : ℝ))‖ ≤ _
    linarith
  exact absurd (h1 (p, q) hmem h6) (not_lt.2 h4.le)

theorem null {m n : ℕ} (i : Fin m) (q : Fin n → ℤ) (hq : q ≠ 0) (r : ℝ) :
    ∀ᵐ A ∂(volume : Measure (Fin m → Fin n → ℝ)), ∑ j, A i j * (q j : ℝ) ≠ r := by
  let ℓ : (Fin m → Fin n → ℝ) →ₗ[ℝ] ℝ :=
    ∑ j, (q j : ℝ) • (LinearMap.proj j ∘ₗ (LinearMap.proj i : (Fin m → Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))
  have hl : ∀ A, ℓ A = ∑ j, A i j * (q j : ℝ) := by
    intro A; simp [ℓ, mul_comm]
  obtain ⟨j0, hj0⟩ := Function.ne_iff.1 hq
  have hs : Function.Surjective ℓ := by
    classical
    intro y
    refine ⟨fun _ j => if j = j0 then y / q j0 else 0, ?_⟩
    rw [hl]
    have : (q j0 : ℝ) ≠ 0 := by exact_mod_cast hj0
    simp [this]
  obtain ⟨x0, hx0⟩ := hs r
  have hk : LinearMap.ker ℓ ≠ ⊤ := by
    intro hk
    rw [LinearMap.ker_eq_top] at hk
    obtain ⟨x1, hx1⟩ := hs 1
    rw [hk] at hx1; simp at hx1
  have h0 := Measure.addHaar_submodule (volume : Measure (Fin m → Fin n → ℝ)) _ hk
  have h1 := measure_preimage_add_right (volume : Measure (Fin m → Fin n → ℝ)) (-x0)
    (LinearMap.ker ℓ : Set (Fin m → Fin n → ℝ))
  rw [h0] at h1
  rw [ae_iff]
  convert h1 using 2
  ext A
  simp [← hl, hx0, add_neg_eq_zero]

end MO403420

open MO403420 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_403420.main := by
  intro m n hm hn _
  have hA : ∀ᵐ A ∂(volume : Measure (Fin m → Fin n → ℝ)), ∀ (i : Fin m) (q : Fin n → ℤ) (N : ℕ)
      (p : ℤ), q ≠ 0 → ∑ j, A i j * (q j : ℝ) ≠ p + ((1 / (N : ℝ) ^ n) ^ ((1 : ℝ) / m)) ∧
        ∑ j, A i j * (q j : ℝ) ≠ p - ((1 / (N : ℝ) ^ n) ^ ((1 : ℝ) / m)) := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro q
    rw [ae_all_iff]; intro N
    rw [ae_all_iff]; intro p
    by_cases hq : q = 0
    · exact Filter.Eventually.of_forall fun A h => absurd hq h
    · filter_upwards [null i q hq _, null i q hq _] with A h1 h2 _ using ⟨h1, h2⟩
  filter_upwards [hA] with A hA
  refine ⟨2, fun T hT => ?_⟩
  have hex : ∃ N : ℕ, T ≤ (N : ℝ) ^ n := by
    obtain ⟨N, hN⟩ := exists_nat_ge (max T 1)
    refine ⟨N, ((le_max_left T 1).trans hN).trans ?_⟩
    exact le_self_pow₀ ((le_max_right T 1).trans hN) hn.ne'
  classical
  set N := Nat.find hex with hNdef
  have hN1 : T ≤ (N : ℝ) ^ n := Nat.find_spec hex
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h] at hN1; simp [hn.ne'] at hN1; linarith
    · exact h
  have hN2 : ((N - 1 : ℕ) : ℝ) ^ n < T := not_le.1 (Nat.find_min hex (by omega))
  have hNp : (0 : ℝ) < (N : ℝ) ^ n := by linarith
  set c : ℝ := (1 / (N : ℝ) ^ n) ^ ((1 : ℝ) / m) with hcdef
  have hc : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hcm : c ^ m = 1 / (N : ℝ) ^ n := by
    rw [hcdef, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [one_div_mul_cancel this, Real.rpow_one]
  obtain ⟨p, q, h0, h1, h2⟩ := dir (Matrix.of A) c N hc hm hN0 (by rw [hcm]; field_simp)
  refine ⟨p, q, h0, ?_, ?_⟩
  · have h3 : ‖Matrix.mulVec A (fun j => (q j : ℝ)) - (fun i => (p i : ℝ))‖ < c := by
      by_cases hq : q = 0
      · exfalso
        have hp : p ≠ 0 := fun hp => h0 (by rw [hp, hq])
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hp
        have h4 := (norm_le_pi_norm _ i).trans h1
        have h5 : (1 : ℝ) ≤ |(p i : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hi
        have h6 : |(p i : ℝ)| ≤ c := by
          subst hq
          simpa [Matrix.mulVec, dotProduct] using h4
        have h7 : c ^ m < 1 := by
          rw [hcm, div_lt_one hNp]; linarith
        have h8 : 1 ≤ c ^ m := one_le_pow₀ (by linarith)
        linarith
      · rw [pi_norm_lt_iff hc]
        intro i
        have h4 : ‖(Matrix.mulVec A (fun j => (q j : ℝ)) - (fun i => (p i : ℝ))) i‖ ≤ c :=
          (norm_le_pi_norm _ i).trans h1
        refine lt_of_le_of_ne h4 fun he => ?_
        have h5 := hA i q N (p i) hq
        have e1 : (Matrix.mulVec A (fun j => (q j : ℝ)) - (fun i => (p i : ℝ))) i
            = ∑ j, A i j * (q j : ℝ) - p i := rfl
        rw [e1, Real.norm_eq_abs] at he
        rcases abs_eq hc.le |>.1 he with h | h
        · exact h5.1 (by linarith)
        · exact h5.2 (by linarith)
    calc _ < c ^ m := pow_lt_pow_left₀ h3 (norm_nonneg _) hm.ne'
      _ = 1 / (N : ℝ) ^ n := hcm
      _ ≤ 1 / T := one_div_le_one_div_of_le (by linarith) hN1
  · refine lt_of_le_of_lt (pow_le_pow_left₀ (norm_nonneg _) ?_ n) hN2
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    have h3 := lt_of_le_of_lt (norm_le_pi_norm (fun j => (q j : ℝ)) j) h2
    have h3 : |(q j : ℝ)| < N := h3
    rw [← Int.cast_abs] at h3
    have h4 : |q j| < N := by exact_mod_cast h3
    have h5 : |q j| ≤ ((N - 1 : ℕ) : ℤ) := by omega
    change |(q j : ℝ)| ≤ _
    rw [← Int.cast_abs]
    exact_mod_cast h5
