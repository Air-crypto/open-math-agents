import OMAStatements.S_oeis_a087817
import Mathlib

/-!
The recurrence admits no asymptotic power law with positive leading
coefficient and exponent in (0,1). The three nested evaluations and the
delay in the other summand have different asymptotic scales unless
c³ = 2c−1. Even at that exponent the leading coefficients disagree.
The coefficient comparison uses a global barrier: after subtracting
a trial profile, the recurrence makes the resulting difference
monotone along its strictly decreasing delayed arguments.
-/

open Filter Real Set
open scoped Topology

namespace DelayGrowth

private theorem power_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (n : ℝ)^c) atTop atTop :=
  (tendsto_rpow_atTop hc).comp tendsto_natCast_atTop_atTop

private theorem tends_atTop_of_ratio {a : ℕ → ℕ} {c L : ℝ} (hc : 0 < c) (hL : 0 < L)
    (h : Tendsto (fun n : ℕ => (a n : ℝ)/(n : ℝ)^c) atTop (𝓝 L)) :
    Tendsto a atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [(tendsto_order.1 h).1 (L/2) (by linarith),
    (power_atTop hc).eventually_ge_atTop (2 * k / L : ℝ),
    eventually_gt_atTop (0:ℕ)] with n hn hk hnp
  have hnR : (0:ℝ) < n := by exact_mod_cast hnp
  have ha := (lt_div_iff₀ (Real.rpow_pos_of_pos hnR c)).mp hn
  have hb := (div_le_iff₀ hL).mp hk
  exact_mod_cast (show (k:ℝ) ≤ a n by nlinarith)

private theorem rescale {a b : ℕ → ℕ} {c z L M : ℝ}
    (ha : Tendsto (fun n : ℕ => (a (b n) : ℝ) / (b n : ℝ)^c) atTop (𝓝 L))
    (hb : Tendsto (fun n : ℕ => (b n : ℝ) / (n : ℝ)^z) atTop (𝓝 M)) (hM : 0 < M)
    (hbpos : ∀ᶠ n : ℕ in atTop, 0 < b n) :
    Tendsto (fun n : ℕ => (a (b n) : ℝ) / (n : ℝ)^(z*c)) atTop (𝓝 (L * M^c)) := by
  refine (ha.mul (hb.rpow_const (Or.inl hM.ne'))).congr' ?_
  filter_upwards [hbpos, eventually_gt_atTop (0:ℕ)] with n hn hnp
  have hnR : (0:ℝ) < n := by exact_mod_cast hnp
  have hbR : (0:ℝ) < b n := by exact_mod_cast hn
  rw [Real.div_rpow hbR.le (Real.rpow_nonneg hnR.le _), ← Real.rpow_mul hnR.le]
  field_simp [(Real.rpow_pos_of_pos hbR _).ne', (Real.rpow_pos_of_pos hnR _).ne']

private theorem shift_atTop : Tendsto (fun n : ℕ => n-1) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop (k+1)] with n hn
  omega

private theorem shift_ratio :
    Tendsto (fun n : ℕ => ((n-1:ℕ):ℝ)/(n:ℝ)^ (1:ℝ)) atTop (𝓝 1) := by
  have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h := (tendsto_const_nhds (x:= (1:ℝ))).sub hi
  suffices H : Tendsto (fun n : ℕ => (1:ℝ)-(n:ℝ)⁻¹) atTop (𝓝 1) by
    refine H.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [Real.rpow_one, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    field_simp [show (n:ℝ) ≠ 0 by exact_mod_cast hn.ne']
  simpa only [sub_zero] using h

private theorem shift_power {f : ℕ → ℕ} {z L : ℝ}
    (h : Tendsto (fun n : ℕ => (f n : ℝ)/(n:ℝ)^z) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (f (n-1) : ℝ)/(n:ℝ)^z) atTop (𝓝 L) := by
  have H := rescale (a:=f) (b:=fun n => n-1) (c:=z) (z:=1)
    (h.comp shift_atTop) shift_ratio (by norm_num)
    (shift_atTop.eventually (eventually_gt_atTop 0))
  simpa only [one_mul, Real.one_rpow, mul_one] using H

private theorem triple_power {a : ℕ → ℕ} {c L : ℝ} (hc : 0 < c) (hL : 0 < L)
    (h : Tendsto (fun n : ℕ => (a n : ℝ)/(n : ℝ)^c) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (a (a (a (n-1))) : ℝ)/(n : ℝ)^(c*c*c))
      atTop (𝓝 (L * (L * L^c)^c)) := by
  have hlt := tends_atTop_of_ratio hc hL h
  have hp := hlt.eventually (eventually_gt_atTop 0)
  have H₂ := rescale (a:=a) (b:=a) (h.comp hlt) h hL hp
  have H₃ := rescale (a:=a) (b:=a ∘ a) (h.comp (hlt.comp hlt)) H₂
    (mul_pos hL (Real.rpow_pos_of_pos hL _)) ((hlt.comp hlt).eventually (eventually_gt_atTop 0))
  exact shift_power (f:=fun n => a (a (a n))) H₃



private theorem delay_power {a : ℕ → ℕ} {c L : ℝ} (hc1 : c < 1) (hL : 0 < L)
    (h : Tendsto (fun n : ℕ => (a n : ℝ)/(n : ℝ)^c) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => ((n:ℝ)^c-((n-a (n-1):ℕ):ℝ)^c)/(n:ℝ)^(c+c-1))
      atTop (𝓝 (c*L)) := by
  let w (n : ℕ) : ℝ := (a (n-1):ℝ)/(n:ℝ)^c
  let u (n : ℕ) : ℝ := (a (n-1):ℝ)/(n:ℝ)
  have hw : Tendsto w atTop (𝓝 L) := shift_power h
  have hu : Tendsto u atTop (𝓝 0) := by
    have hz := (tendsto_rpow_neg_atTop (sub_pos.mpr hc1)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    have hz' : Tendsto (fun n : ℕ => (n:ℝ)^(c-1)) atTop (𝓝 0) := by
      simpa [Function.comp_def, neg_sub] using hz
    have hm : Tendsto (fun n : ℕ => w n * (n:ℝ)^(c-1)) atTop (𝓝 0) := by
      simpa using hw.mul hz'
    refine hm.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hnR : (0:ℝ) < n := by exact_mod_cast hn
    dsimp [w,u]
    rw [Real.rpow_sub hnR, Real.rpow_one]
    field_simp [(Real.rpow_pos_of_pos hnR _).ne',hnR.ne']
  have hu' : ∀ᶠ n : ℕ in atTop, 0 < u n ∧ u n < 1 := by
    have hh := (tendsto_order.1 hw).1 0 hL
    filter_upwards [hh,(tendsto_order.1 hu).2 1 zero_lt_one,
      eventually_gt_atTop (0:ℕ)] with n hn hlt hnp
    have hnR : (0:ℝ) < n := by exact_mod_cast hnp
    have hpos : 0 < (a (n-1):ℝ) := (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos hnR _)).1 hn
    exact ⟨div_pos hpos hnR,hlt⟩
  let t (n : ℕ) : ℝ := 1-u n
  have ht : Tendsto t atTop (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨by simpa [t] using (tendsto_const_nhds (x:=(1:ℝ))).sub hu,?_⟩
    filter_upwards [hu'] with n hn
    simp only [mem_compl_iff,mem_singleton_iff]
    dsimp [t]
    linarith [hn.1]
  have hd : HasDerivAt (fun x : ℝ => x^c) c 1 := by
    simpa using Real.hasDerivAt_rpow_const (x:=1) (p:=c) (Or.inl one_ne_zero)
  have hs := hd.tendsto_slope.comp ht
  refine (hs.mul hw).congr' ?_
  filter_upwards [hu',eventually_gt_atTop (0:ℕ)] with n hh hn
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hD : (a (n-1):ℝ) < n := (div_lt_one₀ hnR).mp hh.2
  have hDn : a (n-1) ≤ n := by exact_mod_cast hD.le
  have hD' : (a (n-1):ℝ) ≠ 0 := ((div_pos_iff_of_pos_right hnR).1 hh.1).ne'
  have ht' : t n = ((n-a (n-1):ℕ):ℝ)/n := by
    dsimp [t,u]
    rw [Nat.cast_sub hDn,sub_div,div_self hnR.ne']
  change slope (fun x : ℝ => x^c) 1 (t n) * w n = _
  rw [slope_def_field]
  have htSub : t n-1 = -((a (n-1):ℝ)/n) := by dsimp [t,u]; ring
  simp only [Real.one_rpow] 
  rw [htSub,ht',Real.div_rpow (by positivity : (0:ℝ) ≤ ((n-a (n-1):ℕ):ℝ)) hnR.le]
  dsimp [w]
  rw [Real.rpow_sub hnR, Real.rpow_add hnR,Real.rpow_one]
  field_simp [(Real.rpow_pos_of_pos hnR _).ne',hnR.ne',hD']
  ring



private theorem barrier_bounded {f : ℕ → ℝ} {j : ℕ → ℕ}
    (h : ∀ᶠ n in atTop, j n < n ∧ f n ≤ f (j n)) :
    ∃ B : ℝ, ∀ n, f n ≤ B := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let B := ∑ n ∈ Finset.range N, |f n|
  refine ⟨B, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < N
    · exact (le_abs_self _).trans
        (Finset.single_le_sum (fun m _ => abs_nonneg (f m)) (Finset.mem_range.mpr hn))
    · obtain ⟨hj,hf⟩ := hN n (by omega)
      exact hf.trans (ih (j n) hj)

private theorem barrier_rules {a : ℕ → ℕ} {c L : ℝ} (hc : 0 < c) (hL : 0 < L)
    (h : Tendsto (fun n : ℕ => (a n : ℝ)/(n : ℝ)^c) atTop (𝓝 L))
    (hr : ∀ n ≥ 3, a n = a (a (a (n-1))) + a (n-a (n-1))) :
    ∀ {k I D : ℝ},
      Tendsto (fun n : ℕ => (a (a (a (n-1))) : ℝ)/(n:ℝ)^k) atTop (𝓝 I) →
      Tendsto (fun n : ℕ => ((n:ℝ)^c-((n-a (n-1):ℕ):ℝ)^c)/(n:ℝ)^k) atTop (𝓝 D) →
      I = L * D := by
  intro k I D hi hd
  let j (n : ℕ) := n-a (n-1)
  have hj : ∀ᶠ n : ℕ in atTop, j n < n := by
    have hpos := (tends_atTop_of_ratio hc hL h).comp shift_atTop
    filter_upwards [hpos.eventually_gt_atTop 0, eventually_gt_atTop (0:ℕ)] with n ha hn
    change 0 < a (n-1) at ha
    dsimp [j]
    omega
  -- For testing strict inequalities, use barriers with nearby coefficients.
  have bounded_above {s : ℝ} (hs : I < s*D) :
      ∃ B : ℝ, ∀ n, (a n : ℝ)-s*(n:ℝ)^c ≤ B := by
    have hf := ((hd.const_mul s).sub hi)
    apply barrier_bounded (j:=j)
    filter_upwards [(tendsto_order.1 hf).1 0 (sub_pos.mpr hs),hj,
      eventually_ge_atTop (3:ℕ)] with n hlt hsmall hn
    refine ⟨hsmall,?_⟩
    have he : (a n : ℝ) = (a (a (a (n-1))) : ℝ) + (a (j n) : ℝ) := by
      exact_mod_cast hr n hn
    have hnR : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
    change 0 < s * (((n:ℝ)^c-((j n:ℕ):ℝ)^c)/(n:ℝ)^k)
      - (a (a (a (n-1))):ℝ)/(n:ℝ)^k at hlt
    rw [← mul_div_assoc, ← sub_div] at hlt
    have hl := (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos hnR k)).mp hlt
    change (a n:ℝ)-s*(n:ℝ)^c ≤ (a (j n):ℝ)-s*(j n:ℝ)^c
    rw [he]
    linarith
  have bounded_below {s : ℝ} (hs : s*D < I) :
      ∃ B : ℝ, ∀ n : ℕ, s*(n:ℝ)^c-(a n : ℝ) ≤ B := by
    have hf := hi.sub (hd.const_mul s)
    apply barrier_bounded (j:=j)
    filter_upwards [(tendsto_order.1 hf).1 0 (sub_pos.mpr hs),hj,
      eventually_ge_atTop (3:ℕ)] with n hlt hsmall hn
    refine ⟨hsmall,?_⟩
    have he : (a n : ℝ) = (a (a (a (n-1))) : ℝ) + (a (j n) : ℝ) := by
      exact_mod_cast hr n hn
    have hnR : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
    change 0 < (a (a (a (n-1))):ℝ)/(n:ℝ)^k
      - s * (((n:ℝ)^c-((j n:ℕ):ℝ)^c)/(n:ℝ)^k) at hlt
    rw [← mul_div_assoc, ← sub_div] at hlt
    have hl := (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos hnR k)).mp hlt
    change s*(n:ℝ)^c-(a n:ℝ) ≤ s*(j n:ℝ)^c-(a (j n):ℝ)
    rw [he]
    linarith
  have le_coeff {s : ℝ} (hs : I < s*D) : L ≤ s := by
    obtain ⟨B,hB⟩ := bounded_above hs
    have hlim := h.sub (tendsto_const_nhds (x:=s))
    have hle : ∀ᶠ n : ℕ in atTop, (a n:ℝ)/(n:ℝ)^c - s ≤ B/(n:ℝ)^c := by
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      have hnR : (0:ℝ) < n := by exact_mod_cast hn
      have hp := Real.rpow_pos_of_pos hnR c
      rw [sub_le_iff_le_add, ← (mul_div_cancel_right₀ _ hp.ne' : s*(n:ℝ)^c / (n:ℝ)^c = s),
        ← add_div, div_le_div_iff_of_pos_right hp]
      linarith [hB n]
    have h' := le_of_tendsto_of_tendsto hlim ((power_atTop hc).const_div_atTop B) hle
    linarith
  have ge_coeff {s : ℝ} (hs : s*D < I) : s ≤ L := by
    obtain ⟨B,hB⟩ := bounded_below hs
    have hlim := (tendsto_const_nhds (x:=s)).sub h
    have hle : ∀ᶠ n : ℕ in atTop, s - (a n:ℝ)/(n:ℝ)^c ≤ B/(n:ℝ)^c := by
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      have hnR : (0:ℝ) < n := by exact_mod_cast hn
      have hp := Real.rpow_pos_of_pos hnR c
      rw [← (mul_div_cancel_right₀ _ hp.ne' : s*(n:ℝ)^c / (n:ℝ)^c = s), ← sub_div,
        div_le_div_iff_of_pos_right hp]
      exact hB n
    have h' := le_of_tendsto_of_tendsto hlim ((power_atTop hc).const_div_atTop B) hle
    linarith
  rcases lt_trichotomy I (L*D) with hl | h | hg
  · have hc' : ContinuousAt (fun s : ℝ => s*D) L := continuousAt_id.mul continuousAt_const
    have hlarge : ∀ᶠ s in 𝓝 L, I < s*D := (tendsto_order.1 hc').1 I hl
    obtain ⟨s,hs,hsL⟩ := ((hlarge.filter_mono (nhdsWithin_le_nhds : 𝓝[<] L ≤ 𝓝 L)).and self_mem_nhdsWithin).exists
    exact ((not_lt_of_ge (le_coeff hs)) hsL).elim
  · exact h
  · have hc' : ContinuousAt (fun s : ℝ => s*D) L := continuousAt_id.mul continuousAt_const
    have hsmall : ∀ᶠ s in 𝓝 L, s*D < I := (tendsto_order.1 hc').2 I hg
    obtain ⟨s,hs,hsL⟩ := ((hsmall.filter_mono (nhdsWithin_le_nhds : 𝓝[>] L ≤ 𝓝 L)).and self_mem_nhdsWithin).exists
    exact ((not_lt_of_ge (ge_coeff hs)) hsL).elim



private theorem weaker_scale {f : ℕ → ℝ} {k t M : ℝ} (hkt : k < t)
    (h : Tendsto (fun n : ℕ => f n/(n:ℝ)^k) atTop (𝓝 M)) :
    Tendsto (fun n : ℕ => f n/(n:ℝ)^t) atTop (𝓝 0) := by
  have hz := (tendsto_rpow_neg_atTop (sub_pos.mpr hkt)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hz' : Tendsto (fun n : ℕ => (n:ℝ)^(k-t)) atTop (𝓝 0) := by
    simpa [Function.comp_def, neg_sub] using hz
  have hm : Tendsto (fun n : ℕ => (f n/(n:ℝ)^k) * (n:ℝ)^(k-t)) atTop (𝓝 0) := by
    simpa using h.mul hz'
  refine hm.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.rpow_sub hnR]
  field_simp [(Real.rpow_pos_of_pos hnR _).ne']

/-- This recurrence admits no positive-coefficient power asymptotic with
exponent strictly between zero and one. -/
theorem no_power_law {a : ℕ → ℕ} {c L : ℝ} (hc : 0 < c) (hc1 : c < 1) (hL : 0 < L)
    (hr : ∀ n ≥ 3, a n = a (a (a (n-1))) + a (n-a (n-1))) :
    ¬ Tendsto (fun n : ℕ => (a n : ℝ)/(n : ℝ)^c) atTop (𝓝 L) := by
  intro h
  have hI := triple_power hc hL h
  have hD := delay_power hc1 hL h
  have hpos : 0 < L * (L * L^c)^c := by positivity
  have he : c*c*c = c+c-1 := by
    rcases lt_trichotomy (c*c*c) (c+c-1) with hlt | he | hgt
    · have hz := weaker_scale (f:=fun n => (a (a (a (n-1))):ℝ)) hlt hI
      have C := barrier_rules hc hL h hr hz hD
      have hP : 0 < L*(c*L) := by positivity
      linarith
    · exact he
    · have hz := weaker_scale (f:=fun n => (n:ℝ)^c - ((n-a (n-1):ℕ):ℝ)^c) hgt hD
      have C := barrier_rules hc hL h hr hI hz
      linarith [mul_zero L]
  have hq : c*c+c = 1 := by
    have H : (c-1)*(c*c+c-1) = 0 := by linarith only [he]
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr hc1.ne))
  have hD' : Tendsto (fun n : ℕ => ((n:ℝ)^c-((n-a (n-1):ℕ):ℝ)^c)/(n:ℝ)^(c*c*c))
      atTop (𝓝 (c*L)) := by
    rwa [he]
  have hmatch := barrier_rules hc hL h hr hI hD'
  have heq : L * (L * L^c)^c = L*L := by
    rw [Real.mul_rpow hL.le (Real.rpow_nonneg hL.le _), ← Real.rpow_mul hL.le,
      ← Real.rpow_add hL, add_comm c, hq, Real.rpow_one]
  rw [heq] at hmatch
  have hh : 0 < (1-c) * (L*L) := by positivity
  nlinarith

end DelayGrowth


theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a087817.main) := by
  rintro ⟨a,ha,c,hc₀,hc₁,hlim⟩
  exact DelayGrowth.no_power_law (by linarith) (by linarith) (by norm_num) ha.2.2 hlim
