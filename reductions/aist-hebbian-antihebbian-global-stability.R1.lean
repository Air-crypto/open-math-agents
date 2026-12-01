import OMAStatements.S_aist_hebbian_antihebbian_global_stability

open Set Filter Topology

namespace RankOneNetwork

variable {ι : Type*} [Fintype ι]

theorem positive_top {u v : ℝ → ℝ}
    (hv : ∀ t : ℝ, 0 ≤ t → 0 < v t)
    (hu : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt u (2 * u t * (1 / v t - 1)) (Ici 0) t)
    (h0 : u 0 ≠ 0) :
    ∀ t : ℝ, 0 ≤ t → 0 < (u t)^2 := by
  let z : ℝ → ℝ := fun t => Real.exp (4*t) * (u t)^2
  have hz (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt z (4 * Real.exp (4*t) * (u t)^2 / v t) (Ici 0) t := by
    have h := (((hasDerivAt_id t).const_mul (4:ℝ)).exp.hasDerivWithinAt).mul ((hu t ht).pow 2)
    convert h using 1 <;> try rfl
    simp [Pi.pow_apply]
    field_simp [(hv t ht).ne']
    <;> ring
  have hmon : MonotoneOn z (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    · exact fun t ht => (hz t ht).continuousWithinAt
    · intro t ht
      exact (hz t (interior_subset ht)).mono interior_subset
    · intro t ht
      exact div_nonneg (by positivity) (hv t (interior_subset ht)).le
  intro t ht
  have hzt := hmon (show (0:ℝ) ∈ Ici 0 by simp) ht ht
  have hp : 0 < z 0 := by dsimp [z]; positivity
  by_contra! hn
  have hnn : z t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hn
  linarith

theorem q_deriv {μ : ι → ℝ} {u : ι → ℝ → ℝ} {v : ℝ → ℝ} {t : ℝ}
    (hv : 0 < v t)
    (hu : ∀ i, HasDerivWithinAt (u i) (2 * u i t * (μ i / v t - 1)) (Ici 0) t) :
    HasDerivWithinAt ((fun t => (∑ i, μ i * (u i t)^2)))
      (4 / v t * ((1-v t)*(∑ i, μ i * (u i t)^2) - (∑ i, μ i * (1 - μ i) * (u i t)^2))) (Ici 0) t := by
  have hq' : HasDerivWithinAt ((fun t => (∑ i, μ i * (u i t)^2)))
      (∑ i, μ i * ((2:ℝ) * (u i t)^1 * (2*u i t*(μ i/v t-1)))) (Ici 0) t := by
    have hs := HasDerivWithinAt.sum (u := Finset.univ) fun i _ =>
      HasDerivWithinAt.const_mul (μ i) ((hu i).pow 2)
    convert hs using 1 <;> try rfl
    funext x
    simp [Finset.sum_apply, Pi.pow_apply]
  convert hq' using 1
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  field_simp [hv.ne']
  ring

theorem energy_deriv {τ : ℝ} (hτ : 0 < τ)
    {μ : ι → ℝ} {u : ι → ℝ → ℝ} {v : ℝ → ℝ} {j : ι} (hmj : μ j = 1)
    {t : ℝ} (hv : 0 < v t) (hj : u j t ≠ 0)
    (hu : ∀ i, HasDerivWithinAt (u i) (2 * u i t * (μ i / v t - 1)) (Ici 0) t)
    (hdv : HasDerivWithinAt v (((∑ i, μ i * (u i t)^2) - (v t)^3) / (τ * (v t)^2)) (Ici 0) t) :
    HasDerivWithinAt ((fun t => ((∑ i, μ i * (u i t)^2) - 1 - Real.log ((u j t)^2) + 4*τ*((v t)^3/3 - (v t)^2/2 + 1/6))))
      (4 / v t * ((v t - 1) * (1 - (v t)^3) - (∑ i, μ i * (1 - μ i) * (u i t)^2))) (Ici 0) t := by
  have hq := q_deriv hv hu
  have hlog := (((hu j).pow 2).log (pow_ne_zero _ hj))
  have hp := HasDerivWithinAt.const_mul (4*τ)
    ((((hdv.pow 3).div_const 3).sub ((hdv.pow 2).div_const 2)).add_const (1/6))
  have h := ((hq.sub_const 1).sub hlog).add hp
  convert h using 1 <;> try rfl
  simp [hmj, Pi.pow_apply]
  field_simp [hv.ne', hτ.ne', hj]
  <;> ring

theorem energy_nonneg {τ : ℝ} (hτ : 0 < τ) {μ : ι → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) {u : ι → ℝ → ℝ} {v : ℝ → ℝ} {j : ι}
    (hmj : μ j = 1) {t : ℝ} (hv : 0 < v t) (hj : u j t ≠ 0) :
    0 ≤ ((∑ i, μ i * (u i t)^2) - 1 - Real.log ((u j t)^2) + 4*τ*((v t)^3/3 - (v t)^2/2 + 1/6)) := by
  classical
  have hz : 0 < (u j t)^2 := sq_pos_of_ne_zero hj
  have hq : (u j t)^2 ≤ (∑ i, μ i * (u i t)^2) := by
    calc
      (u j t)^2 = μ j * (u j t)^2 := by rw [hmj, one_mul]
      _ ≤ (∑ i, μ i * (u i t)^2) := by
        exact Finset.single_le_sum (f := fun i => μ i * (u i t)^2)
          (fun i _ => mul_nonneg (hμ i) (sq_nonneg _)) (Finset.mem_univ j)
  have hl := Real.log_le_sub_one_of_pos hz
  have hpot : 0 ≤ (v t)^3 / 3 - (v t)^2 / 2 + (1:ℝ)/6 := by
    rw [show (v t)^3 / 3 - (v t)^2/2 + (1:ℝ)/6 = (v t-1)^2 * (2*v t+1)/6 by ring]
    positivity
  have hp : 0 ≤ 4*τ * ((v t)^3/3 - (v t)^2/2 + 1/6) := mul_nonneg (by positivity) hpot
  change 0 ≤ (∑ i, μ i * (u i t)^2) - 1 - Real.log ((u j t)^2) + _
  linarith only [hq, hl, hp]


theorem forcing_lower {f g : ℝ → ℝ} {a l : ℝ} (ha : 0 < a)
    (hf : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt f (a*(g t-f t)) (Ici 0) t)
    (hg : ∀ t : ℝ, 0 ≤ t → l ≤ g t) (h0 : l ≤ f 0) :
    ∀ t : ℝ, 0 ≤ t → l ≤ f t := by
  let z : ℝ → ℝ := fun t => Real.exp (a*t) * (f t-l)
  have hz (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt z (a * Real.exp (a*t) * (g t-l)) (Ici 0) t := by
    have h := (((hasDerivAt_id t).const_mul a).exp.hasDerivWithinAt).mul ((hf t ht).sub_const l)
    convert h using 1 <;> try rfl
    simp
    ring
  have hm : MonotoneOn z (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    · exact fun t ht => (hz t ht).continuousWithinAt
    · exact fun t ht => (hz t (interior_subset ht)).mono interior_subset
    · intro t ht
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (hg t (interior_subset ht)))
  intro t ht
  have hzz : 0 ≤ z t := (show 0 ≤ z 0 by simpa [z] using sub_nonneg.mpr h0).trans
    (hm (show (0:ℝ) ∈ Ici 0 by simp) ht ht)
  change 0 ≤ Real.exp (a*t) * (f t-l) at hzz
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hzz (Real.exp_pos _))

theorem forcing_upper {f g : ℝ → ℝ} {a r : ℝ} (ha : 0 < a)
    (hf : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt f (a*(g t-f t)) (Ici 0) t)
    (hg : ∀ t : ℝ, 0 ≤ t → g t ≤ r) (h0 : f 0 ≤ r) :
    ∀ t : ℝ, 0 ≤ t → f t ≤ r := by
  have hf' (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt (-f) (a*((-g) t-(-f) t)) (Ici 0) t := by
    convert (hf t ht).neg using 1 <;> try rfl
    simp only [Pi.neg_apply]
    ring
  simpa only [Pi.neg_apply, neg_le_neg_iff] using
    forcing_lower (l := -r) ha hf' (fun t ht => neg_le_neg (hg t ht)) (neg_le_neg h0)

theorem energy_bounds {τ : ℝ} (hτ : 0 < τ) {μ : ι → ℝ}
    (hμ : ∀ i, 0 < μ i ∧ μ i ≤ 1) {u : ι → ℝ → ℝ} {v : ℝ → ℝ} {j : ι}
    (hmj : μ j = 1) (hj0 : u j 0 ≠ 0)
    (hv : ∀ t : ℝ, 0 ≤ t → 0 < v t)
    (hu : ∀ t : ℝ, 0 ≤ t → ∀ i,
      HasDerivWithinAt (u i) (2 * u i t * (μ i / v t - 1)) (Ici 0) t)
    (hdv : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt v (((∑ i, μ i * (u i t)^2) - (v t)^3) / (τ * (v t)^2)) (Ici 0) t) :
    ∃ m B Q : ℝ, 0 < m ∧ 0 < B ∧ 0 < Q ∧
      ∀ t : ℝ, 0 ≤ t → m ≤ v t ∧ v t ≤ B ∧ (u j t)^2 > 0 ∧ (∑ i, μ i * (u i t)^2) ≤ Q := by
  classical
  have hz := positive_top (u := u j) hv (fun t ht => by simpa [hmj] using hu t ht j) hj0
  have hj (t : ℝ) (ht : 0 ≤ t) : u j t ≠ 0 := by
    intro h
    have := hz t ht
    simp [h] at this
  let E := (fun t => ((∑ i, μ i * (u i t)^2) - 1 - Real.log ((u j t)^2) + 4*τ*((v t)^3/3 - (v t)^2/2 + 1/6)))
  have hk (t : ℝ) (ht : 0 ≤ t) := energy_deriv hτ hmj (hv t ht) (hj t ht) (hu t ht) (hdv t ht)
  have hnonneg (t : ℝ) : 0 ≤ (∑ i, μ i * (1 - μ i) * (u i t)^2) := by
    exact Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hμ i).1.le (sub_nonneg.mpr (hμ i).2)) (sq_nonneg _)
  have hD (t : ℝ) (ht : 0 ≤ t) :
      4 / v t * ((v t - 1) * (1-v t^3) - (∑ i, μ i * (1 - μ i) * (u i t)^2)) ≤ 0 := by
    rw [show (v t-1)*(1-v t^3) = -(v t-1)^2 * (v t^2+v t+1) by ring]
    have hvp := hv t ht
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    have hp := mul_nonneg (sq_nonneg (v t-1)) (show 0 ≤ v t^2+v t+1 by positivity)
    linarith [hnonneg t]
  have hanti : AntitoneOn E (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    · exact fun t ht => (hk t ht).continuousWithinAt
    · exact fun t ht => (hk t (interior_subset ht)).mono interior_subset
    · exact fun t ht => hD t (interior_subset ht)
  have hE0 : 0 ≤ E 0 := energy_nonneg hτ (fun i => (hμ i).1.le) hmj (hv 0 le_rfl) hj0
  have hqlo (t : ℝ) : (u j t)^2 ≤ (∑ i, μ i * (u i t)^2) := by
    calc
      (u j t)^2 = μ j * (u j t)^2 := by simp [hmj]
      _ ≤ (∑ i, μ i * (u i t)^2) := by
        exact Finset.single_le_sum (f := fun i => μ i * (u i t)^2)
          (fun i _ => mul_nonneg (hμ i).1.le (sq_nonneg _)) (Finset.mem_univ j)
  let Q := 2*(E 0+1)
  let l := Real.exp (-(E 0+1))
  have hpot (t : ℝ) (ht : 0 ≤ t) :
      0 ≤ 4*τ*((v t)^3/3 - (v t)^2/2 + 1/6) := by
    rw [show (v t)^3/3 - (v t)^2/2 + (1:ℝ)/6 = (v t-1)^2*(2*v t+1)/6 by ring]
    have := hv t ht
    positivity
  have hpair (t : ℝ) (ht : 0 ≤ t) : l ≤ (∑ i, μ i * (u i t)^2) ∧ (∑ i, μ i * (u i t)^2) ≤ Q := by
    have hqpos := (hz t ht).trans_le (hqlo t)
    have hE := hanti (show (0:ℝ) ∈ Ici 0 by simp) ht ht
    change (∑ i, μ i * (u i t)^2) - 1 - Real.log (u j t^2) +
      4*τ*((v t)^3/3 - (v t)^2/2 + 1/6) ≤ E 0 at hE
    have hlz : -(E 0+1) ≤ Real.log (u j t^2) := by
      linarith [hpot t ht, hqpos]
    have hl := Real.exp_le_exp.mpr hlz
    rw [Real.exp_log (hz t ht)] at hl
    have hlog := Real.log_le_log (hz t ht) (hqlo t)
    have hqhalf : 0 < (∑ i, μ i * (u i t)^2) / 2 := by positivity
    have hhalf := Real.log_le_sub_one_of_pos hqhalf
    rw [Real.log_div hqpos.ne' (by norm_num)] at hhalf
    have hlogtwo := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num)
    refine ⟨hl.trans (hqlo t), ?_⟩
    dsimp only [Q]
    linarith [hpot t ht]
  let m := min (1:ℝ) (min ((v 0)^3) l)
  let B := max (1:ℝ) (max ((v 0)^3) Q)
  have hm : 0 < m := by
    dsimp [m,l]
    exact lt_min (by norm_num) (lt_min (pow_pos (hv 0 le_rfl) _) (Real.exp_pos _))
  have hB : 0 < B := lt_of_lt_of_le (by norm_num : 0 < (1:ℝ)) (le_max_left _ _)
  have hQ : 0 < Q := by dsimp [Q]; linarith
  have hy (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt (v^3) (3 / τ * ((∑ i, μ i * (u i t)^2) - v t^3)) (Ici 0) t := by
    convert (hdv t ht).pow 3 using 1 <;> try rfl
    norm_num [Pi.pow_apply]
    field_simp [hτ.ne', (hv t ht).ne']
    <;> ring
  have hylo := forcing_lower (l:=m) (by positivity : 0 < 3/τ) hy
    (fun t ht => ((min_le_right _ _).trans (min_le_right _ _)).trans (hpair t ht).1)
    ((min_le_right _ _).trans (min_le_left _ _))
  have hyhi := forcing_upper (r:=B) (by positivity : 0 < 3/τ) hy
    (fun t ht => (hpair t ht).2.trans ((le_max_right _ _).trans (le_max_right _ _)))
    ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨m,B,Q,hm,hB,hQ,?_⟩
  intro t ht
  refine ⟨?_, ?_, hz t ht, (hpair t ht).2⟩
  · by_contra! hc
    have hvle : v t ≤ 1 := hc.le.trans (min_le_left _ _)
    have hpow : v t^3 ≤ v t := by
      have hp : v t^3 ≤ v t^1 := pow_le_pow_of_le_one (hv t ht).le hvle (by norm_num)
      simpa using hp
    exact hc.not_ge ((hylo t ht).trans hpow)
  · by_contra! hc
    have hvge : 1 ≤ v t := (le_max_left _ _).trans hc.le
    have hpow : v t ≤ v t^3 := by
      have hp : v t^1 ≤ v t^3 := pow_le_pow_right₀ hvge (by norm_num)
      simpa using hp
    exact hc.not_ge (hpow.trans (hyhi t ht))


open scoped NNReal
theorem tendsto_of_square_dissipation {E e f : ℝ → ℝ} {c a : ℝ} {K : ℝ≥0}
    (hc : 0 < c) (hE : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt E (e t) (Ici 0) t)
    (hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ E t)
    (hf : LipschitzOnWith K f (Ici 0))
    (he : ∀ t : ℝ, 0 ≤ t → e t ≤ -c * (f t - a)^2) :
    Tendsto f atTop (𝓝 a) := by
  have hanti : AntitoneOn E (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    · exact fun t ht => (hE t ht).continuousWithinAt
    · exact fun t ht => (hE t (interior_subset ht)).mono interior_subset
    · intro t ht
      exact (he t (interior_subset ht)).trans (by nlinarith [sq_nonneg (f t - a)])
  let L := sInf (E '' Ici (0:ℝ))
  have hbdd : BddBelow (E '' Ici (0:ℝ)) := by
    exact ⟨0, by rintro r ⟨t, ht, rfl⟩; exact hnonneg t ht⟩
  have hL (t : ℝ) (ht : 0 ≤ t) : L ≤ E t := csInf_le hbdd ⟨t, ht, rfl⟩
  apply Metric.tendsto_atTop.2
  intro ε hε
  let δ : ℝ := ε / (2 * ((K:ℝ)+1))
  let γ : ℝ := c * (ε/2)^2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hγ : 0 < γ := by dsimp [γ]; exact mul_pos hc (sq_pos_of_pos (by linarith))
  have hboundδ : (K:ℝ) * δ ≤ ε / 2 := by
    dsimp [δ]
    have hden : 0 < 2 * ((K:ℝ)+1) := by positivity
    rw [← mul_div_assoc, div_le_iff₀ hden]
    nlinarith
  obtain ⟨T,hT,hET⟩ : ∃ T : ℝ, 0 ≤ T ∧ E T < L+γ*δ := by
    by_contra! hm
    have hn : (E '' Ici (0:ℝ)).Nonempty := ⟨E 0, ⟨0, by simp, rfl⟩⟩
    have hl : L+γ*δ ≤ L := le_csInf hn (by rintro r ⟨t,ht,rfl⟩; exact hm t ht)
    linarith only [hl, mul_pos hγ hδ]
  refine ⟨T, ?_⟩
  intro t htt
  change dist (f t) a < ε
  rw [Real.dist_eq]
  by_contra! hbad
  have ht : 0 ≤ t := hT.trans htt
  have hslip (s : ℝ) (hs : s ∈ Icc t (t+δ)) : ε/2 ≤ |f s-a| := by
    have ht' : t ∈ Ici (0:ℝ) := ht
    have hs' : s ∈ Ici (0:ℝ) := ht.trans hs.1
    have hdist := hf.dist_le_mul s hs' t ht'
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)] at hdist
    have hclose := (mul_le_mul_of_nonneg_left (show s-t ≤ δ by linarith [hs.2]) K.coe_nonneg).trans hboundδ
    have htri := abs_sub_le (f t) (f s) a
    rw [abs_sub_comm (f t) (f s)] at htri
    linarith only [hbad, htri, hdist, hclose]
  have hseg : AntitoneOn (fun s => E s + γ*s) (Icc t (t+δ)) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    · intro s hs
      have h := (hE s (ht.trans hs.1)).add ((hasDerivAt_id s).const_mul γ).hasDerivWithinAt
      exact (h.mono (fun z hz => ht.trans hz.1)).continuousWithinAt
    · intro s hs
      have h := (hE s (ht.trans (interior_subset hs).1)).add
        ((hasDerivAt_id s).const_mul γ).hasDerivWithinAt
      exact (h.mono (fun z hz => ht.trans (interior_subset hz).1))
    · intro s hs
      have hsq : (ε/2)^2 ≤ (f s-a)^2 := by
        have h := pow_le_pow_left₀ (show 0 ≤ ε/2 by positivity) (hslip s (interior_subset hs)) 2
        simpa only [sq_abs] using h
      have h := he s (ht.trans (interior_subset hs).1)
      have hmul := mul_le_mul_of_nonneg_left hsq hc.le
      change e s + γ * (1:ℝ) ≤ 0
      dsimp [γ]
      linarith
  have hv := hseg (left_mem_Icc.2 (by linarith : t ≤ t+δ)) (right_mem_Icc.2 (by linarith : t ≤ t+δ))
    (by linarith : t ≤ t+δ)
  have hbase := hanti hT ht htt
  have htop := hL (t+δ) (by linarith)
  linarith only [hv, hbase, htop, hET]


theorem tendsto_derivative_zero {g d : ℝ → ℝ} {L : ℝ} {K : ℝ≥0}
    (hlim : Tendsto g atTop (𝓝 L))
    (hd : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt g (d t) (Ici 0) t)
    (hl : LipschitzOnWith K d (Ici 0)) :
    Tendsto d atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  let δ : ℝ := ε/(2*((K:ℝ)+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hbound : (K:ℝ) * δ ≤ ε/2 := by
    dsimp [δ]
    have hden : 0 < 2*((K:ℝ)+1) := by positivity
    rw [← mul_div_assoc, div_le_iff₀ hden]
    nlinarith
  obtain ⟨T,hT⟩ := Metric.tendsto_atTop.1 hlim (ε*δ/4) (by positivity)
  refine ⟨max T 0, ?_⟩
  intro t ht
  have htT : T ≤ t := (le_max_left _ _).trans ht
  have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
  have htx : t < t+δ := by linarith
  have hcont : ContinuousOn g (Icc t (t+δ)) := by
    intro y hy
    exact ((hd y (ht0.trans hy.1)).mono (fun z hz => ht0.trans hz.1)).continuousWithinAt
  have hxder (y : ℝ) (hy : y ∈ Ioo t (t+δ)) : HasDerivAt g (d y) y := by
    have hpos : 0 < y := ht0.trans_lt hy.1
    exact (hd y hpos.le).hasDerivAt (Ici_mem_nhds hpos)
  obtain ⟨s,hs,hslope⟩ := exists_hasDerivAt_eq_slope g d htx hcont hxder
  have htdiff := hT t htT
  have hx := hT (t+δ) (htT.trans htx.le)
  rw [Real.dist_eq] at htdiff hx
  have htri := abs_sub_le (g (t+δ)) L (g t)
  rw [abs_sub_comm L (g t)] at htri
  have hsmall : |d s| < ε/2 := by
    rw [hslope, abs_div, show t+δ-t=δ by ring, abs_of_pos hδ, div_lt_iff₀ hδ]
    linarith only [htri, htdiff, hx]
  have hds := hl.dist_le_mul s (ht0.trans hs.1.le) t ht0
  rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)] at hds
  have hdel := (mul_le_mul_of_nonneg_left (show s-t ≤ δ by linarith [hs.2]) K.coe_nonneg).trans hbound
  have hδtri := abs_sub_le (d t) (d s) 0
  rw [abs_sub_comm (d t) (d s), sub_zero, sub_zero] at hδtri
  rw [Real.dist_eq, sub_zero]
  linarith only [hsmall, hds, hdel, hδtri]


open scoped NNReal

private theorem lipschitz_from_bound {f d : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt f (d t) (Ici 0) t)
    (hd : ∀ t : ℝ, 0 ≤ t → |d t| ≤ C) :
    LipschitzOnWith ⟨C,hC⟩ f (Ici 0) := by
  apply (convex_Ici (0:ℝ)).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hf
  intro t ht
  exact_mod_cast (show ‖d t‖ ≤ C by simpa [Real.norm_eq_abs] using hd t ht)

theorem normalized_convergence {τ : ℝ} (hτ : 0 < τ) {μ : ι → ℝ}
    (hμ : ∀ i, 0 < μ i ∧ μ i ≤ 1) {u : ι → ℝ → ℝ} {v : ℝ → ℝ} {j : ι}
    (hmj : μ j = 1) (hj0 : u j 0 ≠ 0)
    (hv : ∀ t : ℝ, 0 ≤ t → 0 < v t)
    (hu : ∀ t : ℝ, 0 ≤ t → ∀ i,
      HasDerivWithinAt (u i) (2 * u i t * (μ i / v t - 1)) (Ici 0) t)
    (hdv : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt v (((∑ i, μ i * (u i t)^2) - (v t)^3) / (τ * (v t)^2)) (Ici 0) t) :
    Tendsto v atTop (𝓝 1) ∧ Tendsto ((fun t => (∑ i, μ i * (u i t)^2))) atTop (𝓝 1) ∧
      ∀ i, μ i < 1 → Tendsto (u i) atTop (𝓝 0) := by
  classical
  obtain ⟨m,B,Q,hm,hB,hQ,hb⟩ := energy_bounds hτ hμ hmj hj0 hv hu hdv
  have hqnon (t : ℝ) : 0 ≤ (∑ i, μ i * (u i t)^2) := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hμ i).1.le (sq_nonneg _)
  have hdef (t : ℝ) : 0 ≤ (∑ i, μ i * (1 - μ i) * (u i t)^2) ∧ (∑ i, μ i * (1 - μ i) * (u i t)^2) ≤ (∑ i, μ i * (u i t)^2) := by
    exact ⟨Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (hμ i).1.le (sub_nonneg.mpr (hμ i).2)) (sq_nonneg _),
      Finset.sum_le_sum fun i _ => by
        have hp := mul_nonneg (sq_nonneg (μ i)) (sq_nonneg (u i t))
        nlinarith⟩
  have hbpow (n : ℕ) (t : ℝ) (ht : 0 ≤ t) : v t^n ≤ B^n :=
    pow_le_pow_left₀ (hv t ht).le (hb t ht).2.1 n
  let E := (fun t => ((∑ i, μ i * (u i t)^2) - 1 - Real.log ((u j t)^2) + 4*τ*((v t)^3/3 - (v t)^2/2 + 1/6)))
  let e := fun t => 4 / v t * ((v t - 1) * (1-v t^3) - (∑ i, μ i * (1 - μ i) * (u i t)^2))
  have hj (t : ℝ) (ht : 0 ≤ t) : u j t ≠ 0 := by
    intro h
    have hz := (hb t ht).2.2.1
    simp [h] at hz
  have hE (t : ℝ) (ht : 0 ≤ t) := energy_deriv hτ hmj (hv t ht) (hj t ht) (hu t ht) (hdv t ht)
  have hEnon (t : ℝ) (ht : 0 ≤ t) : 0 ≤ E t := energy_nonneg hτ
    (fun i => (hμ i).1.le) hmj (hv t ht) (hj t ht)
  have hav (t : ℝ) (ht : 0 ≤ t) : |(∑ i, μ i * (u i t)^2) - v t^3| ≤ Q+B^3 := by
    rw [abs_le]
    have hq₁ := hqnon t
    have hq₂ := (hb t ht).2.2.2
    have hv₁ := pow_nonneg (hv t ht).le 3
    have hv₂ := hbpow 3 t ht
    constructor <;> linarith
  have hv' (t : ℝ) (ht : 0 ≤ t) : |((∑ i, μ i * (u i t)^2) - v t^3) / (τ * v t^2)| ≤
      (Q+B^3)/(τ*m^2) := by
    rw [abs_div, abs_of_pos (by have := hv t ht; positivity : 0 < τ*v t^2)]
    have h1 : 0 < τ*m^2 := by positivity
    have h2 : τ*m^2 ≤ τ*v t^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le (hb t ht).1 2) hτ.le
    exact (div_le_div_of_nonneg_right (hav t ht) (by have := hv t ht; positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) h1 h2)
  have hvLip := lipschitz_from_bound (by positivity : 0 ≤ (Q+B^3)/(τ*m^2)) hdv hv'
  have henergy (t : ℝ) (ht : 0 ≤ t) {z : ℝ} (hz : 0 ≤ z)
      (hcomp : z ≤ (v t-1)^2*(v t^2+v t+1) + (∑ i, μ i * (1 - μ i) * (u i t)^2)) :
      e t ≤ -(4/B)*z := by
    have hp := hv t ht
    have hf : 4/B ≤ 4/v t := div_le_div_of_nonneg_left (by norm_num) hp (hb t ht).2.1
    have hu := mul_le_mul_of_nonneg_right hf hz
    have hw := mul_le_mul_of_nonneg_left hcomp (show 0 ≤ 4/v t by positivity)
    change (4/v t)*((v t-1)*(1-v t^3) - (∑ i, μ i * (1 - μ i) * (u i t)^2)) ≤ _
    rw [show (v t-1)*(1-v t^3) = -((v t-1)^2*(v t^2+v t+1)) by ring]
    nlinarith only [hu,hw]
  have hvlim : Tendsto v atTop (𝓝 1) := by
    apply tendsto_of_square_dissipation (c := 4/B) (by positivity) hE hEnon hvLip
    intro t ht
    apply henergy t ht (sq_nonneg _)
    have hv' := hv t ht
    have hp := mul_nonneg (sq_nonneg (v t-1)) (show 0 ≤ v t^2+v t by positivity)
    nlinarith only [hp, (hdef t).1]
  have hq' (t : ℝ) (ht : 0 ≤ t) :
      |4 / v t * ((1-v t)*(∑ i, μ i * (u i t)^2) - (∑ i, μ i * (1 - μ i) * (u i t)^2))| ≤ (4/m)*((1+B)*Q+Q) := by
    have hvp := hv t ht
    have hqb := (hb t ht).2.2.2
    have h1 : |1-v t| ≤ 1+B := by
      rw [abs_le]
      constructor <;> linarith [(hb t ht).2.1]
    have h2 : |(1-v t)*(∑ i, μ i * (u i t)^2) - (∑ i, μ i * (1 - μ i) * (u i t)^2)| ≤ (1+B)*Q+Q := by
      calc
        _ ≤ |(1-v t)*(∑ i, μ i * (u i t)^2)| + |(∑ i, μ i * (1 - μ i) * (u i t)^2)| := abs_sub _ _
        _ ≤ _ := by
          rw [abs_mul, abs_of_nonneg (hqnon t), abs_of_nonneg (hdef t).1]
          exact add_le_add
            (mul_le_mul h1 hqb (hqnon t) (by positivity)) ((hdef t).2.trans hqb)
    rw [abs_mul, abs_of_pos (by positivity : 0 < 4/v t)]
    exact mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hm (hb t ht).1)
      h2 (abs_nonneg _) (by positivity)
  have hql := lipschitz_from_bound (by positivity : 0 ≤ (4/m)*((1+B)*Q+Q))
    (fun t ht => q_deriv (hv t ht) (hu t ht)) hq'
  let y := fun t : ℝ => v t^3
  let d := fun t : ℝ => (3/τ)*((∑ i, μ i * (u i t)^2) - y t)
  have hy (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt y (d t) (Ici 0) t := by
    convert (hdv t ht).pow 3 using 1 <;> try rfl
    norm_num [y, d]
    field_simp [hτ.ne', (hv t ht).ne']
    <;> ring
  have hylim : Tendsto y atTop (𝓝 1) := by
    simpa [y] using hvlim.pow 3
  have hyl := lipschitz_from_bound (by positivity : 0 ≤ (3/τ)*(Q+B^3)) hy (by
    intro t ht
    change |(3/τ)*((∑ i, μ i * (u i t)^2)-v t^3)| ≤ _
    rw [abs_mul, abs_of_pos (show 0 < 3/τ by positivity)]
    exact mul_le_mul_of_nonneg_left (hav t ht) (by positivity))
  have hdl := (lipschitzWith_smul (3/τ : ℝ)).comp_lipschitzOnWith (hql.sub hyl)
  change LipschitzOnWith _ d (Ici 0) at hdl
  have hdlim := tendsto_derivative_zero hylim hy hdl
  have hqLim : Tendsto ((fun t => (∑ i, μ i * (u i t)^2))) atTop (𝓝 1) := by
    have hq' : (fun t => (τ/3)*d t+y t) = (fun t => (∑ i, μ i * (u i t)^2)) := by
      funext t
      dsimp [d]
      field_simp [hτ.ne']
      <;> ring
    rw [← hq']
    simpa using (tendsto_const_nhds.mul hdlim).add hylim
  refine ⟨hvlim, hqLim, ?_⟩
  intro i hi
  have hq_i (t : ℝ) : μ i * (u i t)^2 ≤ (∑ i, μ i * (u i t)^2) := by
    exact Finset.single_le_sum (f:=fun j => μ j*(u j t)^2)
      (fun j _ => mul_nonneg (hμ j).1.le (sq_nonneg _)) (Finset.mem_univ i)
  have hdef_i (t : ℝ) : μ i * (1-μ i) * (u i t)^2 ≤ (∑ i, μ i * (1 - μ i) * (u i t)^2) := by
    exact Finset.single_le_sum (f:=fun j => μ j*(1-μ j)*(u j t)^2)
      (fun j _ => mul_nonneg (mul_nonneg (hμ j).1.le (sub_nonneg.mpr (hμ j).2))
        (sq_nonneg _)) (Finset.mem_univ i)
  let R := Real.sqrt (Q/μ i)
  have hR : 0 < R := Real.sqrt_pos_of_pos (by have := (hμ i).1; positivity)
  have hUi (t : ℝ) (ht : 0 ≤ t) : |u i t| ≤ R := by
    have hs := (hq_i t).trans (hb t ht).2.2.2
    have h := (le_div_iff₀ (hμ i).1).mpr (by nlinarith only [hs] : (u i t)^2 * μ i ≤ Q)
    have hr := Real.sq_sqrt (show 0 ≤ Q/μ i by have := (hμ i).1; positivity)
    by_contra! hbad
    have hbad' := pow_lt_pow_left₀ hbad hR.le (by decide : (2:ℕ) ≠ 0)
    rw [sq_abs] at hbad'
    exact (not_lt.mpr h) (hr.symm ▸ hbad')
  have hu' (t : ℝ) (ht : 0 ≤ t) : |2*u i t*(μ i/v t-1)| ≤ 2*R*(1/m+1) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hpos : 0 ≤ μ i / v t := div_nonneg (hμ i).1.le (hv t ht).le
    have hs : μ i/v t ≤ 1/m := (div_le_div_of_nonneg_right (hμ i).2 (hv t ht).le).trans
      (div_le_div_of_nonneg_left (by norm_num) hm (hb t ht).1)
    have hs' : |μ i/v t-1| ≤ 1/m+1 := by
      rw [abs_le]
      constructor <;> linarith [show 0 ≤ 1/m by positivity]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hUi t ht) (by norm_num)) hs'
      (abs_nonneg _) (by positivity)
  apply tendsto_of_square_dissipation (c := (4/B)*(μ i*(1-μ i))) (by have := (hμ i).1; positivity)
    hE hEnon (lipschitz_from_bound (by positivity) (fun t ht => hu t ht i) hu')
  intro t ht
  have hz : 0 ≤ μ i*(1-μ i)*(u i t)^2 := by have := (hμ i).1; positivity
  have hder := henergy t ht hz ((hdef_i t).trans (le_add_of_nonneg_left (by
    have := hv t ht
    positivity)))
  simpa only [e, sub_zero, neg_mul, mul_assoc] using hder


theorem normalized_limit {τ : ℝ} (hτ : 0 < τ) {μ : ι → ℝ}
    (hμ : ∀ i, 0 < μ i ∧ μ i ≤ 1) {u : ι → ℝ → ℝ} {v : ℝ → ℝ} {j : ι}
    (hmj : μ j = 1) (hgap : ∀ i, i ≠ j → μ i < 1) (hj0 : u j 0 ≠ 0)
    (hv : ∀ t : ℝ, 0 ≤ t → 0 < v t)
    (hu : ∀ t : ℝ, 0 ≤ t → ∀ i,
      HasDerivWithinAt (u i) (2 * u i t * (μ i / v t - 1)) (Ici 0) t)
    (hdv : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt v (((∑ i, μ i * (u i t)^2) - (v t)^3) / (τ * (v t)^2)) (Ici 0) t) :
    Tendsto v atTop (𝓝 1) ∧ ∃ sign : ℝ, sign^2 = 1 ∧
      Tendsto (u j) atTop (𝓝 sign) ∧ ∀ i, i ≠ j → Tendsto (u i) atTop (𝓝 0) := by
  classical
  obtain ⟨hvl,hql,hul⟩ := normalized_convergence hτ hμ hmj hj0 hv hu hdv
  let rest := fun t => ∑ i ∈ Finset.univ.erase j, μ i * (u i t)^2
  have hrest : Tendsto rest atTop (𝓝 0) := by
    have hh (i : ι) (hi : i ∈ Finset.univ.erase j) :
        Tendsto (fun t => μ i*(u i t)^2) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x:=μ i)).mul ((hul i (hgap i (Finset.ne_of_mem_erase hi))).pow 2)
    simpa [rest] using (tendsto_finsetSum _ hh)
  have hsplit (t : ℝ) : rest t + (u j t)^2 = (∑ i, μ i * (u i t)^2) := by
    dsimp only [rest]
    have h := Finset.sum_erase_add Finset.univ (fun i => μ i * (u i t)^2) (Finset.mem_univ j)
    change _ + μ j * (u j t)^2 = _ at h
    rwa [hmj, one_mul] at h
  have hsquare : Tendsto (fun t => (u j t)^2) atTop (𝓝 1) := by
    have hfun : (fun t => (∑ i, μ i * (u i t)^2) - rest t) = (fun t => (u j t)^2) := by
      funext t
      linarith only [hsplit t]
    have h := hql.sub hrest
    simpa [hfun] using h
  have habs : Tendsto (fun t => |u j t|) atTop (𝓝 1) := by
    have h := (Real.continuous_sqrt.continuousAt (x:=1)).tendsto.comp hsquare
    change Tendsto (fun t => Real.sqrt ((u j t)^2)) atTop (𝓝 (Real.sqrt 1)) at h
    simpa [Real.sqrt_sq_eq_abs] using h
  have hp := positive_top (u:=u j) hv (fun t ht => by simpa [hmj] using hu t ht j) hj0
  have hnv (t : ℝ) (ht : 0 ≤ t) : u j t ≠ 0 := by
    intro h
    have hh := hp t ht
    simp [h] at hh
  have hcont (t : ℝ) : ContinuousOn (u j) (Icc 0 t) := fun s hs =>
    ((hu s hs.1 j).mono (fun _ hz => hz.1)).continuousWithinAt
  have hpos : ∀ t : ℝ, 0 ≤ t → 0 < u j 0 → 0 < u j t := by
    intro t ht h0
    by_contra! hh
    obtain ⟨s,hs,hs0⟩ := intermediate_value_Icc' ht (hcont t) (show (0:ℝ) ∈ Icc (u j t) (u j 0) from ⟨hh,h0.le⟩)
    exact hnv s hs.1 hs0
  have hneg : ∀ t : ℝ, 0 ≤ t → u j 0 < 0 → u j t < 0 := by
    intro t ht h0
    by_contra! hh
    obtain ⟨s,hs,hs0⟩ := intermediate_value_Icc ht (hcont t) (show (0:ℝ) ∈ Icc (u j 0) (u j t) from ⟨h0.le,hh⟩)
    exact hnv s hs.1 hs0
  refine ⟨hvl, ?_⟩
  rcases lt_or_gt_of_ne hj0 with h0 | h0
  · refine ⟨-1, by norm_num, ?_, fun i hi => hul i (hgap i hi)⟩
    apply habs.neg.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simp [abs_of_neg (hneg t ht h0)]
  · refine ⟨1, by norm_num, ?_, fun i hi => hul i (hgap i hi)⟩
    apply habs.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simp [abs_of_pos (hpos t ht h0)]

end RankOneNetwork

open Matrix MeasureTheory

namespace RankOneNetwork

private theorem unitary_dot {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (i j : Fin n) :
    (fun k => hA.eigenvectorUnitary k i) ⬝ᵥ (fun k => hA.eigenvectorUnitary k j) =
      (if i = j then 1 else 0) := by
  have h : star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hj := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => B i j) h
  simpa only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply, dotProduct] using hj

private theorem top_eigenvector {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (c : ℝ) (hc : Module.finrank ℝ (OMA.S_aist_hebbian_antihebbian_global_stability.topSpace A c) = 1) :
    ∃ j : Fin n, c < hA.eigenvalues j ∧ (∀ i, i ≠ j → hA.eigenvalues i ≤ c) ∧
      OMA.S_aist_hebbian_antihebbian_global_stability.topSpace A c =
        Submodule.span ℝ {fun k => hA.eigenvectorUnitary k j} := by
  open OMA.S_aist_hebbian_antihebbian_global_stability in
  classical
  let P := topSpace A c
  have he : ∃ j : Fin n, c < hA.eigenvalues j := by
    by_contra! h
    have hp : P = ⊥ := by
      unfold P topSpace
      apply iSup_eq_bot.mpr
      intro value
      apply iSup_eq_bot.mpr
      intro hl
      by_contra! hb
      have he : Module.End.HasEigenvalue A.toLin' value := hb
      have hs := he.mem_spectrum
      rw [Matrix.spectrum_toLin', hA.spectrum_real_eq_range_eigenvalues] at hs
      obtain ⟨i, rfl⟩ := hs
      exact hl.not_ge (h i)
    change Module.finrank ℝ P = 1 at hc
    rw [hp, finrank_bot] at hc
    omega
  obtain ⟨j,hj⟩ := he
  let V : Fin n → (Fin n → ℝ) := fun i k => hA.eigenvectorUnitary k i
  have hmem (i : Fin n) (hi : c < hA.eigenvalues i) : V i ∈ P := by
    change V i ∈ topSpace A c
    apply Submodule.mem_iSup_of_mem (hA.eigenvalues i)
    apply Submodule.mem_iSup_of_mem hi
    apply Module.End.mem_eigenspace_iff.mpr
    exact hA.mulVec_eigenvectorBasis i
  have hnz (i : Fin n) : V i ≠ 0 := by
    intro hz
    have hh : V i ⬝ᵥ V i = 1 := by simpa [V] using unitary_dot hA i i
    rw [hz, zero_dotProduct] at hh
    norm_num at hh
  have hspan : Submodule.span ℝ {V j} = P := by
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (hmem j hj))
    change Module.finrank ℝ P ≤ _
    rw [show Module.finrank ℝ P = 1 from hc, finrank_span_singleton (hnz j)]
  refine ⟨j,hj, ?_, hspan.symm⟩
  intro i hi
  by_contra! bad
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hspan ▸ hmem i bad)
  have heq := congrArg (fun v : Fin n → ℝ => v ⬝ᵥ V i) hr
  have hu : V j ⬝ᵥ V i = 0 := by simpa [V, Ne.symm hi] using unitary_dot hA j i
  have hv : V i ⬝ᵥ V i = 1 := by simpa [V] using unitary_dot hA i i
  simpa [smul_dotProduct, hu, hv] using heq

end RankOneNetwork

open Matrix MeasureTheory Set

namespace RankOneNetwork

private theorem one_inv (M : Matrix (Fin 1) (Fin 1) ℝ) (hm : M 0 0 ≠ 0) :
    M⁻¹ = Matrix.of (fun _ _ => (M 0 0)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, Fin.sum_univ_one, hm]

private theorem orthogonal_factorization {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal hA.eigenvalues *
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  have h := hA.spectral_theorem
  let U := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  change A = U * Matrix.diagonal hA.eigenvalues * star U at h
  have hs : star U = Uᵀ := by
    ext i j
    simp [Matrix.star_apply]
  rwa [hs] at h

private theorem moment {n : ℕ} (A U : Matrix (Fin n) (Fin n) ℝ) (l w : Fin n → ℝ)
    (h : A = U * Matrix.diagonal l * Uᵀ) :
    w ⬝ᵥ (A *ᵥ w) = ∑ i, l i * ((w ᵥ* U) i)^2 := by
  rw [h, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.mulVec_transpose]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i hi
  rw [Matrix.mulVec_diagonal]
  ring

open OMA.S_aist_hebbian_antihebbian_global_stability

private theorem inv_mul_one_row {n : ℕ} (W : Matrix (Fin 1) (Fin n) ℝ)
    (M : Matrix (Fin 1) (Fin 1) ℝ) (hp : M 0 0 ≠ 0) :
    M⁻¹ * W = (M 0 0)⁻¹ • W := by
  rw [one_inv M hp]
  ext i j
  fin_cases i
  simp [Matrix.mul_apply]

private theorem rhsW_row {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (W : Matrix (Fin 1) (Fin n) ℝ) (M : Matrix (Fin 1) (Fin 1) ℝ) (hp : M 0 0 ≠ 0) :
    rhsW A W M 0 = (2:ℝ) • ((M 0 0)⁻¹ • (W 0 ᵥ* A) - W 0) := by
  rw [rhsW, inv_mul_one_row W M hp, Matrix.smul_mul]
  rfl

private theorem rhsM_entry {n : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (W : Matrix (Fin 1) (Fin n) ℝ) (M : Matrix (Fin 1) (Fin 1) ℝ) (hp : M 0 0 ≠ 0) :
    rhsM τ A W M 0 0 = (W 0 ⬝ᵥ A *ᵥ W 0 / (M 0 0)^2 - M 0 0) / τ := by
  rw [rhsM, inv_mul_one_row W M hp, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.smul_mul, one_inv M hp]
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.dotProduct_mulVec]
  change _ = ((W 0 ᵥ* A) ⬝ᵥ W 0 / (M 0 0)^2 - M 0 0) / τ
  have hdot : (W * A * Wᵀ) 0 0 = (W 0 ᵥ* A) ⬝ᵥ W 0 := rfl
  rw [hdot]
  simp only [Matrix.of_apply]
  ring

private theorem scalar_equations {n : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    {W : ℝ → Fin 1 → Fin n → ℝ} {M : ℝ → Fin 1 → Fin 1 → ℝ}
    (hs : IsSolution τ A W M) :
    let w := fun t => W t 0
    let m := fun t => M t 0 0
    ∀ t : ℝ, 0 ≤ t →
      0 < m t ∧
      HasDerivWithinAt w ((2:ℝ) • ((m t)⁻¹ • (w t ᵥ* A) - w t)) (Ici 0) t ∧
      HasDerivWithinAt m (((w t) ⬝ᵥ (A *ᵥ w t) / (m t)^2 - m t) / τ) (Ici 0) t := by
  dsimp
  intro t ht
  obtain ⟨hM, hW, hMd⟩ := hs t ht
  have hp : 0 < M t 0 0 := hM.diag_pos
  refine ⟨hp, ?_, ?_⟩
  · have h := (ContinuousLinearMap.proj (R:=ℝ) 0).hasFDerivAt.comp_hasDerivWithinAt t hW
    change HasDerivWithinAt (fun t => W t 0) ((rhsW A (Matrix.of (W t)) (Matrix.of (M t))) 0) _ _ at h
    rwa [rhsW_row A (Matrix.of (W t)) (Matrix.of (M t)) hp.ne'] at h
  · have hrow := (ContinuousLinearMap.proj (R:=ℝ) 0).hasFDerivAt.comp_hasDerivWithinAt t hMd
    have h := (ContinuousLinearMap.proj (R:=ℝ) 0).hasFDerivAt.comp_hasDerivWithinAt t hrow
    change HasDerivWithinAt (fun t => M t 0 0) (rhsM τ A (Matrix.of (W t)) (Matrix.of (M t)) 0 0) _ _ at h
    rwa [rhsM_entry τ A (Matrix.of (W t)) (Matrix.of (M t)) hp.ne'] at h

end RankOneNetwork

namespace RankOneNetwork

private theorem scaled_equations {n : ℕ} {τ ell : ℝ} (hτ : 0 < τ) (hell : 0 < ell)
    {A U : Matrix (Fin n) (Fin n) ℝ} {l : Fin n → ℝ}
    (hA : A = U * Matrix.diagonal l * Uᵀ) (hU : Uᵀ * U = 1)
    {W : ℝ → Fin 1 → Fin n → ℝ} {M : ℝ → Fin 1 → Fin 1 → ℝ}
    (hs : OMA.S_aist_hebbian_antihebbian_global_stability.IsSolution τ A W M) :
    let μ := fun i => l i / ell
    let u := fun i t => (W t 0 ᵥ* U) i / ell
    let v := fun t => M t 0 0 / ell
    ∀ t : ℝ, 0 ≤ t → 0 < v t ∧
      (∀ i : Fin n,
        HasDerivWithinAt (u i) (2 * u i t * (μ i / v t - 1)) (Ici 0) t) ∧
      HasDerivWithinAt v (((∑ i, μ i * (u i t)^2) - (v t)^3) / (τ * (v t)^2)) (Ici 0) t := by
  intro μ u v t ht
  obtain ⟨hMp, hw, hm⟩ := scalar_equations τ A hs t ht
  have hAu : A*U = U*Matrix.diagonal l := by
    rw [hA, Matrix.mul_assoc (U * Matrix.diagonal l), hU, Matrix.mul_one]
  have hsv (i : Fin n) : ((W t 0 ᵥ* A) ᵥ* U) i = (W t 0 ᵥ* U) i * l i := by
    rw [Matrix.vecMul_vecMul, hAu, ← Matrix.vecMul_vecMul, Matrix.vecMul_diagonal]
  refine ⟨div_pos hMp hell, ?_, ?_⟩
  · intro i
    let T : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := U.vecMulLinear.toContinuousLinearMap
    have hrow := T.hasFDerivAt.comp_hasDerivWithinAt t hw
    have hi := (ContinuousLinearMap.proj (R:=ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t hrow
    have h := hi.div_const ell
    convert h using 1 <;> try rfl
    change 2 * u i t * (μ i/v t-1) =
      ((U.vecMulLinear ((2:ℝ) • ((M t 0 0)⁻¹ • (W t 0 ᵥ* A) - W t 0))) i) / ell
    rw [map_smul, map_sub, map_smul]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.vecMulLinear_apply, hsv]
    dsimp [u, μ, v]
    field_simp [hell.ne', hMp.ne']
    <;> ring
  · have hmoment : (W t 0) ⬝ᵥ (A *ᵥ W t 0) = ell^3 * (∑ i, μ i * (u i t)^2) := by
      rw [moment A U l _ hA]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      dsimp [μ,u]
      field_simp [hell.ne']
    have h := hm.div_const ell
    convert h using 1 <;> try rfl
    rw [hmoment]
    dsimp [v]
    field_simp [hell.ne', hMp.ne', hτ.ne']
    <;> ring

end RankOneNetwork

namespace RankOneNetwork

open Matrix MeasureTheory OMA.S_aist_hebbian_antihebbian_global_stability

private theorem rank_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
    (c : ℝ) (hc : Module.finrank ℝ (topSpace A c) = 1) (τ : ℝ) (hτ : 0 < τ) :
    ∃ Z : Set ((Fin 1 → Fin n → ℝ) × (UT 1 → ℝ)), volume Z = 0 ∧
      ∀ W₀ : Fin 1 → Fin n → ℝ, ∀ u₀ : UT 1 → ℝ, (W₀, u₀) ∉ Z → (symOf u₀).PosDef →
      ∀ W : ℝ → Fin 1 → Fin n → ℝ, ∀ M : ℝ → Fin 1 → Fin 1 → ℝ,
        IsSolution τ A W M → W 0 = W₀ → Matrix.of (M 0) = symOf u₀ →
        ∃ Wst : Fin 1 → Fin n → ℝ, ∃ Mst : Fin 1 → Fin 1 → ℝ,
          Tendsto (fun t => (W t, M t)) atTop (𝓝 (Wst, Mst)) ∧
          (Matrix.of Mst).PosDef ∧
          rhsW A (Matrix.of Wst) (Matrix.of Mst) = 0 ∧
          rhsM τ A (Matrix.of Wst) (Matrix.of Mst) = 0 ∧
          ((Matrix.of Mst)⁻¹ * Matrix.of Wst) * ((Matrix.of Mst)⁻¹ * Matrix.of Wst)ᵀ = 1 ∧
          Submodule.span ℝ (Set.range fun i => ((Matrix.of Mst)⁻¹ * Matrix.of Wst) i) =
            topSpace A c := by
  classical
  let U : Matrix (Fin n) (Fin n) ℝ := hA.isHermitian.eigenvectorUnitary
  let l := hA.isHermitian.eigenvalues
  obtain ⟨j,hj,hoth,hspace⟩ := top_eigenvector hA.isHermitian c hc
  change c < l j at hj
  change ∀ i, i ≠ j → l i ≤ c at hoth
  change topSpace A c = Submodule.span ℝ {fun k => U k j} at hspace
  let e : Fin n → ℝ := fun k => U k j
  let ell := l j
  have hell : 0 < ell := hA.eigenvalues_pos j
  have hpos (i : Fin n) : 0 < l i := hA.eigenvalues_pos i
  let μ := fun i => l i / ell
  have hμj : μ j = 1 := div_self hell.ne'
  have hmugap (i : Fin n) (hi : i ≠ j) : μ i < 1 := (div_lt_one hell).mpr ((hoth i hi).trans_lt hj)
  have hμ (i : Fin n) : 0 < μ i ∧ μ i ≤ 1 := by
    refine ⟨div_pos (hpos i) hell, ?_⟩
    by_cases h : i = j
    · simpa [h, hμj]
    · exact (hmugap i h).le
  have hUstar : star U = Uᵀ := by ext i k; simp [Matrix.star_apply]
  have hUleft : Uᵀ * U = 1 := by
    rw [← hUstar]
    exact Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hUright : U * Uᵀ = 1 := by
    rw [← hUstar]
    exact Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  have hfac : A = U * diagonal l * Uᵀ := orthogonal_factorization hA.isHermitian
  have he_unit : e ⬝ᵥ e = 1 := by simpa [e,U] using unitary_dot hA.isHermitian j j
  let G : (Fin n → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj j).comp U.vecMulLinear
  have hG : G.ker ≠ ⊤ := by
    intro h
    have ha : e ∈ G.ker := by rw [h]; trivial
    change (e ᵥ* U) j = 0 at ha
    change e ⬝ᵥ e = 0 at ha
    simp [he_unit] at ha
  let Z₀ : Set (Fin n → ℝ) := G.ker
  have hz₀ : volume Z₀ = 0 := Measure.addHaar_submodule volume G.ker hG
  let Z₁ : Set (Fin 1 → Fin n → ℝ) := (fun w => w 0) ⁻¹' Z₀
  have hmp : MeasurePreserving (fun w : Fin 1 → Fin n → ℝ => w 0) volume volume :=
    volume_preserving_funUnique (Fin 1) (Fin n → ℝ)
  have hz₁ : volume Z₁ = 0 := le_antisymm ((hmp.measure_preimage_le Z₀).trans (le_of_eq hz₀)) (by positivity)
  refine ⟨Z₁ ×ˢ (Set.univ : Set (UT 1 → ℝ)), ?_, ?_⟩
  · rw [Measure.volume_eq_prod, Measure.prod_prod, hz₁, zero_mul]
  intro W₀ u₀ hZ _ W M hs hW₀ _
  let u := fun (i : Fin n) (t : ℝ) => (W t 0 ᵥ* U) i / ell
  let v := fun (t : ℝ) => M t 0 0 / ell
  have hj0 : u j 0 ≠ 0 := by
    intro hz
    apply hZ
    refine ⟨?_, Set.mem_univ _⟩
    change (W₀ 0 ᵥ* U) j = 0
    rw [← hW₀]
    exact (div_eq_zero_iff.mp hz).resolve_right hell.ne'
  have hd (t : ℝ) (ht : 0 ≤ t) := scaled_equations hτ hell hfac hUleft hs t ht
  obtain ⟨hvl, s, hs_eq, htop, hrest⟩ := normalized_limit hτ hμ hμj hmugap hj0
    (fun t ht => (hd t ht).1) (fun t ht => (hd t ht).2.1) (fun t ht => (hd t ht).2.2)
  let wst := fun k : Fin n => ell * s * e k
  let Wst : Fin 1 → Fin n → ℝ := fun _ => wst
  let Mst : Fin 1 → Fin 1 → ℝ := fun _ _ => ell
  have hML : Tendsto M atTop (𝓝 Mst) := by
    have h := hvl.mul (tendsto_const_nhds (x:=ell))
    have hfun : (fun t => v t * ell) = fun t => M t 0 0 := by
      funext t
      exact div_mul_cancel₀ _ hell.ne'
    change Tendsto _ _ (𝓝 (1*ell)) at h
    rw [hfun, one_mul] at h
    apply tendsto_pi_nhds.2
    intro i
    apply tendsto_pi_nhds.2
    intro k
    fin_cases i
    fin_cases k
    exact h
  have hWL : Tendsto W atTop (𝓝 Wst) := by
    have hu : Tendsto (fun t i => u i t) atTop (𝓝 (Pi.single j s)) := by
      apply tendsto_pi_nhds.2
      intro i
      by_cases hi : i = j
      · subst i
        simpa using htop
      · simpa [Pi.single_eq_of_ne hi] using hrest i hi
    let R : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := (Uᵀ).vecMulLinear.toContinuousLinearMap
    have hv := (R.continuous.continuousAt.tendsto.comp hu).const_smul ell
    have hfun : (fun t => ell • R (fun i => u i t)) = fun t => W t 0 := by
      funext t
      have hh : (fun i => u i t) = ell⁻¹ • (W t 0 ᵥ* U) := by
        funext i
        simp [u, div_eq_mul_inv, mul_comm]
      rw [hh, map_smul, smul_smul, mul_inv_cancel₀ hell.ne', one_smul]
      change (W t 0 ᵥ* U) ᵥ* Uᵀ = W t 0
      rw [Matrix.vecMul_vecMul, hUright, Matrix.vecMul_one]
    have hres : ell • R (Pi.single j s) = wst := by
      funext k
      change ell * ((Pi.single j s) ᵥ* Uᵀ) k = ell*s*e k
      have hsum : ((Pi.single j s) ᵥ* Uᵀ) k = s * e k := by
        simp [Matrix.vecMul, dotProduct, Pi.single_apply, e]
      rw [hsum]
      ring
    change Tendsto (fun t => ell • R (fun i => u i t)) _ (𝓝 (ell • R (Pi.single j s))) at hv
    rw [hfun, hres] at hv
    apply tendsto_pi_nhds.2
    intro i
    fin_cases i
    exact hv
  have hms : (Matrix.of Mst).PosDef := by
    have he : Matrix.of Mst = Matrix.diagonal (fun _ => ell) := by
      ext i k
      fin_cases i
      fin_cases k
      simp [Mst]
    rw [he, Matrix.posDef_diagonal_iff]
    exact fun _ => hell
  have hAtrans : Aᵀ = A := by
    have hstar : star A = Aᵀ := by ext i k; simp [Matrix.star_apply]
    rw [← hstar]
    exact hA.isHermitian
  have heeig : A *ᵥ e = ell • e := hA.isHermitian.mulVec_eigenvectorBasis j
  have hevec : e ᵥ* A = ell • e := by
    rwa [← Matrix.mulVec_transpose, hAtrans]
  have hwe : wst ᵥ* A = ell • wst := by
    have heq : wst = (ell*s) • e := rfl
    rw [heq, Matrix.smul_vecMul, hevec, smul_smul, smul_smul, mul_comm]
  have hWzero : rhsW A (Matrix.of Wst) (Matrix.of Mst) = 0 := by
    ext i k
    fin_cases i
    change rhsW A (Matrix.of Wst) (Matrix.of Mst) 0 k = 0
    have h := rhsW_row A (Matrix.of Wst) (Matrix.of Mst) hell.ne'
    change rhsW A (Matrix.of Wst) (Matrix.of Mst) 0 =
      (2:ℝ) • (ell⁻¹ • (wst ᵥ* A)-wst) at h
    rw [hwe, smul_smul, inv_mul_cancel₀ hell.ne', one_smul, sub_self, smul_zero] at h
    exact congrFun h k
  have hnorm : wst ⬝ᵥ wst = ell^2 := by
    change ((ell*s) • e) ⬝ᵥ ((ell*s) • e) = _
    rw [smul_dotProduct, dotProduct_smul, he_unit]
    simp only [smul_eq_mul]
    linear_combination ell^2 * hs_eq
  have hMzero : rhsM τ A (Matrix.of Wst) (Matrix.of Mst) = 0 := by
    ext i k
    fin_cases i
    fin_cases k
    change rhsM τ A (Matrix.of Wst) (Matrix.of Mst) 0 0 = 0
    rw [rhsM_entry _ _ _ _ hell.ne']
    change (wst ⬝ᵥ A *ᵥ wst / ell^2 - ell) / τ = 0
    rw [Matrix.dotProduct_mulVec, hwe, smul_dotProduct, hnorm]
    simp only [smul_eq_mul]
    field_simp [hell.ne']
    <;> ring
  let F := (Matrix.of Mst)⁻¹ * Matrix.of Wst
  have hF : F = Matrix.of (fun (_ : Fin 1) => s • e) := by
    unfold F
    rw [inv_mul_one_row _ _ hell.ne']
    ext i k
    change ell⁻¹*(ell*s*e k) = s*e k
    field_simp [hell.ne']
  have hFF : F * Fᵀ = 1 := by
    ext i k
    fin_cases i
    fin_cases k
    change (F * Fᵀ) 0 0 = 1
    rw [hF]
    change (s • e) ⬝ᵥ (s • e) = 1
    rw [smul_dotProduct, dotProduct_smul, he_unit]
    simpa [pow_two] using hs_eq
  have hspan : Submodule.span ℝ (Set.range fun i => F i) = topSpace A c := by
    rw [hF, hspace]
    have hR : Set.range (fun _ : Fin 1 => s • e) = {s • e} := Set.range_const
    change Submodule.span ℝ (Set.range fun _ : Fin 1 => s • e) = Submodule.span ℝ {e}
    rw [hR]
    apply Submodule.span_singleton_smul_eq
    exact isUnit_iff_ne_zero.mpr (by intro he; simp [he] at hs_eq)
  exact ⟨Wst, Mst, hWL.prodMk_nhds hML, hms, hWzero, hMzero, hFF, hspan⟩

end RankOneNetwork

namespace OMA.R_aist_hebbian_antihebbian_global_stability_R1

open Matrix Filter Topology MeasureTheory OMA.S_aist_hebbian_antihebbian_global_stability

/-- The remaining multiple-output cases with time constant strictly below one half. -/
def H1 : Prop :=
    ∀ n k : ℕ, 2 ≤ k → k < n →
    ∀ A : Matrix (Fin n) (Fin n) ℝ, A.PosDef →
    ∀ c : ℝ, Module.finrank ℝ (topSpace A c) = k →
    ∀ τ : ℝ, 0 < τ → τ < 1 / 2 →
    ∃ Z : Set ((Fin k → Fin n → ℝ) × (UT k → ℝ)), volume Z = 0 ∧
      ∀ W₀ : Fin k → Fin n → ℝ, ∀ u : UT k → ℝ, (W₀, u) ∉ Z → (symOf u).PosDef →
      ∀ W : ℝ → Fin k → Fin n → ℝ, ∀ M : ℝ → Fin k → Fin k → ℝ,
        IsSolution τ A W M → W 0 = W₀ → Matrix.of (M 0) = symOf u →
        ∃ Wst : Fin k → Fin n → ℝ, ∃ Mst : Fin k → Fin k → ℝ,
          Tendsto (fun t => (W t, M t)) atTop (𝓝 (Wst, Mst)) ∧
          (Matrix.of Mst).PosDef ∧
          rhsW A (Matrix.of Wst) (Matrix.of Mst) = 0 ∧
          rhsM τ A (Matrix.of Wst) (Matrix.of Mst) = 0 ∧
          ((Matrix.of Mst)⁻¹ * Matrix.of Wst) * ((Matrix.of Mst)⁻¹ * Matrix.of Wst)ᵀ = 1 ∧
          Submodule.span ℝ (Set.range fun i => ((Matrix.of Mst)⁻¹ * Matrix.of Wst) i) =
            topSpace A c

/-- The multiple-output endpoint theorem with time constant equal to one half. -/
def H2 : Prop :=
    ∀ n k : ℕ, 2 ≤ k → k < n →
    ∀ A : Matrix (Fin n) (Fin n) ℝ, A.PosDef →
    ∀ c : ℝ, Module.finrank ℝ (topSpace A c) = k →
    ∀ τ : ℝ, 0 < τ → τ = 1 / 2 →
    ∃ Z : Set ((Fin k → Fin n → ℝ) × (UT k → ℝ)), volume Z = 0 ∧
      ∀ W₀ : Fin k → Fin n → ℝ, ∀ u : UT k → ℝ, (W₀, u) ∉ Z → (symOf u).PosDef →
      ∀ W : ℝ → Fin k → Fin n → ℝ, ∀ M : ℝ → Fin k → Fin k → ℝ,
        IsSolution τ A W M → W 0 = W₀ → Matrix.of (M 0) = symOf u →
        ∃ Wst : Fin k → Fin n → ℝ, ∃ Mst : Fin k → Fin k → ℝ,
          Tendsto (fun t => (W t, M t)) atTop (𝓝 (Wst, Mst)) ∧
          (Matrix.of Mst).PosDef ∧
          rhsW A (Matrix.of Wst) (Matrix.of Mst) = 0 ∧
          rhsM τ A (Matrix.of Wst) (Matrix.of Mst) = 0 ∧
          ((Matrix.of Mst)⁻¹ * Matrix.of Wst) * ((Matrix.of Mst)⁻¹ * Matrix.of Wst)ᵀ = 1 ∧
          Submodule.span ℝ (Set.range fun i => ((Matrix.of Mst)⁻¹ * Matrix.of Wst) i) =
            topSpace A c

theorem main : H1 → H2 → type_of% @OMA.S_aist_hebbian_antihebbian_global_stability.main := by
  intro h1 h2 n k hk hkn A hA c hc τ ht hle
  by_cases h : k = 1
  · rcases h with rfl
    exact RankOneNetwork.rank_one A hA c hc τ ht
  · have hk2 : 2 ≤ k := by omega
    rcases lt_or_eq_of_le hle with hlt | he
    · exact h1 n k hk2 hkn A hA c hc τ ht hlt
    · exact h2 n k hk2 hkn A hA c hc τ ht he

theorem converse (h : type_of% @OMA.S_aist_hebbian_antihebbian_global_stability.main) :
    H1 ∧ H2 := by
  constructor
  · intro n k hk hkn A hA c hc τ ht hh
    exact h n k (by omega) hkn A hA c hc τ ht hh.le
  · intro n k hk hkn A hA c hc τ ht hh
    exact h n k (by omega) hkn A hA c hc τ ht hh.le

end OMA.R_aist_hebbian_antihebbian_global_stability_R1
