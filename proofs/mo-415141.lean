import OMAStatements.S_mo_415141
import Mathlib

namespace CoefficientPeak
open OMA.S_mo_415141 PowerSeries Filter

lemma coeff_eq (n : ℕ) : coefficient n = ∑ k ∈ Finset.Icc 1 n, term n k := by
  apply Finset.sum_congr rfl
  intro k hk
  have hkn := (Finset.mem_Icc.mp hk).2
  simp only [summand, coeff_C_mul, coeff_X_pow_mul', if_pos hkn, coeff_rescale,
    invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk, Nat.add_sub_of_le hkn, term]
  ring

lemma cutoff_lim : Tendsto cutoff atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun b => ?_
  refine ⟨b * 2^b + b, fun n hn => ?_⟩
  exact Nat.le_findGreatest (P := fun k => k * 2^k ≤ n) (by omega : b ≤ n) (by omega)

lemma left_cut (n : ℕ) : cutoff n * 2^(cutoff n) ≤ n :=
  Nat.findGreatest_spec (P := fun k => k * 2^k ≤ n) (Nat.zero_le _) (by simp)

lemma right_cut (n : ℕ) : n < (cutoff n + 1) * 2^(cutoff n + 1) := by
  by_contra! h
  have hkn : cutoff n + 1 ≤ n := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) h
  exact Nat.findGreatest_is_greatest (P := fun k => k * 2^k ≤ n)
    (show cutoff n < cutoff n + 1 by omega) hkn h

lemma term_pos {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) : 0 < term n k := by
  have h : (2 : ℝ)⁻¹ ^ k < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hk.ne'
  unfold term
  have : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  exact mul_pos (mul_pos this (by positivity)) (pow_pos (sub_pos.mpr h) _)

lemma split_coeff {n t : ℕ} (ht : 1 ≤ t) (hn : t+1 ≤ n) :
    coefficient n = (∑ k ∈ Finset.Ico 1 t, term n k) + (term n t + term n (t+1)) +
      ∑ k ∈ Finset.Ioc (t+1) n, term n k := by
  rw [coeff_eq]
  have decomp : Finset.Icc 1 n =
      (Finset.Ico 1 t ∪ {t, t+1}) ∪ Finset.Ioc (t+1) n := by
    ext k; simp; omega
  rw [decomp, Finset.sum_union, Finset.sum_union]
  · simp [Finset.sum_insert]
  all_goals rw [Finset.disjoint_left]; intro k hk; simp_all; omega

lemma assemble
    (lower : ∀ e : ℝ, 0 < e → ∀ᶠ t : ℕ in atTop, ∀ n, t * 2^t ≤ n →
      ∑ k ∈ Finset.Ico 1 t, term n k ≤ e * term n t)
    (upper : ∀ e : ℝ, 0 < e → ∀ᶠ t : ℕ in atTop, ∀ n, t ≤ n → n < t * 2^t →
      ∑ k ∈ Finset.Ioc t n, term n k ≤ e * term n t) :
    type_of% @OMA.S_mo_415141.main := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  have he' : 0 < e / 2 := by positivity
  have next : Tendsto (fun n => cutoff n + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) cutoff_lim
  filter_upwards [cutoff_lim.eventually (lower _ he'), next.eventually (upper _ he'),
    cutoff_lim.eventually (eventually_ge_atTop 1)] with n hl hu ht
  let t := cutoff n
  have hL := left_cut n
  have hR := right_cut n
  change 1 ≤ t at ht
  change t * 2^t ≤ n at hL
  have hpow : 2 ≤ 2^t := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have hn : t+1 ≤ n := by nlinarith
  have hpos := term_pos (n := n) ht (by omega : t ≤ n)
  have hpos' := term_pos (n := n) (by omega : 0 < t+1) hn
  have hl' := hl n hL
  have hu' := hu n hn hR
  change ∑ k ∈ Finset.Ico 1 t, term n k ≤ (e/2) * term n t at hl'
  change ∑ k ∈ Finset.Ioc (t+1) n, term n k ≤ (e/2) * term n (t+1) at hu'
  have lower0 : 0 ≤ ∑ k ∈ Finset.Ico 1 t, term n k := by
    apply Finset.sum_nonneg; intro k hk
    obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hk
    exact (term_pos ha (by omega)).le
  have upper0 : 0 ≤ ∑ k ∈ Finset.Ioc (t+1) n, term n k := by
    apply Finset.sum_nonneg; intro k hk
    obtain ⟨ha,hb⟩ := Finset.mem_Ioc.mp hk
    exact (term_pos (by omega) hb).le
  change dist (coefficient n / (term n t + term n (t+1))) 1 < e
  rw [Real.dist_eq, abs_lt, split_coeff ht hn]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
    nlinarith [mul_pos he (add_pos hpos hpos')]
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos he (add_pos hpos hpos')]

end CoefficientPeak
namespace MO415Lower

open scoped BigOperators
open Filter Topology

open OMA.S_mo_415141

lemma term_le_next {n k : ℕ} (hk : 1 ≤ k) (hn : (k+1) * 2^(k+1) ≤ n) :
    term n k ≤ (3/4 : ℝ)^k * term n (k+1) := by
  let q : ℝ := (2 : ℝ)⁻¹ ^ (k+1)
  have hq : 0 < q := by positivity
  have hqpow : q * (2 : ℝ)^(k+1) = 1 := by
    simp [q]
  have hqquarter : q ≤ 1/4 := by
    calc
      q ≤ (2 : ℝ)⁻¹ ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1/4 := by norm_num
  have hp : (2 : ℝ)⁻¹ ^ k = 2*q := by dsimp [q]; rw [pow_succ]; ring
  have hb : 0 ≤ 1-q := by linarith
  have ha : 0 ≤ 1-2*q := by linarith
  have hn' : (k+1 : ℝ) * 2^(k+1) ≤ n := by exact_mod_cast hn
  have hqn : (k : ℝ) + 1 ≤ q*n := by
    calc
      (k : ℝ) + 1 = q * (((k : ℝ) + 1) * 2^(k+1)) := by rw [← mul_left_comm, hqpow, mul_one]
      _ ≤ q*n := mul_le_mul_of_nonneg_left hn' hq.le
  have hhalf : (k : ℝ)*q ≤ 1/2 := by
    have hkpow : (k : ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_pow_self (a := 2) (n := k) (by decide)).le
    have heq : (2 : ℝ)^k * q = 1/2 := by
      have hh : q * (2 : ℝ)^k * 2 = 1 := by simpa [pow_succ, ← mul_assoc] using hqpow
      linarith [show (2 : ℝ)^k * q = q * 2^k by ring]
    exact (mul_le_mul_of_nonneg_right hkpow hq.le).trans heq.le
  have hkn : k+1 ≤ n := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hn
  have he : n-k = (n-(k+1))+1 := by omega
  have hcast : ((n-k : ℕ) : ℝ) = (n : ℝ)-k := Nat.cast_sub (by omega)
  have hc : (n.choose k : ℝ) ≤ (n.choose (k+1) : ℝ) * (4/3*q) := by
    have hch : (n.choose (k+1) : ℝ) * ((k : ℝ)+1) = (n.choose k : ℝ) * ((n : ℝ)-k) := by
      rw [← hcast]
      exact_mod_cast Nat.choose_succ_right_eq n k
    have hbnd : ((k : ℝ)+1) ≤ (4/3*q)*((n : ℝ)-k) := by
      have hkq : (k : ℝ)*q ≤ (1/4)*k := by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hqquarter (Nat.cast_nonneg k)
      nlinarith
    apply le_of_mul_le_mul_right _ (show 0 < (n : ℝ)-k from sub_pos.mpr (by exact_mod_cast (show k < n by omega)))
    rw [← hch, mul_assoc]
    exact mul_le_mul_of_nonneg_left hbnd (by positivity)
  have hpow : (1-2*q)^(n-k) ≤ (1-q)^(n-(k+1)) * Real.exp (-(k : ℝ)-1/2) := by
    have hx : (1-q)^(n-k) ≤ Real.exp (-(k : ℝ)-1/2) := by
      calc
        (1-q)^(n-k) ≤ Real.exp (-q)^(n-k) :=
          pow_le_pow_left₀ hb (Real.one_sub_le_exp_neg q) _
        _ = Real.exp (((n-k : ℕ) : ℝ) * (-q)) := (Real.exp_nat_mul _ _).symm
        _ ≤ _ := Real.exp_le_exp.mpr (by rw [hcast]; nlinarith)
    calc
      (1-2*q)^(n-k) ≤ ((1-q)^2)^(n-k) :=
        pow_le_pow_left₀ ha (by nlinarith [sq_nonneg q]) _
      _ = (1-q)^(n-(k+1)) * ((1-q)^(n-k) * (1-q)) := by
        rw [← pow_mul, ← pow_succ, ← pow_add]
        congr 1
        omega
      _ ≤ (1-q)^(n-(k+1)) * Real.exp (-(k : ℝ)-1/2) := by
        gcongr
        calc
          (1-q)^(n-k) * (1-q) ≤ (1-q)^(n-k) * 1 := by gcongr; linarith
          _ ≤ _ := by simpa only [mul_one] using hx
  have hconst : (4/3 : ℝ) * Real.exp (-(1/2)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (1/2)]
  have hgeo : 2^k * ((4/3 : ℝ) * Real.exp (-(k : ℝ)-1/2)) ≤ (3/4 : ℝ)^k := by
    rw [sub_eq_add_neg, Real.exp_add, show -(k : ℝ) = (k : ℝ) * (-1) by ring,
      Real.exp_nat_mul]
    calc
      (2 : ℝ)^k * ((4/3) * (Real.exp (-1)^k * Real.exp (-(1/2)))) =
          ((4/3) * Real.exp (-(1/2))) * (2 * Real.exp (-1))^k := by rw [mul_pow]; ring
      _ ≤ 1 * (3/4 : ℝ)^k := by
        gcongr
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        linarith [Real.exp_one_gt_d9]
      _ = _ := one_mul _
  unfold term
  rw [hp]
  change (n.choose k : ℝ) * (2*q)^k * (1-2*q)^(n-k) ≤
    (3/4 : ℝ)^k * ((n.choose (k+1) : ℝ) * q^(k+1) * (1-q)^(n-(k+1)))
  calc
    _ ≤ ((n.choose (k+1) : ℝ) * (4/3*q)) * (2*q)^k *
        ((1-q)^(n-(k+1)) * Real.exp (-(k : ℝ)-1/2)) := by gcongr
    _ = (2^k * ((4/3 : ℝ) * Real.exp (-(k : ℝ)-1/2))) *
        ((n.choose (k+1) : ℝ) * q^(k+1) * (1-q)^(n-(k+1))) := by
      rw [mul_pow, pow_succ q]
      ring
    _ ≤ _ := by gcongr

lemma term_nonneg (n k : ℕ) : 0 ≤ term n k := by
  have hb : 0 ≤ 1 - (2 : ℝ)⁻¹ ^ k :=
    sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  unfold term
  positivity

lemma term_le_of_le {n a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hn : b * 2^b ≤ n) : term n a ≤ term n b := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    have hmono : b * 2^b ≤ (b+1) * 2^(b+1) := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
    refine (ih (hmono.trans hn)).trans ((term_le_next (ha.trans hab) hn).trans ?_)
    exact mul_le_of_le_one_left (term_nonneg n (b+1))
      (pow_le_one₀ (by norm_num) (by norm_num))

lemma eventually_lower (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ n, t * 2^t ≤ n →
      ∑ k ∈ Finset.Ico 1 t, term n k ≤ ε * term n t := by
  have hlim : Tendsto (fun t : ℕ => (t : ℝ) * (3/4 : ℝ)^t / (3/4)) atTop (𝓝 0) := by
    simpa using (tendsto_self_mul_const_pow_of_lt_one (r := 3/4) (by norm_num)
      (by norm_num)).div_const (3/4 : ℝ)
  filter_upwards [hlim.eventually (eventually_lt_nhds hε), eventually_ge_atTop (2 : ℕ)]
    with t hsmall ht n hn
  have huid : t - 1 + 1 = t := by omega
  have hn' : (t-1) * 2^(t-1) ≤ n := by
    refine le_trans ?_ hn
    have h : t-1 ≤ t := Nat.sub_le _ _
    exact Nat.mul_le_mul h (Nat.pow_le_pow_right (by decide) h)
  have hstep := term_le_next (n := n) (k := t-1) (by omega) (by rwa [huid])
  rw [huid] at hstep
  calc
    _ ≤ ∑ _k ∈ Finset.Ico 1 t, ((3/4 : ℝ)^(t-1) * term n t) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have h := Finset.mem_Ico.mp hk
      exact (term_le_of_le h.1 (by omega) hn').trans hstep
    _ ≤ ((t : ℝ) * (3/4 : ℝ)^(t-1)) * term n t := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, mul_assoc]
      apply mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le t 1)
      exact mul_nonneg (by positivity) (term_nonneg n t)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (term_nonneg n t)
      refine le_of_lt (lt_of_eq_of_lt ?_ hsmall)
      have heq : (3/4 : ℝ)^t = (3/4 : ℝ)^(t-1) * (3/4) := by
        rw [← pow_succ, huid]
      rw [heq]
      ring

end MO415Lower
namespace MO415UpperBackup

open OMA.S_mo_415141 Filter Topology

private lemma upper_step {n k : ℕ} (hk : 3 ≤ k) (hkn : k < n) (hn : n < k * 2^k) :
    term n (k+1) ≤ ((2 : ℝ)⁻¹ * Real.exp (4/7))^k * term n k := by
  let q : ℝ := (2 : ℝ)⁻¹ ^ k
  have hq : 0 < q := by positivity
  have hq8 : q ≤ 1/8 := by
    calc
      q ≤ (2 : ℝ)⁻¹ ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ = 1/8 := by norm_num
  have hqpow : (2 : ℝ)^k * q = 1 := by simp [q]
  have hn' : (n : ℝ) ≤ (k : ℝ) * 2^k := by exact_mod_cast hn.le
  have hnq : (n : ℝ) * q ≤ k := by
    calc
      _ ≤ ((k : ℝ) * 2^k) * q := mul_le_mul_of_nonneg_right hn' hq.le
      _ = _ := by rw [mul_assoc, hqpow, mul_one]
  have hb : 0 ≤ 1-q := by linarith
  have ha : 0 ≤ 1-q*2⁻¹ := by linarith
  have hc : (n.choose (k+1) : ℝ)*q ≤ (n.choose k : ℝ) := by
    have hbin : (n.choose (k+1) : ℝ)*((k : ℝ)+1) =
        (n.choose k : ℝ)*((n : ℝ)-k) := by
      rw [← Nat.cast_sub hkn.le]
      exact_mod_cast Nat.choose_succ_right_eq n k
    have hqk : ((n : ℝ)-k)*q ≤ (k : ℝ)+1 := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hq.le]
    apply le_of_mul_le_mul_right _ (show 0 < (k : ℝ)+1 by positivity)
    rw [mul_right_comm, hbin, mul_assoc]
    gcongr
  have hbnd : 1-q*2⁻¹ ≤ (1-q)*Real.exp (4/7*q) := by
    calc
      _ ≤ (1-q)*(1+4/7*q) := by nlinarith [mul_nonneg hq.le (sub_nonneg.mpr hq8)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (4/7*q)]) hb
  have hpow :
      (1-q*2⁻¹)^(n-(k+1)) ≤ 2*(1-q)^(n-k)*(Real.exp (4/7))^k := by
    have hbase : (1-q)^(n-(k+1)) ≤ 2*(1-q)^(n-k) := by
      have he : n-k = n-(k+1)+1 := by omega
      rw [he, pow_succ]
      have hh : 1 ≤ 2*(1-q) := by linarith
      nlinarith [mul_le_mul_of_nonneg_right hh (pow_nonneg hb (n-(k+1)))]
    have hexp : (Real.exp (4/7*q))^(n-(k+1)) ≤ (Real.exp (4/7))^k := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
      have hh : ((n-(k+1) : ℕ) : ℝ)*q ≤ k := by
        refine (mul_le_mul_of_nonneg_right ?_ hq.le).trans hnq
        exact_mod_cast Nat.sub_le n (k+1)
      linarith
    calc
      _ ≤ ((1-q)*Real.exp (4/7*q))^(n-(k+1)) := pow_le_pow_left₀ ha hbnd _
      _ = _ := mul_pow _ _ _
      _ ≤ _ := by gcongr
  unfold term
  rw [pow_succ ((2 : ℝ)⁻¹) k]
  change (n.choose (k+1) : ℝ)*(q*2⁻¹)^(k+1)*(1-q*2⁻¹)^(n-(k+1)) ≤
    ((2 : ℝ)⁻¹*Real.exp (4/7))^k*((n.choose k : ℝ)*q^k*(1-q)^(n-k))
  rw [mul_pow, pow_succ q]
  calc
    _ = ((n.choose (k+1) : ℝ)*q) * (q^k * (2 : ℝ)⁻¹^(k+1)) *
        (1-q*2⁻¹)^(n-(k+1)) := by ring
    _ ≤ (n.choose k : ℝ) * (q^k * (2 : ℝ)⁻¹^(k+1)) *
        (2*(1-q)^(n-k)*(Real.exp (4/7))^k) := by gcongr
    _ = _ := by
      rw [mul_pow, pow_succ ((2 : ℝ)⁻¹) k]
      ring

theorem eventually_upper (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k < n → n < k * 2^k →
      term n (k+1) ≤ δ * term n k := by
  have hr : (2 : ℝ)⁻¹ * Real.exp (4/7) < 1 := by
    have hh : Real.exp (4/7) < 2 := by
      calc
        _ < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr (by linarith [Real.log_two_gt_d9])
        _ = _ := Real.exp_log (by norm_num)
    linarith
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr
  filter_upwards [hlim.eventually (eventually_lt_nhds hδ), eventually_ge_atTop (3 : ℕ)]
      with k hsmall hk n hkn hn
  refine (upper_step hk hkn hn).trans (mul_le_mul_of_nonneg_right hsmall.le ?_)
  have hb : 0 ≤ 1 - ((2 : ℝ)⁻¹)^k :=
    sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  unfold term
  positivity

end MO415UpperBackup
namespace UpperSummation
open OMA.S_mo_415141 Filter

lemma upper_of_ratio
    (ratio : ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in atTop, ∀ n, k < n → n < k * 2^k →
      term n (k+1) ≤ δ * term n k)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ n, t ≤ n → n < t * 2^t →
      ∑ k ∈ Finset.Ioc t n, term n k ≤ ε * term n t := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 (ratio (ε/2) (by positivity))
  obtain ⟨b,hb⟩ := eventually_atTop.1 (ratio (1/2) (by norm_num))
  filter_upwards [eventually_ge_atTop (max a b + 1)] with t ht
  intro n htn hnt
  have step {k : ℕ} (htk : t ≤ k) (hkn : k < n) : term n (k+1) ≤ 1/2 * term n k :=
    hb k (by omega) n hkn (hnt.trans_le (Nat.mul_le_mul htk (Nat.pow_le_pow_right (by decide) htk)))
  have basepos : 0 ≤ term n t := by
    have hh : (2 : ℝ)⁻¹ ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    unfold term
    positivity
  let M := ε * term n t
  have main (j : ℕ) (hj : t+j ≤ n) :
      (∑ k ∈ Finset.Ioc t (t+j), term n k) + (1/2 : ℝ)^j * M ≤ M ∧
        (0 < j → term n (t+j) ≤ (1/2 : ℝ)^j * M) := by
    induction j with
    | zero => simp [M]
    | succ j ih =>
      obtain ⟨hs,hl⟩ := ih (by omega)
      have hlast : term n (t+j+1) ≤ (1/2 : ℝ)^(j+1) * M := by
        cases j with
        | zero =>
          simpa [M, mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv] using
            ha t (by omega) n (by omega) hnt
        | succ j =>
          calc
            _ ≤ 1/2 * term n (t+(j+1)) := step (by omega) (by omega)
            _ ≤ _ := by rw [pow_succ _ (j+1)]; linarith [hl (by omega)]
      refine ⟨?_, hlast |> fun h _ => h⟩
      rw [show t + (j+1) = t+j+1 by omega, Finset.sum_Ioc_succ_top (by omega), pow_succ] 
      rw [pow_succ] at hlast
      linarith
  have hs := (main (n-t) (by omega)).1
  rw [Nat.add_sub_of_le htn] at hs
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (mul_nonneg he.le basepos))) hs

end UpperSummation

theorem OMA.solution : type_of% @OMA.S_mo_415141.main :=
  CoefficientPeak.assemble MO415Lower.eventually_lower
    (UpperSummation.upper_of_ratio MO415UpperBackup.eventually_upper)
