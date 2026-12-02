import OMAStatements.S_oeis_a321487
import Mathlib

/-!
The relative semiprime frequencies in both source sequences tend to zero.
The proof uses a zero-density sieve for semiprimes, a positive lower-density
estimate for A267999 by multiplicative orders of 2, and the inclusion of
A267999 in A121707 from doubling and binomial pairing of power sums.
The inclusion alone is already established by the landed A267999 proof
(open-math-agents #26302 and #30162). A121707 also records Ordowski’s 2021
density estimates for that sequence. The relative-frequency conclusions
are the results established here for A321487.
-/

open OMA.S_oeis_a321487

open Finset Filter
open scoped Topology

namespace AntiCarmichael

private lemma prefix_eq_card (P : ℕ → Prop) [DecidablePred P] (X : ℕ) :
    prefixCount P X = ((range X).filter P).card := by
  unfold prefixCount
  congr 1
  ext
  simp

private abbrev Block := Finset Nat.Primes

private def modulus (s : Block) : ℕ := ∏ p ∈ s, (p : ℕ)

private theorem modulus_pos (s : Block) : 0 < modulus s := by
  exact Finset.prod_pos (fun p _ => p.property.pos)

private theorem large_block (d : Block) (c : ℝ) :
    ∃ s : Block, Disjoint s d ∧ c < ∑ p ∈ s, (1 / (p : ℝ)) := by
  classical
  let f : Nat.Primes → ℝ := fun p => 1 / (p : ℝ)
  have hn (p : Nat.Primes) : 0 ≤ f p := by dsimp [f]; positivity
  have h : ∃ t : Block, c + ∑ p ∈ d, f p < ∑ p ∈ t, f p := by
    by_contra! h
    exact Nat.Primes.not_summable_one_div (summable_of_sum_le hn h)
  obtain ⟨t,ht⟩ := h
  let u := t ∪ d
  have hdu : d ⊆ u := subset_union_right
  have htu : t ⊆ u := subset_union_left
  have hsum := Finset.sum_sdiff hdu (f := f)
  have hle := Finset.sum_le_sum_of_subset_of_nonneg htu (fun p _ _ => hn p)
  refine ⟨u \ d, Finset.sdiff_disjoint, ?_⟩
  change c < ∑ p ∈ u \ d, f p
  linarith

private theorem modulus_ratio (s : Block) :
    ((modulus s).totient : ℝ) / modulus s = ∏ p ∈ s, (1 - 1 / (p : ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [modulus]
  | @insert p s hps ih =>
    have hc : (p : ℕ).Coprime (modulus s) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes p.property q.property).2 (fun eq => hps (Subtype.ext eq ▸ hq))
    have hp := p.property.one_le
    have hx : 0 < (p : ℝ) := by exact_mod_cast p.property.pos
    have hs : 0 < (modulus s : ℝ) := by exact_mod_cast modulus_pos s
    rw [show modulus (insert p s) = (p : ℕ) * modulus s by simp [modulus,hps],
      Nat.totient_mul hc,Nat.totient_prime p.property, Nat.cast_mul,Nat.cast_sub hp,
      Nat.cast_one,Nat.cast_mul,Finset.prod_insert hps,← ih]
    field_simp

private theorem small_block (d : Block) (ε : ℝ) (hε : 0 < ε) :
    ∃ s : Block, Disjoint s d ∧ ((modulus s).totient : ℝ) / modulus s < ε := by
  classical
  obtain ⟨s,hd,hs⟩ := large_block d (-Real.log ε)
  refine ⟨s,hd,?_⟩
  rw [modulus_ratio]
  calc
    _ ≤ ∏ p ∈ s, Real.exp (-(1 / (p : ℝ))) := by
      refine Finset.prod_le_prod ?_ ?_
      · intro p _
        have hp : (1:ℝ) ≤ p := by exact_mod_cast p.property.one_le
        exact sub_nonneg.mpr ((div_le_one (by linarith : (0:ℝ)<p)).2 hp)
      · intro p _
        linarith [Real.add_one_le_exp (-(1 / (p : ℝ)))]
    _ = Real.exp (-(∑ p ∈ s, (1 / (p : ℝ)))) := by rw [← Real.exp_sum, Finset.sum_neg_distrib]
    _ < ε := by rw [← Real.exp_log hε]; exact Real.exp_lt_exp.mpr (by linarith)

private lemma semiprime_pair {n : ℕ} (hn : n.IsSemiprime) :
    ∃ p q : Nat.Primes, n = (p : ℕ) * (q : ℕ) := by
  have hl : n.primeFactorsList.length = 2 := hn.2
  obtain ⟨p,q,hpq⟩ := List.length_eq_two.mp hl
  have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (n := n) (by rw [hpq]; simp)
  have hq : q.Prime := Nat.prime_of_mem_primeFactorsList (n := n) (by rw [hpq]; simp)
  refine ⟨⟨p,hp⟩,⟨q,hq⟩,?_⟩
  have hh := Nat.prod_primeFactorsList hn.1
  simpa [hpq] using hh.symm

private lemma block_avoids {s : Block} {p q : Nat.Primes} (hp : p ∉ s) (hq : q ∉ s) :
    (modulus s).Coprime ((p : ℕ) * (q : ℕ)) := by
  refine Nat.coprime_prod_left_iff.mpr fun t ht => Nat.coprime_mul_iff_right.mpr ⟨?_,?_⟩
  · apply (Nat.coprime_primes t.property p.property).2
    intro he
    exact hp (Subtype.ext he ▸ ht)
  · apply (Nat.coprime_primes t.property q.property).2
    intro he
    exact hq (Subtype.ext he ▸ ht)

private lemma covered {a b c : Block} (hab : Disjoint a b) (hbc : Disjoint b c)
    (hac : Disjoint a c) {n : ℕ} (hn : n.IsSemiprime) :
    (modulus a).Coprime n ∨ (modulus b).Coprime n ∨ (modulus c).Coprime n := by
  classical
  obtain ⟨p,q,rfl⟩ := semiprime_pair hn
  have ab := Finset.disjoint_left.mp hab
  have bc := Finset.disjoint_left.mp hbc
  have ac := Finset.disjoint_left.mp hac
  by_cases pa : p ∈ a
  · by_cases qb : q ∈ b
    · exact Or.inr (Or.inr (block_avoids (ac pa) (bc qb)))
    · exact Or.inr (Or.inl (block_avoids (ab pa) qb))
  · by_cases qa : q ∈ a
    · by_cases pb : p ∈ b
      · exact Or.inr (Or.inr (block_avoids (bc pb) (ac qa)))
      · exact Or.inr (Or.inl (block_avoids pb (ab qa)))
    · exact Or.inl (block_avoids pa qa)

private lemma coprime_count_bound (m X : ℕ) (hm : m ≠ 0) :
    (prefixCount (m.Coprime ·) X : ℝ) ≤ ((m.totient : ℝ) / m) * X + m.totient := by
  classical
  have hu : prefixCount (m.Coprime ·) X ≤ m.totient * (X / m + 1) := by
    rw [prefix_eq_card]
    simpa [Nat.Ico_zero_eq_range] using Nat.Ico_filter_coprime_le 0 X hm
  have hd : ((X / m : ℕ) : ℝ) ≤ (X : ℝ) / m := by
    have hmpos : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
    apply (le_div_iff₀ hmpos).2
    exact_mod_cast Nat.div_mul_le_self X m
  calc
    _ ≤ (m.totient : ℝ) * (((X / m : ℕ) : ℝ) + 1) := by exact_mod_cast hu
    _ ≤ (m.totient : ℝ) * ((X : ℝ) / m + 1) := by gcongr
    _ = _ := by ring

theorem semiprime_density_zero :
    Tendsto (fun X : ℕ => (prefixCount Nat.IsSemiprime X : ℝ) / X) atTop (𝓝 0) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  have he : 0 < ε/6 := by positivity
  obtain ⟨a,_,ha⟩ := small_block ∅ _ he
  obtain ⟨b,hba,hb⟩ := small_block a _ he
  obtain ⟨c,hcdis,hc⟩ := small_block (a ∪ b) _ he
  have hca : Disjoint c a := hcdis.mono_right subset_union_left
  have hcb : Disjoint c b := hcdis.mono_right subset_union_right
  let T : ℕ := (modulus a).totient + (modulus b).totient + (modulus c).totient
  obtain ⟨N,hN⟩ := exists_nat_gt (2 * (T : ℝ) / ε + 1)
  refine ⟨N,fun X hX => ?_⟩
  have hXR : (N : ℝ) ≤ X := by exact_mod_cast hX
  have hXp : (0:ℝ) < X := by
    have : 0 ≤ 2 * (T : ℝ) / ε := by positivity
    linarith
  have hT : 2 * (T : ℝ) < (X:ℝ) * ε := (div_lt_iff₀ hε).mp (by linarith)
  let F (s : Block) := (range X).filter ((modulus s).Coprime ·)
  have hsub : ((range X).filter Nat.IsSemiprime) ⊆ (F a ∪ F b) ∪ F c := by
    intro n hn
    obtain ⟨hr,hp⟩ := mem_filter.mp hn
    rcases covered hba.symm hcb.symm hca.symm hp with h | h | h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hr,h⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hr,h⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hr,h⟩)
  have cnt : prefixCount Nat.IsSemiprime X ≤
      prefixCount ((modulus a).Coprime ·) X + prefixCount ((modulus b).Coprime ·) X +
        prefixCount ((modulus c).Coprime ·) X := by
    simp only [prefix_eq_card]
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le (F a) (F b)) (F c).card))
  have ub (s : Block) := coprime_count_bound (modulus s) X (modulus_pos s).ne'
  have est (s : Block) (h : ((modulus s).totient : ℝ) / modulus s < ε/6) :
      (prefixCount ((modulus s).Coprime ·) X : ℝ) < (ε/6)*X + (modulus s).totient :=
    (ub s).trans_lt (by gcongr)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ hXp]
  have castcnt : (prefixCount Nat.IsSemiprime X : ℝ) ≤
      (prefixCount ((modulus a).Coprime ·) X : ℝ) + (prefixCount ((modulus b).Coprime ·) X : ℝ) +
        (prefixCount ((modulus c).Coprime ·) X : ℝ) := by exact_mod_cast cnt
  dsimp [T] at hT
  push_cast at hT
  linarith [est a ha, est b hb, est c hc, mul_comm (X:ℝ) ε]


theorem prime_density_zero :
    Tendsto (fun X : ℕ => (prefixCount Nat.Prime X : ℝ) / X) atTop (𝓝 0) := by
  classical
  have injection (X : ℕ) : prefixCount Nat.Prime X ≤ prefixCount Nat.IsSemiprime (2*X) := by
    rw [prefix_eq_card, prefix_eq_card]
    apply Finset.card_le_card_of_injOn (fun p => 2*p)
    · intro p hp
      obtain ⟨hpX,hp⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (show 2*p < 2*X from Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hpX) (by decide)),
        Nat.prime_two.mul_isAlmostPrime_two hp⟩
    · intro p _ q _ he
      change 2*p = 2*q at he
      omega
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h := (Metric.tendsto_atTop.mp semiprime_density_zero) (ε/2) (by positivity)
  obtain ⟨N,hN⟩ := h
  refine ⟨N+1,fun X hX => ?_⟩
  have hx : (0:ℝ)<X := by exact_mod_cast (by omega : 0<X)
  have hh := hN (2*X) (by omega)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at hh ⊢
  push_cast at hh
  rw [div_lt_iff₀ (by positivity)] at hh
  rw [div_lt_iff₀ hx]
  have hle : (prefixCount Nat.Prime X : ℝ) ≤ prefixCount Nat.IsSemiprime (2*X) := by exact_mod_cast injection X
  linarith

end AntiCarmichael

open Finset
namespace AntiCarmichael

private lemma coprime_parts {n : ℕ} (hn : B n) :
    Nat.Coprime 2 n ∧ Nat.Coprime (2 ^ (n - 1) - 1) n := by
  obtain ⟨hn, hc⟩ := hn
  have he : 2 ^ n - 2 = 2 * (2 ^ (n - 1) - 1) := by
    conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ, mul_comm]
    omega
  rw [he, Nat.coprime_comm, Nat.coprime_mul_iff_left] at hc
  exact hc

private def natCastEquiv (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun a := (a.val : ZMod n)
  invFun a := ⟨a.val, ZMod.val_lt a⟩
  left_inv a := Fin.ext (ZMod.val_natCast_of_lt a.isLt)
  right_inv := ZMod.natCast_zmod_val

private lemma firstPowerSum {n : ℕ} (hn : B n) :
    (∑ k ∈ range n, (k : ZMod n) ^ (n - 1)) = 0 := by
  have hn0 : n ≠ 0 := by have := hn.1; omega
  let : NeZero n := ⟨hn0⟩
  have ⟨h₂,hunit⟩ := coprime_parts hn
  let u := ZMod.unitOfCoprime 2 h₂
  let v := ZMod.unitOfCoprime (2 ^ (n - 1) - 1) hunit
  let f : ZMod n → ZMod n := fun x => x ^ (n - 1)
  have hm := Equiv.sum_comp (Units.mulLeft u) f
  change (∑ x : ZMod n, ((u : ZMod n) * x) ^ (n - 1)) =
    ∑ x : ZMod n, x ^ (n - 1) at hm
  have hu : (u : ZMod n) = 2 := by simp [u, ZMod.coe_unitOfCoprime]
  have hv : (v : ZMod n) = (2 : ZMod n) ^ (n - 1) - 1 := by
    dsimp [v]
    rw [Nat.cast_sub (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)))]
    push_cast
    rfl
  simp only [hu, mul_pow, ← mul_sum] at hm
  have hz : (v : ZMod n) * (∑ x : ZMod n, x ^ (n - 1)) = 0 := by
    rw [hv, sub_mul, one_mul, hm, sub_self]
  have hzero := (Units.mul_right_eq_zero v).1 hz
  have htransport := (natCastEquiv n).sum_comp f
  change (∑ i : Fin n, (i.val : ZMod n) ^ (n - 1)) = _ at htransport
  exact (Fin.sum_univ_eq_sum_range (fun k : ℕ => (k : ZMod n) ^ (n - 1)) n).symm.trans
    (htransport.trans hzero)

private lemma cubeMod_id {n : ℕ} (hn : 1 < n) (ho : Odd n) (x : ZMod (n ^ 3)) :
    ((n : ZMod (n ^ 3)) - x) ^ n =
      - x ^ n + (n : ZMod (n ^ 3)) ^ 2 * x ^ (n - 1) := by
  let R := ZMod (n ^ 3)
  let a : R := n
  rw [sub_eq_add_neg]
  change (a + -x) ^ n = _
  have ha : a ^ 3 = 0 := by dsimp [a]; exact_mod_cast (ZMod.natCast_self (n ^ 3))
  have hsub : range 3 ⊆ range (n + 1) := range_mono (by omega)
  have hsum : (∑ m ∈ range 3, a ^ m * (-x) ^ (n - m) * (n.choose m : R)) =
      ∑ m ∈ range (n + 1), a ^ m * (-x) ^ (n - m) * (n.choose m : R) := by
    apply sum_subset hsub
    intro m _ hm
    have hge : 3 ≤ m := by simp only [mem_range] at hm; omega
    rw [show m = 3 + (m-3) by omega, pow_add, ha]
    simp
  have hbook : n.choose 2 = n * ((n - 1)/2) := by
    rw [Nat.choose_two_right, Nat.mul_div_assoc]
    rcases ho with ⟨a,ha⟩
    exact ⟨a, by omega⟩
  have he : Even (n - 1) := by
    rcases ho with ⟨a,ha⟩
    exact ⟨a, by omega⟩
  rw [add_pow, ← hsum, sum_range_succ, sum_range_succ, sum_range_succ]
  simp only [range_zero, sum_empty, zero_add, pow_zero, one_mul, Nat.sub_zero,
    Nat.choose_zero_right, Nat.cast_one, mul_one, pow_one, Nat.choose_one_right,
    ho.neg_pow, he.neg_pow, hbook]
  rw [Nat.cast_mul]
  change -x ^ n + a * x ^ (n-1) * a +
    a ^ 2 * (-x) ^ (n-2) * (a * (↑((n-1)/2) : R)) =
      -x ^ n + a ^ 2 * x ^ (n-1)
  calc
    _ = -x ^ n + a ^ 2 * x ^ (n-1) + a ^ 3 * ((-x) ^ (n-2) * ((↑((n-1)/2) : R))) := by ring
    _ = _ := by rw [ha, zero_mul, add_zero]

theorem subset {n : ℕ} (hn : B n) : A n := by
  have hpos : 1 < n := hn.1
  have ho := Nat.coprime_two_left.mp (coprime_parts hn).1
  let R := ZMod (n ^ 3)
  let a : R := n
  change 1 < n ∧ _
  refine ⟨hpos, (ZMod.natCast_eq_zero_iff _ _).1 ?_⟩
  push_cast
  let S : R := ∑ k ∈ Ico 1 n, (k : R) ^ n
  change S = 0
  have heq : (∑ k ∈ Ico 1 n, ((n : R) - (k : R)) ^ n) = S := by
    apply sum_bij (fun k _ => n-k)
    · intro k hk
      simp [mem_Ico] at hk ⊢
      omega
    · intro k hk l hl h
      simp [mem_Ico] at hk hl
      omega
    · intro k hk
      simp [mem_Ico] at hk
      refine ⟨n-k, mem_Ico.mpr (by omega), by omega⟩
    · intro k hk
      rw [Nat.cast_sub (le_of_lt (mem_Ico.mp hk).2)]
  have hzmod : ((∑ k ∈ range n, k ^ (n-1) : ℕ) : ZMod n) = 0 := by
    push_cast
    exact firstPowerSum hn
  obtain ⟨t,ht⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hzmod
  have hT : a ^ 2 * (∑ k ∈ Ico 1 n, (k : R) ^ (n-1)) = 0 := by
    have hsum : (∑ k ∈ Ico 1 n, k ^ (n-1)) = ∑ k ∈ range n, k ^ (n-1) := by
      apply sum_subset
      · intro k hk; exact mem_range.mpr (mem_Ico.mp hk).2
      · intro k hk hnot
        have hk0 : k=0 := by simpa [mem_Ico, (mem_range.mp hk)] using hnot
        subst k
        exact zero_pow (by omega)
    have hcast : (∑ k ∈ Ico 1 n, (k : R) ^ (n-1)) = a * (t : R) := by
      have this := congrArg (fun x : ℕ => (x : ZMod (n ^ 3))) (hsum.trans ht)
      change (∑ k ∈ Ico 1 n, (k : ZMod (n ^ 3)) ^ (n-1)) =
        (n : ZMod (n ^ 3)) * (t : ZMod (n ^ 3))
      push_cast at this
      exact this
    rw [hcast, ← mul_assoc]
    have ha : a ^ 2 * a = 0 := by
      rw [← pow_succ]
      dsimp [a]
      exact_mod_cast (ZMod.natCast_self (n ^ 3))
    rw [ha, zero_mul]
  simp only [cubeMod_id hpos ho, sum_add_distrib, sum_neg_distrib, ← mul_sum] at heq
  change -S + a ^ 2 * (∑ k ∈ Ico 1 n, (k : R) ^ (n-1)) = S at heq
  rw [hT, add_zero] at heq
  have h₂ : Nat.Coprime 2 (n ^ 3) := Nat.coprime_two_left.mpr ho.pow
  have hz : (2 : R) * S = 0 := by
    calc
      _ = S + S := two_mul S
      _ = -S + S := congrArg (· + S) heq.symm
      _ = 0 := neg_add_cancel S
  apply (IsUnit.mul_right_eq_zero ((ZMod.isUnit_iff_coprime 2 (n ^ 3)).2 h₂)).1
  exact hz

end AntiCarmichael

open Finset
namespace AntiCarmichael

noncomputable def baseOrder (p : ℕ) : ℕ := orderOf (2 : ZMod p)

theorem order_dvd_prime_minus_one {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    baseOrder p ∣ p - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have h₂ : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdiv := (ZMod.natCast_eq_zero_iff 2 p).1 h
    exact (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) hdiv)
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h₂)

theorem order_pos {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) : 0 < baseOrder p := by
  have hh := order_dvd_prime_minus_one hp hp2
  exact Nat.pos_of_ne_zero (fun hz => by rw [hz, zero_dvd_iff] at hh; omega)

theorem prime_dvd_power_order {p : ℕ} : p ∣ 2 ^ baseOrder p - 1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).1
  rw [Nat.cast_sub (one_le_pow₀ (by decide : 1 ≤ (2 : ℕ))), Nat.cast_pow]
  simp only [Nat.cast_ofNat, Nat.cast_one, baseOrder]
  rw [pow_orderOf_eq_one, sub_self]

def primesBlock (j : ℕ) : Finset ℕ :=
  (Ico (2 ^ j) (2 ^ (j+1))).filter fun p => p.Prime ∧ 2 < p

noncomputable def smallOrders (j : ℕ) : Finset ℕ :=
  (primesBlock j).filter fun p => baseOrder p ≤ j ^ 2

private def orderProduct (j : ℕ) : ℕ :=
  ∏ e ∈ Icc 1 (j ^ 2), (2 ^ e - 1)

theorem card_smallOrders {j : ℕ} (hj : 0 < j) : (smallOrders j).card ≤ j^3 := by
  have hmem {p : ℕ} (hp : p ∈ smallOrders j) :
      2 ^ j ≤ p ∧ p.Prime ∧ 2 < p ∧ baseOrder p ≤ j^2 := by
    rw [smallOrders, mem_filter, primesBlock, mem_filter, mem_Ico] at hp
    exact ⟨hp.1.1.1, hp.1.2.1, hp.1.2.2, hp.2⟩
  have hdvd : ∏ p ∈ smallOrders j, p ∣ orderProduct j := by
    have hint : (∏ p ∈ smallOrders j, (p : ℤ)) ∣ (orderProduct j : ℤ) := by
      apply Finset.prod_dvd_of_coprime
      · intro p hp q hq hne
        apply Nat.Coprime.isCoprime
        apply (hmem hp).2.1.coprime_iff_not_dvd.2
        intro hd
        exact hne (((hmem hq).2.1.eq_one_or_self_of_dvd p hd).resolve_left
          (hmem hp).2.1.ne_one)
      · intro p hp
        obtain ⟨_, hp, hp2, hle⟩ := hmem hp
        exact_mod_cast (prime_dvd_power_order (p:=p)).trans
          (Finset.dvd_prod_of_mem (fun e => 2 ^ e - 1)
            (mem_Icc.mpr ⟨order_pos hp hp2, hle⟩))
    rw [← Nat.cast_prod] at hint
    exact (Int.natCast_dvd_natCast).1 hint
  have hpos : 0 < orderProduct j := by
    apply prod_pos
    intro e he
    have h := Nat.one_lt_pow (Nat.ne_of_gt (mem_Icc.mp he).1) (by decide : 1 < 2)
    omega
  have hl : 2 ^ (j * (smallOrders j).card) ≤ ∏ p ∈ smallOrders j, p := by
    rw [pow_mul, ← Finset.prod_const]
    exact prod_le_prod' (fun p hp => (hmem hp).1)
  have hu : orderProduct j ≤ 2 ^ (j * j^3) := by
    calc
      _ ≤ ∏ _ ∈ Icc 1 (j^2), 2 ^ (j^2) := by
        apply prod_le_prod'
        intro e he
        exact (Nat.sub_le ..).trans (Nat.pow_le_pow_right (by decide) (mem_Icc.mp he).2)
      _ = _ := by
        rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel, ← pow_mul]
        congr 1
        ring
  have h := hl.trans ((Nat.le_of_dvd hpos hdvd).trans hu)
  exact Nat.le_of_mul_le_mul_left ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h) hj


noncomputable def weight (p : ℕ) : ℝ := 1 / ((p : ℝ) * (baseOrder p : ℝ))

theorem weight_nonneg (p : ℕ) : 0 ≤ weight p := by unfold weight; positivity

private lemma primesBlock_card_le (j : ℕ) : (primesBlock j).card ≤ 2 ^ j := by
  have h := card_filter_le (s := Ico (2 ^ j) (2 ^ (j+1)))
    (p := fun p => p.Prime ∧ 2 < p)
  simpa only [primesBlock, Nat.card_Ico, pow_succ, Nat.mul_two, Nat.add_sub_cancel] using h

private lemma block_sum_le (j : ℕ) :
    ∑ p ∈ primesBlock j, weight p ≤ (j : ℝ)^3 / 2^j + 1 / (j : ℝ)^2 := by
  by_cases hj : 0 < j
  · have smallBound : ∑ p ∈ smallOrders j, weight p ≤ (j : ℝ)^3 / 2^j := by
      calc
        _ ≤ ∑ _ ∈ smallOrders j, (1 : ℝ) / 2^j := by
          apply sum_le_sum
          intro p hp
          have hp' := (mem_filter.mp hp).1
          have ⟨hpI, hpPrime, hpTwo⟩ := mem_filter.mp hp'
          have hpow : (2 : ℝ)^j ≤ p := by exact_mod_cast (mem_Ico.mp hpI).1
          have hord : (1 : ℝ) ≤ baseOrder p := by exact_mod_cast order_pos hpPrime hpTwo
          unfold weight
          apply one_div_le_one_div_of_le (by positivity)
          exact hpow.trans (le_mul_of_one_le_right (by positivity) hord)
        _ = (↑(smallOrders j).card : ℝ) / 2^j := by simp [div_eq_mul_inv]
        _ ≤ _ := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact_mod_cast card_smallOrders hj
    have bigBound : ∑ p ∈ primesBlock j \ smallOrders j, weight p ≤ 1 / (j : ℝ)^2 := by
      calc
        _ ≤ ∑ _ ∈ primesBlock j \ smallOrders j, (1 : ℝ) / (2^j * (j : ℝ)^2) := by
          apply sum_le_sum
          intro p hp
          have ⟨hp', hnotsmall⟩ := mem_sdiff.mp hp
          have hpI := (mem_filter.mp hp').1
          have hpow : (2 : ℝ)^j ≤ p := by exact_mod_cast (mem_Ico.mp hpI).1
          have hord : j^2 ≤ baseOrder p :=
            le_of_lt (lt_of_not_ge fun h => hnotsmall (mem_filter.mpr ⟨hp',h⟩))
          have hpowOrder : (j : ℝ)^2 ≤ baseOrder p := by exact_mod_cast hord
          unfold weight
          exact one_div_le_one_div_of_le (by positivity)
            (mul_le_mul hpow hpowOrder (by positivity) (by positivity))
        _ = (↑(primesBlock j \ smallOrders j).card : ℝ) / (2^j * (j : ℝ)^2) := by
          simp [div_eq_mul_inv]
        _ ≤ (2:ℝ)^j / (2^j * (j : ℝ)^2) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact_mod_cast (card_le_card sdiff_subset).trans (primesBlock_card_le j)
        _ = _ := by field_simp
    have hsub : smallOrders j ⊆ primesBlock j := filter_subset _ _
    rw [← sum_sdiff hsub, add_comm]
    exact add_le_add smallBound bigBound
  · have hz : j=0 := by omega
    subst j
    have hempty : primesBlock 0 = ∅ := by decide
    simp [hempty]

private def oddPrimeFromBlock :
    (Σ j : ℕ, ↥(primesBlock j)) ≃ {p : ℕ // p.Prime ∧ 2 < p} where
  toFun a := ⟨a.2.val, (mem_filter.mp a.2.property).2⟩
  invFun p := ⟨Nat.log 2 p.val, ⟨p.val, mem_filter.mpr
    ⟨mem_Ico.mpr ⟨Nat.pow_log_le_self 2 p.property.1.ne_zero,
      Nat.lt_pow_succ_log_self (by decide) _⟩, p.property⟩⟩⟩
  left_inv := by
    rintro ⟨j, p, hp⟩
    have he : Nat.log 2 p = j :=
      (Nat.log_eq_iff (b := 2) (m := j) (n := p) (Or.inr ⟨by decide, (mem_filter.mp hp).2.1.ne_zero⟩)).2
        (mem_Ico.mp ((mem_filter.mp hp).1))
    subst j
    rfl
  right_inv := by intro p; rfl

private theorem block_series_summable :
    Summable (fun p : Σ j : ℕ, ↥(primesBlock j) => weight p.2.val) := by
  apply (summable_sigma_of_nonneg (fun p : Σ j : ℕ, ↥(primesBlock j) => weight_nonneg p.2.val)).2
  constructor
  · intro j; exact (hasSum_fintype _).summable
  · have hgeo : Summable (fun j : ℕ => (j : ℝ)^3 / 2^j) := by
      apply (summable_pow_mul_geometric_of_norm_lt_one 3 (r:=(1/2:ℝ)) (by norm_num)).congr
      intro j
      simp [div_eq_mul_inv]
    have hp : Summable (fun j : ℕ => 1 / (j : ℝ)^2) :=
      Real.summable_one_div_nat_pow.mpr (by decide)
    apply (hgeo.add hp).of_nonneg_of_le (fun _ => tsum_nonneg (fun _ => weight_nonneg _))
    intro j
    simpa only [Finset.tsum_subtype] using block_sum_le j

theorem summable_weight : Summable (fun p : {p : ℕ // p.Prime ∧ 2 < p} => weight p.val) := by
  exact (Equiv.summable_iff
    (f := fun p : {p : ℕ // p.Prime ∧ 2 < p} => weight p.val) oddPrimeFromBlock).1
    block_series_summable

end AntiCarmichael

open Finset
namespace AntiCarmichael

def inProgression (K n : ℕ) : Prop := K.factorial ∣ n+1

def badAt (p n : ℕ) : Prop := p ∣ n ∧ baseOrder p ∣ n-1

theorem badPrime {K n : ℕ} (hK : 2 ≤ K) (hn : 1 < n)
    (hprog : inProgression K n) (hnB : ¬ B n) :
    ∃ p, p.Prime ∧ K < p ∧ p ≤ n ∧ badAt p n := by
  have hnc : ¬ n.Coprime (2 ^ n - 2) := fun hc => hnB ⟨hn,hc⟩
  have hg : n.gcd (2 ^ n - 2) ≠ 1 := hnc
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hg
  have hpn := hd.trans (Nat.gcd_dvd_left n (2 ^ n - 2))
  have hpow := hd.trans (Nat.gcd_dvd_right n (2 ^ n - 2))
  have hpK : K < p := by
    by_contra! hk
    have h1 : p ∣ n + 1 := (hp.dvd_factorial.mpr hk).trans hprog
    have hu : p ∣ 1 := (Nat.dvd_add_iff_right hpn).mpr h1
    exact hp.not_dvd_one hu
  have h₂ : 2 < p := hK.trans_lt hpK
  have he : 2 ^ n - 2 = 2 * (2 ^ (n - 1) - 1) := by
    conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ, mul_comm]
    omega
  rw [he,hp.dvd_mul] at hpow
  have hpow' := hpow.resolve_left (fun h => by
    exact (not_le_of_gt h₂) (Nat.le_of_dvd (by decide) h))
  have hcast := (ZMod.natCast_eq_zero_iff _ _).2 hpow'
  rw [Nat.cast_sub (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))), Nat.cast_pow,
    Nat.cast_ofNat,Nat.cast_one,sub_eq_zero] at hcast
  exact ⟨p,hp,hpK,Nat.le_of_dvd (by omega) hpn,hpn,orderOf_dvd_of_pow_eq_one hcast⟩

theorem bad_modulus_lower {K p n : ℕ}
    (hprog : inProgression K n) (hn : 1 < n) (hbad : badAt p n) :
    K.factorial * p * baseOrder p ≤ 2 * (p * K.factorial.lcm (baseOrder p)) := by
  let g := K.factorial.gcd (baseOrder p)
  have hp' : g ∣ n+1 := (Nat.gcd_dvd_left _ _).trans hprog
  have hq' : g ∣ n-1 := (Nat.gcd_dvd_right _ _).trans hbad.2
  have hd : g ∣ 2 := by
    have hh := Nat.dvd_sub hp' hq'
    rwa [show n+1-(n-1)=2 by omega] at hh
  have hg : g ≤ 2 := Nat.le_of_dvd (by decide) hd
  have hh : K.factorial.gcd (baseOrder p) * K.factorial.lcm (baseOrder p) =
      K.factorial * baseOrder p := Nat.gcd_mul_lcm _ _
  change g * K.factorial.lcm (baseOrder p) = _ at hh
  calc
    _ = (g * K.factorial.lcm (baseOrder p)) * p := by rw [hh]; ring
    _ ≤ _ := by
      calc
        _ ≤ (2 * K.factorial.lcm (baseOrder p)) * p := by gcongr
        _ = _ := by ring

theorem bad_same_class {K p n m : ℕ} (hp : p.Prime) (hpK : K < p) (hp2 : 2 < p)
    (hn : 1 < n) (hm : 1 < m)
    (hnP : inProgression K n) (hmP : inProgression K m)
    (hnB : badAt p n) (hmB : badAt p m) :
    n ≡ m [MOD p * K.factorial.lcm (baseOrder p)] := by
  have hM : n ≡ m [MOD K.factorial] := by
    have h1 := (Nat.modEq_zero_iff_dvd.mpr hnP).trans (Nat.modEq_zero_iff_dvd.mpr hmP).symm
    exact Nat.ModEq.add_right_cancel' 1 h1
  have he : n ≡ m [MOD baseOrder p] := by
    have h1 := (Nat.modEq_zero_iff_dvd.mpr hnB.2).trans
      (Nat.modEq_zero_iff_dvd.mpr hmB.2).symm
    have hh := h1.add_right 1
    convert hh using 1 <;> omega
  have hq : n ≡ m [MOD p] :=
    (Nat.modEq_zero_iff_dvd.mpr hnB.1).trans (Nat.modEq_zero_iff_dvd.mpr hmB.1).symm
  have heDiv := order_dvd_prime_minus_one hp hp2
  have hP : p.Coprime (baseOrder p) := hp.coprime_iff_not_dvd.mpr fun hh =>
    (not_le_of_gt (by omega : p-1 < p)) (Nat.le_of_dvd (by omega) (hh.trans heDiv))
  have hF : p.Coprime K.factorial := hp.coprime_iff_not_dvd.mpr
    (fun h => (not_le_of_gt hpK) (hp.dvd_factorial.mp h))
  have hcop : p.Coprime (K.factorial.lcm (baseOrder p)) :=
    ((Nat.coprime_mul_iff_right).2 ⟨hF,hP⟩).coprime_dvd_right (Nat.lcm_dvd_mul _ _)
  exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hq,Nat.mod_lcm hM he⟩

lemma class_card_le {s : Finset ℕ} {X D : ℕ}
    (hs : s ⊆ range X) (he : ∀ a ∈ s, ∀ b ∈ s, a ≡ b [MOD D]) :
    s.card ≤ X / D + 1 := by
  rw [← card_range (X / D + 1)]
  apply card_le_card_of_injOn (fun n => n / D)
  · intro n hn
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (Nat.le_of_lt (mem_range.mp (hs hn)))))
  · intro a ha b hb hab
    change a / D = b / D at hab
    have hh := he a ha b hb
    change a % D = b % D at hh
    exact (Nat.div_add_mod a D).symm.trans (by rw [hab, hh, Nat.div_add_mod])

noncomputable def excluded (K p X : ℕ) : Finset ℕ := by
  classical exact (range X).filter (fun n => 1 < n ∧ inProgression K n ∧ badAt p n)

theorem excluded_bound {K p X : ℕ} (hK : 2 ≤ K) (hp : p.Prime) (hpK : K < p) :
    ((excluded K p X).card : ℝ) ≤ (2 / (K.factorial : ℝ)) * X * weight p + 1 := by
  classical
  by_cases h : (excluded K p X).Nonempty
  · obtain ⟨n,hn⟩ := h
    have hg : 1 < n ∧ inProgression K n ∧ badAt p n := (mem_filter.mp hn).2
    have hM := bad_modulus_lower hg.2.1 hg.1 hg.2.2
    let D := p * K.factorial.lcm (baseOrder p)
    have hp2 := hK.trans_lt hpK
    have hD : 0 < D := Nat.mul_pos hp.pos (Nat.lcm_pos (Nat.factorial_pos _) (order_pos hp hp2))
    have hI : (excluded K p X).card ≤ X / D + 1 := by
      apply class_card_le (filter_subset _ _)
      intro a ha b hb
      obtain ⟨ha₀,ha₁,ha₂⟩ := (mem_filter.mp ha).2
      obtain ⟨hb₀,hb₁,hb₂⟩ := (mem_filter.mp hb).2
      exact bad_same_class hp hpK hp2 ha₀ hb₀ ha₁ hb₁ ha₂ hb₂
    have hdiv := Nat.cast_div_le (α := ℝ) (m := X) (n := D)
    have hd : (0 : ℝ) < D := by exact_mod_cast hD
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have he : (0 : ℝ) < baseOrder p := by exact_mod_cast order_pos hp hp2
    have hf : (0 : ℝ) < K.factorial := by exact_mod_cast Nat.factorial_pos K
    have hm : (K.factorial : ℝ) * p * baseOrder p ≤ 2 * (D : ℝ) := by exact_mod_cast hM
    calc
      _ ≤ (↑(X / D) : ℝ) + 1 := by exact_mod_cast hI
      _ ≤ X / (D : ℝ) + 1 := add_le_add hdiv le_rfl
      _ ≤ _ := by
        have hmain : (X : ℝ) / (D : ℝ) ≤ (2 / (K.factorial : ℝ)) * X * weight p := by
          unfold weight
          field_simp
          nlinarith [mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ X)]
        exact add_le_add hmain le_rfl
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero]
    linarith [show 0 ≤ (2 / (K.factorial : ℝ)) * X * weight p from
      mul_nonneg (by positivity) (weight_nonneg p)]

end AntiCarmichael

open Finset Filter
open scoped Topology

namespace AntiCarmichael

private noncomputable def primeWeight : ℕ → ℝ :=
  Set.indicator {p | p.Prime ∧ 2 < p} weight

private lemma primeWeight_nonneg (p : ℕ) : 0 ≤ primeWeight p := by
  unfold primeWeight
  exact Set.indicator_nonneg (fun x _ => weight_nonneg x) _

private lemma primeWeight_summable : Summable primeWeight :=
  summable_subtype_iff_indicator.mp summable_weight

lemma small_weight_tail :
    ∃ K : ℕ, 3 ≤ K ∧ ∀ s : Finset ℕ,
      (∀ p ∈ s, p.Prime ∧ K < p) → ∑ p ∈ s, weight p < 1/8 := by
  classical
  have hc := primeWeight_summable.hasSum.tendsto_sum_nat
  have hout := (Metric.tendsto_nhds.mp hc) (1/8) (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hout
  let K := max 3 N
  refine ⟨K, le_max_left _ _, ?_⟩
  intro s hs
  have ha : Disjoint (range K) s := by
    rw [Finset.disjoint_left]
    intro p hp hp2
    have hlt := (hs p hp2).2
    have hr := mem_range.mp hp
    omega
  have ht := primeWeight_summable.sum_le_tsum (range K ∪ s)
    (fun p _ => primeWeight_nonneg p)
  rw [sum_union ha] at ht
  have he : ∑ p ∈ s, primeWeight p = ∑ p ∈ s, weight p := by
    apply sum_congr rfl
    intro p hp
    have hmem : p ∈ {p : ℕ | p.Prime ∧ 2 < p} :=
      ⟨(hs p hp).1, (by omega : 2 < K).trans (hs p hp).2⟩
    exact Set.indicator_of_mem hmem _
  rw [he] at ht
  have hf := hN K (le_max_right _ _)
  rw [Real.dist_eq] at hf
  have := neg_lt_of_abs_lt hf
  linarith

lemma progression_count {K X : ℕ} (hK : 3 ≤ K) :
    prefixCount (fun n => 1 < n ∧ inProgression K n) X = X / K.factorial := by
  classical
  rw [prefix_eq_card]
  let F := (range X).filter (fun n => 1 < n ∧ inProgression K n)
  let G := (Ioc 0 X).filter (fun n => K.factorial ∣ n)
  change F.card = _
  rw [← Nat.Ioc_filter_dvd_card_eq_div X K.factorial]
  change F.card = G.card
  have hmap : F.map ⟨Nat.succ, Nat.succ_injective⟩ = G := by
    ext n
    dsimp [F,G]
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_filter, mem_range, mem_Ioc]
    constructor
    · rintro ⟨a, ⟨ha,ha1,hp⟩,rfl⟩
      exact ⟨⟨by omega,by omega⟩,hp⟩
    · rintro ⟨⟨hn,hX⟩,hd⟩
      have h6 : 6 ≤ K.factorial := Nat.factorial_le hK
      have hn6 : 6 ≤ n := h6.trans (Nat.le_of_dvd hn hd)
      refine ⟨n-1, ⟨by omega, by omega, ?_⟩, by omega⟩
      unfold inProgression
      rwa [show n-1+1=n by omega]
  rw [← hmap, card_map]

private def activePrimes (K X : ℕ) : Finset ℕ :=
  (range X).filter (fun p => p.Prime ∧ K < p)

lemma bad_count_le {K X : ℕ} (hK : 3 ≤ K) :
    (prefixCount (fun n => 1 < n ∧ inProgression K n ∧ ¬ B n) X : ℝ) ≤
      (2 / (K.factorial : ℝ)) * X * (∑ p ∈ activePrimes K X, weight p) +
        (prefixCount Nat.Prime X : ℝ) := by
  classical
  let S := activePrimes K X
  let F := (range X).filter (fun n => 1 < n ∧ inProgression K n ∧ ¬ B n)
  have hu : F ⊆ S.biUnion (fun p => excluded K p X) := by
    intro n hn
    obtain ⟨hX,h1,hP,hB⟩ := mem_filter.mp hn
    obtain ⟨p,hp,hKp,hpn,hbad⟩ := badPrime (by omega : 2 ≤ K) h1 hP hB
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr
      ⟨mem_range.mpr (hpn.trans_lt (mem_range.mp hX)),hp,hKp⟩,
      mem_filter.mpr ⟨hX,h1,hP,hbad⟩⟩
  have hcard : F.card ≤ ∑ p ∈ S, (excluded K p X).card :=
    (card_le_card hu).trans card_biUnion_le
  have hsCard : S.card ≤ prefixCount Nat.Prime X := by
    rw [prefix_eq_card]
    apply card_le_card
    intro p hp
    obtain ⟨h1,h2,_⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨h1,h2⟩
  rw [prefix_eq_card]
  change (F.card : ℝ) ≤ _
  calc
    _ ≤ ∑ p ∈ S, ((excluded K p X).card : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ p ∈ S, ((2 / (K.factorial : ℝ))*X*weight p + 1) := by
      apply sum_le_sum
      intro p hp
      have ⟨_, hp, hpK⟩ := mem_filter.mp hp
      exact excluded_bound (by omega) hp hpK
    _ = (2 / (K.factorial : ℝ))*X*(∑ p ∈ S, weight p) + S.card := by
      simp [sum_add_distrib, mul_sum]
    _ ≤ _ := by exact add_le_add le_rfl (by exact_mod_cast hsCard)

theorem positive_lower_density
    (hprime : Tendsto (fun X : ℕ => (prefixCount Nat.Prime X : ℝ) / X) atTop (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, c * X ≤ prefixCount B X := by
  classical
  obtain ⟨K,hK,hTail⟩ := small_weight_tail
  let M : ℝ := K.factorial
  have hM : 0 < M := by dsimp [M]; positivity
  let c : ℝ := 1 / (4*M)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c,hc,?_⟩
  have hp := (tendsto_order.mp hprime).2 c hc
  filter_upwards [hp, eventually_ge_atTop (4*K.factorial), eventually_gt_atTop (0:ℕ)]
    with X hx hXM hx0
  have hXR : (0 : ℝ) < X := by positivity
  have hx' := (div_lt_iff₀ hXR).mp hx
  have hthr : 1 ≤ c * (X:ℝ) := by
    dsimp [c]
    have h : 4*M ≤ (X:ℝ) := by dsimp [M]; exact_mod_cast hXM
    field_simp
    linarith
  have hgood : prefixCount (fun n => 1 < n ∧ inProgression K n) X ≤
      prefixCount B X + prefixCount (fun n => 1 < n ∧ inProgression K n ∧ ¬ B n) X := by
    repeat rw [prefix_eq_card]
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro n hn
    have ⟨hr,h1,hP⟩ := mem_filter.mp hn
    by_cases hB : B n
    · exact mem_union_left _ (mem_filter.mpr ⟨hr,hB⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hr,h1,hP,hB⟩)
  rw [progression_count hK] at hgood
  have hgood' : ((X / K.factorial : ℕ) : ℝ) ≤
      (prefixCount B X : ℝ) + prefixCount (fun n => 1 < n ∧ inProgression K n ∧ ¬ B n) X := by
    exact_mod_cast hgood
  have hb := bad_count_le (X:=X) hK
  have ht := hTail (activePrimes K X) (fun p hp => (mem_filter.mp hp).2)
  have hbound : (2/M)*X*(∑ p ∈ activePrimes K X, weight p) ≤ c*X := by
    calc
      _ ≤ (2/M) * X * (1/8) := mul_le_mul_of_nonneg_left ht.le (by positivity)
      _ = _ := by
        dsimp [c]
        field_simp
        ring
  have hflo : (X:ℝ)/M ≤ ((X/K.factorial : ℕ) : ℝ)+1 := by
    apply (div_le_iff₀ hM).2
    have hn := Nat.div_add_mod X K.factorial
    have hr := Nat.mod_lt X (Nat.factorial_pos K)
    have hh : X ≤ (X / K.factorial + 1) * K.factorial := by
      rw [Nat.add_mul, one_mul, mul_comm (X / K.factorial)]
      omega
    dsimp [M]
    exact_mod_cast hh
  change (prefixCount (fun n => 1 < n ∧ inProgression K n ∧ ¬ B n) X : ℝ) ≤
    (2/M)*X*(∑ p ∈ activePrimes K X, weight p) + prefixCount Nat.Prime X at hb
  have hid : (X:ℝ)/M = 4*(c*X) := by dsimp [c]; field_simp
  linarith

end AntiCarmichael

open Finset Filter
open scoped Topology

namespace AntiCarmichael

private lemma prefix_mono {P Q : ℕ → Prop} (hs : ∀ n, P n → Q n) (X : ℕ) :
    prefixCount P X ≤ prefixCount Q X := by
  classical
  rw [prefix_eq_card, prefix_eq_card]
  apply card_le_card
  intro n hn
  obtain ⟨hr, hp⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hr,hs n hp⟩

theorem zero_relative_semiprime_density {P : ℕ → Prop}
    (hP : ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, c * X ≤ prefixCount P X) :
    Tendsto (semiprimeFrequency P) atTop (𝓝 0) := by
  obtain ⟨c,hc,hP⟩ := hP
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hS := (tendsto_order.mp semiprime_density_zero).2 (ε*c) (mul_pos hε hc)
  filter_upwards [hP,hS,eventually_gt_atTop (0 : ℕ)] with X hP hS hX
  have hXR : (0 : ℝ) < X := by exact_mod_cast hX
  have hD : (0 : ℝ) < prefixCount P X := (mul_pos hc hXR).trans_le hP
  have hcard : (prefixCount (fun n => P n ∧ n.IsSemiprime) X : ℝ) ≤
      prefixCount Nat.IsSemiprime X := by
    exact_mod_cast prefix_mono (P := fun n => P n ∧ n.IsSemiprime)
      (Q := Nat.IsSemiprime) (fun _ hn => hn.2) X
  have hS' := (div_lt_iff₀ hXR).mp hS
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by unfold semiprimeFrequency; positivity)]
  unfold semiprimeFrequency
  apply (div_lt_iff₀ hD).2
  calc
    _ ≤ (prefixCount Nat.IsSemiprime X : ℝ) := hcard
    _ < ε*c*X := hS'
    _ = ε*(c*X) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hP hε.le

theorem both_frequencies_zero :
    Tendsto (semiprimeFrequency A) atTop (𝓝 0) ∧
    Tendsto (semiprimeFrequency B) atTop (𝓝 0) := by
  obtain ⟨c,hc,hB⟩ := positive_lower_density prime_density_zero
  refine ⟨zero_relative_semiprime_density ⟨c,hc,?_⟩,
    zero_relative_semiprime_density ⟨c,hc,hB⟩⟩
  filter_upwards [hB] with X hX
  exact hX.trans (by exact_mod_cast prefix_mono (fun _ => subset) X)


theorem neither_eventual_majority :
    ¬ MostAreSemiprimes := by
  intro h
  have hlt := (tendsto_order.mp both_frequencies_zero.2).2 (1/2)
    (by norm_num)
  have this : ∀ᶠ X : ℕ in atTop, False := by
    filter_upwards [h.2,hlt] with X hgt hlt
    linarith
  exact this.exists.elim (fun _ hf => hf)

end AntiCarmichael

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a321487.main) := by
  intro h
  exact AntiCarmichael.neither_eventual_majority h.2
