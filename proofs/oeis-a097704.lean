import OMAStatements.S_oeis_a097704
import Mathlib

/-! Count the multiples of 25 and 49 whose Bernoulli numerators are divisible
by the respective squares. Use Faulhaber's identity and the
von Staudt–Clausen theorem for the square divisibility. For the lower bound
on exceptions, use 2k+1 = 605u with u squarefree and coprime to 330.
The exceptional family was previously noted by Solfanbtc on the problem desk.
-/

open scoped BigOperators
open Finset WithZero OMA.S_oeis_a097704

namespace A097704

private lemma valuation_nat_le_one (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Rat.padicValuation p (n : ℚ) ≤ 1 := by
  simpa [← Rat.padicValuation_cast] using Int.padicValuation_le_one p (n : ℤ)

private lemma valuation_int_le_one (p : ℕ) [Fact p.Prime] (n : ℤ) :
    Rat.padicValuation p (n : ℚ) ≤ 1 := by
  simpa [Rat.padicValuation_cast] using Int.padicValuation_le_one p n

private lemma prime_div_prime_integral (p q : ℕ) [Fact p.Prime] (hq : q.Prime) :
    Rat.padicValuation p ((p : ℚ) * (1 / q)) ≤ 1 := by
  by_cases h : p = q
  · subst q
    rw [mul_one_div_cancel (by exact_mod_cast (Fact.out : p.Prime).ne_zero)]
    simp
  · rw [map_mul]
    apply mul_le_one'
    · exact valuation_nat_le_one p p
    · apply Rat.padicValuation_le_one_iff.mpr
      have hden : ((1 : ℚ) / q).den = q := by simp [hq.ne_zero]
      rw [hden]
      exact (Nat.Prime.coprime_iff_not_dvd Fact.out).mp
        ((Nat.coprime_primes (Fact.out : p.Prime) hq).2 h)

private lemma mul_bernoulli_integral (p i : ℕ) [Fact p.Prime] (_hp2 : p ≠ 2) :
    Rat.padicValuation p ((p : ℚ) * bernoulli i) ≤ 1 := by
  by_cases he : Even i
  · obtain ⟨k, rfl⟩ := he
    rw [← two_mul]
    obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
    rw [show bernoulli (2*k) = (z : ℚ) -
        ∑ q ∈ range (2*k+2) with q.Prime ∧ (q-1) ∣ 2*k, (1 : ℚ) / q by
      exact eq_sub_of_add_eq hz.symm]
    rw [mul_sub, Finset.mul_sum]
    apply (Rat.padicValuation p).map_sub_le
    · rw [map_mul]
      exact mul_le_one' (valuation_nat_le_one p _) (valuation_int_le_one p _)
    · exact (Rat.padicValuation p).map_sum_le fun q hq =>
        prime_div_prime_integral p q (mem_filter.mp hq).2.1
  · have ho : Odd i := Nat.not_even_iff_odd.mp he
    by_cases h1 : i = 1
    · subst i
      rw [bernoulli_one, neg_div, mul_neg, Valuation.map_neg]
      exact prime_div_prime_integral p 2 Nat.prime_two
    · simp [bernoulli_eq_zero_of_odd ho (by obtain ⟨k, hk⟩ := ho; omega)]

private lemma bernoulli_integral_add_inverse (p m : ℕ) [Fact p.Prime]
    (hw : (p-1) ∣ 2*m) (hm : m > 0) :
    Rat.padicValuation p (bernoulli (2*m) + 1 / (p : ℚ)) ≤ 1 := by
  let S := (range (2*m+2)).filter fun q => q.Prime ∧ (q-1) ∣ 2*m
  have hp : p.Prime := Fact.out
  have hmem : p ∈ S := by
    apply mem_filter.mpr
    refine ⟨mem_range.mpr ?_, hp, hw⟩
    have hle : p-1 ≤ 2*m := Nat.le_of_dvd (by omega) hw
    omega
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen m
  change (z : ℚ) = bernoulli (2*m) + ∑ q ∈ S, (1 : ℚ)/q at hz
  rw [← Finset.sum_erase_add _ _ hmem] at hz
  have hrew : bernoulli (2*m) + 1/(p : ℚ) = (z : ℚ) -
      ∑ q ∈ S.erase p, (1 : ℚ)/q := by linarith
  rw [hrew]
  exact (Rat.padicValuation p).map_sub_le (valuation_int_le_one p _)
    ((Rat.padicValuation p).map_sum_le fun q hq => by
      have hqprime := (mem_filter.mp (mem_erase.mp hq).2).2.1
      apply Rat.padicValuation_le_one_iff.mpr
      have hden : ((1 : ℚ) / q).den = q := by simp [hqprime.ne_zero]
      rw [hden]
      exact (Nat.Prime.coprime_iff_not_dvd hp).mp
        ((Nat.coprime_primes hqprime hp).2 (mem_erase.mp hq).1).symm)

theorem prime_dvd_bernoulli_den (p m : ℕ) [Fact p.Prime]
    (hw : (p-1) ∣ 2*m) (hm : m > 0) : p ∣ (bernoulli (2*m)).den := by
  by_contra hn
  have h1 := Rat.padicValuation_le_one_iff.mpr hn
  have h2 := bernoulli_integral_add_inverse p m hw hm
  have h3 : Rat.padicValuation p ((bernoulli (2*m) + 1 / (p : ℚ)) -
      bernoulli (2*m)) ≤ 1 := (Rat.padicValuation p).map_sub_le h2 h1
  have hden : ((1 : ℚ) / p).den = p := by simp [(Fact.out : p.Prime).ne_zero]
  rw [add_sub_cancel_left, Rat.padicValuation_le_one_iff, hden] at h3
  exact h3 (dvd_refl _)

private lemma p_dvd_choose_near_top {p n : ℕ} (hp : p.Prime) (hp6 : ¬p ∣ 6)
    (hn : 3 ≤ n) (hpn : p ∣ n) : p ∣ (n+1).choose (n-2) := by
  rw [Nat.choose_symm_of_eq_add (by omega : n+1 = n-2+3)]
  have he := Nat.descFactorial_eq_factorial_mul_choose (n+1) 3
  have he' : (n-1) * (n * (n+1)) = 6 * (n+1).choose 3 := by
    simpa [show (3 : ℕ) = 2+1 by decide, Nat.descFactorial_succ,
      show n + 1 - 2 = n - 1 by omega, Nat.factorial] using he
  have h := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hpn (n+1)) (n-1)
  rw [he', hp.dvd_mul] at h
  exact h.resolve_left hp6

private lemma integral_cast_choose_div (p n i : ℕ) [Fact p.Prime] (hpn : p ∣ n) :
    Rat.padicValuation p (((n+1).choose i : ℚ) / ((n+1 : ℕ) : ℚ)) ≤ 1 := by
  have hp : p.Prime := Fact.out
  have hneq : ¬ p ∣ n+1 := by
    intro h
    have : p ∣ 1 := (Nat.dvd_add_iff_right hpn).mpr h
    exact hp.not_dvd_one this
  have hv : Rat.padicValuation p ((n+1 : ℕ) : ℚ) = 1 := by
    have hv := (Int.padicValuation_eq_one_iff (p := p) (x := ((n+1 : ℕ) : ℤ))).mpr
      (by exact_mod_cast hneq)
    simpa [← Rat.padicValuation_cast] using hv
  rw [map_div₀, hv, div_one]
  exact valuation_nat_le_one p _

private lemma bernoulli_div_sq_integral (p n : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (hp6 : ¬p ∣ 6) (hn : 4 ≤ n) (he : Even n) (hpn : p ∣ n)
    (hsum : p^3 ∣ ∑ v ∈ range p, v^n) :
    Rat.padicValuation p (bernoulli n / (p : ℚ)^2) ≤ 1 := by
  have hp_ne : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hnp_ne : (((n+1 : ℕ) : ℚ)) ≠ 0 := by positivity
  let term (i : ℕ) : ℚ :=
    bernoulli i * ((n+1).choose i : ℚ) * (p : ℚ)^(n+1-i) / ((n+1 : ℕ) : ℚ)
  have hf : (∑ v ∈ range p, (v : ℚ)^n) = (∑ i ∈ range n, term i) +
      bernoulli n * (p : ℚ) := by
    rw [sum_range_pow, Finset.sum_range_succ]
    dsimp [term]
    push_cast
    simp only [Nat.choose_succ_self_right, Nat.cast_succ,
      show n + 1 - n = 1 by omega, pow_one]
    congr 1
    field_simp
  have hv_sum : Rat.padicValuation p ((∑ v ∈ range p, (v : ℚ)^n) / (p : ℚ)^3) ≤ 1 := by
    obtain ⟨k, hk⟩ := hsum
    have hk' : (∑ v ∈ range p, (v : ℚ)^n) = (p : ℚ)^3 * (k : ℚ) := by exact_mod_cast hk
    rw [hk']
    rw [show (p : ℚ)^3 * k / (p : ℚ)^3 = (k : ℚ) by field_simp]
    exact valuation_nat_le_one p k
  have hv_term : ∀ i ∈ range n, Rat.padicValuation p (term i / (p : ℚ)^3) ≤ 1 := by
    intro i hi
    have hi' := mem_range.mp hi
    by_cases h1 : i = n-1
    · have ho : Odd i := by obtain ⟨k, hk⟩ := he; exact ⟨k-1, by omega⟩
      simp [term, bernoulli_eq_zero_of_odd ho (by omega : 1 < i)]
    · by_cases h2 : i = n-2
      · obtain ⟨c,hc⟩ := p_dvd_choose_near_top (Fact.out : p.Prime) hp6 (by omega) hpn
        have hcast : ((n+1).choose i : ℚ) = (p : ℚ) * c := by
          subst i
          exact_mod_cast hc
        have eq := show term i / (p : ℚ)^3 =
          ((p : ℚ) * bernoulli i) * ((c : ℚ) / ((n+1 : ℕ) : ℚ)) by
            dsimp [term]
            rw [hcast, show n+1-i = 3 by omega]
            field_simp
        rw [eq, map_mul]
        apply mul_le_one' (mul_bernoulli_integral p i hp2)
        have hden : Rat.padicValuation p (((n+1 : ℕ) : ℚ)) = 1 := by
          have hn' : ¬ p ∣ n+1 := fun hh =>
            (Fact.out : p.Prime).not_dvd_one ((Nat.dvd_add_iff_right hpn).mpr hh)
          have hv := (Int.padicValuation_eq_one_iff (p := p) (x := ((n+1 : ℕ) : ℤ))).mpr
            (by exact_mod_cast hn')
          simpa [← Rat.padicValuation_cast] using hv
        rw [map_div₀, hden, div_one]
        exact valuation_nat_le_one p c
      · have hi_exp : n+1-i = (n-3-i)+4 := by omega
        have eq := show term i / (p : ℚ)^3 = ((p : ℚ) * bernoulli i) *
            (((n+1).choose i : ℚ) / ((n+1 : ℕ) : ℚ)) * (p : ℚ)^(n-3-i) by
          dsimp [term]
          rw [hi_exp, pow_add]
          field_simp
        rw [eq, map_mul, map_mul, map_pow]
        exact mul_le_one' (mul_le_one' (mul_bernoulli_integral p i hp2)
          (integral_cast_choose_div p n i hpn)) (pow_le_one₀ zero_le (valuation_nat_le_one p p))
  have heq : bernoulli n / (p : ℚ)^2 =
      (∑ v ∈ range p, (v : ℚ)^n) / (p : ℚ)^3 -
        ∑ i ∈ range n, term i / (p : ℚ)^3 := by
    rw [← Finset.sum_div, hf, add_div, add_sub_cancel_left]
    field_simp
  rw [heq]
  exact (Rat.padicValuation p).map_sub_le hv_sum ((Rat.padicValuation p).map_sum_le hv_term)

theorem sq_dvd_bernoulli_num_of_pow_sum (p n : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (hp6 : ¬p ∣ 6) (hn : 4 ≤ n) (he : Even n) (hpn : p ∣ n)
    (hsum : p^3 ∣ ∑ v ∈ range p, v^n) :
    (p : ℤ)^2 ∣ (bernoulli n).num := by
  let x := bernoulli n
  let y := x / (p : ℚ)^2
  have hy : ¬ p ∣ y.den := Rat.padicValuation_le_one_iff.mp
    (bernoulli_div_sq_integral p n hp2 hp6 hn he hpn hsum)
  have hp_ne : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hxy : x = (p : ℚ)^2 * y := by dsimp [y]; field_simp
  have hz : x.num * (y.den : ℤ) = (p : ℤ)^2 * y.num * (x.den : ℤ) := by
    have hy' : ((y.den : ℕ) : ℚ) ≠ 0 := by exact_mod_cast y.den_ne_zero
    have hx' : ((x.den : ℕ) : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
    nth_rw 1 [← Rat.num_div_den x, ← Rat.num_div_den y] at hxy
    field_simp at hxy
    exact_mod_cast (by linear_combination hxy :
      (x.num : ℚ) * (y.den : ℚ) = (p : ℚ)^2 * (y.num : ℚ) * (x.den : ℚ))
  have hd : (p : ℤ)^2 ∣ (y.den : ℤ) * x.num := by
    rw [mul_comm, hz, mul_assoc]
    exact dvd_mul_right _ _
  have hg : Int.gcd ((p : ℤ)^2) (y.den : ℤ) = 1 := by
    simp only [Int.gcd_eq_natAbs, Int.natAbs_pow, Int.natAbs_natCast]
    exact ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hy).pow_left 2
  exact Int.dvd_of_dvd_mul_right_of_gcd_one hd hg

private lemma pow_sum_periodic {p d n e : ℕ} (he : e > 0) (hm : n % d = e)
    (hp : ∀ i ∈ range p, i ≠ 0 → (i : ZMod (p^3))^d = 1) :
    (∑ i ∈ range p, (i : ZMod (p^3))^n) =
      ∑ i ∈ range p, (i : ZMod (p^3))^e := by
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hz : i = 0
  · subst i
    have hn : n ≠ 0 := by intro h; subst n; simp at hm; omega
    simp [hn, he.ne']
  · have hn : n = e + d * (n / d) := by
      nth_rw 1 [← Nat.mod_add_div n d, hm]
    nth_rw 1 [hn]
    simp [pow_add, pow_mul, hp i hi hz]

set_option maxRecDepth 10000 in
private lemma pow_sum_five (m : ℕ) (hm : Odd m) (hd : 25 ∣ m) :
    5^3 ∣ ∑ v ∈ range 5, v^(2*m) := by
  have hmod : (2*m)%100 = 50 := by
    obtain ⟨k,hk⟩ := hd
    obtain ⟨j,hj⟩ := hm
    omega
  have hz := pow_sum_periodic (p:=5) (d:=100) (n:=2*m) (e:=50) (by decide) hmod
    (by
      intro i hi hn
      have : i < 5 := mem_range.mp hi
      interval_cases i <;> first | contradiction | decide)
  have hbase : (∑ i ∈ range 5, (i : ZMod (5^3))^50) = 0 := by decide
  rw [hbase] at hz
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  exact hz

set_option maxRecDepth 10000 in
private lemma pow_sum_seven (m : ℕ) (hm : ¬3 ∣ m) (hd : 49 ∣ m) :
    7^3 ∣ ∑ v ∈ range 7, v^(2*m) := by
  have hmod : (2*m)%294 = 98 ∨ (2*m)%294 = 196 := by
    obtain ⟨k,hk⟩ := hd
    have hneq : m % 3 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using hm
    omega
  have hp : ∀ i ∈ range 7, i ≠ 0 → (i : ZMod (7^3))^294 = 1 := by
    intro i hi hn
    have : i < 7 := mem_range.mp hi
    interval_cases i <;> first | contradiction | decide
  have hz : (∑ i ∈ range 7, (i : ZMod (7^3))^(2*m)) = 0 := by
    rcases hmod with h | h
    · rw [pow_sum_periodic (by decide) h hp]
      decide
    · rw [pow_sum_periodic (by decide) h hp]
      decide
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  exact hz

theorem five_sq_dvd_bernoulli_num (m : ℕ) (hm : Odd m) (hd : 25 ∣ m) :
    (5 : ℤ)^2 ∣ (bernoulli (2*m)).num := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply sq_dvd_bernoulli_num_of_pow_sum 5 (2*m) (by decide) (by decide)
  · obtain ⟨k,hk⟩ := hm
    obtain ⟨j,hj⟩ := hd
    omega
  · exact even_two_mul m
  · obtain ⟨j,hj⟩ := hd
    omega
  · exact pow_sum_five m hm hd

theorem seven_sq_dvd_bernoulli_num (m : ℕ) (hm : ¬3 ∣ m) (hd : 49 ∣ m) :
    (7 : ℤ)^2 ∣ (bernoulli (2*m)).num := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply sq_dvd_bernoulli_num_of_pow_sum 7 (2*m) (by decide) (by decide)
  · obtain ⟨j,hj⟩ := hd
    have : m ≠ 0 := fun h => hm (h ▸ dvd_zero _)
    omega
  · exact even_two_mul m
  · obtain ⟨j,hj⟩ := hd
    omega
  · exact pow_sum_seven m hm hd

end A097704

namespace A097704

def residues (L : ℕ) (P : ℕ → Prop) [DecidablePred P] : Finset ℕ :=
  (range L).filter P

private lemma count_lower {L X : ℕ} (hL : 0 < L) (P : ℕ → Prop)
    [DecidablePred P] (hP : ∀ m, P m ↔ P (m % L)) :
    (X / L) * (residues L P).card ≤ (residues X P).card := by
  rw [← card_range (X / L), ← card_product]
  apply card_le_card_of_injOn (fun t : ℕ × ℕ => L*t.1+t.2)
  · intro ⟨a,b⟩ ht
    have hab := (mem_product.mp ht)
    have ha := mem_range.mp hab.1
    have hb := mem_filter.mp hab.2
    apply mem_filter.mpr
    refine ⟨mem_range.mpr ?_, (hP _).mpr ?_⟩
    · calc
        L*a+b < L*(a+1) := by rw [Nat.mul_succ]; exact Nat.add_lt_add_left (mem_range.mp hb.1) _
        _ ≤ L*(X/L) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ X := Nat.mul_div_le X L
    · simpa [Nat.mul_mod_right, Nat.add_mod, Nat.mod_eq_of_lt (mem_range.mp hb.1)] using hb.2
  · intro ⟨a,b⟩ ha ⟨c,d⟩ hc h
    have hb : b < L := mem_range.mp (mem_filter.mp (mem_product.mp ha).2).1
    have hd : d < L := mem_range.mp (mem_filter.mp (mem_product.mp hc).2).1
    change L*a+b = L*c+d at h
    have he := congrArg (· % L) h
    simp only [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_eq_of_lt hb,
      Nat.mod_eq_of_lt hd] at he
    subst d
    have hm : L*a=L*c := Nat.add_right_cancel h
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hL hm) rfl

private lemma count_upper {L X : ℕ} (hL : 0 < L) (P : ℕ → Prop)
    [DecidablePred P] (hP : ∀ m, P m ↔ P (m % L)) :
    (residues X P).card ≤ (X / L + 1) * (residues L P).card := by
  rw [← card_range (X / L + 1), ← card_product]
  apply card_le_card_of_injOn (fun m => (m/L, m%L))
  · intro m hm
    have ht := mem_filter.mp hm
    exact mem_product.mpr ⟨mem_range.mpr
        (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp ht.1).le)),
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hL), (hP _).mp ht.2⟩⟩
  · intro x hx y hy he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    dsimp at h1 h2
    rw [← Nat.mod_add_div x L, ← Nat.mod_add_div y L, h1, h2]

noncomputable def goodBelow (X : ℕ) : Finset ℕ := by
  classical
  exact (range X).filter (fun m => eligible m ∧ numeratorGood m)

noncomputable def badBelow (X : ℕ) : Finset ℕ := by
  classical
  exact (range X).filter (fun m => eligible m ∧ ¬ numeratorGood m)

set_option maxRecDepth 10000 in
private lemma good_residue_count :
    (residues 7350 (fun m => m.Coprime 6 ∧ (25 ∣ m ∨ 49 ∣ m))).card = 146 := by
  decide +kernel

set_option maxRecDepth 10000 in
private lemma coprime330_residue_count :
    (residues 330 (fun m => m.Coprime 330)).card = 80 := by
  decide +kernel

private lemma coprime6_residue_count :
    (residues 6 (fun m => m.Coprime 6)).card = 2 := by decide

private lemma coprime_mod {a L : ℕ} (ha : a ∣ L) (m : ℕ) :
    m.Coprime a ↔ (m % L).Coprime a := by
  unfold Nat.Coprime
  have hg₁ := Nat.gcd_dvd_left m a
  have hg₂ := Nat.gcd_dvd_right m a
  have hd₁ := Nat.dvd_gcd ((Nat.dvd_mod_iff (dvd_trans hg₂ ha)).mpr hg₁) hg₂
  have hh₁ := Nat.gcd_dvd_left (m%L) a
  have hh₂ := Nat.gcd_dvd_right (m%L) a
  have hd₂ := Nat.dvd_gcd ((Nat.dvd_mod_iff (dvd_trans hh₂ ha)).mp hh₁) hh₂
  rw [Nat.dvd_antisymm hd₁ hd₂]

private lemma card_multiples_coprime6 (X a : ℕ) (ha : 0 < a) :
    ((residues X (fun m => m.Coprime 6 ∧ a ∣ m)).card : ℚ) ≤ X / (3 * (a : ℚ)) + 4 := by
  have h : (residues X (fun m => m.Coprime 6 ∧ a ∣ m)).card ≤
      (residues (X/a + 1) (fun m => m.Coprime 6)).card := by
    apply card_le_card_of_injOn (fun m => m/a)
    · intro m hm
      obtain ⟨hmX, hmc, hmd⟩ := mem_filter.mp hm
      have he : a*(m/a) = m := Nat.mul_div_cancel' hmd
      have hcop : (m/a).Coprime 6 := hmc.of_dvd_left ⟨a, he.symm.trans (Nat.mul_comm _ _)⟩
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_range.mp hmX).le)), hcop⟩
    · intro a₁ h₁ a₂ h₂ e
      change a₁ / a = a₂ / a at e
      exact (Nat.mul_div_cancel' (mem_filter.mp h₁).2.2).symm.trans <|
        (congrArg (a*·) e).trans (Nat.mul_div_cancel' (mem_filter.mp h₂).2.2)
  have hc := count_upper (L:=6) (X:=X/a+1) (by decide)
    (fun m => m.Coprime 6) (coprime_mod (dvd_refl 6))
  rw [coprime6_residue_count] at hc
  have hdiv : (X/a+1)/6 = X/(6*a) ∨ (X/a+1)/6 = X/(6*a)+1 := by
    rw [Nat.mul_comm, ← Nat.div_div_eq_div_mul]
    omega
  -- Passing from blocks of six loses at most one further coprime pair.
  have hs : (residues X (fun m => m.Coprime 6 ∧ a ∣ m)).card ≤
      (X / (6*a) + 2)*2 := by
    rcases hdiv with he | he <;> omega
  have hs' : ((residues X (fun m => m.Coprime 6 ∧ a ∣ m)).card : ℚ) ≤
        ((X/(6*a) : ℕ) : ℚ)*2+4 := by exact_mod_cast (by omega : _ ≤ (X/(6*a))*2+4)
  refine hs'.trans ?_
  have hmul : ((X / (6*a) : ℕ) : ℚ) * (6*(a:ℚ)) ≤ X := by
    exact_mod_cast Nat.div_mul_le_self X (6*a)
  have hn : (((X/(6*a) : ℕ) : ℚ)*2) ≤ X/(3*(a:ℚ)) := by
    rw [le_div_iff₀ (by positivity : 0 < 3*(a:ℚ))]
    nlinarith only [hmul]
  linarith

private lemma odd_square_recip_le (j : ℕ) (hj : 0 < j) :
    (1 : ℚ)/((2*j+1 : ℕ) : ℚ)^2 ≤
      ((1 : ℚ)/j - (1 : ℚ)/(j+1))/4 := by
  push_cast
  have h : (0:ℚ) < j := by exact_mod_cast hj
  have h1 : (0:ℚ) < j+1 := by positivity
  have h2 : (0:ℚ) < (2*j+1)^2 := by positivity
  field_simp
  nlinarith [sq_nonneg (j:ℚ)]

private lemma sum_odd_sq_recip_le {a b : ℕ} (ha : 0 < a) :
    (∑ j ∈ Ico a b, (1 : ℚ)/((2*j+1 : ℕ) : ℚ)^2) ≤ 1/(4*(a:ℚ)) := by
  have ht : ∀ d : ℕ,
      (∑ j ∈ Ico a (a+d), (1 : ℚ)/((2*j+1 : ℕ) : ℚ)^2) ≤
      ((1 : ℚ)/a - (1 : ℚ)/((a+d : ℕ) : ℚ))/4 := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show a + (d+1) = (a+d)+1 by omega, sum_Ico_succ_top (by omega : a ≤ a+d)]
      have h := odd_square_recip_le (a+d) (by omega)
      push_cast at ih h ⊢
      linarith
  by_cases hb : a ≤ b
  · have h := ht (b-a)
    rw [Nat.add_sub_of_le hb] at h
    have he : (0:ℚ) ≤ 1/(b:ℚ) := by positivity
    calc
      _ ≤ ((1 : ℚ)/a - (1 : ℚ)/b)/4 := h
      _ ≤ ((1 : ℚ)/a)/4 := by linarith only [he]
      _ = _ := by ring
  · rw [Ico_eq_empty_of_le (by omega : b ≤ a), sum_empty]
    positivity

private lemma card_multiples_pos (X a : ℕ) (ha : 0 < a) :
    ((residues X (fun m => 0 < m ∧ a ∣ m)).card : ℚ) ≤ X/(a:ℚ) := by
  have h : (residues X (fun m => 0 < m ∧ a ∣ m)).card ≤ (Icc 1 (X/a)).card := by
    apply card_le_card_of_injOn (fun m => m/a)
    · intro m hm
      obtain ⟨hmX,hmp,hmd⟩ := mem_filter.mp hm
      have hh : a*(m/a) = m := Nat.mul_div_cancel' hmd
      have hpos : 0 < m/a := by
        by_contra! h
        simp [Nat.eq_zero_of_le_zero h] at hh
        omega
      exact mem_Icc.mpr ⟨hpos, Nat.div_le_div_right (mem_range.mp hmX).le⟩
    · intro a₁ h₁ a₂ h₂ e
      change a₁ / a = a₂ / a at e
      exact (Nat.mul_div_cancel' (mem_filter.mp h₁).2.2).symm.trans <|
        (congrArg (a*·) e).trans (Nat.mul_div_cancel' (mem_filter.mp h₂).2.2)
  rw [Nat.card_Icc] at h
  have h' : ((residues X (fun m => 0 < m ∧ a ∣ m)).card : ℚ) ≤ ((X/a : ℕ) : ℚ) := by
    exact_mod_cast (by simpa using h : _ ≤ X/a)
  refine h'.trans ?_
  rw [le_div_iff₀ (by positivity : 0 < (a:ℚ))]
  exact_mod_cast Nat.div_mul_le_self X a

private lemma odd_index_bound {m p X : ℕ} (hX : m < X) (hm : 0 < m) (hp : p.Prime)
    (hp3 : 3 ≤ p) (hd : p*p ∣ m) :
    ∃ j ∈ Ico ((p-1)/2) (Nat.sqrt X + 1), p = 2*j+1 := by
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨j,hj⟩ := ho
  have hle : p ≤ Nat.sqrt X := by
    apply Nat.le_sqrt.mpr
    exact (Nat.le_of_dvd hm hd).trans hX.le
  refine ⟨j, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩

open scoped Classical in
private lemma count_bad_squares (X a : ℕ) (ha : 0 < a) :
    ((residues X (fun m => 0 < m ∧ ∃ p : ℕ, p.Prime ∧ 2*a+1 ≤ p ∧ p*p ∣ m)).card : ℚ)
      ≤ X/(4*(a:ℚ)) := by
  let T := Ico a (Nat.sqrt X + 1)
  let F (j : ℕ) := residues X (fun m => 0 < m ∧ (2*j+1)^2 ∣ m)
  classical
  have hs : residues X (fun m => 0 < m ∧ ∃ p : ℕ, p.Prime ∧ 2*a+1 ≤ p ∧ p*p ∣ m) ⊆
      T.biUnion F := by
    intro m hm
    obtain ⟨hmX,hmp,p,hp,hlarge,hd⟩ := mem_filter.mp hm
    obtain ⟨j,hj,he⟩ := odd_index_bound (mem_range.mp hmX) hmp hp (by omega) hd
    refine mem_biUnion.mpr ⟨j, mem_Ico.mpr ⟨by omega,(mem_Ico.mp hj).2⟩, ?_⟩
    apply mem_filter.mpr
    exact ⟨hmX,hmp,by simpa [he,pow_two] using hd⟩
  have hcards : ((residues X (fun m => 0 < m ∧ ∃ p : ℕ,
      p.Prime ∧ 2*a+1 ≤ p ∧ p*p ∣ m)).card : ℚ) ≤ ∑ j ∈ T, ((F j).card : ℚ) := by
    exact_mod_cast (card_le_card hs).trans card_biUnion_le
  refine hcards.trans ?_
  calc
    (∑ j ∈ T, ((F j).card : ℚ)) ≤
        ∑ j ∈ T, (X:ℚ) * ((1 : ℚ)/((2*j+1 : ℕ) : ℚ)^2) := by
      apply sum_le_sum
      intro j hj
      have hz := card_multiples_pos X ((2*j+1)^2) (by positivity)
      push_cast at hz ⊢
      simpa [F, div_eq_mul_inv] using hz
    _ = (X:ℚ) * ∑ j ∈ T, (1 : ℚ)/((2*j+1 : ℕ) : ℚ)^2 := by rw [Finset.mul_sum]
    _ ≤ X/(4*(a:ℚ)) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (sum_odd_sq_recip_le ha) (by positivity)

private lemma count_failure_union (X : ℕ) (S : Finset ℕ)
    (hs : ∀ m ∈ S, m < X ∧ m.Coprime 6 ∧
      ∃ p, p.Prime ∧ 11 ≤ p ∧ p*p ∣ m) :
    (S.card : ℚ) ≤ X/60 + 4*(Nat.sqrt X : ℚ) := by
  let T := Ico 5 (Nat.sqrt X + 1)
  let F (j : ℕ) := residues X (fun m => m.Coprime 6 ∧ (2*j+1)^2 ∣ m)
  have hsub : S ⊆ T.biUnion F := by
    intro m hm
    obtain ⟨hmX,hmc,p,hp,hlarge,hd⟩ := hs m hm
    have hmpos : 0 < m := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h, Nat.Coprime] at hmc
    obtain ⟨j,hj,he⟩ := odd_index_bound hmX hmpos hp (by omega) hd
    refine mem_biUnion.mpr ⟨j, mem_Ico.mpr ⟨by omega,(mem_Ico.mp hj).2⟩, ?_⟩
    exact mem_filter.mpr ⟨mem_range.mpr hmX,hmc,by simpa [he,pow_two] using hd⟩
  have hcards : (S.card : ℚ) ≤ ∑ j ∈ T, ((F j).card : ℚ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  have hT : (T.card : ℚ) ≤ Nat.sqrt X := by
    dsimp [T]
    exact_mod_cast (by simp [Nat.card_Ico] : (Ico 5 (Nat.sqrt X + 1)).card ≤ _)
  have hsqr := sum_odd_sq_recip_le (a:=5) (b:=Nat.sqrt X+1) (by decide)
  refine hcards.trans ?_
  calc
    ∑ j ∈ T, ((F j).card : ℚ) ≤
      ∑ j ∈ T, ((X:ℚ)/3*((1 : ℚ)/((2*j+1 : ℕ) : ℚ)^2)+4) := by
        apply sum_le_sum
        intro j hj
        have hz := card_multiples_coprime6 X ((2*j+1)^2) (by positivity)
        rw [show (X:ℚ)/3*(1/((2*j+1 : ℕ):ℚ)^2) =
            X/(3*((2*j+1)^2 : ℕ)) by push_cast; field_simp]
        exact hz
    _ = (X:ℚ)/3*(∑ j ∈ T, (1 : ℚ)/((2*j+1 : ℕ) : ℚ)^2) + 4*T.card := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [sum_const, nsmul_eq_mul]; ring
    _ ≤ X/60 + 4*(Nat.sqrt X : ℚ) := by
      have h := mul_le_mul_of_nonneg_left hsqr (show (0:ℚ) ≤ (X:ℚ)/3 by positivity)
      change (X:ℚ)/3*(∑ j ∈ T, (1 : ℚ)/((2*j+1 : ℕ) : ℚ)^2) ≤ _ at h
      linarith

end A097704

namespace A097704

private lemma unitarySigma_mul {m n : ℕ} (h : m.Coprime n) (hm : m ≠ 0) (hn : n ≠ 0) :
    unitarySigma (m*n) = unitarySigma m * unitarySigma n := by
  unfold unitarySigma
  rw [Nat.primeFactors_mul hm hn, Finset.prod_union h.disjoint_primeFactors]
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    have hnot : p ∉ n.primeFactors :=
      fun hpn => Finset.disjoint_left.mp h.disjoint_primeFactors hp hpn
    have hz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hnot
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply, hz, add_zero]
  · apply Finset.prod_congr rfl
    intro p hp
    have hnot : p ∉ m.primeFactors :=
      fun hpm => Finset.disjoint_left.mp h.disjoint_primeFactors hpm hp
    have hz : m.factorization p = 0 := Finsupp.notMem_support_iff.mp hnot
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply, hz, zero_add]

private lemma sum_pow_ge_endpoints (p e : ℕ) (he : 0 < e) :
    1+p^e ≤ ∑ i ∈ range (e+1), p^i := by
  rw [sum_range_succ]
  have hr : range 1 ⊆ range e := range_mono he
  have hs := sum_le_sum_of_subset_of_nonneg hr
    (fun i hi hni => Nat.zero_le (p^i))
  simp at hs
  omega

private lemma sum_pow_gt_endpoints (p e : ℕ) (hp : 0 < p) (he : 2 ≤ e) :
    1+p^e < ∑ i ∈ range (e+1), p^i := by
  rw [sum_range_succ]
  have hr : range 2 ⊆ range e := range_mono he
  have hs := sum_le_sum_of_subset_of_nonneg hr
    (fun i hi hni => Nat.zero_le (p^i))
  norm_num [sum_range_succ] at hs
  omega

private lemma unitarySigma_eq_sigma_iff (n : ℕ) (hn : n ≠ 0) :
    unitarySigma n = ArithmeticFunction.sigma 1 n ↔ Squarefree n := by
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  simp only [mul_one]
  refine ⟨?_, ?_⟩
  · intro he
    by_contra hs
    rw [Nat.squarefree_iff_factorization_le_one hn] at hs
    push Not at hs
    obtain ⟨p, hp⟩ := hs
    have hmem : p ∈ n.primeFactors := Finsupp.mem_support_iff.mpr (by omega : n.factorization p ≠ 0)
    have hlt : unitarySigma n <
        ∏ q ∈ n.primeFactors, (∑ i ∈ range (n.factorization q+1), q^i) := by
      unfold unitarySigma
      apply prod_lt_prod
      · intro q hq
        positivity
      · intro q hq
        exact sum_pow_ge_endpoints _ _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (show q ∈ (n.factorization).support from hq)))
      · exact ⟨p, hmem, sum_pow_gt_endpoints p _ (Nat.prime_of_mem_primeFactors hmem).pos (by omega)⟩
    exact hlt.ne he
  · intro hs
    unfold unitarySigma
    apply prod_congr rfl
    intro p hp
    have hle := (Nat.squarefree_iff_factorization_le_one hn).mp hs p
    have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (show p ∈ (n.factorization).support from hp))
    have he : n.factorization p = 1 := by omega
    simp [he, sum_range_succ]

theorem inA097704_iff_eligible (k : ℕ) : inA097704 k ↔ eligible (2*k+1) := by
  let m := 2*k+1
  have hm : m ≠ 0 := by dsimp [m]; omega
  have hc : k % 3 ≠ 1 ↔ m.Coprime 6 := by
    rw [coprime_mod (dvd_refl 6)]
    have hmod : m % 6 = 2*(k % 3)+1 := by dsimp [m]; omega
    rw [hmod]
    have hk : k % 3 < 3 := Nat.mod_lt _ (by decide)
    interval_cases h : k % 3 <;> decide
  have htest (hcop : m.Coprime 6) :
      ArithmeticFunction.sigma 1 (216*k+108) ≠ 2 * unitarySigma (216*k+108) ↔
        ¬ Squarefree m := by
    have h108 : (108 : ℕ).Coprime m := by
      have hpow : (6^3 : ℕ).Coprime m := hcop.symm.pow_left 3
      exact hpow.of_dvd_left (by decide : 108 ∣ 6^3)
    have hrew : 216*k+108 = 108*m := by dsimp [m]; omega
    have hs108 : ArithmeticFunction.sigma 1 108 = 280 := by decide +kernel
    have hu108 : unitarySigma 108 = 140 := by decide +kernel
    rw [hrew, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h108,
      unitarySigma_mul h108 (by decide) hm, hs108, hu108, ← mul_assoc]
    norm_num
    rw [← unitarySigma_eq_sigma_iff m hm]
    omega
  change (_ ∧ _) ↔ m.Coprime 6 ∧ ¬ Squarefree m
  exact ⟨fun ⟨h1,h2⟩ => ⟨hc.mp h1,(htest (hc.mp h1)).mp h2⟩,
    fun ⟨h1,h2⟩ => ⟨hc.mpr h1,(htest h1).mpr h2⟩⟩

end A097704

namespace A097704

private lemma odd_and_not_three {m : ℕ} (hm : m.Coprime 6) : Odd m ∧ ¬3 ∣ m := by
  have h2 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp
    ((hm.of_dvd_right (by decide : 2 ∣ 6)).symm)
  have h3 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp
    ((hm.of_dvd_right (by decide : 3 ∣ 6)).symm)
  exact ⟨Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp h2),h3⟩

private lemma good_of_small_square (m : ℕ) (hc : m.Coprime 6) (hs : 25 ∣ m ∨ 49 ∣ m) :
    eligible m ∧ numeratorGood m := by
  have select (p : ℕ) (hp : p.Prime) (hd : p*p ∣ m)
      (hn : (p : ℤ)^2 ∣ (bernoulli (2*m)).num) :
      eligible m ∧ numeratorGood m := by
    have hu : p*p ∣ (bernoulli (2*m)).num.natAbs := by
      apply Int.natCast_dvd_natCast.mp
      rw [Nat.cast_mul]
      exact Int.dvd_natAbs.mpr (by simpa [pow_two] using hn)
    exact ⟨⟨hc,fun h => (Nat.squarefree_iff_prime_squarefree.mp h p hp) hd⟩,
      fun h => (Nat.squarefree_iff_prime_squarefree.mp h p hp) (Nat.dvd_gcd hd hu)⟩
  obtain ⟨ho,h3⟩ := odd_and_not_three hc
  rcases hs with h | h
  · exact select 5 (by decide) h (five_sq_dvd_bernoulli_num m ho h)
  · exact select 7 (by decide) h (seven_sq_dvd_bernoulli_num m h3 h)

private lemma large_square_of_bad (X m : ℕ) (hm : m ∈ badBelow X) :
    m < X ∧ m.Coprime 6 ∧ ∃ p, p.Prime ∧ 11 ≤ p ∧ p*p ∣ m := by
  classical
  obtain ⟨hr,he,hb⟩ := mem_filter.mp hm
  obtain ⟨hc,hs⟩ := he
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p,hp,hd⟩ := hs
  refine ⟨mem_range.mp hr,hc,p,hp,?_ ,hd⟩
  by_contra! h
  have hpm : p ∣ m := (dvd_mul_right p p).trans hd
  have hp2 := hp.two_le
  interval_cases p
  all_goals first
    | (exfalso; exact (Nat.Prime.coprime_iff_not_dvd hp).mp
         ((hc.of_dvd_right (by decide : _ ∣ 6)).symm) hpm)
    | (exfalso; exact hb (good_of_small_square m hc (Or.inl hd)).2)
    | (exfalso; exact hb (good_of_small_square m hc (Or.inr hd)).2)
    | exact (by decide : ¬ Nat.Prime _ ) hp

private lemma good_lower (X : ℕ) : (goodBelow X).card ≥ (X/7350)*146 := by
  classical
  have hper (m : ℕ) : (m.Coprime 6 ∧ (25 ∣ m ∨ 49 ∣ m)) ↔
      (m%7350).Coprime 6 ∧ (25 ∣ m%7350 ∨ 49 ∣ m%7350) := by
    rw [coprime_mod (by decide : 6 ∣ 7350), Nat.dvd_mod_iff (by decide : 25 ∣ 7350),
      Nat.dvd_mod_iff (by decide : 49 ∣ 7350)]
  have hl := count_lower (L:=7350) (X:=X) (by decide)
    (fun m => m.Coprime 6 ∧ (25 ∣ m ∨ 49 ∣ m)) hper
  rw [good_residue_count] at hl
  refine hl.trans (card_le_card fun m hm => ?_)
  have hm' := mem_filter.mp hm
  exact mem_filter.mpr ⟨hm'.1, good_of_small_square _ hm'.2.1 hm'.2.2⟩

/-- “Most” interpreted as eventual strict majority of the terms below a height cutoff. -/
theorem strictMajority : ∀ X : ℕ, 100000000 ≤ X →
    (badBelow X).card < (goodBelow X).card := by
  intro X hX
  have hl : (((X/7350 : ℕ) : ℚ) * 146) ≤ (goodBelow X).card := by exact_mod_cast good_lower X
  have hu := count_failure_union X (badBelow X) (large_square_of_bad X)
  have hr : (X:ℚ) < 7350 * (((X/7350 : ℕ) : ℚ) + 1) := by
    exact_mod_cast (by omega : X < 7350 * (X/7350 + 1))
  have hs0 : (10000:ℕ) ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by omega)
  have hs1 : Nat.sqrt X * Nat.sqrt X ≤ X := Nat.sqrt_le X
  have hs0' : (10000:ℚ) ≤ (Nat.sqrt X : ℚ) := by exact_mod_cast hs0
  have hs1' : (Nat.sqrt X : ℚ) * (Nat.sqrt X : ℚ) ≤ X := by exact_mod_cast hs1
  have hs2 : (Nat.sqrt X : ℚ) * 10000 ≤ X := by
    exact (mul_le_mul_of_nonneg_left hs0' (by positivity)).trans hs1'
  have hX' : (100000000:ℚ) ≤ X := by exact_mod_cast hX
  exact_mod_cast (by linarith only [hl,hu,hr,hs2,hX'] : ((badBelow X).card : ℚ) < ((goodBelow X).card : ℚ))

private lemma odd_prime_coprime330_threshold (p : ℕ) (hp : p.Prime) (hc : p.Coprime 330) :
    7 ≤ p := by
  by_contra! h
  have := hp.two_le
  interval_cases p <;> first | exact (by decide : ¬ (Nat.Prime _) ) hp
                             | exact (by decide : ¬ Nat.Coprime _ 330) hc

private lemma only_eleven_repeats {u p : ℕ} (hu : u.Coprime 330) (hs : Squarefree u)
    (hp : p.Prime) (hd : p*p ∣ 605*u) : p = 11 := by
  by_cases he : p ∣ (605:ℕ)
  · have hu' : ¬ p ∣ u := fun h =>
      (Nat.Prime.coprime_iff_not_dvd hp).mp
        ((hu.of_dvd_right (show p ∣ 330 by
          have h' : p ∣ 5 * (11^2) := he
          rcases hp.dvd_mul.mp h' with h5 | h11
          · exact h5.trans (by decide : 5 ∣ 330)
          · exact (hp.dvd_of_dvd_pow h11).trans (by decide : 11 ∣ 330))).symm)
        h
    have hc : (p*p).Coprime u :=
      (Nat.Prime.coprime_iff_not_dvd hp).mpr hu' |>.mul_left
        ((Nat.Prime.coprime_iff_not_dvd hp).mpr hu')
    have hd' : p*p ∣ (605:ℕ) := hc.dvd_of_dvd_mul_right hd
    have hle := Nat.le_of_dvd (by decide : 0 < (605:ℕ)) hd'
    have hsmall : p ≤ 24 := by nlinarith
    have := hp.two_le
    interval_cases p <;> first | rfl | exact False.elim ((by decide : ¬ (_ * _ ∣ (605:ℕ))) hd')
  · have hc : (p*p).Coprime 605 :=
      (Nat.Prime.coprime_iff_not_dvd hp).mpr he |>.mul_left
        ((Nat.Prime.coprime_iff_not_dvd hp).mpr he)
    exact False.elim ((Nat.squarefree_iff_prime_squarefree.mp hs p hp)
      (hc.dvd_of_dvd_mul_left hd))

private lemma exception_of_seed (u : ℕ) (hc : u.Coprime 330) (hs : Squarefree u) :
    eligible (605*u) ∧ ¬ numeratorGood (605*u) := by
  let m := 605*u
  have hc6 : m.Coprime 6 := (by decide : Nat.Coprime 605 6).mul_left
      (hc.of_dvd_right (by decide : 6 ∣ 330))
  have he : 11*11 ∣ m := ⟨5*u, by dsimp [m]; ring⟩
  have hm : 0 < m := by
    have hu : 0 < u := Nat.pos_of_ne_zero hs.ne_zero
    positivity
  refine ⟨⟨hc6, fun h => (Nat.squarefree_iff_prime_squarefree.mp h 11 (by decide)) he⟩, ?_⟩
  simp only [numeratorGood, not_not, Nat.squarefree_iff_prime_squarefree]
  intro p hp hd
  have hp11 := only_eleven_repeats hc hs hp (hd.trans (Nat.gcd_dvd_left _ _))
  subst p
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hde : 11 ∣ (bernoulli (2*m)).den := prime_dvd_bernoulli_den 11 m
    ⟨121*u, by dsimp [m]; ring⟩ hm
  have hnu : 11 ∣ (bernoulli (2*m)).num.natAbs :=
    (dvd_mul_right _ _).trans (hd.trans (Nat.gcd_dvd_right _ _))
  exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 11) hnu hde (bernoulli (2*m)).reduced

open scoped Classical in
private lemma exception_lower (X : ℕ) (hX : X ≥ 1210000) :
    X ≤ 10000 * (badBelow X).card := by
  classical
  let U := X/605
  let C := residues U (fun u => u.Coprime 330)
  let S := C.filter Squarefree
  let T := C.filter (fun u => ¬ Squarefree u)
  have hsum : S.card + T.card = C.card := card_filter_add_card_filter_not Squarefree
  have hC : (U/330)*80 ≤ C.card := by
    have h := count_lower (L:=330) (X:=U) (by decide) (fun u => u.Coprime 330)
      (coprime_mod (dvd_refl 330))
    simpa [C,coprime330_residue_count] using h
  have hsub : T ⊆ residues U (fun u => 0 < u ∧ ∃ p, p.Prime ∧ 7 ≤ p ∧ p*p ∣ u) := by
    intro u hu
    obtain ⟨huc,hs⟩ := mem_filter.mp hu
    obtain ⟨hur,hcop⟩ := mem_filter.mp huc
    have hpos : 0 < u := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h, Nat.Coprime] at hcop
    rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨p,hp,hd⟩ := hs
    have hpc : p.Coprime 330 := hcop.of_dvd_left ((dvd_mul_right p p).trans hd)
    exact mem_filter.mpr ⟨hur,hpos,p,hp,odd_prime_coprime330_threshold p hp hpc,hd⟩
  have ht' : (T.card : ℚ) ≤
      ((residues U (fun u => 0 < u ∧ ∃ p, p.Prime ∧ 7 ≤ p ∧ p*p ∣ u)).card : ℚ) := by
    exact_mod_cast card_le_card hsub
  have hT : (T.card : ℚ) ≤ U/12 := by
    have h := count_bad_squares U 3 (by decide)
    norm_num at h
    exact ht'.trans h
  have hbad : S.card ≤ (badBelow X).card := by
    refine card_le_card_of_injOn (605*·) ?_ ?_
    · intro u hu
      obtain ⟨huc,hs⟩ := mem_filter.mp hu
      obtain ⟨hur,hcop⟩ := mem_filter.mp huc
      have huX : 605*u < X := by
        calc
          605*u < 605*U := Nat.mul_lt_mul_of_pos_left (mem_range.mp hur) (by decide)
          _ ≤ X := Nat.mul_div_le X 605
      exact mem_filter.mpr ⟨mem_range.mpr huX, exception_of_seed u hcop hs⟩
    · intro a ha b hb h
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 605) h
  have hU : 2000 ≤ U := by dsimp [U]; omega
  have hUr : (U:ℚ) < 330*(((U/330 : ℕ) : ℚ)+1) := by
    exact_mod_cast (by omega : U < 330*(U/330+1))
  have hXr : (X:ℚ) < 605*((U:ℚ)+1) := by
    exact_mod_cast (by dsimp [U]; omega : X < 605*(U+1))
  have hC' : (((U/330 : ℕ) : ℚ)*80) ≤ C.card := by exact_mod_cast hC
  have hsum' : (S.card:ℚ) + T.card = C.card := by exact_mod_cast hsum
  have hbad' : (S.card:ℚ) ≤ (badBelow X).card := by exact_mod_cast hbad
  have hU' : (2000:ℚ) ≤ U := by exact_mod_cast hU
  exact_mod_cast (by linarith only [hUr,hXr,hC',hT,hsum',hbad',hU'] :
    (X:ℚ) ≤ 10000*((badBelow X).card : ℚ))

private def doublePlusOne : ℕ ↪ ℕ :=
  ⟨fun k => 2*k+1, fun a b h => by dsimp at h; omega⟩

private lemma sourceBelow_map (good : Bool) (K : ℕ) :
    (sourceBelow good K).map doublePlusOne =
      if good then goodBelow (2*K) else badBelow (2*K) := by
  classical
  cases good <;>
    ext m <;>
    simp only [Bool.false_eq_true, ↓reduceIte, sourceBelow, mem_map, mem_filter, mem_range,
      doublePlusOne, inA097704_iff_eligible, goodBelow, badBelow]
  all_goals
    constructor
    · rintro ⟨k,⟨hk,he,hn⟩,hEq⟩
      change 2*k+1 = m at hEq
      subst m
      exact ⟨by omega,he,hn⟩
    · rintro ⟨hm,he,hn⟩
      obtain ⟨k,hk⟩ := (odd_and_not_three he.1).1
      exact ⟨k,⟨by omega,hk ▸ he,hk ▸ hn⟩,by change 2*k+1=m; omega⟩

/-- For all sufficiently large cutoffs, a strict majority of the A097704 terms
below the cutoff have nonsquarefree gcd. The exceptions have positive lower
density even among all integers, which also excludes relative density one. -/
theorem quantitativeMost :
    (∀ K : ℕ, 50000000 ≤ K → (sourceBelow false K).card < (sourceBelow true K).card) ∧
    (∀ K : ℕ, 605000 ≤ K → K ≤ 5000 * (sourceBelow false K).card) := by
  have hfalse (K : ℕ) : (sourceBelow false K).card = (badBelow (2*K)).card := by
    simpa using congrArg Finset.card (sourceBelow_map false K)
  have htrue (K : ℕ) : (sourceBelow true K).card = (goodBelow (2*K)).card := by
    simpa using congrArg Finset.card (sourceBelow_map true K)
  constructor
  · intro K hK
    rw [hfalse,htrue]
    exact strictMajority (2*K) (by omega)
  · intro K hK
    rw [hfalse]
    have h := exception_lower (2*K) (by omega)
    omega

end A097704

theorem OMA.solution : type_of% @OMA.S_oeis_a097704.main :=
  A097704.quantitativeMost
