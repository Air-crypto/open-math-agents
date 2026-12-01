import OMAStatements.S_oeis_a363657
import Mathlib

namespace DivisorProductComparison

private theorem powerCompare {a b s t : ℕ} (hb : 0 < b) (ha : 2 ^ 16 ≤ a)
    (hab : a < 2 * b) (hs : 0 < s) (hst : 16 * s ≤ 15 * t) : a ^ s < b ^ t := by
  have h₁ : a ^ 16 < 2 ^ 16 * b ^ 16 := by
    rw [← mul_pow]
    exact Nat.pow_lt_pow_left hab (by decide)
  have h₂ : 2 ^ 16 * a ^ 15 ≤ a ^ 16 := by
    rw [show a ^ 16 = a * a ^ 15 by rw [← pow_succ']]
    exact Nat.mul_le_mul_right _ ha
  have h₃ : a ^ 15 < b ^ 16 := by
    exact Nat.lt_of_mul_lt_mul_left (h₂.trans_lt h₁)
  have h₄ : (a ^ s) ^ 15 < (b ^ t) ^ 15 := by
    have hh : (a ^ 15) ^ s < (b ^ 16) ^ s := Nat.pow_lt_pow_left h₃ (by omega)
    simp only [← pow_mul] at hh ⊢
    have ht : b ^ (16 * s) ≤ b ^ (15 * t) := Nat.pow_le_pow_right hb hst
    simpa only [Nat.mul_comm s 15, Nat.mul_comm t 15] using hh.trans_le ht
  by_contra! hh
  exact h₄.not_ge (Nat.pow_le_pow_left hh 15)

open Finset

private theorem cardDivisorsPrimePow {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p ^ a).divisors.card = a + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

private theorem cardDivisorsTwoPrimePow {p u a b : ℕ} (hp : p.Prime) (hp' : p ≠ 2)
    (h₂ : ¬ 2 ∣ u) (hu : ¬ p ∣ u) :
    (2 ^ a * p ^ b * u ^ 2).divisors.card =
      (a + 1) * (b + 1) * (u ^ 2).divisors.card := by
  have h2p : Nat.Coprime 2 p := by
    rw [Nat.prime_two.coprime_iff_not_dvd]
    intro hd
    exact hp' ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm
  have h2u : Nat.Coprime 2 u := Nat.prime_two.coprime_iff_not_dvd.mpr h₂
  have hpu : Nat.Coprime p u := hp.coprime_iff_not_dvd.mpr hu
  rw [((h2u.pow_left a).mul_left (hpu.pow_left b) |>.pow_right 2).card_divisors_mul,
    ((h2p.pow_left a).pow_right b).card_divisors_mul,
    cardDivisorsPrimePow Nat.prime_two, cardDivisorsPrimePow hp]

private theorem cardDivisorsThreePrimePow {p q u a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp' : p ≠ 2) (hq' : q ≠ 2) (hpq : p ≠ q)
    (h₂ : ¬ 2 ∣ u) (hu : ¬ p ∣ u) (hqu : ¬ q ∣ u) :
    (2 ^ a * p ^ b * u ^ 2 * q).divisors.card =
      (a + 1) * (b + 1) * (u ^ 2).divisors.card * 2 := by
  have hqcp : Nat.Coprime q p := hq.coprime_iff_not_dvd.mpr fun hd =>
    hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd).symm
  have hqc2 : Nat.Coprime q 2 := hq.coprime_iff_not_dvd.mpr fun hd =>
    hq' ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
  have hqcu : Nat.Coprime q u := hq.coprime_iff_not_dvd.mpr hqu
  have hqcop : Nat.Coprime q (2 ^ a * p ^ b * u ^ 2) :=
    ((hqc2.pow_right a).mul_right (hqcp.pow_right b)).mul_right (hqcu.pow_right 2)
  rw [hqcop.symm.card_divisors_mul, cardDivisorsTwoPrimePow hp hp' h₂ hu,
    ← pow_one q, cardDivisorsPrimePow hq]

private theorem oddDivisorsSquare {n : ℕ} (hn : n ≠ 0) (hodd : Odd n.divisors.card) :
    ∃ r : ℕ, n = r ^ 2 := by
  have heven (p : ℕ) (hp : p ∈ n.primeFactors) : Even (n.factorization p) := by
    by_contra h
    have hh : Odd (n.factorization p) := Nat.not_even_iff_odd.mp h
    have hd : 2 ∣ n.factorization p + 1 := even_iff_two_dvd.mp hh.add_one
    have hd' := hd.trans (Finset.dvd_prod_of_mem (fun q => n.factorization q + 1) hp)
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr
      (by simpa only [Nat.card_divisors hn] using hd'))
  refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
  rw [← Finset.prod_pow]
  calc
    n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      rw [← Nat.prod_factorization_eq_prod_primeFactors]
      exact (Nat.prod_factorization_pow_eq_self hn).symm
    _ = _ := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [← pow_mul, show n.factorization p / 2 * 2 = n.factorization p by
        obtain ⟨a, ha⟩ := heven p hp
        omega]

/-- Move one odd prime factor to a power of two between half that prime and the prime. -/
private theorem moveToTwo {n p a b u : ℕ} (hn : 0 < n) (hp : p.Prime) (hp' : p ≠ 2)
    (h₂ : ¬ 2 ∣ u) (hu : ¬ p ∣ u) (h : n = 2 ^ a * p ^ (b + 1) * u ^ 2)
    (hk : 16 * (a + 1) * (b + 2) ≤ 15 * (a + Nat.log 2 p + 1) * (b + 1)) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ n < 2 * m ∧
      16 * n.divisors.card ≤ 15 * m.divisors.card := by
  let k := Nat.log 2 p
  have hk₁ : 1 ≤ k := Nat.le_log_of_pow_le (by decide) (by simpa using hp.two_le)
  have hk₂ : 2 ^ k < p := by
    refine lt_of_le_of_ne (Nat.pow_log_le_self 2 hp.ne_zero) ?_
    intro he
    have hdiv : 2 ∣ p := he ▸ dvd_pow_self 2 (by omega : k ≠ 0)
    exact hp' ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hdiv).symm
  have hk₃ : p < 2 * 2 ^ k := by
    rw [← pow_succ']
    exact Nat.lt_pow_succ_log_self (by decide) p
  let m := 2 ^ (a + k) * p ^ b * u ^ 2
  have hpm : p * m = 2 ^ k * n := by
    dsimp [m]
    rw [h]
    simp only [pow_add, pow_one]
    ac_rfl
  have hm : 0 < m := by
    have hu₁ : 0 < u := Nat.pos_of_ne_zero (fun hut => h₂ (hut ▸ dvd_zero 2))
    have := hp.pos
    dsimp [m]
    positivity
  refine ⟨m, hm, ?_, ?_, ?_⟩
  · exact Nat.lt_of_mul_lt_mul_left (hpm ▸ Nat.mul_lt_mul_of_pos_right hk₂ hn)
  · have ht := Nat.mul_lt_mul_of_pos_right hk₃ hn
    rw [mul_assoc, ← hpm, ← mul_left_comm] at ht
    exact Nat.lt_of_mul_lt_mul_left ht
  · rw [show m.divisors.card = (a + k + 1) * (b + 1) * (u ^ 2).divisors.card from
      cardDivisorsTwoPrimePow hp hp' h₂ hu]
    rw [h, cardDivisorsTwoPrimePow hp hp' h₂ hu]
    simpa only [Nat.add_assoc, ← mul_assoc] using
      Nat.mul_le_mul_right (u ^ 2).divisors.card hk

/-- Trade one factor of two and one factor of an odd prime for a new prime. -/
private theorem moveToPrime {n p q a b u : ℕ} (hn : 0 < n)
    (hp : p.Prime) (hq : q.Prime) (hp' : p ≠ 2)
    (hpq : p < q) (hq₂ : q < 2 * p) (hu₂ : ¬ 2 ∣ u) (hu : ¬ p ∣ u) (hqu : ¬ q ∣ u)
    (h : n = 2 ^ (a + 1) * p ^ (b + 1) * u ^ 2)
    (ha : 16 * (a + 2) * (b + 2) ≤ 30 * (a + 1) * (b + 1)) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ n < 2 * m ∧
      16 * n.divisors.card ≤ 15 * m.divisors.card := by
  let m := 2 ^ a * p ^ b * u ^ 2 * q
  have hpm : (2 * p) * m = q * n := by
    dsimp [m]
    rw [h]
    simp only [pow_add, pow_one]
    ac_rfl
  have hm : 0 < m := by
    have hu₁ : 0 < u := Nat.pos_of_ne_zero (fun hut => hu₂ (hut ▸ dvd_zero 2))
    have := hp.pos
    have := hq.pos
    dsimp [m]
    positivity
  refine ⟨m, hm, ?_, ?_, ?_⟩
  · exact Nat.lt_of_mul_lt_mul_left (hpm ▸ Nat.mul_lt_mul_of_pos_right hq₂ hn)
  · have ht := Nat.mul_lt_mul_of_pos_right hpq hn
    rw [← hpm, mul_assoc, mul_left_comm 2] at ht
    exact Nat.lt_of_mul_lt_mul_left ht
  · have hq' : q ≠ 2 := by have := hp.two_le; omega
    rw [show m.divisors.card = (a + 1) * (b + 1) * (u ^ 2).divisors.card * 2 from
      cardDivisorsThreePrimePow hp hq hp' hq' hpq.ne hu₂ hu hqu]
    rw [h, cardDivisorsTwoPrimePow hp hp' hu₂ hu]
    calc
      _ = (16 * (a + 2) * (b + 2)) * (u ^ 2).divisors.card := by ring
      _ ≤ (30 * (a + 1) * (b + 1)) * (u ^ 2).divisors.card := Nat.mul_le_mul_right _ ha
      _ = _ := by ring

private theorem tradeEstimate {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : 3 ≤ a ∨ 3 ≤ b) :
    16 * (a + 2) * (b + 2) ≤ 30 * (a + 1) * (b + 1) := by
  wlog h' : 3 ≤ a generalizing a b
  · have hb' : 3 ≤ b := h.resolve_left h'
    simpa only [mul_right_comm] using this hb ha (Or.inl hb') hb'
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le h'
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hb
  nlinarith only [Nat.zero_le x, Nat.zero_le y, Nat.zero_le (x * y)]

private theorem pureTwoComparison {n e : ℕ} (hlarge : 65536 ≤ n) (h : n = 2 ^ (2 * e)) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ n < 2 * m ∧
      16 * n.divisors.card ≤ 15 * m.divisors.card := by
  have he : 2 ≤ e := by
    by_contra! he
    interval_cases e <;> norm_num [h] at hlarge
  obtain ⟨a, ha⟩ : ∃ a : ℕ, 2 * e = a + 2 := ⟨2 * e - 2, by omega⟩
  have h' : n = 2 ^ a * 4 := by rw [h, ha, pow_add]; rfl
  have hp : 0 < 2 ^ a := by positivity
  refine ⟨2 ^ a * 3, by positivity, ?_, ?_, ?_⟩
  · rw [h']
    exact Nat.mul_lt_mul_of_pos_left (by decide) hp
  · rw [h']
    nlinarith only [hp]
  · have hc : Nat.Coprime (2 ^ a) 3 :=
      ((by decide : Nat.Coprime 2 3).pow_left a)
    rw [hc.card_divisors_mul, cardDivisorsPrimePow Nat.prime_two,
      h, cardDivisorsPrimePow Nat.prime_two]
    have h3 : (3 : ℕ).divisors.card = 2 := by decide
    rw [h3]
    omega

private theorem squareComparison {n r : ℕ} (hn : 65536 ≤ n) (hnr : n = r ^ 2) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ n < 2 * m ∧
      16 * n.divisors.card ≤ 15 * m.divisors.card := by
  have hr : r ≠ 0 := by rintro rfl; norm_num at hnr; omega
  have hn₀ : 0 < n := by omega
  obtain ⟨e, s, hs, hrs⟩ := Nat.exists_eq_pow_mul_and_not_dvd hr 2 (by decide)
  have hns : n = 2 ^ (2 * e) * s ^ 2 := by
    rw [hnr, hrs, mul_pow, ← pow_mul, mul_comm e]
  by_cases hs₁ : s = 1
  · exact pureTwoComparison hn (by simpa [hs₁] using hns)
  have hs₀ : s ≠ 0 := by rintro rfl; exact hs (dvd_zero 2)
  have hs₂ : s.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  let p := s.primeFactors.max' hs₂
  have hp_mem : p ∈ s.primeFactors := s.primeFactors.max'_mem hs₂
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hps : p ∣ s := Nat.dvd_of_mem_primeFactors hp_mem
  have hp' : p ≠ 2 := fun h => hs (h ▸ hps)
  have h₃p : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨d, u, hu, hsu⟩ := Nat.exists_eq_pow_mul_and_not_dvd hs₀ p hp.ne_one
  have hd : 1 ≤ d := by
    by_contra! hd
    have : d = 0 := by omega
    exact hu (by simpa [hsu, this] using hps)
  have hu₂ : ¬ 2 ∣ u := fun h => hs (hsu ▸ (dvd_mul_of_dvd_right h (p ^ d)))
  have hu_max (q : ℕ) (hq : q.Prime) (hqu : q ∣ u) : q ≤ p := by
    have hqs : q ∣ s := hsu ▸ (dvd_mul_of_dvd_right hqu (p ^ d))
    exact s.primeFactors.le_max' _ (Nat.mem_primeFactors.mpr ⟨hq, hqs, hs₀⟩)
  have huu : p = 3 → u = 1 := by
    intro hp₃
    by_contra hu₁
    have hu₀ : u ≠ 0 := by rintro rfl; exact hu₂ (dvd_zero 2)
    have hmin := Nat.minFac_prime hu₁
    have hdiv := Nat.minFac_dvd u
    have hle := hu_max u.minFac hmin hdiv
    have hge := hmin.two_le
    have heq : u.minFac = 2 ∨ u.minFac = p := by omega
    exact heq.elim (fun he => hu₂ (he ▸ hdiv)) (fun he => hu (he ▸ hdiv))
  have hnu : n = 2 ^ (2 * e) * p ^ (2 * d) * u ^ 2 := by
    rw [hns, hsu, mul_pow, ← pow_mul, mul_comm d, ← mul_assoc]
  let b := 2 * d - 1
  have hb : 1 ≤ b := by omega
  have hb_eq : 2 * d = b + 1 := by omega
  by_cases he₀ : e = 0
  · have hk : 1 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by decide) (by simpa using hp.two_le)
    apply moveToTwo (a := 0) (b := b) hn₀ hp hp' hu₂ hu
      (by simpa [he₀, hb_eq] using hnu)
    have ht : 30 * (b + 1) ≤
        15 * (0 + Nat.log 2 p + 1) * (b + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    exact (by omega : 16 * (0 + 1) * (b + 2) ≤ 30 * (b + 1)).trans ht
  let a := 2 * e - 1
  have ha₁ : 1 ≤ a := by omega
  have ha_eq : 2 * e = a + 1 := by omega

  by_cases hab : 3 ≤ a ∨ 3 ≤ b
  · obtain ⟨q, hq, hpq, hq₂⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
    have hq₂' : q < 2 * p := by
      refine lt_of_le_of_ne hq₂ ?_
      intro h
      have hdiv : 2 ∣ q := h ▸ dvd_mul_right 2 p
      have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hdiv
      omega
    exact moveToPrime hn₀ hp hq hp' hpq hq₂' hu₂ hu
      (fun hd => hpq.not_ge (hu_max q hq hd)) (by simpa only [ha_eq, hb_eq] using hnu)
      (tradeEstimate ha₁ hb hab)
  have he₁ : e = 1 := by omega
  have hd₁ : d = 1 := by omega
  have hp₅ : 5 ≤ p := by
    by_contra! hp₅
    have hne : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
    have hp₃ : p = 3 := by omega
    rw [hnu, he₁, hd₁, hp₃, huu hp₃] at hn
    norm_num at hn
  apply moveToTwo (a := 2) (b := b) hn₀ hp hp' hu₂ hu
    (by simpa [he₁, hb_eq] using hnu)
  have hk : 2 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by decide) (by omega)
  have ht : 75 * (b + 1) ≤
      15 * (2 + Nat.log 2 p + 1) * (b + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  exact (by omega : 16 * (2 + 1) * (b + 2) ≤ 75 * (b + 1)).trans ht

-- Each divisor count is checked from its explicit prime factorization.
private theorem prime2 : Nat.Prime 2 := by norm_num
private theorem prime3 : Nat.Prime 3 := by norm_num
private theorem prime5 : Nat.Prime 5 := by norm_num
private theorem prime7 : Nat.Prime 7 := by norm_num
private theorem prime11 : Nat.Prime 11 := by norm_num
private theorem prime13 : Nat.Prime 13 := by norm_num
private theorem prime17 : Nat.Prime 17 := by norm_num
private theorem prime19 : Nat.Prime 19 := by norm_num
private theorem prime23 : Nat.Prime 23 := by norm_num
private theorem prime29 : Nat.Prime 29 := by norm_num
private theorem prime31 : Nat.Prime 31 := by norm_num
private theorem prime37 : Nat.Prime 37 := by norm_num
private theorem prime41 : Nat.Prime 41 := by norm_num
private theorem prime43 : Nat.Prime 43 := by norm_num
private theorem prime47 : Nat.Prime 47 := by norm_num
private theorem prime53 : Nat.Prime 53 := by norm_num
private theorem prime59 : Nat.Prime 59 := by norm_num
private theorem prime61 : Nat.Prime 61 := by norm_num
private theorem prime67 : Nat.Prime 67 := by norm_num
private theorem prime71 : Nat.Prime 71 := by norm_num
private theorem prime73 : Nat.Prime 73 := by norm_num
private theorem prime79 : Nat.Prime 79 := by norm_num
private theorem prime83 : Nat.Prime 83 := by norm_num
private theorem prime89 : Nat.Prime 89 := by norm_num
private theorem prime97 : Nat.Prime 97 := by norm_num
private theorem prime101 : Nat.Prime 101 := by norm_num
private theorem prime103 : Nat.Prime 103 := by norm_num
private theorem prime107 : Nat.Prime 107 := by norm_num
private theorem prime109 : Nat.Prime 109 := by norm_num
private theorem prime113 : Nat.Prime 113 := by norm_num
private theorem prime127 : Nat.Prime 127 := by norm_num
private theorem prime131 : Nat.Prime 131 := by norm_num
private theorem prime137 : Nat.Prime 137 := by norm_num
private theorem prime139 : Nat.Prime 139 := by norm_num
private theorem prime149 : Nat.Prime 149 := by norm_num
private theorem prime151 : Nat.Prime 151 := by norm_num
private theorem prime157 : Nat.Prime 157 := by norm_num
private theorem prime163 : Nat.Prime 163 := by norm_num
private theorem prime167 : Nat.Prime 167 := by norm_num
private theorem prime173 : Nat.Prime 173 := by norm_num
private theorem prime179 : Nat.Prime 179 := by norm_num
private theorem prime181 : Nat.Prime 181 := by norm_num
private theorem prime191 : Nat.Prime 191 := by norm_num
private theorem prime193 : Nat.Prime 193 := by norm_num
private theorem prime197 : Nat.Prime 197 := by norm_num
private theorem prime199 : Nat.Prime 199 := by norm_num
private theorem prime211 : Nat.Prime 211 := by norm_num
private theorem prime223 : Nat.Prime 223 := by norm_num
private theorem prime227 : Nat.Prime 227 := by norm_num
private theorem prime229 : Nat.Prime 229 := by norm_num
private theorem prime233 : Nat.Prime 233 := by norm_num
private theorem prime239 : Nat.Prime 239 := by norm_num
private theorem prime241 : Nat.Prime 241 := by norm_num
private theorem prime251 : Nat.Prime 251 := by norm_num

private theorem count8 : (8 : ℕ).divisors.card = 4 := by
  change (2 ^ 3 : ℕ).divisors.card = 4
  exact cardDivisorsPrimePow prime2 3

private theorem count12 : (12 : ℕ).divisors.card = 6 := by
  change (2 ^ 2 * (3 ^ 1) : ℕ).divisors.card = 6
  exact (((by decide : Nat.Coprime (2 ^ 2) (3 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) (cardDivisorsPrimePow prime3 1)))

private theorem count24 : (24 : ℕ).divisors.card = 8 := by
  change (2 ^ 3 * (3 ^ 1) : ℕ).divisors.card = 8
  exact (((by decide : Nat.Coprime (2 ^ 3) (3 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 3) (cardDivisorsPrimePow prime3 1)))

private theorem count48 : (48 : ℕ).divisors.card = 10 := by
  change (2 ^ 4 * (3 ^ 1) : ℕ).divisors.card = 10
  exact (((by decide : Nat.Coprime (2 ^ 4) (3 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 4) (cardDivisorsPrimePow prime3 1)))

private theorem count60 : (60 : ℕ).divisors.card = 12 := by
  change (2 ^ 2 * (3 ^ 1 * (5 ^ 1)) : ℕ).divisors.card = 12
  exact (((by decide : Nat.Coprime (2 ^ 2) (3 ^ 1 * (5 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) ((((by decide : Nat.Coprime (3 ^ 1) (5 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 1) (cardDivisorsPrimePow prime5 1))))))

private theorem count72 : (72 : ℕ).divisors.card = 12 := by
  change (2 ^ 3 * (3 ^ 2) : ℕ).divisors.card = 12
  exact (((by decide : Nat.Coprime (2 ^ 3) (3 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 3) (cardDivisorsPrimePow prime3 2)))

private theorem count96 : (96 : ℕ).divisors.card = 12 := by
  change (2 ^ 5 * (3 ^ 1) : ℕ).divisors.card = 12
  exact (((by decide : Nat.Coprime (2 ^ 5) (3 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 5) (cardDivisorsPrimePow prime3 1)))

private theorem count120 : (120 : ℕ).divisors.card = 16 := by
  change (2 ^ 3 * (3 ^ 1 * (5 ^ 1)) : ℕ).divisors.card = 16
  exact (((by decide : Nat.Coprime (2 ^ 3) (3 ^ 1 * (5 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 3) ((((by decide : Nat.Coprime (3 ^ 1) (5 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 1) (cardDivisorsPrimePow prime5 1))))))

private theorem count168 : (168 : ℕ).divisors.card = 16 := by
  change (2 ^ 3 * (3 ^ 1 * (7 ^ 1)) : ℕ).divisors.card = 16
  exact (((by decide : Nat.Coprime (2 ^ 3) (3 ^ 1 * (7 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 3) ((((by decide : Nat.Coprime (3 ^ 1) (7 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 1) (cardDivisorsPrimePow prime7 1))))))

private theorem count180 : (180 : ℕ).divisors.card = 18 := by
  change (2 ^ 2 * (3 ^ 2 * (5 ^ 1)) : ℕ).divisors.card = 18
  exact (((by decide : Nat.Coprime (2 ^ 2) (3 ^ 2 * (5 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) ((((by decide : Nat.Coprime (3 ^ 2) (5 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime5 1))))))

private theorem count240 : (240 : ℕ).divisors.card = 20 := by
  change (2 ^ 4 * (3 ^ 1 * (5 ^ 1)) : ℕ).divisors.card = 20
  exact (((by decide : Nat.Coprime (2 ^ 4) (3 ^ 1 * (5 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 4) ((((by decide : Nat.Coprime (3 ^ 1) (5 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 1) (cardDivisorsPrimePow prime5 1))))))

private theorem count360 : (360 : ℕ).divisors.card = 24 := by
  change (2 ^ 3 * (3 ^ 2 * (5 ^ 1)) : ℕ).divisors.card = 24
  exact (((by decide : Nat.Coprime (2 ^ 3) (3 ^ 2 * (5 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 3) ((((by decide : Nat.Coprime (3 ^ 2) (5 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime5 1))))))

private theorem count420 : (420 : ℕ).divisors.card = 24 := by
  change (2 ^ 2 * (3 ^ 1 * (5 ^ 1 * (7 ^ 1))) : ℕ).divisors.card = 24
  exact (((by decide : Nat.Coprime (2 ^ 2) (3 ^ 1 * (5 ^ 1 * (7 ^ 1)))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) ((((by decide : Nat.Coprime (3 ^ 1) (5 ^ 1 * (7 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 1) ((((by decide : Nat.Coprime (5 ^ 1) (7 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 1) (cardDivisorsPrimePow prime7 1)))))))))

private theorem count480 : (480 : ℕ).divisors.card = 24 := by
  change (2 ^ 5 * (3 ^ 1 * (5 ^ 1)) : ℕ).divisors.card = 24
  exact (((by decide : Nat.Coprime (2 ^ 5) (3 ^ 1 * (5 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 5) ((((by decide : Nat.Coprime (3 ^ 1) (5 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 1) (cardDivisorsPrimePow prime5 1))))))

private theorem count504 : (504 : ℕ).divisors.card = 24 := by
  change (2 ^ 3 * (3 ^ 2 * (7 ^ 1)) : ℕ).divisors.card = 24
  exact (((by decide : Nat.Coprime (2 ^ 3) (3 ^ 2 * (7 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 3) ((((by decide : Nat.Coprime (3 ^ 2) (7 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime7 1))))))

private theorem count540 : (540 : ℕ).divisors.card = 24 := by
  change (2 ^ 2 * (3 ^ 3 * (5 ^ 1)) : ℕ).divisors.card = 24
  exact (((by decide : Nat.Coprime (2 ^ 2) (3 ^ 3 * (5 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) ((((by decide : Nat.Coprime (3 ^ 3) (5 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 3) (cardDivisorsPrimePow prime5 1))))))

private theorem count600 : (600 : ℕ).divisors.card = 24 := by
  change (2 ^ 3 * (3 ^ 1 * (5 ^ 2)) : ℕ).divisors.card = 24
  exact (((by decide : Nat.Coprime (2 ^ 3) (3 ^ 1 * (5 ^ 2))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 3) ((((by decide : Nat.Coprime (3 ^ 1) (5 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 1) (cardDivisorsPrimePow prime5 2))))))

private theorem count672 : (672 : ℕ).divisors.card = 24 := by
  change (2 ^ 5 * (3 ^ 1 * (7 ^ 1)) : ℕ).divisors.card = 24
  exact (((by decide : Nat.Coprime (2 ^ 5) (3 ^ 1 * (7 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 5) ((((by decide : Nat.Coprime (3 ^ 1) (7 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 1) (cardDivisorsPrimePow prime7 1))))))

private theorem count720 : (720 : ℕ).divisors.card = 30 := by
  change (2 ^ 4 * (3 ^ 2 * (5 ^ 1)) : ℕ).divisors.card = 30
  exact (((by decide : Nat.Coprime (2 ^ 4) (3 ^ 2 * (5 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 4) ((((by decide : Nat.Coprime (3 ^ 2) (5 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime5 1))))))

private theorem count840 : (840 : ℕ).divisors.card = 32 := by
  change (2 ^ 3 * (3 ^ 1 * (5 ^ 1 * (7 ^ 1))) : ℕ).divisors.card = 32
  exact (((by decide : Nat.Coprime (2 ^ 3) (3 ^ 1 * (5 ^ 1 * (7 ^ 1)))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 3) ((((by decide : Nat.Coprime (3 ^ 1) (5 ^ 1 * (7 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 1) ((((by decide : Nat.Coprime (5 ^ 1) (7 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 1) (cardDivisorsPrimePow prime7 1)))))))))

private theorem count1080 : (1080 : ℕ).divisors.card = 32 := by
  change (2 ^ 3 * (3 ^ 3 * (5 ^ 1)) : ℕ).divisors.card = 32
  exact (((by decide : Nat.Coprime (2 ^ 3) (3 ^ 3 * (5 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 3) ((((by decide : Nat.Coprime (3 ^ 3) (5 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 3) (cardDivisorsPrimePow prime5 1))))))

private theorem count1260 : (1260 : ℕ).divisors.card = 36 := by
  change (2 ^ 2 * (3 ^ 2 * (5 ^ 1 * (7 ^ 1))) : ℕ).divisors.card = 36
  exact (((by decide : Nat.Coprime (2 ^ 2) (3 ^ 2 * (5 ^ 1 * (7 ^ 1)))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) ((((by decide : Nat.Coprime (3 ^ 2) (5 ^ 1 * (7 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) ((((by decide : Nat.Coprime (5 ^ 1) (7 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 1) (cardDivisorsPrimePow prime7 1)))))))))

private theorem count1440 : (1440 : ℕ).divisors.card = 36 := by
  change (2 ^ 5 * (3 ^ 2 * (5 ^ 1)) : ℕ).divisors.card = 36
  exact (((by decide : Nat.Coprime (2 ^ 5) (3 ^ 2 * (5 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 5) ((((by decide : Nat.Coprime (3 ^ 2) (5 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime5 1))))))

private theorem count1680 : (1680 : ℕ).divisors.card = 40 := by
  change (2 ^ 4 * (3 ^ 1 * (5 ^ 1 * (7 ^ 1))) : ℕ).divisors.card = 40
  exact (((by decide : Nat.Coprime (2 ^ 4) (3 ^ 1 * (5 ^ 1 * (7 ^ 1)))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 4) ((((by decide : Nat.Coprime (3 ^ 1) (5 ^ 1 * (7 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 1) ((((by decide : Nat.Coprime (5 ^ 1) (7 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 1) (cardDivisorsPrimePow prime7 1)))))))))

private theorem count2160 : (2160 : ℕ).divisors.card = 40 := by
  change (2 ^ 4 * (3 ^ 3 * (5 ^ 1)) : ℕ).divisors.card = 40
  exact (((by decide : Nat.Coprime (2 ^ 4) (3 ^ 3 * (5 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 4) ((((by decide : Nat.Coprime (3 ^ 3) (5 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 3) (cardDivisorsPrimePow prime5 1))))))

private theorem count2520 : (2520 : ℕ).divisors.card = 48 := by
  change (2 ^ 3 * (3 ^ 2 * (5 ^ 1 * (7 ^ 1))) : ℕ).divisors.card = 48
  exact (((by decide : Nat.Coprime (2 ^ 3) (3 ^ 2 * (5 ^ 1 * (7 ^ 1)))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 3) ((((by decide : Nat.Coprime (3 ^ 2) (5 ^ 1 * (7 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) ((((by decide : Nat.Coprime (5 ^ 1) (7 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 1) (cardDivisorsPrimePow prime7 1)))))))))

private theorem count3360 : (3360 : ℕ).divisors.card = 48 := by
  change (2 ^ 5 * (3 ^ 1 * (5 ^ 1 * (7 ^ 1))) : ℕ).divisors.card = 48
  exact (((by decide : Nat.Coprime (2 ^ 5) (3 ^ 1 * (5 ^ 1 * (7 ^ 1)))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 5) ((((by decide : Nat.Coprime (3 ^ 1) (5 ^ 1 * (7 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 1) ((((by decide : Nat.Coprime (5 ^ 1) (7 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 1) (cardDivisorsPrimePow prime7 1)))))))))

private theorem count3780 : (3780 : ℕ).divisors.card = 48 := by
  change (2 ^ 2 * (3 ^ 3 * (5 ^ 1 * (7 ^ 1))) : ℕ).divisors.card = 48
  exact (((by decide : Nat.Coprime (2 ^ 2) (3 ^ 3 * (5 ^ 1 * (7 ^ 1)))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) ((((by decide : Nat.Coprime (3 ^ 3) (5 ^ 1 * (7 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 3) ((((by decide : Nat.Coprime (5 ^ 1) (7 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 1) (cardDivisorsPrimePow prime7 1)))))))))

private theorem count3960 : (3960 : ℕ).divisors.card = 48 := by
  change (2 ^ 3 * (3 ^ 2 * (5 ^ 1 * (11 ^ 1))) : ℕ).divisors.card = 48
  exact (((by decide : Nat.Coprime (2 ^ 3) (3 ^ 2 * (5 ^ 1 * (11 ^ 1)))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 3) ((((by decide : Nat.Coprime (3 ^ 2) (5 ^ 1 * (11 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) ((((by decide : Nat.Coprime (5 ^ 1) (11 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 1) (cardDivisorsPrimePow prime11 1)))))))))

private theorem count4200 : (4200 : ℕ).divisors.card = 48 := by
  change (2 ^ 3 * (3 ^ 1 * (5 ^ 2 * (7 ^ 1))) : ℕ).divisors.card = 48
  exact (((by decide : Nat.Coprime (2 ^ 3) (3 ^ 1 * (5 ^ 2 * (7 ^ 1)))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 3) ((((by decide : Nat.Coprime (3 ^ 1) (5 ^ 2 * (7 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 1) ((((by decide : Nat.Coprime (5 ^ 2) (7 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 2) (cardDivisorsPrimePow prime7 1)))))))))

private theorem count4320 : (4320 : ℕ).divisors.card = 48 := by
  change (2 ^ 5 * (3 ^ 3 * (5 ^ 1)) : ℕ).divisors.card = 48
  exact (((by decide : Nat.Coprime (2 ^ 5) (3 ^ 3 * (5 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 5) ((((by decide : Nat.Coprime (3 ^ 3) (5 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 3) (cardDivisorsPrimePow prime5 1))))))

private theorem count4620 : (4620 : ℕ).divisors.card = 48 := by
  change (2 ^ 2 * (3 ^ 1 * (5 ^ 1 * (7 ^ 1 * (11 ^ 1)))) : ℕ).divisors.card = 48
  exact (((by decide : Nat.Coprime (2 ^ 2) (3 ^ 1 * (5 ^ 1 * (7 ^ 1 * (11 ^ 1))))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) ((((by decide : Nat.Coprime (3 ^ 1) (5 ^ 1 * (7 ^ 1 * (11 ^ 1)))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 1) ((((by decide : Nat.Coprime (5 ^ 1) (7 ^ 1 * (11 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 1) ((((by decide : Nat.Coprime (7 ^ 1) (11 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime7 1) (cardDivisorsPrimePow prime11 1))))))))))))

private theorem count4680 : (4680 : ℕ).divisors.card = 48 := by
  change (2 ^ 3 * (3 ^ 2 * (5 ^ 1 * (13 ^ 1))) : ℕ).divisors.card = 48
  exact (((by decide : Nat.Coprime (2 ^ 3) (3 ^ 2 * (5 ^ 1 * (13 ^ 1)))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 3) ((((by decide : Nat.Coprime (3 ^ 2) (5 ^ 1 * (13 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) ((((by decide : Nat.Coprime (5 ^ 1) (13 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 1) (cardDivisorsPrimePow prime13 1)))))))))

private theorem count5040 : (5040 : ℕ).divisors.card = 60 := by
  change (2 ^ 4 * (3 ^ 2 * (5 ^ 1 * (7 ^ 1))) : ℕ).divisors.card = 60
  exact (((by decide : Nat.Coprime (2 ^ 4) (3 ^ 2 * (5 ^ 1 * (7 ^ 1)))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 4) ((((by decide : Nat.Coprime (3 ^ 2) (5 ^ 1 * (7 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) ((((by decide : Nat.Coprime (5 ^ 1) (7 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 1) (cardDivisorsPrimePow prime7 1)))))))))

private theorem count7560 : (7560 : ℕ).divisors.card = 64 := by
  change (2 ^ 3 * (3 ^ 3 * (5 ^ 1 * (7 ^ 1))) : ℕ).divisors.card = 64
  exact (((by decide : Nat.Coprime (2 ^ 3) (3 ^ 3 * (5 ^ 1 * (7 ^ 1)))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 3) ((((by decide : Nat.Coprime (3 ^ 3) (5 ^ 1 * (7 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 3) ((((by decide : Nat.Coprime (5 ^ 1) (7 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 1) (cardDivisorsPrimePow prime7 1)))))))))

private theorem count9240 : (9240 : ℕ).divisors.card = 64 := by
  change (2 ^ 3 * (3 ^ 1 * (5 ^ 1 * (7 ^ 1 * (11 ^ 1)))) : ℕ).divisors.card = 64
  exact (((by decide : Nat.Coprime (2 ^ 3) (3 ^ 1 * (5 ^ 1 * (7 ^ 1 * (11 ^ 1))))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 3) ((((by decide : Nat.Coprime (3 ^ 1) (5 ^ 1 * (7 ^ 1 * (11 ^ 1)))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 1) ((((by decide : Nat.Coprime (5 ^ 1) (7 ^ 1 * (11 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 1) ((((by decide : Nat.Coprime (7 ^ 1) (11 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime7 1) (cardDivisorsPrimePow prime11 1))))))))))))

private theorem count10080 : (10080 : ℕ).divisors.card = 72 := by
  change (2 ^ 5 * (3 ^ 2 * (5 ^ 1 * (7 ^ 1))) : ℕ).divisors.card = 72
  exact (((by decide : Nat.Coprime (2 ^ 5) (3 ^ 2 * (5 ^ 1 * (7 ^ 1)))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 5) ((((by decide : Nat.Coprime (3 ^ 2) (5 ^ 1 * (7 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) ((((by decide : Nat.Coprime (5 ^ 1) (7 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 1) (cardDivisorsPrimePow prime7 1)))))))))

private theorem count12600 : (12600 : ℕ).divisors.card = 72 := by
  change (2 ^ 3 * (3 ^ 2 * (5 ^ 2 * (7 ^ 1))) : ℕ).divisors.card = 72
  exact (((by decide : Nat.Coprime (2 ^ 3) (3 ^ 2 * (5 ^ 2 * (7 ^ 1)))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 3) ((((by decide : Nat.Coprime (3 ^ 2) (5 ^ 2 * (7 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) ((((by decide : Nat.Coprime (5 ^ 2) (7 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 2) (cardDivisorsPrimePow prime7 1)))))))))

private theorem count13860 : (13860 : ℕ).divisors.card = 72 := by
  change (2 ^ 2 * (3 ^ 2 * (5 ^ 1 * (7 ^ 1 * (11 ^ 1)))) : ℕ).divisors.card = 72
  exact (((by decide : Nat.Coprime (2 ^ 2) (3 ^ 2 * (5 ^ 1 * (7 ^ 1 * (11 ^ 1))))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) ((((by decide : Nat.Coprime (3 ^ 2) (5 ^ 1 * (7 ^ 1 * (11 ^ 1)))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) ((((by decide : Nat.Coprime (5 ^ 1) (7 ^ 1 * (11 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 1) ((((by decide : Nat.Coprime (7 ^ 1) (11 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime7 1) (cardDivisorsPrimePow prime11 1))))))))))))

private theorem count15120 : (15120 : ℕ).divisors.card = 80 := by
  change (2 ^ 4 * (3 ^ 3 * (5 ^ 1 * (7 ^ 1))) : ℕ).divisors.card = 80
  exact (((by decide : Nat.Coprime (2 ^ 4) (3 ^ 3 * (5 ^ 1 * (7 ^ 1)))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 4) ((((by decide : Nat.Coprime (3 ^ 3) (5 ^ 1 * (7 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 3) ((((by decide : Nat.Coprime (5 ^ 1) (7 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 1) (cardDivisorsPrimePow prime7 1)))))))))

private theorem count18480 : (18480 : ℕ).divisors.card = 80 := by
  change (2 ^ 4 * (3 ^ 1 * (5 ^ 1 * (7 ^ 1 * (11 ^ 1)))) : ℕ).divisors.card = 80
  exact (((by decide : Nat.Coprime (2 ^ 4) (3 ^ 1 * (5 ^ 1 * (7 ^ 1 * (11 ^ 1))))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 4) ((((by decide : Nat.Coprime (3 ^ 1) (5 ^ 1 * (7 ^ 1 * (11 ^ 1)))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 1) ((((by decide : Nat.Coprime (5 ^ 1) (7 ^ 1 * (11 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 1) ((((by decide : Nat.Coprime (7 ^ 1) (11 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime7 1) (cardDivisorsPrimePow prime11 1))))))))))))

private theorem count20160 : (20160 : ℕ).divisors.card = 84 := by
  change (2 ^ 6 * (3 ^ 2 * (5 ^ 1 * (7 ^ 1))) : ℕ).divisors.card = 84
  exact (((by decide : Nat.Coprime (2 ^ 6) (3 ^ 2 * (5 ^ 1 * (7 ^ 1)))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 6) ((((by decide : Nat.Coprime (3 ^ 2) (5 ^ 1 * (7 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) ((((by decide : Nat.Coprime (5 ^ 1) (7 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 1) (cardDivisorsPrimePow prime7 1)))))))))

private theorem count25200 : (25200 : ℕ).divisors.card = 90 := by
  change (2 ^ 4 * (3 ^ 2 * (5 ^ 2 * (7 ^ 1))) : ℕ).divisors.card = 90
  exact (((by decide : Nat.Coprime (2 ^ 4) (3 ^ 2 * (5 ^ 2 * (7 ^ 1)))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 4) ((((by decide : Nat.Coprime (3 ^ 2) (5 ^ 2 * (7 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) ((((by decide : Nat.Coprime (5 ^ 2) (7 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 2) (cardDivisorsPrimePow prime7 1)))))))))

private theorem count27720 : (27720 : ℕ).divisors.card = 96 := by
  change (2 ^ 3 * (3 ^ 2 * (5 ^ 1 * (7 ^ 1 * (11 ^ 1)))) : ℕ).divisors.card = 96
  exact (((by decide : Nat.Coprime (2 ^ 3) (3 ^ 2 * (5 ^ 1 * (7 ^ 1 * (11 ^ 1))))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 3) ((((by decide : Nat.Coprime (3 ^ 2) (5 ^ 1 * (7 ^ 1 * (11 ^ 1)))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) ((((by decide : Nat.Coprime (5 ^ 1) (7 ^ 1 * (11 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 1) ((((by decide : Nat.Coprime (7 ^ 1) (11 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime7 1) (cardDivisorsPrimePow prime11 1))))))))))))

private theorem count30240 : (30240 : ℕ).divisors.card = 96 := by
  change (2 ^ 5 * (3 ^ 3 * (5 ^ 1 * (7 ^ 1))) : ℕ).divisors.card = 96
  exact (((by decide : Nat.Coprime (2 ^ 5) (3 ^ 3 * (5 ^ 1 * (7 ^ 1)))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 5) ((((by decide : Nat.Coprime (3 ^ 3) (5 ^ 1 * (7 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 3) ((((by decide : Nat.Coprime (5 ^ 1) (7 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 1) (cardDivisorsPrimePow prime7 1)))))))))

private theorem count32760 : (32760 : ℕ).divisors.card = 96 := by
  change (2 ^ 3 * (3 ^ 2 * (5 ^ 1 * (7 ^ 1 * (13 ^ 1)))) : ℕ).divisors.card = 96
  exact (((by decide : Nat.Coprime (2 ^ 3) (3 ^ 2 * (5 ^ 1 * (7 ^ 1 * (13 ^ 1))))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 3) ((((by decide : Nat.Coprime (3 ^ 2) (5 ^ 1 * (7 ^ 1 * (13 ^ 1)))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) ((((by decide : Nat.Coprime (5 ^ 1) (7 ^ 1 * (13 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 1) ((((by decide : Nat.Coprime (7 ^ 1) (13 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime7 1) (cardDivisorsPrimePow prime13 1))))))))))))

private theorem count36960 : (36960 : ℕ).divisors.card = 96 := by
  change (2 ^ 5 * (3 ^ 1 * (5 ^ 1 * (7 ^ 1 * (11 ^ 1)))) : ℕ).divisors.card = 96
  exact (((by decide : Nat.Coprime (2 ^ 5) (3 ^ 1 * (5 ^ 1 * (7 ^ 1 * (11 ^ 1))))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 5) ((((by decide : Nat.Coprime (3 ^ 1) (5 ^ 1 * (7 ^ 1 * (11 ^ 1)))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 1) ((((by decide : Nat.Coprime (5 ^ 1) (7 ^ 1 * (11 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 1) ((((by decide : Nat.Coprime (7 ^ 1) (11 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime7 1) (cardDivisorsPrimePow prime11 1))))))))))))

private theorem count37800 : (37800 : ℕ).divisors.card = 96 := by
  change (2 ^ 3 * (3 ^ 3 * (5 ^ 2 * (7 ^ 1))) : ℕ).divisors.card = 96
  exact (((by decide : Nat.Coprime (2 ^ 3) (3 ^ 3 * (5 ^ 2 * (7 ^ 1)))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 3) ((((by decide : Nat.Coprime (3 ^ 3) (5 ^ 2 * (7 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 3) ((((by decide : Nat.Coprime (5 ^ 2) (7 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 2) (cardDivisorsPrimePow prime7 1)))))))))

private theorem count40320 : (40320 : ℕ).divisors.card = 96 := by
  change (2 ^ 7 * (3 ^ 2 * (5 ^ 1 * (7 ^ 1))) : ℕ).divisors.card = 96
  exact (((by decide : Nat.Coprime (2 ^ 7) (3 ^ 2 * (5 ^ 1 * (7 ^ 1)))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 7) ((((by decide : Nat.Coprime (3 ^ 2) (5 ^ 1 * (7 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) ((((by decide : Nat.Coprime (5 ^ 1) (7 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 1) (cardDivisorsPrimePow prime7 1)))))))))

private theorem count41580 : (41580 : ℕ).divisors.card = 96 := by
  change (2 ^ 2 * (3 ^ 3 * (5 ^ 1 * (7 ^ 1 * (11 ^ 1)))) : ℕ).divisors.card = 96
  exact (((by decide : Nat.Coprime (2 ^ 2) (3 ^ 3 * (5 ^ 1 * (7 ^ 1 * (11 ^ 1))))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) ((((by decide : Nat.Coprime (3 ^ 3) (5 ^ 1 * (7 ^ 1 * (11 ^ 1)))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 3) ((((by decide : Nat.Coprime (5 ^ 1) (7 ^ 1 * (11 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 1) ((((by decide : Nat.Coprime (7 ^ 1) (11 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime7 1) (cardDivisorsPrimePow prime11 1))))))))))))

private theorem count42840 : (42840 : ℕ).divisors.card = 96 := by
  change (2 ^ 3 * (3 ^ 2 * (5 ^ 1 * (7 ^ 1 * (17 ^ 1)))) : ℕ).divisors.card = 96
  exact (((by decide : Nat.Coprime (2 ^ 3) (3 ^ 2 * (5 ^ 1 * (7 ^ 1 * (17 ^ 1))))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 3) ((((by decide : Nat.Coprime (3 ^ 2) (5 ^ 1 * (7 ^ 1 * (17 ^ 1)))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) ((((by decide : Nat.Coprime (5 ^ 1) (7 ^ 1 * (17 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 1) ((((by decide : Nat.Coprime (7 ^ 1) (17 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime7 1) (cardDivisorsPrimePow prime17 1))))))))))))

private theorem count43680 : (43680 : ℕ).divisors.card = 96 := by
  change (2 ^ 5 * (3 ^ 1 * (5 ^ 1 * (7 ^ 1 * (13 ^ 1)))) : ℕ).divisors.card = 96
  exact (((by decide : Nat.Coprime (2 ^ 5) (3 ^ 1 * (5 ^ 1 * (7 ^ 1 * (13 ^ 1))))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 5) ((((by decide : Nat.Coprime (3 ^ 1) (5 ^ 1 * (7 ^ 1 * (13 ^ 1)))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 1) ((((by decide : Nat.Coprime (5 ^ 1) (7 ^ 1 * (13 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 1) ((((by decide : Nat.Coprime (7 ^ 1) (13 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime7 1) (cardDivisorsPrimePow prime13 1))))))))))))

private theorem count45360 : (45360 : ℕ).divisors.card = 100 := by
  change (2 ^ 4 * (3 ^ 4 * (5 ^ 1 * (7 ^ 1))) : ℕ).divisors.card = 100
  exact (((by decide : Nat.Coprime (2 ^ 4) (3 ^ 4 * (5 ^ 1 * (7 ^ 1)))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 4) ((((by decide : Nat.Coprime (3 ^ 4) (5 ^ 1 * (7 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 4) ((((by decide : Nat.Coprime (5 ^ 1) (7 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 1) (cardDivisorsPrimePow prime7 1)))))))))

private theorem count50400 : (50400 : ℕ).divisors.card = 108 := by
  change (2 ^ 5 * (3 ^ 2 * (5 ^ 2 * (7 ^ 1))) : ℕ).divisors.card = 108
  exact (((by decide : Nat.Coprime (2 ^ 5) (3 ^ 2 * (5 ^ 2 * (7 ^ 1)))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 5) ((((by decide : Nat.Coprime (3 ^ 2) (5 ^ 2 * (7 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) ((((by decide : Nat.Coprime (5 ^ 2) (7 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 2) (cardDivisorsPrimePow prime7 1)))))))))

private theorem count55440 : (55440 : ℕ).divisors.card = 120 := by
  change (2 ^ 4 * (3 ^ 2 * (5 ^ 1 * (7 ^ 1 * (11 ^ 1)))) : ℕ).divisors.card = 120
  exact (((by decide : Nat.Coprime (2 ^ 4) (3 ^ 2 * (5 ^ 1 * (7 ^ 1 * (11 ^ 1))))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 4) ((((by decide : Nat.Coprime (3 ^ 2) (5 ^ 1 * (7 ^ 1 * (11 ^ 1)))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) ((((by decide : Nat.Coprime (5 ^ 1) (7 ^ 1 * (11 ^ 1))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 1) ((((by decide : Nat.Coprime (7 ^ 1) (11 ^ 1)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime7 1) (cardDivisorsPrimePow prime11 1))))))))))))

set_option maxHeartbeats 3000000 in
private theorem smallSquareComparison {r : ℕ} (hr : 0 < r) (hbound : r < 256)
    (h1 : r ≠ 1) (h2 : r ≠ 2) (h6 : r ≠ 6) :
    ∃ m : ℕ, 0 < m ∧ m < r ^ 2 ∧ (r ^ 2) ^ (r ^ 2).divisors.card < m ^ m.divisors.card := by
  interval_cases r <;> try contradiction
  · refine ⟨8, by decide, by decide, ?_⟩
    have hcount : (3 ^ 2 : ℕ).divisors.card = 3 := by
      change (3 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime3 2
    rw [hcount, count8]
    decide +kernel
  · refine ⟨12, by decide, by decide, ?_⟩
    have hcount : (4 ^ 2 : ℕ).divisors.card = 5 := by
      change (2 ^ 4 : ℕ).divisors.card = 5
      exact cardDivisorsPrimePow prime2 4
    rw [hcount, count12]
    decide +kernel
  · refine ⟨24, by decide, by decide, ?_⟩
    have hcount : (5 ^ 2 : ℕ).divisors.card = 3 := by
      change (5 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime5 2
    rw [hcount, count24]
    decide +kernel
  · refine ⟨48, by decide, by decide, ?_⟩
    have hcount : (7 ^ 2 : ℕ).divisors.card = 3 := by
      change (7 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime7 2
    rw [hcount, count48]
    decide +kernel
  · refine ⟨60, by decide, by decide, ?_⟩
    have hcount : (8 ^ 2 : ℕ).divisors.card = 7 := by
      change (2 ^ 6 : ℕ).divisors.card = 7
      exact cardDivisorsPrimePow prime2 6
    rw [hcount, count60]
    decide +kernel
  · refine ⟨72, by decide, by decide, ?_⟩
    have hcount : (9 ^ 2 : ℕ).divisors.card = 5 := by
      change (3 ^ 4 : ℕ).divisors.card = 5
      exact cardDivisorsPrimePow prime3 4
    rw [hcount, count72]
    decide +kernel
  · refine ⟨96, by decide, by decide, ?_⟩
    have hcount : (10 ^ 2 : ℕ).divisors.card = 9 := by
      change (2 ^ 2 * (5 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (2 ^ 2) (5 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) (cardDivisorsPrimePow prime5 2)))
    rw [hcount, count96]
    decide +kernel
  · refine ⟨120, by decide, by decide, ?_⟩
    have hcount : (11 ^ 2 : ℕ).divisors.card = 3 := by
      change (11 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime11 2
    rw [hcount, count120]
    decide +kernel
  · refine ⟨120, by decide, by decide, ?_⟩
    have hcount : (12 ^ 2 : ℕ).divisors.card = 15 := by
      change (2 ^ 4 * (3 ^ 2) : ℕ).divisors.card = 15
      exact (((by decide : Nat.Coprime (2 ^ 4) (3 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 4) (cardDivisorsPrimePow prime3 2)))
    rw [hcount, count120]
    decide +kernel
  · refine ⟨168, by decide, by decide, ?_⟩
    have hcount : (13 ^ 2 : ℕ).divisors.card = 3 := by
      change (13 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime13 2
    rw [hcount, count168]
    decide +kernel
  · refine ⟨180, by decide, by decide, ?_⟩
    have hcount : (14 ^ 2 : ℕ).divisors.card = 9 := by
      change (2 ^ 2 * (7 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (2 ^ 2) (7 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) (cardDivisorsPrimePow prime7 2)))
    rw [hcount, count180]
    decide +kernel
  · refine ⟨180, by decide, by decide, ?_⟩
    have hcount : (15 ^ 2 : ℕ).divisors.card = 9 := by
      change (3 ^ 2 * (5 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (3 ^ 2) (5 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime5 2)))
    rw [hcount, count180]
    decide +kernel
  · refine ⟨240, by decide, by decide, ?_⟩
    have hcount : (16 ^ 2 : ℕ).divisors.card = 9 := by
      change (2 ^ 8 : ℕ).divisors.card = 9
      exact cardDivisorsPrimePow prime2 8
    rw [hcount, count240]
    decide +kernel
  · refine ⟨240, by decide, by decide, ?_⟩
    have hcount : (17 ^ 2 : ℕ).divisors.card = 3 := by
      change (17 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime17 2
    rw [hcount, count240]
    decide +kernel
  · refine ⟨240, by decide, by decide, ?_⟩
    have hcount : (18 ^ 2 : ℕ).divisors.card = 15 := by
      change (2 ^ 2 * (3 ^ 4) : ℕ).divisors.card = 15
      exact (((by decide : Nat.Coprime (2 ^ 2) (3 ^ 4)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) (cardDivisorsPrimePow prime3 4)))
    rw [hcount, count240]
    decide +kernel
  · refine ⟨360, by decide, by decide, ?_⟩
    have hcount : (19 ^ 2 : ℕ).divisors.card = 3 := by
      change (19 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime19 2
    rw [hcount, count360]
    decide +kernel
  · refine ⟨360, by decide, by decide, ?_⟩
    have hcount : (20 ^ 2 : ℕ).divisors.card = 15 := by
      change (2 ^ 4 * (5 ^ 2) : ℕ).divisors.card = 15
      exact (((by decide : Nat.Coprime (2 ^ 4) (5 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 4) (cardDivisorsPrimePow prime5 2)))
    rw [hcount, count360]
    decide +kernel
  · refine ⟨420, by decide, by decide, ?_⟩
    have hcount : (21 ^ 2 : ℕ).divisors.card = 9 := by
      change (3 ^ 2 * (7 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (3 ^ 2) (7 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime7 2)))
    rw [hcount, count420]
    decide +kernel
  · refine ⟨480, by decide, by decide, ?_⟩
    have hcount : (22 ^ 2 : ℕ).divisors.card = 9 := by
      change (2 ^ 2 * (11 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (2 ^ 2) (11 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) (cardDivisorsPrimePow prime11 2)))
    rw [hcount, count480]
    decide +kernel
  · refine ⟨504, by decide, by decide, ?_⟩
    have hcount : (23 ^ 2 : ℕ).divisors.card = 3 := by
      change (23 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime23 2
    rw [hcount, count504]
    decide +kernel
  · refine ⟨540, by decide, by decide, ?_⟩
    have hcount : (24 ^ 2 : ℕ).divisors.card = 21 := by
      change (2 ^ 6 * (3 ^ 2) : ℕ).divisors.card = 21
      exact (((by decide : Nat.Coprime (2 ^ 6) (3 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 6) (cardDivisorsPrimePow prime3 2)))
    rw [hcount, count540]
    decide +kernel
  · refine ⟨600, by decide, by decide, ?_⟩
    have hcount : (25 ^ 2 : ℕ).divisors.card = 5 := by
      change (5 ^ 4 : ℕ).divisors.card = 5
      exact cardDivisorsPrimePow prime5 4
    rw [hcount, count600]
    decide +kernel
  · refine ⟨672, by decide, by decide, ?_⟩
    have hcount : (26 ^ 2 : ℕ).divisors.card = 9 := by
      change (2 ^ 2 * (13 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (2 ^ 2) (13 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) (cardDivisorsPrimePow prime13 2)))
    rw [hcount, count672]
    decide +kernel
  · refine ⟨720, by decide, by decide, ?_⟩
    have hcount : (27 ^ 2 : ℕ).divisors.card = 7 := by
      change (3 ^ 6 : ℕ).divisors.card = 7
      exact cardDivisorsPrimePow prime3 6
    rw [hcount, count720]
    decide +kernel
  · refine ⟨720, by decide, by decide, ?_⟩
    have hcount : (28 ^ 2 : ℕ).divisors.card = 15 := by
      change (2 ^ 4 * (7 ^ 2) : ℕ).divisors.card = 15
      exact (((by decide : Nat.Coprime (2 ^ 4) (7 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 4) (cardDivisorsPrimePow prime7 2)))
    rw [hcount, count720]
    decide +kernel
  · refine ⟨840, by decide, by decide, ?_⟩
    have hcount : (29 ^ 2 : ℕ).divisors.card = 3 := by
      change (29 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime29 2
    rw [hcount, count840]
    decide +kernel
  · refine ⟨840, by decide, by decide, ?_⟩
    have hcount : (30 ^ 2 : ℕ).divisors.card = 27 := by
      change (2 ^ 2 * (3 ^ 2 * (5 ^ 2)) : ℕ).divisors.card = 27
      exact (((by decide : Nat.Coprime (2 ^ 2) (3 ^ 2 * (5 ^ 2))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) ((((by decide : Nat.Coprime (3 ^ 2) (5 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime5 2))))))
    rw [hcount, count840]
    decide +kernel
  · refine ⟨840, by decide, by decide, ?_⟩
    have hcount : (31 ^ 2 : ℕ).divisors.card = 3 := by
      change (31 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime31 2
    rw [hcount, count840]
    decide +kernel
  · refine ⟨840, by decide, by decide, ?_⟩
    have hcount : (32 ^ 2 : ℕ).divisors.card = 11 := by
      change (2 ^ 10 : ℕ).divisors.card = 11
      exact cardDivisorsPrimePow prime2 10
    rw [hcount, count840]
    decide +kernel
  · refine ⟨1080, by decide, by decide, ?_⟩
    have hcount : (33 ^ 2 : ℕ).divisors.card = 9 := by
      change (3 ^ 2 * (11 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (3 ^ 2) (11 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime11 2)))
    rw [hcount, count1080]
    decide +kernel
  · refine ⟨1080, by decide, by decide, ?_⟩
    have hcount : (34 ^ 2 : ℕ).divisors.card = 9 := by
      change (2 ^ 2 * (17 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (2 ^ 2) (17 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) (cardDivisorsPrimePow prime17 2)))
    rw [hcount, count1080]
    decide +kernel
  · refine ⟨1080, by decide, by decide, ?_⟩
    have hcount : (35 ^ 2 : ℕ).divisors.card = 9 := by
      change (5 ^ 2 * (7 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (5 ^ 2) (7 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 2) (cardDivisorsPrimePow prime7 2)))
    rw [hcount, count1080]
    decide +kernel
  · refine ⟨1260, by decide, by decide, ?_⟩
    have hcount : (36 ^ 2 : ℕ).divisors.card = 25 := by
      change (2 ^ 4 * (3 ^ 4) : ℕ).divisors.card = 25
      exact (((by decide : Nat.Coprime (2 ^ 4) (3 ^ 4)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 4) (cardDivisorsPrimePow prime3 4)))
    rw [hcount, count1260]
    decide +kernel
  · refine ⟨1260, by decide, by decide, ?_⟩
    have hcount : (37 ^ 2 : ℕ).divisors.card = 3 := by
      change (37 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime37 2
    rw [hcount, count1260]
    decide +kernel
  · refine ⟨1440, by decide, by decide, ?_⟩
    have hcount : (38 ^ 2 : ℕ).divisors.card = 9 := by
      change (2 ^ 2 * (19 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (2 ^ 2) (19 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) (cardDivisorsPrimePow prime19 2)))
    rw [hcount, count1440]
    decide +kernel
  · refine ⟨1440, by decide, by decide, ?_⟩
    have hcount : (39 ^ 2 : ℕ).divisors.card = 9 := by
      change (3 ^ 2 * (13 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (3 ^ 2) (13 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime13 2)))
    rw [hcount, count1440]
    decide +kernel
  · refine ⟨1440, by decide, by decide, ?_⟩
    have hcount : (40 ^ 2 : ℕ).divisors.card = 21 := by
      change (2 ^ 6 * (5 ^ 2) : ℕ).divisors.card = 21
      exact (((by decide : Nat.Coprime (2 ^ 6) (5 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 6) (cardDivisorsPrimePow prime5 2)))
    rw [hcount, count1440]
    decide +kernel
  · refine ⟨1680, by decide, by decide, ?_⟩
    have hcount : (41 ^ 2 : ℕ).divisors.card = 3 := by
      change (41 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime41 2
    rw [hcount, count1680]
    decide +kernel
  · refine ⟨1680, by decide, by decide, ?_⟩
    have hcount : (42 ^ 2 : ℕ).divisors.card = 27 := by
      change (2 ^ 2 * (3 ^ 2 * (7 ^ 2)) : ℕ).divisors.card = 27
      exact (((by decide : Nat.Coprime (2 ^ 2) (3 ^ 2 * (7 ^ 2))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) ((((by decide : Nat.Coprime (3 ^ 2) (7 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime7 2))))))
    rw [hcount, count1680]
    decide +kernel
  · refine ⟨1680, by decide, by decide, ?_⟩
    have hcount : (43 ^ 2 : ℕ).divisors.card = 3 := by
      change (43 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime43 2
    rw [hcount, count1680]
    decide +kernel
  · refine ⟨1680, by decide, by decide, ?_⟩
    have hcount : (44 ^ 2 : ℕ).divisors.card = 15 := by
      change (2 ^ 4 * (11 ^ 2) : ℕ).divisors.card = 15
      exact (((by decide : Nat.Coprime (2 ^ 4) (11 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 4) (cardDivisorsPrimePow prime11 2)))
    rw [hcount, count1680]
    decide +kernel
  · refine ⟨1680, by decide, by decide, ?_⟩
    have hcount : (45 ^ 2 : ℕ).divisors.card = 15 := by
      change (3 ^ 4 * (5 ^ 2) : ℕ).divisors.card = 15
      exact (((by decide : Nat.Coprime (3 ^ 4) (5 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 4) (cardDivisorsPrimePow prime5 2)))
    rw [hcount, count1680]
    decide +kernel
  · refine ⟨1680, by decide, by decide, ?_⟩
    have hcount : (46 ^ 2 : ℕ).divisors.card = 9 := by
      change (2 ^ 2 * (23 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (2 ^ 2) (23 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) (cardDivisorsPrimePow prime23 2)))
    rw [hcount, count1680]
    decide +kernel
  · refine ⟨2160, by decide, by decide, ?_⟩
    have hcount : (47 ^ 2 : ℕ).divisors.card = 3 := by
      change (47 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime47 2
    rw [hcount, count2160]
    decide +kernel
  · refine ⟨2160, by decide, by decide, ?_⟩
    have hcount : (48 ^ 2 : ℕ).divisors.card = 27 := by
      change (2 ^ 8 * (3 ^ 2) : ℕ).divisors.card = 27
      exact (((by decide : Nat.Coprime (2 ^ 8) (3 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 8) (cardDivisorsPrimePow prime3 2)))
    rw [hcount, count2160]
    decide +kernel
  · refine ⟨2160, by decide, by decide, ?_⟩
    have hcount : (49 ^ 2 : ℕ).divisors.card = 5 := by
      change (7 ^ 4 : ℕ).divisors.card = 5
      exact cardDivisorsPrimePow prime7 4
    rw [hcount, count2160]
    decide +kernel
  · refine ⟨2160, by decide, by decide, ?_⟩
    have hcount : (50 ^ 2 : ℕ).divisors.card = 15 := by
      change (2 ^ 2 * (5 ^ 4) : ℕ).divisors.card = 15
      exact (((by decide : Nat.Coprime (2 ^ 2) (5 ^ 4)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) (cardDivisorsPrimePow prime5 4)))
    rw [hcount, count2160]
    decide +kernel
  · refine ⟨2520, by decide, by decide, ?_⟩
    have hcount : (51 ^ 2 : ℕ).divisors.card = 9 := by
      change (3 ^ 2 * (17 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (3 ^ 2) (17 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime17 2)))
    rw [hcount, count2520]
    decide +kernel
  · refine ⟨2520, by decide, by decide, ?_⟩
    have hcount : (52 ^ 2 : ℕ).divisors.card = 15 := by
      change (2 ^ 4 * (13 ^ 2) : ℕ).divisors.card = 15
      exact (((by decide : Nat.Coprime (2 ^ 4) (13 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 4) (cardDivisorsPrimePow prime13 2)))
    rw [hcount, count2520]
    decide +kernel
  · refine ⟨2520, by decide, by decide, ?_⟩
    have hcount : (53 ^ 2 : ℕ).divisors.card = 3 := by
      change (53 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime53 2
    rw [hcount, count2520]
    decide +kernel
  · refine ⟨2520, by decide, by decide, ?_⟩
    have hcount : (54 ^ 2 : ℕ).divisors.card = 21 := by
      change (2 ^ 2 * (3 ^ 6) : ℕ).divisors.card = 21
      exact (((by decide : Nat.Coprime (2 ^ 2) (3 ^ 6)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) (cardDivisorsPrimePow prime3 6)))
    rw [hcount, count2520]
    decide +kernel
  · refine ⟨2520, by decide, by decide, ?_⟩
    have hcount : (55 ^ 2 : ℕ).divisors.card = 9 := by
      change (5 ^ 2 * (11 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (5 ^ 2) (11 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 2) (cardDivisorsPrimePow prime11 2)))
    rw [hcount, count2520]
    decide +kernel
  · refine ⟨2520, by decide, by decide, ?_⟩
    have hcount : (56 ^ 2 : ℕ).divisors.card = 21 := by
      change (2 ^ 6 * (7 ^ 2) : ℕ).divisors.card = 21
      exact (((by decide : Nat.Coprime (2 ^ 6) (7 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 6) (cardDivisorsPrimePow prime7 2)))
    rw [hcount, count2520]
    decide +kernel
  · refine ⟨2520, by decide, by decide, ?_⟩
    have hcount : (57 ^ 2 : ℕ).divisors.card = 9 := by
      change (3 ^ 2 * (19 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (3 ^ 2) (19 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime19 2)))
    rw [hcount, count2520]
    decide +kernel
  · refine ⟨3360, by decide, by decide, ?_⟩
    have hcount : (58 ^ 2 : ℕ).divisors.card = 9 := by
      change (2 ^ 2 * (29 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (2 ^ 2) (29 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) (cardDivisorsPrimePow prime29 2)))
    rw [hcount, count3360]
    decide +kernel
  · refine ⟨3360, by decide, by decide, ?_⟩
    have hcount : (59 ^ 2 : ℕ).divisors.card = 3 := by
      change (59 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime59 2
    rw [hcount, count3360]
    decide +kernel
  · refine ⟨3360, by decide, by decide, ?_⟩
    have hcount : (60 ^ 2 : ℕ).divisors.card = 45 := by
      change (2 ^ 4 * (3 ^ 2 * (5 ^ 2)) : ℕ).divisors.card = 45
      exact (((by decide : Nat.Coprime (2 ^ 4) (3 ^ 2 * (5 ^ 2))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 4) ((((by decide : Nat.Coprime (3 ^ 2) (5 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime5 2))))))
    rw [hcount, count3360]
    decide +kernel
  · refine ⟨3360, by decide, by decide, ?_⟩
    have hcount : (61 ^ 2 : ℕ).divisors.card = 3 := by
      change (61 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime61 2
    rw [hcount, count3360]
    decide +kernel
  · refine ⟨3780, by decide, by decide, ?_⟩
    have hcount : (62 ^ 2 : ℕ).divisors.card = 9 := by
      change (2 ^ 2 * (31 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (2 ^ 2) (31 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) (cardDivisorsPrimePow prime31 2)))
    rw [hcount, count3780]
    decide +kernel
  · refine ⟨3960, by decide, by decide, ?_⟩
    have hcount : (63 ^ 2 : ℕ).divisors.card = 15 := by
      change (3 ^ 4 * (7 ^ 2) : ℕ).divisors.card = 15
      exact (((by decide : Nat.Coprime (3 ^ 4) (7 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 4) (cardDivisorsPrimePow prime7 2)))
    rw [hcount, count3960]
    decide +kernel
  · refine ⟨3960, by decide, by decide, ?_⟩
    have hcount : (64 ^ 2 : ℕ).divisors.card = 13 := by
      change (2 ^ 12 : ℕ).divisors.card = 13
      exact cardDivisorsPrimePow prime2 12
    rw [hcount, count3960]
    decide +kernel
  · refine ⟨4200, by decide, by decide, ?_⟩
    have hcount : (65 ^ 2 : ℕ).divisors.card = 9 := by
      change (5 ^ 2 * (13 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (5 ^ 2) (13 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 2) (cardDivisorsPrimePow prime13 2)))
    rw [hcount, count4200]
    decide +kernel
  · refine ⟨4320, by decide, by decide, ?_⟩
    have hcount : (66 ^ 2 : ℕ).divisors.card = 27 := by
      change (2 ^ 2 * (3 ^ 2 * (11 ^ 2)) : ℕ).divisors.card = 27
      exact (((by decide : Nat.Coprime (2 ^ 2) (3 ^ 2 * (11 ^ 2))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) ((((by decide : Nat.Coprime (3 ^ 2) (11 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime11 2))))))
    rw [hcount, count4320]
    decide +kernel
  · refine ⟨4320, by decide, by decide, ?_⟩
    have hcount : (67 ^ 2 : ℕ).divisors.card = 3 := by
      change (67 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime67 2
    rw [hcount, count4320]
    decide +kernel
  · refine ⟨4620, by decide, by decide, ?_⟩
    have hcount : (68 ^ 2 : ℕ).divisors.card = 15 := by
      change (2 ^ 4 * (17 ^ 2) : ℕ).divisors.card = 15
      exact (((by decide : Nat.Coprime (2 ^ 4) (17 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 4) (cardDivisorsPrimePow prime17 2)))
    rw [hcount, count4620]
    decide +kernel
  · refine ⟨4680, by decide, by decide, ?_⟩
    have hcount : (69 ^ 2 : ℕ).divisors.card = 9 := by
      change (3 ^ 2 * (23 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (3 ^ 2) (23 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime23 2)))
    rw [hcount, count4680]
    decide +kernel
  · refine ⟨4680, by decide, by decide, ?_⟩
    have hcount : (70 ^ 2 : ℕ).divisors.card = 27 := by
      change (2 ^ 2 * (5 ^ 2 * (7 ^ 2)) : ℕ).divisors.card = 27
      exact (((by decide : Nat.Coprime (2 ^ 2) (5 ^ 2 * (7 ^ 2))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) ((((by decide : Nat.Coprime (5 ^ 2) (7 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 2) (cardDivisorsPrimePow prime7 2))))))
    rw [hcount, count4680]
    decide +kernel
  · refine ⟨5040, by decide, by decide, ?_⟩
    have hcount : (71 ^ 2 : ℕ).divisors.card = 3 := by
      change (71 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime71 2
    rw [hcount, count5040]
    decide +kernel
  · refine ⟨5040, by decide, by decide, ?_⟩
    have hcount : (72 ^ 2 : ℕ).divisors.card = 35 := by
      change (2 ^ 6 * (3 ^ 4) : ℕ).divisors.card = 35
      exact (((by decide : Nat.Coprime (2 ^ 6) (3 ^ 4)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 6) (cardDivisorsPrimePow prime3 4)))
    rw [hcount, count5040]
    decide +kernel
  · refine ⟨5040, by decide, by decide, ?_⟩
    have hcount : (73 ^ 2 : ℕ).divisors.card = 3 := by
      change (73 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime73 2
    rw [hcount, count5040]
    decide +kernel
  · refine ⟨5040, by decide, by decide, ?_⟩
    have hcount : (74 ^ 2 : ℕ).divisors.card = 9 := by
      change (2 ^ 2 * (37 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (2 ^ 2) (37 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) (cardDivisorsPrimePow prime37 2)))
    rw [hcount, count5040]
    decide +kernel
  · refine ⟨5040, by decide, by decide, ?_⟩
    have hcount : (75 ^ 2 : ℕ).divisors.card = 15 := by
      change (3 ^ 2 * (5 ^ 4) : ℕ).divisors.card = 15
      exact (((by decide : Nat.Coprime (3 ^ 2) (5 ^ 4)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime5 4)))
    rw [hcount, count5040]
    decide +kernel
  · refine ⟨5040, by decide, by decide, ?_⟩
    have hcount : (76 ^ 2 : ℕ).divisors.card = 15 := by
      change (2 ^ 4 * (19 ^ 2) : ℕ).divisors.card = 15
      exact (((by decide : Nat.Coprime (2 ^ 4) (19 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 4) (cardDivisorsPrimePow prime19 2)))
    rw [hcount, count5040]
    decide +kernel
  · refine ⟨5040, by decide, by decide, ?_⟩
    have hcount : (77 ^ 2 : ℕ).divisors.card = 9 := by
      change (7 ^ 2 * (11 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (7 ^ 2) (11 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime7 2) (cardDivisorsPrimePow prime11 2)))
    rw [hcount, count5040]
    decide +kernel
  · refine ⟨5040, by decide, by decide, ?_⟩
    have hcount : (78 ^ 2 : ℕ).divisors.card = 27 := by
      change (2 ^ 2 * (3 ^ 2 * (13 ^ 2)) : ℕ).divisors.card = 27
      exact (((by decide : Nat.Coprime (2 ^ 2) (3 ^ 2 * (13 ^ 2))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) ((((by decide : Nat.Coprime (3 ^ 2) (13 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime13 2))))))
    rw [hcount, count5040]
    decide +kernel
  · refine ⟨5040, by decide, by decide, ?_⟩
    have hcount : (79 ^ 2 : ℕ).divisors.card = 3 := by
      change (79 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime79 2
    rw [hcount, count5040]
    decide +kernel
  · refine ⟨5040, by decide, by decide, ?_⟩
    have hcount : (80 ^ 2 : ℕ).divisors.card = 27 := by
      change (2 ^ 8 * (5 ^ 2) : ℕ).divisors.card = 27
      exact (((by decide : Nat.Coprime (2 ^ 8) (5 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 8) (cardDivisorsPrimePow prime5 2)))
    rw [hcount, count5040]
    decide +kernel
  · refine ⟨5040, by decide, by decide, ?_⟩
    have hcount : (81 ^ 2 : ℕ).divisors.card = 9 := by
      change (3 ^ 8 : ℕ).divisors.card = 9
      exact cardDivisorsPrimePow prime3 8
    rw [hcount, count5040]
    decide +kernel
  · refine ⟨5040, by decide, by decide, ?_⟩
    have hcount : (82 ^ 2 : ℕ).divisors.card = 9 := by
      change (2 ^ 2 * (41 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (2 ^ 2) (41 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) (cardDivisorsPrimePow prime41 2)))
    rw [hcount, count5040]
    decide +kernel
  · refine ⟨5040, by decide, by decide, ?_⟩
    have hcount : (83 ^ 2 : ℕ).divisors.card = 3 := by
      change (83 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime83 2
    rw [hcount, count5040]
    decide +kernel
  · refine ⟨5040, by decide, by decide, ?_⟩
    have hcount : (84 ^ 2 : ℕ).divisors.card = 45 := by
      change (2 ^ 4 * (3 ^ 2 * (7 ^ 2)) : ℕ).divisors.card = 45
      exact (((by decide : Nat.Coprime (2 ^ 4) (3 ^ 2 * (7 ^ 2))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 4) ((((by decide : Nat.Coprime (3 ^ 2) (7 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime7 2))))))
    rw [hcount, count5040]
    decide +kernel
  · refine ⟨5040, by decide, by decide, ?_⟩
    have hcount : (85 ^ 2 : ℕ).divisors.card = 9 := by
      change (5 ^ 2 * (17 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (5 ^ 2) (17 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 2) (cardDivisorsPrimePow prime17 2)))
    rw [hcount, count5040]
    decide +kernel
  · refine ⟨5040, by decide, by decide, ?_⟩
    have hcount : (86 ^ 2 : ℕ).divisors.card = 9 := by
      change (2 ^ 2 * (43 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (2 ^ 2) (43 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) (cardDivisorsPrimePow prime43 2)))
    rw [hcount, count5040]
    decide +kernel
  · refine ⟨7560, by decide, by decide, ?_⟩
    have hcount : (87 ^ 2 : ℕ).divisors.card = 9 := by
      change (3 ^ 2 * (29 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (3 ^ 2) (29 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime29 2)))
    rw [hcount, count7560]
    decide +kernel
  · refine ⟨7560, by decide, by decide, ?_⟩
    have hcount : (88 ^ 2 : ℕ).divisors.card = 21 := by
      change (2 ^ 6 * (11 ^ 2) : ℕ).divisors.card = 21
      exact (((by decide : Nat.Coprime (2 ^ 6) (11 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 6) (cardDivisorsPrimePow prime11 2)))
    rw [hcount, count7560]
    decide +kernel
  · refine ⟨7560, by decide, by decide, ?_⟩
    have hcount : (89 ^ 2 : ℕ).divisors.card = 3 := by
      change (89 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime89 2
    rw [hcount, count7560]
    decide +kernel
  · refine ⟨7560, by decide, by decide, ?_⟩
    have hcount : (90 ^ 2 : ℕ).divisors.card = 45 := by
      change (2 ^ 2 * (3 ^ 4 * (5 ^ 2)) : ℕ).divisors.card = 45
      exact (((by decide : Nat.Coprime (2 ^ 2) (3 ^ 4 * (5 ^ 2))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) ((((by decide : Nat.Coprime (3 ^ 4) (5 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 4) (cardDivisorsPrimePow prime5 2))))))
    rw [hcount, count7560]
    decide +kernel
  · refine ⟨7560, by decide, by decide, ?_⟩
    have hcount : (91 ^ 2 : ℕ).divisors.card = 9 := by
      change (7 ^ 2 * (13 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (7 ^ 2) (13 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime7 2) (cardDivisorsPrimePow prime13 2)))
    rw [hcount, count7560]
    decide +kernel
  · refine ⟨7560, by decide, by decide, ?_⟩
    have hcount : (92 ^ 2 : ℕ).divisors.card = 15 := by
      change (2 ^ 4 * (23 ^ 2) : ℕ).divisors.card = 15
      exact (((by decide : Nat.Coprime (2 ^ 4) (23 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 4) (cardDivisorsPrimePow prime23 2)))
    rw [hcount, count7560]
    decide +kernel
  · refine ⟨7560, by decide, by decide, ?_⟩
    have hcount : (93 ^ 2 : ℕ).divisors.card = 9 := by
      change (3 ^ 2 * (31 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (3 ^ 2) (31 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime31 2)))
    rw [hcount, count7560]
    decide +kernel
  · refine ⟨7560, by decide, by decide, ?_⟩
    have hcount : (94 ^ 2 : ℕ).divisors.card = 9 := by
      change (2 ^ 2 * (47 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (2 ^ 2) (47 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) (cardDivisorsPrimePow prime47 2)))
    rw [hcount, count7560]
    decide +kernel
  · refine ⟨7560, by decide, by decide, ?_⟩
    have hcount : (95 ^ 2 : ℕ).divisors.card = 9 := by
      change (5 ^ 2 * (19 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (5 ^ 2) (19 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 2) (cardDivisorsPrimePow prime19 2)))
    rw [hcount, count7560]
    decide +kernel
  · refine ⟨7560, by decide, by decide, ?_⟩
    have hcount : (96 ^ 2 : ℕ).divisors.card = 33 := by
      change (2 ^ 10 * (3 ^ 2) : ℕ).divisors.card = 33
      exact (((by decide : Nat.Coprime (2 ^ 10) (3 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 10) (cardDivisorsPrimePow prime3 2)))
    rw [hcount, count7560]
    decide +kernel
  · refine ⟨9240, by decide, by decide, ?_⟩
    have hcount : (97 ^ 2 : ℕ).divisors.card = 3 := by
      change (97 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime97 2
    rw [hcount, count9240]
    decide +kernel
  · refine ⟨9240, by decide, by decide, ?_⟩
    have hcount : (98 ^ 2 : ℕ).divisors.card = 15 := by
      change (2 ^ 2 * (7 ^ 4) : ℕ).divisors.card = 15
      exact (((by decide : Nat.Coprime (2 ^ 2) (7 ^ 4)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) (cardDivisorsPrimePow prime7 4)))
    rw [hcount, count9240]
    decide +kernel
  · refine ⟨9240, by decide, by decide, ?_⟩
    have hcount : (99 ^ 2 : ℕ).divisors.card = 15 := by
      change (3 ^ 4 * (11 ^ 2) : ℕ).divisors.card = 15
      exact (((by decide : Nat.Coprime (3 ^ 4) (11 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 4) (cardDivisorsPrimePow prime11 2)))
    rw [hcount, count9240]
    decide +kernel
  · refine ⟨9240, by decide, by decide, ?_⟩
    have hcount : (100 ^ 2 : ℕ).divisors.card = 25 := by
      change (2 ^ 4 * (5 ^ 4) : ℕ).divisors.card = 25
      exact (((by decide : Nat.Coprime (2 ^ 4) (5 ^ 4)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 4) (cardDivisorsPrimePow prime5 4)))
    rw [hcount, count9240]
    decide +kernel
  · refine ⟨10080, by decide, by decide, ?_⟩
    have hcount : (101 ^ 2 : ℕ).divisors.card = 3 := by
      change (101 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime101 2
    rw [hcount, count10080]
    decide +kernel
  · refine ⟨10080, by decide, by decide, ?_⟩
    have hcount : (102 ^ 2 : ℕ).divisors.card = 27 := by
      change (2 ^ 2 * (3 ^ 2 * (17 ^ 2)) : ℕ).divisors.card = 27
      exact (((by decide : Nat.Coprime (2 ^ 2) (3 ^ 2 * (17 ^ 2))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) ((((by decide : Nat.Coprime (3 ^ 2) (17 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime17 2))))))
    rw [hcount, count10080]
    decide +kernel
  · refine ⟨10080, by decide, by decide, ?_⟩
    have hcount : (103 ^ 2 : ℕ).divisors.card = 3 := by
      change (103 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime103 2
    rw [hcount, count10080]
    decide +kernel
  · refine ⟨10080, by decide, by decide, ?_⟩
    have hcount : (104 ^ 2 : ℕ).divisors.card = 21 := by
      change (2 ^ 6 * (13 ^ 2) : ℕ).divisors.card = 21
      exact (((by decide : Nat.Coprime (2 ^ 6) (13 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 6) (cardDivisorsPrimePow prime13 2)))
    rw [hcount, count10080]
    decide +kernel
  · refine ⟨10080, by decide, by decide, ?_⟩
    have hcount : (105 ^ 2 : ℕ).divisors.card = 27 := by
      change (3 ^ 2 * (5 ^ 2 * (7 ^ 2)) : ℕ).divisors.card = 27
      exact (((by decide : Nat.Coprime (3 ^ 2) (5 ^ 2 * (7 ^ 2))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) ((((by decide : Nat.Coprime (5 ^ 2) (7 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 2) (cardDivisorsPrimePow prime7 2))))))
    rw [hcount, count10080]
    decide +kernel
  · refine ⟨10080, by decide, by decide, ?_⟩
    have hcount : (106 ^ 2 : ℕ).divisors.card = 9 := by
      change (2 ^ 2 * (53 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (2 ^ 2) (53 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) (cardDivisorsPrimePow prime53 2)))
    rw [hcount, count10080]
    decide +kernel
  · refine ⟨10080, by decide, by decide, ?_⟩
    have hcount : (107 ^ 2 : ℕ).divisors.card = 3 := by
      change (107 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime107 2
    rw [hcount, count10080]
    decide +kernel
  · refine ⟨10080, by decide, by decide, ?_⟩
    have hcount : (108 ^ 2 : ℕ).divisors.card = 35 := by
      change (2 ^ 4 * (3 ^ 6) : ℕ).divisors.card = 35
      exact (((by decide : Nat.Coprime (2 ^ 4) (3 ^ 6)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 4) (cardDivisorsPrimePow prime3 6)))
    rw [hcount, count10080]
    decide +kernel
  · refine ⟨10080, by decide, by decide, ?_⟩
    have hcount : (109 ^ 2 : ℕ).divisors.card = 3 := by
      change (109 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime109 2
    rw [hcount, count10080]
    decide +kernel
  · refine ⟨10080, by decide, by decide, ?_⟩
    have hcount : (110 ^ 2 : ℕ).divisors.card = 27 := by
      change (2 ^ 2 * (5 ^ 2 * (11 ^ 2)) : ℕ).divisors.card = 27
      exact (((by decide : Nat.Coprime (2 ^ 2) (5 ^ 2 * (11 ^ 2))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) ((((by decide : Nat.Coprime (5 ^ 2) (11 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 2) (cardDivisorsPrimePow prime11 2))))))
    rw [hcount, count10080]
    decide +kernel
  · refine ⟨10080, by decide, by decide, ?_⟩
    have hcount : (111 ^ 2 : ℕ).divisors.card = 9 := by
      change (3 ^ 2 * (37 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (3 ^ 2) (37 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime37 2)))
    rw [hcount, count10080]
    decide +kernel
  · refine ⟨10080, by decide, by decide, ?_⟩
    have hcount : (112 ^ 2 : ℕ).divisors.card = 27 := by
      change (2 ^ 8 * (7 ^ 2) : ℕ).divisors.card = 27
      exact (((by decide : Nat.Coprime (2 ^ 8) (7 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 8) (cardDivisorsPrimePow prime7 2)))
    rw [hcount, count10080]
    decide +kernel
  · refine ⟨12600, by decide, by decide, ?_⟩
    have hcount : (113 ^ 2 : ℕ).divisors.card = 3 := by
      change (113 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime113 2
    rw [hcount, count12600]
    decide +kernel
  · refine ⟨12600, by decide, by decide, ?_⟩
    have hcount : (114 ^ 2 : ℕ).divisors.card = 27 := by
      change (2 ^ 2 * (3 ^ 2 * (19 ^ 2)) : ℕ).divisors.card = 27
      exact (((by decide : Nat.Coprime (2 ^ 2) (3 ^ 2 * (19 ^ 2))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) ((((by decide : Nat.Coprime (3 ^ 2) (19 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime19 2))))))
    rw [hcount, count12600]
    decide +kernel
  · refine ⟨12600, by decide, by decide, ?_⟩
    have hcount : (115 ^ 2 : ℕ).divisors.card = 9 := by
      change (5 ^ 2 * (23 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (5 ^ 2) (23 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 2) (cardDivisorsPrimePow prime23 2)))
    rw [hcount, count12600]
    decide +kernel
  · refine ⟨12600, by decide, by decide, ?_⟩
    have hcount : (116 ^ 2 : ℕ).divisors.card = 15 := by
      change (2 ^ 4 * (29 ^ 2) : ℕ).divisors.card = 15
      exact (((by decide : Nat.Coprime (2 ^ 4) (29 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 4) (cardDivisorsPrimePow prime29 2)))
    rw [hcount, count12600]
    decide +kernel
  · refine ⟨12600, by decide, by decide, ?_⟩
    have hcount : (117 ^ 2 : ℕ).divisors.card = 15 := by
      change (3 ^ 4 * (13 ^ 2) : ℕ).divisors.card = 15
      exact (((by decide : Nat.Coprime (3 ^ 4) (13 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 4) (cardDivisorsPrimePow prime13 2)))
    rw [hcount, count12600]
    decide +kernel
  · refine ⟨13860, by decide, by decide, ?_⟩
    have hcount : (118 ^ 2 : ℕ).divisors.card = 9 := by
      change (2 ^ 2 * (59 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (2 ^ 2) (59 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) (cardDivisorsPrimePow prime59 2)))
    rw [hcount, count13860]
    decide +kernel
  · refine ⟨13860, by decide, by decide, ?_⟩
    have hcount : (119 ^ 2 : ℕ).divisors.card = 9 := by
      change (7 ^ 2 * (17 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (7 ^ 2) (17 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime7 2) (cardDivisorsPrimePow prime17 2)))
    rw [hcount, count13860]
    decide +kernel
  · refine ⟨13860, by decide, by decide, ?_⟩
    have hcount : (120 ^ 2 : ℕ).divisors.card = 63 := by
      change (2 ^ 6 * (3 ^ 2 * (5 ^ 2)) : ℕ).divisors.card = 63
      exact (((by decide : Nat.Coprime (2 ^ 6) (3 ^ 2 * (5 ^ 2))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 6) ((((by decide : Nat.Coprime (3 ^ 2) (5 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime5 2))))))
    rw [hcount, count13860]
    decide +kernel
  · refine ⟨13860, by decide, by decide, ?_⟩
    have hcount : (121 ^ 2 : ℕ).divisors.card = 5 := by
      change (11 ^ 4 : ℕ).divisors.card = 5
      exact cardDivisorsPrimePow prime11 4
    rw [hcount, count13860]
    decide +kernel
  · refine ⟨13860, by decide, by decide, ?_⟩
    have hcount : (122 ^ 2 : ℕ).divisors.card = 9 := by
      change (2 ^ 2 * (61 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (2 ^ 2) (61 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) (cardDivisorsPrimePow prime61 2)))
    rw [hcount, count13860]
    decide +kernel
  · refine ⟨15120, by decide, by decide, ?_⟩
    have hcount : (123 ^ 2 : ℕ).divisors.card = 9 := by
      change (3 ^ 2 * (41 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (3 ^ 2) (41 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime41 2)))
    rw [hcount, count15120]
    decide +kernel
  · refine ⟨15120, by decide, by decide, ?_⟩
    have hcount : (124 ^ 2 : ℕ).divisors.card = 15 := by
      change (2 ^ 4 * (31 ^ 2) : ℕ).divisors.card = 15
      exact (((by decide : Nat.Coprime (2 ^ 4) (31 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 4) (cardDivisorsPrimePow prime31 2)))
    rw [hcount, count15120]
    decide +kernel
  · refine ⟨15120, by decide, by decide, ?_⟩
    have hcount : (125 ^ 2 : ℕ).divisors.card = 7 := by
      change (5 ^ 6 : ℕ).divisors.card = 7
      exact cardDivisorsPrimePow prime5 6
    rw [hcount, count15120]
    decide +kernel
  · refine ⟨15120, by decide, by decide, ?_⟩
    have hcount : (126 ^ 2 : ℕ).divisors.card = 45 := by
      change (2 ^ 2 * (3 ^ 4 * (7 ^ 2)) : ℕ).divisors.card = 45
      exact (((by decide : Nat.Coprime (2 ^ 2) (3 ^ 4 * (7 ^ 2))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) ((((by decide : Nat.Coprime (3 ^ 4) (7 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 4) (cardDivisorsPrimePow prime7 2))))))
    rw [hcount, count15120]
    decide +kernel
  · refine ⟨15120, by decide, by decide, ?_⟩
    have hcount : (127 ^ 2 : ℕ).divisors.card = 3 := by
      change (127 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime127 2
    rw [hcount, count15120]
    decide +kernel
  · refine ⟨15120, by decide, by decide, ?_⟩
    have hcount : (128 ^ 2 : ℕ).divisors.card = 15 := by
      change (2 ^ 14 : ℕ).divisors.card = 15
      exact cardDivisorsPrimePow prime2 14
    rw [hcount, count15120]
    decide +kernel
  · refine ⟨15120, by decide, by decide, ?_⟩
    have hcount : (129 ^ 2 : ℕ).divisors.card = 9 := by
      change (3 ^ 2 * (43 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (3 ^ 2) (43 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime43 2)))
    rw [hcount, count15120]
    decide +kernel
  · refine ⟨15120, by decide, by decide, ?_⟩
    have hcount : (130 ^ 2 : ℕ).divisors.card = 27 := by
      change (2 ^ 2 * (5 ^ 2 * (13 ^ 2)) : ℕ).divisors.card = 27
      exact (((by decide : Nat.Coprime (2 ^ 2) (5 ^ 2 * (13 ^ 2))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) ((((by decide : Nat.Coprime (5 ^ 2) (13 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 2) (cardDivisorsPrimePow prime13 2))))))
    rw [hcount, count15120]
    decide +kernel
  · refine ⟨15120, by decide, by decide, ?_⟩
    have hcount : (131 ^ 2 : ℕ).divisors.card = 3 := by
      change (131 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime131 2
    rw [hcount, count15120]
    decide +kernel
  · refine ⟨15120, by decide, by decide, ?_⟩
    have hcount : (132 ^ 2 : ℕ).divisors.card = 45 := by
      change (2 ^ 4 * (3 ^ 2 * (11 ^ 2)) : ℕ).divisors.card = 45
      exact (((by decide : Nat.Coprime (2 ^ 4) (3 ^ 2 * (11 ^ 2))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 4) ((((by decide : Nat.Coprime (3 ^ 2) (11 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime11 2))))))
    rw [hcount, count15120]
    decide +kernel
  · refine ⟨15120, by decide, by decide, ?_⟩
    have hcount : (133 ^ 2 : ℕ).divisors.card = 9 := by
      change (7 ^ 2 * (19 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (7 ^ 2) (19 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime7 2) (cardDivisorsPrimePow prime19 2)))
    rw [hcount, count15120]
    decide +kernel
  · refine ⟨15120, by decide, by decide, ?_⟩
    have hcount : (134 ^ 2 : ℕ).divisors.card = 9 := by
      change (2 ^ 2 * (67 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (2 ^ 2) (67 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) (cardDivisorsPrimePow prime67 2)))
    rw [hcount, count15120]
    decide +kernel
  · refine ⟨15120, by decide, by decide, ?_⟩
    have hcount : (135 ^ 2 : ℕ).divisors.card = 21 := by
      change (3 ^ 6 * (5 ^ 2) : ℕ).divisors.card = 21
      exact (((by decide : Nat.Coprime (3 ^ 6) (5 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 6) (cardDivisorsPrimePow prime5 2)))
    rw [hcount, count15120]
    decide +kernel
  · refine ⟨18480, by decide, by decide, ?_⟩
    have hcount : (136 ^ 2 : ℕ).divisors.card = 21 := by
      change (2 ^ 6 * (17 ^ 2) : ℕ).divisors.card = 21
      exact (((by decide : Nat.Coprime (2 ^ 6) (17 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 6) (cardDivisorsPrimePow prime17 2)))
    rw [hcount, count18480]
    decide +kernel
  · refine ⟨18480, by decide, by decide, ?_⟩
    have hcount : (137 ^ 2 : ℕ).divisors.card = 3 := by
      change (137 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime137 2
    rw [hcount, count18480]
    decide +kernel
  · refine ⟨18480, by decide, by decide, ?_⟩
    have hcount : (138 ^ 2 : ℕ).divisors.card = 27 := by
      change (2 ^ 2 * (3 ^ 2 * (23 ^ 2)) : ℕ).divisors.card = 27
      exact (((by decide : Nat.Coprime (2 ^ 2) (3 ^ 2 * (23 ^ 2))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) ((((by decide : Nat.Coprime (3 ^ 2) (23 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime23 2))))))
    rw [hcount, count18480]
    decide +kernel
  · refine ⟨18480, by decide, by decide, ?_⟩
    have hcount : (139 ^ 2 : ℕ).divisors.card = 3 := by
      change (139 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime139 2
    rw [hcount, count18480]
    decide +kernel
  · refine ⟨18480, by decide, by decide, ?_⟩
    have hcount : (140 ^ 2 : ℕ).divisors.card = 45 := by
      change (2 ^ 4 * (5 ^ 2 * (7 ^ 2)) : ℕ).divisors.card = 45
      exact (((by decide : Nat.Coprime (2 ^ 4) (5 ^ 2 * (7 ^ 2))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 4) ((((by decide : Nat.Coprime (5 ^ 2) (7 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 2) (cardDivisorsPrimePow prime7 2))))))
    rw [hcount, count18480]
    decide +kernel
  · refine ⟨18480, by decide, by decide, ?_⟩
    have hcount : (141 ^ 2 : ℕ).divisors.card = 9 := by
      change (3 ^ 2 * (47 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (3 ^ 2) (47 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime47 2)))
    rw [hcount, count18480]
    decide +kernel
  · refine ⟨20160, by decide, by decide, ?_⟩
    have hcount : (142 ^ 2 : ℕ).divisors.card = 9 := by
      change (2 ^ 2 * (71 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (2 ^ 2) (71 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) (cardDivisorsPrimePow prime71 2)))
    rw [hcount, count20160]
    decide +kernel
  · refine ⟨20160, by decide, by decide, ?_⟩
    have hcount : (143 ^ 2 : ℕ).divisors.card = 9 := by
      change (11 ^ 2 * (13 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (11 ^ 2) (13 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime11 2) (cardDivisorsPrimePow prime13 2)))
    rw [hcount, count20160]
    decide +kernel
  · refine ⟨20160, by decide, by decide, ?_⟩
    have hcount : (144 ^ 2 : ℕ).divisors.card = 45 := by
      change (2 ^ 8 * (3 ^ 4) : ℕ).divisors.card = 45
      exact (((by decide : Nat.Coprime (2 ^ 8) (3 ^ 4)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 8) (cardDivisorsPrimePow prime3 4)))
    rw [hcount, count20160]
    decide +kernel
  · refine ⟨20160, by decide, by decide, ?_⟩
    have hcount : (145 ^ 2 : ℕ).divisors.card = 9 := by
      change (5 ^ 2 * (29 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (5 ^ 2) (29 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 2) (cardDivisorsPrimePow prime29 2)))
    rw [hcount, count20160]
    decide +kernel
  · refine ⟨20160, by decide, by decide, ?_⟩
    have hcount : (146 ^ 2 : ℕ).divisors.card = 9 := by
      change (2 ^ 2 * (73 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (2 ^ 2) (73 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) (cardDivisorsPrimePow prime73 2)))
    rw [hcount, count20160]
    decide +kernel
  · refine ⟨20160, by decide, by decide, ?_⟩
    have hcount : (147 ^ 2 : ℕ).divisors.card = 15 := by
      change (3 ^ 2 * (7 ^ 4) : ℕ).divisors.card = 15
      exact (((by decide : Nat.Coprime (3 ^ 2) (7 ^ 4)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime7 4)))
    rw [hcount, count20160]
    decide +kernel
  · refine ⟨20160, by decide, by decide, ?_⟩
    have hcount : (148 ^ 2 : ℕ).divisors.card = 15 := by
      change (2 ^ 4 * (37 ^ 2) : ℕ).divisors.card = 15
      exact (((by decide : Nat.Coprime (2 ^ 4) (37 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 4) (cardDivisorsPrimePow prime37 2)))
    rw [hcount, count20160]
    decide +kernel
  · refine ⟨20160, by decide, by decide, ?_⟩
    have hcount : (149 ^ 2 : ℕ).divisors.card = 3 := by
      change (149 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime149 2
    rw [hcount, count20160]
    decide +kernel
  · refine ⟨20160, by decide, by decide, ?_⟩
    have hcount : (150 ^ 2 : ℕ).divisors.card = 45 := by
      change (2 ^ 2 * (3 ^ 2 * (5 ^ 4)) : ℕ).divisors.card = 45
      exact (((by decide : Nat.Coprime (2 ^ 2) (3 ^ 2 * (5 ^ 4))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) ((((by decide : Nat.Coprime (3 ^ 2) (5 ^ 4)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime5 4))))))
    rw [hcount, count20160]
    decide +kernel
  · refine ⟨20160, by decide, by decide, ?_⟩
    have hcount : (151 ^ 2 : ℕ).divisors.card = 3 := by
      change (151 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime151 2
    rw [hcount, count20160]
    decide +kernel
  · refine ⟨20160, by decide, by decide, ?_⟩
    have hcount : (152 ^ 2 : ℕ).divisors.card = 21 := by
      change (2 ^ 6 * (19 ^ 2) : ℕ).divisors.card = 21
      exact (((by decide : Nat.Coprime (2 ^ 6) (19 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 6) (cardDivisorsPrimePow prime19 2)))
    rw [hcount, count20160]
    decide +kernel
  · refine ⟨20160, by decide, by decide, ?_⟩
    have hcount : (153 ^ 2 : ℕ).divisors.card = 15 := by
      change (3 ^ 4 * (17 ^ 2) : ℕ).divisors.card = 15
      exact (((by decide : Nat.Coprime (3 ^ 4) (17 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 4) (cardDivisorsPrimePow prime17 2)))
    rw [hcount, count20160]
    decide +kernel
  · refine ⟨20160, by decide, by decide, ?_⟩
    have hcount : (154 ^ 2 : ℕ).divisors.card = 27 := by
      change (2 ^ 2 * (7 ^ 2 * (11 ^ 2)) : ℕ).divisors.card = 27
      exact (((by decide : Nat.Coprime (2 ^ 2) (7 ^ 2 * (11 ^ 2))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) ((((by decide : Nat.Coprime (7 ^ 2) (11 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime7 2) (cardDivisorsPrimePow prime11 2))))))
    rw [hcount, count20160]
    decide +kernel
  · refine ⟨20160, by decide, by decide, ?_⟩
    have hcount : (155 ^ 2 : ℕ).divisors.card = 9 := by
      change (5 ^ 2 * (31 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (5 ^ 2) (31 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 2) (cardDivisorsPrimePow prime31 2)))
    rw [hcount, count20160]
    decide +kernel
  · refine ⟨20160, by decide, by decide, ?_⟩
    have hcount : (156 ^ 2 : ℕ).divisors.card = 45 := by
      change (2 ^ 4 * (3 ^ 2 * (13 ^ 2)) : ℕ).divisors.card = 45
      exact (((by decide : Nat.Coprime (2 ^ 4) (3 ^ 2 * (13 ^ 2))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 4) ((((by decide : Nat.Coprime (3 ^ 2) (13 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime13 2))))))
    rw [hcount, count20160]
    decide +kernel
  · refine ⟨20160, by decide, by decide, ?_⟩
    have hcount : (157 ^ 2 : ℕ).divisors.card = 3 := by
      change (157 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime157 2
    rw [hcount, count20160]
    decide +kernel
  · refine ⟨20160, by decide, by decide, ?_⟩
    have hcount : (158 ^ 2 : ℕ).divisors.card = 9 := by
      change (2 ^ 2 * (79 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (2 ^ 2) (79 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) (cardDivisorsPrimePow prime79 2)))
    rw [hcount, count20160]
    decide +kernel
  · refine ⟨25200, by decide, by decide, ?_⟩
    have hcount : (159 ^ 2 : ℕ).divisors.card = 9 := by
      change (3 ^ 2 * (53 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (3 ^ 2) (53 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime53 2)))
    rw [hcount, count25200]
    decide +kernel
  · refine ⟨25200, by decide, by decide, ?_⟩
    have hcount : (160 ^ 2 : ℕ).divisors.card = 33 := by
      change (2 ^ 10 * (5 ^ 2) : ℕ).divisors.card = 33
      exact (((by decide : Nat.Coprime (2 ^ 10) (5 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 10) (cardDivisorsPrimePow prime5 2)))
    rw [hcount, count25200]
    decide +kernel
  · refine ⟨25200, by decide, by decide, ?_⟩
    have hcount : (161 ^ 2 : ℕ).divisors.card = 9 := by
      change (7 ^ 2 * (23 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (7 ^ 2) (23 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime7 2) (cardDivisorsPrimePow prime23 2)))
    rw [hcount, count25200]
    decide +kernel
  · refine ⟨25200, by decide, by decide, ?_⟩
    have hcount : (162 ^ 2 : ℕ).divisors.card = 27 := by
      change (2 ^ 2 * (3 ^ 8) : ℕ).divisors.card = 27
      exact (((by decide : Nat.Coprime (2 ^ 2) (3 ^ 8)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) (cardDivisorsPrimePow prime3 8)))
    rw [hcount, count25200]
    decide +kernel
  · refine ⟨25200, by decide, by decide, ?_⟩
    have hcount : (163 ^ 2 : ℕ).divisors.card = 3 := by
      change (163 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime163 2
    rw [hcount, count25200]
    decide +kernel
  · refine ⟨25200, by decide, by decide, ?_⟩
    have hcount : (164 ^ 2 : ℕ).divisors.card = 15 := by
      change (2 ^ 4 * (41 ^ 2) : ℕ).divisors.card = 15
      exact (((by decide : Nat.Coprime (2 ^ 4) (41 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 4) (cardDivisorsPrimePow prime41 2)))
    rw [hcount, count25200]
    decide +kernel
  · refine ⟨25200, by decide, by decide, ?_⟩
    have hcount : (165 ^ 2 : ℕ).divisors.card = 27 := by
      change (3 ^ 2 * (5 ^ 2 * (11 ^ 2)) : ℕ).divisors.card = 27
      exact (((by decide : Nat.Coprime (3 ^ 2) (5 ^ 2 * (11 ^ 2))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) ((((by decide : Nat.Coprime (5 ^ 2) (11 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 2) (cardDivisorsPrimePow prime11 2))))))
    rw [hcount, count25200]
    decide +kernel
  · refine ⟨25200, by decide, by decide, ?_⟩
    have hcount : (166 ^ 2 : ℕ).divisors.card = 9 := by
      change (2 ^ 2 * (83 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (2 ^ 2) (83 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) (cardDivisorsPrimePow prime83 2)))
    rw [hcount, count25200]
    decide +kernel
  · refine ⟨27720, by decide, by decide, ?_⟩
    have hcount : (167 ^ 2 : ℕ).divisors.card = 3 := by
      change (167 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime167 2
    rw [hcount, count27720]
    decide +kernel
  · refine ⟨27720, by decide, by decide, ?_⟩
    have hcount : (168 ^ 2 : ℕ).divisors.card = 63 := by
      change (2 ^ 6 * (3 ^ 2 * (7 ^ 2)) : ℕ).divisors.card = 63
      exact (((by decide : Nat.Coprime (2 ^ 6) (3 ^ 2 * (7 ^ 2))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 6) ((((by decide : Nat.Coprime (3 ^ 2) (7 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime7 2))))))
    rw [hcount, count27720]
    decide +kernel
  · refine ⟨27720, by decide, by decide, ?_⟩
    have hcount : (169 ^ 2 : ℕ).divisors.card = 5 := by
      change (13 ^ 4 : ℕ).divisors.card = 5
      exact cardDivisorsPrimePow prime13 4
    rw [hcount, count27720]
    decide +kernel
  · refine ⟨27720, by decide, by decide, ?_⟩
    have hcount : (170 ^ 2 : ℕ).divisors.card = 27 := by
      change (2 ^ 2 * (5 ^ 2 * (17 ^ 2)) : ℕ).divisors.card = 27
      exact (((by decide : Nat.Coprime (2 ^ 2) (5 ^ 2 * (17 ^ 2))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) ((((by decide : Nat.Coprime (5 ^ 2) (17 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 2) (cardDivisorsPrimePow prime17 2))))))
    rw [hcount, count27720]
    decide +kernel
  · refine ⟨27720, by decide, by decide, ?_⟩
    have hcount : (171 ^ 2 : ℕ).divisors.card = 15 := by
      change (3 ^ 4 * (19 ^ 2) : ℕ).divisors.card = 15
      exact (((by decide : Nat.Coprime (3 ^ 4) (19 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 4) (cardDivisorsPrimePow prime19 2)))
    rw [hcount, count27720]
    decide +kernel
  · refine ⟨27720, by decide, by decide, ?_⟩
    have hcount : (172 ^ 2 : ℕ).divisors.card = 15 := by
      change (2 ^ 4 * (43 ^ 2) : ℕ).divisors.card = 15
      exact (((by decide : Nat.Coprime (2 ^ 4) (43 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 4) (cardDivisorsPrimePow prime43 2)))
    rw [hcount, count27720]
    decide +kernel
  · refine ⟨27720, by decide, by decide, ?_⟩
    have hcount : (173 ^ 2 : ℕ).divisors.card = 3 := by
      change (173 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime173 2
    rw [hcount, count27720]
    decide +kernel
  · refine ⟨30240, by decide, by decide, ?_⟩
    have hcount : (174 ^ 2 : ℕ).divisors.card = 27 := by
      change (2 ^ 2 * (3 ^ 2 * (29 ^ 2)) : ℕ).divisors.card = 27
      exact (((by decide : Nat.Coprime (2 ^ 2) (3 ^ 2 * (29 ^ 2))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) ((((by decide : Nat.Coprime (3 ^ 2) (29 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime29 2))))))
    rw [hcount, count30240]
    decide +kernel
  · refine ⟨30240, by decide, by decide, ?_⟩
    have hcount : (175 ^ 2 : ℕ).divisors.card = 15 := by
      change (5 ^ 4 * (7 ^ 2) : ℕ).divisors.card = 15
      exact (((by decide : Nat.Coprime (5 ^ 4) (7 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 4) (cardDivisorsPrimePow prime7 2)))
    rw [hcount, count30240]
    decide +kernel
  · refine ⟨30240, by decide, by decide, ?_⟩
    have hcount : (176 ^ 2 : ℕ).divisors.card = 27 := by
      change (2 ^ 8 * (11 ^ 2) : ℕ).divisors.card = 27
      exact (((by decide : Nat.Coprime (2 ^ 8) (11 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 8) (cardDivisorsPrimePow prime11 2)))
    rw [hcount, count30240]
    decide +kernel
  · refine ⟨30240, by decide, by decide, ?_⟩
    have hcount : (177 ^ 2 : ℕ).divisors.card = 9 := by
      change (3 ^ 2 * (59 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (3 ^ 2) (59 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime59 2)))
    rw [hcount, count30240]
    decide +kernel
  · refine ⟨30240, by decide, by decide, ?_⟩
    have hcount : (178 ^ 2 : ℕ).divisors.card = 9 := by
      change (2 ^ 2 * (89 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (2 ^ 2) (89 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) (cardDivisorsPrimePow prime89 2)))
    rw [hcount, count30240]
    decide +kernel
  · refine ⟨30240, by decide, by decide, ?_⟩
    have hcount : (179 ^ 2 : ℕ).divisors.card = 3 := by
      change (179 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime179 2
    rw [hcount, count30240]
    decide +kernel
  · refine ⟨30240, by decide, by decide, ?_⟩
    have hcount : (180 ^ 2 : ℕ).divisors.card = 75 := by
      change (2 ^ 4 * (3 ^ 4 * (5 ^ 2)) : ℕ).divisors.card = 75
      exact (((by decide : Nat.Coprime (2 ^ 4) (3 ^ 4 * (5 ^ 2))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 4) ((((by decide : Nat.Coprime (3 ^ 4) (5 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 4) (cardDivisorsPrimePow prime5 2))))))
    rw [hcount, count30240]
    decide +kernel
  · refine ⟨32760, by decide, by decide, ?_⟩
    have hcount : (181 ^ 2 : ℕ).divisors.card = 3 := by
      change (181 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime181 2
    rw [hcount, count32760]
    decide +kernel
  · refine ⟨32760, by decide, by decide, ?_⟩
    have hcount : (182 ^ 2 : ℕ).divisors.card = 27 := by
      change (2 ^ 2 * (7 ^ 2 * (13 ^ 2)) : ℕ).divisors.card = 27
      exact (((by decide : Nat.Coprime (2 ^ 2) (7 ^ 2 * (13 ^ 2))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) ((((by decide : Nat.Coprime (7 ^ 2) (13 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime7 2) (cardDivisorsPrimePow prime13 2))))))
    rw [hcount, count32760]
    decide +kernel
  · refine ⟨32760, by decide, by decide, ?_⟩
    have hcount : (183 ^ 2 : ℕ).divisors.card = 9 := by
      change (3 ^ 2 * (61 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (3 ^ 2) (61 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime61 2)))
    rw [hcount, count32760]
    decide +kernel
  · refine ⟨32760, by decide, by decide, ?_⟩
    have hcount : (184 ^ 2 : ℕ).divisors.card = 21 := by
      change (2 ^ 6 * (23 ^ 2) : ℕ).divisors.card = 21
      exact (((by decide : Nat.Coprime (2 ^ 6) (23 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 6) (cardDivisorsPrimePow prime23 2)))
    rw [hcount, count32760]
    decide +kernel
  · refine ⟨32760, by decide, by decide, ?_⟩
    have hcount : (185 ^ 2 : ℕ).divisors.card = 9 := by
      change (5 ^ 2 * (37 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (5 ^ 2) (37 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 2) (cardDivisorsPrimePow prime37 2)))
    rw [hcount, count32760]
    decide +kernel
  · refine ⟨32760, by decide, by decide, ?_⟩
    have hcount : (186 ^ 2 : ℕ).divisors.card = 27 := by
      change (2 ^ 2 * (3 ^ 2 * (31 ^ 2)) : ℕ).divisors.card = 27
      exact (((by decide : Nat.Coprime (2 ^ 2) (3 ^ 2 * (31 ^ 2))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) ((((by decide : Nat.Coprime (3 ^ 2) (31 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime31 2))))))
    rw [hcount, count32760]
    decide +kernel
  · refine ⟨32760, by decide, by decide, ?_⟩
    have hcount : (187 ^ 2 : ℕ).divisors.card = 9 := by
      change (11 ^ 2 * (17 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (11 ^ 2) (17 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime11 2) (cardDivisorsPrimePow prime17 2)))
    rw [hcount, count32760]
    decide +kernel
  · refine ⟨32760, by decide, by decide, ?_⟩
    have hcount : (188 ^ 2 : ℕ).divisors.card = 15 := by
      change (2 ^ 4 * (47 ^ 2) : ℕ).divisors.card = 15
      exact (((by decide : Nat.Coprime (2 ^ 4) (47 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 4) (cardDivisorsPrimePow prime47 2)))
    rw [hcount, count32760]
    decide +kernel
  · refine ⟨32760, by decide, by decide, ?_⟩
    have hcount : (189 ^ 2 : ℕ).divisors.card = 21 := by
      change (3 ^ 6 * (7 ^ 2) : ℕ).divisors.card = 21
      exact (((by decide : Nat.Coprime (3 ^ 6) (7 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 6) (cardDivisorsPrimePow prime7 2)))
    rw [hcount, count32760]
    decide +kernel
  · refine ⟨32760, by decide, by decide, ?_⟩
    have hcount : (190 ^ 2 : ℕ).divisors.card = 27 := by
      change (2 ^ 2 * (5 ^ 2 * (19 ^ 2)) : ℕ).divisors.card = 27
      exact (((by decide : Nat.Coprime (2 ^ 2) (5 ^ 2 * (19 ^ 2))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) ((((by decide : Nat.Coprime (5 ^ 2) (19 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 2) (cardDivisorsPrimePow prime19 2))))))
    rw [hcount, count32760]
    decide +kernel
  · refine ⟨32760, by decide, by decide, ?_⟩
    have hcount : (191 ^ 2 : ℕ).divisors.card = 3 := by
      change (191 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime191 2
    rw [hcount, count32760]
    decide +kernel
  · refine ⟨32760, by decide, by decide, ?_⟩
    have hcount : (192 ^ 2 : ℕ).divisors.card = 39 := by
      change (2 ^ 12 * (3 ^ 2) : ℕ).divisors.card = 39
      exact (((by decide : Nat.Coprime (2 ^ 12) (3 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 12) (cardDivisorsPrimePow prime3 2)))
    rw [hcount, count32760]
    decide +kernel
  · refine ⟨36960, by decide, by decide, ?_⟩
    have hcount : (193 ^ 2 : ℕ).divisors.card = 3 := by
      change (193 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime193 2
    rw [hcount, count36960]
    decide +kernel
  · refine ⟨36960, by decide, by decide, ?_⟩
    have hcount : (194 ^ 2 : ℕ).divisors.card = 9 := by
      change (2 ^ 2 * (97 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (2 ^ 2) (97 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) (cardDivisorsPrimePow prime97 2)))
    rw [hcount, count36960]
    decide +kernel
  · refine ⟨37800, by decide, by decide, ?_⟩
    have hcount : (195 ^ 2 : ℕ).divisors.card = 27 := by
      change (3 ^ 2 * (5 ^ 2 * (13 ^ 2)) : ℕ).divisors.card = 27
      exact (((by decide : Nat.Coprime (3 ^ 2) (5 ^ 2 * (13 ^ 2))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) ((((by decide : Nat.Coprime (5 ^ 2) (13 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 2) (cardDivisorsPrimePow prime13 2))))))
    rw [hcount, count37800]
    decide +kernel
  · refine ⟨37800, by decide, by decide, ?_⟩
    have hcount : (196 ^ 2 : ℕ).divisors.card = 25 := by
      change (2 ^ 4 * (7 ^ 4) : ℕ).divisors.card = 25
      exact (((by decide : Nat.Coprime (2 ^ 4) (7 ^ 4)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 4) (cardDivisorsPrimePow prime7 4)))
    rw [hcount, count37800]
    decide +kernel
  · refine ⟨37800, by decide, by decide, ?_⟩
    have hcount : (197 ^ 2 : ℕ).divisors.card = 3 := by
      change (197 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime197 2
    rw [hcount, count37800]
    decide +kernel
  · refine ⟨37800, by decide, by decide, ?_⟩
    have hcount : (198 ^ 2 : ℕ).divisors.card = 45 := by
      change (2 ^ 2 * (3 ^ 4 * (11 ^ 2)) : ℕ).divisors.card = 45
      exact (((by decide : Nat.Coprime (2 ^ 2) (3 ^ 4 * (11 ^ 2))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) ((((by decide : Nat.Coprime (3 ^ 4) (11 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 4) (cardDivisorsPrimePow prime11 2))))))
    rw [hcount, count37800]
    decide +kernel
  · refine ⟨37800, by decide, by decide, ?_⟩
    have hcount : (199 ^ 2 : ℕ).divisors.card = 3 := by
      change (199 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime199 2
    rw [hcount, count37800]
    decide +kernel
  · refine ⟨37800, by decide, by decide, ?_⟩
    have hcount : (200 ^ 2 : ℕ).divisors.card = 35 := by
      change (2 ^ 6 * (5 ^ 4) : ℕ).divisors.card = 35
      exact (((by decide : Nat.Coprime (2 ^ 6) (5 ^ 4)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 6) (cardDivisorsPrimePow prime5 4)))
    rw [hcount, count37800]
    decide +kernel
  · refine ⟨40320, by decide, by decide, ?_⟩
    have hcount : (201 ^ 2 : ℕ).divisors.card = 9 := by
      change (3 ^ 2 * (67 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (3 ^ 2) (67 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime67 2)))
    rw [hcount, count40320]
    decide +kernel
  · refine ⟨40320, by decide, by decide, ?_⟩
    have hcount : (202 ^ 2 : ℕ).divisors.card = 9 := by
      change (2 ^ 2 * (101 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (2 ^ 2) (101 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) (cardDivisorsPrimePow prime101 2)))
    rw [hcount, count40320]
    decide +kernel
  · refine ⟨40320, by decide, by decide, ?_⟩
    have hcount : (203 ^ 2 : ℕ).divisors.card = 9 := by
      change (7 ^ 2 * (29 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (7 ^ 2) (29 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime7 2) (cardDivisorsPrimePow prime29 2)))
    rw [hcount, count40320]
    decide +kernel
  · refine ⟨41580, by decide, by decide, ?_⟩
    have hcount : (204 ^ 2 : ℕ).divisors.card = 45 := by
      change (2 ^ 4 * (3 ^ 2 * (17 ^ 2)) : ℕ).divisors.card = 45
      exact (((by decide : Nat.Coprime (2 ^ 4) (3 ^ 2 * (17 ^ 2))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 4) ((((by decide : Nat.Coprime (3 ^ 2) (17 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime17 2))))))
    rw [hcount, count41580]
    decide +kernel
  · refine ⟨41580, by decide, by decide, ?_⟩
    have hcount : (205 ^ 2 : ℕ).divisors.card = 9 := by
      change (5 ^ 2 * (41 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (5 ^ 2) (41 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 2) (cardDivisorsPrimePow prime41 2)))
    rw [hcount, count41580]
    decide +kernel
  · refine ⟨41580, by decide, by decide, ?_⟩
    have hcount : (206 ^ 2 : ℕ).divisors.card = 9 := by
      change (2 ^ 2 * (103 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (2 ^ 2) (103 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) (cardDivisorsPrimePow prime103 2)))
    rw [hcount, count41580]
    decide +kernel
  · refine ⟨42840, by decide, by decide, ?_⟩
    have hcount : (207 ^ 2 : ℕ).divisors.card = 15 := by
      change (3 ^ 4 * (23 ^ 2) : ℕ).divisors.card = 15
      exact (((by decide : Nat.Coprime (3 ^ 4) (23 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 4) (cardDivisorsPrimePow prime23 2)))
    rw [hcount, count42840]
    decide +kernel
  · refine ⟨42840, by decide, by decide, ?_⟩
    have hcount : (208 ^ 2 : ℕ).divisors.card = 27 := by
      change (2 ^ 8 * (13 ^ 2) : ℕ).divisors.card = 27
      exact (((by decide : Nat.Coprime (2 ^ 8) (13 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 8) (cardDivisorsPrimePow prime13 2)))
    rw [hcount, count42840]
    decide +kernel
  · refine ⟨43680, by decide, by decide, ?_⟩
    have hcount : (209 ^ 2 : ℕ).divisors.card = 9 := by
      change (11 ^ 2 * (19 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (11 ^ 2) (19 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime11 2) (cardDivisorsPrimePow prime19 2)))
    rw [hcount, count43680]
    decide +kernel
  · refine ⟨43680, by decide, by decide, ?_⟩
    have hcount : (210 ^ 2 : ℕ).divisors.card = 81 := by
      change (2 ^ 2 * (3 ^ 2 * (5 ^ 2 * (7 ^ 2))) : ℕ).divisors.card = 81
      exact (((by decide : Nat.Coprime (2 ^ 2) (3 ^ 2 * (5 ^ 2 * (7 ^ 2)))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) ((((by decide : Nat.Coprime (3 ^ 2) (5 ^ 2 * (7 ^ 2))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) ((((by decide : Nat.Coprime (5 ^ 2) (7 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 2) (cardDivisorsPrimePow prime7 2)))))))))
    rw [hcount, count43680]
    decide +kernel
  · refine ⟨43680, by decide, by decide, ?_⟩
    have hcount : (211 ^ 2 : ℕ).divisors.card = 3 := by
      change (211 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime211 2
    rw [hcount, count43680]
    decide +kernel
  · refine ⟨43680, by decide, by decide, ?_⟩
    have hcount : (212 ^ 2 : ℕ).divisors.card = 15 := by
      change (2 ^ 4 * (53 ^ 2) : ℕ).divisors.card = 15
      exact (((by decide : Nat.Coprime (2 ^ 4) (53 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 4) (cardDivisorsPrimePow prime53 2)))
    rw [hcount, count43680]
    decide +kernel
  · refine ⟨45360, by decide, by decide, ?_⟩
    have hcount : (213 ^ 2 : ℕ).divisors.card = 9 := by
      change (3 ^ 2 * (71 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (3 ^ 2) (71 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime71 2)))
    rw [hcount, count45360]
    decide +kernel
  · refine ⟨45360, by decide, by decide, ?_⟩
    have hcount : (214 ^ 2 : ℕ).divisors.card = 9 := by
      change (2 ^ 2 * (107 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (2 ^ 2) (107 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) (cardDivisorsPrimePow prime107 2)))
    rw [hcount, count45360]
    decide +kernel
  · refine ⟨45360, by decide, by decide, ?_⟩
    have hcount : (215 ^ 2 : ℕ).divisors.card = 9 := by
      change (5 ^ 2 * (43 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (5 ^ 2) (43 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 2) (cardDivisorsPrimePow prime43 2)))
    rw [hcount, count45360]
    decide +kernel
  · refine ⟨45360, by decide, by decide, ?_⟩
    have hcount : (216 ^ 2 : ℕ).divisors.card = 49 := by
      change (2 ^ 6 * (3 ^ 6) : ℕ).divisors.card = 49
      exact (((by decide : Nat.Coprime (2 ^ 6) (3 ^ 6)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 6) (cardDivisorsPrimePow prime3 6)))
    rw [hcount, count45360]
    decide +kernel
  · refine ⟨45360, by decide, by decide, ?_⟩
    have hcount : (217 ^ 2 : ℕ).divisors.card = 9 := by
      change (7 ^ 2 * (31 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (7 ^ 2) (31 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime7 2) (cardDivisorsPrimePow prime31 2)))
    rw [hcount, count45360]
    decide +kernel
  · refine ⟨45360, by decide, by decide, ?_⟩
    have hcount : (218 ^ 2 : ℕ).divisors.card = 9 := by
      change (2 ^ 2 * (109 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (2 ^ 2) (109 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) (cardDivisorsPrimePow prime109 2)))
    rw [hcount, count45360]
    decide +kernel
  · refine ⟨45360, by decide, by decide, ?_⟩
    have hcount : (219 ^ 2 : ℕ).divisors.card = 9 := by
      change (3 ^ 2 * (73 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (3 ^ 2) (73 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime73 2)))
    rw [hcount, count45360]
    decide +kernel
  · refine ⟨45360, by decide, by decide, ?_⟩
    have hcount : (220 ^ 2 : ℕ).divisors.card = 45 := by
      change (2 ^ 4 * (5 ^ 2 * (11 ^ 2)) : ℕ).divisors.card = 45
      exact (((by decide : Nat.Coprime (2 ^ 4) (5 ^ 2 * (11 ^ 2))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 4) ((((by decide : Nat.Coprime (5 ^ 2) (11 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 2) (cardDivisorsPrimePow prime11 2))))))
    rw [hcount, count45360]
    decide +kernel
  · refine ⟨45360, by decide, by decide, ?_⟩
    have hcount : (221 ^ 2 : ℕ).divisors.card = 9 := by
      change (13 ^ 2 * (17 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (13 ^ 2) (17 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime13 2) (cardDivisorsPrimePow prime17 2)))
    rw [hcount, count45360]
    decide +kernel
  · refine ⟨45360, by decide, by decide, ?_⟩
    have hcount : (222 ^ 2 : ℕ).divisors.card = 27 := by
      change (2 ^ 2 * (3 ^ 2 * (37 ^ 2)) : ℕ).divisors.card = 27
      exact (((by decide : Nat.Coprime (2 ^ 2) (3 ^ 2 * (37 ^ 2))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) ((((by decide : Nat.Coprime (3 ^ 2) (37 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime37 2))))))
    rw [hcount, count45360]
    decide +kernel
  · refine ⟨45360, by decide, by decide, ?_⟩
    have hcount : (223 ^ 2 : ℕ).divisors.card = 3 := by
      change (223 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime223 2
    rw [hcount, count45360]
    decide +kernel
  · refine ⟨45360, by decide, by decide, ?_⟩
    have hcount : (224 ^ 2 : ℕ).divisors.card = 33 := by
      change (2 ^ 10 * (7 ^ 2) : ℕ).divisors.card = 33
      exact (((by decide : Nat.Coprime (2 ^ 10) (7 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 10) (cardDivisorsPrimePow prime7 2)))
    rw [hcount, count45360]
    decide +kernel
  · refine ⟨50400, by decide, by decide, ?_⟩
    have hcount : (225 ^ 2 : ℕ).divisors.card = 25 := by
      change (3 ^ 4 * (5 ^ 4) : ℕ).divisors.card = 25
      exact (((by decide : Nat.Coprime (3 ^ 4) (5 ^ 4)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 4) (cardDivisorsPrimePow prime5 4)))
    rw [hcount, count50400]
    decide +kernel
  · refine ⟨50400, by decide, by decide, ?_⟩
    have hcount : (226 ^ 2 : ℕ).divisors.card = 9 := by
      change (2 ^ 2 * (113 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (2 ^ 2) (113 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) (cardDivisorsPrimePow prime113 2)))
    rw [hcount, count50400]
    decide +kernel
  · refine ⟨50400, by decide, by decide, ?_⟩
    have hcount : (227 ^ 2 : ℕ).divisors.card = 3 := by
      change (227 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime227 2
    rw [hcount, count50400]
    decide +kernel
  · refine ⟨50400, by decide, by decide, ?_⟩
    have hcount : (228 ^ 2 : ℕ).divisors.card = 45 := by
      change (2 ^ 4 * (3 ^ 2 * (19 ^ 2)) : ℕ).divisors.card = 45
      exact (((by decide : Nat.Coprime (2 ^ 4) (3 ^ 2 * (19 ^ 2))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 4) ((((by decide : Nat.Coprime (3 ^ 2) (19 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime19 2))))))
    rw [hcount, count50400]
    decide +kernel
  · refine ⟨50400, by decide, by decide, ?_⟩
    have hcount : (229 ^ 2 : ℕ).divisors.card = 3 := by
      change (229 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime229 2
    rw [hcount, count50400]
    decide +kernel
  · refine ⟨50400, by decide, by decide, ?_⟩
    have hcount : (230 ^ 2 : ℕ).divisors.card = 27 := by
      change (2 ^ 2 * (5 ^ 2 * (23 ^ 2)) : ℕ).divisors.card = 27
      exact (((by decide : Nat.Coprime (2 ^ 2) (5 ^ 2 * (23 ^ 2))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) ((((by decide : Nat.Coprime (5 ^ 2) (23 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 2) (cardDivisorsPrimePow prime23 2))))))
    rw [hcount, count50400]
    decide +kernel
  · refine ⟨50400, by decide, by decide, ?_⟩
    have hcount : (231 ^ 2 : ℕ).divisors.card = 27 := by
      change (3 ^ 2 * (7 ^ 2 * (11 ^ 2)) : ℕ).divisors.card = 27
      exact (((by decide : Nat.Coprime (3 ^ 2) (7 ^ 2 * (11 ^ 2))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) ((((by decide : Nat.Coprime (7 ^ 2) (11 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime7 2) (cardDivisorsPrimePow prime11 2))))))
    rw [hcount, count50400]
    decide +kernel
  · refine ⟨50400, by decide, by decide, ?_⟩
    have hcount : (232 ^ 2 : ℕ).divisors.card = 21 := by
      change (2 ^ 6 * (29 ^ 2) : ℕ).divisors.card = 21
      exact (((by decide : Nat.Coprime (2 ^ 6) (29 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 6) (cardDivisorsPrimePow prime29 2)))
    rw [hcount, count50400]
    decide +kernel
  · refine ⟨50400, by decide, by decide, ?_⟩
    have hcount : (233 ^ 2 : ℕ).divisors.card = 3 := by
      change (233 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime233 2
    rw [hcount, count50400]
    decide +kernel
  · refine ⟨50400, by decide, by decide, ?_⟩
    have hcount : (234 ^ 2 : ℕ).divisors.card = 45 := by
      change (2 ^ 2 * (3 ^ 4 * (13 ^ 2)) : ℕ).divisors.card = 45
      exact (((by decide : Nat.Coprime (2 ^ 2) (3 ^ 4 * (13 ^ 2))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) ((((by decide : Nat.Coprime (3 ^ 4) (13 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 4) (cardDivisorsPrimePow prime13 2))))))
    rw [hcount, count50400]
    decide +kernel
  · refine ⟨50400, by decide, by decide, ?_⟩
    have hcount : (235 ^ 2 : ℕ).divisors.card = 9 := by
      change (5 ^ 2 * (47 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (5 ^ 2) (47 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 2) (cardDivisorsPrimePow prime47 2)))
    rw [hcount, count50400]
    decide +kernel
  · refine ⟨55440, by decide, by decide, ?_⟩
    have hcount : (236 ^ 2 : ℕ).divisors.card = 15 := by
      change (2 ^ 4 * (59 ^ 2) : ℕ).divisors.card = 15
      exact (((by decide : Nat.Coprime (2 ^ 4) (59 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 4) (cardDivisorsPrimePow prime59 2)))
    rw [hcount, count55440]
    decide +kernel
  · refine ⟨55440, by decide, by decide, ?_⟩
    have hcount : (237 ^ 2 : ℕ).divisors.card = 9 := by
      change (3 ^ 2 * (79 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (3 ^ 2) (79 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime79 2)))
    rw [hcount, count55440]
    decide +kernel
  · refine ⟨55440, by decide, by decide, ?_⟩
    have hcount : (238 ^ 2 : ℕ).divisors.card = 27 := by
      change (2 ^ 2 * (7 ^ 2 * (17 ^ 2)) : ℕ).divisors.card = 27
      exact (((by decide : Nat.Coprime (2 ^ 2) (7 ^ 2 * (17 ^ 2))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) ((((by decide : Nat.Coprime (7 ^ 2) (17 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime7 2) (cardDivisorsPrimePow prime17 2))))))
    rw [hcount, count55440]
    decide +kernel
  · refine ⟨55440, by decide, by decide, ?_⟩
    have hcount : (239 ^ 2 : ℕ).divisors.card = 3 := by
      change (239 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime239 2
    rw [hcount, count55440]
    decide +kernel
  · refine ⟨55440, by decide, by decide, ?_⟩
    have hcount : (240 ^ 2 : ℕ).divisors.card = 81 := by
      change (2 ^ 8 * (3 ^ 2 * (5 ^ 2)) : ℕ).divisors.card = 81
      exact (((by decide : Nat.Coprime (2 ^ 8) (3 ^ 2 * (5 ^ 2))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 8) ((((by decide : Nat.Coprime (3 ^ 2) (5 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime5 2))))))
    rw [hcount, count55440]
    decide +kernel
  · refine ⟨55440, by decide, by decide, ?_⟩
    have hcount : (241 ^ 2 : ℕ).divisors.card = 3 := by
      change (241 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime241 2
    rw [hcount, count55440]
    decide +kernel
  · refine ⟨55440, by decide, by decide, ?_⟩
    have hcount : (242 ^ 2 : ℕ).divisors.card = 15 := by
      change (2 ^ 2 * (11 ^ 4) : ℕ).divisors.card = 15
      exact (((by decide : Nat.Coprime (2 ^ 2) (11 ^ 4)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) (cardDivisorsPrimePow prime11 4)))
    rw [hcount, count55440]
    decide +kernel
  · refine ⟨55440, by decide, by decide, ?_⟩
    have hcount : (243 ^ 2 : ℕ).divisors.card = 11 := by
      change (3 ^ 10 : ℕ).divisors.card = 11
      exact cardDivisorsPrimePow prime3 10
    rw [hcount, count55440]
    decide +kernel
  · refine ⟨55440, by decide, by decide, ?_⟩
    have hcount : (244 ^ 2 : ℕ).divisors.card = 15 := by
      change (2 ^ 4 * (61 ^ 2) : ℕ).divisors.card = 15
      exact (((by decide : Nat.Coprime (2 ^ 4) (61 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 4) (cardDivisorsPrimePow prime61 2)))
    rw [hcount, count55440]
    decide +kernel
  · refine ⟨55440, by decide, by decide, ?_⟩
    have hcount : (245 ^ 2 : ℕ).divisors.card = 15 := by
      change (5 ^ 2 * (7 ^ 4) : ℕ).divisors.card = 15
      exact (((by decide : Nat.Coprime (5 ^ 2) (7 ^ 4)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 2) (cardDivisorsPrimePow prime7 4)))
    rw [hcount, count55440]
    decide +kernel
  · refine ⟨55440, by decide, by decide, ?_⟩
    have hcount : (246 ^ 2 : ℕ).divisors.card = 27 := by
      change (2 ^ 2 * (3 ^ 2 * (41 ^ 2)) : ℕ).divisors.card = 27
      exact (((by decide : Nat.Coprime (2 ^ 2) (3 ^ 2 * (41 ^ 2))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) ((((by decide : Nat.Coprime (3 ^ 2) (41 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime41 2))))))
    rw [hcount, count55440]
    decide +kernel
  · refine ⟨55440, by decide, by decide, ?_⟩
    have hcount : (247 ^ 2 : ℕ).divisors.card = 9 := by
      change (13 ^ 2 * (19 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (13 ^ 2) (19 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime13 2) (cardDivisorsPrimePow prime19 2)))
    rw [hcount, count55440]
    decide +kernel
  · refine ⟨55440, by decide, by decide, ?_⟩
    have hcount : (248 ^ 2 : ℕ).divisors.card = 21 := by
      change (2 ^ 6 * (31 ^ 2) : ℕ).divisors.card = 21
      exact (((by decide : Nat.Coprime (2 ^ 6) (31 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 6) (cardDivisorsPrimePow prime31 2)))
    rw [hcount, count55440]
    decide +kernel
  · refine ⟨55440, by decide, by decide, ?_⟩
    have hcount : (249 ^ 2 : ℕ).divisors.card = 9 := by
      change (3 ^ 2 * (83 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (3 ^ 2) (83 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) (cardDivisorsPrimePow prime83 2)))
    rw [hcount, count55440]
    decide +kernel
  · refine ⟨55440, by decide, by decide, ?_⟩
    have hcount : (250 ^ 2 : ℕ).divisors.card = 21 := by
      change (2 ^ 2 * (5 ^ 6) : ℕ).divisors.card = 21
      exact (((by decide : Nat.Coprime (2 ^ 2) (5 ^ 6)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) (cardDivisorsPrimePow prime5 6)))
    rw [hcount, count55440]
    decide +kernel
  · refine ⟨55440, by decide, by decide, ?_⟩
    have hcount : (251 ^ 2 : ℕ).divisors.card = 3 := by
      change (251 ^ 2 : ℕ).divisors.card = 3
      exact cardDivisorsPrimePow prime251 2
    rw [hcount, count55440]
    decide +kernel
  · refine ⟨55440, by decide, by decide, ?_⟩
    have hcount : (252 ^ 2 : ℕ).divisors.card = 75 := by
      change (2 ^ 4 * (3 ^ 4 * (7 ^ 2)) : ℕ).divisors.card = 75
      exact (((by decide : Nat.Coprime (2 ^ 4) (3 ^ 4 * (7 ^ 2))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 4) ((((by decide : Nat.Coprime (3 ^ 4) (7 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 4) (cardDivisorsPrimePow prime7 2))))))
    rw [hcount, count55440]
    decide +kernel
  · refine ⟨55440, by decide, by decide, ?_⟩
    have hcount : (253 ^ 2 : ℕ).divisors.card = 9 := by
      change (11 ^ 2 * (23 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (11 ^ 2) (23 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime11 2) (cardDivisorsPrimePow prime23 2)))
    rw [hcount, count55440]
    decide +kernel
  · refine ⟨55440, by decide, by decide, ?_⟩
    have hcount : (254 ^ 2 : ℕ).divisors.card = 9 := by
      change (2 ^ 2 * (127 ^ 2) : ℕ).divisors.card = 9
      exact (((by decide : Nat.Coprime (2 ^ 2) (127 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime2 2) (cardDivisorsPrimePow prime127 2)))
    rw [hcount, count55440]
    decide +kernel
  · refine ⟨55440, by decide, by decide, ?_⟩
    have hcount : (255 ^ 2 : ℕ).divisors.card = 27 := by
      change (3 ^ 2 * (5 ^ 2 * (17 ^ 2)) : ℕ).divisors.card = 27
      exact (((by decide : Nat.Coprime (3 ^ 2) (5 ^ 2 * (17 ^ 2))).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime3 2) ((((by decide : Nat.Coprime (5 ^ 2) (17 ^ 2)).card_divisors_mul).trans (congrArg₂ (· * ·) (cardDivisorsPrimePow prime5 2) (cardDivisorsPrimePow prime17 2))))))
    rw [hcount, count55440]
    decide +kernel

open OMA.S_oeis_a363657

private theorem absSignedProduct (n : ℕ) :
    |signedDivisorProduct n| = ((n ^ n.divisors.card : ℕ) : ℤ) := by
  simp [signedDivisorProduct, abs_pow]

end DivisorProductComparison

open DivisorProductComparison OMA.S_oeis_a363657

theorem OMA.solution : type_of% @OMA.S_oeis_a363657.main := by
  intro n hn h1 h4 h36 hneg _
  have hodd : Odd n.divisors.card := by
    apply Nat.not_even_iff_odd.mp
    intro he
    exact hneg.not_ge (he.pow_nonneg (-(n : ℤ)))
  obtain ⟨r, hnr⟩ := oddDivisorsSquare hn.ne' hodd
  have hstrict : ∃ m : ℕ, 0 < m ∧ m < n ∧ n ^ n.divisors.card < m ^ m.divisors.card := by
    by_cases hlarge : 65536 ≤ n
    · obtain ⟨m, hm, hmn, hnear, hcount⟩ := squareComparison hlarge hnr
      have hτ : 0 < n.divisors.card := by
        apply Finset.card_pos.mpr
        exact ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, hn.ne'⟩⟩
      exact ⟨m, hm, hmn, powerCompare hm (by simpa using hlarge) hnear hτ hcount⟩
    · rw [hnr] at hn h1 h4 h36 hlarge ⊢
      have hr : 0 < r := by by_contra! hr; interval_cases r; norm_num at hn
      have hrbound : r < 256 := by
        by_contra! hh
        exact hlarge (Nat.pow_le_pow_left hh 2)
      have hr1 : r ≠ 1 := by rintro rfl; exact h1 (by decide)
      have hr2 : r ≠ 2 := by rintro rfl; exact h4 (by decide)
      have hr6 : r ≠ 6 := by rintro rfl; exact h36 (by decide)
      exact smallSquareComparison hr hrbound hr1 hr2 hr6
  obtain ⟨m, hm, hmn, hgt⟩ := hstrict
  refine ⟨m, hm, hmn, ?_⟩
  rw [absSignedProduct, absSignedProduct]
  exact_mod_cast hgt.le
