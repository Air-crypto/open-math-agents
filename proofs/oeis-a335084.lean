import OMAStatements.S_oeis_a335084
import Mathlib

open scoped BigOperators

/-!
Choose large prime powers P that are 1 modulo the number r of old factors.
After adjoining one prime q, arrange for the CRT representative at each P
to have size q (M/P) ((P-1)/r), where M is the product of the old powers.
The final representative is the complement to qM+1. Dirichlet's theorem
provides q with the required residue, and all representatives lie below qM/n.
Each divisor k ≤ n removes only part of any prime power, so the same small
representatives give the CRT basis for each quotient qM/k.
-/

namespace IsospectralChain

open OMA.S_oeis_a335084

private theorem prime_set (n r : ℕ) (hr : n < r) :
    ∃ S : Finset ℕ, S.card = r ∧ (∀ p ∈ S, Nat.Prime p ∧ p ≠ r) ∧
      (∀ p, Nat.Prime p → p ≤ n → p ∈ S) := by
  let small := (Finset.range (n + 1)).filter Nat.Prime
  let excluded : Finset ℕ := insert r small
  have hinf : ({p : ℕ | Nat.Prime p} \ (excluded : Set ℕ)).Infinite :=
    Nat.infinite_setOfPred_prime.sdiff excluded.finite_toSet
  obtain ⟨large, hlarge, hcard⟩ := hinf.exists_subset_card_eq r
  have hc : small.card ≤ r :=
    (Finset.card_filter_le _ _).trans (by simpa using hr)
  obtain ⟨S, hss, hsu, hs⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_union_left (s₂ := large)) hc
    (hcard.symm.le.trans (Finset.card_le_card Finset.subset_union_right))
  refine ⟨S, hs, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp (hsu hp) with hp | hp
    · have hh := Finset.mem_filter.mp hp
      exact ⟨hh.2, by have := Finset.mem_range.mp hh.1; omega⟩
    · have hh := hlarge hp
      exact ⟨hh.1, fun e => hh.2 (Finset.mem_insert.mpr (Or.inl e))⟩
  · intro p hp hpn
    exact hss (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)

private theorem large_prime_power (r p : ℕ) (hr : Nat.Prime r)
    (hp : Nat.Prime p) (hne : p ≠ r) :
    ∃ e : ℕ, r < p ^ e ∧ p ^ e ≡ 1 [MOD r] := by
  have hc : p.Coprime r := (Nat.coprime_primes hp hr).2 hne
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime p r).2 hc
  have hh : p ^ r.totient ≡ 1 [MOD r] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_pow, Nat.cast_one, ← hu]
    exact congrArg (fun v : (ZMod r)ˣ => (v : ZMod r)) (ZMod.pow_totient u)
  refine ⟨r.totient * (r + 1), ?_, ?_⟩
  · have hte : 1 ≤ r.totient := Nat.totient_pos.mpr hr.pos
    have he : r + 1 ≤ r.totient * (r + 1) := by nlinarith
    have hpow := (Nat.pow_le_pow_left hp.two_le (r + 1)).trans
      (Nat.pow_le_pow_right hp.pos he)
    exact (lt_trans (Nat.lt_succ_self r) Nat.lt_two_pow_self).trans_le hpow
  · rw [pow_mul]
    simpa using hh.pow (r + 1)

private theorem factorization_prod_powers {S : Finset ℕ} {e : ℕ → ℕ}
    (hprime : ∀ p ∈ S, Nat.Prime p) (p : ℕ) :
    (∏ j ∈ S, j ^ e j).factorization p = if p ∈ S then e p else 0 := by
  have hn j (hj : j ∈ S) : j ^ e j ≠ 0 := pow_ne_zero _ (hprime j hj).ne_zero
  rw [Nat.factorization_prod_apply hn]
  have term j (hj : j ∈ S) : (j ^ e j).factorization p = if j = p then e j else 0 := by
    rw [Nat.factorization_pow, (hprime j hj).factorization]
    by_cases h : j = p <;> simp [h]
  rw [Finset.sum_congr rfl term]
  by_cases h : p ∈ S
  · rw [if_pos h, Finset.sum_eq_single_of_mem p h]
    · simp
    · simp only [ne_eq, ite_eq_right_iff]
      intro j hj hne he
      contradiction
  · rw [if_neg h]
    exact Finset.sum_eq_zero (fun j hj => if_neg (by rintro rfl; exact h hj))

private theorem modEq_of_prime_powers {N a b : ℕ}
    (hN : 0 < N)
    (h : ∀ p ∈ N.primeFactors, a ≡ b [MOD p ^ N.factorization p]) :
    a ≡ b [MOD N] := by
  classical
  let f (p : ℕ) := p ^ N.factorization p
  have co : (N.primeFactors.toList).Pairwise (fun p q => (f p).Coprime (f q)) := by
    apply N.primeFactors.nodup_toList.pairwise_of_forall_ne
    intro p hp q hq hne
    exact (Nat.coprime_primes
      (Nat.prime_of_mem_primeFactors (Finset.mem_toList.mp hp))
      (Nat.prime_of_mem_primeFactors (Finset.mem_toList.mp hq))).2 hne
      |>.pow_left _ |>.pow_right _
  have hw := (Nat.modEq_list_map_prod_iff co).2
    (fun p hp => h p (Finset.mem_toList.mp hp))
  have he : (List.map f N.primeFactors.toList).prod = N := by
    rw [Finset.prod_map_toList]
    exact Nat.prod_factorization_pow_eq_self hN.ne'
  rwa [he] at hw

private theorem basis_of_residues {N : ℕ} {b : ℕ → ℕ}
    (hN : 0 < N)
    (hsmall : ∀ p ∈ N.primeFactors, b p < N)
    (hone : ∀ p ∈ N.primeFactors, b p ≡ 1 [MOD p ^ N.factorization p])
    (hzero : ∀ p ∈ N.primeFactors, ∀ q ∈ N.primeFactors, q ≠ p →
      b p ≡ 0 [MOD q ^ N.factorization q]) :
    ∀ v, v ∈ N.primeFactors.image b ↔ ∃ p ∈ N.primeFactors,
      v < N ∧ v % (p ^ N.factorization p) = 1 ∧
        ∀ r ∈ N.primeFactors, r ≠ p → r ^ N.factorization r ∣ v := by
  have hm p (hp : p ∈ N.primeFactors) : 1 < p ^ N.factorization p := by
    have hn : N.factorization p ≠ 0 :=
      Finsupp.mem_support_iff.mp (by simpa using hp)
    exact one_lt_pow₀ (Nat.prime_of_mem_primeFactors hp).one_lt hn
  intro v
  constructor
  · intro hv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
    refine ⟨p, hp, hsmall p hp, ?_, fun r hr hne =>
      Nat.modEq_zero_iff_dvd.mp (hzero p hp r hr hne)⟩
    exact (show b p % (p ^ N.factorization p) = 1 % (p ^ N.factorization p) from hone p hp).trans (Nat.mod_eq_of_lt (hm p hp))
  · rintro ⟨p, hp, hv, hvone, hvzero⟩
    have hm' : v ≡ b p [MOD N] := modEq_of_prime_powers hN (by
      intro r hr
      by_cases he : r = p
      · subst r
        have hc : v ≡ 1 [MOD p ^ N.factorization p] := by
          exact hvone.trans (Nat.mod_eq_of_lt (hm p hp)).symm
        exact hc.trans (hone p hp).symm
      · exact (Nat.modEq_zero_iff_dvd.mpr (hvzero r hr he)).trans (hzero p hp r hr he).symm)
    exact Finset.mem_image.mpr ⟨p, hp, (hm'.eq_of_lt_of_lt hv (hsmall p hp)).symm⟩


private theorem construct (n : ℕ) (hn : 0 < n) :
    ∃ C : ℕ, ∃ b : ℕ → ℕ, 0 < C ∧ 2 ≤ C.primeFactors.card ∧
      (∀ p, Nat.Prime p → p ≤ n → p ∈ C.primeFactors) ∧
      (∀ p ∈ C.primeFactors, n < p ^ C.factorization p ∧ n * b p < C) ∧
      (∀ p ∈ C.primeFactors, b p ≡ 1 [MOD p ^ C.factorization p]) ∧
      (∀ p ∈ C.primeFactors, ∀ s ∈ C.primeFactors, s ≠ p →
        b p ≡ 0 [MOD s ^ C.factorization s]) ∧
      (∑ p ∈ C.primeFactors, b p) = C + 1 := by
  classical
  obtain ⟨r, hrbound, hr⟩ := Nat.exists_infinite_primes (2 * n + 1)
  obtain ⟨S, hScard, hSprime, hcover⟩ := prime_set n r (by omega)
  have heach p (hp : p ∈ S) : ∃ e : ℕ, r < p ^ e ∧ p ^ e ≡ 1 [MOD r] :=
    large_prime_power r p hr (hSprime p hp).1 (hSprime p hp).2
  choose e he using heach
  let exp (p : ℕ) := if hp : p ∈ S then e p hp else 0
  let P (p : ℕ) := p ^ exp p
  let M := ∏ p ∈ S, P p
  let rest (p : ℕ) := ∏ s ∈ S.erase p, P s
  let w (p : ℕ) := rest p * ((P p - 1) / r)
  let E := ∑ p ∈ S, w p
  let R := ∑ p ∈ S, rest p
  have hP p (hp : p ∈ S) : r < P p ∧ P p ≡ 1 [MOD r] := by
    simpa only [P, exp, dif_pos hp] using he p hp
  have hPpos p (hp : p ∈ S) : 0 < P p := (Nat.zero_le r).trans_lt (hP p hp).1
  have hM : 0 < M := Finset.prod_pos hPpos
  have hsnon : S.Nonempty := Finset.card_pos.mp (by omega)
  have hbigM : r < M := by
    obtain ⟨p, hp⟩ := hsnon
    exact (hP p hp).1.trans_le (Nat.le_of_dvd hM (Finset.dvd_prod_of_mem P hp))
  have hrest p (hp : p ∈ S) : P p * rest p = M := Finset.mul_prod_erase S P hp
  have hrestpos p : 0 < rest p :=
    Finset.prod_pos fun s hs => hPpos s (Finset.mem_of_mem_erase hs)
  have hcoef p (hp : p ∈ S) : r * ((P p - 1) / r) + 1 = P p := by
    have hdiv : r ∣ P p - 1 := (hP p hp).2.symm.dvd'
    have hpp := (hP p hp).1
    rw [Nat.mul_comm r, Nat.div_mul_cancel hdiv]
    omega
  have hw p (hp : p ∈ S) : r * w p + rest p = M := by
    calc
      r * w p + rest p = (r * ((P p - 1) / r) + 1) * rest p := by dsimp [w]; ring
      _ = M := by rw [hcoef p hp, hrest p hp]
  have htotal : r * E + R = r * M := by
    dsimp [E, R]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_congr rfl hw]
    simp [hScard]
  have hE : E ≤ M := by nlinarith [hr.pos]
  have hR : R < M := by
    have hb p (hp : p ∈ S) : rest p * r < M := by
      rw [← hrest p hp, mul_comm (P p) (rest p)]
      exact Nat.mul_lt_mul_of_pos_left (hP p hp).1 (hrestpos p)
    have hsum := Finset.sum_lt_sum_of_nonempty hsnon hb
    rw [← Finset.sum_mul] at hsum
    simp only [Finset.sum_const, nsmul_eq_mul, hScard] at hsum
    have hs' : R * r < M * r := by simpa [R, mul_comm] using hsum
    exact Nat.lt_of_mul_lt_mul_right hs'
  have hgap : r * (M - E) = R := by
    rw [Nat.mul_sub_left_distrib]
    omega
  have hdivW p s (hp : p ∈ S) (hs : s ∈ S) (hne : s ≠ p) : P s ∣ w p :=
    dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem P (Finset.mem_erase.mpr ⟨hne, hs⟩)) _
  have hmode p (hp : p ∈ S) : E ≡ w p [MOD P p] := by
    have hzero : (∑ s ∈ S.erase p, w s) ≡ 0 [MOD P p] := by
      apply Nat.modEq_zero_iff_dvd.mpr
      exact Finset.dvd_sum fun s hs =>
        hdivW s p (Finset.mem_of_mem_erase hs) hp (Ne.symm (Finset.ne_of_mem_erase hs))
    dsimp [E]
    rw [← Finset.sum_erase_add S w hp]
    simpa using hzero.add (Nat.ModEq.refl (w p))
  have hEcop : E.Coprime M := by
    apply Nat.Coprime.prod_right
    intro p hp
    have hprime := (hSprime p hp).1
    apply Nat.Coprime.pow_right
    apply ((Nat.Prime.coprime_iff_not_dvd hprime).2 ?_).symm
    intro hdE
    have hposExp : 0 < exp p := by
      by_contra! hh
      have hz : exp p = 0 := by omega
      have hPp := (hP p hp).1
      simp [P, hz] at hPp
      omega
    have hdp : p ∣ P p := by
      exact dvd_pow_self p hposExp.ne'
    have hm := (hmode p hp).of_dvd hdp
    have hdW := Nat.modEq_zero_iff_dvd.mp (hm.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdE))
    rcases hprime.dvd_mul.mp hdW with h | h
    · have hrestcop : p.Coprime (rest p) := by
        apply Nat.Coprime.prod_right
        intro s hs
        obtain ⟨hne, hs⟩ := Finset.mem_erase.mp hs
        exact ((Nat.coprime_primes hprime (hSprime s hs).1).2 (Ne.symm hne)).pow_right _
      exact (hprime.coprime_iff_not_dvd.mp hrestcop) h
    · have hprod := Nat.dvd_add (dvd_mul_of_dvd_right h r) hdp
      have hsub := Nat.dvd_sub (dvd_mul_of_dvd_right h r) hdp
      have heq := hcoef p hp
      have h1 : p ∣ 1 := by
        have h := Nat.dvd_sub hdp (dvd_mul_of_dvd_right h r)
        rwa [show P p - r * ((P p - 1) / r) = 1 by omega] at h
      exact hprime.not_dvd_one h1
  have hr2 := hr.two_le
  obtain ⟨a, haM, ha⟩ := Nat.exists_mul_mod_eq_one_of_coprime hEcop (by omega)
  have ha' : E * a ≡ 1 [MOD M] := ha.trans (Nat.mod_eq_of_lt (by omega)).symm
  have hac := Nat.coprime_of_mul_modEq_one E (by simpa [Nat.mul_comm] using ha')
  obtain ⟨q, hqM, hq, hqmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq M hM.ne' hac
  have hqE : q * E ≡ 1 [MOD M] := by
    simpa [Nat.mul_comm] using (hqmod.mul_right E).trans (by simpa [Nat.mul_comm] using ha')
  have hqnot : q ∉ S := by
    intro h
    have hMd := Nat.le_of_dvd hM (Finset.dvd_prod_of_mem P h)
    have hpow : q ≤ P q := by
      have hposExp : 0 < exp q := by
        by_contra! hh
        have hPq := (hP q h).1
        simp [P, show exp q = 0 by omega] at hPq
        omega
      exact Nat.le_of_dvd (hPpos q h) (dvd_pow_self _ hposExp.ne')
    omega
  let C := q * M
  let T := insert q S
  let ex (p : ℕ) := if p = q then 1 else exp p
  let b (p : ℕ) := if p = q then q * (M - E) + 1 else q * w p
  have hC : 0 < C := Nat.mul_pos hq.pos hM
  have hProdC : C = ∏ p ∈ T, p ^ ex p := by
    rw [Finset.prod_insert (s := S) hqnot]
    simp only [ex, if_pos rfl, pow_one, C]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    simp [P, show p ≠ q from fun he => hqnot (he ▸ hp)]
  have hprimeT (p : ℕ) (hp : p ∈ T) : Nat.Prime p := by
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hq
    · exact (hSprime p hp).1
  have hfac p : C.factorization p = if p ∈ T then ex p else 0 := by
    rw [hProdC, factorization_prod_powers hprimeT]
  have hTbig p (hp : p ∈ T) : n < p ^ ex p := by
    rcases Finset.mem_insert.mp hp with rfl | hp
    · simpa [ex] using (show n < p by omega)
    · have hne : p ≠ q := fun he => hqnot (he ▸ hp)
      have := (hP p hp).1
      simpa only [ex, if_neg hne] using (show n < P p by omega)
  have hsupport : C.primeFactors = T := by
    ext p
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfac]
    by_cases hp : p ∈ T
    · have hp' := hTbig p hp
      have hnz : ex p ≠ 0 := by
        intro hz
        simp [hz] at hp'
        omega
      simp [hp, hnz]
    · simp [hp]
  have hkq : n * (q * (M - E) + 1) < C := by
    have hb : r * (M - E) < M := hgap.trans_lt hR
    have hn2 : 2 * n * (M - E) < M := by
      calc
        2 * n * (M - E) ≤ r * (M - E) := Nat.mul_le_mul_right _ (by omega)
        _ < M := hb
    have hqbound : n < q := by omega
    have hMbound : 2 ≤ M := by omega
    dsimp [C]
    nlinarith [Nat.mul_lt_mul_of_pos_left hn2 hq.pos,
      Nat.mul_le_mul_left q hMbound]
  have hh : b q + q * E = C + 1 := by
    simp only [b, if_pos rfl, C]
    calc
      q * (M - E) + 1 + q * E = q * (M - E + E) + 1 := by ring
      _ = _ := by rw [Nat.sub_add_cancel hE]
  have hqzero : b q ≡ 0 [MOD M] := by
    have hCmod : C ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left M q)
    have hc : b q + q * E ≡ 0 + q * E [MOD M] := by
      rw [hh]
      exact (hCmod.add (Nat.ModEq.refl 1)).trans ((Nat.ModEq.refl 0).add hqE.symm)
    exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl (q * E)) hc
  have hT (p : ℕ) (hp : p ∈ T) : C.factorization p = ex p := by
    rw [hfac, if_pos hp]
  refine ⟨C, b, hC, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsupport, Finset.card_insert_of_notMem hqnot, hScard]
    omega
  · intro p hp hpn
    rw [hsupport]
    exact Finset.mem_insert_of_mem (hcover p hp hpn)
  · intro p hp
    rw [hsupport] at hp
    refine ⟨by rw [hT p hp]; exact hTbig p hp, ?_⟩
    rcases Finset.mem_insert.mp hp with rfl | hp
    · simpa [b] using hkq
    · have hwp := hw p hp
      have hrestp := hrestpos p
      have hlt : n * w p < M := by
        calc
          n * w p ≤ r * w p := Nat.mul_le_mul_right _ (by omega)
          _ < M := by omega
      have e : p ≠ q := fun he => hqnot (he ▸ hp)
      simp only [b, if_neg e, C]
      rw [show n * (q * w p) = q * (n * w p) by ring]
      exact Nat.mul_lt_mul_of_pos_left hlt hq.pos
  · intro p hp
    rw [hsupport] at hp
    rw [hT p hp]
    rcases Finset.mem_insert.mp hp with rfl | hp
    · simp only [b, ex, if_pos rfl, pow_one]
      exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right p (M-E))).add (Nat.ModEq.refl 1)
    · have e : p ≠ q := fun he => hqnot (he ▸ hp)
      simp only [b, ex, if_neg e]
      exact ((hmode p hp).mul_left q).symm.trans (hqE.of_dvd (Finset.dvd_prod_of_mem P hp))
  · intro p hp s hs hne
    rw [hsupport] at hp hs
    rw [hT s hs]
    rcases Finset.mem_insert.mp hp with rfl | hp
    · have hs' := (Finset.mem_insert.mp hs).resolve_left hne
      simpa only [ex, if_neg hne] using hqzero.of_dvd (Finset.dvd_prod_of_mem P hs')
    · have epq : p ≠ q := fun he => hqnot (he ▸ hp)
      rcases Finset.mem_insert.mp hs with rfl | hs
      · simp only [b, if_neg epq, ex, if_pos rfl, pow_one]
        exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right s (w p))
      · have esq : s ≠ q := fun he => hqnot (he ▸ hs)
        simpa only [b, ex, if_neg epq, if_neg esq] using
          (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (hdivW p s hp hs hne) q) :
            q * w p ≡ 0 [MOD P s])
  · rw [hsupport, Finset.sum_insert hqnot]
    have hbE : ∑ p ∈ S, b p = q * E := by
      dsimp [E]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      exact if_neg (show p ≠ q from fun h => hqnot (h ▸ hp))
    rw [hbE]
    exact hh

private theorem scaled_prime_data {n k C : ℕ} (hk : 0 < k) (hkn : k ≤ n) (hC : 0 < C)
    (hcover : ∀ p, Nat.Prime p → p ≤ n → p ∈ C.primeFactors)
    (hlarge : ∀ p ∈ C.primeFactors, n < p ^ C.factorization p) :
    k ∣ C ∧ 0 < C / k ∧ (C / k).primeFactors = C.primeFactors := by
  have hstrict p (hp : p ∈ C.primeFactors) : k.factorization p < C.factorization p := by
    by_contra! hh
    have hd := (Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hk.ne' |>.2 hh
    have hle := Nat.le_of_dvd hk hd
    exact (not_le_of_gt (hlarge p hp)) (hle.trans hkn)
  have hle : k.factorization ≤ C.factorization := by
    intro p
    by_cases hp : p ∈ k.primeFactors
    · have pp := Nat.prime_of_mem_primeFactors hp
      have hd := (Nat.mem_primeFactors_of_ne_zero hk.ne').mp hp |>.2
      exact (hstrict p (hcover p pp ((Nat.le_of_dvd hk hd).trans hkn))).le
    · rw [show k.factorization p = 0 from Finsupp.notMem_support_iff.mp (by simpa using hp)]
      exact Nat.zero_le _
  have hd := (Nat.factorization_le_iff_dvd hk.ne' hC.ne').mp hle
  have he := Nat.mul_div_cancel' hd
  have hpos : 0 < C / k := Nat.div_pos (Nat.le_of_dvd hC hd) hk
  refine ⟨hd, hpos, ?_⟩
  ext p
  have hh : C.factorization p = k.factorization p + (C / k).factorization p := by
    conv_lhs => rw [← he]
    rw [Nat.factorization_mul hk.ne' hpos.ne', Finsupp.add_apply]
  simp only [← Nat.support_factorization, Finsupp.mem_support_iff]
  constructor
  · omega
  · intro hp
    have hh' := hstrict p (by simpa using Finsupp.mem_support_iff.mpr hp)
    omega

private theorem chain (n : ℕ) (hn : 0 < n) :
    ∃ N : ℕ → ℕ, ∃ B : Finset ℕ, ∀ k : ℕ, 1 ≤ k → k ≤ n →
      N 1 = k * N k ∧ IsBasis (N k) B ∧ ∑ v ∈ B, v = k * N k + 1 := by
  obtain ⟨C, b, hC, hcard, hcover, hbig, hone, hzero, hsum⟩ := construct n hn
  have hinj : Set.InjOn b (↑C.primeFactors : Set ℕ) := by
    intro p hp q hq he
    by_contra! hne
    have hh := hzero q hq p hp hne
    rw [← he] at hh
    have hmod := (hone p hp).symm.trans hh
    have hlt : 1 < p ^ C.factorization p := (show 1 ≤ n by omega).trans_lt (hbig p hp).1
    exact one_ne_zero (hmod.eq_of_lt_of_lt hlt (by omega))
  refine ⟨fun k => C / k, C.primeFactors.image b, ?_⟩
  intro k hk hkn
  obtain ⟨hd, hpos, hpr⟩ :=
    scaled_prime_data hk hkn hC hcover (fun p hp => (hbig p hp).1)
  have he := Nat.mul_div_cancel' hd
  have hcd : C / k ∣ C := ⟨k, by rw [mul_comm]; exact he.symm⟩
  refine ⟨by change C / 1 = k * (C / k); rw [Nat.div_one, he], ?_, ?_⟩
  · refine ⟨hpos, by rwa [hpr], ?_⟩
    rw [← hpr]
    apply basis_of_residues hpos
    · intro p hp
      rw [hpr] at hp
      have hb : k * b p < C :=
        (Nat.mul_le_mul_right _ hkn).trans_lt (hbig p hp).2
      rw [← he] at hb
      exact Nat.lt_of_mul_lt_mul_left hb
    · intro p hp
      have hp' : p ∈ C.primeFactors := by rwa [hpr] at hp
      exact (hone p hp').of_dvd (Nat.ordProj_dvd_ordProj_of_dvd hC.ne' hcd p)
    · intro p hp r hr hne
      rw [hpr] at hp hr
      exact (hzero p hp r hr hne).of_dvd (Nat.ordProj_dvd_ordProj_of_dvd hC.ne' hcd r)
  · rw [Finset.sum_image hinj, he]
    exact hsum

end IsospectralChain

theorem OMA.solution : type_of% @OMA.S_oeis_a335084.main := IsospectralChain.chain
