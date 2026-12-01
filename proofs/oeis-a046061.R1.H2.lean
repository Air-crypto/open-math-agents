import OMAReductions.R_oeis_a046061_R1

namespace A046061Finite

open Finset Nat

private def geom (q e : ℕ) : ℕ := ∑ i ∈ Finset.range (e+1), q^i

private def constant (B : ℕ) : ℕ := 2*(B+1)^(B+1)

private theorem geom_pos (q e : ℕ) : 0 < geom q e := by
  unfold geom
  have h0 : 0 ∈ Finset.range (e+1) := Finset.mem_range.mpr (by omega)
  have h := Finset.single_le_sum (fun i _ => Nat.zero_le (q^i)) h0
  simp only [pow_zero] at h
  exact h

private theorem value_le {p x : ℕ} (hp : p.Prime) (hx : 0 < x) :
    padicValNat p x ≤ x := by
  have h : p^(padicValNat p x) ≤ x := Nat.le_of_dvd hx pow_padicValNat_dvd
  have h' : padicValNat p x < p ^ padicValNat p x := Nat.lt_pow_self hp.one_lt
  omega

private theorem val_le_of_dvd {p x y : ℕ} (hp : p.Prime) (hy : y ≠ 0) (h : x ∣ y) :
    padicValNat p x ≤ padicValNat p y := by
  let : Fact p.Prime := ⟨hp⟩
  exact (padicValNat_dvd_iff_le hy).mp (pow_padicValNat_dvd.trans h)

private theorem geom_dvd {q e : ℕ} (hq : 1 ≤ q) : geom q e ∣ q^(e+1)-1 := by
  unfold geom
  rw [← geom_sum_mul_of_one_le hq]
  exact dvd_mul_right _ _

private theorem pow_sub_one_dvd_multiple {q m k : ℕ} (hq : 0 < q) :
    q^m-1 ∣ q^(m*k)-1 := by
  rw [pow_mul, ← geom_sum_mul_of_one_le (show 1 ≤ q^m from pow_pos hq _)]
  exact dvd_mul_left _ _

private theorem geom_own_prime (p e : ℕ) (hp : p.Prime) : padicValNat p (geom p e) = 0 := by
  apply padicValNat.eq_zero_of_not_dvd
  rw [← ZMod.natCast_eq_zero_iff]
  have h : (geom p e : ZMod p) = 1 := by
    unfold geom
    push_cast
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  let : Fact p.Prime := ⟨hp⟩
  rw [h]
  exact one_ne_zero

/-- Every local divisor sum has a bounded valuation, apart from the cost of its length. -/
private theorem local_bound {B p q e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpb : p ≤ B) (hqb : q ≤ B) :
    padicValNat p (geom q e) ≤ constant B + padicValNat p (e+1) := by
  by_cases h : p = q
  · subst q
    rw [geom_own_prime p e hp]
    exact Nat.zero_le _
  have hnot : ¬ p ∣ q := fun hd => h ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
  have hq1 := hq.one_lt
  let m := e+1
  have hgeom : geom q e ∣ q^m-1 := geom_dvd hq1.le
  have hconst : B+1 ≤ (B+1)^(B+1) := by
    conv_lhs => rw [← pow_one (B+1)]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  rcases Nat.even_or_odd p with hev | hod
  · have hp2 := (Nat.Prime.even_iff hp).mp hev
    subst p
    have hdiv := hgeom.trans (pow_sub_one_dvd_multiple (m:=m) (k:=2) hq.pos)
    have hh : 1 < q^(m*2) := Nat.one_lt_pow (by dsimp [m]; omega) hq1
    have ht := val_le_of_dvd hp (by omega : q^(m*2)-1 ≠ 0) hdiv
    have hlte := padicValNat.pow_two_sub_one hq1 hnot
      (n:=m*2) (by dsimp [m]; omega) (even_two.mul_left m)
    let : Fact (Nat.Prime 2) := ⟨hp⟩
    rw [padicValNat.mul (by dsimp [m]; omega) (by decide), padicValNat_self] at hlte
    have ha := value_le hp (show 0 < q+1 by omega)
    have hb := value_le hp (show 0 < q-1 by omega)
    unfold constant
    change _ ≤ _ + padicValNat _ m
    omega
  · let : Fact p.Prime := ⟨hp⟩
    let k := p-1
    have hk : 0 < k := by have := hp.two_le; dsimp [k]; omega
    let A := q^k
    have hA : 1 < A := Nat.one_lt_pow hk.ne' hq1
    have hAn : ¬ p ∣ A := fun hd => hnot (hp.dvd_of_dvd_pow hd)
    have hF := Nat.ModEq.pow_card_sub_one_eq_one hp ((Nat.coprime_primes hq hp).mpr (Ne.symm h))
    have hAmod : p ∣ A-1 := by exact (Nat.modEq_zero_iff_dvd.mp ((show A ≡ 1 [MOD p] from hF).sub hA.le (le_refl 1) (Nat.ModEq.refl 1)))
    have hD : geom q e ∣ A^m-1 := by
      change geom q e ∣ (q^k)^m-1
      rw [←pow_mul, mul_comm k m]
      exact hgeom.trans (pow_sub_one_dvd_multiple hq.pos)
    have hAp : 1 < A^m := Nat.one_lt_pow (by dsimp [m]; omega) hA
    have hv := val_le_of_dvd hp (by omega : A^m-1 ≠ 0) hD
    rw [← one_pow m, padicValNat.pow_sub_pow hod hA hAmod hAn (by dsimp [m]; omega)] at hv
    have haux := value_le hp (show 0 < A-1 by omega)
    have hAB : A ≤ (B+1)^(B+1) :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by dsimp [k]; omega))
    unfold constant
    change _ ≤ _ + padicValNat _ m
    omega


private theorem sq_le_exp (m : ℕ) : m^2 ≤ 4*2^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    by_cases hm : m < 3
    · interval_cases m <;> decide
    · have h : (m+1)^2 ≤ 2*m^2 := by nlinarith [Nat.mul_le_mul_left m (show 3 ≤ m by omega)]
      calc
        (m+1)^2 ≤ 2*m^2 := h
        _ ≤ 2*(4*2^m) := Nat.mul_le_mul_left _ ih
        _ = 4*2^(m+1) := by rw [pow_succ]; ring

/-- An explicit bound for all positive integers of integral abundancy on a fixed prime support. -/
theorem global_bound (B n : ℕ) (hn : 0 < n)
    (hs : ∀ q ∈ n.primeFactors, q ≤ B) (hd : n ∣ ArithmeticFunction.sigma 1 n) :
    n ≤ (B+1) ^ (B * (B * (constant B + 8*(B+1)*(constant B+1)))) := by
  by_cases hn1 : n = 1
  · subst n; exact Nat.succ_le_of_lt (pow_pos (by omega) _)
  have hn' : n ≠ 0 := hn.ne'
  have hN := Nat.nonempty_primeFactors.mpr (show 1 < n by omega)
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image n.primeFactors n.factorization hN
  let E := n.factorization p
  have hE (q : ℕ) (hq : q ∈ n.primeFactors) : n.factorization q ≤ E := hmax q hq
  have hpp := Nat.prime_of_mem_primeFactors hp
  obtain ⟨q₀, hq₀, hmaxval⟩ :=
    Finset.exists_max_image n.primeFactors (fun q => padicValNat p (n.factorization q+1)) hN
  let M := padicValNat p (n.factorization q₀+1)
  have hpow : 2^M ≤ E+1 :=
    (Nat.pow_le_pow_left hpp.two_le _).trans
      ((Nat.le_of_dvd (Nat.succ_pos _) pow_padicValNat_dvd).trans (Nat.add_le_add_right (hE q₀ hq₀) 1))
  have hc : n.primeFactors.card ≤ B := by
    calc
      _ ≤ (Finset.Icc 1 B).card := Finset.card_le_card (fun q hq =>
        Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hq).pos, hs q hq⟩)
      _ = B := by rw [Nat.card_Icc]; omega
  have hσ : ArithmeticFunction.sigma 1 n = ∏ q ∈ n.primeFactors, geom q (n.factorization q) := by
    rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn']
    simp [geom]
  have hσpos : 0 < ArithmeticFunction.sigma 1 n := by
    rw [hσ]
    exact Finset.prod_pos (fun q _ => geom_pos q _)
  have hEv : E ≤ (ArithmeticFunction.sigma 1 n).factorization p := by
    exact (Nat.factorization_le_iff_dvd hn' hσpos.ne').mpr hd p
  rw [hσ, Nat.factorization_prod_apply (fun q _ => (geom_pos q _).ne')] at hEv
  have hEM : E ≤ B*(constant B+M) := by
    calc
      E ≤ ∑ q ∈ n.primeFactors, (geom q (n.factorization q)).factorization p := hEv
      _ ≤ ∑ _q ∈ n.primeFactors, (constant B+M) := by
        refine Finset.sum_le_sum fun q hq => ?_
        rw [Nat.factorization_def _ hpp]
        exact (local_bound hpp (Nat.prime_of_mem_primeFactors hq) (hs p hp) (hs q hq)).trans
          (Nat.add_le_add_left (hmaxval q hq) _)
      _ ≤ B*(constant B+M) := by
        simpa only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] using Nat.mul_le_mul_right (constant B+M) hc
  let L := 8*(B+1)*(constant B+1)
  have hML : M ≤ L := by
    by_contra! h
    have h₁ : 8*B ≤ M := by dsimp [L] at h; nlinarith
    have h₂ : 8*(B*constant B+1) ≤ M := by dsimp [L] at h; nlinarith
    have h₃ : M^2 ≤ 4*(B*(constant B+M)+1) := (sq_le_exp M).trans
      (Nat.mul_le_mul_left _ (hpow.trans (Nat.add_le_add_right hEM 1)))
    have h₄ : 8*B*M ≤ M^2 := by simpa [pow_two, mul_assoc] using Nat.mul_le_mul_right M h₁
    have hm : 2 ≤ M := by nlinarith
    have h₅ : 2*M ≤ M^2 := by simpa [pow_two] using Nat.mul_le_mul_right M hm
    nlinarith
  have he : E ≤ B*(constant B+L) := hEM.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hML _))
  calc
    n = ∏ q ∈ n.primeFactors, q ^ n.factorization q := Nat.prod_primeFactors_pow_factorization hn'
    _ ≤ ∏ _q ∈ n.primeFactors, (B+1)^(B*(constant B+L)) := by
      refine Finset.prod_le_prod' fun q hq => ?_
      exact (Nat.pow_le_pow_left (by have := hs q hq; omega) _).trans
        (Nat.pow_le_pow_right (by omega) ((hE q hq).trans he))
    _ ≤ (B+1) ^ (B * (B * (constant B + L))) := by
      rw [Finset.prod_const, ← pow_mul]
      apply Nat.pow_le_pow_right (by omega)
      calc
        (B * (constant B + L)) * n.primeFactors.card ≤ (B * (constant B + L)) * B :=
          Nat.mul_le_mul_left _ hc
        _ = B * (B * (constant B + L)) := by ac_rfl

end A046061Finite

/-- The bounded-support finiteness step follows from the effective bound. -/
theorem OMA.solution : OMA.R_oeis_a046061_R1.H2 := by
  intro B
  apply (Set.finite_le_nat ((B+1) ^ (B * (B * (A046061Finite.constant B +
      8*(B+1)*(A046061Finite.constant B+1)))))).subset
  intro n hn
  change n ≤ _
  obtain ⟨⟨hnpos, hsum⟩, hsupp⟩ := hn
  apply A046061Finite.global_bound B n hnpos hsupp
  rw [ArithmeticFunction.sigma_one_apply, hsum]
  exact dvd_mul_left _ _
