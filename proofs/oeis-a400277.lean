import OMAStatements.S_oeis_a400277

/-!
Source: https://oeis.org/A400277

For semiprimes, Vieta descent and the prime-square congruence give the
classification. For a rational polynomial, Schur's prime-divisor argument
and cyclotomic specialization give two congruences that persist throughout
a progression. For a continuous algebraic branch, each forward difference
is still algebraic. A nonzero high difference would eventually have fixed
sign and absolute value at least one at integer arguments, contradicting
the branch's polynomial growth. Newton interpolation gives the rational
polynomial on the integer tail.
-/

namespace OMA.A400277Proof

open OMA.S_oeis_a400277
open Polynomial Filter Set
open scoped Polynomial.Bivariate

private theorem no_coprime_quadratic (c : ℕ) (hc : 3 ≤ c) :
    ∀ x y : ℕ, x ≤ y → x.Coprime y →
      x ^ 2 + y ^ 2 ≠ c * x * y + c + 6 := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro y hxy hcop he
    by_cases hx0 : x = 0
    · subst x
      simp at hcop
      subst y
      simp at he
    by_cases hx1 : x = 1
    · subst x
      have e : y * y = c * y + c + 5 := by nlinarith
      have hcy : c < y := by
        by_contra! hy
        have h := Nat.mul_le_mul_right y hy
        nlinarith
      have hy2 : c + 2 ≤ y := by
        by_contra! hy
        have hy' : y = c + 1 := by omega
        rw [hy'] at e
        nlinarith
      have h := Nat.mul_le_mul_right y hy2
      nlinarith
    have hx2 : 2 ≤ x := by omega
    have hcx : y ≤ c * x := by
      by_contra! hy
      have hy' : c * x + 1 ≤ y := by omega
      have hmul := Nat.mul_le_mul_right y hy'
      have hx_sq : 4 ≤ x ^ 2 := by nlinarith
      have hcx2 := Nat.mul_le_mul_left c hx2
      nlinarith
    let r := c * x - y
    have hyr : y + r = c * x := Nat.add_sub_of_le hcx
    have hp : y * y + y * r = c * x * y := by
      linear_combination congrArg (y * ·) hyr
    have hrx : r < x := by
      by_contra! hr
      have en : 0 ≤ ((y:ℤ) - x) * ((r:ℤ) - x) := by
        apply mul_nonneg <;> omega
      have cm : 0 ≤ ((c:ℤ) - 2) * (x:ℤ)^2 := by
        exact mul_nonneg (by omega) (sq_nonneg _)
      zify at he hp hyr
      nlinarith
    have hrc : r.Coprime x := by
      apply Nat.coprime_of_dvd'
      intro d _hprime hdr hdx
      have hdy : d ∣ y := by
        have hd : d ∣ y + r := by
          rw [hyr, mul_comm]
          exact dvd_mul_of_dvd_left hdx _
        simpa using Nat.dvd_sub hd hdr
      have h := Nat.dvd_gcd hdx hdy
      change x.gcd y = 1 at hcop
      rwa [hcop] at h
    apply ih r hrx x hrx.le hrc
    have hm : r * y + r * r = c * r * x := by
      linear_combination congrArg (r * ·) hyr
    zify at he hp hm ⊢
    linear_combination he - hp + hm

private theorem semiprimes (p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    (p*q).totient ^ 2 % (p*q+1) = 4 ↔ p*q=4 ∨ p*q=6 := by
  wlog hpq : p ≤ q generalizing p q
  · rw [Nat.mul_comm p q]
    exact this q p hq hp (by omega)
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  constructor
  · intro h
    have h4 : 4 < p*q+1 := by
      nlinarith [Nat.mul_le_mul hp2 hq2]
    have hn : (p*q).totient ^ 2 ≡ 4 [MOD p*q+1] :=
      h.trans (Nat.mod_eq_of_lt h4).symm
    by_cases heq : p = q
    · subst q
      have hphi : (p*p).totient = p*(p-1) := by
        simpa [pow_succ] using Nat.totient_prime_pow_succ hp 1
      have hmod : ((p*p).totient : ℤ) ≡ -(p : ℤ) - 1 [ZMOD (p:ℤ)*p+1] := by
        apply Int.modEq_iff_dvd.mpr
        refine ⟨-1, ?_⟩
        rw [hphi, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
        ring
      have hm : (p:ℤ)^2+2*p+1 ≡ 4 [ZMOD (p:ℤ)*p+1] := by
        have hh : ((p*p).totient : ℤ)^2 ≡ 4 [ZMOD (p:ℤ)*p+1] := by
          exact_mod_cast hn
        convert (hmod.pow 2).symm.trans hh using 1 <;> ring
      have hd : (p:ℤ)*p+1 ∣ 2*(p:ℤ)-4 := by
        have hh := Int.modEq_iff_dvd.mp hm.symm
        convert Int.dvd_sub hh (dvd_refl ((p:ℤ)*p+1)) using 1 <;> ring
      have hz : 2*(p:ℤ)-4 = 0 := by
        have hn : 0 ≤ 2*(p:ℤ)-4 := by omega
        have hl : 2*(p:ℤ)-4 < (p:ℤ)*p+1 := by nlinarith [sq_nonneg ((p:ℤ)-1)]
        obtain ⟨k,hk⟩ := hd
        by_contra! hne
        have hk₁ : 1 ≤ k := by
          by_contra! hk₀
          have hp₀ : 0 ≤ (p:ℤ)*p+1 := by positivity
          have := mul_nonpos_of_nonneg_of_nonpos hp₀ (show k ≤ 0 by omega)
          omega
        have := mul_le_mul_of_nonneg_left hk₁ (show 0 ≤ (p:ℤ)*p+1 by positivity)
        nlinarith
      left
      have : p=2 := by omega
      simp [this]
    · have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr heq
      have hphi : (p*q).totient = (p-1)*(q-1) := by
        rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq]
      have hm : ((p*q).totient : ℤ) ≡ -((p:ℤ)+q) [ZMOD (p:ℤ)*q+1] := by
        apply Int.modEq_iff_dvd.mpr
        refine ⟨-1, ?_⟩
        rw [hphi, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
        ring
      have hh : ((p*q).totient : ℤ)^2 ≡ 4 [ZMOD (p:ℤ)*q+1] := by
        exact_mod_cast hn
      have hf : (4:ℤ) ≡ ((p:ℤ)+q)^2 [ZMOD (p:ℤ)*q+1] := by
        convert hh.symm.trans (hm.pow 2) using 1 <;> ring
      have hf' : 4 ≡ (p+q)^2 [MOD p*q+1] := by
        exact Int.natCast_modEq_iff.mp (by exact_mod_cast hf)
      let t := (p+q)^2 / (p*q+1)
      have ht : (p+q)^2 = t*(p*q+1) + 4 := by
        have hh' := Nat.mod_add_div ((p+q)^2) (p*q+1)
        rw [← hf', Nat.mod_eq_of_lt h4] at hh'
        simpa [t, Nat.mul_comm, Nat.add_comm] using hh'.symm
      have ht3 : 3 ≤ t := by
        by_contra! hlt
        have hmul := Nat.mul_le_mul_right (p*q+1) (show t ≤ 2 by omega)
        nlinarith [sq_nonneg ((p:ℤ)-(q:ℤ))]
      by_cases ht₃ : t=3
      · right
        have hq3 : 3 ≤ q := by omega
        have hpq6 := Nat.mul_le_mul hp2 hq3
        have hgap : 1 ≤ (q:ℤ)-(p:ℤ) := by omega
        have hgap2 : 1 ≤ ((q:ℤ)-(p:ℤ))^2 := by nlinarith
        rw [ht₃] at ht
        nlinarith
      by_cases ht₄ : t=4
      · have hg : ((q:ℤ)-p)^2 = 8 := by
          rw [ht₄] at ht
          nlinarith
        have hn : (0:ℤ) ≤ (q:ℤ)-p := by omega
        by_cases h : (q:ℤ)-p ≤ 2
        · nlinarith [mul_nonneg hn (show (0:ℤ) ≤ 2-((q:ℤ)-p) by omega)]
        · have : 3 ≤ (q:ℤ)-p := by omega
          nlinarith
      let c := t-2
      have hc : 3 ≤ c := by dsimp [c]; omega
      have hct : t=c+2 := by dsimp [c]; omega
      rw [hct] at ht
      exfalso
      apply no_coprime_quadratic c hc p q hpq hcop
      nlinarith
  · rintro (h | h) <;> rw [h] <;> decide


/-- The progression claim for continuous algebraic branches. -/
private def H1 : Prop :=
  ∀ f : ℝ → ℝ, Branches.Curve f → ∀ T : ℝ, ContinuousOn f (Ici T) →
    (∀ᶠ j : ℕ in atTop, ∃ z : ℤ, f j=(z:ℝ)) →
    (∀ b M : ℕ, ∃ j≥M, (b:ℝ)<f (j:ℕ)) →
    ∃ a d : ℕ, 0 < d ∧ ∀ k : ℕ, ∃ n : ℕ,
      f ((a+d*k:ℕ):ℝ)=(n:ℝ) ∧ 1<n ∧ ¬n.Prime ∧ remainder n≠4

/-- The progression claim for integer-valued rational polynomials. -/
private def H2 : Prop :=
  ∀ P : ℚ[X], 0 < P.natDegree → 0 < P.leadingCoeff →
    (∀ j : ℕ, ∃ z : ℤ, P.eval (j:ℚ)=(z:ℚ)) →
    ∃ a d : ℕ, 0 < d ∧ ∀ k : ℕ, ∃ n : ℕ,
      P.eval ((a+d*k:ℕ):ℚ)=(n:ℚ) ∧ 1<n ∧ ¬n.Prime ∧ remainder n≠4

open Polynomial Filter
open scoped Topology

private theorem eval_modEq (P : ℤ[X]) {m x y : ℤ} (h : x ≡ y [ZMOD m]) :
    P.eval x ≡ P.eval y [ZMOD m] := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simpa using hP.add hQ
  | monomial k a => simpa using (Int.ModEq.refl a).mul (h.pow k)

private theorem schur_nat_argument (P : ℤ[X]) (hP : 0 < P.natDegree) (B : ℕ) :
    ∃ p n : ℕ, B < p ∧ p.Prime ∧ (p : ℤ) ∣ P.eval (n:ℤ) := by
  let Q := P.map (Int.castRingHom ℝ)
  have hQ : 0 < Q.degree := by
    rw [show Q.degree = P.degree from Polynomial.degree_map_eq_of_injective Int.cast_injective _]
    exact Polynomial.natDegree_pos_iff_degree_pos.mp hP
  have hev (z : ℤ) : Q.eval (z : ℝ) = ((P.eval z : ℤ) : ℝ) := by
    change (P.map (Int.castRingHom ℝ)).eval (z:ℝ) = ((P.eval z : ℤ) : ℝ)
    rw [Polynomial.eval_map]
    exact Polynomial.eval₂_at_apply (p:=P) (Int.castRingHom ℝ) z
  have hlim : Tendsto (fun n : ℕ => |((P.eval (n:ℤ) : ℤ) : ℝ)|) atTop atTop := by
    have h := (Polynomial.abs_tendsto_atTop Q hQ).comp tendsto_natCast_atTop_atTop
    have heq : (fun n : ℕ => |((P.eval (n:ℤ) : ℤ) : ℝ)|) = (fun x => |Q.eval x|) ∘ (fun n : ℕ => (n : ℝ)) := by
      funext n
      simpa only [Int.cast_natCast, Function.comp_apply] using (congrArg abs (hev (n:ℤ))).symm
    rw [heq]
    exact h
  obtain ⟨v,hv⟩ := (hlim.eventually_gt_atTop 0).exists
  let g : ℤ := P.eval v
  have hg : g ≠ 0 := by
    intro h
    simpa [g, h] using hv
  let M : ℕ := (B+1).factorial
  let D : ℕ := g.natAbs ^ 2 * M
  have hD : 0 < D := mul_pos (pow_pos (Int.natAbs_pos.mpr hg) _) (Nat.factorial_pos _)
  have hf : Tendsto (fun t : ℕ => v + D*t) atTop atTop := by
    exact tendsto_atTop_mono (fun t => by
      have h := Nat.mul_le_mul_right t (show 1 ≤ D by omega)
      change t ≤ v + D * t
      omega) tendsto_id
  obtain ⟨t,ht⟩ := ((hlim.comp hf).eventually_gt_atTop |(g:ℝ)|).exists
  let n : ℕ := v+D*t
  have hn : (v : ℤ) ≡ (n : ℤ) [ZMOD g*(M:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨g*(t:ℤ), ?_⟩
    push_cast [n,D]
    rw [sq_abs]
    ring
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp (eval_modEq P hn)
  have hfact : P.eval (n:ℤ) = g*(1+(M:ℤ)*k) := by
    change P.eval (n:ℤ) - g = g*(M:ℤ)*k at hk
    linear_combination hk
  have hne : (1+(M:ℤ)*k).natAbs ≠ 1 := by
    intro hu
    change |(g:ℝ)| < |((P.eval (n:ℤ) : ℤ):ℝ)| at ht
    rw [hfact, Int.cast_mul, abs_mul] at ht
    have h' : |((1+(M:ℤ)*k : ℤ):ℝ)| = 1 := by
      have hcast := congrArg (fun x : ℕ => (x : ℝ)) hu
      simpa only [Nat.cast_natAbs, Nat.cast_one, Int.cast_abs] using hcast
    push_cast at h' ht
    simpa [h'] using ht
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hne
  have hpi : (p:ℤ) ∣ 1+(M:ℤ)*k := Int.natCast_dvd.mpr hpd
  refine ⟨p,n,?_,hp,?_⟩
  · by_contra! h
    have hpM : p ∣ M := Nat.dvd_factorial hp.pos (by omega)
    have hpMi : (p:ℤ) ∣ (M:ℤ)*k :=
      dvd_mul_of_dvd_left (by exact_mod_cast hpM) _
    have h1 : (p:ℤ) ∣ 1 := by
      convert Int.dvd_sub hpi hpMi using 1 <;> ring
    exact hp.ne_one (Nat.dvd_one.mp (by exact_mod_cast h1))
  · rw [hfact]
    exact dvd_mul_of_dvd_right hpi _

private theorem totient_remainder_obstruction {m p ell : ℕ}
    (hp : p.Prime) (hell : ell.Prime) (hell2 : 2 < ell)
    (hpm : p ∣ m) (hellp : ell ∣ p - 1) (hellm : ell ∣ m + 1) :
    m.totient ^ 2 % (m + 1) ≠ 4 := by
  intro h
  have hphi : ell ∣ m.totient := by
    apply dvd_trans _ (Nat.totient_dvd_of_dvd hpm)
    rwa [Nat.totient_prime hp]
  have hphi2 : ell ∣ m.totient ^ 2 := by
    simpa [pow_two] using dvd_mul_of_dvd_left hphi m.totient
  have h4 : ell ∣ 4 := by
    have hre := Nat.mod_add_div (m.totient ^ 2) (m + 1)
    have hdiv : ell ∣ m.totient ^ 2 - (m + 1) * (m.totient ^ 2 / (m + 1)) :=
      Nat.dvd_sub hphi2 (dvd_mul_of_dvd_left hellm _)
    have he : m.totient ^ 2 - (m + 1) * (m.totient ^ 2 / (m + 1)) = 4 := by omega
    rwa [he] at hdiv
  have h2 : ell ∣ 2 := by
    change ell ∣ 2 * 2 at h4
    exact (hell.dvd_mul.mp h4).elim id id
  exact (not_le_of_gt hell2) (Nat.le_of_dvd (by decide) h2)

private theorem progression_from_modular_roots (F : ℤ[X]) {D ell p u v N : ℕ}
    (hD_ell : ¬ ell ∣ D) (hD_p : ¬ p ∣ D)
    (hell : ell.Prime) (hell2 : 2 < ell) (hp : p.Prime) (hellp : ell ∣ p - 1)
    (hFu : (ell:ℤ) ∣ F.eval (u:ℤ) + (D:ℤ))
    (hFv : (p:ℤ) ∣ F.eval (v:ℤ))
    (hlater : ∀ j ≥ N, ∃ m : ℕ, p < m ∧ F.eval (j:ℤ) = (D:ℤ)*m) :
    ∃ a d : ℕ, 0 < d ∧ ∀ k : ℕ, ∃ m : ℕ,
      F.eval ((a+d*k:ℕ):ℤ) = (D:ℤ)*m ∧ 1 < m ∧ ¬m.Prime ∧
        m.totient ^ 2 % (m+1) ≠ 4 := by
  have help : ell ≠ p := by
    intro he
    subst ell
    have h := Nat.le_of_dvd (show 0 < p-1 by have := hp.two_le; omega) hellp
    omega
  let a₀ := Nat.chineseRemainder ((Nat.coprime_primes hell hp).2 help) u v
  let d := ell*p
  have hd : 0 < d := Nat.mul_pos hell.pos hp.pos
  refine ⟨a₀.val+d*N,d,hd,?_⟩
  intro k
  let j := a₀.val+d*N+d*k
  have hNj : N ≤ j := by
    have hm := Nat.mul_le_mul_right N (show 1 ≤ d by omega)
    dsimp [j]
    omega
  obtain ⟨m,hm,he⟩ := hlater j hNj
  have hjell : j ≡ u [MOD ell] := by
    have hdiv : ell ∣ d*N+d*k := by
      apply dvd_add <;> exact dvd_mul_of_dvd_left (dvd_mul_right ell p) _
    have hmod := (Nat.modEq_zero_iff_dvd.mpr hdiv)
    simpa [j, Nat.add_assoc] using a₀.prop.1.add hmod
  have hjp : j ≡ v [MOD p] := by
    have hdiv : p ∣ d*N+d*k := by
      apply dvd_add <;> exact dvd_mul_of_dvd_left (dvd_mul_left p ell) _
    have hmod := (Nat.modEq_zero_iff_dvd.mpr hdiv)
    simpa [j, Nat.add_assoc] using a₀.prop.2.add hmod
  have hFu' : (ell:ℤ) ∣ F.eval (j:ℤ) + (D:ℤ) := by
    have hh := (eval_modEq F (Int.natCast_modEq_iff.mpr hjell)).add (Int.ModEq.refl (D:ℤ))
    exact Int.modEq_zero_iff_dvd.mp (hh.trans hFu.modEq_zero_int)
  have hFv' : (p:ℤ) ∣ F.eval (j:ℤ) :=
    Int.modEq_zero_iff_dvd.mp ((eval_modEq F (Int.natCast_modEq_iff.mpr hjp)).trans hFv.modEq_zero_int)
  have hpm : p ∣ m := by
    rw [he] at hFv'
    exact (hp.dvd_mul.mp (by exact_mod_cast hFv')).resolve_left hD_p
  have hEllM : ell ∣ m+1 := by
    rw [he] at hFu'
    have hh : ell ∣ D*m + D := by exact_mod_cast hFu'
    rw [show D*m + D = D*(m+1) by ring] at hh
    exact (hell.dvd_mul.mp hh).resolve_left hD_ell
  refine ⟨m,he,?_,?_,totient_remainder_obstruction hp hell hell2 hpm hellp hEllM⟩
  · have := hp.two_le
    omega
  · intro hmP
    exact (hmP.eq_one_or_self_of_dvd p hpm).elim hp.ne_one (by omega)

open scoped nonZeroDivisors

private theorem rational_progression_of_simultaneous_roots
    (roots : ∀ (F : ℤ[X]), 0 < F.natDegree → ∀ ell : ℕ, ell.Prime →
      ∀ B : ℕ, ∃ p v : ℕ, B < p ∧ p.Prime ∧ ell ∣ p-1 ∧ (p:ℤ) ∣ F.eval (v:ℤ))
    (P : ℚ[X]) (hP : 0 < P.natDegree) (hp : 0 < P.leadingCoeff)
    (hint : ∀ j : ℕ, ∃ z : ℤ, P.eval (j:ℚ) = (z:ℚ)) :
    ∃ a d : ℕ, 0 < d ∧ ∀ k : ℕ, ∃ m : ℕ,
      P.eval ((a+d*k:ℕ):ℚ) = (m:ℚ) ∧ 1 < m ∧ ¬m.Prime ∧
        m.totient ^ 2 % (m+1) ≠ 4 := by
  let F₀ := IsLocalization.integerNormalization ℤ⁰ P
  obtain ⟨c,hc,hF₀⟩ := IsLocalization.integerNormalization_spec ℤ⁰ P
  have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
  let D := c.natAbs ^ 2
  let F : ℤ[X] := C c * F₀
  have hD : 0 < D := pow_pos (Int.natAbs_pos.mpr hc0) _
  have hF₀' : F₀.map (Int.castRingHom ℚ) = C (c:ℚ) * P := by
    simpa [Algebra.smul_def, Polynomial.algebraMap_apply] using hF₀
  have hF : F.map (Int.castRingHom ℚ) = C (D:ℚ)*P := by
    change (C c * F₀).map _ = _
    rw [Polynomial.map_mul, Polynomial.map_C, hF₀', ← mul_assoc, ← C_mul]
    congr 2
    change (c:ℚ)*(c:ℚ) = ((c.natAbs^2:ℕ):ℚ)
    rw [Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, pow_two]
  have hdeg : F.natDegree = P.natDegree := by
    rw [← Polynomial.natDegree_map_eq_of_injective (f:=Int.castRingHom ℚ) Int.cast_injective,
      hF, Polynomial.natDegree_C_mul (by exact_mod_cast hD.ne')]
  have hG : 0 < (F+C (D:ℤ)).natDegree := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C, hdeg]; exact hP),hdeg]
    exact hP
  obtain ⟨ell,u,hellB,hell,hFu⟩ := schur_nat_argument (F+C (D:ℤ)) hG (max 2 D)
  rw [Polynomial.eval_add, Polynomial.eval_C] at hFu
  have hell2 : 2 < ell := (le_max_left 2 D).trans_lt hellB
  have hellD : ¬ ell ∣ D := fun hh => (not_le_of_gt ((le_max_right 2 D).trans_lt hellB)) (Nat.le_of_dvd hD hh)
  obtain ⟨p,v,hpD,hpr,hellp,hFv⟩ := roots F (hdeg.symm ▸ hP) ell hell D
  have hDp : ¬ p ∣ D := fun hh => (not_le_of_gt hpD) (Nat.le_of_dvd hD hh)
  have hFeval (j : ℕ) : ((F.eval (j:ℤ) : ℤ):ℚ) = (D:ℚ)*P.eval (j:ℚ) := by
    have hv := congrArg (Polynomial.eval (j:ℚ)) hF
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map] at hv
    calc
      _ = F.eval₂ (Int.castRingHom ℚ) ((j:ℤ):ℚ) :=
        (Polynomial.eval₂_at_apply (p:=F) (Int.castRingHom ℚ) (j:ℤ)).symm
      _ = _ := by simpa only [Int.cast_natCast] using hv
  let Pℝ := P.map (Rat.castHom ℝ)
  have hPrdeg : 0 < Pℝ.degree := by
    rw [show Pℝ.degree = P.degree from Polynomial.degree_map_eq_of_injective Rat.cast_injective _]
    exact Polynomial.natDegree_pos_iff_degree_pos.mp hP
  have hPrlc : 0 ≤ Pℝ.leadingCoeff := by
    rw [show Pℝ.leadingCoeff = (P.leadingCoeff:ℝ) from Polynomial.leadingCoeff_map_of_injective Rat.cast_injective _]
    exact_mod_cast hp.le
  have hPeval (j : ℕ) : Pℝ.eval (j:ℝ) = ((P.eval (j:ℚ):ℚ):ℝ) := by
    change (P.map (Rat.castHom ℝ)).eval (j:ℝ) = _
    rw [Polynomial.eval_map]
    simpa using Polynomial.eval₂_at_apply (p:=P) (Rat.castHom ℝ) (j:ℚ)
  have hlim : Tendsto (fun j : ℕ => Pℝ.eval (j:ℝ)) atTop atTop :=
    (Pℝ.tendsto_atTop_of_leadingCoeff_nonneg hPrdeg hPrlc).comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim.eventually_gt_atTop (p:ℝ))
  have hLater : ∀ j ≥ N, ∃ m : ℕ, p < m ∧ F.eval (j:ℤ) = (D:ℤ)*m := by
    intro j hj
    obtain ⟨z,hz⟩ := hint j
    have hzgt : (p:ℤ) < z := by
      have h := hN j hj
      simp only [hPeval, hz, Rat.cast_intCast] at h
      exact_mod_cast h
    have hzn : (z.toNat:ℤ) = z := Int.toNat_of_nonneg (by omega)
    refine ⟨z.toNat,by exact_mod_cast (hzn.symm ▸ hzgt),?_⟩
    have he := hFeval j
    rw [hz] at he
    exact_mod_cast (show ((F.eval (j:ℤ):ℤ):ℚ) = (D:ℚ)*((z.toNat:ℤ):ℚ) by rwa [hzn])
  obtain ⟨a,d,hd,hadv⟩ := progression_from_modular_roots F hellD hDp hell hell2 hpr hellp hFu hFv hLater
  refine ⟨a,d,hd,?_⟩
  intro k
  obtain ⟨m,hm,hgt,hnp,hr⟩ := hadv k
  refine ⟨m,?_,hgt,hnp,hr⟩
  have hf := hFeval (a+d*k)
  rw [hm, Int.cast_mul, Int.cast_natCast, Int.cast_natCast] at hf
  exact (mul_left_cancel₀ (by exact_mod_cast hD.ne') hf).symm

private theorem normalize_rat_poly (P : ℚ[X]) :
    ∃ (D : ℤ) (F : ℤ[X]), D ≠ 0 ∧ F.map (Int.castRingHom ℚ) = C (D:ℚ) * P := by
  obtain ⟨d,hd,h⟩ := IsLocalization.integerNormalization_spec ℤ⁰ P
  refine ⟨d,IsLocalization.integerNormalization ℤ⁰ P,nonZeroDivisors.ne_zero hd,?_⟩
  simpa [Algebra.smul_def, Polynomial.algebraMap_apply] using h

private theorem make_integer_relation {E : Type*} [Field E] [Algebra ℚ E]
    {theta : E} (F : ℤ[X]) {alpha : E} (ha : aeval alpha F = 0)
    (A : ℚ[X]) (hA : aeval theta A = alpha) 
    (m : ℤ[X]) (b : ℤ) (hm : m.map (Int.castRingHom ℚ) = C (b:ℚ)* minpoly ℚ theta) :
    ∃ (d c : ℤ) (U W : ℤ[X]), d ≠ 0 ∧ c ≠ 0 ∧
      C (b*c) * ((F.scaleRoots d).comp U) = m*W := by
  obtain ⟨d,U,hd,hU⟩ := normalize_rat_poly A
  have hUev : aeval theta U = algebraMap ℤ E d * alpha := by
    have h := congrArg (aeval theta : ℚ[X] →ₐ[ℚ] E) hU
    change aeval theta (U.map (algebraMap ℤ ℚ)) = _ at h
    rw [Polynomial.aeval_map_algebraMap ℚ] at h
    simpa [hA] using h
  let H := (F.scaleRoots d).comp U
  have hH : aeval theta (H.map (Int.castRingHom ℚ)) = 0 := by
    change aeval theta (H.map (algebraMap ℤ ℚ)) = 0
    rw [Polynomial.aeval_map_algebraMap ℚ]
    change aeval theta ((F.scaleRoots d).comp U) = _
    rw [Polynomial.aeval_comp, hUev]
    exact Polynomial.scaleRoots_aeval_eq_zero ha
  obtain ⟨R,hR⟩ := minpoly.dvd ℚ theta hH
  obtain ⟨c,W,hc,hW⟩ := normalize_rat_poly R
  refine ⟨d,c,U,W,hd,hc,?_⟩
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  change (C (b*c) * H).map _ = _
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul, hm, hW, hR]
  simp only [map_mul]
  change C (b:ℚ) * C (c:ℚ) * (minpoly ℚ theta * R) =
    (C (b:ℚ)*minpoly ℚ theta) * (C (c:ℚ)*R)
  ring

private theorem modular_root_of_relation (F M U W : ℤ[X]) {p t : ℕ} [Fact p.Prime]
    {b c d : ℤ} (hb : (b:ZMod p) ≠ 0) (hc : (c:ZMod p) ≠ 0)
    (hd : (d:ZMod p) ≠ 0) (hM : (p:ℤ) ∣ M.eval (t:ℤ))
    (hrel : C (b*c) * ((F.scaleRoots d).comp U) = M*W) :
    ∃ v : ℕ, (p:ℤ) ∣ F.eval (v:ℤ) := by
  let f := Int.castRingHom (ZMod p)
  have hm : eval₂ f (t:ZMod p) M = 0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (M.eval (t:ℤ)) p).mpr hM
  have hrel' := congrArg (eval₂ f (t:ZMod p)) hrel
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_mul, hm, zero_mul,
    Polynomial.eval₂_comp] at hrel'
  have hf0 : eval₂ f (eval₂ f (t:ZMod p) U) (F.scaleRoots d) = 0 :=
    (mul_eq_zero.mp hrel').resolve_left (by simpa using mul_ne_zero hb hc)
  let w := (d:ZMod p)⁻¹ * eval₂ f (t:ZMod p) U
  have hw : f d * w = eval₂ f (t:ZMod p) U := by
    change (d:ZMod p)*((d:ZMod p)⁻¹*_) = _
    simp [← mul_assoc, hd]
  rw [← hw, Polynomial.scaleRoots_eval₂_mul] at hf0
  have hF : eval₂ f w F = 0 :=
    (mul_eq_zero.mp hf0).resolve_left (pow_ne_zero _ hd)
  refine ⟨w.val,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
  have hwval : ((w.val:ℤ):ZMod p) = w := by simp
  change f (F.eval (w.val:ℤ)) = 0
  rw [← Polynomial.eval₂_at_apply]
  change eval₂ f ((w.val:ℤ):ZMod p) F = 0
  rwa [hwval]

private theorem simultaneous_modular_roots (F G : ℤ[X])
    (hF : 0 < F.natDegree) (hG : 0 < G.natDegree) (B : ℕ) :
    ∃ p u v : ℕ, B < p ∧ p.Prime ∧ (p:ℤ) ∣ F.eval (u:ℤ) ∧ (p:ℤ) ∣ G.eval (v:ℤ) := by
  let L := AlgebraicClosure ℚ
  letI : Algebra.IsAlgebraic ℚ L := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨alpha,ha⟩ := IsAlgClosed.exists_aeval_eq_zero L F (natDegree_pos_iff_degree_pos.mp hF).ne'
  obtain ⟨beta,hb⟩ := IsAlgClosed.exists_aeval_eq_zero L G (natDegree_pos_iff_degree_pos.mp hG).ne'
  let E := IntermediateField.adjoin ℚ ({alpha,beta} : Set L)
  haveI : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin_pair
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) alpha).isIntegral
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) beta).isIntegral
  let a : E := ⟨alpha,IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let b : E := ⟨beta,IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  have haE : aeval a F = 0 := by
    let i := IsScalarTower.toAlgHom ℤ E L
    apply i.injective
    calc
      i (aeval a F) = aeval (i a) F :=
        (Polynomial.aeval_algHom_apply (R:=ℤ) (F:=E →ₐ[ℤ] L) i a F).symm
      _ = 0 := ha
      _ = i 0 := (map_zero i).symm
  have hbE : aeval b G = 0 := by
    let i := IsScalarTower.toAlgHom ℤ E L
    apply i.injective
    calc
      i (aeval b G) = aeval (i b) G :=
        (Polynomial.aeval_algHom_apply (R:=ℤ) (F:=E →ₐ[ℤ] L) i b G).symm
      _ = 0 := hb
      _ = i 0 := (map_zero i).symm
  obtain ⟨theta,hgen⟩ := Field.exists_primitive_element ℚ E
  have hti : IsIntegral ℚ theta := Algebra.IsIntegral.isIntegral theta
  have hgen' : Algebra.adjoin ℚ ({theta}:Set E) = ⊤ :=
    Algebra.adjoin_eq_top_of_primitive_element hti.isAlgebraic hgen
  have repr (z : E) : ∃ P : ℚ[X], aeval theta P = z := by
    have hm : z ∈ Algebra.adjoin ℚ ({theta}:Set E) := by rw [hgen']; trivial
    rwa [Algebra.adjoin_singleton_eq_range_aeval] at hm
  obtain ⟨A,hA⟩ := repr a
  obtain ⟨C',hC⟩ := repr b
  obtain ⟨s,M,hs,hM⟩ := normalize_rat_poly (minpoly ℚ theta)
  obtain ⟨dF,cF,UF,WF,hdF,hcF,hrelF⟩ := make_integer_relation F haE A hA M s hM
  obtain ⟨dG,cG,UG,WG,hdG,hcG,hrelG⟩ := make_integer_relation G hbE C' hC M s hM
  have hMdeg : 0 < M.natDegree := by
    rw [← Polynomial.natDegree_map_eq_of_injective (f:=Int.castRingHom ℚ) Int.cast_injective,
      hM, Polynomial.natDegree_C_mul (by exact_mod_cast hs)]
    exact minpoly.natDegree_pos hti
  let bound := B + s.natAbs + dF.natAbs + cF.natAbs + dG.natAbs + cG.natAbs
  obtain ⟨p,t,hpB,hp,hMt⟩ := schur_nat_argument M hMdeg bound
  letI : Fact p.Prime := ⟨hp⟩
  have nonzero {z : ℤ} (hz : z ≠ 0) (hzB : z.natAbs ≤ bound) : (z:ZMod p) ≠ 0 := by
    intro hzero
    have hdiv := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp hzero)
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hdiv
    omega
  have hs' := nonzero hs (by dsimp [bound]; omega)
  have hdF' := nonzero hdF (by dsimp [bound]; omega)
  have hcF' := nonzero hcF (by dsimp [bound]; omega)
  have hdG' := nonzero hdG (by dsimp [bound]; omega)
  have hcG' := nonzero hcG (by dsimp [bound]; omega)
  obtain ⟨u,hu⟩ := modular_root_of_relation F M UF WF hs' hcF' hdF' hMt hrelF
  obtain ⟨v,hv⟩ := modular_root_of_relation G M UG WG hs' hcG' hdG' hMt hrelG
  refine ⟨p,u,v,?_,hp,hu,hv⟩
  dsimp [bound] at hpB
  omega

private theorem cyclotomic_primes_for_poly (F : ℤ[X]) (hF : 0 < F.natDegree)
    (ell : ℕ) (hell : ell.Prime) (B : ℕ) :
    ∃ p v : ℕ, B < p ∧ p.Prime ∧ ell ∣ p-1 ∧ (p:ℤ) ∣ F.eval (v:ℤ) := by
  let G := cyclotomic ell ℤ
  have hG : 0 < G.natDegree := by
    change 0 < (cyclotomic ell ℤ).natDegree
    rw [natDegree_cyclotomic]
    exact Nat.totient_pos.mpr hell.pos
  obtain ⟨p,v,w,hpB,hp,hv,hw⟩ := simultaneous_modular_roots F G hF hG (max B ell)
  letI : Fact p.Prime := ⟨hp⟩
  have hellp : ell < p := (le_max_right B ell).trans_lt hpB
  have hell' : (ell:ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ ell := (ZMod.natCast_eq_zero_iff _ _).mp hz
    exact hellp.not_ge (Nat.le_of_dvd hell.pos hd)
  letI : NeZero (ell:ZMod p) := ⟨hell'⟩
  have hroot : (cyclotomic ell (ZMod p)).IsRoot (w:ZMod p) := by
    rw [Polynomial.IsRoot.def, ← Polynomial.map_cyclotomic_int ell (ZMod p), Polynomial.eval_map]
    simpa [G] using (ZMod.intCast_zmod_eq_zero_iff_dvd (G.eval (w:ℤ)) p).mpr hw
  have hprim : IsPrimitiveRoot (w:ZMod p) ell := Polynomial.isRoot_cyclotomic_iff.mp hroot
  refine ⟨p,v,(le_max_left B ell).trans_lt hpB,hp,?_,hv⟩
  rw [hprim.eq_orderOf]
  exact ZMod.orderOf_dvd_card_sub_one (hprim.ne_zero hell.ne_zero)

private theorem rational_progression_A400277 (P : ℚ[X]) (hP : 0 < P.natDegree)
    (hp : 0 < P.leadingCoeff) (hint : ∀ j : ℕ, ∃ z : ℤ, P.eval (j:ℚ) = (z:ℚ)) :
    ∃ a d : ℕ, 0 < d ∧ ∀ k : ℕ, ∃ m : ℕ,
      P.eval ((a+d*k:ℕ):ℚ) = (m:ℚ) ∧ 1 < m ∧ ¬m.Prime ∧
        m.totient ^ 2 % (m+1) ≠ 4 :=
  rational_progression_of_simultaneous_roots cyclotomic_primes_for_poly P hP hp hint

open Filter Polynomial Set
open scoped Polynomial.Bivariate Topology

private abbrev HasRelation (f : ℝ → ℝ) : Prop :=
  ∃ P : ℝ[X][Y], P ≠ 0 ∧ ∀ᶠ x in atTop, P.evalEval x (f x) = 0

private noncomputable def coefficientFunctions : ℝ[X] →+* (ℝ → ℝ) :=
  RingHom.pi fun x => Polynomial.evalRingHom x

private noncomputable def coefficientGerms : ℝ[X] →+* Germ (atTop : Filter ℝ) ℝ :=
  (Germ.coeRingHom _).comp coefficientFunctions

private theorem bivariate_eval₂ (P : ℝ[X][Y]) (x y : ℝ) :
    P.evalEval x y = eval₂ (Polynomial.evalRingHom x) y P := by
  calc
    _ = (P.map (Polynomial.evalRingHom x)).eval ((Polynomial.evalRingHom x) (C y)) :=
      (Polynomial.eval_map_apply (p:=P) (Polynomial.evalRingHom x) (C y)).symm
    _ = _ := by simp [Polynomial.eval_map]

private theorem evaluation_in_germs (f : ℝ → ℝ) (P : ℝ[X][Y]) :
    eval₂ coefficientGerms (f : Germ (atTop : Filter ℝ) ℝ) P =
      ((fun x => P.evalEval x (f x)) : Germ (atTop : Filter ℝ) ℝ) := by
  change eval₂ ((Germ.coeRingHom _).comp coefficientFunctions) ((Germ.coeRingHom _) f) P = _
  rw [← Polynomial.hom_eval₂ P coefficientFunctions (Germ.coeRingHom atTop) f]
  apply congrArg (fun f : ℝ → ℝ => (f : Germ (atTop : Filter ℝ) ℝ))
  funext x
  have hh := Polynomial.hom_eval₂ P coefficientFunctions (Pi.evalRingHom (fun _ : ℝ => ℝ) x) f
  have heq : (Pi.evalRingHom (fun _ : ℝ => ℝ) x).comp coefficientFunctions =
      Polynomial.evalRingHom x := by apply RingHom.ext; intro p; rfl
  rw [heq] at hh
  change eval₂ coefficientFunctions f P x = _
  rw [bivariate_eval₂]
  exact hh

private theorem algebraic_germ_sub {f g : ℝ → ℝ}
    (hf : HasRelation f) (hg : HasRelation g) : HasRelation (fun x => f x - g x) := by
  let : Algebra ℝ[X] (Germ (atTop : Filter ℝ) ℝ) := coefficientGerms.toAlgebra
  have isalg (v : ℝ → ℝ) (hv : HasRelation v) :
      IsAlgebraic ℝ[X] (v : Germ (atTop : Filter ℝ) ℝ) := by
    obtain ⟨P,hP,heval⟩ := hv
    refine ⟨P,hP,?_⟩
    change eval₂ coefficientGerms (v : Germ (atTop : Filter ℝ) ℝ) P = 0
    rw [evaluation_in_germs]
    exact Germ.coe_eq.mpr heval
  obtain ⟨Q,hQ,heval⟩ := (isalg f hf).sub (isalg g hg)
  refine ⟨Q,hQ,?_⟩
  change eval₂ coefficientGerms ((fun x => f x - g x) : Germ (atTop : Filter ℝ) ℝ) Q = 0 at heval
  rw [evaluation_in_germs] at heval
  exact Germ.coe_eq.mp heval

private theorem algebraic_germ_shift {f : ℝ → ℝ} (h : HasRelation f) :
    HasRelation (fun x => f (x + 1)) := by
  obtain ⟨P,hP,he⟩ := h
  let shift := Polynomial.compRingHom ((X : ℝ[X]) + 1)
  have hshift : Function.Injective shift := by
    apply Function.LeftInverse.injective (g:=Polynomial.compRingHom ((X : ℝ[X])-1))
    intro p
    change (p.comp ((X : ℝ[X])+1)).comp (X-1) = p
    rw [Polynomial.comp_assoc]
    simp
  refine ⟨P.map shift, (Polynomial.map_ne_zero_iff hshift).mpr hP,?_⟩
  have ht : Tendsto (fun x : ℝ => x+1) atTop atTop :=
    tendsto_atTop_mono (fun x => by change x ≤ x+1; linarith) tendsto_id
  filter_upwards [ht.eventually he] with x hx
  change P.evalEval (x+1) (f (x+1)) = 0 at hx
  rw [bivariate_eval₂] at hx ⊢
  have hc : (Polynomial.evalRingHom x).comp shift = Polynomial.evalRingHom (x+1) := by
    apply RingHom.ext
    intro p
    change (p.comp ((X : ℝ[X])+1)).eval x = p.eval (x+1)
    simp [Polynomial.eval_comp]
  simpa only [Polynomial.eval₂_map, hc] using hx

private theorem continuous_bivariate_along {f : ℝ → ℝ} {S : Set ℝ}
    (h : ContinuousOn f S) (Q : ℝ[X][Y]) :
    ContinuousOn (fun x => Q.evalEval x (f x)) S := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ =>
    convert hP.add hQ using 1
    funext x
    exact evalEval_add _ _ _ _
  | monomial n c =>
    have hc : Continuous (fun x : ℝ => c.eval x) := Polynomial.continuous _
    have heval (x : ℝ) : (Polynomial.monomial n c).evalEval x (f x) =
        c.eval x * (f x)^n := by
      rw [bivariate_eval₂, Polynomial.eval₂_monomial]
      rfl
    convert hc.continuousOn.mul (h.pow n) using 1
    funext x
    exact heval x

private theorem germ_zero_or_nozero {f : ℝ → ℝ} (hf : HasRelation f) {R : ℝ}
    (hc : ContinuousOn f (Ici R)) :
    (∀ᶠ x in atTop, f x = 0) ∨ (∀ᶠ x in atTop, f x ≠ 0) := by
  obtain ⟨P,hP,hPev⟩ := hf
  let d := P.natTrailingDegree
  have hdiv : (Y : ℝ[X][Y]) ^ d ∣ P := by
    apply Polynomial.X_pow_dvd_iff.mpr
    intro i hi
    by_contra! h
    exact hi.not_ge (Polynomial.natTrailingDegree_le_of_ne_zero h)
  obtain ⟨Q,hQ⟩ := hdiv
  have hc0 : Q.coeff 0 ≠ 0 := by
    have h := congrArg (fun A : ℝ[X][Y] => A.coeff d) hQ
    have heq : P.coeff d = Q.coeff 0 := by
      simpa only [Nat.sub_self, le_refl, if_true, Polynomial.coeff_X_pow_mul'] using h
    rw [← heq]
    exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hP
  have hnz := (Q.coeff 0).eventually_atTop_not_isRoot hc0
  obtain ⟨A,hA⟩ := eventually_atTop.mp hPev
  obtain ⟨B,hB⟩ := eventually_atTop.mp hnz
  let N := max R (max A B)
  have hNR : R ≤ N := le_max_left _ _
  have hNA : A ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hNB : B ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  let Tail := Ici N
  have : PreconnectedSpace Tail := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici
  have hct : ContinuousOn f Tail :=
    hc.mono (Ici_subset_Ici.mpr hNR)
  let Z : Set Tail := {x | f x = 0}
  have hZc : IsClosed Z :=
    isClosed_singleton.preimage (continuousOn_iff_continuous_domRestrict.mp hct)
  have hZe : Z = {x : Tail | Q.evalEval (x:ℝ) (f x) ≠ 0} := by
    ext x
    have hx : N ≤ x.val := x.prop
    change f x = 0 ↔ Q.evalEval (x:ℝ) (f x) ≠ 0
    constructor
    · intro h
      rw [h, Polynomial.evalEval, C_0, ← Polynomial.coeff_zero_eq_eval_zero]
      exact hB x (hNB.trans hx)
    · intro h
      have he := hA x (hNA.trans hx)
      rw [hQ, Polynomial.evalEval_mul, Polynomial.evalEval_pow, Polynomial.evalEval_X] at he
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp he).resolve_right h)
  have hZo : IsOpen Z := by
    rw [hZe]
    have hh := continuousOn_iff_continuous_domRestrict.mp (continuous_bivariate_along hct Q)
    exact isClosed_singleton.isOpen_compl.preimage hh
  rcases isClopen_iff.mp ⟨hZc,hZo⟩ with h | h
  · right
    refine eventually_atTop.mpr ⟨N,fun x hx hzero => ?_⟩
    have hm : (⟨x,hx⟩ : Tail) ∈ Z := hzero
    rw [h] at hm
    exact hm
  · left
    refine eventually_atTop.mpr ⟨N,fun x hx => ?_⟩
    have hm : (⟨x,hx⟩ : Tail) ∈ Z := h.symm ▸ mem_univ _
    exact hm

private theorem germ_eventual_sign {f : ℝ → ℝ} (hf : HasRelation f) {R : ℝ}
    (hc : ContinuousOn f (Ici R)) :
    (∀ᶠ x in atTop, f x = 0) ∨
    (∀ᶠ x in atTop, 0 < f x) ∨ (∀ᶠ x in atTop, f x < 0) := by
  rcases germ_zero_or_nozero hf hc with hz | hz
  · exact Or.inl hz
  obtain ⟨N,hN⟩ := eventually_atTop.mp hz
  let M := max R N
  have hM : f M ≠ 0 := hN M (le_max_right _ _)
  have hconn : IsPreconnected (f '' Ici M) :=
    isPreconnected_Ici.image f (hc.mono (Ici_subset_Ici.mpr (le_max_left _ _)))
  have h0 : (0:ℝ) ∉ f '' Ici M := by
    rintro ⟨x,hx,he⟩
    exact hN x ((le_max_right _ _).trans hx) he
  have hm : f M ∈ f '' Ici M := ⟨M,self_mem_Ici,rfl⟩
  rcases lt_or_gt_of_ne hM with hneg | hpos
  · right; right
    refine eventually_atTop.mpr ⟨M,fun x hx => ?_⟩
    by_contra! h
    exact h0 (hconn.ordConnected.out hm ⟨x,hx,rfl⟩ ⟨hneg.le,h⟩)
  · right; left
    refine eventually_atTop.mpr ⟨M,fun x hx => ?_⟩
    by_contra! h
    exact h0 (hconn.ordConnected.out ⟨x,hx,rfl⟩ hm ⟨h,hpos.le⟩)

private theorem algebraic_germ_growth {f : ℝ → ℝ} (hf : HasRelation f) :
    ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ, ∀ᶠ x in atTop, |f x| ≤ C*x^D := by
  classical
  obtain ⟨P,hP,hPe⟩ := hf
  let C₀ := fun i : ℕ => ∑ j ∈ Finset.range ((P.coeff i).natDegree+1), |(P.coeff i).coeff j|
  let K := 1 + ∑ i ∈ Finset.range (P.natDegree+1), C₀ i
  let D := (Finset.range (P.natDegree+1)).sup (fun i => (P.coeff i).natDegree)
  have hk : 0 < K := by
    dsimp [K,C₀]
    positivity
  have hcoeff (x : ℝ) (hx : 1 ≤ x) {i : ℕ} (hi : i ≤ P.natDegree) :
      |(P.coeff i).eval x| ≤ K*x^D := by
    have hi' : i ∈ Finset.range (P.natDegree+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
    have hdi : (P.coeff i).natDegree ≤ D := Finset.le_sup (f:=fun i => (P.coeff i).natDegree) hi'
    have hci : C₀ i ≤ K := by
      have hh := Finset.single_le_sum (f:=C₀) (fun j _ => by dsimp [C₀]; positivity) hi'
      dsimp [K]
      linarith
    rw [Polynomial.eval_eq_sum_range]
    calc
      _ ≤ ∑ j ∈ Finset.range ((P.coeff i).natDegree+1),
          |(P.coeff i).coeff j * x^j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ C₀ i*x^D := by
        dsimp only [C₀]
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum ?_
        intro j hj
        have hjd : j ≤ D := (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hdi
        rw [abs_mul, abs_of_nonneg (pow_nonneg (by linarith : 0 ≤ x) _)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hjd) (abs_nonneg _)
      _ ≤ K*x^D := mul_le_mul_of_nonneg_right hci (pow_nonneg (by linarith) _)
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  obtain ⟨g,hg,hgl⟩ : ∃ g : ℝ, 0 < g ∧ ∀ᶠ x in atTop, g ≤ |P.leadingCoeff.eval x| := by
    by_cases hh : 0 < P.leadingCoeff.natDegree
    · exact ⟨1,by norm_num,
        (Polynomial.abs_tendsto_atTop _ (Polynomial.natDegree_pos_iff_degree_pos.mp hh)).eventually_ge_atTop 1⟩
    · have hconstant := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos hh)
      have hc : P.leadingCoeff.coeff 0 ≠ 0 := by
        intro hz
        exact hlc (by rw [hconstant,hz,C_0])
      refine ⟨|P.leadingCoeff.coeff 0|,abs_pos.mpr hc,Eventually.of_forall ?_⟩
      intro x
      nth_rw 2 [hconstant]
      rw [eval_C]
  refine ⟨K/g+1, by positivity, D, ?_⟩
  filter_upwards [hPe,hgl,eventually_ge_atTop (1:ℝ)] with x hxe hxg hx1
  let Q := P.map (Polynomial.evalRingHom x)
  have hleading : Q.leadingCoeff = P.leadingCoeff.eval x := by
    apply Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero
    change P.leadingCoeff.eval x ≠ 0
    exact abs_pos.mp (hg.trans_le hxg)
  have hqnz : Q ≠ 0 := by
    apply Polynomial.leadingCoeff_ne_zero.mp
    rw [hleading]
    exact abs_pos.mp (hg.trans_le hxg)
  have hroot : Q.IsRoot (f x) := by
    change (P.map (Polynomial.evalRingHom x)).eval (f x) = 0
    rw [eval_map, ← bivariate_eval₂]
    exact hxe
  have hsup :
      (((Finset.range Q.natDegree).sup (fun i => ‖Q.coeff i‖₊) : NNReal) : ℝ) ≤ K*x^D := by
    have hnn : 0 ≤ K*x^D := mul_nonneg hk.le (pow_nonneg (by linarith) _)
    change (((Finset.range Q.natDegree).sup (fun i => ‖Q.coeff i‖₊) : NNReal) : ℝ) ≤ (⟨K*x^D,hnn⟩ : NNReal)
    apply NNReal.coe_le_coe.mpr
    apply Finset.sup_le
    intro i hi
    apply NNReal.coe_le_coe.mp
    change ‖Q.coeff i‖ ≤ K*x^D
    have hi' : i ≤ P.natDegree :=
      (Nat.le_of_lt (Finset.mem_range.mp hi)).trans Polynomial.natDegree_map_le
    rw [show Q.coeff i = (P.coeff i).eval x from Polynomial.coeff_map _ _]
    simpa [Real.norm_eq_abs] using hcoeff x hx1 hi'
  have hcb := hroot.norm_lt_cauchyBound hqnz
  have hcb' : |f x| < (((Finset.range Q.natDegree).sup (fun i => ‖Q.coeff i‖₊) : NNReal) : ℝ) /
      |Q.leadingCoeff| + 1 := by
    exact_mod_cast (show (‖f x‖₊ : ℝ) < (Q.cauchyBound : ℝ) from by exact_mod_cast hcb)
  have hF : x^D ≥ 1 := one_le_pow₀ hx1
  rw [hleading] at hcb'
  have hs : (((Finset.range Q.natDegree).sup (fun i => ‖Q.coeff i‖₊) : NNReal) : ℝ) /
      |P.leadingCoeff.eval x| ≤ K*x^D/g :=
    div_le_div₀ (by positivity) hsup hg hxg
  calc
    |f x| ≤ _ := hcb'.le
    _ ≤ K*x^D/g + 1 := add_le_add_left hs _
    _ ≤ (K/g+1)*x^D := by
      have he : K*x^D/g = K/g*x^D := by ring
      rw [he, add_mul, one_mul]
      exact add_le_add_right hF (K/g*x^D)

private theorem eventual_power_of_increment {g : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (r : ℕ)
    (h : ∀ᶠ n : ℕ in atTop, c * (n:ℝ)^r ≤ g (n+1) - g n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, C * (n:ℝ)^(r+1) ≤ g n := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  let N := M+1
  let a := c/(r+1)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb (k : ℕ) : g N+a*(k:ℝ)^(r+1) ≤ g (N+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hp : ((k+1:ℕ):ℝ)^(r+1) - (k:ℝ)^(r+1) ≤
          (r+1:ℝ)*((N+k:ℕ):ℝ)^r := by
        have hk : (0:ℝ) ≤ k := by positivity
        have hk' : (0:ℝ) ≤ ((k+1:ℕ):ℝ) := by positivity
        have hsub : ((k+1:ℕ):ℝ) - (k:ℝ) = 1 := by push_cast; ring
        have hle : ((k+1:ℕ):ℝ) ≤ ((N+k:ℕ):ℝ) := by exact_mod_cast (by dsimp [N]; omega : k+1 ≤ N+k)
        calc
          _ ≤ |((k+1:ℕ):ℝ)^(r+1) - (k:ℝ)^(r+1)| := le_abs_self _
          _ ≤ |((k+1:ℕ):ℝ) - (k:ℝ)| * ((r+1:ℕ):ℝ) *
              max |((k+1:ℕ):ℝ)| |(k:ℝ)| ^ (r+1-1) := abs_pow_sub_pow_le _ _ _
          _ ≤ _ := by
            rw [hsub, abs_one, one_mul, Nat.add_sub_cancel, abs_of_nonneg hk,
              abs_of_nonneg hk', max_eq_left (by exact_mod_cast Nat.le_succ k), Nat.cast_add, Nat.cast_one]
            gcongr
      have hpa := mul_le_mul_of_nonneg_left hp ha.le
      have he : a*(r+1:ℝ) = c := by
        dsimp [a]
        field_simp
      rw [← mul_assoc, he] at hpa
      have hs := hM (N+k) (by dsimp [N]; omega)
      change g N + a * ((k+1:ℕ):ℝ)^(r+1) ≤ g (N+k+1)
      linarith
  let C := a / 2^(r+2)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  have hlarge : ∀ᶠ n : ℕ in atTop, -g N ≤ C * (n:ℝ)^(r+1) :=
    ((tendsto_pow_atTop (α:=ℝ) (Nat.succ_ne_zero r)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop hC |>.eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop (2*N),hlarge] with n hn hn'
  have hNn : N ≤ n := by omega
  have hnN : ((n:ℝ)/2) ≤ ((n-N:ℕ):ℝ) := by
    rw [Nat.cast_sub hNn]
    have : (2:ℝ)*N ≤ n := by exact_mod_cast hn
    linarith
  have ht := hb (n-N)
  rw [Nat.add_sub_of_le hNn] at ht
  have hp := pow_le_pow_left₀ (show 0 ≤ (n:ℝ)/2 by positivity) hnN (r+1)
  have hc' := mul_le_mul_of_nonneg_left hp ha.le
  have he : a*((n:ℝ)/2)^(r+1) = 2*(C*(n:ℝ)^(r+1)) := by
    dsimp [C]
    rw [div_pow, show r+2 = (r+1)+1 by omega, pow_succ (2:ℝ) (r+1)]
    ring
  rw [he] at hc'
  linarith

private def diff {A : Type*} [Add A] [One A] (f : A → ℝ) : ℕ → A → ℝ
  | 0 => f
  | m+1 => fun x => diff f m (x+1) - diff f m x

private theorem diff_relation_continuous {f : ℝ → ℝ} (hf : HasRelation f) {R : ℝ}
    (hc : ContinuousOn f (Ici R)) (m : ℕ) :
    HasRelation (diff f m) ∧ ContinuousOn (diff f m) (Ici R) := by
  induction m with
  | zero => exact ⟨hf,hc⟩
  | succ m ih =>
    refine ⟨algebraic_germ_sub (algebraic_germ_shift ih.1) ih.1, ?_⟩
    have hs : ContinuousOn (fun x => diff f m (x+1)) (Ici R) :=
      ih.2.comp (continuous_id.add continuous_const).continuousOn (fun x hx => by
        change R ≤ x at hx
        change R ≤ x+1
        linarith)
    exact hs.sub ih.2

private theorem diff_cast (f : ℝ → ℝ) (m n : ℕ) :
    diff f m (n:ℝ) = diff (fun q : ℕ => f q) m n := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih => simp only [diff, ← Nat.cast_one (R:=ℝ), ← Nat.cast_add, ih]

private theorem diff_integer {f : ℕ → ℝ} (M m : ℕ)
    (h : ∀ n≥M, ∃ z : ℤ, f n = (z:ℝ)) :
    ∀ n≥M, ∃ z : ℤ, diff f m n = (z:ℝ) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    intro n hn
    obtain ⟨z,hz⟩ := ih n hn
    obtain ⟨w,hw⟩ := ih (n+1) (by omega)
    exact ⟨w-z, by simp [diff,hw,hz]⟩

private theorem diff_forces_growth {f : ℕ → ℝ} (s : ℝ) (m r : ℕ)
    (h : ∃ C > 0, ∀ᶠ n : ℕ in atTop, C * (n:ℝ)^r ≤ s * diff f m n) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, C * (n:ℝ)^(r+m) ≤ s*f n := by
  induction m generalizing r with
  | zero => simpa [diff] using h
  | succ m ih =>
    obtain ⟨C,hC,h⟩ := h
    have h' := eventual_power_of_increment (g:=fun n => s*diff f m n) hC r (by
      simpa only [diff,mul_sub] using h)
    simpa only [Nat.add_right_comm r 1 m, ← Nat.add_assoc] using ih (r+1) h'

private theorem diff_eventually_zero {f : ℝ → ℝ} (hf : HasRelation f) {R : ℝ}
    (hc : ContinuousOn f (Ici R)) (hi : ∀ᶠ n : ℕ in atTop, ∃ z : ℤ, f n = (z:ℝ)) :
    ∃ m, ∀ᶠ n : ℕ in atTop, diff (fun q : ℕ => f q) m n = 0 := by
  obtain ⟨K,hK,D,hgrowth⟩ := algebraic_germ_growth hf
  let u := fun q : ℕ => f q
  let m := D+1
  refine ⟨m, ?_⟩
  obtain ⟨M,hM⟩ := eventually_atTop.mp hi
  have hint := eventually_atTop.mpr ⟨M,diff_integer M m hM⟩
  have hnat : Tendsto ((↑) : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  have hcase := diff_relation_continuous hf hc m
  have hnot (s : ℝ) (hs : s = 1 ∨ s = -1)
      (h : ∀ᶠ n : ℕ in atTop, 0 < s*diff u m n) : False := by
    have h₁ : ∀ᶠ n : ℕ in atTop, 1*(n:ℝ)^0 ≤ s*diff u m n := by
      filter_upwards [h,hint] with n hn hni
      obtain ⟨z,hz⟩ := hni
      change diff u m n = (z:ℝ) at hz
      rcases hs with rfl | rfl <;> simp only [hz,pow_zero,one_mul,neg_one_mul] at hn ⊢
      · exact_mod_cast (by exact Int.add_one_le_iff.mpr (by exact_mod_cast hn) : (1:ℤ) ≤ z)
      · rw [← Int.cast_neg] at hn ⊢
        exact_mod_cast (by exact Int.add_one_le_iff.mpr (by exact_mod_cast hn) : (1:ℤ) ≤ -z)
    obtain ⟨C,hC,hC'⟩ := diff_forces_growth s m 0 ⟨1,by norm_num,h₁⟩
    have hlarge : ∀ᶠ n : ℕ in atTop, K/C < (n:ℝ) := hnat.eventually_gt_atTop _
    have hpos : ∀ᶠ n : ℕ in atTop, (0:ℝ)<(n:ℝ) := hnat.eventually_gt_atTop _
    obtain ⟨n,hn,hkg,hcn,hnp⟩ := (hC'.and ((hnat.eventually hgrowth).and (hlarge.and hpos))).exists
    have habs : s*u n ≤ |f n| := by
      rcases hs with rfl | rfl
      · simpa [u] using le_abs_self (f n)
      · simpa [u] using neg_le_abs (f n)
    have hlt : K < C*(n:ℝ) := (div_lt_iff₀ hC).mp hcn |>.trans_eq (mul_comm _ _)
    have hlt' := mul_lt_mul_of_pos_right hlt (pow_pos hnp D)
    simp only [Nat.zero_add,m,pow_succ,mul_left_comm C] at hn
    nlinarith [hn.trans (habs.trans hkg)]
  rcases germ_eventual_sign hcase.1 hcase.2 with h | h | h
  · simpa only [diff_cast] using hnat.eventually h
  · exfalso
    apply hnot 1 (Or.inl rfl)
    simpa only [diff_cast,one_mul] using hnat.eventually h
  · exfalso
    apply hnot (-1) (Or.inr rfl)
    simpa only [diff_cast,neg_one_mul,neg_pos] using hnat.eventually h

private noncomputable def newton (c : ℕ → ℤ) (m : ℕ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range m, (c i : ℝ) * (n.choose i : ℝ)

private theorem newton_increment (c : ℕ → ℤ) (m n : ℕ) :
    newton c (m+1) (n+1) - newton c (m+1) n = newton (fun i => c (i+1)) m n := by
  simp only [newton, Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, mul_one,
    add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, Nat.choose_succ_succ', Nat.cast_add,
    mul_add, add_sub_cancel_right]

private theorem diff_one (u : ℕ → ℝ) (m : ℕ) :
    diff (fun n => u (n+1) - u n) m = diff u (m+1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext n
    change diff (fun k => u (k+1)-u k) m (n+1) - diff (fun k => u (k+1)-u k) m n =
      diff u (m+1) (n+1) - diff u (m+1) n
    rw [ih]

private theorem zero_diff_newton {u : ℕ → ℝ} (m : ℕ) (hz : ∀ n, diff u m n = 0)
    (hi : ∀ n, ∃ z : ℤ, u n = (z:ℝ)) :
    ∃ c : ℕ → ℤ, ∀ n, u n = newton c m n := by
  induction m generalizing u with
  | zero => exact ⟨0, fun n => by simpa [diff,newton] using hz n⟩
  | succ m ih =>
    obtain ⟨c,hc⟩ := ih (u:=fun n => u (n+1) - u n)
      (by rw [diff_one]; exact hz) (by
        intro n
        obtain ⟨z,hz⟩ := hi n
        obtain ⟨w,hw⟩ := hi (n+1)
        exact ⟨w-z,by simp [hz,hw]⟩)
    obtain ⟨a,ha⟩ := hi 0
    let b : ℕ → ℤ := fun | 0 => a | n+1 => c n
    refine ⟨b,?_⟩
    intro n
    induction n with
    | zero =>
      rw [ha]
      simp [b,newton, Finset.sum_range_succ', Nat.choose_eq_zero_of_lt]
    | succ n hn =>
      have h := newton_increment b m n
      change _ = newton c m n at h
      linarith [hc n]

private theorem newton_polynomial (c : ℕ → ℤ) (m : ℕ) :
    ∃ P : ℚ[X], ∀ n : ℕ, ((P.eval (n:ℚ) : ℚ) : ℝ) = newton c m n := by
  refine ⟨∑ i ∈ Finset.range m, Polynomial.C ((c i : ℚ)/(i.factorial : ℚ)) *
    descPochhammer ℚ i,?_⟩
  intro n
  simp only [newton, Polynomial.eval_finsetSum, Rat.cast_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have h : (i.factorial:ℝ) ≠ 0 := by positivity
  field_simp

private theorem diff_translate (u : ℕ → ℝ) (N m n : ℕ) :
    diff (fun k => u (N+k)) m n = diff u m (N+n) := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih => simp only [diff, ih, Nat.add_assoc]

private theorem branch_tail_polynomial {f : ℝ → ℝ} (hf : HasRelation f) {R : ℝ}
    (hc : ContinuousOn f (Ici R)) (hi : ∀ᶠ n : ℕ in atTop, ∃ z : ℤ, f n = (z:ℝ)) :
    ∃ N : ℕ, ∃ P : ℚ[X], (∀ n : ℕ, f ((N+n:ℕ):ℝ) = ((P.eval (n:ℚ) : ℚ) : ℝ)) ∧
      (∀ n : ℕ, ∃ z : ℤ, P.eval (n:ℚ) = (z:ℚ)) := by
  obtain ⟨m,hm⟩ := diff_eventually_zero hf hc hi
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hm.and hi)
  let u := fun k : ℕ => f ((N+k:ℕ):ℝ)
  obtain ⟨c,hc⟩ := zero_diff_newton (u:=u) m (fun k => by
    change diff (fun j : ℕ => f ((N+j:ℕ):ℝ)) m k = 0
    rw [diff_translate (fun q : ℕ => f (q:ℝ)) N m k]
    exact (hN (N+k) (by omega)).1) (fun k => (hN (N+k) (by omega)).2)
  obtain ⟨P,hP⟩ := newton_polynomial c m
  have hNP (n : ℕ) := (hc n).trans (hP n).symm
  refine ⟨N,P,hNP,?_⟩
  intro n
  obtain ⟨z,hz⟩ := (hN (N+n) (by omega)).2
  exact ⟨z,by exact_mod_cast (hNP n).symm.trans hz⟩

private theorem polynomial_progressions_imply_branch_progressions
    (hpoly : H2) : H1 := by
  intro f hf T hc hi hu
  obtain ⟨N,P,hP,hPint⟩ := branch_tail_polynomial hf hc hi
  have hPupper (b M : ℕ) : ∃ j≥M, (b:ℝ) < ((P.eval (j:ℚ) : ℚ) : ℝ) := by
    obtain ⟨j,hj,hb⟩ := hu b (N+M)
    have hNj : N ≤ j := by omega
    refine ⟨j-N,by omega,?_⟩
    rw [← hP, Nat.add_sub_of_le hNj]
    exact hb
  have hdeg : 0 < P.natDegree := by
    by_contra! hz
    have hconstant := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hz)
    obtain ⟨b,hb⟩ := exists_nat_gt (((P.coeff 0 : ℚ)) : ℝ)
    obtain ⟨j,_,hj⟩ := hPupper b 0
    nth_rw 1 [hconstant] at hj
    rw [eval_C] at hj
    linarith
  have hlc : 0 < P.leadingCoeff := by
    by_contra! hneg
    have hbot := P.tendsto_atBot_of_leadingCoeff_nonpos
      (Polynomial.natDegree_pos_iff_degree_pos.mp hdeg) hneg
    have hcast : Tendsto ((↑) : ℕ → ℚ) atTop atTop := tendsto_natCast_atTop_atTop
    obtain ⟨M,hM⟩ := eventually_atTop.mp ((hbot.comp hcast).eventually_le_atBot 0)
    obtain ⟨j,hj,hj'⟩ := hPupper 0 M
    have hh := hM j hj
    exact (not_le_of_gt hj') (by exact_mod_cast hh)
  obtain ⟨a,d,hd,h⟩ := hpoly P hdeg hlc hPint
  refine ⟨N+a,d,hd,fun k => ?_⟩
  obtain ⟨n,hn,hn'⟩ := h k
  refine ⟨n,?_,hn'⟩
  rw [Nat.add_assoc, hP, hn]
  norm_cast

end OMA.A400277Proof

open OMA.A400277Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a400277.main := by
  have hpoly : H2 := rational_progression_A400277
  exact ⟨polynomial_progressions_imply_branch_progressions hpoly, hpoly, semiprimes⟩
