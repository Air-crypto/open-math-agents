import OMAStatements.S_oeis_a389862
import Mathlib

namespace OMA.A389862
open OMA.S_oeis_a389862

private theorem scaled_cubic {R : Type} [CommRing R] (B s c t : R) :
    B * cubic (B^2) (3*s*B) (3*s^2) c t =
      (s+B*t)^3 - (s^3-B*c) := by
  unfold cubic
  ring

/-- These are exactly the local obstructions for the quotient cubic.
The criterion works for all integral coefficients of the indicated form. -/
theorem fixed_prime_iff (p : ℕ) (hp : p.Prime) (B s c : ℤ) :
    (∀ t : ℕ, (p:ℤ) ∣ cubic (B^2) (3*s*B) (3*s^2) c t) ↔
      (p:ℤ) ∣ B ∧ (p:ℤ) ∣ c ∧ (p:ℤ) ∣ 3*s^2 := by
  let : Fact p.Prime := ⟨hp⟩
  let zB : ZMod p := B
  let zs : ZMod p := s
  let zc : ZMod p := c
  have zero_iff (x : ℤ) : (x : ZMod p) = 0 ↔ (p:ℤ) ∣ x :=
    ZMod.intCast_zmod_eq_zero_iff_dvd _ _
  constructor
  · intro h
    have hz (t : ZMod p) : cubic (zB^2) (3*zs*zB) (3*zs^2) zc t = 0 := by
      have ht := (zero_iff _).mpr (h t.val)
      simpa [cubic, zB, zs, zc, ZMod.natCast_zmod_val] using ht
    have hB : zB = 0 := by
      by_contra hB
      have hx (x : ZMod p) : x^3 = zs^3-zB*zc := by
        let t := (x-zs)/zB
        have ht : zs+zB*t = x := by
          dsimp [t]
          field_simp
          ring
        have hscaled := scaled_cubic zB zs zc t
        rw [hz t, mul_zero, ht] at hscaled
        exact sub_eq_zero.mp hscaled.symm
      have h0 := hx 0
      have h1 := hx 1
      exact (zero_ne_one : (0 : ZMod p) ≠ 1) (by simpa using h0.trans h1.symm)
    have hc : zc = 0 := by simpa [cubic] using hz 0
    have hs : 3*zs^2 = 0 := by simpa [cubic,hB,hc] using hz 1
    exact ⟨(zero_iff _).mp hB,(zero_iff _).mp hc,(zero_iff _).mp (by
      simpa [zs] using hs)⟩
  · rintro ⟨hB,hc,hs⟩ t
    apply (zero_iff _).mp
    have hB' : zB = 0 := (zero_iff _).mpr hB
    have hc' : zc = 0 := (zero_iff _).mpr hc
    have hs' : 3*zs^2 = 0 := by simpa [zs] using (zero_iff _).mpr hs
    change ((cubic (B^2) (3*s*B) (3*s^2) c (t:ℤ) : ℤ) : ZMod p) = 0
    simpa [cubic, zB, zs, zc] using
      (show cubic (zB^2) (3*zs*zB) (3*zs^2) zc (t:ZMod p) = 0 by
        simp [cubic,hB',hc',hs'])

private theorem rat_cube_integer {u : ℚ} {a : ℤ} (h : u^3 = a) :
    ∃ x : ℤ, x^3 = a := by
  have hd := congrArg Rat.den h
  simp only [Rat.den_pow, Rat.den_intCast] at hd
  have hd1 : u.den = 1 := by
    have hp := u.den_pos
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hp) with he | he
    · omega
    · have hbad := Nat.pow_le_pow_left (show 2 ≤ u.den by omega) 3
      omega
  refine ⟨u.num, ?_⟩
  have hu := Rat.coe_int_num_of_den_eq_one hd1
  exact_mod_cast (show (u.num:ℚ)^3 = (a:ℚ) by rwa [hu])

/-- The original conditional implication uses the quotient of the cube
difference. The quotient cubic is irreducible because a rational cube root
of an integer must itself be an integer. -/
private theorem quotient_cubic_witness (h : bunyakovskyCubics)
    (b : ℕ) (s c : ℤ) (hb : 0 < b)
    (hnc : ∀ x : ℤ, x^3 ≠ (sopfr b : ℤ))
    (hc : s^3 - (sopfr b : ℤ) = ((b : ℤ)+1)*c)
    (ha : ∀ p : ℕ, p.Prime → ∃ t : ℕ,
        ¬ ((p : ℤ) ∣ cubic (((b : ℤ)+1)^2) (3*s*((b : ℤ)+1)) (3*s^2) c t))
    (M : ℕ) :
    ∃ t p : ℕ, M ≤ p ∧ p.Prime ∧
      cubic (((b : ℤ)+1)^2) (3*s*((b : ℤ)+1)) (3*s^2) c t = (p : ℤ) ∧
      ((b*p + sopfr (b*p) : ℕ) : ℤ) = (s+((b : ℤ)+1)*t)^3 := by
  let B : ℤ := (b:ℤ)+1
  have hB : 0 < B := by dsimp [B]; positivity
  have hroot (t : ℚ) : cubic ((B^2 : ℤ) : ℚ) ((3*s*B : ℤ) : ℚ) ((3*s^2 : ℤ) : ℚ) (c:ℚ) t ≠ 0 := by
    intro hz
    have he := scaled_cubic (B:ℚ) (s:ℚ) (c:ℚ) t
    have hcast : (s:ℚ)^3 - (sopfr b : ℚ) = (B:ℚ)*(c:ℚ) := by
      exact_mod_cast hc
    have hk : (s:ℚ)^3-(B:ℚ)*c = (sopfr b : ℚ) := by linarith
    push_cast at hz
    rw [hz, mul_zero, hk] at he
    have ht : ((s:ℚ)+(B:ℚ)*t)^3 = ((sopfr b : ℤ):ℚ) := by
      push_cast
      exact sub_eq_zero.mp he.symm
    obtain ⟨x,hx⟩ := rat_cube_integer ht
    exact hnc x hx
  have hpos : 0 < B^2 := pow_pos hB _
  let T := M + s.natAbs + sopfr b + 1
  obtain ⟨t,p,ht,hp,hvalue⟩ := h (B^2) (3*s*B) (3*s^2) c hpos hroot ha T
  have hsop : sopfr (b*p) = sopfr b + p := by
    unfold sopfr
    rw [(Nat.perm_primeFactorsList_mul hb.ne' hp.ne_zero).sum_eq,
      Nat.primeFactorsList_prime hp, List.sum_append]
    simp
  have he := scaled_cubic B s c (t:ℤ)
  have hi : s^3-B*c = (sopfr b : ℤ) := by
    change s^3-(sopfr b : ℤ)=B*c at hc
    linarith
  rw [hvalue, hi] at he
  have ht' : (M : ℤ) + s.natAbs + sopfr b + 1 ≤ (t:ℤ) := by
    exact_mod_cast ht
  have hmul := mul_le_mul_of_nonneg_left ht' hB.le
  have hB1 : 1 ≤ B := by omega
  have hmul' := mul_le_mul_of_nonneg_right hB1
    (show (0:ℤ) ≤ s.natAbs + sopfr b + 1 by positivity)
  have hsa : -(s.natAbs:ℤ) ≤ s := by omega
  have hx : (M:ℤ)*B + sopfr b + 1 ≤ s+B*t := by nlinarith
  have hx1 : 1 ≤ s+B*t := by
    have hm : 0 ≤ (M:ℤ)*B := by positivity
    omega
  have hxpow : s+B*t ≤ (s+B*t)^3 := le_self_pow₀ hx1 (by decide)
  refine ⟨t, p, ?_, hp, hvalue, ?_⟩
  · by_contra! hlt
    have hlt' : (p:ℤ) < M := by exact_mod_cast hlt
    have hn := mul_lt_mul_of_pos_left hlt' hB
    nlinarith only [hx,hxpow,he,hn]
  · rw [hsop]
    push_cast
    dsimp [B] at he
    linarith

/-- Under the cubic Bunyakovsky hypothesis, unbounded prime values in this
fixed progression are equivalent to the absence of the three-way
divisibility obstruction. The reverse direction is unconditional. -/
theorem unbounded_prime_values_iff (h : bunyakovskyCubics)
    (b : ℕ) (s c : ℤ) (hb : 0 < b)
    (hnc : ∀ x : ℤ, x^3 ≠ (sopfr b : ℤ))
    (hc : s^3 - (sopfr b : ℤ) = ((b : ℤ)+1)*c) :
    (∀ M : ℕ, ∃ t p : ℕ, M ≤ p ∧ p.Prime ∧
      cubic (((b : ℤ)+1)^2) (3*s*((b : ℤ)+1)) (3*s^2) c t = (p : ℤ)) ↔
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ ((b : ℤ)+1) →
      (p : ℤ) ∣ c → ¬ (p : ℤ) ∣ 3*s^2) := by
  constructor
  · intro hmany p hp hB hc' hs
    have hall := (fixed_prime_iff p hp ((b : ℤ)+1) s c).mpr ⟨hB,hc',hs⟩
    obtain ⟨t,q,hq,hqp,hval⟩ := hmany (p+1)
    have hd := hall t
    rw [hval] at hd
    have hd' : p ∣ q := by exact_mod_cast hd
    rcases (Nat.dvd_prime hqp).mp hd' with hp1 | hpq
    · exact hp.ne_one hp1
    · omega
  · intro hlocal M
    have ha (p : ℕ) (hp : p.Prime) : ∃ t : ℕ,
        ¬ ((p : ℤ) ∣ cubic (((b : ℤ)+1)^2) (3*s*((b : ℤ)+1)) (3*s^2) c t) := by
      apply not_forall.mp
      intro hall
      obtain ⟨hB,hc',hs⟩ := (fixed_prime_iff p hp ((b : ℤ)+1) s c).mp hall
      exact hlocal p hp hB hc' hs
    obtain ⟨t,p,hMp,hp,hval,_⟩ := quotient_cubic_witness h b s c hb hnc hc ha M
    exact ⟨t,p,hMp,hp,hval⟩

end OMA.A389862

theorem OMA.solution : type_of% @OMA.S_oeis_a389862.main := by
  intro h b s c hb hnc hc ha M
  obtain ⟨t,p,hMp,hp,_,hx⟩ := OMA.A389862.quotient_cubic_witness h b s c hb hnc hc ha M
  exact ⟨p,hMp,hp,_,hx⟩
