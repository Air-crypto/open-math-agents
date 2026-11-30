import OMAReductions.R_arxiv_2603_17434_R4

/-!
# Half-period reflections of simultaneous divisors

For n = 4u with at most eight roots of unity of order dividing two, the
simultaneous-divisibility set A(n) has at most three elements.

Suppose two distinct nontrivial members a < b sum to t = n/2. Then
k = (ab+1)/t is an integer strictly between one and a. Coprimality gives
ab ∣ 4t²−1. Since kt = ab+1, this forces ab ∣ k²−4, hence k = 2.
The resulting pair (3,5) fails the original divisibility test for n = 16.
Consequently the five roots 1, a, b, t−a, t−b are distinct below t for
u > 2. Reflecting them about n/2 produces five more roots above t.

Source: S. Cherukupally, arXiv:2603.17434, Conjecture 3.3.
The preliminary bound placing nontrivial members below n/2 is reproduced
from our parent reduction in open-math-agents PR #148935.
-/
namespace OMA.R_arxiv_2603_17434_R4_H2_R1
open OMA.S_arxiv_2603_17434

private theorem member {n a : ℕ} : a ∈ setA n ↔
    (1 ≤ a ∧ a < n) ∧ n ∣ a^2-1 ∧ a ∣ n^2-1 := by simp [setA]

private theorem divisor_coprime {n a : ℕ} (ha : a ∈ setA n) : a.Coprime n := by
  obtain ⟨⟨ha1,_⟩,hd,_⟩ := member.mp ha
  apply Nat.dvd_one.mp
  have h := Nat.dvd_sub ((Nat.gcd_dvd_left a n).trans (dvd_pow_self a (by decide : 2 ≠ 0)))
    ((Nat.gcd_dvd_right a n).trans hd)
  have hp : 0 < a^2 := pow_pos (by omega) _
  rwa [show a^2-(a^2-1)=1 by omega] at h

private theorem no_pair {a b t : ℕ} (ha : a ∈ setA (2*t)) (hb : b ∈ setA (2*t))
    (ha1 : 1<a) (hab : a<b) (hs : a+b=t) : False := by
  subst t
  let t := a+b
  have ht : t=a+b := rfl
  obtain ⟨_,hr,hd⟩ := member.mp ha
  obtain ⟨_,_,hd'⟩ := member.mp hb
  have hcop : a.Coprime b := by
    have h := (divisor_coprime ha).coprime_dvd_right (dvd_mul_left (a+b) 2)
    simpa using h
  have hn : 1 ≤ (2*t)^2 := Nat.one_le_pow _ _ (by omega)
  have proddiv := hcop.mul_dvd_of_dvd_of_dvd hd hd'
  change a*b ∣ (2*t)^2-1 at proddiv
  have hdiv : t ∣ a*b+1 := by
    have h1 := (dvd_mul_left t 2).trans hr
    have h2 : t ∣ a*t := dvd_mul_left _ _
    have h3 := Nat.dvd_sub h2 h1
    have hsq : 1 ≤ a^2 := Nat.one_le_pow _ _ (by omega)
    convert h3 using 1
    rw [ht, Nat.mul_add, ← pow_two]
    omega
  obtain ⟨k,hk⟩ := hdiv
  have hka : k < a := by
    apply Nat.lt_of_mul_lt_mul_left (a:=t)
    rw [← hk,ht]; nlinarith [Nat.mul_self_lt_mul_self ha1]
  have hkb : k < b := hka.trans hab
  have htwo : 2 ≤ k := by
    by_contra! h
    have hl : t*k ≤ t*1 := Nat.mul_le_mul_left _ (by omega)
    rw [← hk,mul_one,ht] at hl
    nlinarith [Nat.mul_le_mul (show 2 ≤ a by omega) (show 2 ≤ b by omega),
      Nat.mul_le_mul_left a (show 2 ≤ b by omega),Nat.mul_le_mul_right b (show 2 ≤ a by omega)]
  obtain ⟨z,hz⟩ := proddiv
  have hnz : (2*t)^2 = a*b*z+1 := by omega
  have hi : ((2:ℤ)*t)^2 = (a:ℤ)*b*z+1 := by exact_mod_cast hnz
  have ki : (a:ℤ)*b+1=t*(k:ℤ) := by exact_mod_cast hk
  have divis : (a:ℤ)*b ∣ (k:ℤ)^2-4 := by
    refine ⟨4*((a:ℤ)*b+2)-(k:ℤ)^2*z,?_⟩
    linear_combination -(k:ℤ)^2*hi - 4*((a:ℤ)*b+1+t*(k:ℤ))*ki
  have kbound := Nat.mul_lt_mul_of_lt_of_lt hka hkb
  have hlt : (k:ℤ)*(k:ℤ)<(a:ℤ)*b := by exact_mod_cast kbound
  have k2 : (2:ℤ) ≤ k := by exact_mod_cast htwo
  have hz' := Int.eq_zero_of_dvd_of_nonneg_of_lt (by nlinarith [sq_nonneg ((k:ℤ)-2)])
    (show (k:ℤ)^2-4 < (a:ℤ)*b by nlinarith) divis
  have kval : k=2 := by nlinarith
  rw [kval,ht] at hk
  have amax : a ≤ 3 := by
    by_contra! hh
    nlinarith [Nat.mul_le_mul_left a (show 5 ≤ b by omega),
      Nat.mul_le_mul_right b (show 4 ≤ a by omega)]
  interval_cases a
  · omega
  · have hb5 : b = 5 := by omega
    subst b
    norm_num at hr
private theorem sq_one_iff (m x : ℕ) (hx : 0 < x) :
    (x : ZMod m) ^ 2 = 1 ↔ m ∣ x ^ 2 - 1 := by
  have hpos : 0 < x ^ 2 := pow_pos hx _
  rw [← Nat.modEq_iff_dvd' (show 1 ≤ x ^ 2 by omega),
    ← ZMod.natCast_eq_natCast_iff]
  simp [eq_comm]

private theorem below_half {n a : ℕ} (ha : a ∈ setA n) (h : a < n-1) :
    a < n-a := by
  obtain ⟨⟨ha1, han⟩, hna, han'⟩ := member.mp ha
  have hn : 0 < n := by omega
  have hau : 0 < a := by omega
  have hcop : a.Coprime n := by
    apply Nat.dvd_one.mp
    have d1 : Nat.gcd a n ∣ a^2 :=
      (Nat.gcd_dvd_left a n).trans (dvd_pow_self a (by decide : 2 ≠ 0))
    have d2 := (Nat.gcd_dvd_right a n).trans hna
    have sub := Nat.dvd_sub d1 d2
    have hpos : 0 < a^2 := pow_pos hau _
    rwa [show a^2-(a^2-1) = 1 by omega] at sub
  have hc : 1 < n-a := by omega
  have dn : n ∣ (n-a)^2-1 := by
    apply (sq_one_iff n _ (by omega)).mp
    rw [Nat.cast_sub han.le, ZMod.natCast_self, zero_sub, neg_sq]
    exact (sq_one_iff n a hau).mpr hna
  have da : a ∣ (n-a)^2-1 := by
    apply (sq_one_iff a _ (by omega)).mp
    rw [Nat.cast_sub han.le, ZMod.natCast_self, sub_zero]
    exact (sq_one_iff a n hn).mpr han'
  have square : 1 < (n-a)^2 := by nlinarith [hc]
  have bound := Nat.le_of_dvd (show 0 < (n-a)^2-1 by omega)
    (hcop.mul_dvd_of_dvd_of_dvd da dn)
  by_contra! contra
  have t := Nat.mul_le_mul contra (show n-a ≤ n by omega)
  rw [← pow_two] at t
  omega

private def roots (n : ℕ) : Finset ℕ :=
  (Finset.Ico 1 n).filter fun a => n ∣ a^2-1

private theorem root_info {n x : ℕ} : x ∈ roots n ↔ (1 ≤ x ∧ x < n) ∧ n ∣ x^2-1 := by
  simp [roots]

private theorem reflected {n x : ℕ} (hx : x ∈ roots n) : n-x ∈ roots n := by
  obtain ⟨⟨hp,ht⟩,hr⟩ := root_info.mp hx
  apply root_info.mpr
  refine ⟨⟨by omega,by omega⟩, (sq_one_iff _ _ (by omega)).mp ?_⟩
  rw [Nat.cast_sub ht.le,ZMod.natCast_self,zero_sub,neg_sq]
  exact (sq_one_iff _ _ hp).mpr hr

private theorem half_reflected {u x : ℕ} (hx : x ∈ roots (4*u)) (lt : x < 2*u) :
    2*u-x ∈ roots (4*u) := by
  obtain ⟨⟨hp,_⟩,hr⟩ := root_info.mp hx
  apply root_info.mpr
  refine ⟨⟨by omega,by omega⟩,(sq_one_iff _ _ (by omega)).mp ?_⟩
  have four : (4 : ZMod (4*u))*u = 0 := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using ZMod.natCast_self (4*u)
  rw [Nat.cast_sub lt.le, Nat.cast_mul, Nat.cast_ofNat]
  calc
    (2*(u:ZMod (4*u))-x)^2 = x^2 + (4*u)*(u-x) := by push_cast; ring
    _ = 1 := by rw [four,zero_mul,add_zero]; exact (sq_one_iff _ _ hp).mpr hr

private theorem exclusions {u x : ℕ} (hu : 2 < u) (hx : x ∈ setA (4*u)) (hx1 : 1<x)
    (lt : x < 2*u) : x ≠ 2*u-1 ∧ x ≠ 2*u-x := by
  obtain ⟨_,_,hd⟩ := member.mp hx
  constructor
  · intro eq
    have hn : 4*u = 2*x+2 := by omega
    rw [hn] at hd
    have hprod : x ∣ x*(4*x+8) := dvd_mul_right _ _
    have hthree := Nat.dvd_sub hd hprod
    have hp : 1 ≤ (2*x+2)^2 := Nat.one_le_pow _ _ (by omega)
    have hid : (2*x+2)^2 - 1 = x*(4*x+8)+3 := by
      have := Nat.sub_add_cancel hp
      nlinarith
    rw [hid, Nat.add_sub_cancel_left] at hthree
    have := Nat.le_of_dvd (by decide : 0 < 3) hthree
    omega
  · intro eq
    have h : x ∣ 4*u := ⟨4,by omega⟩
    have := Nat.dvd_gcd (dvd_refl x) h
    rw [show x.gcd (4*u)=1 from divisor_coprime hx] at this
    have := Nat.dvd_one.mp this
    omega
private theorem large_root_count {u a b : ℕ} (hu : 2 < u) (ha : a ∈ setA (4*u))
    (hb : b ∈ setA (4*u)) (ha1 : 1<a) (hab : a<b) (ha' : a < 4*u-1) (hb' : b < 4*u-1) :
    8 < (roots (4*u)).card := by
  have ah := below_half ha ha'
  have bh := below_half hb hb'
  have alt : a<2*u := by omega
  have blt : b<2*u := by omega
  have ea := exclusions hu ha ha1 alt
  have eb := exclusions hu hb (by omega) blt
  have apart : a+b ≠ 2*u := no_pair (t:=2*u)
    (by simpa only [← Nat.mul_assoc] using ha) (by simpa only [← Nat.mul_assoc] using hb) ha1 hab
  have ar : a ∈ roots (4*u) := root_info.mpr ⟨(member.mp ha).1,(member.mp ha).2.1⟩
  have br : b ∈ roots (4*u) := root_info.mpr ⟨(member.mp hb).1,(member.mp hb).2.1⟩
  let low : Finset ℕ := {1,a,b,2*u-a,2*u-b}
  have low_card : low.card=5 := by
    simp (disch := (simp only [Finset.mem_insert, Finset.mem_singleton]; omega)) only
      [low, Finset.card_insert_of_notMem, Finset.card_singleton]
  have info {x} (hx : x ∈ low) : x < 2*u ∧ x ∈ roots (4*u) := by
    simp only [low,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · exact ⟨by omega,root_info.mpr ⟨⟨by decide,by omega⟩,by simp⟩⟩
    · exact ⟨alt,ar⟩
    · exact ⟨blt,br⟩
    · exact ⟨by omega,half_reflected ar alt⟩
    · exact ⟨by omega,half_reflected br blt⟩
  let high := low.image (fun x => 4*u-x)
  have high_card : high.card=5 := by
    rw [Finset.card_image_of_injOn, low_card]
    intro x hx y hy h
    have := (info hx).1
    have := (info hy).1
    change 4*u-x=4*u-y at h
    omega
  have dis : Disjoint low high := by
    apply Finset.disjoint_left.mpr
    intro x hx he
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp he
    have := (info hx).1
    have := (info hy).1
    omega
  have sub : low ∪ high ⊆ roots (4*u) := by
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact (info h).2
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      exact reflected (info hy).2
  have hc := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis, low_card, high_card] at hc
  omega

private theorem eight_roots (u : ℕ) (hr : (roots (4*u)).card ≤ 8) : (setA (4*u)).card ≤ 3 := by
  by_cases small : u ≤ 2
  · interval_cases u <;> decide
  by_contra! h
  let s := ((setA (4*u)).erase 1).erase (4*u-1)
  have hs : 1 < s.card := by
    have h1 := Finset.pred_card_le_card_erase (s:=setA (4*u)) (a:=1)
    have h2 := Finset.pred_card_le_card_erase (s:=(setA (4*u)).erase 1) (a:=4*u-1)
    simp only [s]
    omega
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hs
  simp only [s, Finset.mem_erase] at ha hb
  have aa := (member.mp ha.2.2).1
  have bb := (member.mp hb.2.2).1
  rcases lt_or_gt_of_ne hab with alt|blt
  · have := large_root_count (by omega) ha.2.2 hb.2.2 (by omega) alt (by omega) (by omega)
    omega
  · have := large_root_count (by omega) hb.2.2 ha.2.2 (by omega) blt (by omega) (by omega)
    omega
/-- Even moduli that are twice an odd integer. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → n % 4 = 2 → 4 < (roots n).card → (setA n).card ≤ 3

/-- Multiples of four with more than eight square roots of unity. -/
def H2 : Prop := ∀ n : ℕ, 4 ∣ n → 8 < (roots n).card → (setA n).card ≤ 3

theorem main : H1 → H2 → OMA.R_arxiv_2603_17434_R4.H2 := by
  intro twice four n hn he hroots
  change 4 < (roots n).card at hroots
  by_cases hd : 4 ∣ n
  · obtain ⟨u,rfl⟩ := hd
    by_cases small : (roots (4*u)).card ≤ 8
    · exact eight_roots u small
    · exact four _ (dvd_mul_right _ _) (by omega)
  · apply twice n hn _ hroots
    obtain ⟨k,hk⟩ := he
    omega

end OMA.R_arxiv_2603_17434_R4_H2_R1
