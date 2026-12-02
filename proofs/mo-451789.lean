import OMAStatements.S_mo_451789
import Mathlib

namespace MO451789

open OMA.S_mo_451789

lemma part1 (R : Type) [Ring R] (x y : R) (m : ℕ) :
    (ad x)^[m] y = ∑ i ∈ Finset.range (m + 1),
        (-1) ^ i * (m.choose i : R) * x ^ (m - i) * y * x ^ i := by
  let Lx : Module.End ℤ R := LinearMap.mulLeft ℤ x
  let Rx : Module.End ℤ R := LinearMap.mulRight ℤ x
  have hcomm : Commute Lx (-Rx) := by
    show Lx * -Rx = -Rx * Lx
    ext z; simp [Lx, Rx, mul_assoc]
  have had : ad x = ⇑(Lx + -Rx) := by
    funext z; simp [ad, Lx, Rx, sub_eq_add_neg]
  have hL : ∀ (i : ℕ) (z : R), (Lx ^ i) z = x ^ i * z := by
    intro i; induction i with
    | zero => intro z; simp
    | succ i ih =>
      intro z; rw [pow_succ', Module.End.mul_apply, ih]
      simp only [Lx, LinearMap.mulLeft_apply]
      rw [← mul_assoc, (Commute.self_pow x i).eq, pow_succ]
  have hR : ∀ (j : ℕ) (z : R), ((-Rx) ^ j) z = (-1) ^ j * z * x ^ j := by
    intro j; induction j with
    | zero => intro z; simp
    | succ j ih =>
      intro z
      rw [pow_succ, Module.End.mul_apply, ih]
      simp only [Rx, LinearMap.neg_apply, LinearMap.mulRight_apply]
      rw [pow_succ (-1 : R), pow_succ' x]
      simp only [mul_neg, neg_mul, mul_one, mul_assoc]
  rw [had, ← Module.End.coe_pow, hcomm.add_pow, LinearMap.sum_apply]
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Module.End.mul_apply, Module.End.mul_apply, Module.End.natCast_apply, hR, hL]
  have e0 : m + 1 - 1 - i = m - i := by omega
  have e1 : m - (m - i) = i := by omega
  rw [e0, e1, Nat.choose_symm hi', nsmul_eq_mul]
  have hc1 : Commute (x ^ (m - i)) ((-1 : R) ^ i) := (Commute.neg_one_right x).pow_pow _ _
  have hc2 : Commute (x ^ (m - i)) ((m.choose i : ℕ) : R) := (Nat.cast_commute _ _).symm
  simp only [← mul_assoc]
  rw [hc1.eq, mul_assoc ((-1 : R) ^ i), hc2.eq, ← mul_assoc]

end MO451789

open MO451789 OMA.S_mo_451789 in
theorem OMA.solution : type_of% @OMA.S_mo_451789.main := by
  have part2 : ∀ (R : Type) [Ring R] (p : ℕ) [Fact p.Prime] [CharP R p] (x y : R),
      (ad x)^[p] y = ad (x ^ p) y := by
    intro R _ p hp _ x y
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.one_le
    rw [part1, show p + 1 = (p - 1) + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ']
    have hmid : ∀ i ∈ Finset.range (p - 1),
        (-1 : R) ^ (i + 1) * (p.choose (i + 1) : R) * x ^ (p - (i + 1)) * y * x ^ (i + 1) = 0 := by
      intro i hi
      have hlt : i + 1 < p := by
        have := Finset.mem_range.mp hi; have := hp.out.two_le; omega
      have : (p.choose (i + 1) : R) = 0 := by
        rw [CharP.cast_eq_zero_iff R p]
        exact hp.out.dvd_choose_self (by omega) hlt
      simp [this]
    rw [Finset.sum_eq_zero hmid]
    simp only [hp1, ad, zero_add, Nat.choose_self, Nat.choose_zero_right, pow_zero, Nat.sub_self,
      Nat.sub_zero, Nat.cast_one, mul_one, one_mul, neg_one_pow_char R p]
    noncomm_ring
  refine ⟨part1, part2, ?_⟩
  intro R _ p hp _ x y k
  induction k generalizing y with
  | zero => simp [ad]
  | succ k ih =>
    rw [pow_succ, Function.iterate_mul]
    have hfun : (ad x)^[p ^ k] = ad (x ^ (p ^ k)) := funext ih
    rw [hfun, part2, ← pow_mul]
