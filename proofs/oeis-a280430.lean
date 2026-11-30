import OMAStatements.S_oeis_a280430
import Mathlib

namespace DuplicationSeries
open OMA.S_oeis_a280430

private def fibLinear (F G : ℤ) (h : ℕ) : ℤ :=
  F * Nat.fib h + G * Nat.fib (h+1)

private theorem block (q t : ℕ) : a (3*q+t) =
    ((3*(q : ℤ)+t)-1) * fibLinear (Nat.fib (2*q)) (Nat.fib (2*q+1)) (2*t/3+2) -
    2 * fibLinear (Nat.fib (2*q)) (Nat.fib (2*q+1)) (2*t/3+1) +
      2*(2*(q : ℤ)+(2*t/3 : ℕ))+6 := by
  have h : idx (3*q+t)=2*q+2*t/3 := by unfold idx; omega
  simp only [a,fibAt,h,fibLinear]
  rw [show 2*q+2*t/3+3=2*q+(2*t/3+2)+1 by omega,
      show 2*q+2*t/3+2=2*q+(2*t/3+1)+1 by omega,
      Nat.fib_add (2*q) (2*t/3+2),Nat.fib_add (2*q) (2*t/3+1)]
  push_cast
  ring

private def coefficient (j : ℕ) : ℤ :=
  ∑ i ∈ Finset.range 17, denominator i * (if i ≤ j then a (j-i) else 0)

private theorem tail (q r : ℕ) (hr : r<3) : coefficient (3*q+(16+r))=0 := by
  have cut (i : ℕ) (hi : i<17) :
      (if i ≤ 3*q+(16+r) then a (3*q+(16+r)-i) else 0) = a (3*q+(16+r-i)) := by
    rw [if_pos (by omega),Nat.add_sub_assoc (by omega)]
  unfold coefficient
  simp_rw [Finset.sum_congr rfl (fun i hi => congrArg (denominator i * ·)
      (cut i (Finset.mem_range.mp hi)))]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  simp only [block]
  interval_cases r <;> norm_num [denominator,fibLinear,Nat.fib,idx] <;> ring

theorem convolution (j : ℕ) : coefficient j = numerator j := by
  by_cases small : j<16
  · interval_cases j <;> decide
  · have hj : j=3*((j-16)/3)+(16+(j-16)%3) := by omega
    rw [hj,tail _ _ (Nat.mod_lt _ (by decide))]
    unfold numerator
    rw [List.getElem?_eq_none (by simp;omega)]
    rfl

open Polynomial

noncomputable def proposedNumerator : ℚ[X] := (2) + (2)*X^1 + (3)*X^2 + (-7)*X^3 + (-9)*X^4 + (-6)*X^5 + (14)*X^6 + (12)*X^7 + (7)*X^8 + (-7)*X^9 + (-6)*X^10 + (-3)*X^11 + (1)*X^13 + (1)*X^14
noncomputable def proposedDenominator : ℚ[X] := (1) + (-1)*X^1 + (-7)*X^3 + (7)*X^4 + (17)*X^6 + (-17)*X^7 + (-17)*X^9 + (17)*X^10 + (7)*X^12 + (-7)*X^13 + (-1)*X^15 + (1)*X^16

/-- The recurrence has no removable factor over the rationals. -/
theorem reduced_fraction : IsCoprime proposedNumerator proposedDenominator := by
  have h : ((84) + (1161)*X^1 + (-4213)*X^2 + (5401)*X^3 + (-2138)*X^4 + (13494)*X^5 + (-16534)*X^6 + (1775)*X^7 + (-15135)*X^8 + (17647)*X^9 + (-662)*X^10 + (6606)*X^11 + (-7450)*X^12 + (89)*X^13 + (-977)*X^14 + (1077)*X^15) * proposedNumerator +
      ((732) + (-1758)*X^1 + (4094)*X^2 + (3947)*X^3 + (1513)*X^4 + (-14976)*X^5 + (-10275)*X^6 + (-4844)*X^7 + (8655)*X^8 + (6439)*X^9 + (2764)*X^10 + (-289)*X^11 + (-1177)*X^12 + (-1077)*X^13) * proposedDenominator = (900 : ℚ[X]) := by
    unfold proposedNumerator proposedDenominator
    ring
  refine ⟨C (1 / (900 : ℚ)) * ((84) + (1161)*X^1 + (-4213)*X^2 + (5401)*X^3 + (-2138)*X^4 + (13494)*X^5 + (-16534)*X^6 + (1775)*X^7 + (-15135)*X^8 + (17647)*X^9 + (-662)*X^10 + (6606)*X^11 + (-7450)*X^12 + (89)*X^13 + (-977)*X^14 + (1077)*X^15), C (1 / (900 : ℚ)) * ((732) + (-1758)*X^1 + (4094)*X^2 + (3947)*X^3 + (1513)*X^4 + (-14976)*X^5 + (-10275)*X^6 + (-4844)*X^7 + (8655)*X^8 + (6439)*X^9 + (2764)*X^10 + (-289)*X^11 + (-1177)*X^12 + (-1077)*X^13),?_⟩
  simp only [mul_assoc, ←mul_add, h]
  rw [show (900 : ℚ[X]) = Polynomial.C (900 : ℚ) by rw [Polynomial.C_ofNat], ←map_mul]
  norm_num

private theorem den_coeff (i : ℕ) : proposedDenominator.coeff i = (denominator i : ℚ) := by
  by_cases h : i<17
  · interval_cases i <;> norm_num [proposedDenominator,denominator,Polynomial.coeff_X_pow,
      Polynomial.coeff_X,Polynomial.coeff_one,neg_mul]
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 17 ≤ i by omega)
    unfold denominator
    rw [List.getElem?_eq_none (by simp)]
    simp (disch := omega) [proposedDenominator,Polynomial.coeff_X_pow,Polynomial.coeff_X,
      Polynomial.coeff_one,Polynomial.coeff_ofNat_succ,neg_mul,show 17+j=j+17 by omega]

private theorem num_coeff (i : ℕ) : proposedNumerator.coeff i = (numerator i : ℚ) := by
  by_cases h : i<15
  · interval_cases i <;> norm_num [proposedNumerator,numerator,Polynomial.coeff_X_pow,
      Polynomial.coeff_X,Polynomial.coeff_one,neg_mul]
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 15 ≤ i by omega)
    unfold numerator
    rw [List.getElem?_eq_none (by simp)]
    simp (disch := omega) [proposedNumerator,Polynomial.coeff_X_pow,Polynomial.coeff_X,
      Polynomial.coeff_one,Polynomial.coeff_ofNat_succ,neg_mul,show 15+j=j+15 by omega]

noncomputable def generatingSeries : PowerSeries ℚ := PowerSeries.mk fun j => (a j : ℚ)

theorem generating_identity :
    (proposedDenominator : PowerSeries ℚ) * generatingSeries = (proposedNumerator : PowerSeries ℚ) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Polynomial.coeff_coe,num_coeff]
  simp only [Polynomial.coeff_coe,den_coeff,generatingSeries,PowerSeries.coeff_mk]
  have hc := congrArg (Int.cast : ℤ → ℚ) (convolution n)
  simp only [coefficient,Int.cast_sum,Int.cast_mul,apply_ite,Int.cast_zero] at hc
  rw [←hc]
  let v (i : ℕ) : ℚ := (denominator i : ℚ)*(if i ≤ n then (a (n-i) : ℚ) else 0)
  have he (b : ℕ) (hb : min 17 (n+1) ≤ b) (hb' : b < max 17 (n+1)) : v b=0 := by
    by_cases h : b≤n
    · have : 17≤b := by omega
      unfold v denominator
      rw [List.getElem?_eq_none (by simp;omega)]
      simp
    · simp [v,h]
  have eqsum : ∑ i ∈ Finset.range (n+1), v i = ∑ i ∈ Finset.range 17, v i := by
    rcases le_total (n+1) 17 with h|h
    · apply Finset.sum_subset_zero_on_sdiff (Finset.range_mono h)
      · intro x hx
        simp only [Finset.mem_sdiff,Finset.mem_range,not_lt] at hx
        exact he x (by omega) (by omega)
      · simp
    · symm
      apply Finset.sum_subset_zero_on_sdiff (Finset.range_mono h)
      · intro x hx
        simp only [Finset.mem_sdiff,Finset.mem_range,not_lt] at hx
        exact he x (by omega) (by omega)
      · simp
  convert eqsum using 1
  · apply Finset.sum_congr rfl
    intro i hi
    simp [v,show i≤n by simpa using Finset.mem_range.mp hi]
  · simp [v,mul_ite]

theorem denominator_divides {U V : ℚ[X]}
    (h : (V : PowerSeries ℚ) * generatingSeries = (U : PowerSeries ℚ)) :
    proposedDenominator ∣ V := by
  apply reduced_fraction.symm.dvd_of_dvd_mul_right
  refine ⟨U,?_⟩
  apply Polynomial.coe_injective ℚ
  simp only [Polynomial.coe_mul]
  rw [←generating_identity,←h]
  ring

theorem minimal_order {U V : ℚ[X]} (hV : V ≠ 0)
    (h : (V : PowerSeries ℚ) * generatingSeries = (U : PowerSeries ℚ)) :
    16 ≤ V.natDegree := by
  have hd : 16 ≤ proposedDenominator.natDegree :=
    le_natDegree_of_ne_zero (by rw [den_coeff]; decide)
  exact hd.trans (natDegree_le_of_dvd (denominator_divides h) hV)


end DuplicationSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a280430.main := DuplicationSeries.convolution
