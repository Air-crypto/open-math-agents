import OMAStatements.S_oeis_a230370
import Mathlib
namespace A230370Proof

open PowerSeries OMA.S_oeis_a230370

private theorem d1_step (n : ℕ) :
    d1 (n + 4) = d1 (n + 3) + d2 (n + 4) := by rw [d1]

private theorem adv (n : ℕ) :
    prog (n + 3) = prog (n + 2) + d1 (n + 3) := by rw [prog]

private theorem d2_stride (n : ℕ) :
    d2 (n + 7) + d2 (n + 6) = d2 (n + 5) + d2 (n + 4) := by
  unfold d2
  by_cases hn : n % 2 = 0
  · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]
    omega
  · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]
    omega

private theorem d1_affine (n : ℕ) :
    d1 (n + 7) - 2 * d1 (n + 5) + d1 (n + 3) = 0 := by
  have h₇ := d1_step (n+3)
  have h₆ := d1_step (n+2)
  have h₅ := d1_step (n+1)
  have h₄ := d1_step n
  have hh := d2_stride n
  change d1 (n+7) = d1 (n+6) + d2 (n+7) at h₇
  change d1 (n+6) = d1 (n+5) + d2 (n+6) at h₆
  change d1 (n+5) = d1 (n+4) + d2 (n+5) at h₅
  omega

private noncomputable abbrev denom : PowerSeries ℤ := (1 - X) * (1 - X ^ 2)^2

private noncomputable def rhs : PowerSeries ℤ :=
  X ^ 3 * (11 * X ^ 8 - 5 * X ^ 7 - 21 * X ^ 6 + 6 * X ^ 5 +
    9 * X ^ 4 + X ^ 2 + 3 * X + 3)

private theorem coeff_denom (b : ℕ → ℤ) (n : ℕ) :
    coeff n (PowerSeries.mk b * denom) =
      b n - (if 1 ≤ n then b (n-1) else 0) -
      2 * (if 2 ≤ n then b (n-2) else 0) +
      2 * (if 3 ≤ n then b (n-3) else 0) +
      (if 4 ≤ n then b (n-4) else 0) -
      (if 5 ≤ n then b (n-5) else 0) := by
  let B := PowerSeries.mk b
  change coeff n (B * denom) = _
  have h : B * denom = B - B*X^1 - (B*X^2 + B*X^2) +
      (B*X^3 + B*X^3) + B*X^4 - B*X^5 := by
    dsimp [denom]
    ring
  rw [h]
  simp only [map_add, map_sub, coeff_mul_X_pow', B, coeff_mk]
  ring

private theorem coeff_rhs (n : ℕ) :
    coeff n rhs = (if n = 11 then 11 else 0) - (if n = 10 then 5 else 0) -
      (if n = 9 then 21 else 0) + (if n = 8 then 6 else 0) +
      (if n = 7 then 9 else 0) + (if n = 5 then 1 else 0) +
      (if n = 4 then 3 else 0) + (if n = 3 then 3 else 0) := by
  have h : rhs = 11 • (X^11 : PowerSeries ℤ) - 5 • X^10 - 21 • X^9 +
      6 • X^8 + 9 • X^7 + X^5 + 3 • X^4 + 3 • X^3 := by
    unfold rhs
    simp only [nsmul_eq_mul]
    ring
  rw [h]
  simp only [map_add, map_sub, map_nsmul, coeff_X_pow]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, mul_ite, mul_one, mul_zero]

private theorem diff_tail (n : ℕ) (hn : 7 ≤ n) :
    a (n+1) - a n = d1 (n+2) := by
  rw [a, a, if_neg (by omega), if_neg (by omega)]
  have h := adv (n-1)
  rw [show n-1+3 = n+2 by omega, show n-1+2 = n+1 by omega] at h
  rw [show n+1+1 = n+2 by omega, h]
  ring

private theorem formula : PowerSeries.mk a * denom = rhs := by
  ext n
  rw [coeff_denom, coeff_rhs]
  by_cases hn : n < 12
  · interval_cases n <;> decide
  · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega),
      if_pos (by omega), if_pos (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have h₁ := diff_tail (n-1) (by omega)
    have h₃ := diff_tail (n-3) (by omega)
    have h₅ := diff_tail (n-5) (by omega)
    rw [show n-1+1 = n by omega, show n-1+2 = n+1 by omega] at h₁
    rw [show n-3+1 = n-2 by omega, show n-3+2 = n-1 by omega] at h₃
    rw [show n-5+1 = n-4 by omega, show n-5+2 = n-3 by omega] at h₅
    have h := d1_affine (n-6)
    rw [show n-6+7 = n+1 by omega, show n-6+5 = n-1 by omega,
      show n-6+3 = n-3 by omega] at h
    omega


theorem literal_program_formula :
    PowerSeries.mk prog * ((1 - X) * (1 - X ^ 2)^2) = X^3 * (X^2 + 3 * X + 3) := by
  have hR (n : ℕ) : coeff n ((X : PowerSeries ℤ)^3 * (X^2 + 3 * X + 3)) =
      (if n = 5 then 1 else 0) + (if n = 4 then 3 else 0) + (if n = 3 then 3 else 0) := by
    have e : (X : PowerSeries ℤ)^3 * (X^2 + 3 * X + 3) =
        X^5 + 3 • X^4 + 3 • X^3 := by
      simp only [nsmul_eq_mul]
      ring
    rw [e]
    simp only [map_add, map_nsmul, coeff_X_pow]
    simp only [nsmul_eq_mul, Nat.cast_ofNat, mul_ite, mul_one, mul_zero]
  ext n
  rw [coeff_denom, hR]
  by_cases hn : n < 8
  · interval_cases n <;> decide
  · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega),
      if_pos (by omega), if_pos (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)]
    have h₁ := adv (n-3)
    have h₃ := adv (n-5)
    have h₅ := adv (n-7)
    rw [show n-3+3 = n by omega, show n-3+2 = n-1 by omega] at h₁
    rw [show n-5+3 = n-2 by omega, show n-5+2 = n-3 by omega] at h₃
    rw [show n-7+3 = n-4 by omega, show n-7+2 = n-5 by omega] at h₅
    have h := d1_affine (n-7)
    rw [show n-7+7 = n by omega, show n-7+5 = n-2 by omega,
      show n-7+3 = n-4 by omega] at h
    omega

end A230370Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a230370.main := A230370Proof.formula
