import OMAStatements.S_mo_487465
import Mathlib

namespace OMA.T487465
open Polynomial

lemma altsum (R : Type) [CommRing R] (d : ℕ) (hd : Odd d) :
    ∑ i ∈ Finset.range (d + 1), ((-1 : R) ^ i * ((d.choose i : ℕ) : R) ^ 2) = 0 := by
  apply Finset.sum_involution (fun i _ => d - i)
  · intro i hi
    rw [Finset.mem_range] at hi
    have h1 : d - i + i = d := by omega
    have : (-1 : R) ^ (d - i) = - (-1) ^ i := by
      obtain ⟨k, hk⟩ := hd
      have : (-1 : R) ^ d = -1 := by rw [hk]; simp [pow_succ, pow_mul]
      have e : (-1 : R) ^ (d - i) * (-1) ^ i = -1 := by rw [← pow_add, h1]; exact this
      have sq : (-1 : R) ^ i * (-1) ^ i = 1 := by rw [← mul_pow]; simp
      calc (-1 : R) ^ (d - i) = (-1) ^ (d - i) * ((-1) ^ i * (-1) ^ i) := by rw [sq, mul_one]
        _ = ((-1) ^ (d - i) * (-1) ^ i) * (-1) ^ i := by ring
        _ = -(-1) ^ i := by rw [e]; ring
    rw [this, Nat.choose_symm (by omega)]
    ring
  · intro i hi hne heq
    rw [Finset.mem_range] at hi
    obtain ⟨k, hk⟩ := hd
    omega
  · intro i hi
    rw [Finset.mem_range] at hi ⊢
    omega
  · intro i hi
    rw [Finset.mem_range] at hi
    omega

end OMA.T487465

open OMA.S_mo_487465 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_487465.main := by
  intro R _ y₁ y₂ d hd
  have hs := OMA.T487465.altsum R d hd
  have term : ∀ (y : R) (i : ℕ), i ≤ d →
      (((d.choose i * d.choose i : ℕ) : R)) * y ^ (d - i) * (-y) ^ i
        = y ^ d * ((-1) ^ i * ((d.choose i : ℕ) : R) ^ 2) := by
    intro y i hi
    rw [neg_pow]
    have : y ^ d = y ^ (d - i) * y ^ i := by rw [← pow_add, Nat.sub_add_cancel hi]
    rw [this]; push_cast; ring
  refine ⟨?_, ?_⟩
  · rw [show (X + C y₂ : R[X]) = X - C (-y₂) by simp, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    simp only [P, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X]
    simp only [zero_add, Finset.sum_range_one, Nat.choose_zero_right, pow_zero, Nat.cast_mul,
      Nat.cast_one, mul_one, one_mul, tsub_zero]
    have : ∀ i ∈ Finset.range (d + 1),
        ((d.choose i : ℕ) : R) * (d.choose i : ℕ) * y₂ ^ (d - i) * (-y₂) ^ i
          = y₂ ^ d * ((-1) ^ i * ((d.choose i : ℕ) : R) ^ 2) := by
      intro i hi
      have := term y₂ i (by rw [Finset.mem_range] at hi; omega)
      push_cast at this
      exact this
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hs, mul_zero]
  · rw [show (X + C y₁ : R[X]) = X - C (-y₁) by simp, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    simp only [P, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X]
    simp only [zero_add, add_zero, Finset.sum_range_one, Nat.choose_zero_right, pow_zero, Nat.cast_mul,
      Nat.cast_one, mul_one, one_mul, tsub_zero]
    have : ∀ i ∈ Finset.range (d + 1),
        ((d.choose i : ℕ) : R) * (d.choose i : ℕ) * y₁ ^ (d - i) * (-y₁) ^ i
          = y₁ ^ d * ((-1) ^ i * ((d.choose i : ℕ) : R) ^ 2) := by
      intro i hi
      have := term y₁ i (by rw [Finset.mem_range] at hi; omega)
      push_cast at this
      exact this
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hs, mul_zero]
