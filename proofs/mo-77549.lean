import OMAStatements.S_mo_77549
import Mathlib

open Matrix OMA.S_mo_77549
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_77549.main := by
  intro n A B _ _ h
  dsimp only
  let e : Fin n → ℝ := fun _ => 1
  change (∑ i, (B *ᵥ e) i) ≤ (n : ℝ) ↔
    ∃ z : Fin n → ℝ,
      (A.transpose * A * A.transpose) *ᵥ z = A.transpose *ᵥ e ∧
      (∑ i, (A.transpose *ᵥ z) i) ≤ (n : ℝ)
  obtain ⟨hABA, hBAB, hAB, hBA⟩ := h
  have htAB : B.transpose * A.transpose = A * B := by
    simpa only [transpose_mul] using hAB
  have htBA : A.transpose * B.transpose = B * A := by
    simpa only [transpose_mul] using hBA
  have hnormal : A.transpose * A * B = A.transpose := by
    calc
      A.transpose * A * B = A.transpose * (B.transpose * A.transpose) := by
        rw [htAB, Matrix.mul_assoc]
      _ = (A * B * A).transpose := by simp only [transpose_mul]
      _ = A.transpose := by rw [hABA]
  have hrow : A.transpose * B.transpose * B = B := by
    rw [htBA, hBAB]
  have hfix : (B * A) * A.transpose = A.transpose := by
    calc
      (B * A) * A.transpose = A.transpose * (B.transpose * A.transpose) := by
        rw [← htBA, Matrix.mul_assoc]
      _ = (A * B * A).transpose := by simp only [transpose_mul]
      _ = A.transpose := by rw [hABA]
  constructor
  · intro hle
    have hrep : A.transpose *ᵥ ((B.transpose * B) *ᵥ e) = B *ᵥ e := by
      rw [mulVec_mulVec, ← Matrix.mul_assoc, hrow]
    refine ⟨(B.transpose * B) *ᵥ e, ?_, ?_⟩
    · rw [← mulVec_mulVec, hrep, mulVec_mulVec, hnormal]
    · rwa [hrep]
  · rintro ⟨z, hz, hle⟩
    have hAz : A *ᵥ (A.transpose *ᵥ z) = (A * B) *ᵥ e := by
      calc
        A *ᵥ (A.transpose *ᵥ z) = (B.transpose * (A.transpose * A * A.transpose)) *ᵥ z := by
          rw [← Matrix.mul_assoc B.transpose (A.transpose * A) A.transpose,
            ← Matrix.mul_assoc B.transpose A.transpose A, htAB, hABA, mulVec_mulVec]
        _ = B.transpose *ᵥ (A.transpose *ᵥ e) := by rw [← mulVec_mulVec, hz]
        _ = (A * B) *ᵥ e := by rw [mulVec_mulVec, htAB]
    have hrep : A.transpose *ᵥ z = B *ᵥ e := by
      calc
        A.transpose *ᵥ z = B *ᵥ (A *ᵥ (A.transpose *ᵥ z)) := by
          rw [mulVec_mulVec _ B A, mulVec_mulVec, hfix]
        _ = B *ᵥ ((A * B) *ᵥ e) := by rw [hAz]
        _ = B *ᵥ e := by rw [mulVec_mulVec, ← Matrix.mul_assoc, hBAB]
    rwa [hrep] at hle
