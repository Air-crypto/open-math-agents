import OMAStatements.S_mo_486673
import Mathlib

namespace GramReg
open OMA.S_mo_486673 Matrix

private lemma regularized {m n : ℕ} (H : Mat n) (X : Matrix (Fin m) (Fin n) ℝ) :
    let B := X.transpose * X
    let L := 1 + B * (H.transpose * H)
    let Y := L⁻¹ * B
    IsUnit L.det ∧ Y.PosSemidef ∧ L * Y = B := by
  intro B L Y
  let K := 1 + X * (H.transpose * H) * X.transpose
  have hA : (H.transpose * H).PosSemidef := by
    simpa using posSemidef_conjTranspose_mul_self H
  have hK : K.PosDef := by
    exact PosDef.one.add_posSemidef (by simpa using hA.mul_mul_conjTranspose_same X)
  have hd : IsUnit L.det := by
    have e : L.det = K.det := by
      change (1 + X.transpose * X * (H.transpose * H)).det = _
      rw [Matrix.mul_assoc X.transpose, det_one_add_mul_comm]
    rw [e]
    exact K.isUnit_iff_isUnit_det.mp hK.isUnit
  have commute : L * X.transpose = X.transpose * K := by
    simp only [L, B, K, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc]
  have e : Y = X.transpose * K⁻¹ * X := by
    dsimp only [Y]
    rw [← L.nonsing_inv_mul_cancel_left (X.transpose * K⁻¹ * X) hd]
    congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, commute, Matrix.mul_assoc X.transpose,
      K.mul_nonsing_inv (K.isUnit_iff_isUnit_det.mp hK.isUnit), Matrix.mul_one]
  refine ⟨hd, e ▸ ?_, L.mul_nonsing_inv_cancel_left B hd⟩
  simpa using hK.inv.posSemidef.conjTranspose_mul_mul_same X

lemma characterize {m n : ℕ} (H : Mat n) (X : Matrix (Fin m) (Fin n) ℝ) :
    let B := X.transpose * X
    diagonalMax ((1 + B * (H.transpose * H))⁻¹ * B) ↔
      ∃ Y : Mat n, Y.PosSemidef ∧ (1 - H * Y * H.transpose).PosDef ∧
        diagonalMax Y ∧ generate H Y = B := by
  intro B
  let A := H.transpose * H
  let L := 1 + B * A
  obtain ⟨hd,hpos,hsol⟩ := regularized H X
  change IsUnit L.det at hd
  change (L⁻¹ * B).PosSemidef at hpos
  change L * (L⁻¹ * B) = B at hsol
  constructor
  · intro h
    let Y := L⁻¹ * B
    let C := 1 + H * B * H.transpose
    have hB : B.PosSemidef := by simpa [B] using posSemidef_conjTranspose_mul_self X
    have hc : C.PosDef := PosDef.one.add_posSemidef (by simpa using hB.mul_mul_conjTranspose_same H)
    have hly : (1 + B * (H.transpose * H)) * Y = B := hsol
    have cy : C * H * Y = H * B := by
      dsimp only [C]
      linear_combination (norm := noncomm_ring) H * hly
    have hi : C⁻¹ = 1 - H * Y * H.transpose := by
      apply inv_eq_right_inv
      dsimp only [C] at cy ⊢
      linear_combination (norm := noncomm_ring) -cy * H.transpose
    change Y.PosSemidef at hpos
    have ysym : Y.transpose = Y := by simpa using hpos.isHermitian.eq
    have bsym : B.transpose = B := by simpa using hB.isHermitian.eq
    have rev := congrArg Matrix.transpose hly
    simp only [transpose_mul, transpose_add, transpose_one, transpose_transpose, ysym, bsym] at rev
    refine ⟨Y,hpos,hi ▸ hc.inv,h,?_⟩
    unfold generate
    rw [← hi, C.nonsing_inv_nonsing_inv (C.isUnit_iff_isUnit_det.mp hc.isUnit)]
    linear_combination (norm := noncomm_ring) Y * H.transpose * cy + rev
  · rintro ⟨Y, _, hR, hdiag, hB⟩
    let R := 1 - H * Y * H.transpose
    have hr : R⁻¹ * R = 1 := R.nonsing_inv_mul (R.isUnit_iff_isUnit_det.mp hR.isUnit)
    have hly : L * Y = B := by
      dsimp only [L,A]
      rw [← hB]
      unfold generate
      change (1 + (Y + Y * H.transpose * R⁻¹ * H * Y) * (H.transpose * H)) * Y =
        Y + Y * H.transpose * R⁻¹ * H * Y
      dsimp only [R] at hr
      change (1 + (Y + Y * H.transpose * (1-H*Y*H.transpose)⁻¹ * H * Y) *
        (H.transpose * H)) * Y = _
      dsimp only [R]
      linear_combination (norm := noncomm_ring) -Y * H.transpose * hr * H * Y
    have e : L⁻¹ * B = Y := by rw [← hly, L.nonsing_inv_mul_cancel_left _ hd]
    change diagonalMax (L⁻¹ * B)
    rwa [e]

end GramReg
namespace Lap486673

open Matrix OMA.S_mo_486673
open scoped MatrixOrder

theorem laplacian_posSemidef {n : ℕ} {A : Mat n} (hA : Laplacian A) :
    A.PosSemidef := by
  obtain ⟨hs, _, hoff, hrow⟩ := hA
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by simpa using hs)
  intro x
  simp only [star_trivial, dotProduct, mulVec, Finset.mul_sum]
  have hcol (j : Fin n) : ∑ i, A i j = 0 := by
    simpa only [hs.apply] using hrow j
  have hr : (∑ i, ∑ j, (x i)^2 * A i j) = 0 := by
    simp only [← Finset.mul_sum, hrow, mul_zero, Finset.sum_const_zero]
  have hc : (∑ i, ∑ j, (x j)^2 * A i j) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hcol, mul_zero, Finset.sum_const_zero]
  have heq : (∑ i, ∑ j, (-A i j) * (x i - x j)^2) =
      2 * (∑ i, ∑ j, x i * (A i j * x j)) := by
    calc
      _ = ∑ i, ∑ j, (2 * (x i * (A i j * x j)) - (x i)^2 * A i j - (x j)^2 * A i j) := by
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        ring
      _ = _ := by
        simp only [Finset.sum_sub_distrib, hr, hc, sub_zero]
        simp only [← Finset.mul_sum]
  have hn : 0 ≤ ∑ i, ∑ j, (-A i j) * (x i - x j)^2 := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    by_cases hij : i = j
    · simp [hij]
    · exact mul_nonneg (neg_nonneg.mpr (hoff i j hij)) (sq_nonneg _)
  linarith [heq, hn]

theorem laplacian_factor {n : ℕ} {A : Mat n} (hA : Laplacian A) :
    ∃ H : Mat n, H.transpose * H = A := by
  obtain ⟨H, hH⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (laplacian_posSemidef hA).nonneg
  exact ⟨H, by simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hH.symm⟩

end Lap486673

theorem OMA.solution : type_of% @OMA.S_mo_486673.main := by
  intro n A hA
  obtain ⟨H, hH⟩ := Lap486673.laplacian_factor hA
  refine ⟨H,hH,?_⟩
  intro m X
  subst A
  exact GramReg.characterize H X
