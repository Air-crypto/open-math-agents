import OMAStatements.S_mo_233082
import Mathlib

namespace MatrixResidual
open Matrix OMA.S_mo_233082
open scoped MatrixOrder
variable {n : ℕ}
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private lemma scalar {d : ℝ} (hd : 0 < d) :
    0 < best d ∧ best d + (best d)⁻¹ * d - 1 = max 0 (2 * Real.sqrt d - 1) := by
  unfold best
  have hs := Real.sq_sqrt hd.le
  have hs' := Real.sqrt_nonneg d
  split_ifs with h
  · have k := Real.sq_sqrt (show 0 ≤ 1 - 4 * d by linarith)
    have kp := Real.sqrt_nonneg (1 - 4*d)
    have hn : 0 < (1 + Real.sqrt (1 - 4*d))/2 := by positivity
    refine ⟨hn, ?_⟩
    rw [max_eq_left (by nlinarith : 2 * Real.sqrt d - 1 ≤ 0)]
    field_simp
    nlinarith
  · have hp := Real.sqrt_pos.2 hd
    refine ⟨hp, ?_⟩
    rw [max_eq_right (by nlinarith : 0 ≤ 2 * Real.sqrt d - 1)]
    field_simp
    nlinarith

private lemma coords (A C : M n) (ha : A.PosDef) (hc : C.PosDef) :
    ∃ (T : M n) (d : Fin n → ℝ), IsUnit T ∧ A = T * T.transpose ∧
      T.transpose * C * T = diagonal d ∧ ∀ i, 0 < d i := by
  obtain ⟨F, hf⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.posSemidef.nonneg
  have hf' : A = F.transpose * F := hf
  have hfu : IsUnit F := by
    have h := ha.isUnit
    rw [hf', isUnit_iff_isUnit_det, det_mul, det_transpose, IsUnit.mul_iff] at h
    exact F.isUnit_iff_isUnit_det.mpr h.2
  let G := F * C * F.transpose
  have hg : G.PosDef := hc.mul_mul_conjTranspose_same (vecMul_injective_of_isUnit hfu)
  let U := hg.isHermitian.eigenvectorUnitary
  let u : M n := U
  have hu : IsUnit u := Unitary.isUnit_coe
  have huu : u * u.transpose = 1 := Unitary.coe_mul_star_self U
  refine ⟨F.transpose * u, hg.isHermitian.eigenvalues, ((isUnit_transpose F).mpr hfu).mul hu, ?_, ?_, hg.eigenvalues_pos⟩
  · rw [transpose_mul, transpose_transpose, mul_assoc, ← mul_assoc u, huu, one_mul, hf']
  · have he := hg.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    change u.transpose * G * u = diagonal hg.isHermitian.eigenvalues at he
    simpa only [transpose_mul, transpose_transpose, G, mul_assoc] using he

private lemma diag_bound (Y : M n) (hy : Y.PosDef) (d : Fin n → ℝ) (hd : ∀ i, 0 < d i)
    (i : Fin n) : 2 * Real.sqrt (d i) ≤ Y i i + Y⁻¹ i i * d i := by
  let D : M n := diagonal (fun k => Real.sqrt (d k))
  have hh := hy.inv.posSemidef.conjTranspose_mul_mul_same (Y-D)
  have hY : Y.transpose = Y := hy.isHermitian
  have hD : D.transpose = D := by simp [D]
  have htr : (Y-D).conjTranspose = Y-D := by
    change (Y-D).transpose = _
    rw [transpose_sub,hY,hD]
  rw [htr, sub_mul, mul_sub, sub_mul, sub_mul, mul_nonsing_inv _ (Y.isUnit_iff_isUnit_det.mp hy.isUnit),
    one_mul, one_mul, mul_assoc D, nonsing_inv_mul _ (Y.isUnit_iff_isUnit_det.mp hy.isUnit), mul_one] at hh
  have h := hh.diag_nonneg (i := i)
  simp [D, diagonal_mul, mul_diagonal] at h
  nlinarith only [h, (show Real.sqrt (d i) ^ 2 * Y⁻¹ i i = d i * Y⁻¹ i i by rw [Real.sq_sqrt (hd i).le])]

private lemma change_loss (A X C T : M n) (ht : IsUnit T) (ha : A = T * T.transpose)
    (d : Fin n → ℝ) (hc : T.transpose * C * T = diagonal d) :
    loss A X C T = ∑ i, ∑ j, ((T.transpose * X * T +
      (T.transpose * X * T)⁻¹ * diagonal d - 1) i j)^2 := by
  have htt := (isUnit_transpose T).mpr ht
  have hid := T.isUnit_iff_isUnit_det.mp ht
  have hit := T.transpose.isUnit_iff_isUnit_det.mp htt
  unfold loss
  congr 1
  rw [ha, ← hc, mul_sub, mul_add, sub_mul, add_mul, mul_one, nonsing_inv_mul T hid,
    Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  simp only [mul_assoc, nonsing_inv_mul_cancel_left T _ hid,
    nonsing_inv_mul_cancel_left T.transpose _ hit]

private lemma lower (Y : M n) (hy : Y.PosDef) (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) :
    ∑ i, (max 0 (2 * Real.sqrt (d i) - 1)) ^ 2 ≤
    ∑ i, ∑ j, ((Y + Y⁻¹ * diagonal d - 1) i j)^2 := by
  apply Finset.sum_le_sum
  intro i _
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => ((Y + Y⁻¹ * diagonal d - 1) i j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  simp only [Matrix.sub_apply, Matrix.add_apply, mul_diagonal, one_apply_eq]
  have h := diag_bound Y hy d hd i
  rcases le_total (2 * Real.sqrt (d i) - 1) 0 with h' | h'
  · rw [max_eq_left h',zero_pow (by decide : 2 ≠ 0)]
    positivity
  · rw [max_eq_right h']
    exact pow_le_pow_left₀ h' (by linarith) 2

end MatrixResidual

open Matrix MatrixResidual OMA.S_mo_233082

theorem OMA.solution : type_of% @OMA.S_mo_233082.main := by
  intro n A C ha hc
  obtain ⟨T, d, ht, hat, hct, hd⟩ := MatrixResidual.coords A C ha hc
  refine ⟨T, d, ht, hat, hct, hd, ?_⟩
  let D := diagonal (best ∘ d)
  let B := T.transpose⁻¹ * D * T⁻¹
  have hid := T.isUnit_iff_isUnit_det.mp ht
  have hit := T.transpose.isUnit_iff_isUnit_det.mp ((isUnit_transpose T).mpr ht)
  have hD : D.PosDef := PosDef.diagonal (fun i => (MatrixResidual.scalar (hd i)).1)
  have hB : B.PosDef := by
    have hu := isUnit_nonsing_inv_iff.mpr ht
    have h := hD.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hu)
    change (T⁻¹.transpose * D * T⁻¹).PosDef at h
    simpa only [transpose_nonsing_inv] using h
  have hBD : T.transpose * B * T = D := by
    simp only [B,mul_assoc, nonsing_inv_mul T hid,mul_one,mul_nonsing_inv_cancel_left T.transpose _ hit]
  have hI : D⁻¹ = diagonal (fun i => (best (d i))⁻¹) := by
    apply Matrix.inv_eq_right_inv
    ext i j
    by_cases hij : i = j
    · subst j
      simp [D, (MatrixResidual.scalar (hd i)).1.ne']
    · simp [D, hij]
  have hopt : loss A B C T = ∑ i, (max 0 (2 * Real.sqrt (d i) - 1))^2 := by
    rw [MatrixResidual.change_loss A B C T ht hat d hct,hBD]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · rw [hI]
      simp [D, (MatrixResidual.scalar (hd i)).2]
    · intro j _ hj
      rw [hI]
      simp [D, one_apply, Ne.symm hj]
    · simp
  refine ⟨hB,hopt,?_⟩
  intro X hx
  rw [hopt, MatrixResidual.change_loss A X C T ht hat d hct]
  exact MatrixResidual.lower _ (hx.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit ht)) d hd
