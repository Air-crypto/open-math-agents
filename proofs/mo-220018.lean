import OMAStatements.S_mo_220018
import Mathlib

open Matrix Polynomial OMA.S_mo_220018

namespace MO220018

private abbrev Idx := Fin 2 × Fin 1

private noncomputable def low (i : Idx) : ℝ := if i.1 = 0 then 1/4 else 3/4

private noncomputable def high (i : Idx) : ℝ := if i.1 = 0 then 3/4 else 1/4

private def exampleX (j : Fin 2) (_ : Fin 1) : ℝ := if j = 0 then 2 else 0

private lemma boundedDiagonal (v : Idx → ℝ) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) :
    (diagonal v).PosSemidef ∧ (1 - diagonal v).PosSemidef := by
  constructor
  · exact posSemidef_diagonal_iff.mpr fun i => (hv i).1
  · rw [← diagonal_one, diagonal_sub]
    exact posSemidef_diagonal_iff.mpr fun i => sub_nonneg.mpr (hv i).2

private lemma exampleD :
    blockD 1 exampleX = diagonal (fun i : Idx => if i.1 = 0 then 1 else 0) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [blockD, blockNorm, exampleX, diagonal_apply, Fin.sum_univ_one,
      show Real.sqrt ((2 : ℝ)^2) = 2 by rw [Real.sqrt_sq_eq_abs]; norm_num]

private lemma lowAB : productAB 1 exampleX (diagonal low) =
    diagonal (fun _ : Idx => (1/4 : ℝ)) := by
  rw [productAB, exampleD, ← diagonal_one, diagonal_sub, diagonal_sub,
    diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_add]
  congr 1
  funext ⟨i,a⟩
  fin_cases i <;> norm_num [low]

private lemma highAB : productAB 1 exampleX (diagonal high) =
    diagonal (fun _ : Idx => (3/4 : ℝ)) := by
  rw [productAB, exampleD, ← diagonal_one, diagonal_sub, diagonal_sub,
    diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_add]
  congr 1
  funext ⟨i,a⟩
  fin_cases i <;> norm_num [high]

theorem different_spectra : ¬ SpectralDetermination := by
  intro h
  have hlow := boundedDiagonal low (by intro ⟨i,a⟩; fin_cases i <;> norm_num [low])
  have hhigh := boundedDiagonal high (by intro ⟨i,a⟩; fin_cases i <;> norm_num [high])
  have hsame : (diagonal low).charpoly = (diagonal high).charpoly := by
    simp [charpoly_diagonal, Fintype.prod_prod_type, Fin.prod_univ_two, low, high,
      mul_comm]
  have hnorm : ∀ j, blockNorm exampleX j ≠ 1 := by
    intro j
    fin_cases j <;>
      norm_num [blockNorm, exampleX, Fin.sum_univ_one,
        show Real.sqrt ((2 : ℝ)^2) = 2 by rw [Real.sqrt_sq_eq_abs]; norm_num]
  have hab := h 2 1 (by decide) (by decide) 1 (by norm_num) exampleX hnorm
    (diagonal low) (diagonal high) hlow.1 hlow.2 hhigh.1 hhigh.2 hsame
  rw [lowAB, highAB] at hab
  have hconst := congrArg (fun p : ℝ[X] => p.eval 0) hab
  norm_num [charpoly_diagonal, Fintype.prod_prod_type, Fin.prod_univ_two, Fin.prod_univ_one] at hconst

end MO220018

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Pointwise

namespace MO220Bound

private lemma psd_blockDiagonal {ι J : Type} [Fintype ι] [DecidableEq ι]
    [Fintype J] [DecidableEq J] {M : J → Matrix ι ι ℝ}
    (h : ∀ j, (M j).PosSemidef) : (blockDiagonal M).PosSemidef := by
  have hf j : ∃ S : Matrix ι ι ℝ, M j = Sᴴ * S := by
    exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (nonneg_iff_posSemidef.mpr (h j))
  choose S hS using hf
  rw [show blockDiagonal M = (blockDiagonal S)ᴴ * blockDiagonal S by
    rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    exact congrArg blockDiagonal (funext hS)]
  exact posSemidef_conjTranspose_mul_self _

private lemma psd_complexify {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (h : A.PosSemidef) :
    (A.map Complex.ofRealHom).PosSemidef := by
  obtain ⟨S, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (nonneg_iff_posSemidef.mpr h)
  have hstar : ((star S).map Complex.ofRealHom) = (S.map Complex.ofRealHom)ᴴ := by
    ext i j
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
  have hmul : ((star S * S).map Complex.ofRealHom) =
      (star S).map Complex.ofRealHom * S.map Complex.ofRealHom :=
    Matrix.map_mul
  rw [hmul, hstar]
  exact posSemidef_conjTranspose_mul_self _

private noncomputable def oneBlock {c : ℕ} (a r : ℝ) (u : Fin c → ℝ) : Matrix (Fin c) (Fin c) ℝ :=
  if a < r then 1 - (a / r) • (1 - (r^2)⁻¹ • vecMulVec u u) else 0

private lemma oneBlock_bounds {c : ℕ} {a r : ℝ} (ha : 0 < a)
    (u : Fin c → ℝ) (hr : r^2 = u ⬝ᵥ u) :
    (oneBlock a r u).PosSemidef ∧ (1 - oneBlock a r u).PosSemidef := by
  unfold oneBlock
  split_ifs with har
  · let P : Matrix (Fin c) (Fin c) ℝ := (r^2)⁻¹ • vecMulVec u u
    let t := a/r
    have hrp : 0 < r := ha.trans har
    have ht : 0 ≤ t := div_nonneg ha.le hrp.le
    have ht' : t ≤ 1 := (div_le_one hrp).mpr har.le
    have hP : P.PosSemidef := by
      apply Matrix.PosSemidef.smul _ (by positivity)
      simpa using posSemidef_vecMulVec_self_star u
    have hPrw : P * P = P := by
      dsimp [P]
      rw [smul_mul_smul_comm, vecMulVec_mul_vecMulVec, ← hr,
        ← vecMulVec_smul, smul_smul]
      congr 1
      field_simp
      rw [vecMulVec_smul]
    have hQh : (1-P).IsHermitian := isHermitian_one.sub hP.1
    have hQ : (1-P).PosSemidef := by
      have hS : (1-P)ᴴ * (1-P) = 1-P := by
        rw [hQh.eq, sub_mul, mul_sub, mul_sub, hPrw, one_mul, mul_one]
        simp
      rw [← hS]
      exact posSemidef_conjTranspose_mul_self _
    change (1 - t • (1-P)).PosSemidef ∧ (1 - (1 - t • (1-P))).PosSemidef
    constructor
    · rw [show 1 - t • (1-P) = (1-t) • (1 : Matrix (Fin c) (Fin c) ℝ) + t • P by
        rw [smul_sub, sub_smul, one_smul]
        abel]
      exact (Matrix.PosSemidef.one.smul (sub_nonneg.mpr ht')).add (hP.smul ht)
    · simpa only [sub_sub_cancel] using hQ.smul ht
  · simp [Matrix.PosSemidef.one, Matrix.PosSemidef.zero]

private lemma blockD_bounds {d c : ℕ} {κ : ℝ} (hκ : 0 < κ) (x : Fin d → Fin c → ℝ) :
    (blockD κ x).PosSemidef ∧ (1 - blockD κ x).PosSemidef := by
  let M := fun j => oneBlock κ (blockNorm x j) (x j)
  have hM j : (M j).PosSemidef ∧ (1 - M j).PosSemidef := by
    apply oneBlock_bounds hκ
    unfold blockNorm dotProduct
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    simp only [pow_two]
  let f := Prod.swap (α := Fin d) (β := Fin c)
  have he : (blockDiagonal M).submatrix f f = blockD κ x := by
    ext ⟨i,a⟩ ⟨j,b⟩
    by_cases h : i = j
    · subst j
      by_cases hκi : κ < blockNorm x i
      · simp [blockD, M, f, submatrix, oneBlock, blockDiagonal_apply, hκi,
          Matrix.one_apply, div_eq_mul_inv, vecMulVec_apply, mul_comm]
      · simp [blockD, M, f, submatrix, oneBlock, blockDiagonal_apply, hκi]
    · simp [blockD, f, submatrix, blockDiagonal_apply, h]
  constructor
  · exact he ▸ (psd_blockDiagonal fun j => (hM j).1).submatrix f
  · have hsub : blockDiagonal (fun j => 1 - M j) = 1 - blockDiagonal M := by
      change blockDiagonal (1 - M) = _
      simpa only [blockDiagonalRingHom_apply, blockDiagonal_one] using
        map_sub (blockDiagonalRingHom (Fin c) (Fin d) ℝ) 1 M
    have h := (psd_blockDiagonal fun j => (hM j).2).submatrix f
    rw [hsub] at h
    change ((1 : Matrix (Fin c × Fin d) _ ℝ).submatrix f f - (blockDiagonal M).submatrix f f).PosSemidef at h
    rw [he] at h
    have hf : Function.Injective f := Prod.swap_injective
    simpa only [submatrix_one _ hf] using h

private lemma centered_norm_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ l ∈ spectrum ℝ A, |2*l-1| ≤ R) : ‖(2 : ℝ) • A - 1‖ ≤ R := by
  have hc : cfc (fun x : ℝ => 2*x-1) A = (2 : ℝ) • A - 1 := by
    have hs := hA.isSelfAdjoint
    rw [cfc_sub (fun x : ℝ => 2*x) (fun _ => 1) A (by fun_prop) (by fun_prop),
      cfc_const_mul_id (2 : ℝ) A hs, cfc_const_one ℝ A]
  rw [← hc]
  exact norm_cfc_le hR (by simpa [Real.norm_eq_abs] using h)

set_option maxHeartbeats 1000000 in
theorem product_bound {d c : ℕ} (hd : 0 < d) (hc : 0 < c) {κ : ℝ} (hκ : 0 < κ) (x : Fin d → Fin c → ℝ)
    (G : Matrix (Fin d × Fin c) (Fin d × Fin c) ℝ) (hG : G.PosSemidef)
    (R : ℝ) (hR : 0 ≤ R) (hL : ∀ l ∈ spectrum ℝ (G.map Complex.ofRealHom), |2*l-1| ≤ R)
    (z : ℂ) (hz : z ∈ spectrum ℂ ((productAB κ x G).map Complex.ofRealHom)) :
    ‖2*z-1‖ ≤ R := by
  let : Nonempty (Fin d × Fin c) := ⟨⟨⟨0,hd⟩, ⟨0,hc⟩⟩⟩
  let A := G.map Complex.ofRealHom
  let D := (blockD κ x).map Complex.ofRealHom
  let B := (productAB κ x G).map Complex.ofRealHom
  have hMap : B = A*D + (1-A)*(1-D) := by
    change (G * blockD κ x + (1-G) * (1-blockD κ x)).map Complex.ofRealHom = _
    let φ := Complex.ofRealHom.mapMatrix (m := Fin d × Fin c)
    change φ (G * blockD κ x + (1-G) * (1-blockD κ x)) =
      φ G * φ (blockD κ x) + (1 - φ G) * (1 - φ (blockD κ x))
    simp only [map_add, map_mul, map_sub, map_one]
  have hD : D.PosSemidef := psd_complexify (blockD_bounds hκ x).1
  have hcD : (1-D).PosSemidef := by
    have h := psd_complexify (blockD_bounds hκ x).2
    let φ := Complex.ofRealHom.mapMatrix (m := Fin d × Fin c)
    change (φ (1-blockD κ x)).PosSemidef at h
    change (1 - φ (blockD κ x)).PosSemidef
    simpa only [map_sub, map_one] using h
  have hDn : ‖(2 : ℝ) • D - 1‖ ≤ 1 := by
    apply centered_norm_le hD.1 zero_le_one
    intro l hLD
    have hlo : 0 ≤ l := spectrum_nonneg_of_nonneg (nonneg_iff_posSemidef.mpr hD) hLD
    have hcomp : 1-l ∈ spectrum ℝ (1-D) := by
      have he : ({(1 : ℝ)} : Set ℝ) - spectrum ℝ D = spectrum ℝ (1-D) := by
        simpa only [map_one] using spectrum.singleton_sub_eq D (1 : ℝ)
      rw [← he]
      exact ⟨1, by simp, l, hLD, rfl⟩
    have hlo' : 0 ≤ 1-l := spectrum_nonneg_of_nonneg (nonneg_iff_posSemidef.mpr hcD) hcomp
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hAn : ‖(2 : ℝ) • A - 1‖ ≤ R :=
    centered_norm_le (psd_complexify hG).1 hR hL
  have hspec : 2*z-1 ∈ spectrum ℂ ((2 : ℝ) • B - 1) := by
    have htw : 2*z ∈ spectrum ℂ ((2 : ℂ) • B) := by
      rw [spectrum.smul_eq_smul _ _ ⟨z,hz⟩]
      exact ⟨z, hz, rfl⟩
    have htw' := spectrum.add_mem_add_iff (a := (2 : ℂ) • B) (r := 2*z) (s := -1) |>.mpr htw
    have hsm : (2 : ℂ) • B = (2 : ℝ) • B := by
      ext i j
      simp [Complex.real_smul]
    simpa only [map_neg, map_one, sub_eq_add_neg, hsm,
      add_comm (-1 : Matrix (Fin d × Fin c) _ ℂ)] using htw'
  have hidentity : (2 : ℝ) • B - 1 = ((2 : ℝ) • A - 1) * ((2 : ℝ) • D - 1) := by
    rw [hMap]
    simp only [two_smul, sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one]
    abel
  calc
    _ ≤ ‖(2 : ℝ) • B - 1‖ := spectrum.norm_le_norm_of_mem hspec
    _ ≤ ‖(2 : ℝ) • A - 1‖ * ‖(2 : ℝ) • D - 1‖ := by
      rw [hidentity]
      exact norm_mul_le _ _
    _ ≤ R := by nlinarith [mul_le_mul hAn hDn (norm_nonneg ((2 : ℝ) • D - 1)) hR]

end MO220Bound


theorem OMA.solution : type_of% @OMA.S_mo_220018.main := by
  refine ⟨MO220018.different_spectra, ?_⟩
  intro d c hd hc κ hκ x _ G hG _ R hR hL z hz
  exact MO220Bound.product_bound hd hc hκ x G hG R hR hL z hz
