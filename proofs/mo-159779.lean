import OMAStatements.S_mo_159779
import Mathlib

namespace HU2
open Matrix

lemma detblk {R : Type*} [CommRing R] {m : Type*} [Fintype m] [DecidableEq m]
    (a b : Matrix m m R) :
    (fromBlocks a b b a).det = (a + b).det * (a - b).det := by
  have h : fromBlocks (1 : Matrix m m R) 0 (-1) 1 * fromBlocks a b b a * fromBlocks 1 0 1 1
      = fromBlocks (a + b) b 0 (a - b) := by
    simp only [fromBlocks_multiply]
    ext (i|i) (j|j) <;> simp [Matrix.add_apply, Matrix.sub_apply] <;> ring
  have h2 := congrArg Matrix.det h
  rw [det_mul, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_fromBlocks_zero₁₂] at h2
  simpa using h2

lemma cm {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) :
    charmatrix (fromBlocks A B B A) =
      fromBlocks (charmatrix A) (-(B.map Polynomial.C)) (-(B.map Polynomial.C)) (charmatrix A) := by
  refine Matrix.ext fun i j => ?_
  rcases i with i|i <;> rcases j with j|j <;> simp [charmatrix_apply, Matrix.diagonal_apply]

lemma cp {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) :
    (fromBlocks A B B A).charpoly = (A + B).charpoly * (A - B).charpoly := by
  unfold Matrix.charpoly
  rw [cm, detblk]
  congr 2
  · refine Matrix.ext fun i j => ?_; simp [charmatrix_apply, Matrix.diagonal_apply]; ring
  · refine Matrix.ext fun i j => ?_; simp [charmatrix_apply, Matrix.diagonal_apply]; ring

end HU2

theorem OMA.solution : type_of% @OMA.S_mo_159779.main := by
  intro n A B
  have h := HU2.cp A B
  refine ⟨h, fun μ => ?_⟩
  rw [Polynomial.IsRoot, h, Polynomial.eval_mul, mul_eq_zero]
  rfl
