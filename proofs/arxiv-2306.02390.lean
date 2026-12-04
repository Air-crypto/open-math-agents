import OMAStatements.S_arxiv_2306_02390
import Mathlib

open OMA.S_arxiv_2306_02390

namespace AC2306

def Y2 (F : Type) [Field F] : Matrix (Fin 9) (Fin 9) F :=
  !![0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, -1, 0, 0, -2;
     0, 0, 0, 0, 0, 0, 0, 0, -2;
     0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, -1 / 2, 0, 1]

lemma l1 (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (a : F) (ha : a ≠ 0) : xbar F a ^ 2 = 1 := by
  rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [xbar, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;> field_simp

lemma l2a (F : Type) [Field F] (h2 : (2 : F) ≠ 0) : ybar F * ybar F = Y2 F := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ybar, Y2, Matrix.mul_apply, Fin.sum_univ_succ] <;> (try field_simp) <;> (try ring_nf) <;> simp [h2]

lemma l2 (F : Type) [Field F] (h2 : (2 : F) ≠ 0) : ybar F ^ 3 = 1 := by
  rw [pow_three, ← mul_assoc, l2a F h2]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ybar, Y2, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;> field_simp <;>
    ring_nf <;> simp

lemma l3 (F : Type) [Field F] (h2 : (2 : F) ≠ 0) : (ybar F).det = 1 := by
  rw [Matrix.det_succ_row_zero]
  simp [ybar, Fin.sum_univ_succ]
  repeat (rw [Matrix.det_succ_row_zero]; simp [Fin.sum_univ_succ, Fin.succAbove])
  field_simp

set_option maxHeartbeats 4000000 in
lemma l4 (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (a : F) (ha : a ≠ 0) :
    (xbar F a).transpose * OMA.S_arxiv_2306_02390.J F * xbar F a = OMA.S_arxiv_2306_02390.J F := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [xbar, OMA.S_arxiv_2306_02390.J, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.transpose_apply] <;> field_simp

set_option maxHeartbeats 4000000 in
lemma l5 (F : Type) [Field F] (h2 : (2 : F) ≠ 0) :
    (ybar F).transpose * OMA.S_arxiv_2306_02390.J F * ybar F = OMA.S_arxiv_2306_02390.J F := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ybar, OMA.S_arxiv_2306_02390.J, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.transpose_apply] <;> field_simp <;> ring_nf <;> simp

lemma l6 (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (a : F) (ha : a ≠ 0) :
    (xbar F a * ybar F).trace = -(a + a⁻¹) := by
  simp [xbar, ybar, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ]
  field_simp

end AC2306

open AC2306 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_02390.main := by
  intro F _ h2 a ha
  exact ⟨l1 F h2 a ha, l2 F h2, l3 F h2, l4 F h2 a ha, l5 F h2, l6 F h2 a ha⟩
