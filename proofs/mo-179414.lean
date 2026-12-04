import OMAStatements.S_mo_179414
import Mathlib

open OMA.S_mo_179414 Quaternion

theorem OMA.solution : type_of% @OMA.S_mo_179414.main := by
  intro b c d h
  have q0 : (q b c d).re = 0 := rfl
  have q1 : (q b c d).imI = b := rfl
  have q2 : (q b c d).imJ = c := rfl
  have q3 : (q b c d).imK = d := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext <;> simp only [re_mul, imI_mul, imJ_mul, imK_mul, q0, q1, q2, q3, re_neg, imI_neg,
      imJ_neg, imK_neg, re_one, imI_one, imJ_one, imK_one] <;> first | ring1 | linear_combination -h | linear_combination h
  · intro z w
    ext <;> simp only [φ, re_mul, imI_mul, imJ_mul, imK_mul, re_add, imI_add, imJ_add, imK_add,
      re_smul, imI_smul, imJ_smul, imK_smul, re_coe, imI_coe, imJ_coe, imK_coe, q0, q1, q2, q3,
      smul_eq_mul, Complex.mul_re, Complex.mul_im] <;>
      first | ring1 | linear_combination (-(z.im * w.im)) * h | linear_combination (z.im * w.im) * h
  · ext <;> simp [φ, q0, q1, q2, q3]
  · intro z hz
    have hz2 : z.re ^ 2 + z.im ^ 2 = 1 := by
      have := Complex.sq_norm z
      rw [hz, Complex.normSq_apply] at this
      nlinarith
    rw [normSq_def']
    simp only [φ, re_add, imI_add, imJ_add, imK_add, re_smul, imI_smul, imJ_smul, imK_smul,
      re_coe, imI_coe, imJ_coe, imK_coe, q0, q1, q2, q3, smul_eq_mul]
    linear_combination hz2 + z.im ^ 2 * h
