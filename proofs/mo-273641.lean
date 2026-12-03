import OMAStatements.S_mo_273641
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_273641.main := by
  intro x y _ _ h
  set c : Matrix (Fin 2) (Fin 2) ℂ := x * y - y * x with hc
  have htr : c 1 1 = - c 0 0 := by
    simp only [hc, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hc2 : c ^ 2 = (c 0 0 ^ 2 + c 0 1 * c 1 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, htr] <;> ring
  have comm : ∀ m : Matrix (Fin 2) (Fin 2) ℂ, c ^ 2 * m = m * c ^ 2 := by
    intro m; rw [hc2]; simp
  have e1 : x ^ 2 * y - y * x ^ 2 = 0 := by
    calc x ^ 2 * y - y * x ^ 2 = (x ^ 2 + y ^ 2) * y - y * (x ^ 2 + y ^ 2) := by noncomm_ring
      _ = (1 + c ^ 2) * y - y * (1 + c ^ 2) := by rw [h]
      _ = c ^ 2 * y - y * c ^ 2 := by noncomm_ring
      _ = 0 := by rw [comm y]; simp
  have e2 : x * y ^ 2 - y ^ 2 * x = 0 := by
    calc x * y ^ 2 - y ^ 2 * x = x * (x ^ 2 + y ^ 2) - (x ^ 2 + y ^ 2) * x := by noncomm_ring
      _ = x * (1 + c ^ 2) - (1 + c ^ 2) * x := by rw [h]
      _ = x * c ^ 2 - c ^ 2 * x := by noncomm_ring
      _ = 0 := by rw [comm x]; simp
  constructor
  · have : x * (-Complex.I • c) + (-Complex.I • c) * x = -Complex.I • (x ^ 2 * y - y * x ^ 2) := by
      simp only [hc, smul_sub, mul_smul_comm, smul_mul_assoc, ← smul_add]
      congr 1; noncomm_ring
    rw [this, e1]; simp
  · have : y * (-Complex.I • c) + (-Complex.I • c) * y = -Complex.I • (x * y ^ 2 - y ^ 2 * x) := by
      simp only [hc, smul_sub, mul_smul_comm, smul_mul_assoc, ← smul_add]
      congr 1; noncomm_ring
    rw [this, e2]; simp
