import OMAStatements.S_mo_144367
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_144367.main) := by
  intro h
  have := h 2 (Units.mk (Matrix.diagonal ![1, 2]) (Matrix.diagonal ![1, 1/2]) (by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i; fin_cases i <;> simp) (by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i; fin_cases i <;> simp)) 1 (by simp)
    (Submodule.span ℝ {![1, 1]})
  have h1 : OMA.S_mo_144367.Invariant (1 : Matrix (Fin 2) (Fin 2) ℝ) (Submodule.span ℝ {![1, 1]}) := by
    intro v hv; simpa using hv
  have h2 := this.mpr (by simpa using h1)
  have h3 := h2 ![1, 1] (Submodule.subset_span rfl)
  rw [Submodule.mem_span_singleton] at h3
  obtain ⟨c, hc⟩ := h3
  have e0 := congrFun hc 0
  have e1 := congrFun hc 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal] at e0 e1
  linarith
