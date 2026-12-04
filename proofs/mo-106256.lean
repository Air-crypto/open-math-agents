import OMAStatements.S_mo_106256
import Mathlib

open OMA.S_mo_106256 in
theorem OMA.solution : type_of% @OMA.S_mo_106256.main := by
  constructor
  · intro h
    have hsub : orbit !![0, 0; 1, 0] ⊆ {N | N.det = 0} := by
      rintro N ⟨g, rfl⟩
      simp only [Set.mem_setOf_eq, Matrix.det_mul]
      have : ((g : Matrix (Fin 2) (Fin 2) ℂ)).det = 1 := g.2
      have h2 : (((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)).det = 1 := (g⁻¹).2
      simp [Matrix.det_fin_two]
    have hcl : IsClosed {N : Matrix (Fin 2) (Fin 2) ℂ | N.det = 0} :=
      isClosed_eq (by fun_prop) continuous_const
    have := closure_minimal hsub hcl
    rw [h] at this
    have hm : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) ∈ sl2 := by simp [sl2, Matrix.trace_fin_two]
    have := this hm
    simp [Matrix.det_fin_two] at this
  · intro h
    let g : Matrix.SpecialLinearGroup (Fin 2) ℂ := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
    have hginv : ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = !![1, -1; 0, 1] := by
      rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
      ext i j; fin_cases i <;> fin_cases j <;> simp [g]
    have hmem : (!![1, -2; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) ∈ orbit !![1, 0; 0, -1] := by
      refine ⟨g, ?_⟩
      rw [hginv]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    rw [h] at hmem
    obtain ⟨c, hc⟩ := hmem
    have h2 := congrFun (congrFun hc 0) 1
    simp at h2
