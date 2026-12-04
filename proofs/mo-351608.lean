import OMAStatements.S_mo_351608
import Mathlib

open OMA.S_mo_351608 in
theorem OMA.solution : type_of% @OMA.S_mo_351608.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have := congrFun (congrFun h 0) 0
    simp [X, Y, Matrix.mul_apply, Fin.sum_univ_two] at this
    rw [Complex.ext_iff] at this
    norm_num at this
  · intro h
    have := congrFun (congrFun h 0) 1
    simp [X, Z, Matrix.mul_apply, Fin.sum_univ_two] at this
    norm_num at this
  · intro h
    have := congrFun (congrFun h 0) 1
    simp [Y, Z, Matrix.mul_apply, Fin.sum_univ_two] at this
    rw [Complex.ext_iff] at this
    norm_num at this
