import OMAStatements.S_mo_295243
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_295243.main := by
  intro n k A hn _ hrow
  have h1 : A.mulVec (fun _ => (1:ℤ)) = fun _ => (k:ℤ) := by
    ext i; simp [Matrix.mulVec, dotProduct, hrow i]
  have h2 : A.det • (fun _ : Fin n => (1:ℤ)) = (k:ℤ) • (A.adjugate.mulVec (fun _ => (1:ℤ))) := by
    have := congrArg A.adjugate.mulVec h1
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul] at this
    ext i
    have := congrFun this i
    simp [Matrix.mulVec, dotProduct, Matrix.smul_apply] at this ⊢
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
    rw [this, ← Finset.sum_mul, mul_comm]
  have hdvd : (k:ℤ) ∣ A.det := by
    have := congrFun h2 ⟨0, hn⟩
    simp at this
    exact ⟨_, this⟩
  refine ⟨hdvd, fun hd => ?_⟩
  exact Int.le_of_dvd (abs_pos.mpr hd) ((dvd_abs _ _).mpr hdvd)
