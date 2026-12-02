import OMAStatements.S_mo_462624
import Mathlib

open OMA.S_mo_462624 in
theorem OMA.solution : type_of% @OMA.S_mo_462624.main := by
  intro n a B
  constructor
  · intro h
    have e1 : ∀ j : Fin n, a j = 0 := by
      intro j
      have := congrFun (congrFun h (Sum.inl ())) (Sum.inr (Sum.inr j))
      simp [Matrix.mul_apply, Fintype.sum_sum_type, M, Ω, Matrix.fromBlocks, Matrix.one_apply] at this
      linarith
    refine ⟨funext e1, ?_⟩
    ext i j
    have := congrFun (congrFun h (Sum.inr (Sum.inr i))) (Sum.inr (Sum.inr j))
    simp [Matrix.mul_apply, Fintype.sum_sum_type, M, Ω, Matrix.fromBlocks, Matrix.one_apply] at this
    simp [Matrix.transpose_apply]
    linarith
  · rintro ⟨rfl, hB⟩
    ext x y
    rcases x with x | x | x <;> rcases y with y | y | y <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, M, Ω, Matrix.fromBlocks, Matrix.one_apply]
    have := congrFun (congrFun hB x) y
    simp [Matrix.transpose_apply] at this
    linarith
