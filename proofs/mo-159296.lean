import OMAStatements.S_mo_159296
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_159296.main := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, 0, by simp, squarefree_one⟩
  · obtain ⟨a, b, -, -, h, hs⟩ := Nat.sq_mul_squarefree_of_pos hn
    exact ⟨a, b, h, hs⟩
