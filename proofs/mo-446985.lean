import OMAStatements.S_mo_446985
import Mathlib

open OMA.S_mo_446985

namespace HS446

lemma run_add (ord c : List ℕ) (P : ℕ) (h : run ord c P = some c) (n : ℕ) :
    run ord c (P + n) = run ord c n := by
  induction n with
  | zero => simpa [run] using h
  | succ n ih => simp [run, ← add_assoc, ih]

lemma pmm (ord c : List ℕ) (P : ℕ) (hP : 0 < P) (h : run ord c P = some c)
    (h2 : ∀ t < P, (run ord c t).isSome) : IsPMM ord c := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < P
    · exact h2 t ht
    · obtain ⟨n, rfl⟩ : ∃ n, t = P + n := ⟨t - P, by omega⟩
      rw [run_add ord c P h n]
      exact ih n (by omega)

end HS446

theorem OMA.solution : type_of% @OMA.S_mo_446985.main := by
  intro M hM
  simp only [Finset.mem_insert, Finset.mem_singleton] at hM
  rcases hM with rfl | rfl | rfl | rfl
  · refine ⟨[1,2], [0,2], by decide, by decide, HS446.pmm _ _ 2 (by norm_num) (by decide) ?_⟩
    intro t ht; interval_cases t <;> decide
  · refine ⟨[1,2,3,4], [0,0,1,4], by decide, by decide, HS446.pmm _ _ 6 (by norm_num) (by decide) ?_⟩
    intro t ht; interval_cases t <;> decide
  · refine ⟨[1,2,3,4,5,6], [0,0,0,2,2,6], by decide, by decide, HS446.pmm _ _ 14 (by norm_num) (by decide) ?_⟩
    intro t ht; interval_cases t <;> decide
  · refine ⟨[1,2,5,6,3,7,8,4], [0,0,0,2,0,3,8,3], by decide, by decide, HS446.pmm _ _ 22 (by norm_num) (by decide) ?_⟩
    intro t ht; interval_cases t <;> decide
