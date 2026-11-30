import OMAStatements.S_oeis_a348032

/-!
A323653 explicitly starts with 1. The divisor sum of 1 is 1,
so 1 passes both multiplicative-perfectness tests in A323653.
Its divisor 1 excludes it from A348032.
-/

open OMA.S_oeis_a348032

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a348032.main) := by
  intro containment
  have onePerfect : multiperfect 1 := ⟨Nat.zero_lt_succ 0, Nat.dvd_refl 1⟩
  have oneInSource : inA323653 1 := ⟨onePerfect, onePerfect⟩
  obtain ⟨_, noDivisor⟩ := containment 1 oneInSource
  exact noDivisor ⟨1, Nat.dvd_refl 1, rfl⟩
