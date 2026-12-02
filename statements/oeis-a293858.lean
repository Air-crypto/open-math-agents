import Mathlib

/-!
# The descending prime search for the nearest Goldbach pair in A293858

Source: https://oeis.org/A293858
Formalization: Air-crypto with OpenAI Codex

For n = 2m, the list consists of the failed prime trials, in decreasing order,
before the successful prime p. The OEIS examples for 16 and 44 and its two
programs put p immediately after the last failure. This fixes the off-by-one
index in the prose. Distance from (p, n-p) to the diagonal is proportional
to m-p on the half-plane p ≤ m.
-/

namespace OMA.S_oeis_a293858

def Goldbach : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a + b = 2 * m

theorem main : Goldbach → ∀ m : ℕ, 2 ≤ m →
    ∃ (p : ℕ) (failed : List ℕ),
      p.Prime ∧ p ≤ m ∧ (2 * m - p).Prime ∧ failed.SortedGT ∧
      (∀ r : ℕ, r ∈ failed ↔ r.Prime ∧ p < r ∧ r < m) ∧
      (∀ r ∈ failed, ¬(2 * m - r).Prime) ∧
      (∀ r : ℕ, r.Prime → r ≤ m → (2 * m - r).Prime → m - p ≤ m - r) ∧
      (m.Prime → p = m ∧ failed = []) ∧
      failed.length = Nat.primeCounting (m - 1) - Nat.primeCounting (p + 1) := by
  sorry

end OMA.S_oeis_a293858
