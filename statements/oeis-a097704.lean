import Mathlib

/-!
# A quantitative interpretation of “most” in A097704

Source: https://oeis.org/A097704

The entry does not specify a density threshold. Here we prove a strict-majority
interpretation and also give a positive lower-density bound for the exceptions.
In particular, the conclusion is incompatible with relative density one.

The membership test is the factor-product test from the entry's PARI code.
The index cutoff K means the integer parameter k is less than K.
-/

namespace OMA.S_oeis_a097704

open Finset
open scoped BigOperators

def eligible (m : ℕ) : Prop := m.Coprime 6 ∧ ¬ Squarefree m

noncomputable def numeratorGood (m : ℕ) : Prop :=
  ¬ Squarefree (m.gcd (bernoulli (2*m)).num.natAbs)

/-- Product formula for the sum of unitary divisors, as in the OEIS PARI code. -/
def unitarySigma (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, (1 + p^(n.factorization p))

/-- OEIS A097704 membership, using the explicit factor-product test in the entry. -/
def inA097704 (k : ℕ) : Prop :=
  k % 3 ≠ 1 ∧
    ArithmeticFunction.sigma 1 (216*k+108) ≠ 2 * unitarySigma (216*k+108)

noncomputable def sourceBelow (good : Bool) (K : ℕ) : Finset ℕ := by
  classical
  exact (range K).filter (fun k =>
    inA097704 k ∧ if good then numeratorGood (2*k+1) else ¬ numeratorGood (2*k+1))

theorem main :
    (∀ K : ℕ, 50000000 ≤ K → (sourceBelow false K).card < (sourceBelow true K).card) ∧
    (∀ K : ℕ, 605000 ≤ K → K ≤ 5000 * (sourceBelow false K).card) := by
  sorry

end OMA.S_oeis_a097704
