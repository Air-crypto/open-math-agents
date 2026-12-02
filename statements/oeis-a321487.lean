import Mathlib

/-!
# Semiprime frequencies in A121707 and A267999

Source: https://oeis.org/A321487

The entry says that most terms of A121707 and A267999 are semiprimes
and cites the inclusion of A267999 in A121707 as a conjecture.
We express “most” as strict majority in all sufficiently large prefixes.
The disproof proves that both relative frequencies actually converge to zero,
so it also addresses the interpretation of “most” as relative density one.
The bound X counts sequence values strictly less than X.
-/

namespace OMA.S_oeis_a321487

open Finset Filter
open scoped Topology

/-- The membership predicate for OEIS A121707. -/
def A (n : ℕ) : Prop :=
  1 < n ∧ n ^ 3 ∣ ∑ k ∈ Ico 1 n, k ^ n

/-- The membership predicate for OEIS A267999. -/
def B (n : ℕ) : Prop :=
  1 < n ∧ n.Coprime (2 ^ n - 2)

/-- Number of members of a numerical sequence strictly below X. -/
noncomputable def prefixCount (P : ℕ → Prop) (X : ℕ) : ℕ := by
  classical
  exact ((range X).filter P).card

noncomputable def semiprimeFrequency (P : ℕ → Prop) (X : ℕ) : ℝ :=
  (prefixCount (fun n => P n ∧ n.IsSemiprime) X : ℝ) /
    (prefixCount P X : ℝ)

def MostAreSemiprimes : Prop :=
  (∀ᶠ X : ℕ in atTop, (1/2:ℝ) < semiprimeFrequency A X) ∧
  (∀ᶠ X : ℕ in atTop, (1/2:ℝ) < semiprimeFrequency B X)

theorem main : (∀ n, B n → A n) ∧ MostAreSemiprimes := by
  sorry

end OMA.S_oeis_a321487
