import Mathlib

/-!
# The coefficient criterion for the reduced Collatz map in A353063

Source: https://oeis.org/A353063
Formalization: Air-crypto with OpenAI Codex

Row m+1 has two halves of width 2^m. The entry uses precisely these halves
in its displayed partial fractions, its rows and its MATLAB program. Thus the
two columns for residue k are k and 2^m+k. The printed expression 2^n-1 in
the threshold comment has to denote the half-width for these to be columns
in the same row.

For each k, substitute z = x^(2^m) in the residue-class part of the
difference generating function for consecutive iterates. After scaling
by four, its three summands have coefficients 1, (-1)^t A, and
2(-1)^t(t+1)B. This defines the pair (A,B) without presupposing that
the pair exists, is unique, or recovers the iterate.
-/

namespace OMA.S_oeis_a353063

def step (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3*x+1)/2

def delta (m k t : ℕ) : ℤ :=
  let x := k+t*2^m
  (step^[m+1]) x - ((step^[m]) x : ℤ)

/-- Coefficients of a single residue class in the difference series.
The h-th coefficients of (1+z)^(-1) and (1+z)^(-2) are
(-1)^h and (-1)^h(h+1), respectively. -/
def ResidueCoefficients (m k : ℕ) (A B : ℤ) : Prop :=
  ∀ t : ℕ, 4 * delta m k t = 1 + (-1:ℤ)^t * (A + 2*(t+1 : ℕ)*B)

/-- For every input, an eventual row has two valid coefficients giving a value at most 2. -/
def Threshold : Prop :=
  ∀ k : ℕ, 0 < k → ∃ m : ℕ, k<2^m ∧ ∃ A B : ℤ, ResidueCoefficients m k A B ∧
    |B| - (|A|+1)/2 ≤ 2

def ReachesOne : Prop := ∀ k : ℕ, 0 < k → ∃ m : ℕ, (step^[m]) k = 1

theorem main :
    (∀ m k : ℕ, 0 < k → k ≤ 2^m →
      ∃! ab : ℤ × ℤ, ResidueCoefficients m k ab.1 ab.2) ∧
    (∀ m k : ℕ, 0 < k → k < 2^m → ∀ A B : ℤ, ResidueCoefficients m k A B →
      |B| - (|A|+1)/2 = ((step^[m]) k : ℤ)) ∧
    (∀ m : ℕ, ResidueCoefficients m (2^m) 1 1) ∧
    (Threshold ↔ ReachesOne) := by
  sorry

end OMA.S_oeis_a353063
