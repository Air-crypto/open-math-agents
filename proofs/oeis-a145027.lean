import OMAStatements.S_oeis_a145027
import Mathlib

namespace AirCrypto145027
open OMA.S_oeis_a145027

private lemma differences
    (relation : ∀ k : ℕ, A000382 (k+8) = A000382 (k+7) + A000382 (k+6) + A000382 (k+5) - 2) :
    ∀ k : ℕ, (a (k+4) : ℤ) = A000382 (k+6) - A000382 (k+5)
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | k+3 => by
    change ((a (k+6) + a (k+5) + a (k+4) : ℕ) : ℤ) = A000382 (k+9) - A000382 (k+8)
    push_cast
    have prev := relation k
    have curr : A000382 (k+9) = A000382 (k+8) + A000382 (k+7) + A000382 (k+6) - 2 := relation (k+1)
    have d0 := differences relation k
    have d1 : (a (k+5) : ℤ) = A000382 (k+7) - A000382 (k+6) := differences relation (k+1)
    have d2 : (a (k+6) : ℤ) = A000382 (k+8) - A000382 (k+7) := differences relation (k+2)
    omega

theorem identityFromRecurrence : type_of% @OMA.S_oeis_a145027.main := by
  intro h n hn
  have relation (k : ℕ) : A000382 (k+8) = A000382 (k+7) + A000382 (k+6) + A000382 (k+5) - 2 := by
    simpa using h (k+8) (by omega)
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, n = k+4 := ⟨n-4,by omega⟩
  exact differences relation k

end AirCrypto145027

theorem OMA.solution : type_of% @OMA.S_oeis_a145027.main := AirCrypto145027.identityFromRecurrence
