import OMAStatements.S_oeis_a224217
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a224217.main := by
  intro b hp
  have large : 3 < b^2 + 4*b + 9 := by omega
  have evenResidue : b % 2 ≠ 1 := by
    intro h
    obtain ⟨k,hk⟩ : ∃ k : ℕ, b = 2*k+1 := ⟨b/2, by omega⟩
    have div : 2 ∣ b^2 + 4*b + 9 := ⟨2*k^2+6*k+7, by rw [hk]; ring⟩
    rcases hp.eq_one_or_self_of_dvd 2 div with h|h <;> omega
  have modThree : b % 3 = 1 := by
    by_contra h
    have div : 3 ∣ b^2 + 4*b + 9 := by
      rcases (show b%3=0 ∨ b%3=2 by omega) with r|r
      · obtain ⟨k,hk⟩ : ∃ k : ℕ, b = 3*k := ⟨b/3, by omega⟩
        exact ⟨3*k^2+4*k+3, by rw [hk]; ring⟩
      · obtain ⟨k,hk⟩ : ∃ k : ℕ, b = 3*k+2 := ⟨b/3, by omega⟩
        exact ⟨3*k^2+8*k+7, by rw [hk]; ring⟩
    rcases hp.eq_one_or_self_of_dvd 3 div with h|h <;> omega
  omega
