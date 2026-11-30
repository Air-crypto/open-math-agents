import OMAReductions.R_oeis_a376338_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a376338_R1.H1 := by
  intro k hk ht
  obtain ⟨_, h⟩ := ht
  rw [Nat.totient_prime hk, Nat.cast_sub (by omega : 1 ≤ k)] at h
  have hn : k = 2 * (k + 1).totient + 3 := by
    have hh : (k : ℚ) = 2 * ((k + 1).totient : ℚ) + 3 := by linarith
    exact_mod_cast hh
  obtain ⟨j, hj⟩ := Nat.totient_even (by have := hk.two_le; omega : 2 < k + 1)
  let p := j + 1
  have hkp : k + 1 = 4 * p := by
    dsimp [p]
    omega
  have hp_pos : 0 < p := by simp [p]
  have hφ : (4 * p).totient = 2 * (p - 1) := by
    rw [← hkp, hj]
    simp [p, two_mul]
  have hp_odd : Odd p := by
    by_contra hnodd
    have hp_even : Even p := Nat.not_odd_iff_even.mp hnodd
    obtain ⟨t, ht⟩ := hp_even
    have hdiv : 8 ∣ 4 * p := ⟨t, by omega⟩
    have hφdiv := Nat.totient_dvd_of_dvd hdiv
    change (8 : ℕ).totient ∣ (4 * p).totient at hφdiv
    rw [show Nat.totient 8 = 4 by decide, hφ] at hφdiv
    obtain ⟨a, ha⟩ := hφdiv
    omega
  have hp_cop : Nat.Coprime 4 p := (hp_odd.coprime_two_left.pow_left 2)
  rw [Nat.totient_mul hp_cop, show Nat.totient 4 = 2 by decide] at hφ
  have hp_eq : p.totient = p - 1 := by omega
  have hp := (Nat.totient_eq_iff_prime hp_pos).mp hp_eq
  refine ⟨p, hp, ?_, by omega⟩
  obtain ⟨a, ha⟩ := hp_odd
  omega
