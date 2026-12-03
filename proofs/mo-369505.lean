import OMAStatements.S_mo_369505
import Mathlib

open Polynomial OMA.S_mo_369505

theorem OMA.solution : type_of% @OMA.S_mo_369505.main := by
  classical
  let g : ℤ[X] → ℤ[X] := fun p =>
    if p.natDegree = 0 ∧ 0 ≤ p.coeff 0 then C ((2 : ℤ) ^ (p.coeff 0).toNat) else 0
  have hg : ∀ p : ℤ[X], p.natDegree = 0 ∧ 0 ≤ p.coeff 0 → g p = C ((2 : ℤ) ^ (p.coeff 0).toNat) :=
    fun p h => if_pos h
  refine ⟨g, ?_, ?_, ?_⟩
  · intro p _
    by_cases h : p.natDegree = 0 ∧ 0 ≤ p.coeff 0
    · rw [hg p h]
      right
      rw [leadingCoeff_C]; positivity
    · simp only [g, if_neg h]
      left; rfl
  · simp [g]
  · intro p hp
    have hdeg : p.natDegree = 0 → ∃ a : ℤ, p = C a ∧ 0 ≤ a := by
      intro h0
      refine ⟨p.coeff 0, eq_C_of_natDegree_eq_zero h0, ?_⟩
      rcases hp with hp | hp
      · simp [hp]
      · have : p.leadingCoeff = p.coeff 0 := by simp [leadingCoeff, h0]
        rw [← this]; exact hp.le
    by_cases h0 : p.natDegree = 0
    · obtain ⟨a, rfl, ha⟩ := hdeg h0
      have e : (C a + 1 : ℤ[X]) = C (a + 1) := by simp
      rw [e]
      have hC : ∀ a : ℤ, 0 ≤ a → g (C a) = C ((2:ℤ) ^ a.toNat) := by
        intro a ha
        rw [hg _ ⟨natDegree_C a, by simpa using ha⟩]
        simp [coeff_C_zero]
      have h1 := hC a ha
      have h2 := hC (a + 1) (by omega)
      rw [h1, h2]
      have : (a + 1).toNat = a.toNat + 1 := by omega
      rw [this, pow_succ]
      simp [map_mul, mul_comm]
    · have h1 : (p + 1).natDegree ≠ 0 := by
        have : p + 1 = p + C 1 := by simp
        rw [this, natDegree_add_C]; exact h0
      have e1 : g p = 0 := by simp only [g]; rw [if_neg (fun h => h0 h.1)]
      have e2 : g (p + 1) = 0 := by simp only [g]; rw [if_neg (fun h => h1 h.1)]
      rw [e1, e2]; simp
