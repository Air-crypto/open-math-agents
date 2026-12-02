import OMAStatements.S_mo_301754
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_301754.main := by
  intro a g f w ha
  by_cases h : 0 ≤ f + g
  · rw [if_pos h]
    constructor
    · intro e
      have : 0 ≤ g + w := by
        by_contra hn
        push Not at hn
        rw [max_eq_left hn.le] at e
        nlinarith
      rw [max_eq_right this] at e
      field_simp
      nlinarith
    · intro e
      have h1 : 0 < 1 + a := by linarith
      have e' : w * (1 + a) = f - a * g := by rw [e]; field_simp
      have : 0 ≤ g + w := by
        have : (g + w) * (1 + a) = f + g := by nlinarith
        by_contra hn; push Not at hn; nlinarith
      rw [max_eq_right this]; nlinarith
  · rw [if_neg h]
    push Not at h
    constructor
    · intro e
      have : g + w ≤ 0 := by
        by_contra hn
        push Not at hn
        rw [max_eq_right hn.le] at e
        nlinarith
      rw [max_eq_left this] at e
      linarith
    · intro e
      subst e
      have : g + w ≤ 0 := by linarith
      rw [max_eq_left this]; ring
