import OMAReductions.R_oeis_a276835_R1
import Mathlib

open OMA.S_oeis_a276835

namespace OMA.TwinRatio

private lemma table_preserves {m n : ℕ} (hm : m ≤ n) : H n m = F m := by
  induction n with
  | zero =>
    have h : m = 0 := by omega
    subst m
    rfl
  | succ n ih =>
    by_cases h : m = n+1
    · subst m
      rfl
    · simp only [H, Function.update_of_ne h]
      exact ih (by omega)

private lemma term_one : F 1 = 1 := by
  simp [F, H, step]

/-- The finite table implements the recurrence using the final values at all
proper divisors. -/
theorem recurrence {n : ℕ} (hn : 0 < n) : F n = step n F := by
  cases n with
  | zero => omega
  | succ n =>
    have hF : F (n+1) = step (n+1) (H n) := by simp [F, H]
    rw [hF]
    unfold step
    have products {m : ℕ} (hm : m ≤ n+1) (k : ℕ) :
        (∏ i ∈ Finset.Icc 1 k, g (H n) m (i+1)) =
          ∏ i ∈ Finset.Icc 1 k, g F m (i+1) := by
      apply Finset.prod_congr rfl
      intro i hi
      have hi1 := (Finset.mem_Icc.mp hi).1
      unfold g
      split
      · rw [table_preserves]
        by_cases hz : m = 0
        · simp [hz]
        · have hh : m / (i+1) < m := Nat.div_lt_self (by omega) (by omega)
          omega
      · rfl
    rw [products (m := n+1-2) (by omega), products (m := n+1) (by omega)]

private lemma prime_factor_unit {p i : ℕ} (hp : p.Prime) (hi : 1 ≤ i) :
    g F p (i+1) = 1 := by
  unfold g
  split
  · rename_i hd
    have he : i+1 = p := (hp.eq_one_or_self_of_dvd (i+1) hd).resolve_left (by omega)
    rw [he, Nat.div_self hp.pos, term_one]
  · rfl

theorem twin_value {n : ℕ} (hn : 3 < n) (hp : n.Prime) (hq : (n-2).Prime) :
    F n = (n : ℚ) := by
  rw [recurrence (by omega)]
  unfold step
  rw [if_neg (by omega)]
  have h1 : ∏ i ∈ Finset.Icc 1 (n-2), g F (n-2) (i+1) = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    exact prime_factor_unit hq (Finset.mem_Icc.mp hi).1
  have h2 : ∏ i ∈ Finset.Icc 1 (n-1), g F n (i+1) = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    exact prime_factor_unit hp (Finset.mem_Icc.mp hi).1
  simp [h1,h2]

end OMA.TwinRatio

theorem OMA.solution : OMA.R_oeis_a276835_R1.H1 := by
  intro n hn hp hq
  exact OMA.TwinRatio.twin_value hn hp hq
