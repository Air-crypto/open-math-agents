import OMAReductions.R_Erdos208_erdos_208_variants_log_bound_R2
import Mathlib

/-! Relate integer and real logarithmic gaps for any increasing natural sequence. -/

open Filter Asymptotics
open scoped Asymptotics

namespace SquarefreeGapBounds

theorem integer_gap_iff_real_gap (f : ℕ → ℕ) (hf : StrictMono f) :
    (∃ C N : ℕ, ∀ n ≥ N, f (n + 1) ≤ f n + C * Nat.log 2 (f n)) ↔
      (fun n : ℕ => (f (n + 1) - f n : ℝ)) =O[atTop] (fun n => Real.log (f n)) := by
  have hbase : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgap (n : ℕ) : 0 ≤ (f (n + 1) - f n : ℝ) := by
    exact sub_nonneg.mpr (by exact_mod_cast hf.monotone (Nat.le_succ n))
  have hlog (n : ℕ) (hn : 2 ≤ n) : 0 ≤ Real.log (f n) := by
    apply Real.log_nonneg
    exact_mod_cast (show 1 ≤ f n by have hfn : n ≤ f n := hf.id_le n; omega)
  constructor
  · rintro ⟨C, N, h⟩
    apply isBigO_iff.mpr
    refine ⟨(C : ℝ) / Real.log 2, ?_⟩
    filter_upwards [eventually_ge_atTop (max N 2)] with n hn
    simp only [Real.norm_eq_abs, abs_of_nonneg (hgap n), abs_of_nonneg (hlog n (by omega))]
    have hh : (f (n + 1) : ℝ) ≤ f n + (C : ℝ) * (Nat.log 2 (f n) : ℝ) := by
      exact_mod_cast h n (by omega)
    calc
      _ ≤ (C : ℝ) * (Nat.log 2 (f n) : ℝ) := by linarith
      _ ≤ (C : ℝ) * Real.logb 2 (f n) := by
        exact mul_le_mul_of_nonneg_left (Real.natLog_le_logb (f n) 2) (Nat.cast_nonneg C)
      _ = _ := by rw [Real.logb]; ring
  · intro h
    obtain ⟨c, hc, eventual⟩ := isBigO_iff'.mp h
    obtain ⟨N, hN⟩ := eventually_atTop.mp eventual
    refine ⟨⌈c * (2 * Real.log 2)⌉₊, max N 2, ?_⟩
    intro n hn
    have hf₂ : 2 ≤ f n := by have hfn : n ≤ f n := hf.id_le n; omega
    have hb : (1 : ℝ) ≤ (Nat.log 2 (f n) : ℝ) := by
      exact_mod_cast Nat.log_pos (by decide : 1 < 2) hf₂
    have hfloor := Nat.lt_floor_add_one (Real.logb ((2 : ℕ) : ℝ) ((f n : ℕ) : ℝ))
    rw [Real.natFloor_logb_natCast] at hfloor
    change Real.logb 2 (f n) < (Nat.log 2 (f n) : ℝ) + 1 at hfloor
    rw [Real.logb, div_lt_iff₀ hbase] at hfloor
    have hscale : Real.log (f n) ≤ (2 * Real.log 2) * (Nat.log 2 (f n) : ℝ) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hb) hbase.le]
    have bound := hN n (by omega)
    simp only [Real.norm_eq_abs, abs_of_nonneg (hgap n), abs_of_nonneg (hlog n (by omega))] at bound
    have hdiscrete : (f (n + 1) - f n : ℝ) ≤
        (⌈c * (2 * Real.log 2)⌉₊ : ℝ) * (Nat.log 2 (f n) : ℝ) := calc
      _ ≤ c * Real.log (f n) := bound
      _ ≤ c * ((2 * Real.log 2) * (Nat.log 2 (f n) : ℝ)) := mul_le_mul_of_nonneg_left hscale hc.le
      _ = _ * (Nat.log 2 (f n) : ℝ) := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)
    exact_mod_cast (show (f (n + 1) : ℝ) ≤ (f n : ℝ) +
        (⌈c * (2 * Real.log 2)⌉₊ : ℝ) * (Nat.log 2 (f n) : ℝ) by linarith)

end SquarefreeGapBounds

theorem OMA.solution : OMA.R_Erdos208_erdos_208_variants_log_bound_R2.H1 := by
  apply (SquarefreeGapBounds.integer_gap_iff_real_gap Erdos208.erdos208.s ?_).mp
  apply Nat.nth_strictMono
  exact Nat.infinite_setOfPred_prime.mono fun p hp => (Nat.prime_iff.mp hp).squarefree
