import OMAStatements.S_arxiv_1909_00459
import Mathlib

open OMA.S_arxiv_1909_00459

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1909_00459.main) := by
  intro h
  have h1 := h 10 (by norm_num) (Real.exp 1) (Real.exp 1) (Real.exp_pos 1).le (Real.exp_pos 1).le
  have e1 : Real.exp 1 + Real.exp 1 = 2 * Real.exp 1 := by ring
  have hl2a := Real.log_two_gt_d9
  have hl2b := Real.log_two_lt_d9
  have hpos : (1:ℝ) ≤ 2 * Real.exp 1 := by
    have := Real.add_one_le_exp (1:ℝ); linarith
  have hlog : Real.log (2 * Real.exp 1) = Real.log 2 + 1 := by
    rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
  have hp1 : Real.posLog (2 * Real.exp 1) = Real.log 2 + 1 := by
    rw [Real.posLog_eq_log (by rw [abs_of_pos (by linarith)]; exact hpos), hlog]
  have hp2 : Real.posLog (Real.exp 1) = 1 := by
    rw [Real.posLog_eq_log (by have := Real.add_one_le_exp (1:ℝ); rw [abs_of_pos (by linarith)]; linarith), Real.log_exp]
  unfold f at h1
  rw [e1, hp1, hp2] at h1
  simp only [Real.one_rpow] at h1
  have r1 : (Real.log 2 + 1) ^ (10:ℝ) = (Real.log 2 + 1) ^ (10:ℕ) := by
    exact_mod_cast Real.rpow_natCast _ 10
  have r2 : Real.log 2 ^ (10:ℝ) = Real.log 2 ^ (10:ℕ) := by
    exact_mod_cast Real.rpow_natCast _ 10
  rw [r1, r2] at h1
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  set a := Real.log 2
  have ha0 : 0 < a := by linarith
  have b1 : (1.69:ℝ) ^ 10 ≤ (a + 1) ^ 10 := pow_le_pow_left₀ (by norm_num) (by linarith) 10
  have b2 : a ^ 10 ≤ 1 := pow_le_one₀ ha0.le (by linarith)
  nlinarith
