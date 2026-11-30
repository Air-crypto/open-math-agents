import OMAStatements.S_oeis_a076635
import Mathlib

/-!
The recurrence leaves [-1,1] invariant, even when some iterates are
nonpositive. Thus the conjectured logarithmic expression tends to
negative infinity for every positive input n, in particular for n=2
at the current offset of the OEIS entry.
-/

open Filter OMA.S_oeis_a076635
open scoped Topology

private theorem bounded_trace (n : ℕ) (hn : 0 < n) (k : ℕ) : |b n k| ≤ 1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | _ | k
    · norm_num [b]
    · have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
      rw [show b n 1 = 1/(n:ℝ) by rw [b], abs_of_nonneg (by positivity)]
      exact (div_le_one₀ (by positivity)).2 hnR
    · norm_num [b]
    · have h₁ := ih (k+1) (by omega)
      have h₂ := ih (k+2) (by omega)
      have hsq : b n (k+1)^2 ≤ 1 := by
        have H := sq_le_sq.mpr (show |b n (k+1)| ≤ |(1:ℝ)| by simpa using h₁)
        simpa using H
      rw [b] <;> try omega
      change abs (abs (b n (k+2)) - b n (k+1)^2) ≤ 1
      exact abs_le.2 ⟨by linarith [abs_nonneg (b n (k+2))],
        by linarith [sq_nonneg (b n (k+1))]⟩

/-- The displayed growth expression diverges to negative infinity at every
positive seed denominator. -/
theorem logarithmic_divergence (n : ℕ) (hn : 0 < n) :
    Tendsto (fun k : ℕ => (b n k - k) / Real.log k) atTop atBot := by
  apply tendsto_atBot.2
  intro M
  have ht : Tendsto (fun k : ℕ => (k:ℝ)^(1/2:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (-4*M),eventually_ge_atTop (2:ℕ)] with k hM hk
  have hkR : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0:ℝ) < k := by linarith
  have hlog : 0 < Real.log k := Real.log_pos (by linarith)
  have hbound := (abs_le.mp (bounded_trace n hn k)).2
  have ht' := Real.log_le_rpow_div hkpos.le (by norm_num : (0:ℝ) < 1/2)
  have hmul := mul_le_mul_of_nonneg_left ht' (Real.rpow_nonneg hkpos.le (1/2:ℝ))
  rw [← mul_div_assoc, ← Real.rpow_add hkpos,
    show (1/2 : ℝ)+1/2=1 by norm_num, Real.rpow_one] at hmul
  have hval : (b n k - k) / Real.log k ≤ -((k:ℝ)^(1/2:ℝ))/4 := by
    apply (div_le_iff₀ hlog).2
    nlinarith
  exact hval.trans (by linarith)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a076635.main) := by
  intro h
  obtain ⟨_,L,hL⟩ := h 2 (by decide)
  exact not_tendsto_nhds_of_tendsto_atBot (logarithmic_divergence 2 (by decide)) L hL
