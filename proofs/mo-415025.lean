import OMAStatements.S_mo_415025
import Mathlib

namespace OMA.T415025
open Filter Topology

lemma fact_tendsto (p : ℕ) [Fact p.Prime] :
    Tendsto (fun N : ℕ => ((N.factorial : ℕ) : ℚ_[p])) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp)
  refine ⟨p ^ k, fun N hN => ?_⟩
  rw [dist_zero_right]
  have hd : (p : ℤ) ^ k ∣ ((N.factorial : ℕ) : ℤ) := by
    exact_mod_cast Nat.dvd_factorial (pow_pos (Fact.out : p.Prime).pos k) hN
  have := (Padic.norm_int_le_pow_iff_dvd ((N.factorial : ℕ) : ℤ) k).2 hd
  have e : ((((N.factorial : ℕ) : ℤ)) : ℚ_[p]) = ((N.factorial : ℕ) : ℚ_[p]) := by simp
  rw [e] at this
  calc ‖((N.factorial : ℕ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := this
    _ = ((p : ℝ)⁻¹) ^ k := by rw [zpow_neg, zpow_natCast, inv_pow]
    _ < ε := hk

end OMA.T415025

theorem OMA.solution : type_of% @OMA.S_mo_415025.main := by
  intro p _
  have hf := OMA.T415025.fact_tendsto p
  have s1 : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((n * n.factorial : ℕ) : ℚ_[p]) = (N.factorial : ℚ_[p]) - 1 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Nat.factorial_succ]
      push_cast; ring
  have s2 : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((n.factorial * (n ^ 2 + 1) : ℕ) : ℚ_[p])
      = (N.factorial : ℚ_[p]) * N - N.factorial + 1 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Nat.factorial_succ]
      push_cast; ring
  refine ⟨?_, ?_⟩
  · simp_rw [s1]
    simpa using hf.sub_const 1
  · simp_rw [s2]
    have h2 : Filter.Tendsto (fun N : ℕ => (N.factorial : ℚ_[p]) * N) Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h0 := (tendsto_zero_iff_norm_tendsto_zero.1 hf)
      refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) h0
      rw [norm_mul]
      have : ‖((N : ℤ) : ℚ_[p])‖ ≤ 1 := Padic.norm_int_le_one _
      simp only [Int.cast_natCast] at this
      exact mul_le_of_le_one_right (norm_nonneg _) this
    simpa using (h2.sub hf).add_const 1
