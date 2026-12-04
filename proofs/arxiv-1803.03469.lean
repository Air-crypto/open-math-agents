import OMAStatements.S_arxiv_1803_03469
import Mathlib

namespace HU1

lemma tele (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (f (k+1) - f k) = f (n+1) - f 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; ring

end HU1

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_03469.main := by
  intro N q hmono hbd
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  set S := (Finset.Icc 1 (N - 1)).filter (fun k => 1 / Real.sqrt N < |q (k + 1) - q k|) with hS
  have hsq : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  have hnn : ∀ k ∈ Finset.Icc 1 (N-1), 0 ≤ q (k+1) - q k := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have := hmono k (k+1) (by omega) (by omega) (by omega)
    linarith
  have h1 : ∑ k ∈ S, (q (k+1) - q k) ≤ ∑ k ∈ Finset.Icc 1 (N-1), (q (k+1) - q k) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun k hk _ => hnn k hk)
  have h2 : ∑ k ∈ Finset.Icc 1 (N-1), (q (k+1) - q k) ≤ 1 := by
    rw [HU1.tele]
    have a := hbd N (by omega) le_rfl
    have b := hbd 1 le_rfl (by omega)
    have : N - 1 + 1 = N := by omega
    rw [this]; linarith [a.2, b.1]
  have h3 : (S.card : ℝ) * (1 / Real.sqrt N) < ∑ k ∈ S, (q (k+1) - q k) := by
    have : ∑ k ∈ S, (1 / Real.sqrt N) < ∑ k ∈ S, (q (k+1) - q k) := by
      apply Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hpos)
      intro k hk
      have hk' := (Finset.mem_filter.mp hk)
      have := hk'.2
      rwa [abs_of_nonneg (hnn k hk'.1)] at this
    simpa using this
  have h4 : (S.card : ℝ) ≤ Real.sqrt N := by
    have : (S.card : ℝ) * (1 / Real.sqrt N) < 1 := by linarith
    rw [mul_one_div, div_lt_one hsq] at this
    exact this.le
  exact Nat.le_floor h4
