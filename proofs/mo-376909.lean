import OMAStatements.S_mo_376909
import Mathlib

namespace OMA.H376909

open Filter

noncomputable def w (n : ℕ) : ℝ := (3 / 10) * (1 / 4 : ℝ) ^ (n + 1)

lemma w_sum : HasSum w (1 / 10) := by
  have h := (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left (3 / 10 * (1 / 4))
  have : (fun n : ℕ => 3 / 10 * (1 / 4) * (1 / 4 : ℝ) ^ n) = w := by
    funext n; simp only [w, pow_succ]; ring
  rw [this] at h
  have e : (3 / 10 * (1 / 4) * (1 - 1 / 4)⁻¹ : ℝ) = 1 / 10 := by norm_num
  rwa [e] at h

lemma sq_le (n : ℕ) : (n : ℝ) ^ 2 ≤ 2 * 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rcases Nat.lt_or_ge k 3 with h | h
    · interval_cases k <;> norm_num
    · have : (3 : ℝ) ≤ k := by exact_mod_cast h
      push_cast
      have e2 : (2:ℝ) ^ (k + 1) = 2 * 2 ^ k := by ring
      rw [e2]; nlinarith

theorem sol : ∃ (p : ℕ → ℝ) (μ m₂ : ℝ),
    (∀ n, 0 < p n) ∧ HasSum p 1 ∧
    HasSum (fun n : ℕ => (n : ℝ) * p n) μ ∧
    HasSum (fun n : ℕ => (n : ℝ)^2 * p n) m₂ ∧ m₂ - μ^2 < μ := by
  have wpos : ∀ n, 0 < w n := fun n => by unfold w; positivity
  have hs1 : Summable (fun n : ℕ => (n : ℝ) * w n) := by
    have := (summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1 / 4 : ℝ)) (by norm_num)).mul_left (3 / 10 * (1 / 4))
    refine this.congr (fun n => ?_)
    simp only [w, pow_succ, pow_one]; ring
  have hs2 : Summable (fun n : ℕ => (n : ℝ) ^ 2 * w n) := by
    have := (summable_pow_mul_geometric_of_norm_lt_one 2 (r := (1 / 4 : ℝ)) (by norm_num)).mul_left (3 / 10 * (1 / 4))
    refine this.congr (fun n => ?_)
    simp only [w, pow_succ]; ring
  set q : ℕ → ℝ := fun n => if n = 1 then 9 / 10 else 0 with hq
  have hq0 : ∀ n, 0 ≤ q n := fun n => by simp only [hq]; split_ifs <;> norm_num
  have hqs : ∀ f : ℕ → ℝ, HasSum (fun n => f n * q n) (f 1 * (9 / 10)) := by
    intro f
    have := hasSum_single (f := fun n => f n * q n) 1 (fun b h => by simp [hq, h])
    simpa [hq] using this
  have hT1 := hs1.hasSum
  have hT2 := hs2.hasSum
  refine ⟨fun n => q n + w n, 9 / 10 + ∑' n : ℕ, (n : ℝ) * w n,
    9 / 10 + ∑' n : ℕ, (n : ℝ) ^ 2 * w n, fun n => add_pos_of_nonneg_of_pos (hq0 n) (wpos n), ?_, ?_, ?_, ?_⟩
  · have := (hqs (fun _ => 1)).add w_sum
    simp only [one_mul] at this
    convert this using 1
    norm_num
  · have := (hqs (fun n => (n : ℝ))).add hT1
    convert this using 2
    · ring
    · norm_num
  · have := (hqs (fun n => (n : ℝ) ^ 2)).add hT2
    convert this using 2
    · ring
    · norm_num
  · have h0 : 0 ≤ ∑' n : ℕ, (n : ℝ) * w n :=
      tsum_nonneg (fun n => mul_nonneg (Nat.cast_nonneg n) (wpos n).le)
    have hb : ∑' n : ℕ, (n : ℝ) ^ 2 * w n ≤ 3 / 10 := by
      have hg := (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left (3 / 10 * (1 / 4) * 2)
      refine hasSum_le (fun n => ?_) hT2 hg |>.trans_eq (by norm_num)
      have h2 := sq_le n
      have : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
      simp only [w, pow_succ]
      nlinarith [pow_pos (show (0:ℝ) < 1/4 by norm_num) n, pow_pos (show (0:ℝ) < 2 by norm_num) n,
        pow_pos (show (0:ℝ) < 1/2 by norm_num) n, (by rw [show (1/4:ℝ) = (1/2)*(1/2) by norm_num, mul_pow] : (1/4:ℝ)^n = (1/2)^n * (1/2)^n)]
    nlinarith

end OMA.H376909

theorem OMA.solution : type_of% @OMA.S_mo_376909.main := OMA.H376909.sol
