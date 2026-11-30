import OMAStatements.S_mo_481790
import Mathlib

namespace MO481790

open OMA.S_mo_481790
open scoped BigOperators Matrix

private theorem degree_pos {n : ℕ} (i : Fin n) : 0 < degree n i := by
  unfold degree
  split <;> norm_num

private theorem transition_nonneg {n : ℕ} (i j : Fin n) :
    0 ≤ transition n i j := by
  unfold transition
  split
  · exact inv_nonneg.mpr (degree_pos i).le
  · exact le_rfl

private theorem transition_le_one {n : ℕ} (i j : Fin n) :
    transition n i j ≤ 1 := by
  unfold transition degree
  repeat' split <;> norm_num

private theorem transition_le_half {n : ℕ} (i j : Fin n)
    (h₀ : i.val ≠ 0) (h₁ : i.val + 1 ≠ n) :
    transition n i j ≤ 1/2 := by
  unfold transition degree
  simp only [h₀, h₁, or_self, if_false]
  split <;> norm_num

private theorem row_formula {n : ℕ} (_hn : 2 ≤ n) (i : Fin n) (f : Fin n → ℝ) :
    (∑ j, transition n i j * f j) =
      (if h : i.val + 1 < n then f ⟨i.val + 1, h⟩ else 0) / degree n i +
      (if i.val = 0 then 0 else f ⟨i.val - 1, by omega⟩) / degree n i := by
  classical
  simp only [transition, ite_mul, zero_mul, div_eq_mul_inv]
  have hs (j : Fin n) : ¬ (i.val + 1 = j.val ∧ j.val + 1 = i.val) := by omega
  have he (j : Fin n) :
      (if i.val + 1 = j.val ∨ j.val + 1 = i.val then (degree n i)⁻¹ * f j else 0) =
      (if i.val + 1 = j.val then (degree n i)⁻¹ * f j else 0) +
      (if j.val + 1 = i.val then (degree n i)⁻¹ * f j else 0) := by
    split_ifs <;> first | rfl | simp_all
  simp_rw [he, Finset.sum_add_distrib]
  congr 1
  · split
    next h =>
      let j : Fin n := ⟨i.val + 1, h⟩
      rw [Finset.sum_eq_single j]
      · simp [j, mul_comm]
      · intro b _ hb
        have : ¬ i.val + 1 = b.val := by
          intro ee
          exact hb (Fin.ext ee.symm)
        simp [this]
      · simp
    next h =>
      have (j : Fin n) : ¬ i.val + 1 = j.val := by omega
      simp [this]
  · split
    next h =>
      have (j : Fin n) : ¬ j.val + 1 = i.val := by omega
      simp [this]
    next h =>
      let j : Fin n := ⟨i.val - 1, by omega⟩
      rw [Finset.sum_eq_single j]
      · have hj : j.val + 1 = i.val := by dsimp [j]; omega
        simp [hj, j, mul_comm]
      · intro b _ hb
        have : ¬ b.val + 1 = i.val := by
          intro ee
          apply hb
          apply Fin.ext
          change b.val = i.val - 1
          omega
        simp [this]
      · simp

private theorem row_sum {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    ∑ j, transition n i j = 1 := by
  simpa only [mul_one] using
    (row_formula hn i (fun _ => 1)).trans (by
      unfold degree
      split_ifs <;> norm_num <;> omega)

private theorem transition_sq_bound {n : ℕ} (hn : 21 ≤ n) (i j : Fin n) :
    (transition n ^ 2) i j ≤ 3/4 := by
  rw [pow_two, Matrix.mul_apply, row_formula (by omega)]
  by_cases h₀ : i.val = 0
  · have hs : i.val + 1 < n := by omega
    simp only [dif_pos hs, if_pos h₀, zero_div, add_zero, degree]
    rw [if_pos (Or.inl h₀), div_one]
    exact (transition_le_half ⟨i.val + 1, hs⟩ j (by simp) (by dsimp; omega)).trans (by norm_num)
  by_cases h₁ : i.val + 1 = n
  · have hs : ¬ i.val + 1 < n := by omega
    simp only [dif_neg hs, if_neg h₀, zero_div, zero_add, degree]
    rw [if_pos (Or.inr h₁), div_one]
    exact (transition_le_half ⟨i.val - 1, by omega⟩ j (by dsimp; omega)
      (by dsimp; omega)).trans (by norm_num)
  have hs : i.val + 1 < n := by omega
  simp only [dif_pos hs, degree, h₁, or_false, h₀, if_false]
  by_cases hprev : i.val = 1
  · have hu := transition_le_half ⟨i.val + 1, hs⟩ j (by dsimp; omega) (by dsimp; omega)
    have hl := transition_le_one ⟨i.val - 1, by omega⟩ j
    linarith
  · have hu := transition_le_one ⟨i.val + 1, hs⟩ j
    have hl := transition_le_half ⟨i.val - 1, by omega⟩ j (by dsimp; omega) (by dsimp; omega)
    linarith

private theorem stationary_nonneg {n : ℕ} (i : Fin n) : 0 ≤ stationary n i := by
  unfold stationary
  positivity [degree_pos i]

private theorem detailed_balance {n : ℕ} (i j : Fin n) :
    stationary n i * transition n i j = stationary n j * transition n j i := by
  unfold stationary transition
  by_cases h : i.val + 1 = j.val ∨ j.val + 1 = i.val
  · rw [if_pos h, if_pos (or_comm.mp h), div_mul_eq_mul_div, div_mul_eq_mul_div]
    simp [(degree_pos i).ne', (degree_pos j).ne']
  · rw [if_neg h, if_neg (fun hh => h (or_comm.mp hh)), mul_zero, mul_zero]

private theorem stationary_invariant {n : ℕ} (hn : 2 ≤ n) :
    stationary n ᵥ* transition n = stationary n := by
  funext j
  simp only [Matrix.vecMul, dotProduct]
  simp_rw [detailed_balance, ← Finset.mul_sum, row_sum hn, mul_one]

private theorem parity_step {n : ℕ} (hn : 2 ≤ n) :
    transition n *ᵥ (fun i : Fin n => (-1 : ℝ)^i.val) =
      -(fun i : Fin n => (-1 : ℝ)^i.val) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.neg_apply]
  rw [row_formula hn]
  have hs (h : i.val + 1 < n) : (-1 : ℝ)^(⟨i.val + 1, h⟩ : Fin n).val =
      -(-1 : ℝ)^i.val := by
    dsimp
    rw [pow_succ, mul_neg_one]
  have hp (h : i.val ≠ 0) : (-1 : ℝ)^(i.val-1) = -(-1 : ℝ)^i.val := by
    have he : i.val - 1 + 1 = i.val := by omega
    conv_rhs => rw [← he, pow_succ, mul_neg_one, neg_neg]
  unfold degree
  split_ifs with h₁ hdeg h₀ hdeg h₀ h₀ <;> try omega
  all_goals
    try simp only [pow_succ, mul_neg_one, hp (by assumption)]
    ring

private theorem parity_pow {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    (transition n ^ t) *ᵥ (fun i : Fin n => (-1 : ℝ)^i.val) =
      (-1 : ℝ)^t • (fun i : Fin n => (-1 : ℝ)^i.val) := by
  induction t with
  | zero => simp
  | succ t iht =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, iht, Matrix.mulVec_smul, parity_step hn]
    funext i
    simp [pow_succ]

private theorem stationary_parity_zero {n : ℕ} (hn : 2 ≤ n) :
    stationary n ⬝ᵥ (fun i : Fin n => (-1 : ℝ)^i.val) = 0 := by
  have hh := Matrix.dotProduct_mulVec (stationary n) (transition n)
      (fun i : Fin n => (-1 : ℝ)^i.val)
  rw [stationary_invariant hn, parity_step hn, dotProduct_neg] at hh
  linarith

private theorem total_variation_bound {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    1 ≤ ∑ j : Fin n, |((transition n)^t) ⟨0, by omega⟩ j - stationary n j| := by
  let i : Fin n := ⟨0, by omega⟩
  let v : Fin n → ℝ := fun j => (-1 : ℝ)^j.val
  have hv (j : Fin n) : |v j| = 1 := by simp [v, abs_pow]
  have hh :
      (∑ j, (((transition n)^t) i j - stationary n j) * v j) = (-1 : ℝ)^t := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    change ((transition n ^ t) *ᵥ v) i - stationary n ⬝ᵥ v = _
    rw [parity_pow hn t, stationary_parity_zero hn]
    simp [i]
  calc
    1 = |∑ j, (((transition n)^t) i j - stationary n j) * v j| := by
      rw [hh, abs_pow]
      norm_num
    _ ≤ ∑ j, |(((transition n)^t) i j - stationary n j) * v j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = _ := by simp_rw [abs_mul, hv, mul_one]; rfl

private theorem euclidean_bound {n : ℕ} (hn : 21 ≤ n) (μ : Fin n → ℝ)
    (hμ : probVec μ) :
    ∑ j, ((μ ᵥ* (transition n)^2) j - stationary n j)^2 < (9 / 10 : ℝ)^2 := by
  let Q := transition n ^ 2
  let p := μ ᵥ* Q
  have hq (i j : Fin n) : 0 ≤ Q i j := by
    dsimp [Q]
    rw [pow_two, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (transition_nonneg i k) (transition_nonneg k j)
  have hp (j : Fin n) : 0 ≤ p j := by
    change 0 ≤ ∑ i, μ i * Q i j
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hμ.1 i) (hq i j)
  have hpmax (j : Fin n) : p j ≤ 3/4 := by
    change (∑ i, μ i * Q i j) ≤ _
    calc
     (∑ i, μ i * Q i j) ≤ ∑ i, μ i * (3/4) :=
       Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (transition_sq_bound hn i j) (hμ.1 i)
     _ = _ := by rw [← Finset.sum_mul, hμ.2, one_mul]
  have hqsum (i : Fin n) : ∑ j, Q i j = 1 := by
    dsimp [Q]
    simp_rw [pow_two, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, row_sum (by omega : 2 ≤ n), mul_one]
    exact row_sum (by omega) i
  have hpsum : ∑ j, p j = 1 := by
    simp only [p, Matrix.vecMul, dotProduct]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hqsum, mul_one]
    exact hμ.2
  have hns : 20 ≤ n - 1 := by omega
  have hnr : (20 : ℝ) ≤ (n - 1 : ℕ) := by exact_mod_cast hns
  have hsmax (j : Fin n) : stationary n j ≤ 1 / (n - 1 : ℕ) := by
    unfold stationary degree
    split <;> apply (div_le_iff₀ (by positivity)).2 <;>
      field_simp <;> nlinarith
  have hns' : (n : ℝ) = (n - 1 : ℕ) + 1 := by
    exact_mod_cast (show n = (n - 1) + 1 by omega)
  calc
    ∑ j, (p j - stationary n j)^2 ≤
        ∑ j, ((3/4) * p j + (1 / (n - 1 : ℕ))^2) := by
      apply Finset.sum_le_sum
      intro j _
      nlinarith [mul_nonneg (hp j) (stationary_nonneg j),
        mul_nonneg (hp j) (sub_nonneg.mpr (hpmax j)),
        mul_nonneg (add_nonneg (stationary_nonneg j) (show 0 ≤ (1 : ℝ) / (n - 1 : ℕ) by positivity))
          (sub_nonneg.mpr (hsmax j))]
    _ = 3/4 + (n : ℝ) * (1 / (n - 1 : ℕ))^2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hpsum]
      simp
    _ < (9/10 : ℝ)^2 := by
      rw [hns']
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr hnr) (show 0 ≤ ((n - 1 : ℕ) : ℝ) by positivity)]

theorem main :
    (∀ (n : ℕ) (hn : 2 ≤ n) (t : ℕ),
      1 ≤ ∑ j, |((transition n)^t) ⟨0, by omega⟩ j - stationary n j|) ∧
    ∀ (n : ℕ), 21 ≤ n → ∀ μ : Fin n → ℝ, probVec μ →
      ∑ j, ((μ ᵥ* (transition n)^2) j - stationary n j)^2 < (9 / 10 : ℝ)^2 := by
  exact ⟨fun _ => total_variation_bound, fun _ => euclidean_bound⟩

end MO481790

theorem OMA.solution : type_of% @OMA.S_mo_481790.main := MO481790.main
