import OMAStatements.S_mo_434018
import Mathlib

open ArithmeticFunction

namespace MO434018

lemma part1 (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (moebius n : ℤ) * ((N / n : ℕ) : ℤ) = 1 := by
  have e1 : ∀ n ∈ Finset.Icc 1 N, (moebius n : ℤ) * ((N / n : ℕ) : ℤ)
      = ∑ _k ∈ Finset.Icc 1 (N / n), (moebius n : ℤ) := by
    intro n _
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl e1]
  have key : ∑ n ∈ Finset.Icc 1 N, ∑ _k ∈ Finset.Icc 1 (N / n), (moebius n : ℤ)
      = ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ m.divisors, (moebius n : ℤ) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij' (fun x _ => ⟨x.1 * x.2, x.1⟩) (fun y _ => ⟨y.2, y.1 / y.2⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨n, k⟩ h
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h ⊢
      have hn : 0 < n := h.1.1
      have := (Nat.le_div_iff_mul_le hn).mp h.2.2
      refine ⟨⟨by nlinarith, by linarith [mul_comm n k]⟩, dvd_mul_right _ _, (Nat.mul_pos hn h.2.1).ne'⟩
    · rintro ⟨m, n⟩ h
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h ⊢
      have hm : 0 < m := h.1.1
      have hn : 0 < n := Nat.pos_of_dvd_of_pos h.2.1 hm
      refine ⟨⟨hn, (Nat.le_of_dvd hm h.2.1).trans h.1.2⟩,
        Nat.div_pos (Nat.le_of_dvd hm h.2.1) hn, ?_⟩
      apply Nat.div_le_div_right h.1.2
    · rintro ⟨n, k⟩ h
      simp only [Finset.mem_sigma, Finset.mem_Icc] at h
      simp [Nat.mul_div_cancel_left _ h.1.1]
    · rintro ⟨m, n⟩ h
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h
      simp [Nat.mul_div_cancel' h.2.1]
    · intro x _; rfl
  rw [key]
  have hd : ∀ m ∈ Finset.Icc 1 N, ∑ n ∈ m.divisors, (moebius n : ℤ) = if m = 1 then 1 else 0 := by
    intro m _
    have := congrArg (fun f : ArithmeticFunction ℤ => f m) moebius_mul_coe_zeta
    simp only [coe_mul_zeta_apply, one_apply] at this
    rw [this]
  rw [Finset.sum_congr rfl hd, Finset.sum_ite_eq']
  simp; omega

end MO434018

open MO434018 in
theorem OMA.solution : type_of% @OMA.S_mo_434018.main := by
  intro N hN
  refine ⟨part1 N hN, ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set f : ℕ → ℝ := fun n => (N : ℝ) / n - ((N / n : ℕ) : ℝ) with hf
  have hf0 : ∀ n ∈ Finset.Icc 1 N, 0 ≤ f n ∧ f n < 1 := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
    constructor
    · simp only [hf, sub_nonneg]; exact Nat.cast_div_le
    · simp only [hf]
      have h2 : N < (N / n + 1) * n := by
        have := Nat.lt_div_mul_add (a := N) hn1
        linarith [Nat.succ_mul (N / n) n]
      have h3 : (N : ℝ) < ((N / n : ℕ) + 1 : ℝ) * n := by exact_mod_cast h2
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hnR]; linarith
  have hf1 : f 1 = 0 := by simp [hf]
  have hsplit : (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) / (n : ℝ)
      = 1 + ∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) * f n := by
    have h1 : (∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) * (((N / n : ℕ) : ℤ) : ℝ)) = 1 := by
      exact_mod_cast part1 N hN
    rw [Finset.mul_sum, ← h1, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    have hnR : (n : ℝ) ≠ 0 := by
      have := (Finset.mem_Icc.mp hn).1; positivity
    simp only [hf, Int.cast_natCast]; field_simp; ring
  have hbound : |∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) * f n| ≤ (N : ℝ) - 1 := by
    calc |∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) * f n|
        ≤ ∑ n ∈ Finset.Icc 1 N, |((moebius n : ℤ) : ℝ) * f n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 N, (if n = 1 then 0 else 1 : ℝ) := by
          apply Finset.sum_le_sum
          intro n hn
          have hmu : |((moebius n : ℤ) : ℝ)| ≤ 1 := by
            have := abs_moebius_le_one (n := n)
            exact_mod_cast this
          rw [abs_mul]
          split_ifs with h
          · subst h; simp [hf1]
          · have := hf0 n hn
            rw [abs_of_nonneg this.1]
            nlinarith [abs_nonneg ((moebius n : ℤ) : ℝ)]
      _ = (N : ℝ) - 1 := by
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [Finset.filter_ne' (Finset.Icc 1 N) 1, Finset.card_erase_of_mem (by simp; omega)]
          simp; rw [Nat.cast_sub (by omega)]; simp
  have hN1 : |(N : ℝ) * ∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) / (n : ℝ)| ≤ N := by
    rw [hsplit]
    calc |1 + _| ≤ |(1 : ℝ)| + |∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) * f n| := abs_add_le _ _
      _ ≤ 1 + ((N : ℝ) - 1) := by rw [abs_one]; linarith
      _ = N := by ring
  rw [abs_mul, abs_of_pos hNpos] at hN1
  by_contra hc
  push Not at hc
  nlinarith
