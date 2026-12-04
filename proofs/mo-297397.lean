import OMAStatements.S_mo_297397
import Mathlib

open ArithmeticFunction

theorem OMA.solution : type_of% @OMA.S_mo_297397.main := by
  intro N hN
  unfold OMA.S_mo_297397.M
  have key : ∑ n ∈ Finset.Ioc 0 N, ∑ k ∈ Finset.Ioc 0 (N / n), (moebius k : ℤ)
      = ∑ m ∈ Finset.Ioc 0 N, ∑ k ∈ m.divisors, (moebius k : ℤ) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij' (fun x _ => ⟨x.1 * x.2, x.2⟩) (fun y _ => ⟨y.1 / y.2, y.2⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨n, k⟩ h
      simp only [Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisors] at h ⊢
      refine ⟨⟨Nat.mul_pos h.1.1 h.2.1, ?_⟩, dvd_mul_left _ _, (Nat.mul_pos h.1.1 h.2.1).ne'⟩
      have := (Nat.le_div_iff_mul_le h.1.1).mp h.2.2
      linarith [mul_comm n k]
    · rintro ⟨m, k⟩ h
      simp only [Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisors] at h ⊢
      have hk : 0 < k := Nat.pos_of_dvd_of_pos h.2.1 h.1.1
      refine ⟨⟨Nat.div_pos (Nat.le_of_dvd h.1.1 h.2.1) hk, (Nat.div_le_self _ _).trans h.1.2⟩, hk, ?_⟩
      rw [Nat.le_div_iff_mul_le (Nat.div_pos (Nat.le_of_dvd h.1.1 h.2.1) hk), mul_comm,
        Nat.div_mul_cancel h.2.1]
      exact h.1.2
    · rintro ⟨n, k⟩ h
      simp only [Finset.mem_sigma, Finset.mem_Ioc] at h
      simp [Nat.mul_div_cancel _ h.2.1]
    · rintro ⟨m, k⟩ h
      simp only [Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisors] at h
      simp [Nat.div_mul_cancel h.2.1]
    · intro x _; rfl
  rw [key]
  have hd : ∀ m ∈ Finset.Ioc 0 N, ∑ k ∈ m.divisors, (moebius k : ℤ) = if m = 1 then 1 else 0 := by
    intro m hm
    have := congrArg (fun f : ArithmeticFunction ℤ => f m) moebius_mul_coe_zeta
    simp only [coe_mul_zeta_apply, one_apply] at this
    rw [this]
  rw [Finset.sum_congr rfl hd, Finset.sum_ite_eq']
  simp; omega
