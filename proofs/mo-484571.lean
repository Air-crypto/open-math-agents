import OMAStatements.S_mo_484571
import Mathlib

namespace HU14

lemma lift (q : ℕ) (h : ∀ m : ℕ, m < q → m ^ 2 * m ^ 420 % q = m ^ 2 % q) (hq : 0 < q) (n : ℕ) :
    n ^ 2 * n ^ 420 % q = n ^ 2 % q := by
  have hm : n % q ≡ n [MOD q] := Nat.mod_modEq n q
  have h1 : (n % q) ^ 2 * (n % q) ^ 420 ≡ n ^ 2 * n ^ 420 [MOD q] := (hm.pow 2).mul (hm.pow 420)
  have h2 : (n % q) ^ 2 * (n % q) ^ 420 ≡ (n % q) ^ 2 [MOD q] := h (n % q) (Nat.mod_lt _ hq)
  have h3 : (n % q) ^ 2 ≡ n ^ 2 [MOD q] := hm.pow 2
  exact (h1.symm.trans (h2.trans h3))

lemma per (n : ℕ) : n ^ 2 * n ^ 420 ≡ n ^ 2 [MOD 4900] := by
  have h4 : n ^ 2 * n ^ 420 ≡ n ^ 2 [MOD 4] := lift 4 (by decide) (by norm_num) n
  have h25 : n ^ 2 * n ^ 420 ≡ n ^ 2 [MOD 25] := lift 25 (by decide) (by norm_num) n
  have h49 : n ^ 2 * n ^ 420 ≡ n ^ 2 [MOD 49] := lift 49 (by decide) (by norm_num) n
  have h100 : n ^ 2 * n ^ 420 ≡ n ^ 2 [MOD 4 * 25] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num)).mp ⟨h4, h25⟩
  exact (Nat.modEq_and_modEq_iff_modEq_mul (m := 4 * 25) (n := 49) (by norm_num)).mp ⟨h100, h49⟩

lemma per_a (a n : ℕ) (ha : 2 ≤ a) : n ^ (a + 420) ≡ n ^ a [MOD 4900] := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
  have := (per n).mul_left (n ^ b)
  calc n ^ (b + 2 + 420) = n ^ b * (n ^ 2 * n ^ 420) := by ring
    _ ≡ n ^ b * n ^ 2 [MOD 4900] := this
    _ = n ^ (b + 2) := by ring

lemma per_k (a k n : ℕ) (ha : 2 ≤ a) : n ^ (a + 420 * k) ≡ n ^ a [MOD 4900] := by
  induction k with
  | zero => simp; rfl
  | succ k ih =>
    rw [show a + 420 * (k + 1) = (a + 420 * k) + 420 by ring]
    exact (per_a _ _ (by omega)).trans ih

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma check : ∀ r : ℕ, r < 210 → (Nat.Coprime r 210 ∨ r = 5 ∨ r = 7) →
    (∑ n ∈ Finset.Icc 1 24, n ^ (2 * r)) % 4900 = 0 := by decide

end HU14

theorem OMA.solution : type_of% @OMA.S_mo_484571.main := by
  refine ⟨by decide, ?_⟩
  intro p hp h3
  have hcase : Nat.Coprime (p % 210) 210 ∨ p % 210 = 5 ∨ p % 210 = 7 := by
    by_cases h5 : p = 5
    · right; left; subst h5; norm_num
    by_cases h7 : p = 7
    · right; right; subst h7; norm_num
    left
    have hc : ∀ q : ℕ, q.Prime → q ≠ p → Nat.Coprime p q := fun q hq hne =>
      (Nat.coprime_primes hp hq).mpr (Ne.symm hne)
    have h2 : Nat.Coprime p 2 := hc 2 Nat.prime_two (by omega)
    have h3' : Nat.Coprime p 3 := hc 3 Nat.prime_three (by omega)
    have h5' : Nat.Coprime p 5 := hc 5 (by norm_num) (fun e => h5 e.symm)
    have h7' : Nat.Coprime p 7 := hc 7 (by norm_num) (fun e => h7 e.symm)
    have : Nat.Coprime p 210 := by
      have := ((h2.mul_right h3').mul_right h5').mul_right h7'
      simpa using this
    have hg := Nat.gcd_rec 210 p
    rw [Nat.Coprime, ← hg, Nat.gcd_comm]
    exact this
  have hr1 : 1 ≤ p % 210 := by
    rcases hcase with h | h | h
    · by_contra hh
      have : p % 210 = 0 := by omega
      rw [this] at h
      norm_num [Nat.Coprime] at h
    · omega
    · omega
  have hdecomp : 2 * p = 2 * (p % 210) + 420 * (p / 210) := by omega
  have hterm : ∀ n : ℕ, n ^ (2 * p) % 4900 = n ^ (2 * (p % 210)) % 4900 := by
    intro n
    rw [hdecomp]
    exact HU14.per_k _ _ n (by omega)
  have := HU14.check (p % 210) (Nat.mod_lt _ (by norm_num)) hcase
  rw [show (70 : ℕ) ^ 2 = 4900 by norm_num]
  apply Nat.dvd_of_mod_eq_zero
  rw [Finset.sum_nat_mod]
  rw [Finset.sum_congr rfl (fun n _ => hterm n)]
  rw [← Finset.sum_nat_mod]
  exact this
