import OMAStatements.S_mo_322231
import Mathlib

namespace HU7
open OMA.S_mo_322231

lemma finR25 (n : ℕ) : (R25 n).Finite := by
  apply ((Set.finite_Icc (-(n:ℤ)) n).prod (Set.finite_Icc (-(n:ℤ)) n)).subset
  rintro ⟨x, y⟩ h
  simp only [R25, Set.mem_ofPred_eq] at h
  simp only [Set.mem_prod, Set.mem_Icc]
  have hx : x ^ 2 ≤ n := by nlinarith [sq_nonneg y]
  have hy : y ^ 2 ≤ n := by nlinarith [sq_nonneg x]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [abs_le_of_sq_le_sq' (by nlinarith : x^2 ≤ (n:ℤ)^2) (by positivity : (0:ℤ) ≤ n), abs_le_of_sq_le_sq' (by nlinarith : y^2 ≤ (n:ℤ)^2) (by positivity : (0:ℤ) ≤ n)]

lemma finR2 (n : ℕ) : (R2 n).Finite := by
  apply ((Set.finite_Icc (-(n:ℤ)) n).prod (Set.finite_Icc (-(n:ℤ)) n)).subset
  rintro ⟨x, y⟩ h
  simp only [R2, Set.mem_ofPred_eq] at h
  simp only [Set.mem_prod, Set.mem_Icc]
  have hx : x ^ 2 ≤ n := by nlinarith [sq_nonneg y]
  have hy : y ^ 2 ≤ n := by nlinarith [sq_nonneg x]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [abs_le_of_sq_le_sq' (by nlinarith : x^2 ≤ (n:ℤ)^2) (by positivity : (0:ℤ) ≤ n), abs_le_of_sq_le_sq' (by nlinarith : y^2 ≤ (n:ℤ)^2) (by positivity : (0:ℤ) ≤ n)]

lemma zmod5 (a b : ZMod 5) (m : ZMod 5) (hm : m = 1 ∨ m = 4) (h : a ^ 2 + b ^ 2 = m) :
    (a = 0 ∧ b ≠ 0) ∨ (a ≠ 0 ∧ b = 0) := by
  revert a b m; decide

lemma zmod5' (a : ZMod 5) (m : ZMod 5) (hm : m = 2 ∨ m = 3) (h : a ^ 2 = m) : False := by
  revert a m; decide

lemma zmod5'' (a : ZMod 5) (h : a ^ 2 = 0) : a = 0 := by
  revert a; decide

lemma dvd5 (x : ℤ) : (5 : ℤ) ∣ x ↔ (x : ZMod 5) = 0 := by
  have := ZMod.intCast_zmod_eq_zero_iff_dvd x 5
  push_cast at this
  exact this.symm

lemma dichot (x y : ℤ) (n : ℕ) (hn : n % 5 = 1 ∨ n % 5 = 4) (h : x ^ 2 + y ^ 2 = n) :
    ((5 : ℤ) ∣ x ∧ ¬ (5 : ℤ) ∣ y) ∨ (¬ (5 : ℤ) ∣ x ∧ (5 : ℤ) ∣ y) := by
  have h' : ((x : ZMod 5)) ^ 2 + (y : ZMod 5) ^ 2 = (n : ZMod 5) := by
    exact_mod_cast congrArg (fun z : ℤ => (z : ZMod 5)) h
  have hn' : (n : ZMod 5) = 1 ∨ (n : ZMod 5) = 4 := by
    rcases hn with hn | hn
    · left; rw [← ZMod.natCast_mod n 5, hn]; decide
    · right; rw [← ZMod.natCast_mod n 5, hn]; decide
  rw [dvd5, dvd5]
  exact zmod5 _ _ _ hn' h'

end HU7

open OMA.S_mo_322231 in
theorem OMA.solution : type_of% @OMA.S_mo_322231.main := by
  intro n
  refine ⟨HU7.finR25 n, HU7.finR2 n, ?_, ?_, ?_, ?_⟩
  · intro hn
    have hE0 : {p ∈ R2 n | (5 : ℤ) ∣ p.2} = (fun p : ℤ × ℤ => (p.1, 5 * p.2)) '' R25 n := by
      ext ⟨x, y⟩
      simp only [R2, R25, Set.mem_ofPred_eq, Set.mem_image, Set.mem_setOf_eq, Prod.mk.injEq, Prod.exists]
      constructor
      · rintro ⟨h, ⟨y', rfl⟩⟩
        exact ⟨x, y', by nlinarith, rfl, rfl⟩
      · rintro ⟨a, b, h, rfl, rfl⟩
        exact ⟨by nlinarith, ⟨b, rfl⟩⟩
    have hE1 : {p ∈ R2 n | (5 : ℤ) ∣ p.1} = Prod.swap '' {p ∈ R2 n | (5 : ℤ) ∣ p.2} := by
      ext ⟨x, y⟩
      simp only [R2, Set.mem_ofPred_eq, Set.mem_image, Set.mem_setOf_eq, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨h, hx⟩
        exact ⟨y, x, ⟨by nlinarith, hx⟩, rfl, rfl⟩
      · rintro ⟨a, b, ⟨h, hb⟩, rfl, rfl⟩
        exact ⟨by nlinarith, hb⟩
    have hunion : R2 n = {p ∈ R2 n | (5 : ℤ) ∣ p.2} ∪ {p ∈ R2 n | (5 : ℤ) ∣ p.1} := by
      ext ⟨x, y⟩
      constructor
      · intro h
        have := HU7.dichot x y n hn h
        rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h, h1⟩
        · exact Or.inl ⟨h, h2⟩
      · rintro (h | h) <;> exact h.1
    have hdisj : Disjoint {p ∈ R2 n | (5 : ℤ) ∣ p.2} {p ∈ R2 n | (5 : ℤ) ∣ p.1} := by
      rw [Set.disjoint_left]
      rintro ⟨x, y⟩ ⟨h, hy⟩ ⟨_, hx⟩
      have := HU7.dichot x y n hn h
      simp only at hx hy
      tauto
    have f0 : {p ∈ R2 n | (5 : ℤ) ∣ p.2}.Finite := (HU7.finR2 n).subset (fun p hp => hp.1)
    have f1 : {p ∈ R2 n | (5 : ℤ) ∣ p.1}.Finite := (HU7.finR2 n).subset (fun p hp => hp.1)
    have c1 : ({p ∈ R2 n | (5 : ℤ) ∣ p.1}).ncard = ({p ∈ R2 n | (5 : ℤ) ∣ p.2}).ncard := by
      rw [hE1, Set.ncard_image_of_injective _ Prod.swap_injective]
    have c0 : ({p ∈ R2 n | (5 : ℤ) ∣ p.2}).ncard = (R25 n).ncard := by
      rw [hE0, Set.ncard_image_of_injective]
      intro p q h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (by omega)
    have := Set.ncard_union_eq hdisj f0 f1
    rw [← hunion, c1, c0] at this
    omega
  · intro hn
    ext ⟨x, y⟩
    simp only [R25, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    have h' : ((x : ZMod 5)) ^ 2 + 25 * (y : ZMod 5) ^ 2 = (n : ZMod 5) := by
      exact_mod_cast congrArg (fun z : ℤ => (z : ZMod 5)) h
    have h25 : (25 : ZMod 5) = 0 := by decide
    rw [h25, zero_mul, add_zero] at h'
    have hn' : (n : ZMod 5) = 2 ∨ (n : ZMod 5) = 3 := by
      rcases hn with hn | hn
      · left; rw [← ZMod.natCast_mod n 5, hn]; decide
      · right; rw [← ZMod.natCast_mod n 5, hn]; decide
    exact HU7.zmod5' _ _ hn' h'
  · intro h5 h25
    ext ⟨x, y⟩
    simp only [R25, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    apply h25
    have hx : (5 : ℤ) ∣ x := by
      rw [HU7.dvd5]
      have h' : ((x : ZMod 5)) ^ 2 + 25 * (y : ZMod 5) ^ 2 = (n : ZMod 5) := by
        exact_mod_cast congrArg (fun z : ℤ => (z : ZMod 5)) h
      have h25' : (25 : ZMod 5) = 0 := by decide
      have hn0 : (n : ZMod 5) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]; exact h5
      rw [h25', zero_mul, add_zero, hn0] at h'
      exact HU7.zmod5'' _ h'
    obtain ⟨x', rfl⟩ := hx
    have : (25 : ℤ) ∣ (n : ℤ) := ⟨x' ^ 2 + y ^ 2, by rw [← h]; ring⟩
    exact_mod_cast this
  · intro h25
    have hset : R25 n = (fun p : ℤ × ℤ => (5 * p.1, p.2)) '' R2 (n / 25) := by
      obtain ⟨m, rfl⟩ := h25
      have hm : 25 * m / 25 = m := by omega
      rw [hm]
      ext ⟨x, y⟩
      simp only [R2, R25, Set.mem_ofPred_eq, Set.mem_image, Set.mem_setOf_eq, Prod.mk.injEq, Prod.exists]
      constructor
      · intro h
        have h5 : (5 : ℤ) ∣ x := by
          have h' : ((x : ZMod 5)) ^ 2 + 25 * (y : ZMod 5) ^ 2 = ((25 * m : ℕ) : ZMod 5) := by
            exact_mod_cast congrArg (fun z : ℤ => (z : ZMod 5)) h
          have h25' : (25 : ZMod 5) = 0 := by decide
          rw [HU7.dvd5]
          push_cast at h'
          rw [h25', zero_mul, add_zero, zero_mul] at h'
          exact HU7.zmod5'' _ h'
        obtain ⟨x', rfl⟩ := h5
        exact ⟨x', y, by push_cast at h; nlinarith, rfl, rfl⟩
      · rintro ⟨a, b, h, rfl, rfl⟩
        push_cast
        nlinarith
    rw [hset, Set.ncard_image_of_injective]
    intro p q h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) h.2
