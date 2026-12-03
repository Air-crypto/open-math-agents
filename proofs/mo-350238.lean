import OMAStatements.S_mo_350238
import Mathlib

namespace HS350

lemma sign_rot (k : ℕ) :
    Equiv.Perm.sign (Equiv.addRight (1 : ZMod (k + 1))) = (-1) ^ k := by
  have : (Equiv.addRight (1 : ZMod (k + 1))) = finRotate (k + 1) := by
    ext x
    exact (finRotate_succ_apply x).symm
  rw [this]
  have h := sign_finRotate (k + 1)
  exact h.trans (by simp)

lemma sign_neg_odd' (m : ℕ) :
    Equiv.Perm.sign (Equiv.neg (ZMod (2 * m + 1))) = (-1) ^ m := by
  have h2 : (Equiv.neg (ZMod (2 * m + 1))) ^ 2 = 1 := by
    ext x; simp [pow_two]
  rw [Equiv.Perm.sign_of_pow_two_eq_one h2]
  have hfix : Function.fixedPoints (Equiv.neg (ZMod (2 * m + 1))) = {0} := by
    ext x
    simp only [Function.mem_fixedPoints, Function.IsFixedPt, Set.mem_singleton_iff]
    constructor
    · intro h
      have h' : (2 : ZMod (2 * m + 1)) * x = 0 := by
        have : -x = x := h
        linear_combination (-1 : ZMod (2 * m + 1)) * this
      have hu : IsUnit (2 : ZMod (2 * m + 1)) := by
        have : ((2 : ℕ) : ZMod (2 * m + 1)).val = 2 ∨ True := Or.inr trivial
        rw [show (2 : ZMod (2 * m + 1)) = ((2 : ℕ) : ZMod (2 * m + 1)) by simp]
        rw [ZMod.isUnit_iff_coprime]
        simp [Nat.coprime_comm, Nat.Coprime]
      exact (hu.mul_right_eq_zero).mp h'
    · rintro rfl; simp
  have hc : Fintype.card (Function.fixedPoints (Equiv.neg (ZMod (2 * m + 1)))) = 1 := by
    simp only [hfix]
    simp
  rw [hc, ZMod.card]
  congr 1
  omega

lemma sign_neg_odd (n m : ℕ) [NeZero n] (h : n = 2 * m + 1) :
    Equiv.Perm.sign (Equiv.neg (ZMod n)) = (-1) ^ m := by
  subst h; exact sign_neg_odd' m

end HS350

theorem OMA.solution : type_of% @OMA.S_mo_350238.main := by
  intro n _ hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Subgroup.closure_le]
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup,
    HS350.sign_rot]
  constructor
  · rintro ⟨h1, h2⟩
    rw [neg_one_pow_eq_one_iff_even hne] at h1
    obtain ⟨m, hm⟩ := h1
    have e : k + 1 = 2 * m + 1 := by omega
    have : Equiv.Perm.sign (Equiv.neg (ZMod (k + 1))) = (-1) ^ m := HS350.sign_neg_odd (k + 1) m e
    rw [this, neg_one_pow_eq_one_iff_even hne] at h2
    obtain ⟨j, hj⟩ := h2
    omega
  · intro h
    obtain ⟨j, hj⟩ : ∃ j, k = 4 * j := ⟨k / 4, by omega⟩
    subst hj
    have e : 4 * j + 1 = 2 * (2 * j) + 1 := by ring
    refine ⟨?_, ?_⟩
    · rw [neg_one_pow_eq_one_iff_even hne]; exact ⟨2 * j, by ring⟩
    · have := HS350.sign_neg_odd (4 * j + 1) (2 * j) (by ring)
      rw [this, neg_one_pow_eq_one_iff_even hne]; exact ⟨j, by ring⟩
