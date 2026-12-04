import OMAStatements.S_mo_499443
import Mathlib

namespace HU4
open OMA.S_mo_499443

variable {R : Type} [CommRing R]

lemma cls_le {r : R} {k : ℕ} (h : r ^ k = 0) : nilpotencyClass r ≤ k :=
  Nat.sInf_le h

lemma negz {s : R} {k : ℕ} (h : s ^ k = 0) : (-s) ^ k = 0 := by
  rw [neg_pow, h, mul_zero]

lemma cls_neg (r : R) (hr : IsNilpotent r) : nilpotencyClass (-r) = nilpotencyClass r := by
  apply le_antisymm
  · exact cls_le (negz (pow_nilpotencyClass hr))
  · apply cls_le
    have h2 := negz (pow_nilpotencyClass hr.neg)
    rwa [neg_neg] at h2

lemma deg_neg (r : R) : deg (-r) = deg r := by
  unfold deg
  by_cases h : IsNilpotent r
  · rw [if_pos h, if_pos h.neg, cls_neg r h]
  · have : ¬ IsNilpotent (-r) := fun h' => h (by simpa using h'.neg)
    rw [if_neg h, if_neg this]

lemma de_zero_iff (r : R) : deg r - 1 = 0 ↔ r = 0 := by
  constructor
  · intro h
    rw [tsub_eq_zero_iff_le] at h
    unfold deg at h
    by_cases hn : IsNilpotent r
    · rw [if_pos hn] at h
      have hle : nilpotencyClass r ≤ 1 := by exact_mod_cast h
      have := pow_nilpotencyClass hn
      interval_cases hc : nilpotencyClass r
      · rw [pow_zero] at this
        exact (subsingleton_of_zero_eq_one this.symm).elim r 0
      · simpa using this
    · rw [if_neg hn] at h
      simp at h
  · rintro rfl
    unfold deg
    rw [if_pos IsNilpotent.zero, tsub_eq_zero_iff_le]
    have : nilpotencyClass (0 : R) ≤ 1 := cls_le (by simp)
    exact_mod_cast this

end HU4

open OMA.S_mo_499443 in
theorem OMA.solution : type_of% @OMA.S_mo_499443.main := by
  intro R _
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y z => ?_⟩
  · unfold de
    rw [HU4.de_zero_iff, sub_eq_zero]
  · unfold de
    rw [← neg_sub, HU4.deg_neg]
  · unfold de
    have hxz : x - z = (x - y) + (y - z) := by ring
    rw [hxz]
    set a := x - y
    set b := y - z
    by_cases ha : IsNilpotent a
    · by_cases hb : IsNilpotent b
      · have hab : IsNilpotent (a + b) := Commute.isNilpotent_add (Commute.all _ _) ha hb
        have hdeg : ∀ s : R, IsNilpotent s → deg s = (nilpotencyClass s : ℕ∞) := by
          intro s hs; unfold deg; rw [if_pos hs]
        rw [hdeg a ha, hdeg b hb, hdeg _ hab]
        have key : nilpotencyClass (a + b) - 1 ≤ (nilpotencyClass a - 1) + (nilpotencyClass b - 1) := by
          have h1 := pow_nilpotencyClass ha
          have h2 := pow_nilpotencyClass hb
          rcases Nat.eq_zero_or_pos (nilpotencyClass a) with h0 | h0
          · rw [h0, pow_zero] at h1
            haveI := subsingleton_of_zero_eq_one h1.symm
            simp
          rcases Nat.eq_zero_or_pos (nilpotencyClass b) with h0' | h0'
          · rw [h0', pow_zero] at h2
            haveI := subsingleton_of_zero_eq_one h2.symm
            simp
          have := HU4.cls_le ((Commute.all a b).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero h1 h2
            (by omega) : (a + b) ^ (nilpotencyClass a + nilpotencyClass b - 1) = 0)
          omega
        have : ((nilpotencyClass (a + b) - 1 : ℕ) : ℕ∞) ≤ (((nilpotencyClass a - 1) + (nilpotencyClass b - 1) : ℕ) : ℕ∞) := by
          exact_mod_cast key
        simpa [ENat.natCast_sub] using this
      · have : deg b = ⊤ := by unfold deg; rw [if_neg hb]
        rw [this]; simp
    · have : deg a = ⊤ := by unfold deg; rw [if_neg ha]
      rw [this]; simp
