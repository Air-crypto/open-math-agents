import OMAStatements.S_mo_214771
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_214771.main := by
  intro n
  simp only [Finset.product_eq_sprod]
  have hsub : ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).image (fun ab => Nat.lcm ab.1 ab.2) ⊆
      ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).image (fun ab => ab.1 * ab.2) := by
    intro l hl
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Icc] at hl ⊢
    obtain ⟨⟨a, b⟩, ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, rfl⟩ := hl
    have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left _ ha1
    refine ⟨(a, b / Nat.gcd a b), ⟨⟨ha1, ha2⟩, ?_, ?_⟩, ?_⟩
    · exact Nat.div_pos (Nat.le_of_dvd hb1 (Nat.gcd_dvd_right a b)) hg
    · exact (Nat.div_le_self _ _).trans hb2
    · simp only [Nat.lcm]
      rw [Nat.mul_div_assoc _ (Nat.gcd_dvd_right a b)]
  refine ⟨Finset.card_le_card hsub, fun hn => ?_⟩
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset hsub]
  refine ⟨n * n, ?_, ?_⟩
  · simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
    exact ⟨(n, n), ⟨⟨by omega, le_rfl⟩, by omega, le_rfl⟩, rfl⟩
  · simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Icc, not_exists, not_and]
    rintro ⟨a, b⟩ ⟨⟨ha1, ha2⟩, hb1, hb2⟩ h
    have hl : Nat.lcm a b ≤ a * b := Nat.le_of_dvd (by positivity) (Nat.lcm_dvd_mul a b)
    have hab : a * b = n * n := by nlinarith
    have han : a = n := by nlinarith
    have hbn : b = n := by nlinarith
    subst han; subst hbn
    simp at h
    nlinarith
