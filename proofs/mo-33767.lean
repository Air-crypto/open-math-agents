import OMAStatements.S_mo_33767
import Mathlib

namespace MO33767

abbrev S4 := Equiv.Perm (Fin 4)

set_option maxRecDepth 100000 in
lemma conj3 : ∀ g : S4, g ^ 3 = 1 → g ≠ 1 →
    (Finset.univ.image (fun c : S4 => c * g * c⁻¹)).card = 8 := by
  decide +kernel

def V4 : Finset S4 := Finset.univ.filter (fun g => g * g = 1 ∧ (g = 1 ∨ ∀ i, g i ≠ i))

lemma V4card : V4.card = 4 := by decide

set_option maxRecDepth 100000 in
lemma escape0 : ∀ g : S4, g ^ 8 = 1 → g ∉ V4 →
    ((Finset.univ ×ˢ Finset.univ : Finset (S4 × S4)).filter (fun p : S4 × S4 =>
      ((p.1 * g * p.1⁻¹) * (p.2 * g * p.2⁻¹)) ^ 3 = 1 ∧
        (p.1 * g * p.1⁻¹) * (p.2 * g * p.2⁻¹) ≠ 1)).Nonempty := by
  decide +kernel

lemma escape (g : S4) (h8 : g ^ 8 = 1) (hv : g ∉ V4) :
    ∃ c d : S4, ((c * g * c⁻¹) * (d * g * d⁻¹)) ^ 3 = 1 ∧ (c * g * c⁻¹) * (d * g * d⁻¹) ≠ 1 := by
  obtain ⟨⟨c, d⟩, h⟩ := escape0 g h8 hv
  simp only [Finset.mem_filter] at h
  exact ⟨c, d, h.2⟩

lemma card_filter (N : Subgroup S4) [DecidablePred (· ∈ N)] :
    (Finset.univ.filter (· ∈ N)).card = Nat.card N := by
  rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]

end MO33767

open MO33767 in
theorem OMA.solution : type_of% @OMA.S_mo_33767.main := by
  classical
  refine ⟨?_, ?_⟩
  · intro G _ _ k hG
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime 3 (n := k) (by rw [hG]; exact dvd_mul_right _ _)
    refine ⟨K, ?_, hK⟩
    apply Subgroup.normal_of_index_eq_two
    have := K.index_mul_card
    rw [hK, hG] at this
    have h3 : 0 < 3 ^ k := by positivity
    nlinarith [this]
  · rintro ⟨N, hN, hcard⟩
    rcases hcard with h8 | h3
    · -- order 8
      have hsub : ¬ (Finset.univ.filter (· ∈ N)) ⊆ V4 := by
        intro hs
        have := Finset.card_le_card hs
        rw [card_filter, h8, V4card] at this
        omega
      obtain ⟨g, hgN, hgV⟩ := Finset.not_subset.mp hsub
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hgN
      have hg8 : g ^ 8 = 1 := by
        have : orderOf g ∣ 8 := by
          rw [← h8]; exact Subgroup.orderOf_dvd_natCard N hgN
        exact orderOf_dvd_iff_pow_eq_one.mp this
      obtain ⟨c, d, hx3, hx1⟩ := escape g hg8 hgV
      have hxN : (c * g * c⁻¹) * (d * g * d⁻¹) ∈ N :=
        N.mul_mem (hN.conj_mem g hgN c) (hN.conj_mem g hgN d)
      have hord : orderOf ((c * g * c⁻¹) * (d * g * d⁻¹)) = 3 :=
        orderOf_eq_prime hx3 hx1
      have := Subgroup.orderOf_dvd_natCard N hxN
      rw [hord, h8] at this
      norm_num at this
    · -- order 3
      have : Nontrivial N := by
        rw [← Finite.one_lt_card_iff_nontrivial, h3]; norm_num
      obtain ⟨⟨g, hgN⟩, hg1⟩ := exists_ne (1 : N)
      have hg1' : g ≠ 1 := fun h => hg1 (Subtype.ext h)
      have hg3 : g ^ 3 = 1 := by
        have : orderOf g ∣ 3 := by
          rw [← h3]; exact Subgroup.orderOf_dvd_natCard N hgN
        exact orderOf_dvd_iff_pow_eq_one.mp this
      have himg : Finset.univ.image (fun c : S4 => c * g * c⁻¹) ⊆ Finset.univ.filter (· ∈ N) := by
        intro x hx
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
        obtain ⟨c, rfl⟩ := hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hN.conj_mem g hgN c
      have := Finset.card_le_card himg
      rw [conj3 g hg3 hg1', card_filter, h3] at this
      omega
