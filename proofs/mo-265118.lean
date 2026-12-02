import OMAStatements.S_mo_265118
import Mathlib

namespace MO265118

lemma z2 (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x
  decide

lemma prod_one {ι : Type*} (T : Finset ι) (f : ι → ZMod 2)
    (h : ∏ c ∈ T, f c = 1) : ∀ c ∈ T, f c = 1 := by
  intro c hc
  rcases z2 (f c) with h0 | h1
  · exfalso
    have : ∏ c ∈ T, f c = 0 := Finset.prod_eq_zero hc h0
    rw [this] at h
    exact zero_ne_one h
  · exact h1

end MO265118

open MO265118 in
theorem OMA.solution : type_of% @OMA.S_mo_265118.main := by
  intro n C i
  constructor
  · rintro ⟨T, ⟨c, hc⟩, hT⟩
    have hi : ∏ c ∈ T, c.val i = 1 := by
      have := congrFun hT i
      simpa using this
    refine ⟨⟨c, prod_one T _ hi c hc⟩, ?_⟩
    intro j hj
    have h0 : ∏ c ∈ T, c.val j = 0 := by
      have := congrFun hT j
      simpa [Pi.single_apply, hj] using this
    obtain ⟨d, hd, hdj⟩ := Finset.prod_eq_zero_iff.mp h0
    refine ⟨d, ?_⟩
    rw [prod_one T _ hi d hd, hdj]
    exact one_ne_zero
  · rintro ⟨⟨c0, hc0⟩, hsep⟩
    have key : ∀ j, j ≠ i → ∃ d : C, d.val i = 1 ∧ d.val j = 0 := by
      intro j hj
      obtain ⟨c, hc⟩ := hsep j hj
      rcases z2 (c.val i) with h1 | h1 <;> rcases z2 (c.val j) with h2 | h2
      · exact absurd (h1.trans h2.symm) hc
      · rcases z2 (c0.val j) with h3 | h3
        · exact ⟨c0, hc0, h3⟩
        · refine ⟨c0 + c, ?_, ?_⟩
          · show c0.val i + c.val i = 1
            rw [hc0, h1]; rfl
          · show c0.val j + c.val j = 0
            rw [h3, h2]; rfl
      · exact ⟨c, h1, h2⟩
      · exact absurd (h1.trans h2.symm) hc
    classical
    let D : Fin n → C := fun j => if h : j = i then c0 else Classical.choose (key j h)
    have hD : ∀ j, (D j).val i = 1 := by
      intro j
      by_cases h : j = i
      · simp only [D, h, dite_true]; exact hc0
      · simp only [D, h, dite_false]; exact (Classical.choose_spec (key j h)).1
    have hDj : ∀ j, j ≠ i → (D j).val j = 0 := by
      intro j h
      simp only [D, h, dite_false]; exact (Classical.choose_spec (key j h)).2
    refine ⟨insert c0 (Finset.univ.image D), Finset.insert_nonempty _ _, ?_⟩
    funext k
    by_cases hk : k = i
    · subst hk
      rw [Pi.single_eq_same]
      apply Finset.prod_eq_one
      intro c hc
      rcases Finset.mem_insert.mp hc with h | h
      · rw [h]; exact hc0
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h
        exact hD j
    · rw [Pi.single_eq_of_ne hk]
      apply Finset.prod_eq_zero (i := D k)
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k))
      · exact hDj k hk
