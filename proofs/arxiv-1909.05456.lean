import OMAStatements.S_arxiv_1909_05456
import Mathlib

namespace OMA.T1909

theorem solution_aux :
    ∀ (G Ω : Type) [Group G] [MulAction G Ω] [Fintype Ω] [DecidableEq Ω],
      MulAction.IsPretransitive G Ω →
      ∀ (P : Finpartition (Finset.univ : Finset Ω)),
        (∀ g : G, ∀ B ∈ P.parts, B.image (fun x => g • x) ∈ P.parts) →
        ∀ g : G,
          ((Finset.univ.filter (fun x : Ω => g • x = x)).card : ℚ) / Fintype.card Ω ≤
            ((P.parts.filter (fun B => B.image (fun x => g • x) = B)).card : ℚ) /
              P.parts.card := by
  intro G Ω _ _ _ _ hT P hP g
  classical
  by_cases hΩ : IsEmpty Ω
  · simp; positivity
  rw [not_isEmpty_iff] at hΩ
  -- all parts have the same size
  have hsize : ∀ B ∈ P.parts, ∀ B' ∈ P.parts, B.card = B'.card := by
    intro B hB B' hB'
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hB
    obtain ⟨y, hy⟩ := P.nonempty_of_mem_parts hB'
    obtain ⟨h, hh⟩ := hT.exists_smul_eq x y
    have h1 : B.image (fun z => h • z) ∈ P.parts := hP h B hB
    have h2 : y ∈ B.image (fun z => h • z) := Finset.mem_image.2 ⟨x, hx, hh⟩
    have h3 : B.image (fun z => h • z) = B' :=
      P.eq_of_mem_parts h1 hB' h2 hy
    rw [← h3, Finset.card_image_of_injective _ (MulAction.injective h)]
  obtain ⟨B0, hB0⟩ : P.parts.Nonempty := by
    rw [Finpartition.parts_nonempty_iff]
    exact Finset.univ_nonempty.ne_empty
  set c := B0.card with hc
  have hcard : Fintype.card Ω = P.parts.card * c := by
    have := P.sum_card_parts
    rw [Finset.sum_congr rfl (fun B hB => hsize B hB B0 hB0)] at this
    simp at this
    rw [← this]
  have hpos : 0 < P.parts.card := Finset.card_pos.2 ⟨B0, hB0⟩
  have hcpos : 0 < c := Finset.card_pos.2 (P.nonempty_of_mem_parts hB0)
  have hfix : (Finset.univ.filter (fun x : Ω => g • x = x)).card ≤
      (P.parts.filter (fun B => B.image (fun x => g • x) = B)).card * c := by
    have e : (Finset.univ.filter (fun x : Ω => g • x = x)).card =
        ∑ B ∈ P.parts, ((Finset.univ.filter (fun x : Ω => g • x = x)).filter (· ∈ B)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun x => P.part x) (t := P.parts)]
      · apply Finset.sum_congr rfl
        intro B hB
        congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h1, by rw [← h2]; exact P.mem_part (Finset.mem_univ x)⟩
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          exact P.eq_of_mem_parts (P.part_mem.2 (Finset.mem_univ x)) hB (P.mem_part (Finset.mem_univ x)) h2
      · intro x _
        exact P.part_mem.2 (Finset.mem_univ x)
    rw [e, ← Finset.sum_filter_add_sum_filter_not P.parts (fun B => B.image (fun x => g • x) = B)]
    have h0 : ∑ B ∈ P.parts.filter (fun B => ¬ B.image (fun x => g • x) = B),
        ((Finset.univ.filter (fun x : Ω => g • x = x)).filter (· ∈ B)).card = 0 := by
      apply Finset.sum_eq_zero
      intro B hB
      rw [Finset.mem_filter] at hB
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx hxB
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      apply hB.2
      have h2 : x ∈ B.image (fun x => g • x) := Finset.mem_image.2 ⟨x, hxB, hx⟩
      exact P.eq_of_mem_parts (hP g B hB.1) hB.1 h2 hxB
    rw [h0, add_zero]
    calc _ ≤ ∑ B ∈ P.parts.filter (fun B => B.image (fun x => g • x) = B), c := by
          apply Finset.sum_le_sum
          intro B hB
          rw [Finset.mem_filter] at hB
          exact (Finset.card_le_card (fun x hx => (Finset.mem_filter.1 hx).2)).trans (hsize B hB.1 B0 hB0).le
      _ = _ := by simp
  rw [hcard]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : ((Finset.univ.filter (fun x : Ω => g • x = x)).card : ℚ) ≤
      ((P.parts.filter (fun B => B.image (fun x => g • x) = B)).card : ℚ) * c := by exact_mod_cast hfix
  nlinarith [this, (by positivity : (0:ℚ) < P.parts.card)]

end OMA.T1909

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_05456.main := OMA.T1909.solution_aux
