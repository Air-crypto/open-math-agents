import OMAStatements.S_mo_215062
import Mathlib

open OMA.S_mo_215062

namespace HS215

variable (T S N k : ℕ)

abbrev X := Fin k → Finset (Fin T ⊕ Fin S)

open Classical in
lemma inner (J : Finset (Fin T)) :
    ((Finset.univ : Finset (X T S k)).filter
      (fun x => (∀ t, (x t).card = N) ∧ ∀ j ∈ J, ∀ t, Sum.inl j ∉ x t)).card
      = ((T - J.card + S).choose N) ^ k := by
  set E : Finset (Fin T ⊕ Fin S) := (J.image Sum.inl)ᶜ with hE
  have hEc : E.card = T - J.card + S := by
    rw [hE, Finset.card_compl, Finset.card_image_of_injective _ Sum.inl_injective]
    have := Finset.card_le_univ J
    simp at this ⊢
    omega
  have : ((Finset.univ : Finset (X T S k)).filter
      (fun x => (∀ t, (x t).card = N) ∧ ∀ j ∈ J, ∀ t, Sum.inl j ∉ x t))
      = Fintype.piFinset (fun _ : Fin k => E.powersetCard N) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨h1, h2⟩ t
      refine ⟨?_, h1 t⟩
      intro c hc
      simp only [hE, Finset.mem_compl, Finset.mem_image]
      rintro ⟨j, hj, rfl⟩
      exact h2 j hj t hc
    · intro h
      refine ⟨fun t => (h t).2, fun j hj t hc => ?_⟩
      have := (h t).1 hc
      simp only [hE, Finset.mem_compl, Finset.mem_image] at this
      exact this ⟨j, hj, rfl⟩
  rw [this, Fintype.card_piFinset]
  simp [Finset.card_powersetCard, hEc]

end HS215

theorem OMA.solution : type_of% @OMA.S_mo_215062.main := by
  classical
  intro T S N k
  have hgood : (Nat.card {x : Fin k → Finset (Fin T ⊕ Fin S) // Good T S N k x} : ℤ) =
      ∑ x : Fin k → Finset (Fin T ⊕ Fin S),
        if (∀ t, (x t).card = N) then ∏ j : Fin T, (1 + (-(if ∀ t, Sum.inl j ∉ x t then (1:ℤ) else 0))) else 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    push_cast
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hC : ∀ t, (x t).card = N
    · rw [if_pos hC]
      have : ∀ j : Fin T, (1 + (-(if ∀ t, Sum.inl j ∉ x t then (1:ℤ) else 0))) = if ∃ t, Sum.inl j ∈ x t then 1 else 0 := by
        intro j
        by_cases h : ∃ t, Sum.inl j ∈ x t
        · have : ¬ ∀ t, Sum.inl j ∉ x t := by push Not; exact h
          simp [h, this]
        · have : ∀ t, Sum.inl j ∉ x t := by push Not at h; exact h
          simp [h, this]
      simp_rw [this]
      rw [Finset.prod_boole]
      simp [Good, hC]
    · rw [if_neg hC]
      simp [Good, hC]
  rw [hgood]
  simp_rw [Finset.prod_one_add]
  have h2 : ∀ x : Fin k → Finset (Fin T ⊕ Fin S),
      (if (∀ t, (x t).card = N) then ∑ J ∈ (Finset.univ : Finset (Fin T)).powerset,
        ∏ j ∈ J, (-(if ∀ t, Sum.inl j ∉ x t then (1:ℤ) else 0)) else 0)
      = ∑ J ∈ (Finset.univ : Finset (Fin T)).powerset, (-1 : ℤ) ^ J.card *
          (if ((∀ t, (x t).card = N) ∧ ∀ j ∈ J, ∀ t, Sum.inl j ∉ x t) then 1 else 0) := by
    intro x
    by_cases hC : ∀ t, (x t).card = N
    · rw [if_pos hC]
      refine Finset.sum_congr rfl fun J _ => ?_
      have : ∏ j ∈ J, (-(if ∀ t, Sum.inl j ∉ x t then (1:ℤ) else 0)) =
          (-1) ^ J.card * ∏ j ∈ J, (if ∀ t, Sum.inl j ∉ x t then (1:ℤ) else 0) := by
        rw [show (fun j => -(if ∀ t, Sum.inl j ∉ x t then (1:ℤ) else 0)) =
          fun j => (-1) * (if ∀ t, Sum.inl j ∉ x t then (1:ℤ) else 0) by ext; ring]
        rw [Finset.prod_mul_distrib, Finset.prod_const]
      rw [this, Finset.prod_boole]
      simp [hC]
    · rw [if_neg hC]
      simp [hC]
  rw [Finset.sum_congr rfl (fun x _ => h2 x), Finset.sum_comm]
  have h3 : ∀ J : Finset (Fin T),
      ∑ x : Fin k → Finset (Fin T ⊕ Fin S), (-1 : ℤ) ^ J.card *
          (if ((∀ t, (x t).card = N) ∧ ∀ j ∈ J, ∀ t, Sum.inl j ∉ x t) then 1 else 0)
      = (-1 : ℤ) ^ J.card * (((T - J.card + S).choose N : ℕ) : ℤ) ^ k := by
    intro J
    rw [← Finset.mul_sum, Finset.sum_boole]
    have := HS215.inner T S N k J
    rw [this]; push_cast; rfl
  rw [Finset.sum_congr rfl (fun J _ => h3 J)]
  have := Finset.sum_powerset_apply_card (α := ℤ) (x := (Finset.univ : Finset (Fin T)))
    (fun m => (-1 : ℤ) ^ m * (((T - m + S).choose N : ℕ) : ℤ) ^ k)
  rw [this]
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring
