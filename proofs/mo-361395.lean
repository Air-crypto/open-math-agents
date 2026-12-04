import OMAStatements.S_mo_361395
import Mathlib

namespace HU5
open OMA.S_mo_361395

variable {k : ℕ}

lemma shiftsum (a : Fin k → ℕ) (d : ℕ) (A : Finset (Fin k)) (y : Fin k → ℕ) :
    ∑ i, a i * (y i + if i ∈ A then d + 1 else 0) = ∑ i, a i * y i + (d + 1) * ∑ i ∈ A, a i := by
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma cnt (a : Fin k → ℕ) (c d : ℕ) (A : Finset (Fin k)) :
    {x : Fin k → ℕ | ∑ i, a i * x i = c ∧ ∀ i ∈ A, d + 1 ≤ x i}.ncard =
      f a ((c : ℤ) - (d + 1) * ∑ i ∈ A, (a i : ℤ)) := by
  unfold f
  symm
  apply Set.ncard_congr (fun y _ => fun i => y i + if i ∈ A then d + 1 else 0)
  · intro y hy
    simp only [Set.mem_ofPred_eq] at hy ⊢
    constructor
    · have h3 := shiftsum a d A y
      have : ((∑ i, a i * y i : ℕ) : ℤ) + (d + 1) * ∑ i ∈ A, (a i : ℤ) = c := by rw [hy]; ring
      have h4 : ∑ i, a i * (y i + if i ∈ A then d + 1 else 0) = c := by
        rw [h3]
        have : ((∑ i, a i * y i + (d + 1) * ∑ i ∈ A, a i : ℕ) : ℤ) = c := by push_cast at this ⊢; linarith
        exact_mod_cast this
      exact h4
    · intro i hi
      simp [hi]
  · intro y1 y2 _ _ h
    funext i
    have := congrFun h i
    simpa using this
  · intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    have hxi : ∀ i, (x i - if i ∈ A then d + 1 else 0) + (if i ∈ A then d + 1 else 0) = x i := by
      intro i
      by_cases hi : i ∈ A
      · simp only [hi, if_true]; have := hx.2 i hi; omega
      · simp [hi]
    refine ⟨fun i => x i - if i ∈ A then d + 1 else 0, ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq]
      have h3 := shiftsum a d A (fun i => x i - if i ∈ A then d + 1 else 0)
      simp only [hxi] at h3
      have : ((∑ i, a i * (x i - if i ∈ A then d + 1 else 0) + (d + 1) * ∑ i ∈ A, a i : ℕ) : ℤ) = c := by
        rw [← h3]; exact_mod_cast hx.1
      push_cast at this ⊢
      linarith
    · funext i
      exact hxi i
end HU5

theorem OMA.solution : type_of% @OMA.S_mo_361395.main := by
  intro k d c a ha
  let W : Finset (Fin k → ℕ) := Fintype.piFinset (fun _ => Finset.range (c + 1))
  have memW : ∀ x : Fin k → ℕ, ∑ i, a i * x i = c → x ∈ W := by
    intro x hx
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    have h1 : a i * x i ≤ ∑ j, a j * x j :=
      Finset.single_le_sum (f := fun j => a j * x j) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 : x i ≤ a i * x i := Nat.le_mul_of_pos_left _ (ha i)
    omega
  have setW : ∀ (P : (Fin k → ℕ) → Prop) [DecidablePred P], {x : Fin k → ℕ | ∑ i, a i * x i = c ∧ P x} =
      ↑(W.filter (fun x => ∑ i, a i * x i = c ∧ P x)) := by
    intro P _
    ext x
    simp only [Set.mem_ofPred_eq, Finset.coe_filter]
    constructor
    · intro h; exact ⟨memW x h.1, h⟩
    · intro h; exact h.2
  have cardW : ∀ (P : (Fin k → ℕ) → Prop) [DecidablePred P],
      (({x : Fin k → ℕ | ∑ i, a i * x i = c ∧ P x}.ncard : ℕ) : ℤ) =
        ∑ x ∈ W, if (∑ i, a i * x i = c ∧ P x) then (1 : ℤ) else 0 := by
    intro P _
    rw [setW P, Set.ncard_coe_finset, Finset.sum_boole]
  have lhs : {x : Fin k → ℕ | (∀ i, x i ≤ d) ∧ ∑ i, a i * x i = c} =
      {x : Fin k → ℕ | ∑ i, a i * x i = c ∧ ∀ i, x i ≤ d} := by
    ext x; simp only [Set.mem_ofPred_eq]; exact and_comm
  rw [lhs, cardW]
  have pt : ∀ x : Fin k → ℕ, (if (∑ i, a i * x i = c ∧ ∀ i, x i ≤ d) then (1 : ℤ) else 0) =
      ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset,
        (-1) ^ A.card * (if (∑ i, a i * x i = c ∧ ∀ i ∈ A, d + 1 ≤ x i) then (1 : ℤ) else 0) := by
    intro x
    by_cases hs : ∑ i, a i * x i = c
    · simp only [hs, true_and]
      let B : Finset (Fin k) := Finset.univ.filter (fun i => d + 1 ≤ x i)
      have e1 : ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset,
          (-1 : ℤ) ^ A.card * (if (∀ i ∈ A, d + 1 ≤ x i) then (1 : ℤ) else 0) =
          ∑ A ∈ B.powerset, (-1 : ℤ) ^ A.card := by
        simp only [mul_ite, mul_one, mul_zero]
        rw [← Finset.sum_filter]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext A
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and, B,
          Finset.subset_iff, Finset.mem_univ, forall_const]
        simp
      rw [e1, Finset.sum_powerset_neg_one_pow_card]
      have : B = ∅ ↔ ∀ i, x i ≤ d := by
        constructor
        · intro h i
          by_contra hi
          have hi' : i ∈ B := by
            simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [h] at hi'; simp at hi'
        · intro h
          ext i
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          have := h i; omega
      by_cases hb : ∀ i, x i ≤ d
      · rw [if_pos hb, if_pos (this.mpr hb)]
      · rw [if_neg hb, if_neg (fun h => hb (this.mp h))]
    · simp [hs]
  simp_rw [pt]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A _
  rw [← Finset.mul_sum, ← cardW (fun x => ∀ i ∈ A, d + 1 ≤ x i), HU5.cnt a c d A]
