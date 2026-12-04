import OMAStatements.S_arxiv_2006_08171
import Mathlib

namespace AC2006

lemma reindex {E : Type} [AddCommMonoid E] (f : ℕ → ℕ → E) (N i : ℕ) (hi : i ≤ N) :
    ∑ j ∈ Finset.Icc 1 i, ∑ k ∈ Finset.Icc 1 j, f j k =
      ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (i + 1 - n), f (n + k - 1) k := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨x.1 - x.2 + 1, x.2⟩) (fun y _ => ⟨y.1 + y.2 - 1, y.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨j, k⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc] at h ⊢
    omega
  · rintro ⟨n, k⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc] at h ⊢
    omega
  · rintro ⟨j, k⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc] at h
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
    omega
  · rintro ⟨n, k⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc] at h
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
    omega
  · rintro ⟨j, k⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc] at h
    simp only
    congr 1
    omega

end AC2006

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_08171.main := by
  intro E _ _ a z N _
  have h1 : ∀ i ∈ Finset.Icc 1 N,
      ∑ j ∈ Finset.Icc 1 i, ∑ k ∈ Finset.Icc 1 j, a j k • z k =
        ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (i + 1 - n), a (n + k - 1) k • z k := by
    intro i hi
    exact AC2006.reindex (fun j k => a j k • z k) N i (Finset.mem_Icc.mp hi).2
  refine ⟨h1, ?_⟩
  apply Finset.sup_le
  intro i hi
  rw [h1 i hi]
  calc ‖∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (i + 1 - n), a (n + k - 1) k • z k‖₊
      ≤ ∑ n ∈ Finset.Icc 1 N, ‖∑ k ∈ Finset.Icc 1 (i + 1 - n), a (n + k - 1) k • z k‖₊ :=
        nnnorm_sum_le _ _
    _ ≤ _ := by
        apply Finset.sum_le_sum
        intro n _
        exact Finset.le_sup (f := fun i => ‖∑ k ∈ Finset.Icc 1 (i + 1 - n), a (n + k - 1) k • z k‖₊) hi
