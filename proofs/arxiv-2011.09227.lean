import OMAStatements.S_arxiv_2011_09227
import Mathlib

open OMA.S_arxiv_2011_09227

namespace AC2011b

lemma card_lt (n k : ℕ) (hk : k ≤ n) :
    (∑ i : Fin n, (if i.val < k then (1 : ℝ) else 0)) = k := by
  rw [Fin.sum_univ_eq_sum_range (fun m => if m < k then (1 : ℝ) else 0) n, ← Finset.sum_filter]
  have : (Finset.range n).filter (fun m => m < k) = Finset.range k := by
    ext m; simp; omega
  rw [this]; simp

end AC2011b

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_09227.main := by
  intro k n _ hk hkn x
  set v : Fin n → ℝ := fun j => (x j : ℝ) with hv
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  constructor
  · intro a b hab
    have hne : a ≠ b := by intro h; rw [h] at hab; omega
    have hsq : ∀ i, alpha a b i * alpha a b i = (if i = b then 1 else 0) + (if i = a then 1 else 0) := by
      intro i; unfold alpha
      by_cases h1 : i = b <;> by_cases h2 : i = a
      · exact absurd (h2.symm.trans h1) hne
      · simp [h1, h2, hne.symm]
      · simp [h1, h2, hne]
      · simp [h1, h2]
    have hsum : ∑ i, alpha a b i = 0 := by
      unfold alpha; rw [Finset.sum_sub_distrib]; simp
    have haa : ip k (alpha a b) (alpha a b) = 2 := by
      unfold ip; rw [hsum]; simp only [hsq, Finset.sum_add_distrib]; simp; norm_num
    have hva : ip k v (alpha a b) = v b - v a := by
      unfold ip; rw [hsum]
      simp only [mul_zero, add_zero]
      unfold alpha
      simp [mul_sub, Finset.sum_sub_distrib]
    funext j
    unfold OMA.S_arxiv_2011_09227.refl
    rw [haa, hva]
    unfold alpha
    by_cases hjb : j = b
    · subst hjb; simp [hne.symm, Equiv.swap_apply_right, hv]
    · by_cases hja : j = a
      · subst hja; simp [hne, Equiv.swap_apply_left, hv]
      · simp [hjb, hja, Equiv.swap_apply_of_ne_of_ne hja hjb, hv]
  · set Sl := ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), v i with hSl
    set Sg := ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val), v i with hSg
    have hT : ∑ i, v i = Sl + Sg := by
      rw [hSl, hSg, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.val < k)]
      congr 1
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext i; simp
    have hbsum : ∑ i, beta k (n := n) i = k := by unfold beta; exact AC2011b.card_lt n k (by omega)
    have hbb : ip k (beta k (n := n)) (beta k) = 2 := by
      unfold ip; rw [hbsum]
      have : ∑ i, beta k (n := n) i * beta k i = k := by
        rw [← hbsum]; apply Finset.sum_congr rfl; intro i _; unfold beta; split_ifs <;> simp
      rw [this]; field_simp; ring
    have hvb : ip k v (beta k) = Sl + (2 - (k : ℝ)) / (k : ℝ) ^ 2 * (Sl + Sg) * k := by
      unfold ip; rw [hbsum, hT]
      congr 1
      rw [hSl, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro i _; unfold beta; split_ifs <;> simp
    funext j
    unfold OMA.S_arxiv_2011_09227.refl
    rw [hbb, hvb]
    unfold beta
    have hS : (∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val), (x i : ℝ)) = Sg := rfl
    have hT' : (∑ i, (x i : ℝ)) = Sl + Sg := hT
    rw [hT]
    split_ifs
    · simp only [hv]; field_simp; ring
    · simp [hv]
