import OMAStatements.S_arxiv_1906_02623
import Mathlib

namespace AC1906

open Finset

lemma vand (i j n : ℕ) (hj : j + 1 ≤ n) :
    (i + 1 + j).choose (i + 1) = ∑ a ∈ range n, i.choose a * (j + 1).choose (a + 1) := by
  have h1 : (i + 1 + j).choose (i + 1) = (i + (j + 1)).choose j := by
    rw [show i + 1 + j = i + (j + 1) by ring]
    exact Nat.choose_symm_of_eq_add (by ring)
  rw [h1, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => i.choose a * (j + 1).choose b)]
  have h2 : ∀ a ∈ range (j + 1), i.choose a * (j + 1).choose (j - a)
      = i.choose a * (j + 1).choose (a + 1) := by
    intro a ha
    have ha' : a ≤ j := Nat.lt_succ_iff.mp (mem_range.mp ha)
    congr 1
    exact Nat.choose_symm_of_eq_add (by omega)
  rw [Finset.sum_congr rfl h2]
  apply Finset.sum_subset (range_subset_range.mpr hj)
  intro a _ ha
  have : j + 1 < a + 1 := by simp at ha; omega
  simp [Nat.choose_eq_zero_of_lt this]

end AC1906

open AC1906 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1906_02623.main := by
  intro n _
  let L : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i k => ((i : ℕ).choose (k : ℕ) : ℤ)
  let V : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun k j => (((j : ℕ) + 1).choose ((k : ℕ) + 1) : ℤ)
  have hfac : OMA.S_arxiv_1906_02623.binomMatrix n = L * V := by
    ext i j
    simp only [OMA.S_arxiv_1906_02623.binomMatrix, Matrix.mul_apply, L, V, Matrix.of_apply]
    rw [vand i j n (by omega)]
    push_cast
    rw [Fin.sum_univ_eq_sum_range (fun a => ((i : ℕ).choose a : ℤ) * (((j : ℕ) + 1).choose (a + 1) : ℤ))]
  have hL : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · apply Finset.prod_eq_one; intro i _; simp [L]
    · intro i k hik
      simp only [L, Matrix.of_apply]
      have : (i : ℕ) < k := by simpa using hik
      simp [Nat.choose_eq_zero_of_lt this]
  have hV : V.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · apply Finset.prod_eq_one; intro i _; simp [V]
    · intro k j hkj
      simp only [V, Matrix.of_apply]
      have : (j : ℕ) + 1 < (k : ℕ) + 1 := by simpa using hkj
      simp [Nat.choose_eq_zero_of_lt this]
  rw [hfac, Matrix.det_mul, hL, hV, mul_one]
