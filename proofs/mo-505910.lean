import OMAStatements.S_mo_505910
import Mathlib

namespace MO505910

open OMA.S_mo_505910 MvPowerSeries

lemma d0x : pderiv ℂ 0 x = 1 := pderiv_X_self
lemma d1y : pderiv ℂ 1 y = 1 := pderiv_X_self
lemma d1x : pderiv ℂ 1 x = 0 := pderiv_X_of_ne (by decide)
lemma d0y : pderiv ℂ 0 y = 0 := pderiv_X_of_ne (by decide)

lemma m12 : minor (x ^ 2) (y ^ 2) = 4 * x * y := by
  unfold minor
  simp only [pderiv_pow, d0x, d1y, d1x, d0y]
  push_cast; ring

lemma m13 : minor (x ^ 2) (x * y ^ 2) = 4 * x ^ 2 * y := by
  unfold minor
  simp only [Derivation.leibniz, pderiv_pow, d0x, d1y, d1x, d0y, smul_eq_mul]
  push_cast; ring

lemma m23 : minor (y ^ 2) (x * y ^ 2) = -2 * y ^ 3 := by
  unfold minor
  simp only [Derivation.leibniz, pderiv_pow, d0x, d1y, d1x, d0y, smul_eq_mul]
  push_cast; ring

lemma jac2 : Jac ![x ^ 2, y ^ 2] = Ideal.span {4 * x * y} := by
  unfold Jac
  congr 1
  ext p
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, j, hij, rfl⟩
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    exact m12
  · rintro rfl
    exact ⟨0, 1, by decide, by simp [m12]⟩

lemma jac3 : Jac ![x ^ 2, y ^ 2, x * y ^ 2] = Ideal.span {4 * x * y, 4 * x ^ 2 * y, -2 * y ^ 3} := by
  unfold Jac
  congr 1
  ext p
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, j, hij, rfl⟩
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · exact Or.inl m12
    · exact Or.inr (Or.inl m13)
    · exact Or.inr (Or.inr (by rw [m23]; ring))
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, 1, by decide, by simp [m12]⟩
    · exact ⟨0, 2, by decide, by simp [m13]⟩
    · exact ⟨1, 2, by decide, by simp [m23]⟩

lemma not_mem : (-2 * y ^ 3 : R) ∉ Ideal.span {4 * x * y} := by
  intro h
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h
  have e : c * (4 * x * y) = monomial (Finsupp.single (0 : Fin 2) 1) (1 : ℂ) * (4 * y * c) := by
    rw [← X_def]; ring
  have hco := congrArg (coeff (Finsupp.single (1 : Fin 2) 3)) hc
  rw [e, coeff_monomial_mul, if_neg (by simp [Finsupp.single_le_iff])] at hco
  have h3 : coeff (Finsupp.single (1 : Fin 2) 3) (y ^ 3) = (1 : ℂ) := by
    rw [X_pow_eq, coeff_monomial_same]
  have h4 : (-2 * y ^ 3 : R) = -(y ^ 3 + y ^ 3) := by ring
  rw [h4, map_neg, map_add, h3] at hco
  norm_num at hco

end MO505910

open MO505910 OMA.S_mo_505910 in
theorem OMA.solution : type_of% @OMA.S_mo_505910.main := by
  refine ⟨?_, jac2, jac3, ?_⟩
  · apply le_antisymm
    · apply Ideal.span_mono; intro p hp; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢; tauto
    · rw [Ideal.span_le]
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
      · exact Ideal.mul_mem_left _ x (Ideal.subset_span (by simp))
  · rw [jac2, jac3, lt_iff_le_and_ne]
    constructor
    · apply Ideal.span_mono; intro p hp; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢; tauto
    · intro h
      apply not_mem
      rw [h]
      exact Ideal.subset_span (by simp)
