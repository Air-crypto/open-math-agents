import OMAStatements.S_mo_348612
import Mathlib

open OMA.S_mo_348612

namespace HS348

lemma coeff_e (g x : Equiv.Perm (Fin 3)) : (e g).coeff x = if g = x then 1 else 0 := by
  simp [e, Finsupp.single_apply]

lemma coeff_t (x : Equiv.Perm (Fin 3)) : t.coeff x =
    (if Equiv.swap 0 1 = x then 1 else 0) + (if Equiv.swap 1 2 = x then 1 else 0)
      + (if Equiv.swap 2 0 = x then 1 else 0) := by
  show (e _ + e _ + e _).coeff x = _
  simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_e]

lemma coeff_comb (a b c d : ℂ) (x : Equiv.Perm (Fin 3)) :
    (a • e 1 + b • e σ + c • e (σ * σ) + d • t).coeff x =
      a * (if (1 : Equiv.Perm (Fin 3)) = x then 1 else 0) + b * (if σ = x then 1 else 0)
        + c * (if σ * σ = x then 1 else 0)
        + d * ((if Equiv.swap 0 1 = x then 1 else 0) + (if Equiv.swap 1 2 = x then 1 else 0)
          + (if Equiv.swap 2 0 = x then 1 else 0)) := by
  simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_smul_apply, coeff_e, coeff_t, smul_eq_mul]

lemma cases6 (g : Equiv.Perm (Fin 3)) : g = 1 ∨ g = σ ∨ g = σ * σ ∨ g = Equiv.swap 0 1 ∨
    g = Equiv.swap 1 2 ∨ g = Equiv.swap 2 0 := by
  revert g; decide

lemma ne_01 : ((1 : Equiv.Perm (Fin 3))) ≠ (σ) := by decide
lemma ne_02 : ((1 : Equiv.Perm (Fin 3))) ≠ (σ * σ) := by decide
lemma ne_03 : ((1 : Equiv.Perm (Fin 3))) ≠ (Equiv.swap (0:Fin 3) 1) := by decide
lemma ne_04 : ((1 : Equiv.Perm (Fin 3))) ≠ (Equiv.swap (1:Fin 3) 2) := by decide
lemma ne_05 : ((1 : Equiv.Perm (Fin 3))) ≠ (Equiv.swap (2:Fin 3) 0) := by decide
lemma ne_10 : (σ) ≠ ((1 : Equiv.Perm (Fin 3))) := by decide
lemma ne_12 : (σ) ≠ (σ * σ) := by decide
lemma ne_13 : (σ) ≠ (Equiv.swap (0:Fin 3) 1) := by decide
lemma ne_14 : (σ) ≠ (Equiv.swap (1:Fin 3) 2) := by decide
lemma ne_15 : (σ) ≠ (Equiv.swap (2:Fin 3) 0) := by decide
lemma ne_20 : (σ * σ) ≠ ((1 : Equiv.Perm (Fin 3))) := by decide
lemma ne_21 : (σ * σ) ≠ (σ) := by decide
lemma ne_23 : (σ * σ) ≠ (Equiv.swap (0:Fin 3) 1) := by decide
lemma ne_24 : (σ * σ) ≠ (Equiv.swap (1:Fin 3) 2) := by decide
lemma ne_25 : (σ * σ) ≠ (Equiv.swap (2:Fin 3) 0) := by decide
lemma ne_30 : (Equiv.swap (0:Fin 3) 1) ≠ ((1 : Equiv.Perm (Fin 3))) := by decide
lemma ne_31 : (Equiv.swap (0:Fin 3) 1) ≠ (σ) := by decide
lemma ne_32 : (Equiv.swap (0:Fin 3) 1) ≠ (σ * σ) := by decide
lemma ne_34 : (Equiv.swap (0:Fin 3) 1) ≠ (Equiv.swap (1:Fin 3) 2) := by decide
lemma ne_35 : (Equiv.swap (0:Fin 3) 1) ≠ (Equiv.swap (2:Fin 3) 0) := by decide
lemma ne_40 : (Equiv.swap (1:Fin 3) 2) ≠ ((1 : Equiv.Perm (Fin 3))) := by decide
lemma ne_41 : (Equiv.swap (1:Fin 3) 2) ≠ (σ) := by decide
lemma ne_42 : (Equiv.swap (1:Fin 3) 2) ≠ (σ * σ) := by decide
lemma ne_43 : (Equiv.swap (1:Fin 3) 2) ≠ (Equiv.swap (0:Fin 3) 1) := by decide
lemma ne_45 : (Equiv.swap (1:Fin 3) 2) ≠ (Equiv.swap (2:Fin 3) 0) := by decide
lemma ne_50 : (Equiv.swap (2:Fin 3) 0) ≠ ((1 : Equiv.Perm (Fin 3))) := by decide
lemma ne_51 : (Equiv.swap (2:Fin 3) 0) ≠ (σ) := by decide
lemma ne_52 : (Equiv.swap (2:Fin 3) 0) ≠ (σ * σ) := by decide
lemma ne_53 : (Equiv.swap (2:Fin 3) 0) ≠ (Equiv.swap (0:Fin 3) 1) := by decide
lemma ne_54 : (Equiv.swap (2:Fin 3) 0) ≠ (Equiv.swap (1:Fin 3) 2) := by decide

lemma conj1 : σ * Equiv.swap 0 1 * σ⁻¹ = Equiv.swap 1 2 := by decide
lemma conj2 : σ * Equiv.swap 1 2 * σ⁻¹ = Equiv.swap 2 0 := by decide

lemma sc1 : MonoidAlgebra.single (σ * Equiv.swap (0 : Fin 3) 1) (1:ℂ) = MonoidAlgebra.single (Equiv.swap (1 : Fin 3) 2 * σ) (1:ℂ) := by
  congr 1; decide
lemma sc2 : MonoidAlgebra.single (σ * Equiv.swap (1 : Fin 3) 2) (1:ℂ) = MonoidAlgebra.single (Equiv.swap (2 : Fin 3) 0 * σ) (1:ℂ) := by
  congr 1; decide
lemma sc3 : MonoidAlgebra.single (σ * Equiv.swap (2 : Fin 3) 0) (1:ℂ) = MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1 * σ) (1:ℂ) := by
  congr 1; decide

lemma comm_iff (f : MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) :
    e σ * f = f * e σ ↔ ∀ a, f.coeff a = f.coeff (σ * a * σ⁻¹) := by
  constructor
  · intro h a
    have := congrArg (fun y => MonoidAlgebra.coeff y (σ * a)) h
    simpa [e, MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_mul_single_apply] using this
  · intro h
    ext x
    have := h (σ⁻¹ * x)
    simpa [e, MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_mul_single_apply, mul_assoc] using this

end HS348

theorem OMA.solution : type_of% @OMA.S_mo_348612.main := by
  refine ⟨?_, ?_⟩
  · intro f
    rw [HS348.comm_iff]
    constructor
    · intro key
      have k1 := key (Equiv.swap 0 1)
      have k2 := key (Equiv.swap 1 2)
      rw [HS348.conj1] at k1
      rw [HS348.conj2] at k2
      clear key
      have eq : f = f.coeff 1 • e 1 + f.coeff σ • e σ + f.coeff (σ * σ) • e (σ * σ) +
          f.coeff (Equiv.swap 0 1) • t := by
        ext g
        rw [HS348.coeff_comb]
        rcases HS348.cases6 g with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [HS348.ne_01,HS348.ne_02,HS348.ne_03,HS348.ne_04,HS348.ne_05,HS348.ne_10,HS348.ne_12,HS348.ne_13,HS348.ne_14,HS348.ne_15,HS348.ne_20,HS348.ne_21,HS348.ne_23,HS348.ne_24,HS348.ne_25,HS348.ne_30,HS348.ne_31,HS348.ne_32,HS348.ne_34,HS348.ne_35,HS348.ne_40,HS348.ne_41,HS348.ne_42,HS348.ne_43,HS348.ne_45,HS348.ne_50,HS348.ne_51,HS348.ne_52,HS348.ne_53,HS348.ne_54, k1, k2]
      rw [eq]
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
      all_goals refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      all_goals simp
    · intro hf
      let K : Submodule ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) :=
        LinearMap.ker (LinearMap.mulLeft ℂ (e σ) - LinearMap.mulRight ℂ (e σ))
      have hK : Submodule.span ℂ {e 1, e σ, e (σ * σ), t} ≤ K := by
        rw [Submodule.span_le]
        intro y hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        simp only [K, SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.mulLeft_apply,
          LinearMap.mulRight_apply, sub_eq_zero]
        rcases hy with rfl | rfl | rfl | rfl
        · simp [e, MonoidAlgebra.single_mul_single]
        · rfl
        · simp [e, MonoidAlgebra.single_mul_single, mul_assoc]
        · simp only [t, mul_add, add_mul, e, MonoidAlgebra.single_mul_single, one_mul]
          rw [HS348.sc1, HS348.sc2, HS348.sc3]
          abel
      have := hK hf
      simp only [K, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.mulLeft_apply,
          LinearMap.mulRight_apply, sub_eq_zero] at this
      exact (HS348.comm_iff f).mp this
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have h4 : g 0 • e 1 + g 1 • e σ + g 2 • e (σ * σ) + g 3 • t = 0 := by
      rw [Fin.sum_univ_four] at hg; exact hg
    have h3 : ∀ x : Equiv.Perm (Fin 3), (g 0 • e 1 + g 1 • e σ + g 2 • e (σ * σ) + g 3 • t).coeff x = 0 := by
      intro x; rw [h4]; rfl
    have c0 := h3 1
    have c1 := h3 σ
    have c2 := h3 (σ * σ)
    have c3 := h3 (Equiv.swap 0 1)
    rw [HS348.coeff_comb] at c0 c1 c2 c3
    simp [HS348.ne_01,HS348.ne_02,HS348.ne_03,HS348.ne_04,HS348.ne_05,HS348.ne_10,HS348.ne_12,HS348.ne_13,HS348.ne_14,HS348.ne_15,HS348.ne_20,HS348.ne_21,HS348.ne_23,HS348.ne_24,HS348.ne_25,HS348.ne_30,HS348.ne_31,HS348.ne_32,HS348.ne_34,HS348.ne_35,HS348.ne_40,HS348.ne_41,HS348.ne_42,HS348.ne_43,HS348.ne_45,HS348.ne_50,HS348.ne_51,HS348.ne_52,HS348.ne_53,HS348.ne_54] at c0 c1 c2 c3
    intro i
    fin_cases i <;> simp [*]
