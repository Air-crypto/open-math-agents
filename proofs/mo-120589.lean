import OMAStatements.S_mo_120589
import Mathlib

namespace OMA.T120589
open Polynomial

lemma bez (f g : ℤ[X]) (hco : IsCoprime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ))) :
    ∃ (A B : ℤ[X]) (D : ℤ), D ≠ 0 ∧ A * f + B * g = C D := by
  obtain ⟨a, b, hab⟩ := hco
  obtain ⟨b1, hb1, h1⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) a
  obtain ⟨b2, hb2, h2⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) b
  set A' := IsLocalization.integerNormalization (nonZeroDivisors ℤ) a
  set B' := IsLocalization.integerNormalization (nonZeroDivisors ℤ) b
  have hb1' : b1 ≠ 0 := nonZeroDivisors.ne_zero hb1
  have hb2' : b2 ≠ 0 := nonZeroDivisors.ne_zero hb2
  refine ⟨C b2 * A', C b1 * B', b1 * b2, mul_ne_zero hb1' hb2', ?_⟩
  apply Polynomial.map_injective (Int.castRingHom ℚ) (RingHom.injective_int _)
  have e1 : A'.map (Int.castRingHom ℚ) = (b1 : ℚ[X]) * a := by
    have : A'.map (algebraMap ℤ ℚ) = b1 • a := h1
    simpa [zsmul_eq_mul] using this
  have e2 : B'.map (Int.castRingHom ℚ) = (b2 : ℚ[X]) * b := by
    have : B'.map (algebraMap ℤ ℚ) = b2 • b := h2
    simpa [zsmul_eq_mul] using this
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, e1, e2, eq_intCast,
    Int.cast_mul, Polynomial.C_mul, Polynomial.map_intCast]
  have c1 : (C (b1 : ℚ) : ℚ[X]) = (b1 : ℚ[X]) := by simp
  have c2 : (C (b2 : ℚ) : ℚ[X]) = (b2 : ℚ[X]) := by simp
  linear_combination ((b1 : ℚ[X]) * b2) * hab

lemma fin_of (f g : ℤ[X]) (D : ℤ) (hD : D ≠ 0)
    (h : ∀ (p : ℕ) (n : ℤ), (p : ℤ) ∣ f.eval n → (p : ℤ) ∣ g.eval n → (p : ℤ) ∣ D) :
    {p : ℕ | p.Prime ∧ ∃ n : ℤ, (p : ℤ) ∣ f.eval n ∧ (p : ℤ) ∣ g.eval n}.Finite := by
  apply Set.Finite.subset (Nat.divisors D.natAbs).finite_toSet
  rintro p ⟨_, n, h1, h2⟩
  have := h p n h1 h2
  rw [Finset.mem_coe, Nat.mem_divisors]
  exact ⟨Int.natCast_dvd.1 this, Int.natAbs_ne_zero.2 hD⟩

lemma const_case (f g : ℤ[X]) (hf : Irreducible f) (h0 : f.natDegree = 0) :
    {p : ℕ | p.Prime ∧ ∃ n : ℤ, (p : ℤ) ∣ f.eval n ∧ (p : ℤ) ∣ g.eval n}.Finite := by
  have hfc : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero h0
  have hne : f.coeff 0 ≠ 0 := by
    intro h; rw [h, map_zero] at hfc; exact hf.ne_zero hfc
  refine fin_of f g (f.coeff 0) hne ?_
  intro p n h1 _
  rw [hfc] at h1
  simpa using h1

end OMA.T120589

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_120589.main := by
  intro f g hf hg hna
  by_cases hf0 : f.natDegree = 0
  · exact OMA.T120589.const_case f g hf hf0
  by_cases hg0 : g.natDegree = 0
  · have := OMA.T120589.const_case g f hg hg0
    convert this using 2
    ext p
    constructor <;> rintro ⟨hp, n, h1, h2⟩ <;> exact ⟨hp, n, h2, h1⟩
  have hpf := hf.isPrimitive hf0
  have hpg := hg.isPrimitive hg0
  have hf' := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hpf).1 hf
  have hco : IsCoprime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ)) := by
    rw [hf'.coprime_iff_not_dvd]
    intro hd
    rw [← IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast f g hpf] at hd
    exact hna (hf.associated_of_dvd hg hd)
  obtain ⟨A, B, D, hD, hAB⟩ := OMA.T120589.bez f g hco
  refine OMA.T120589.fin_of f g D hD ?_
  intro p n h1 h2
  have := congrArg (eval n) hAB
  simp only [eval_add, eval_mul, eval_C] at this
  rw [← this]
  exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
