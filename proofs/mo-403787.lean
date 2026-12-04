import OMAStatements.S_mo_403787
import Mathlib

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_403787.main := by
  have hC : ∀ (n : ℕ) (p q : MvPolynomial (Fin n) ℂ), p ^ 2 + q ^ 2 = 1 →
      p = C (p.coeff 0) ∧ q = C (q.coeff 0) := by
    intro n p q h
    have hI : (C Complex.I : MvPolynomial (Fin n) ℂ) ^ 2 = -1 := by
      rw [← map_pow]; simp
    have hu : IsUnit (p + C Complex.I * q) :=
      isUnit_iff_exists_inv.2 ⟨p - C Complex.I * q, by linear_combination h - q ^ 2 * hI⟩
    have hu' : IsUnit (p - C Complex.I * q) :=
      isUnit_iff_exists_inv.2 ⟨p + C Complex.I * q, by linear_combination h - q ^ 2 * hI⟩
    obtain ⟨a, -, ha⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
    obtain ⟨b, -, hb⟩ := isUnit_iff_eq_C_of_isReduced.1 hu'
    have two : (C (1 / 2 : ℂ) : MvPolynomial (Fin n) ℂ) * 2 = 1 := by
      rw [show (2 : MvPolynomial (Fin n) ℂ) = C 2 from (map_ofNat C 2).symm, ← map_mul]; norm_num
    have hp : p = C ((a + b) / 2) := by
      have : (C ((a + b) / 2) : MvPolynomial (Fin n) ℂ) = C (1 / 2) * (C a + C b) := by
        rw [← map_add, ← map_mul]; congr 1; ring
      rw [this, ← ha, ← hb]
      linear_combination (-p) * two
    have hiq : C Complex.I * q = C ((a - b) / 2) := by
      have : (C ((a - b) / 2) : MvPolynomial (Fin n) ℂ) = C (1 / 2) * (C a - C b) := by
        rw [← map_sub, ← map_mul]; congr 1; ring
      rw [this, ← ha, ← hb]
      linear_combination (-(C Complex.I * q)) * two
    have hq : q = C ((a - b) / (2 * Complex.I)) := by
      have hI1 : (C Complex.I⁻¹ : MvPolynomial (Fin n) ℂ) * C Complex.I = 1 := by
        rw [← map_mul]; simp
      calc q = C Complex.I⁻¹ * (C Complex.I * q) := by rw [← mul_assoc, hI1, one_mul]
        _ = _ := by rw [hiq, ← map_mul]; congr 1; field_simp
    refine ⟨?_, ?_⟩
    · rw [hp]; simp
    · rw [hq]; simp
  refine ⟨hC, ?_⟩
  intro n p q h
  have h' := hC n (MvPolynomial.map Complex.ofRealHom p) (MvPolynomial.map Complex.ofRealHom q) (by
    rw [← map_pow, ← map_pow, ← map_add, h, map_one])
  have inj : Function.Injective (MvPolynomial.map (σ := Fin n) Complex.ofRealHom) :=
    MvPolynomial.map_injective _ Complex.ofReal_injective
  refine ⟨inj ?_, inj ?_⟩
  · rw [h'.1]; simp [MvPolynomial.coeff_map]
  · rw [h'.2]; simp [MvPolynomial.coeff_map]
