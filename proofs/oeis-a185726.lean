import OMAStatements.S_oeis_a185726
import Mathlib

/-!
The first five published entries determine the polynomial that remains after
multiplying the generating series by the fourth power of 1−X. The two claimed
identities and a nonzero denominator coefficient bound its degree by four, so a late-starting recurrence allows
no additional coefficients. The resulting quadratic fails the divisibility
test required by the proposed numerator.
-/

open Polynomial Finset.HasAntidiagonal OMA.S_oeis_a185726
open scoped Polynomial PowerSeries

private noncomputable def requiredPolynomial : ℚ[X] :=
  C 2 * X ^ 2 + C (-1) * X + C 1

private theorem first_coefficients (F : PowerSeries ℚ) (hF : ∀ k < 5, PowerSeries.coeff k F = rowData k)
    (S : ℚ[X]) (hS : (annihilator : PowerSeries ℚ)*F=(S : PowerSeries ℚ)) :
    ∀ k < 5, S.coeff k = requiredPolynomial.coeff k := by
  intro k hk
  have h := congrArg (PowerSeries.coeff k) hS.symm
  rw [Polynomial.coeff_coe] at h
  have hexp : (annihilator : PowerSeries ℚ) =
      1 - PowerSeries.C 4 * PowerSeries.X ^ 1 + PowerSeries.C 6 * PowerSeries.X ^ 2 -
        PowerSeries.C 4 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4 := by
    simp [annihilator, map_ofNat]
    ring
  rw [h,hexp]
  simp only [add_mul,sub_mul,one_mul,mul_assoc,map_add,map_sub,
    PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul',
    requiredPolynomial,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
  have data (j : ℕ) (hj : j < 5) : PowerSeries.coeff j F = rowData j := hF j hj
  interval_cases k <;> norm_num [data,rowData]


private theorem annihilator_degree_bound :
    (numerator * annihilator).natDegree ≤ 8 := by
  have h₁ : numerator.natDegree ≤ 4 := by
    exact (natDegree_sub_le _ _).trans (by simp [numerator])
  have h₂ : annihilator.natDegree ≤ 4 := by
    unfold annihilator
    have hbase : ((1 : ℚ[X]) - X).natDegree ≤ 1 :=
      (natDegree_sub_le (1 : ℚ[X]) X).trans (by simp)
    simpa using natDegree_pow_le_of_le 4 hbase
  exact (natDegree_mul_le).trans (Nat.add_le_add h₁ h₂)

private theorem required_not_dvd : ¬ requiredPolynomial ∣ numerator * annihilator := by
  intro h
  let Q : ℚ[X] :=
    C 217 + C (-202)*X + C 132*X^2 + C 24*X^3 + C (-240)*X^4 + C 224*X^5 + C (-64)*X^6
  let R : ℚ[X] := C (-93) * X + C (-89)
  have hR : R = C 128 * (numerator * annihilator) - requiredPolynomial * Q := by
    simp only [Q,R,requiredPolynomial,numerator,annihilator]
    simp only [map_ofNat,map_neg,map_one]
    ring
  have hdiv : requiredPolynomial ∣ R := by
    rw [hR]
    exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_right _ _)
  have hR0 : R ≠ 0 := by
    intro hz
    have hzero := congrArg (fun p : ℚ[X] => p.coeff 1) hz
    norm_num [R] at hzero
  have hsmall := natDegree_le_of_dvd hdiv hR0
  rw [show requiredPolynomial.natDegree=2 from natDegree_quadratic (by norm_num),
    show R.natDegree=1 from natDegree_linear (by norm_num)] at hsmall
  omega

private theorem denominator_coeff_four (F : PowerSeries ℚ)
    (hF : ∀ k < 5, PowerSeries.coeff k F = rowData k)
    (D : ℚ[X]) (hD : (D : PowerSeries ℚ)*F=(numerator : PowerSeries ℚ)) :
    D.coeff 4 = 1 := by
  have e (k : ℕ) :
      ∑ t ∈ antidiagonal k, D.coeff t.1 * PowerSeries.coeff t.2 F =
        numerator.coeff k := by
    have h := congrArg (PowerSeries.coeff k) hD
    simpa only [PowerSeries.coeff_mul,Polynomial.coeff_coe] using h
  have g0 := e 0
  have g1 := e 1
  have g2 := e 2
  have g3 := e 3
  have g4 := e 4
  have h0 := hF 0 (by decide)
  have h1 := hF 1 (by decide)
  have h2 := hF 2 (by decide)
  have h3 := hF 3 (by decide)
  have h4 := hF 4 (by decide)
  norm_num [rowData, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h0 h1 h2 h3 h4
  norm_num [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Finset.sum_range_zero,
    numerator,
    Polynomial.coeff_X_pow,Polynomial.coeff_one,h0,h1,h2,h3,h4,PowerSeries.coeff_zero_eq_constantCoeff_apply]
    at g0 g1 g2 g3 g4
  linarith

/-- No continuation of the first five entries can have both advertised properties,
even when the denominator and the starting index of the recurrence are arbitrary. -/
theorem A185726_no_continuation (F : PowerSeries ℚ) (D S : ℚ[X])
    (hF : ∀ k < 5, PowerSeries.coeff k F = rowData k)
    (hD : (D : PowerSeries ℚ)*F=(numerator : PowerSeries ℚ))
    (hS : (annihilator : PowerSeries ℚ)*F=(S : PowerSeries ℚ)) : False := by
  have hmul : D*S=numerator*annihilator := by
    apply Polynomial.coe_injective ℚ
    push_cast
    rw [← hS]
    rw [show (D : PowerSeries ℚ) * ((annihilator : PowerSeries ℚ) * F) =
      ((D : PowerSeries ℚ) * F) * (annihilator : PowerSeries ℚ) by ring,hD]
  have hD0 : D ≠ 0 := by
    intro hz
    rw [hz] at hD
    have h := congrArg (PowerSeries.coeff 0) hD
    norm_num [numerator,Polynomial.coeff_coe,Polynomial.coeff_X_pow] at h
  have hS0 : S ≠ 0 := by
    intro hz
    have h := first_coefficients F hF S hS 0 (by decide)
    norm_num [hz,requiredPolynomial] at h
  have hDdeg : 4 ≤ D.natDegree :=
    le_natDegree_of_ne_zero (by rw [denominator_coeff_four F hF D hD]; norm_num)
  have hSdeg : S.natDegree ≤ 4 := by
    have h := annihilator_degree_bound
    rw [← hmul,natDegree_mul hD0 hS0] at h
    omega
  have hreq : requiredPolynomial.natDegree ≤ 2 := natDegree_quadratic_le
  have hS_eq : S = requiredPolynomial := by
    ext k
    by_cases hk : k < 5
    · exact first_coefficients F hF S hS k hk
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : S.natDegree < k),
        coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt hreq (show 2 < k by omega))]
  apply required_not_dvd
  exact ⟨D, by simpa only [hS_eq,mul_comm] using hmul.symm⟩


theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a185726.main) := by
  rintro ⟨F,D,S,hF,hD,hS⟩
  exact A185726_no_continuation F D S (fun k hk => hF k (by omega)) hD hS
