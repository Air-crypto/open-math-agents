import OMAStatements.S_mo_262348
import Mathlib

open OMA.S_mo_262348 Matrix

namespace MO262348

lemma unip (A : Matrix (Fin 2) (Fin 2) ℂ) (hdet : A.det = 1) (v : Fin 2 → ℂ) (hv : v ≠ 0)
    (hAv : A *ᵥ v = v) : (A - 1) * (A - 1) = 0 := by
  have hk : (A - 1).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    exact ⟨v, hv, by rw [Matrix.sub_mulVec, hAv, Matrix.one_mulVec, sub_self]⟩
  rw [Matrix.det_fin_two] at hdet hk
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), sub_zero] at hk
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply]
  · linear_combination (-(A 0 0 - 1) - 1) * hk + (A 0 0 - 1) * hdet
  · linear_combination (-(A 0 1)) * hk + (A 0 1) * hdet
  · linear_combination (-(A 1 0)) * hk + (A 1 0) * hdet
  · linear_combination (-(A 1 1 - 1) - 1) * hk + (A 1 1 - 1) * hdet

lemma pow_unip (N : Matrix (Fin 2) (Fin 2) ℂ) (hN : N * N = 0) (n : ℕ) :
    (1 + N) ^ n = 1 + (n : ℂ) • N := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    simp only [add_mul, one_mul, mul_add, mul_one, Matrix.smul_mul, hN, smul_zero, add_zero]
    push_cast
    rw [add_smul, one_smul]; abel

end MO262348

open MO262348 in
theorem OMA.solution : type_of% @OMA.S_mo_262348.main := by
  rintro G hfin hG ⟨S, hS, hcl⟩
  have hne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, Subgroup.closure_empty] at hcl
    exact hG hcl.symm
  obtain ⟨s, hs⟩ := hne
  have hsG : s ∈ G := hcl ▸ Subgroup.subset_closure hs
  obtain ⟨hs1, v, hv, hsv⟩ := hS s hs
  set A : Matrix (Fin 2) (Fin 2) ℂ := (s : Matrix (Fin 2) (Fin 2) ℂ) with hA
  have hdet : A.det = 1 := s.2
  have hN := unip A hdet v hv hsv
  have hfo : IsOfFinOrder (⟨s, hsG⟩ : G) := isOfFinOrder_of_finite _
  have hpos : 0 < orderOf s := by
    rw [← Subgroup.orderOf_mk s hsG]; exact hfo.orderOf_pos
  have hpow : A ^ orderOf s = 1 := by
    rw [hA, ← Matrix.SpecialLinearGroup.coe_pow, pow_orderOf_eq_one, Matrix.SpecialLinearGroup.coe_one]
  have h3 := pow_unip (A - 1) hN (orderOf s)
  rw [add_sub_cancel, hpow] at h3
  have hz : ((orderOf s : ℕ) : ℂ) • (A - 1) = 0 := by
    have := congrArg (fun M => M - 1) h3
    simpa using this.symm
  have hn0 : ((orderOf s : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hA1 : A - 1 = 0 := (smul_eq_zero.mp hz).resolve_left hn0
  apply hs1
  ext i j
  have := congrFun (congrFun hA1 i) j
  simp only [Matrix.sub_apply, Matrix.zero_apply, sub_eq_zero] at this
  simpa [hA] using this
