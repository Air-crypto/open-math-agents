import OMAStatements.S_arxiv_2302_09354
import Mathlib

namespace AC2302

open Finset OMA.S_arxiv_2302_09354

lemma qint_eq (m : ℕ) : qint m =
    algebraMap (Polynomial ℚ) (RatFunc ℚ) (∑ i ∈ range m, Polynomial.X ^ i) := by
  unfold qint
  simp [map_sum, map_pow, RatFunc.algebraMap_X]

lemma qint_ne (m : ℕ) : qint (m + 1) ≠ 0 := by
  rw [qint_eq]
  intro h
  have h0 : (∑ i ∈ range (m + 1), (Polynomial.X : Polynomial ℚ) ^ i) = 0 :=
    (RatFunc.algebraMap_injective ℚ) (by rw [h, map_zero])
  have h1 := congrArg (Polynomial.eval 1) h0
  simp [Polynomial.eval_finsetSum] at h1
  linarith

lemma qfact_ne (m : ℕ) : qfact m ≠ 0 := by
  unfold qfact
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => qint_ne i)

lemma qfact_zero : qfact 0 = 1 := by simp [qfact]

lemma telescope (f : ℕ → RatFunc ℚ) (hf : ∀ k, f k ≠ 0) (m : ℕ) :
    ∏ k ∈ range m, f (k + 1) / f k = f m / f 0 := by
  induction m with
  | zero => simp [div_self (hf 0)]
  | succ m ih =>
    rw [prod_range_succ, ih]
    field_simp [hf m, hf 0]

/-- closed form: gaussProd n j = [Σ j]! / ∏ [j k]! -/
lemma closed (n : ℕ) (j : Fin n → ℕ) :
    gaussProd n j = qfact (∑ i, j i) / ∏ k, qfact (j k) := by
  let jj : ℕ → ℕ := fun m => if h : m < n then j ⟨m, h⟩ else 0
  let Q : ℕ → ℕ := fun m => ∑ i ∈ range m, jj i
  have hP : ∀ k : Fin n, (∑ i ∈ Finset.univ.filter (fun i => i ≤ k), j i) = Q (k + 1) := by
    intro k
    rw [Finset.sum_filter]
    have e1 : (∑ i : Fin n, if i ≤ k then j i else 0)
        = ∑ i : Fin n, (fun m : ℕ => if m ≤ (k : ℕ) then jj m else 0) (i : ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [jj, dif_pos i.isLt, Fin.le_def, Fin.eta]
    rw [e1, Fin.sum_univ_eq_sum_range (fun m : ℕ => if m ≤ (k : ℕ) then jj m else 0) n,
      ← Finset.sum_filter]
    have : (range n).filter (fun m => m ≤ (k : ℕ)) = range ((k : ℕ) + 1) := by
      ext m; simp; omega
    rw [this]
  have hQ : ∀ k : Fin n, Q (k + 1) - j k = Q k := by
    intro k
    simp only [Q, sum_range_succ, jj, dif_pos k.isLt, Fin.eta]
    omega
  have hQn : Q n = ∑ i, j i := by
    simp only [Q]
    rw [← Fin.sum_univ_eq_sum_range (fun m => jj m) n]
    apply Finset.sum_congr rfl
    intro i _; simp [jj, i.isLt]
  unfold gaussProd gauss
  have step : ∀ k : Fin n,
      qfact (∑ i ∈ Finset.univ.filter (fun i => i ≤ k), j i) /
        (qfact (j k) * qfact ((∑ i ∈ Finset.univ.filter (fun i => i ≤ k), j i) - j k))
      = (qfact (Q (k + 1)) / qfact (Q k)) / qfact (j k) := by
    intro k
    rw [hP k, hQ k]
    field_simp [qfact_ne]
  rw [Finset.prod_congr rfl (fun k _ => step k), Finset.prod_div_distrib]
  rw [Fin.prod_univ_eq_prod_range (fun k => qfact (Q (k + 1)) / qfact (Q k)) n]
  rw [telescope (fun m => qfact (Q m)) (fun m => qfact_ne _) n, hQn]
  simp [Q, qfact_zero]

end AC2302

open AC2302 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_09354.main := by
  intro n j ω
  rw [closed, closed]
  congr 1
  · congr 1
    exact (Equiv.sum_comp ω j).symm
  · exact (Equiv.prod_comp ω (fun k => OMA.S_arxiv_2302_09354.qfact (j k))).symm
