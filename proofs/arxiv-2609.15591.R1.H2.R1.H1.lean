import OMAReductions.R_arxiv_2609_15591_R1_H2_R1

namespace OMA.R_arxiv_2609_15591_R1_H2_R1

open OMA.S_arxiv_2609_15591 Module.End

/-- For real eigenvalues above a nonnegative threshold, the square bound and
the two-sided bound are equivalent even without self-adjointness. -/
theorem eigenvalue_square_bound_iff {M : Type*} [AddCommGroup M] [Module ℝ M]
    (A : Module.End ℝ M) {c : ℝ} (hc : 0 ≤ c) :
    (∀ ν : ℝ, (A ^ 2).HasEigenvalue ν → ν ≤ c ^ 2) ↔
      (∀ μ : ℝ, A.HasEigenvalue μ → |μ| ≤ c) := by
  constructor
  · intro h μ hμ
    exact abs_le_of_sq_le_sq (h _ (hμ.pow 2)) hc
  · intro h ν hν
    by_cases hn : ν ≤ 0
    · exact hn.trans (sq_nonneg c)
    let r := Real.sqrt ν
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    have hrsq : r ^ 2 = ν := Real.sq_sqrt (le_of_not_ge hn)
    obtain ⟨x, hx⟩ := hν.exists_hasEigenvector
    have hxx : A (A x) = ν • x := by
      simpa only [pow_two, Module.End.mul_apply] using hx.apply_eq_smul
    have he : A.HasEigenvalue r ∨ A.HasEigenvalue (-r) := by
      by_cases hw : A x + r • x = 0
      · right
        apply hasEigenvalue_of_hasEigenvector (x := x)
        refine ⟨mem_eigenspace_iff.mpr ?_, hx.2⟩
        calc
          A x = -(r • x) := eq_neg_of_add_eq_zero_left hw
          _ = (-r) • x := (neg_smul r x).symm
      · left
        apply hasEigenvalue_of_hasEigenvector (x := A x + r • x)
        refine ⟨mem_eigenspace_iff.mpr ?_, hw⟩
        calc
          A (A x + r • x) = ν • x + r • A x := by rw [map_add, map_smul, hxx]
          _ = r • (A x + r • x) := by rw [smul_add, smul_smul, ← pow_two, hrsq, add_comm]
    have hrc : r ≤ c := by
      rcases he with hpos | hneg
      · simpa only [abs_of_nonneg hr] using h r hpos
      · simpa only [abs_neg, abs_of_nonneg hr] using h (-r) hneg
    rw [← hrsq, sq_le_sq]
    simpa only [abs_of_nonneg hr, abs_of_nonneg hc] using hrc

end OMA.R_arxiv_2609_15591_R1_H2_R1

open OMA.R_arxiv_2609_15591_R1_H2_R1

theorem OMA.solution : OMA.R_arxiv_2609_15591_R1_H2_R1.H1 := by
  intro h d hd V hf hdec G hAdj hG hnb
  obtain ⟨σ, hσ, hs⟩ := h d hd V G hG hnb
  have hnonneg : 0 ≤ (d : ℝ) - 1 := by
    have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hsquare : (2 * Real.sqrt ((d : ℝ) - 1)) ^ 2 = 4 * ((d : ℝ) - 1) := by
    rw [mul_pow, Real.sq_sqrt hnonneg]
    norm_num
  refine ⟨σ, hσ, (eigenvalue_square_bound_iff _ (by positivity)).mp ?_⟩
  simpa only [hsquare] using hs
