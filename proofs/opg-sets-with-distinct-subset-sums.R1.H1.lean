import OMAReductions.R_opg_sets_with_distinct_subset_sums_R1
import Mathlib

namespace CodexDistinctSums

private lemma subset_count {S : Finset ℕ}
    (hd : OMA.S_opg_sets_with_distinct_subset_sums.HasDistinctSubsetSums S) :
    2 ^ S.card ≤ S.sum id + 1 := by
  calc
    2 ^ S.card = S.powerset.card := (Finset.card_powerset S).symm
    _ ≤ (Finset.range (S.sum id + 1)).card := by
      apply Finset.card_le_card_of_injOn (fun A : Finset ℕ => A.sum id)
      · intro A hA
        apply Finset.mem_range.mpr
        exact Nat.lt_succ_of_le (Finset.sum_le_sum_of_subset (Finset.mem_powerset.mp hA))
      · intro A hA B hB h
        exact hd A B (Finset.mem_powerset.mp hA) (Finset.mem_powerset.mp hB) h
    _ = S.sum id + 1 := Finset.card_range _

private theorem total {S : Finset ℕ} (hne : S.Nonempty)
    (hs : ∀ x ∈ S, (S.filter (· < x)).sum id < x) :
    S.sum id < 2*S.max' hne := by
  let m := S.max' hne
  have hm : m ∈ S := Finset.max'_mem _ _
  have he : S.filter (· < m) = S.erase m := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · intro ⟨hx,hl⟩; exact ⟨hl.ne,hx⟩
    · intro ⟨hn,hx⟩; exact ⟨hx,lt_of_le_of_ne (Finset.le_max' _ _ hx) hn⟩
  have hlt := hs m hm
  rw [he] at hlt
  have hsum := Finset.sum_erase_add S id hm
  change (S.erase m).sum id + m = S.sum id at hsum
  change S.sum id < 2*m
  omega

end CodexDistinctSums

theorem OMA.solution : OMA.R_opg_sets_with_distinct_subset_sums_R1.H1 := by
  intro n S hS hd hs
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hne : S.Nonempty
  · have hmn := (Finset.mem_Icc.mp (hS (Finset.max'_mem S hne))).2
    have hn := (Finset.mem_Icc.mp (hS (Finset.max'_mem S hne))).1
    have bound := CodexDistinctSums.subset_count hd
    have hsum := CodexDistinctSums.total hne hs
    have numeric : 2 ^ S.card ≤ 2*n := by omega
    have realBound : (2:ℝ)^S.card ≤ 2*(n:ℝ) := by exact_mod_cast numeric
    have hp : 0 < n := by omega
    have hlog := Real.log_le_log (by positivity) realBound
    rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at hlog
    have hx : (S.card:ℝ)-1 ≤ Real.log n / Real.log 2 := (le_div_iff₀ htwo).2 (by linarith)
    linarith
  · have he := Finset.not_nonempty_iff_eq_empty.mp hne
    subst S
    by_cases hn : n = 0
    · simp [hn]
    · have hl : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
      simpa using (show (0:ℝ) ≤ Real.log n / Real.log 2 + 1 by positivity)
