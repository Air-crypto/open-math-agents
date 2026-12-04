import OMAStatements.S_mo_377343
import Mathlib

lemma L1 (c x : ℚ) (hx : x = 0 ∨ x = 1) :
    0 ≤ (if 0 < c then c else 0) - c * x ∧
      ((if 0 < c then c else 0) - c * x = 0 → (0 < c → x = 1) ∧ (c < 0 → x = 0)) := by
  rcases hx with rfl | rfl <;> by_cases h : 0 < c <;> by_cases h' : c < 0 <;> simp [h] <;> (try refine ⟨?_, ?_⟩) <;> (try intros) <;> (try linarith)

lemma L2 (c x : ℚ) (hx : x = 0 ∨ x = 1) :
    0 ≤ c * x - (if c < 0 then c else 0) ∧
      (c * x - (if c < 0 then c else 0) = 0 → (c < 0 → x = 1) ∧ (0 < c → x = 0)) := by
  rcases hx with rfl | rfl <;> by_cases h : 0 < c <;> by_cases h' : c < 0 <;> simp [h, h'] <;> (try refine ⟨?_, ?_⟩) <;> (try intros) <;> (try linarith)

theorem OMA.solution : type_of% @OMA.S_mo_377343.main := by
  intro n c x r hx hr
  refine ⟨fun h => ?_, fun h => ?_, fun h0 hc => ?_, fun h0 hc => ?_⟩
  · have hs : ∑ i ∈ Finset.univ.filter (fun i => 0 < c i), c i = ∑ i, (if 0 < c i then c i else 0) := by
      rw [Finset.sum_filter]
    have hz : ∑ i, ((if 0 < c i then c i else 0) - c i * x i) = 0 := by
      rw [Finset.sum_sub_distrib, ← hs, hr, h]; ring
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (L1 (c i) (x i) (hx i)).1)).mp hz
    exact ⟨fun i hi => ((L1 (c i) (x i) (hx i)).2 (this i (Finset.mem_univ i))).1 hi,
      fun i hi => ((L1 (c i) (x i) (hx i)).2 (this i (Finset.mem_univ i))).2 hi⟩
  · have hs : ∑ i ∈ Finset.univ.filter (fun i => c i < 0), c i = ∑ i, (if c i < 0 then c i else 0) := by
      rw [Finset.sum_filter]
    have hz : ∑ i, (c i * x i - (if c i < 0 then c i else 0)) = 0 := by
      rw [Finset.sum_sub_distrib, ← hs, hr, h]; ring
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (L2 (c i) (x i) (hx i)).1)).mp hz
    exact ⟨fun i hi => ((L2 (c i) (x i) (hx i)).2 (this i (Finset.mem_univ i))).1 hi,
      fun i hi => ((L2 (c i) (x i) (hx i)).2 (this i (Finset.mem_univ i))).2 hi⟩
  · have hnn : ∀ i ∈ Finset.univ, 0 ≤ c i * x i := by
      intro i _
      rcases hx i with h | h <;> simp [h, hc i]
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (hr.trans h0)
    intro i hi
    have := this i (Finset.mem_univ i)
    rcases hx i with h | h
    · exact h
    · rw [h] at this; linarith [hc i]
  · have hnn : ∀ i ∈ Finset.univ, 0 ≤ -(c i * x i) := by
      intro i _
      rcases hx i with h | h <;> simp [h, hc i]
    have h0' : ∑ i, -(c i * x i) = 0 := by rw [Finset.sum_neg_distrib, hr, h0]; simp
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0'
    intro i hi
    have := this i (Finset.mem_univ i)
    rcases hx i with h | h
    · exact h
    · rw [h] at this; linarith [hc i]
