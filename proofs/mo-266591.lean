import OMAStatements.S_mo_266591
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_266591.main := by
  classical
  intro V _ _ G _ D v hdeg hreach
  let S : ℕ → Finset V := fun d => Finset.univ.filter (fun w => ∃ p : G.Walk v w, p.length ≤ d)
  have hS : ∀ d, (S d).card ≤ ∑ i ∈ Finset.range (d + 1), 3 ^ i := by
    intro d
    induction d with
    | zero =>
      have : S 0 ⊆ {v} := by
        intro w hw
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        obtain ⟨p, hp⟩ := hw
        have : p.length = 0 := by omega
        have := SimpleGraph.Walk.eq_of_length_eq_zero this
        simp [this.symm]
      simpa using (Finset.card_le_card this).trans (by simp)
    | succ d ih =>
      have hsub : S (d + 1) ⊆ insert v ((S d).biUnion fun u => G.neighborFinset u) := by
        intro w hw
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        obtain ⟨p, hp⟩ := hw
        rw [Finset.mem_insert, Finset.mem_biUnion]
        by_cases hv : w = v
        · exact Or.inl hv
        · right
          have hr := p.reverse
          cases h : p.reverse with
          | nil => exact absurd rfl hv
          | cons hadj q =>
            rename_i u
            refine ⟨u, ?_, by simpa using hadj.symm⟩
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨q.reverse, ?_⟩
            have h1 := congrArg SimpleGraph.Walk.length h
            simp at h1
            simp
            omega
      calc (S (d + 1)).card ≤ (insert v ((S d).biUnion fun u => G.neighborFinset u)).card :=
            Finset.card_le_card hsub
        _ ≤ 1 + ((S d).biUnion fun u => G.neighborFinset u).card := by
            have := Finset.card_insert_le v ((S d).biUnion fun u => G.neighborFinset u)
            omega
        _ ≤ 1 + ∑ u ∈ S d, (G.neighborFinset u).card := by
            have := Finset.card_biUnion_le (s := S d) (t := fun u => G.neighborFinset u)
            omega
        _ ≤ 1 + ∑ u ∈ S d, 3 := by
            have : ∑ u ∈ S d, (G.neighborFinset u).card ≤ ∑ u ∈ S d, 3 :=
              Finset.sum_le_sum fun u _ => by simpa using hdeg u
            omega
        _ = 1 + 3 * (S d).card := by simp [mul_comm]
        _ ≤ 1 + 3 * ∑ i ∈ Finset.range (d + 1), 3 ^ i := by omega
        _ = ∑ i ∈ Finset.range (d + 1 + 1), 3 ^ i := by
            rw [Finset.sum_range_succ' (fun i => 3 ^ i) (d + 1), Finset.mul_sum]
            have : ∀ i ∈ Finset.range (d + 1), 3 * 3 ^ i = 3 ^ (i + 1) := fun i _ => by ring
            rw [Finset.sum_congr rfl this]
            simp [add_comm]
  have hall : (Finset.univ : Finset V) = S D := by
    ext w; simpa [S] using hreach w
  calc Fintype.card V = (Finset.univ : Finset V).card := rfl
    _ = (S D).card := by rw [hall]
    _ ≤ _ := hS D
