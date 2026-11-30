import OMAStatements.S_mo_452206

open OMA.S_mo_452206

namespace PositionWeightedPartitions

variable {R : Type*} [CommSemiring R] (a : ℕ → ℕ → R)

theorem noSlots (M : ℕ) : bounded a 0 M = 1 := by
  classical
  simp [bounded, Antitone, Polynomial.monomial_zero_left]

theorem onlyZero (L : ℕ) : bounded a L 0 = 1 := by
  classical
  have h : (Finset.univ : Finset (Fin L → Fin 1)) = {fun _ => 0} := by
    ext u
    simp [Subsingleton.elim u (fun _ => 0)]
  have hz : Antitone (fun _ : Fin L => (0 : Fin 1)) := antitone_const
  unfold bounded
  rw [h, Finset.filter_singleton, if_pos hz, Finset.sum_singleton]
  simp [partWeight, Polynomial.monomial_zero_left]

theorem peel (L M : ℕ) : bounded a (L + 1) (M + 1) =
    bounded a (L + 1) M +
      Polynomial.monomial (M + 1) (partWeight a 0 (M + 1)) *
        bounded (fun i v => a (i + 1) v) L (M + 1) := by
  classical
  let U := (Finset.univ : Finset (Fin (L + 1) → Fin (M + 2))).filter Antitone
  let low := U.filter (fun u => u 0 ≠ Fin.last (M + 1))
  let high := U.filter (fun u => u 0 = Fin.last (M + 1))
  let wt (u : Fin (L + 1) → Fin (M + 2)) :=
    Polynomial.monomial (∑ i, (u i).val) (∏ i, partWeight a i.val (u i).val)
  have hsplit : bounded a (L + 1) (M + 1) =
      (∑ u ∈ low, wt u) + ∑ u ∈ high, wt u := by
    change (∑ u ∈ U, wt u) = _
    dsimp [low, high]
    simpa only [not_not] using
      (Finset.sum_filter_add_sum_filter_not U (fun u => u 0 ≠ Fin.last (M + 1)) wt).symm
  have hlo : (∑ u ∈ low, wt u) = bounded a (L + 1) M := by
    have small (u : Fin (L + 1) → Fin (M + 2)) (hu : u ∈ low) (i : Fin (L + 1)) :
        (u i).val < M + 1 := by
      have ha : Antitone u := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
      have hn : u 0 ≠ Fin.last (M + 1) := (Finset.mem_filter.mp hu).2
      have h₀ : (u 0).val < M + 1 := by
        by_contra! h₀
        apply hn
        apply Fin.ext
        have h := (u 0).isLt
        change (u 0).val = M + 1
        omega
      exact lt_of_le_of_lt (ha (Fin.zero_le i)) h₀
    unfold bounded
    refine Finset.sum_bij' (fun u hu i => ⟨(u i).val, small u hu i⟩)
      (fun v _ i => (v i).castSucc) ?_ ?_ ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
    · intro v hv
      simp only [low, U, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      refine ⟨hv, ?_⟩
      intro he
      have heval := congrArg Fin.val he
      have h := (v 0).isLt
      change (v 0).val = M + 1 at heval
      omega
    · intro u hu
      rfl
    · intro v hv
      rfl
    · intro u hu
      rfl
  have hhi : (∑ u ∈ high, wt u) =
      Polynomial.monomial (M + 1) (partWeight a 0 (M + 1)) *
        bounded (fun i v => a (i + 1) v) L (M + 1) := by
    unfold bounded
    rw [Finset.mul_sum]
    refine Finset.sum_bij' (fun u _ i => u i.succ)
      (fun v _ => Fin.cons (Fin.last (M + 1)) v) ?_ ?_ ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro i j hij
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2 (Fin.succ_le_succ_iff.mpr hij)
    · intro v hv
      simp only [high, U, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      refine ⟨?_, Fin.cons_zero _ _⟩
      intro i j hij
      cases i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero]
        exact Fin.le_last _
      | succ i =>
        cases j using Fin.cases with
        | zero =>
          have hval : i.val + 1 ≤ 0 := hij
          omega
        | succ j =>
          simpa only [Fin.cons_succ] using hv (Fin.succ_le_succ_iff.mp hij)
    · intro u hu
      funext i
      cases i using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using (Finset.mem_filter.mp hu).2.symm
      | succ i => simp
    · intro v hv
      funext i
      simp
    · intro u hu
      have he : u 0 = Fin.last (M + 1) := (Finset.mem_filter.mp hu).2
      simp only [wt, Fin.sum_univ_succ, Fin.prod_univ_succ,
        Polynomial.monomial_mul_monomial, he]
      rfl
  rw [hsplit, hlo, hhi]

theorem essential (n : ℕ) (p : Nat.Partition n)
    (f : (Σ m : ℕ, Nat.Partition m) → ℕ) :
    ∃ g : (Σ m : ℕ, Nat.Partition m) → ℕ,
      (∀ q, q ≠ ⟨n, p⟩ → g q = f q) ∧ generalCoeff f n < generalCoeff g n := by
  let g : (Σ m : ℕ, Nat.Partition m) → ℕ := fun q =>
    if q = ⟨n, p⟩ then f q + 1 else f q
  refine ⟨g, fun q hq => if_neg hq, ?_⟩
  unfold generalCoeff
  apply Finset.sum_lt_sum
  · intro q _
    have hq : f ⟨n, q⟩ ≤ g ⟨n, q⟩ := by
      dsimp [g]
      split <;> omega
    exact Nat.mul_le_mul_right _ hq
  · refine ⟨p, Finset.mem_univ _, ?_⟩
    have hprod : 0 < (p.parts.map Nat.factorial).prod := by
      apply Multiset.prod_pos
      intro k hk
      obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hk
      exact Nat.factorial_pos j
    apply Nat.mul_lt_mul_of_pos_right _ hprod
    simp [g]

end PositionWeightedPartitions

theorem OMA.solution : type_of% @OMA.S_mo_452206.main := by
  refine ⟨fun n _ p f => PositionWeightedPartitions.essential n p f, ?_⟩
  intro R _ a
  exact ⟨PositionWeightedPartitions.noSlots a, PositionWeightedPartitions.onlyZero a,
    PositionWeightedPartitions.peel a⟩
