import OMAReductions.R_Erdos86_erdos_86_R1_H2_R1

/-! A finite oriented matching and its indexed endpoint map. -/

namespace Erdős86Matching

/-- The endpoint map is injective exactly when an indexed family consists of
loopless edges with pairwise disjoint endpoint sets. -/
theorem endpoint_injective_iff {V ι : Type*} (u v : ι → V) :
    Function.Injective (fun p : Bool × ι => if p.1 then u p.2 else v p.2) ↔
      (∀ i, u i ≠ v i) ∧
      (∀ i j, i ≠ j → Disjoint ({u i, v i} : Set V) ({u j, v j} : Set V)) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i he
      have hh := congrArg Prod.fst (h (a₁ := (true, i)) (a₂ := (false, i)) (by simpa using he))
      simp at hh
    · intro i j hij
      rw [Set.disjoint_left]
      intro x hx hy
      have endpoint (k : ι) (hz : x ∈ ({u k, v k} : Set V)) :
          ∃ a : Bool, (if a then u k else v k) = x := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with hz | hz
        · exact ⟨true, by simpa using hz.symm⟩
        · exact ⟨false, by simpa using hz.symm⟩
      obtain ⟨a, ha⟩ := endpoint i hx
      obtain ⟨b, hb⟩ := endpoint j hy
      exact hij (congrArg Prod.snd (h (a₁ := (a, i)) (a₂ := (b, j)) (ha.trans hb.symm)))
  · rintro ⟨hloop, hdis⟩ ⟨a, i⟩ ⟨b, j⟩ h
    have heq : i = j := by
      by_contra hij
      apply Set.disjoint_left.mp (hdis i j hij)
      · exact (show (if a then u i else v i) ∈ ({u i, v i} : Set V) by cases a <;> simp)
      · change (if a then u i else v i) = (if b then u j else v j) at h
        rw [h]
        cases b <;> simp
    subst j
    cases a <;> cases b <;> simp_all [eq_comm]

end Erdős86Matching

theorem OMA.solution : OMA.R_Erdos86_erdos_86_R1_H2_R1.H1 := by
  intro V M hloop hdis
  classical
  let e : Fin M.card ≃ M := (Fintype.equivFinOfCardEq (Fintype.card_coe M)).symm
  let u : Fin M.card → V := fun j => (e j).val.1
  let v : Fin M.card → V := fun j => (e j).val.2
  refine ⟨u, v, (Erdős86Matching.endpoint_injective_iff u v).2 ⟨?_, ?_⟩, ?_⟩
  · intro j
    exact hloop _ (e j).property
  · intro i j hij
    apply hdis _ (e i).property _ (e j).property
    exact fun h => hij (e.injective (Subtype.ext h))
  · intro j
    simpa only [u, v, Prod.eta] using (e j).property
