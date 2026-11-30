import OMAStatements.S_opg_strong_5_cycle_double_cover_conjecture
import Mathlib

/-!
# Four-cuts traversed by the prescribed circuit in the strong 5CDC conjecture

When all four edges of a nontrivial four-cut belong to the prescribed circuit,
the two smaller closures provide compatible boundary profiles. For each side
and each alternate pairing, use both direct edges and a two-vertex cap.
The two closure types supply complementary matching constraints. A permutation
of the nonprescribed colors then permits gluing.
-/

namespace OMA.R_opg_strong_5_cycle_double_cover_conjecture_R1

open OMA.S_opg_strong_5_cycle_double_cover_conjecture (Bridgeless IsCircuit)

/-- The index of a matching of four boundary ports specifies the partner of port zero. -/
private def Paired (p : Fin 3) (s : Fin 4 → Fin 4) : Prop :=
  if p = 0 then (s 0 = s 1 ∧ s 2 = s 3)
  else if p = 1 then (s 0 = s 2 ∧ s 1 = s 3)
  else (s 0 = s 3 ∧ s 1 = s 2)

private instance (p : Fin 3) (s : Fin 4 → Fin 4) : Decidable (Paired p s) := by
  unfold Paired
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- An even boundary word has a matching on which the colors agree. -/
private theorem even_boundary_has_pairing :
    ∀ s : Fin 4 → Fin 4, (∀ c, Even (Finset.univ.filter (fun i => s i = c)).card) →
      ∃ p, Paired p s := by
  decide

private theorem third_pairing : ∀ p q : Fin 3, p ≠ q →
    ∃ r : Fin 3, r ≠ p ∧ r ≠ q ∧ ∀ j : Fin 3, j ≠ p → j ≠ r → j = q := by
  decide

/-- Color labels agree up to renaming precisely on the uniform profile or a
proper matching profile. -/
private theorem matched_nondegenerate_rename :
    ∀ (p : Fin 3) (s t : Fin 4 → Fin 4),
      Paired p s → Paired p t → ¬ (∀ i, s i = s 0) → ¬ (∀ i, t i = t 0) →
      ∃ σ : Equiv.Perm (Fin 4), (∀ i, σ (t i) = s i) := by
  intro p s t hs ht hsn htn
  let u : Fin 4 := if p = 0 then 2 else 1
  have hst : s u ≠ s 0 := by
    intro he
    apply hsn
    fin_cases p <;> simp [Paired] at hs <;> simp [u] at he <;>
      intro i <;> fin_cases i <;> simp_all <;> aesop
  have htt : t u ≠ t 0 := by
    intro he
    apply htn
    fin_cases p <;> simp [Paired] at ht <;> simp [u] at he <;>
      intro i <;> fin_cases i <;> simp_all <;> aesop
  let τ := Equiv.swap (t 0) (s 0)
  have hτ : τ (t 0) = s 0 := Equiv.swap_apply_left _ _
  have hu : τ (t u) ≠ s 0 := by
    rw [← hτ]
    exact fun he => htt (τ.injective he)
  let σ := (Equiv.swap (τ (t u)) (s u))
  have hσ : σ (s 0) = s 0 := Equiv.swap_apply_of_ne_of_ne hu.symm hst.symm
  have hσu : σ (τ (t u)) = s u := Equiv.swap_apply_left _ _
  refine ⟨τ.trans σ, ?_⟩
  have h0 : (τ.trans σ) (t 0) = s 0 := by simpa [Equiv.trans_apply, hτ] using hσ
  have h1 : (τ.trans σ) (t u) = s u := hσu
  fin_cases p <;> simp [Paired] at hs ht <;> simp [u] at h1 <;>
    intro i <;> fin_cases i <;> simp_all

private theorem uniform_rename (s t : Fin 4 → Fin 4) (hs : ∀ i, s i = s 0)
    (ht : ∀ i, t i = t 0) : ∃ σ : Equiv.Perm (Fin 4), ∀ i, σ (t i) = s i :=
  ⟨Equiv.swap (t 0) (s 0), fun i => (congrArg _ (ht i)).trans
    ((Equiv.swap_apply_left _ _).trans (hs i).symm)⟩

private theorem profile_intersection
    (p q : Fin 3) (hpq : p ≠ q) (A B : Option (Fin 3) → Prop)
    (hA : ∀ a, a ≠ p → A none ∨ A (some a))
    (hB : ∀ b, b ≠ q → B none ∨ B (some b))
    (kA : ∀ a, a ≠ p → ∃ a', a' ≠ a ∧ A (some a'))
    (kB : ∀ b, b ≠ q → ∃ b', b' ≠ b ∧ B (some b')) :
    ∃ i, A i ∧ B i := by
  classical
  have alt (r : Fin 3) (T : Option (Fin 3) → Prop)
      (h : ∀ a, a ≠ r → ∃ b, b ≠ a ∧ T (some b)) :
      T (some r) ∨ ∀ a, a ≠ r → T (some a) := by
    by_cases hr : T (some r)
    · exact Or.inl hr
    · refine Or.inr fun a ha => ?_
      obtain ⟨b,hbr,_,hb⟩ := third_pairing r a ha.symm
      obtain ⟨c,hcb,hc⟩ := h b hbr
      have hcr : c ≠ r := fun he => hr (he ▸ hc)
      exact hb c hcr hcb ▸ hc
  obtain ⟨r,hrp,hrq,_⟩ := third_pairing p q hpq
  by_cases hAn : A none
  · by_cases hBn : B none
    · exact ⟨none,hAn,hBn⟩
    · have hB' (b : Fin 3) (hb : b ≠ q) : B (some b) := (hB b hb).resolve_left hBn
      rcases alt p A kA with h | h
      · exact ⟨some p,h,hB' p hpq⟩
      · exact ⟨some r,h r hrp,hB' r hrq⟩
  · have hA' (a : Fin 3) (ha : a ≠ p) : A (some a) := (hA a ha).resolve_left hAn
    rcases alt q B kB with h | h
    · exact ⟨some q,hA' q hpq.symm,h⟩
    · exact ⟨some r,hA' r hrp,h r hrq⟩

/-- Given the edge closure and the two-vertex closure for each side and each
alternate matching, the sides admit a common four-port color word. The port
colors encode the other color paired with the distinguished circuit color. -/
private theorem common_boundary_word (p q : Fin 3) (hpq : p ≠ q)
    (A B : (Fin 4 → Fin 4) → Prop)
    (renameB : ∀ s, B s → ∀ σ : Equiv.Perm (Fin 4), B (fun i => σ (s i)))
    (edgeA : ∀ a, a ≠ p → ∃ s, A s ∧ Paired a s)
    (edgeB : ∀ b, b ≠ q → ∃ s, B s ∧ Paired b s)
    (nodeA : ∀ a, a ≠ p → ∃ s, A s ∧ ¬ Paired a s ∧
      ∀ c, Even (Finset.univ.filter (fun i => s i = c)).card)
    (nodeB : ∀ b, b ≠ q → ∃ s, B s ∧ ¬ Paired b s ∧
      ∀ c, Even (Finset.univ.filter (fun i => s i = c)).card) :
    ∃ s, A s ∧ B s := by
  classical
  let profiles (U : (Fin 4 → Fin 4) → Prop) (idx : Option (Fin 3)) : Prop :=
    ∃ s, U s ∧ match idx with
      | none => ∀ i, s i = s 0
      | some j => Paired j s ∧ ¬ (∀ i, s i = s 0)
  have hedge (U : (Fin 4 → Fin 4) → Prop) (j : Fin 3)
      (h : ∃ s, U s ∧ Paired j s) : profiles U none ∨ profiles U (some j) := by
    obtain ⟨s,hs,hm⟩ := h
    by_cases hconst : ∀ i, s i = s 0
    · exact Or.inl ⟨s,hs,hconst⟩
    · exact Or.inr ⟨s,hs,hm,hconst⟩
  have hnode (U : (Fin 4 → Fin 4) → Prop) (j : Fin 3)
      (h : ∃ s, U s ∧ ¬ Paired j s ∧
        ∀ c, Even (Finset.univ.filter (fun i => s i = c)).card) :
      ∃ k, k ≠ j ∧ profiles U (some k) := by
    obtain ⟨s,hs,hn,he⟩ := h
    obtain ⟨k,hk⟩ := even_boundary_has_pairing s he
    have hkj : k ≠ j := fun heq => hn (heq ▸ hk)
    have hconst : ¬ ∀ i, s i = s 0 := by
      intro hconst
      apply hn
      fin_cases j <;> simp [Paired,hconst]
    exact ⟨k,hkj,s,hs,hk,hconst⟩
  obtain ⟨i,ha,hb⟩ := profile_intersection p q hpq (profiles A) (profiles B)
    (fun j hj => hedge A j (edgeA j hj)) (fun j hj => hedge B j (edgeB j hj))
    (fun j hj => hnode A j (nodeA j hj)) (fun j hj => hnode B j (nodeB j hj))
  obtain ⟨s,hs,hsi⟩ := ha
  obtain ⟨t,ht,hti⟩ := hb
  have hrename : ∃ σ : Equiv.Perm (Fin 4), ∀ j, σ (t j) = s j := by
    cases i with
    | none => exact uniform_rename s t hsi hti
    | some j => exact matched_nondegenerate_rename j s t hsi.1 hti.1 hsi.2 hti.2
  obtain ⟨σ,hσ⟩ := hrename
  exact ⟨s,hs,(funext hσ) ▸ renameB t ht σ⟩

open Finset

private def coloredIncident (ends : E → V × V) [DecidableEq V] (v : V)
    (c : Fin 5) (tag : E → Finset (Fin 5)) (e : E) : Prop :=
  ((ends e).1 = v ∨ (ends e).2 = v) ∧ c ∈ tag e

private instance [DecidableEq V] (ends : E → V × V) (v : V)
    (c : Fin 5) (tag : E → Finset (Fin 5)) : DecidablePred (coloredIncident ends v c tag) := by
  intro e
  unfold coloredIncident
  infer_instance

/-- A tag assigns its colors to edges incident with the specified side. -/
private def LocalCover {V E : Type} [DecidableEq V] [Fintype E] (ends : E → V × V)
    (C : Set E) (side : V → Bool) (tag : E → Finset (Fin 5)) : Prop :=
  (∀ e, side (ends e).1 = true ∨ side (ends e).2 = true →
    (tag e).card = 2 ∧ (e ∈ C → 0 ∈ tag e)) ∧
  (∀ v, side v = true → ∀ c, Even (univ.filter (coloredIncident ends v c tag)).card)

private theorem side_tag_equal {V E : Type} (ends : E → V × V) (side : V → Bool)
    (left right : E → Finset (Fin 5))
    (hcut : ∀ e, side (ends e).1 ≠ side (ends e).2 → left e = right e)
    (v : V) (e : E) (hv : (ends e).1 = v ∨ (ends e).2 = v) :
    (if side (ends e).1 then left e else right e) =
      if side v then left e else right e := by
  rcases hv with h | h
  · rw [h]
  · by_cases heq : side (ends e).1 = side (ends e).2
    · rw [heq,h]
    · rw [hcut e heq]
      simp

/-- Tags with matching boundary colors glue to a five-cycle double cover. -/
private theorem glue_local_covers {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → V × V) (C : Set E) (side : V → Bool)
    (left right : E → Finset (Fin 5))
    (hleft : LocalCover ends C side left)
    (hright : LocalCover ends C (fun v => !side v) right)
    (hcut : ∀ e, side (ends e).1 ≠ side (ends e).2 → left e = right e) :
    ∃ D : Fin 5 → Finset E,
      (∀ c v, Even ((D c).filter fun e => (ends e).1 = v ∨ (ends e).2 = v).card) ∧
      (∀ e, (univ.filter fun c => e ∈ D c).card = 2) ∧ C ⊆ (D 0 : Set E) := by
  classical
  let tag := fun e => if side (ends e).1 then left e else right e
  let D := fun c : Fin 5 => univ.filter fun e => c ∈ tag e
  have htag (e : E) : (tag e).card = 2 ∧ (e ∈ C → 0 ∈ tag e) := by
    cases h : side (ends e).1
    · simpa [tag,h] using hright.1 e (Or.inl (by simp [h]))
    · simpa [tag,h] using hleft.1 e (Or.inl h)
  refine ⟨D,?_,?_,?_⟩
  · intro c v
    have hsince : ((D c).filter fun e => (ends e).1 = v ∨ (ends e).2 = v) =
        univ.filter (coloredIncident ends v c (if side v then left else right)) := by
      ext e
      simp only [D, mem_filter, mem_univ, true_and, coloredIncident, and_comm]
      by_cases hv : (ends e).1 = v ∨ (ends e).2 = v
      · have he := side_tag_equal ends side left right hcut v e hv
        simp [hv,tag,he,apply_ite (fun g : E → Finset (Fin 5) => g e)]
      · simp [hv]
    rw [hsince]
    cases h : side v
    · simpa [h] using hright.2 v (by simp [h]) c
    · simpa [h] using hleft.2 v h c
  · intro e
    have h : (univ.filter fun c => e ∈ D c) = tag e := by ext c; simp [D]
    rw [h,(htag e).1]
  · intro e he
    simpa [D] using (htag e).2 he

private theorem even_iff_mod_two_zero (n : ℕ) : Even n ↔ (n : ZMod 2) = 0 :=
  even_iff_two_dvd.trans (ZMod.natCast_eq_zero_iff _ _).symm

/-- At each color, all even local covers have even multiplicity on the cut. -/
private theorem even_colored_cut {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    (ends : E → V × V) (hl : ∀ e, (ends e).1 ≠ (ends e).2) (side : V → Bool)
    (tag : E → Finset (Fin 5)) (c : Fin 5)
    (h : ∀ v, side v = true → Even (univ.filter (coloredIncident ends v c tag)).card) :
    Even (univ.filter (fun e => side (ends e).1 ≠ side (ends e).2 ∧ c ∈ tag e)).card := by
  classical
  let w : E → ZMod 2 := fun e => if c ∈ tag e then 1 else 0
  let contrib (v : V) (e : E) : ZMod 2 :=
    (if v = (ends e).1 then w e else 0) + (if v = (ends e).2 then w e else 0)
  have hc (v : V) (e : E) : contrib v e = if coloredIncident ends v c tag e then 1 else 0 := by
    by_cases ha : v = (ends e).1 <;> by_cases hb : v = (ends e).2
    · exact (hl e (ha.symm.trans hb)).elim
    · simp [contrib, w, coloredIncident, ha, hl e]
    · simp [contrib, w, coloredIncident, hb, (hl e).symm]
    · simp [contrib, w, coloredIncident, ha, hb, eq_comm]
  have hv (v : V) : ∑ e, (if side v then contrib v e else 0) = 0 := by
    by_cases hs : side v = true
    · simpa [hs, hc, sum_boole] using (even_iff_mod_two_zero _).mp (h v hs)
    · simp [hs]
  have he (e : E) : (∑ v, (if side v then contrib v e else 0)) =
      if side (ends e).1 ≠ side (ends e).2 then w e else 0 := by
    have aux (v : V) :
        (if side v then contrib v e else 0) =
        (if v = (ends e).1 then (if side (ends e).1 then w e else 0) else 0) +
        (if v = (ends e).2 then (if side (ends e).2 then w e else 0) else 0) := by
      by_cases ha : v = (ends e).1 <;> by_cases hb : v = (ends e).2
      · exact (hl e (ha.symm.trans hb)).elim
      · simp [contrib,ha,hl e]
      · simp [contrib,hb,(hl e).symm]
      · simp [contrib,ha,hb]
    simp_rw [aux, sum_add_distrib]
    simp only [sum_ite_eq', mem_univ, if_true]
    have hw : w e + w e = 0 := by
      by_cases hw : c ∈ tag e <;> simp [w,hw] <;> decide
    cases side (ends e).1 <;> cases side (ends e).2 <;> simp [hw]
  have hzero : (∑ e, (if side (ends e).1 ≠ side (ends e).2 then w e else 0)) = 0 := by
    simp_rw [← he]
    rw [sum_comm]
    exact sum_eq_zero fun v _ => hv v
  apply (even_iff_mod_two_zero _).mpr
  rw [← sum_boole]
  convert hzero using 1
  apply sum_congr rfl
  intro e _
  by_cases hcut : side (ends e).1 ≠ side (ends e).2 <;> simp [w,hcut]

private def extendPermutation (σ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 5) where
  toFun := Fin.cases 0 fun i => (σ i).succ
  invFun := Fin.cases 0 fun i => (σ.symm i).succ
  left_inv := fun i => Fin.cases rfl (fun j => by simp) i
  right_inv := fun i => Fin.cases rfl (fun j => by simp) i

private theorem map_cover {V E : Type} [DecidableEq V] [Fintype E]
    (ends : E → V × V) (C : Set E) (side : V → Bool) (tag : E → Finset (Fin 5))
    (h : LocalCover ends C side tag) (σ : Equiv.Perm (Fin 5)) (h0 : σ 0 = 0) :
    LocalCover ends C side (fun e => (tag e).map σ.toEmbedding) := by
  have h0' : σ.symm 0 = 0 := (σ.symm_apply_eq).mpr h0.symm
  refine ⟨?_,?_⟩
  · intro e he
    obtain ⟨hc,hs⟩ := h.1 e he
    simpa only [Finset.card_map, Finset.mem_map_equiv, h0'] using And.intro hc hs
  · intro v hv c
    convert h.2 v hv (σ.symm c) using 2
    ext e
    simp [coloredIncident, Finset.mem_map_equiv]

/-- The cross-cut word prescribes the second color at each of the four ports. -/
private def AdmitsWord {V E : Type} [DecidableEq V] [Fintype E]
    (ends : E → V × V) (C : Set E) (side : V → Bool)
    (port : Fin 4 → E) (s : Fin 4 → Fin 4) : Prop :=
  ∃ tag, LocalCover ends C side tag ∧ ∀ i, tag (port i) = {0, (s i).succ}

private theorem admits_rename {V E : Type} [DecidableEq V] [Fintype E]
    (ends : E → V × V) (C : Set E) (side : V → Bool) (port : Fin 4 → E)
    (s : Fin 4 → Fin 4) (h : AdmitsWord ends C side port s) (σ : Equiv.Perm (Fin 4)) :
    AdmitsWord ends C side port (fun i => σ (s i)) := by
  obtain ⟨tag,hcover,hw⟩ := h
  let τ := extendPermutation σ
  have h0 : τ 0 = 0 := rfl
  have hs (x : Fin 4) : τ x.succ = (σ x).succ := by
    change Fin.cases (motive := fun _ => Fin 5) 0 (fun i => (σ i).succ) x.succ = (σ x).succ
    simp
  refine ⟨fun e => (tag e).map τ.toEmbedding, map_cover ends C side tag hcover τ h0, ?_⟩
  intro i
  change (tag (port i)).map τ.toEmbedding = {0,(σ (s i)).succ}
  rw [hw i]
  simp [h0,hs]

/-- In an even three-edge tag assignment, no two edges may receive the same
pair of colors. The following orientation designates the edges as 0 and 1. -/
private theorem vertex_tags_differ (tags : Fin 3 → Finset (Fin 5))
    (ht : (tags 2).card = 2)
    (he : ∀ c, Even (univ.filter (fun i => c ∈ tags i)).card) :
    tags 0 ≠ tags 1 := by
  intro h
  obtain ⟨c,hc⟩ := Finset.card_pos.mp (by omega : 0 < (tags 2).card)
  by_cases h0 : c ∈ tags 0
  · have hall : (univ.filter (fun i => c ∈ tags i)) = univ := by
      ext i
      fin_cases i <;> simp [← h,h0,hc]
    have hh := he c
    rw [hall] at hh
    exact (by decide : ¬ Even 3) (by simpa using hh)
  · have hone : (univ.filter (fun i => c ∈ tags i)) = {2} := by
      ext i
      fin_cases i <;> simp [← h,h0,hc]
    have hh := he c
    rw [hone] at hh
    exact (by decide : ¬ Even 1) (by simpa using hh)

private theorem matched_first_two (a : Fin 3) (s : Fin 4 → Fin 4)
    (h : Paired a s) : s 0 = s a.succ := by
  fin_cases a <;> simp [Paired] at h <;> exact h.1

private theorem word_even {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    (ends : E → V × V) (hl : ∀ e, (ends e).1 ≠ (ends e).2)
    (C : Set E) (side : V → Bool)
    (port : Fin 4 ≃ {e : E // side (ends e).1 ≠ side (ends e).2})
    (s : Fin 4 → Fin 4) (hw : AdmitsWord ends C side (fun i => (port i).val) s) :
    ∀ c, Even (univ.filter (fun i => s i = c)).card := by
  classical
  intro c
  obtain ⟨tag,ht,hcol⟩ := hw
  have hcard : (univ.filter (fun i => s i = c)).card =
      (univ.filter (fun e => side (ends e).1 ≠ side (ends e).2 ∧ c.succ ∈ tag e)).card := by
    have hmem (i : Fin 4) : (port i).val ∈
        (univ.filter (fun e => side (ends e).1 ≠ side (ends e).2 ∧ c.succ ∈ tag e)) ↔
        i ∈ univ.filter (fun i => s i = c) := by
      simp [hcol i, (port i).property, eq_comm]
    refine Finset.card_bij (fun i _ => (port i).val) (fun i hi => (hmem i).mpr hi) ?_ ?_
    · intro i _ j _ h
      exact port.injective (Subtype.ext h)
    · intro e he
      obtain ⟨i,hi⟩ := port.surjective ⟨e,(mem_filter.mp he).2.1⟩
      have hie : (port i).val = e := congrArg Subtype.val hi
      exact ⟨i,(hmem i).mp (hie ▸ he),hie⟩
  rw [hcard]
  exact even_colored_cut ends hl side tag c.succ (fun v hv => ht.2 v hv c.succ)

/-- The graph assembly step takes the solutions supplied by the two closures for
each alternate pairing. Edge closures require matched colors. The two-vertex
closures require distinct colors at the first pair of ports. -/
private theorem glue_from_alternate_closures {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    [DecidableEq E] (ends : E → V × V) (hl : ∀ e, (ends e).1 ≠ (ends e).2)
    (C : Set E) (side : V → Bool)
    (port : Fin 4 ≃ {e : E // side (ends e).1 ≠ side (ends e).2})
    (p q : Fin 3) (hpq : p ≠ q)
    (edgeA : ∀ a, a ≠ p → ∃ s, AdmitsWord ends C side (fun i => (port i).val) s ∧ Paired a s)
    (edgeB : ∀ b, b ≠ q → ∃ s,
      AdmitsWord ends C (fun v => !side v) (fun i => (port i).val) s ∧ Paired b s)
    (nodeA : ∀ a, a ≠ p → ∃ s,
      AdmitsWord ends C side (fun i => (port i).val) s ∧ s 0 ≠ s a.succ)
    (nodeB : ∀ b, b ≠ q → ∃ s,
      AdmitsWord ends C (fun v => !side v) (fun i => (port i).val) s ∧ s 0 ≠ s b.succ) :
    ∃ D : Fin 5 → Finset E,
      (∀ c v, Even ((D c).filter fun e => (ends e).1 = v ∨ (ends e).2 = v).card) ∧
      (∀ e, (univ.filter fun c => e ∈ D c).card = 2) ∧ C ⊆ (D 0 : Set E) := by
  let A := AdmitsWord ends C side (fun i => (port i).val)
  let B := AdmitsWord ends C (fun v => !side v) (fun i => (port i).val)
  let port' : Fin 4 ≃ {e : E // (!side (ends e).1) ≠ (!side (ends e).2)} :=
    port.trans (Equiv.subtypeEquivRight fun e => by
      cases side (ends e).1 <;> cases side (ends e).2 <;> decide)
  have hport (i : Fin 4) : (port' i).val = (port i).val := rfl
  have hA (a : Fin 3) (ha : a ≠ p) :
      ∃ s, A s ∧ ¬ Paired a s ∧ ∀ c, Even (univ.filter (fun i => s i = c)).card := by
    obtain ⟨s,hs,hd⟩ := nodeA a ha
    exact ⟨s,hs,fun h => hd (matched_first_two a s h),word_even ends hl C side port s hs⟩
  have hB (b : Fin 3) (hb : b ≠ q) :
      ∃ s, B s ∧ ¬ Paired b s ∧ ∀ c, Even (univ.filter (fun i => s i = c)).card := by
    obtain ⟨s,hs,hd⟩ := nodeB b hb
    refine ⟨s,hs,fun h => hd (matched_first_two b s h),?_⟩
    apply word_even ends hl C (fun v => !side v) port' s
    simpa only [hport] using hs
  obtain ⟨s,⟨left,hl',hls⟩,⟨right,hr',hrs⟩⟩ :=
    common_boundary_word p q hpq A B (admits_rename ends C _ _) edgeA edgeB hA hB
  refine glue_local_covers ends C side left right hl' hr' fun e he => ?_
  obtain ⟨i,hi⟩ := port.surjective ⟨e,he⟩
  have hie : (port i).val = e := congrArg Subtype.val hi
  rw [← hie,hls,hrs]

private def cutSize {V E : Type} [Fintype E] (ends : E → V × V) (s : V → Bool) : ℕ :=
  (univ.filter (fun e => s (ends e).1 ≠ s (ends e).2)).card

private def sideSize {V : Type} [Fintype V] (s : V → Bool) : ℕ :=
  (univ.filter (fun v => s v = true)).card

/-- In a graph with no nontrivial cut of size at most three, an at-least-three
vertex side of a four-cut has no induced cut of size at most one. -/
private theorem four_cut_side_has_no_small_internal_cut {V E : Type} [Fintype V] [Fintype E]
    (ends : E → V × V)
    (h3 : ∀ s : V → Bool, 0 < sideSize s → 0 < sideSize (fun v => !s v) →
      3 ≤ cutSize ends s)
    (h4 : ∀ s : V → Bool, 2 ≤ sideSize s → 2 ≤ sideSize (fun v => !s v) →
      4 ≤ cutSize ends s)
    (s a b : V → Bool)
    (hs : ∀ v, s v = (a v || b v))
    (hab : ∀ v, a v = true → b v = false)
    (hn : 3 ≤ sideSize s) (hc : 2 ≤ sideSize (fun v => !s v))
    (ha : 0 < sideSize a) (hb : 0 < sideSize b)
    (hcut : cutSize ends s = 4) :
    2 ≤ (univ.filter (fun e => s (ends e).1 = true ∧ s (ends e).2 = true ∧
      a (ends e).1 ≠ a (ends e).2)).card := by
  classical
  have hna : sideSize (fun v => !s v) ≤ sideSize (fun v => !a v) := by
    apply card_le_card
    intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv ⊢
    rw [hs v] at hv
    cases ha' : a v <;> cases hb' : b v <;> simp_all
  have hnb : sideSize (fun v => !s v) ≤ sideSize (fun v => !b v) := by
    apply card_le_card
    intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv ⊢
    rw [hs v] at hv
    cases ha' : a v <;> cases hb' : b v <;> simp_all
  have hsize : sideSize a + sideSize b = sideSize s := by
    simp only [sideSize, card_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    have hdis := hab v
    rw [hs]
    cases ha : a v <;> cases hb : b v <;> simp_all
  have hA := h3 a ha (by omega)
  have hB := h3 b hb (by omega)
  have hsum : 7 ≤ cutSize ends a + cutSize ends b := by
    by_cases ha2 : 2 ≤ sideSize a
    · have := h4 a ha2 (by omega)
      omega
    · have hb2 : 2 ≤ sideSize b := by omega
      have := h4 b hb2 (by omega)
      omega
  have hparts : cutSize ends a + cutSize ends b = cutSize ends s +
      2 * (univ.filter (fun e => s (ends e).1 = true ∧ s (ends e).2 = true ∧
        a (ends e).1 ≠ a (ends e).2)).card := by
    simp only [cutSize, card_filter, Finset.mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    let u := (ends e).1
    let v := (ends e).2
    have hu := hab u
    have hv := hab v
    change (if a u ≠ a v then 1 else 0) + (if b u ≠ b v then 1 else 0) =
      (if s u ≠ s v then 1 else 0) +
        2 * (if s u = true ∧ s v = true ∧ a u ≠ a v then 1 else 0)
    rw [hs u, hs v]
    cases h1 : a u <;> cases h2 : a v <;> cases h3' : b u <;> cases h4' : b v <;>
      simp_all
  omega

/-- A connected finite path component with designated degree-one ports and
all other vertices of degree two has exactly two ports. -/
private theorem connected_component_has_two_ports {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (ports : Finset V) (hne : ports.Nonempty)
    (hd : ∀ v, G.degree v = if v ∈ ports then 1 else 2) :
    ports.card = 2 := by
  have hcount : (∑ v : V, G.degree v) + ports.card = 2 * Fintype.card V := by
    have hsum : (∑ v : V, (if v ∈ ports then 1 else 0 : ℕ)) = ports.card := by
      simpa using (Finset.sum_boole (R := ℕ) (fun v => v ∈ ports) univ)
    rw [← hsum, ← Finset.sum_add_distrib]
    simp_rw [hd]
    have h (v : V) : (if v ∈ ports then 1 else 2 : ℕ) +
        (if v ∈ ports then 1 else 0) = 2 := by
      by_cases hv : v ∈ ports <;> simp [hv]
    simp_rw [h]
    simp [Nat.mul_comm]
  rw [G.sum_degrees_eq_twice_card_edges] at hcount
  have hmin := hc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet] at hmin
  have hpos := hne.card_pos
  omega


/-- Each connected component that meets the boundary has two ports. -/
private theorem two_ports_in_component {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ports : Finset V)
    (hd : ∀ v, G.degree v = if v ∈ ports then 1 else 2)
    (C : G.ConnectedComponent) (meet : ∃ v ∈ ports, v ∈ C.supp) :
    ((ports.filter fun v => v ∈ C.supp).card = 2) := by
  classical
  let tgt : Finset C := univ.filter fun v : C => v.val ∈ ports
  letI : DecidableRel C.toSimpleGraph.Adj :=
    fun a b => inferInstanceAs (Decidable (G.Adj a.val b.val))
  have hdeg (v : C) : C.toSimpleGraph.degree v = if v ∈ tgt then 1 else 2 := by
    have hsub : G.neighborSet v.val ⊆ C.supp :=
      fun _ hw => C.mem_supp_of_adj_mem_supp v.property hw
    calc
      C.toSimpleGraph.degree v = G.degree v.val :=
        SimpleGraph.degree_induce_of_neighborSet_subset (v := v) hsub
      _ = if v ∈ tgt then 1 else 2 := by simpa [tgt] using hd v.val
  obtain ⟨v,hvp,hvc⟩ := meet
  have hn : tgt.Nonempty := ⟨⟨v,hvc⟩, by simpa [tgt] using hvp⟩
  have h2 := connected_component_has_two_ports C.toSimpleGraph C.connected_toSimpleGraph tgt hn hdeg
  have hm : tgt.map (Function.Embedding.subtype _) = ports.filter (fun v => v ∈ C.supp) := by
    ext x
    simp [tgt, and_comm, SimpleGraph.ConnectedComponent.mem_supp_iff]
    exact fun _ => Iff.rfl
  rw [← hm, card_map, h2]


/-- If four ports meet every component and the port/nonport degrees
are one and two, there are exactly two components. -/
private theorem exactly_two_port_components {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ports : Finset V)
    (hn : ports.card = 4)
    (hd : ∀ v, G.degree v = if v ∈ ports then 1 else 2)
    (hm : ∀ K : G.ConnectedComponent, ∃ v ∈ ports, v ∈ K.supp) :
    Nat.card G.ConnectedComponent = 2 := by
  classical
  let f : V → G.ConnectedComponent := G.connectedComponentMk
  letI := Fintype.ofFinite G.ConnectedComponent
  have hcount := card_eq_sum_card_fiberwise (s := ports) (t := univ) (f := f)
    (fun _ _ => mem_univ _)
  have hc (K : G.ConnectedComponent) :
      (ports.filter fun v => f v = K).card = 2 := by
    simpa only [f, SimpleGraph.ConnectedComponent.mem_supp_iff] using
      two_ports_in_component G ports hd K (hm K)
  have hsum : (∑ K ∈ (univ : Finset G.ConnectedComponent),
      (ports.filter fun v => f v = K).card) =
      Fintype.card G.ConnectedComponent * 2 := by
    simp [hc]
  rw [hn,hsum] at hcount
  have hcard : Fintype.card G.ConnectedComponent = 2 := by omega
  exact (Nat.card_eq_fintype_card (α := G.ConnectedComponent)).trans hcard



private def incident {V E : Type} [DecidableEq V] (ends : E → V × V) (v : V) (e : E) : Prop :=
  (ends e).1 = v ∨ (ends e).2 = v

private instance {V E : Type} [DecidableEq V] (ends : E → V × V) (v : V) :
    DecidablePred (incident ends v) :=
  fun e => by unfold incident; infer_instance

/-- The endpoint parity characterization used by the strong 5CDC source. -/
private def EvenEdges {V E : Type} [DecidableEq V] (ends : E → V × V) (C : Finset E) : Prop :=
  ∀ v, Even (C.filter (incident ends v)).card

private theorem other_incident_edge {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → V × V) (C : Finset E)
    (hc : ∀ v, (univ.filter (incident ends v)).card ≤ 3)
    (heven : EvenEdges ends C) {e : E} (he : e ∈ C) {v : V} (hv : incident ends v e) :
    ∃! f : E, f ∈ C ∧ incident ends v f ∧ f ≠ e := by
  have hle : (C.filter (incident ends v)).card ≤ 3 :=
    (card_le_card (filter_subset_filter _ (subset_univ _))).trans (hc v)
  have he' : e ∈ C.filter (incident ends v) := mem_filter.mpr ⟨he,hv⟩
  have hpos := card_pos.mpr ⟨e,he'⟩
  have ht : (C.filter (incident ends v)).card = 2 := by
    obtain ⟨k,hk⟩ := heven v
    omega
  obtain ⟨a,b,hab,hs⟩ := card_eq_two.mp ht
  have hp (f : E) : (f ∈ C ∧ incident ends v f) ↔ (f = a ∨ f = b) := by
    rw [← mem_filter, hs]
    simp
  rcases hp e |>.mp ⟨he,hv⟩ with rfl | rfl
  · refine ⟨b,?_,?_⟩
    · exact ⟨(hp b).mpr (Or.inr rfl) |>.1,(hp b).mpr (Or.inr rfl) |>.2,hab.symm⟩
    · intro f hf
      exact (hp f |>.mp ⟨hf.1,hf.2.1⟩).resolve_left hf.2.2
  · refine ⟨a,?_,?_⟩
    · exact ⟨(hp a).mpr (Or.inl rfl) |>.1,(hp a).mpr (Or.inl rfl) |>.2,hab⟩
    · intro f hf
      exact (hp f |>.mp ⟨hf.1,hf.2.1⟩).resolve_right hf.2.2

private theorem parallel_incidences {V E : Type} [DecidableEq V]
    (ends : E → V × V) {e f : E}
    (h : s((ends e).1,(ends e).2) = (s((ends f).1,(ends f).2) : Sym2 V)) :
    ∀ v, incident ends v e ↔ incident ends v f := by
  intro v
  simpa [incident, Sym2.mem_iff,eq_comm] using
    (show v ∈ (s((ends e).1,(ends e).2) : Sym2 V) ↔
        v ∈ (s((ends f).1,(ends f).2) : Sym2 V) by rw [h])

/-- A circuit with at least three edges has no parallel edges in its support. -/
private theorem no_parallel_in_large_circuit {V E : Type} [DecidableEq V] [DecidableEq E]
    (ends : E → V × V) (C : Finset E) (hc : 3 ≤ C.card)
    (hmin : ∀ X ⊆ C, X.Nonempty → EvenEdges ends X → X = C) :
    ∀ e ∈ C, ∀ f ∈ C, e ≠ f →
      s((ends e).1,(ends e).2) ≠ (s((ends f).1,(ends f).2) : Sym2 V) := by
  intro e he f hf hef h
  have heven : EvenEdges ends {e,f} := by
    intro v
    have hp := parallel_incidences ends h v
    by_cases hv : incident ends v e
    · have hv' := hp.mp hv
      have hfiltered : ({e,f} : Finset E).filter (incident ends v) = {e,f} := by
        simp [hv,hv']
      simp [hfiltered,hef]
    · have hv' := hp.not.mp hv
      have hfiltered : ({e,f} : Finset E).filter (incident ends v) = ∅ := by
        simp [hv,hv']
      simp [hfiltered]
  have heq := hmin {e,f} (insert_subset_iff.mpr ⟨he,singleton_subset_iff.mpr hf⟩) (by simp) heven
  have hcard : C.card = 2 := by rw [← heq]; simp [hef]
  omega

private def touches {V E : Type} (ends : E → V × V) (side : V → Bool) (e : E) : Prop :=
  side (ends e).1 = true ∨ side (ends e).2 = true

private instance {V E : Type} (ends : E → V × V) (side : V → Bool) :
    DecidablePred (touches ends side) :=
  fun e => by unfold touches; infer_instance

/-- Edges of the chosen circuit incident with the given side of a cut. -/
private abbrev SideEdges {V E : Type} (ends : E → V × V) (side : V → Bool) (C : Finset E) :=
  {e : E // e ∈ C ∧ touches ends side e}

/-- The line graph of the circuit on one side. Adjacent edges must meet at a
vertex on this side, so a cross-cut edge is a degree-one port. -/
private def sideLineGraph {V E : Type} [DecidableEq V] (ends : E → V × V)
    (side : V → Bool) (C : Finset E) : SimpleGraph (SideEdges ends side C) where
  Adj e f := e ≠ f ∧ ∃ v, side v = true ∧ incident ends v e.val ∧ incident ends v f.val
  symm := ⟨fun {_ _} ⟨h,v,hv,he,hf⟩ => ⟨h.symm,v,hv,hf,he⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩


/-- The circuit line graph restricted to one side has degree one on cut
edges and degree two on interior edges. -/
private theorem sideLineGraph_degree {V E : Type} [DecidableEq V] [Fintype V]
    [Fintype E] [DecidableEq E] (ends : E → V × V)
    (side : V → Bool) (C : Finset E) (e : SideEdges ends side C)
    (hloop : ∀ f, (ends f).1 ≠ (ends f).2)
    (hcubic : ∀ v, (univ.filter (incident ends v)).card ≤ 3)
    (heven : EvenEdges ends C) (hc : 3 ≤ C.card)
    (hmin : ∀ X ⊆ C, X.Nonempty → EvenEdges ends X → X = C) :
    letI := Classical.decRel (sideLineGraph ends side C).Adj
    (sideLineGraph ends side C).degree e =
      if side (ends e.val).1 ≠ side (ends e.val).2 then 1 else 2 := by
  classical
  let u := (ends e.val).1
  let v := (ends e.val).2
  obtain ⟨f,hf,huf⟩ := other_incident_edge ends C hcubic heven e.property.1
    (show incident ends u e.val from Or.inl rfl)
  obtain ⟨g,hg,hvg⟩ := other_incident_edge ends C hcubic heven e.property.1
    (show incident ends v e.val from Or.inr rfl)
  have hfg : f ≠ g := by
    intro h
    have hsame : (s((ends f).1,(ends f).2) : Sym2 V) = s(u,v) :=
      (Sym2.mem_and_mem_iff (hloop e.val)).mp ⟨by
        simpa [incident,Sym2.mem_iff,eq_comm] using hf.2.1,by
        simpa [← h,incident,Sym2.mem_iff,eq_comm] using hg.2.1⟩
    exact no_parallel_in_large_circuit ends C hc hmin f hf.1 e.val e.property.1 hf.2.2 hsame
  have adj (d : SideEdges ends side C) :
      (sideLineGraph ends side C).Adj e d ↔
        (side u = true ∧ d.val = f) ∨ (side v = true ∧ d.val = g) := by
    constructor
    · rintro ⟨hne,w,hw,hew,hdw⟩
      have hne' : d.val ≠ e.val := fun h => hne (Subtype.ext h.symm)
      rcases hew with h | h
      · change u = w at h
        subst w
        exact Or.inl ⟨hw,huf d.val ⟨d.property.1,hdw,hne'⟩⟩
      · change v = w at h
        subst w
        exact Or.inr ⟨hw,hvg d.val ⟨d.property.1,hdw,hne'⟩⟩
    · rintro (⟨hu,h⟩ | ⟨hv,h⟩)
      · exact ⟨(fun he => hf.2.2 (h.symm.trans (congrArg Subtype.val he.symm))),u,hu,
          Or.inl rfl,h ▸ hf.2.1⟩
      · exact ⟨(fun he => hg.2.2 (h.symm.trans (congrArg Subtype.val he.symm))),v,hv,
          Or.inr rfl,h ▸ hg.2.1⟩
  have hf' (hu : side u = true) : touches ends side f := by
    rcases hf.2.1 with h | h
    · exact Or.inl (h ▸ hu)
    · exact Or.inr (h ▸ hu)
  have hg' (hv : side v = true) : touches ends side g := by
    rcases hg.2.1 with h | h
    · exact Or.inl (h ▸ hv)
    · exact Or.inr (h ▸ hv)
  change ((sideLineGraph ends side C).neighborFinset e).card =
    if side u ≠ side v then 1 else 2
  have ht : side u = true ∨ side v = true := e.property.2
  rcases ht with hu | hv
  · let a : SideEdges ends side C := ⟨f,hf.1,hf' hu⟩
    by_cases hv : side v = true
    · let b : SideEdges ends side C := ⟨g,hg.1,hg' hv⟩
      have hs : (sideLineGraph ends side C).neighborFinset e = {a,b} := by
        ext d
        simp [SimpleGraph.mem_neighborFinset,adj,hu,hv,Subtype.ext_iff, a, b]
      have hnab : a ≠ b := fun he => hfg (congrArg Subtype.val he)
      simp [hs,hu,hv,hnab]
    · have hs : (sideLineGraph ends side C).neighborFinset e = {a} := by
        ext d
        simp [SimpleGraph.mem_neighborFinset,adj,hu,hv,Subtype.ext_iff, a]
      simp [hs,hu,hv]
  · by_cases hu : side u = true
    · let a : SideEdges ends side C := ⟨f,hf.1,hf' hu⟩
      let b : SideEdges ends side C := ⟨g,hg.1,hg' hv⟩
      have hs : (sideLineGraph ends side C).neighborFinset e = {a,b} := by
        ext d
        simp [SimpleGraph.mem_neighborFinset,adj,hu,hv,Subtype.ext_iff, a, b]
      have hnab : a ≠ b := fun he => hfg (congrArg Subtype.val he)
      simp [hs,hu,hv,hnab]
    · let b : SideEdges ends side C := ⟨g,hg.1,hg' hv⟩
      have hs : (sideLineGraph ends side C).neighborFinset e = {b} := by
        ext d
        simp [SimpleGraph.mem_neighborFinset,adj,hu,hv,Subtype.ext_iff, b]
      simp [hs,hu,hv]


/-- A side component must touch the boundary when the circuit crosses the
cut. A component lacking ports would give a smaller even circuit. -/
private theorem side_component_has_port {V E : Type} [DecidableEq V]
    [Fintype E] [DecidableEq E] (ends : E → V × V)
    (side : V → Bool) (C : Finset E)
    (heven : EvenEdges ends C)
    (hmin : ∀ X ⊆ C, X.Nonempty → EvenEdges ends X → X = C)
    (hcross : ∃ e ∈ C, side (ends e).1 ≠ side (ends e).2)
    (K : (sideLineGraph ends side C).ConnectedComponent) :
    ∃ e ∈ K.supp, side (ends e.val).1 ≠ side (ends e.val).2 := by
  classical
  by_contra h
  push Not at h
  let X := (C.filter fun e => ∃ d : SideEdges ends side C, d.val = e ∧ d ∈ K.supp)
  have hX : X ⊆ C := filter_subset _ _
  have hne : X.Nonempty := by
    obtain ⟨e,he⟩ := K.nonempty_supp
    exact ⟨e.val,mem_filter.mpr ⟨e.property.1,e,rfl,he⟩⟩
  have hinc (v : V) (e : E) (he : e ∈ X) (hv : incident ends v e) :
      X.filter (incident ends v) = C.filter (incident ends v) := by
    obtain ⟨d,rfl,hd⟩ := (mem_filter.mp he).2
    have hdend := h d hd
    have ht : side (ends d.val).1 = true ∨ side (ends d.val).2 = true := d.property.2
    have hs₁ : side (ends d.val).1 = true := ht.elim id (hdend.trans ·)
    have hs₂ : side (ends d.val).2 = true := hdend.symm.trans hs₁
    have hvs : side v = true := hv.elim (fun hu => hu ▸ hs₁) (fun hu => hu ▸ hs₂)
    apply Subset.antisymm (filter_subset_filter _ hX)
    intro f hf
    obtain ⟨hf,hfv⟩ := mem_filter.mp hf
    by_cases hef : f = d.val
    · simpa [hef] using (show d.val ∈ X.filter (incident ends v) from mem_filter.mpr ⟨he,hv⟩)
    have hft : touches ends side f :=
      hfv.elim (fun hu => Or.inl (hu.symm ▸ hvs)) (fun hu => Or.inr (hu.symm ▸ hvs))
    let g : SideEdges ends side C := ⟨f,hf,hft⟩
    have hadj : (sideLineGraph ends side C).Adj d g :=
      ⟨(fun hh => hef (congrArg Subtype.val hh.symm)),v,hvs,hv,hfv⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hf,g,rfl,K.mem_supp_of_adj_mem_supp hd hadj⟩,hfv⟩
  have hEven : EvenEdges ends X := by
    intro v
    by_cases hpos : (X.filter (incident ends v)).Nonempty
    · obtain ⟨e,he⟩ := hpos
      obtain ⟨he,hv⟩ := mem_filter.mp he
      rw [hinc v e he hv]
      exact heven v
    · rw [not_nonempty_iff_eq_empty.mp hpos, card_empty]
      exact ⟨0,rfl⟩
  obtain ⟨e,he,hcut⟩ := hcross
  rw [← hmin X hX hne hEven] at he
  obtain ⟨d,hd,hm⟩ := (mem_filter.mp he).2
  exact hcut (hd ▸ h d hm)


/-- When all four crossing edges belong to the prescribed circuit, the
circuit restricted to this side has exactly two components. -/
private theorem sideLineGraph_exactly_two {V E : Type} [DecidableEq V] [Fintype V]
    [Fintype E] [DecidableEq E] (ends : E → V × V) (side : V → Bool)
    (C : Finset E) (hloop : ∀ f, (ends f).1 ≠ (ends f).2)
    (hcubic : ∀ v, (univ.filter (incident ends v)).card ≤ 3)
    (heven : EvenEdges ends C)
    (hmin : ∀ X ⊆ C, X.Nonempty → EvenEdges ends X → X = C)
    (hfour : (C.filter fun e => side (ends e).1 ≠ side (ends e).2).card = 4) :
    Nat.card (sideLineGraph ends side C).ConnectedComponent = 2 := by
  classical
  let G := sideLineGraph ends side C
  letI : DecidableRel G.Adj := Classical.decRel _
  let ports : Finset (SideEdges ends side C) :=
    univ.filter fun e => side (ends e.val).1 ≠ side (ends e.val).2
  have hmap : ports.map (Function.Embedding.subtype _) =
      C.filter (fun e => side (ends e).1 ≠ side (ends e).2) := by
    ext e
    simp only [ports, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨d,hd,rfl⟩
      exact ⟨d.property.1,hd⟩
    · rintro ⟨he,hcross⟩
      have ht : touches ends side e := by
        unfold touches
        cases h1 : side (ends e).1 <;> cases h2 : side (ends e).2 <;> simp_all
      exact ⟨⟨e,he,ht⟩,hcross,rfl⟩
  have hn : ports.card = 4 := by rw [← card_map (f := Function.Embedding.subtype _), hmap,hfour]
  have hcard : 3 ≤ C.card := by
    have := card_le_card (filter_subset (fun e => side (ends e).1 ≠ side (ends e).2) C)
    omega
  have hcross : ∃ e ∈ C, side (ends e).1 ≠ side (ends e).2 := by
    have hpos : 0 < (C.filter fun e => side (ends e).1 ≠ side (ends e).2).card := by omega
    obtain ⟨e,he⟩ := card_pos.mp hpos
    exact ⟨e,(mem_filter.mp he).1,(mem_filter.mp he).2⟩
  refine exactly_two_port_components G ports hn (fun e => ?_) (fun K => ?_)
  · simpa only [ports, mem_filter, mem_univ, true_and] using
      sideLineGraph_degree ends side C e hloop hcubic heven hcard hmin
  · obtain ⟨e,he,hP⟩ := side_component_has_port ends side C heven hmin hcross K
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,hP⟩,he⟩


private noncomputable def componentEdges {V E : Type} [DecidableEq V] [DecidableEq E]
    (ends : E → V × V) (side : V → Bool) (C : Finset E)
    (K : (sideLineGraph ends side C).ConnectedComponent) : Finset E := by
  classical
  exact C.filter fun e => ∃ d : SideEdges ends side C, d.val = e ∧ d ∈ K.supp

private theorem mem_componentEdges {V E : Type} [DecidableEq V] [DecidableEq E]
    {ends : E → V × V} {side : V → Bool} {C : Finset E}
    {K : (sideLineGraph ends side C).ConnectedComponent} {e : E} :
    e ∈ componentEdges ends side C K ↔
      ∃ d : SideEdges ends side C, d.val = e ∧ d ∈ K.supp := by
  classical
  simp only [componentEdges, mem_filter]
  exact ⟨And.right, by rintro ⟨d,rfl,hd⟩; exact ⟨d.property.1,d,rfl,hd⟩⟩

private theorem component_contains_incident {V E : Type} [DecidableEq V] [DecidableEq E]
    {ends : E → V × V} {side : V → Bool} {C : Finset E}
    {K : (sideLineGraph ends side C).ConnectedComponent} {v : V}
    (hv : side v = true) {e f : E} (he : e ∈ componentEdges ends side C K)
    (hev : incident ends v e) (hf : f ∈ C) (hfv : incident ends v f) :
    f ∈ componentEdges ends side C K := by
  obtain ⟨d,rfl,hd⟩ := mem_componentEdges.mp he
  by_cases hdf : f = d.val
  · simpa [hdf] using he
  have ht : touches ends side f :=
    hfv.elim (fun h => Or.inl (h.symm ▸ hv)) (fun h => Or.inr (h.symm ▸ hv))
  let b : SideEdges ends side C := ⟨f,hf,ht⟩
  have ha : (sideLineGraph ends side C).Adj d b :=
    ⟨(fun h => hdf (congrArg Subtype.val h.symm)),v,hv,hev,hfv⟩
  exact mem_componentEdges.mpr ⟨b,rfl,K.mem_supp_of_adj_mem_supp hd ha⟩

private theorem incident_union_eq {V E : Type} [DecidableEq V] [DecidableEq E]
    {ends : E → V × V} {side side' : V → Bool} {C : Finset E}
    {K : (sideLineGraph ends side C).ConnectedComponent}
    {J : (sideLineGraph ends side' C).ConnectedComponent}
    (hdis : ∀ w, side' w = true → side w = false)
    (hport : ∀ e, side (ends e).1 ≠ side (ends e).2 →
      e ∈ componentEdges ends side' C J →
      e ∈ componentEdges ends side C K)
    {v : V} (hv : side v = true) {e : E}
    (he : e ∈ componentEdges ends side C K ∪ componentEdges ends side' C J)
    (hev : incident ends v e) :
    (componentEdges ends side C K ∪ componentEdges ends side' C J).filter
      (incident ends v) = C.filter (incident ends v) := by
  have hleft : e ∈ componentEdges ends side C K := by
    rcases mem_union.mp he with h | h
    · exact h
    · apply hport e _ h
      obtain ⟨d,rfl,_⟩ := mem_componentEdges.mp h
      have ht := d.property.2
      unfold touches at ht
      by_contra heq
      have hfirst : side (ends d.val).1 = true :=
        hev.elim (fun h => h.symm ▸ hv) (fun h => heq.trans (h.symm ▸ hv))
      have hsecond := heq.symm.trans hfirst
      exact ht.elim (fun ht' => Bool.noConfusion (hfirst.symm.trans (hdis _ ht')))
        (fun ht' => Bool.noConfusion (hsecond.symm.trans (hdis _ ht')))
  ext f
  simp only [mem_filter,mem_union,and_congr_left_iff]
  intro hfv
  exact ⟨fun h => h.elim
      (fun h => by obtain ⟨d,rfl,_⟩ := mem_componentEdges.mp h; exact d.property.1)
      (fun h => by obtain ⟨d,rfl,_⟩ := mem_componentEdges.mp h; exact d.property.1),
    fun hf => Or.inl (component_contains_incident hv hleft hev hf hfv)⟩

/-- Two opposed components with matching port sets would assemble into a
smaller nonempty even subset. Thus the two side pairings cannot coincide. -/
private theorem different_side_pairings {V E : Type} [DecidableEq V] [DecidableEq E]
    (ends : E → V × V) (side : V → Bool) (C : Finset E)
    (heven : EvenEdges ends C)
    (hmin : ∀ X ⊆ C, X.Nonempty → EvenEdges ends X → X = C)
    (K : (sideLineGraph ends side C).ConnectedComponent)
    (J : (sideLineGraph ends (fun v => !side v) C).ConnectedComponent)
    (outside : ∃ e ∈ C, side (ends e).1 ≠ side (ends e).2 ∧
      e ∉ componentEdges ends side C K) :
    ∃ e, side (ends e).1 ≠ side (ends e).2 ∧ ¬
      (e ∈ componentEdges ends side C K ↔
        e ∈ componentEdges ends (fun v => !side v) C J) := by
  classical
  by_contra! hports
  let A := componentEdges ends side C K
  let B := componentEdges ends (fun v => !side v) C J
  have hsub : A ∪ B ⊆ C := by
    intro e he
    rcases mem_union.mp he with h | h <;>
      obtain ⟨d,rfl,_⟩ := mem_componentEdges.mp h <;> exact d.property.1
  have hne : (A ∪ B).Nonempty := by
    obtain ⟨d,hd⟩ := K.nonempty_supp
    exact ⟨d.val,mem_union_left B (mem_componentEdges.mpr ⟨d,rfl,hd⟩)⟩
  have heu : EvenEdges ends (A ∪ B) := by
    intro v
    by_cases hp : ((A ∪ B).filter (incident ends v)).Nonempty
    · obtain ⟨e,he⟩ := hp
      obtain ⟨he,hev⟩ := mem_filter.mp he
      cases hv : side v
      · have he' : e ∈ B ∪ A := by rwa [union_comm]
        have hfilter := incident_union_eq (K := J) (J := K)
          (fun w hw => by simp [hw])
          (fun f hf hh => (hports f (by simpa using hf)).mp hh) (by simp [hv]) he' hev
        rw [show A ∪ B = B ∪ A from union_comm _ _, hfilter]
        exact heven v
      · rw [incident_union_eq (K := K) (J := J)
          (fun w hw => by simpa using hw)
          (fun f hf => (hports f hf).mpr) hv he hev]
        exact heven v
    · rw [not_nonempty_iff_eq_empty.mp hp,card_empty]
      exact ⟨0,rfl⟩
  obtain ⟨e,he,hc,hn⟩ := outside
  rw [← hmin (A ∪ B) hsub hne heu] at he
  exact hn ((mem_union.mp he).elim id (hports e hc).mpr)


private def sideLink {V E : Type} (ends : E → V × V) (side : V → Bool)
    (removed : E) (u v : V) : Prop :=
  side u = true ∧ side v = true ∧
    ∃ e, e ≠ removed ∧
      ((ends e).1 = u ∧ (ends e).2 = v ∨ (ends e).1 = v ∧ (ends e).2 = u)

/-- A nontrivial four-cut side remains connected after deleting any one edge. -/
private theorem side_connected_after_deletion {V E : Type} [Fintype V] [Fintype E]
    (ends : E → V × V)
    (h3 : ∀ s : V → Bool, 0 < sideSize s → 0 < sideSize (fun v => !s v) →
      3 ≤ cutSize ends s)
    (h4 : ∀ s : V → Bool, 2 ≤ sideSize s → 2 ≤ sideSize (fun v => !s v) →
      4 ≤ cutSize ends s)
    (s : V → Bool) (hn : 3 ≤ sideSize s) (hc : 2 ≤ sideSize (fun v => !s v))
    (hcut : cutSize ends s = 4) (removed : E)
    {u v : V} (hu : s u = true) (hv : s v = true) :
    Relation.ReflTransGen (sideLink ends s removed) u v := by
  classical
  let R := Relation.ReflTransGen (sideLink ends s removed) u
  by_contra h
  let a : V → Bool := fun w => s w && decide (R w)
  let b : V → Bool := fun w => s w && ! decide (R w)
  have hs (w : V) : s w = (a w || b w) := by
    by_cases hw : R w <;> simp [a,b,hw]
  have hab (w : V) : a w = true → b w = false := by
    by_cases hw : R w <;> simp [a,b,hw]
  have ha : 0 < sideSize a := card_pos.mpr ⟨u,by simp [a,hu,R, Relation.ReflTransGen.refl]⟩
  have hb : 0 < sideSize b := card_pos.mpr ⟨v,by simp [b,hv,show ¬ R v from h]⟩
  have hn' := four_cut_side_has_no_small_internal_cut ends h3 h4 s a b hs hab hn hc ha hb hcut
  have hcross : (univ.filter (fun e => s (ends e).1 = true ∧ s (ends e).2 = true ∧
        a (ends e).1 ≠ a (ends e).2)) ⊆ {removed} := by
    intro f hf
    obtain ⟨_,h1,h2,hne⟩ := mem_filter.mp hf
    apply mem_singleton.mpr
    by_contra hfr
    have hfwd : sideLink ends s removed (ends f).1 (ends f).2 :=
      ⟨h1,h2,f,hfr,Or.inl ⟨rfl,rfl⟩⟩
    have hrev : sideLink ends s removed (ends f).2 (ends f).1 :=
      ⟨h2,h1,f,hfr,Or.inr ⟨rfl,rfl⟩⟩
    have heq : R (ends f).1 ↔ R (ends f).2 :=
      ⟨fun hh => hh.tail hfwd,fun hh => hh.tail hrev⟩
    exact hne (by simp [a,h1,h2,heq])
  have hle := card_le_card hcross
  simp only [card_singleton] at hle
  omega


/-- A nonempty even subgraph with connected edge line graph is a circuit
in a graph of maximal degree three. -/
private theorem circuit_of_connected_lineGraph {V E : Type} [DecidableEq V]
    [Fintype E] [DecidableEq E] (ends : E → V × V) (C : Finset E)
    (hcubic : ∀ v, (univ.filter (incident ends v)).card ≤ 3)
    (heven : EvenEdges ends C)
    (hconn : (sideLineGraph ends (fun _ => true) C).Preconnected) :
    ∀ X ⊆ C, X.Nonempty → EvenEdges ends X → X = C := by
  intro X hsub hne hx
  obtain ⟨e,he⟩ := hne
  let s : SideEdges ends (fun _ => true) C := ⟨e,hsub he,Or.inl rfl⟩
  apply Subset.antisymm hsub
  intro f hf
  let t : SideEdges ends (fun _ => true) C := ⟨f,hf,Or.inl rfl⟩
  have hst := ((sideLineGraph ends (fun _ => true) C).reachable_iff_reflTransGen s t).mp (hconn s t)
  have hprop (d : SideEdges ends (fun _ => true) C)
      (hd : Relation.ReflTransGen (sideLineGraph ends (fun _ => true) C).Adj s d) :
      d.val ∈ X := by
    induction hd with
    | refl => exact he
    | @tail y z _ hadj ih =>
      obtain ⟨hn,v,_,hy,hz⟩ := hadj
      have hnezy : z.val ≠ y.val := fun h => hn (Subtype.ext h.symm)
      obtain ⟨x,hx',_⟩ := other_incident_edge ends X hcubic hx ih hy
      obtain ⟨_,_,hu⟩ := other_incident_edge ends C hcubic heven y.property.1 hy
      have hzx : z.val = x := (hu z.val ⟨z.property.1,hz,hnezy⟩).trans
        (hu x ⟨hsub hx'.1,hx'.2⟩).symm
      exact hzx.symm ▸ hx'.1
  exact hprop t hst


/-- Map the side traversal into a closure while avoiding a selected edge.
The hypotheses are just an edge embedding and preservation of endpoints. -/
private theorem lift_side_reach {V E W F : Type} (ends : E → V × V) (side : V → Bool)
    (removed : E) (newEnds : F → Sym2 W) (excluded : F)
    (inc : {v : V // side v = true} → W)
    (lift : ∀ e : E, side (ends e).1 = true → side (ends e).2 = true → F)
    (hlift : ∀ e h k, newEnds (lift e h k) = s(inc ⟨(ends e).1,h⟩,inc ⟨(ends e).2,k⟩))
    (havoid : ∀ e h k, e ≠ removed → lift e h k ≠ excluded)
    {u v : {v : V // side v = true}}
    (h : Relation.ReflTransGen (sideLink ends side removed) u.val v.val) :
    Relation.ReflTransGen (fun a b => ∃ f, f ≠ excluded ∧ newEnds f = s(a,b)) (inc u) (inc v) := by
  let T := fun a b => ∃ f, f ≠ excluded ∧ newEnds f = s(a,b)
  have H (w : V) (hw : side w = true)
      (p : Relation.ReflTransGen (sideLink ends side removed) u.val w) :
      Relation.ReflTransGen T (inc u) (inc ⟨w,hw⟩) := by
    induction p with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hlink ih =>
      obtain ⟨ha,hb,e,hne,hab | hab⟩ := hlink
      · obtain ⟨ha',hb'⟩ := hab
        apply (ih ha).tail
        refine ⟨lift e (ha' ▸ ha) (hb' ▸ hb),havoid _ _ _ hne,?_⟩
        simpa [ha',hb'] using hlift e (ha' ▸ ha) (hb' ▸ hb)
      · obtain ⟨ha',hb'⟩ := hab
        apply (ih ha).tail
        refine ⟨lift e (ha' ▸ hb) (hb' ▸ ha),havoid _ _ _ hne,?_⟩
        calc
          _ = s(inc ⟨b,hb⟩,inc ⟨a,ha⟩) := by
            simpa [ha',hb'] using hlift e (ha' ▸ hb) (hb' ▸ ha)
          _ = s(inc ⟨a,ha⟩,inc ⟨b,hb⟩) := Sym2.eq_swap
  exact H v.val v.property h


/-- A closure is bridgeless if its old vertices remain mutually reachable
after every edge deletion and each new vertex retains a link to an old vertex. -/
private theorem cap_bridgeless {A B F : Type} (ends : F → Sym2 (A ⊕ B))
    (internal : ∀ f u v, Relation.ReflTransGen
      (fun a b => ∃ e, e ≠ f ∧ ends e = s(a,b)) (Sum.inl u) (Sum.inl v))
    (attached : ∀ f b, ∃ a e, e ≠ f ∧ ends e = s(Sum.inl a,Sum.inr b)) :
    ∀ f u v, ends f = s(u,v) →
      Relation.ReflTransGen (fun a b => ∃ e, e ≠ f ∧ ends e = s(a,b)) u v := by
  intro f u v _
  have near (w : A ⊕ B) : ∃ a, Relation.ReflTransGen
      (fun a b => ∃ e, e ≠ f ∧ ends e = s(a,b)) (Sum.inl a) w ∧
      Relation.ReflTransGen
        (fun a b => ∃ e, e ≠ f ∧ ends e = s(a,b)) w (Sum.inl a) := by
    cases w with
    | inl a => exact ⟨a,.refl,.refl⟩
    | inr b =>
      obtain ⟨a,e,he,hab⟩ := attached f b
      exact ⟨a,.single ⟨e,he,hab⟩,.single ⟨e,he,hab.trans Sym2.eq_swap⟩⟩
  obtain ⟨a,_,hua⟩ := near u
  obtain ⟨b,hbv,_⟩ := near v
  exact (hua.trans (internal f a b)).trans hbv

/-- Two different candidate stubs at each new vertex guarantee a retained
attachment when any one edge is deleted. -/
private theorem cap_attached_after_deletion {A B F : Type} (ends : F → Sym2 (A ⊕ B))
    (stubs : ∀ b, ∃ (a₁ a₂ : A) (e₁ e₂ : F), e₁ ≠ e₂ ∧
      ends e₁ = s(Sum.inl a₁,Sum.inr b) ∧ ends e₂ = s(Sum.inl a₂,Sum.inr b)) :
    ∀ f b, ∃ a e, e ≠ f ∧ ends e = s(Sum.inl a,Sum.inr b) := by
  intro f b
  obtain ⟨a₁,a₂,e₁,e₂,hne,h₁,h₂⟩ := stubs b
  by_cases h : e₁ = f
  · exact ⟨a₂,e₂,fun he => hne (h.trans he.symm),h₂⟩
  · exact ⟨a₁,e₁,h,h₁⟩


/-- A cap cover transfers to a side when the cap construction preserves
the incident edges of each old vertex and the prescribed color. -/
private theorem local_cover_from_cap {V E W F : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    [DecidableEq W] [Fintype F] [DecidableEq F]
    (ends : E → V × V) (side : V → Bool) (C : Set E)
    (newEnds : F → Sym2 W) (extra : V → W) (lift : E → F)
    (hinc : ∀ v, side v = true →
      ∃ eq : {e : E // incident ends v e} ≃ {f : F // extra v ∈ newEnds f},
        ∀ e, (eq e).val = lift e.val)
    (tag : F → Finset (Fin 5)) (hcard : ∀ f, (tag f).card = 2)
    (hC : ∀ e, touches ends side e → e ∈ C → 0 ∈ tag (lift e))
    (heven : ∀ w c, Even ((univ.filter fun f => w ∈ newEnds f ∧ c ∈ tag f).card)) :
    LocalCover ends C side (fun e => tag (lift e)) := by
  classical
  refine ⟨fun e he => ⟨hcard (lift e),hC e he⟩,?_⟩
  intro v hv c
  obtain ⟨eq,heq⟩ := hinc v hv
  have old : (univ.filter (fun e : E => incident ends v e ∧ c ∈ tag (lift e))).card =
      (univ.filter (fun e : {e : E // incident ends v e} => c ∈ tag (lift e.val))).card := by
    rw [← card_map (f := Function.Embedding.subtype _)]
    congr 1
    ext e
    simp [and_comm]
  have new : (univ.filter (fun f : F => extra v ∈ newEnds f ∧ c ∈ tag f)).card =
      (univ.filter (fun f : {f : F // extra v ∈ newEnds f} => c ∈ tag f.val)).card := by
    rw [← card_map (f := Function.Embedding.subtype _)]
    congr 1
    ext f
    simp [and_comm]
  have H := heven (extra v) c
  rw [new] at H
  have hm : (univ.filter (fun e : {e : E // incident ends v e} =>
      c ∈ tag (lift e.val))).map eq.toEmbedding =
      (univ.filter (fun f : {f : F // extra v ∈ newEnds f} => c ∈ tag f.val)) := by
    ext f
    obtain ⟨e,rfl⟩ := eq.surjective f
    simp [heq]
  change Even ((univ.filter (fun e : E => incident ends v e ∧ c ∈ tag (lift e))).card)
  rw [old,← card_map (f := eq.toEmbedding),hm]
  exact H


/-- The two groups of ports are the pairs in the matching indexed by j. -/
private def capGroup (j : Fin 3) (i : Fin 4) : Bool :=
  decide (i = 0 ∨ i = j.succ)

private theorem capGroup_card : ∀ (j : Fin 3) (b : Bool),
    (univ.filter (fun i : Fin 4 => capGroup j i = b)).card = 2 := by decide

private theorem capGroup_zero (j : Fin 3) : capGroup j 0 = true := by simp [capGroup]
private theorem capGroup_succ (j : Fin 3) : capGroup j j.succ = true := by simp [capGroup]

/-- Edges in the two-node cap are old interior edges, the four spokes,
and the edge joining the new vertices. -/
private abbrev NodeCapEdges (I : Type) := I ⊕ Option (Fin 4)

/-- The graph on the old side and two new cubic vertices. -/
private def nodeCapEnds {A I : Type} (inside : I → A × A) (atPort : Fin 4 → A)
    (j : Fin 3) : NodeCapEdges I → Sym2 (A ⊕ Bool)
  | .inl i => s(Sum.inl (inside i).1,Sum.inl (inside i).2)
  | .inr (some p) => s(Sum.inl (atPort p),Sum.inr (capGroup j p))
  | .inr none => s(Sum.inr false,Sum.inr true)

private theorem nodeCap_bridgeless {A I : Type} (inside : I → A × A) (atPort : Fin 4 → A) (j : Fin 3)
    (internal : ∀ f u v, Relation.ReflTransGen (fun a b => ∃ e, e ≠ f ∧
      nodeCapEnds inside atPort j e = s(a,b)) (Sum.inl u) (Sum.inl v)) :
    ∀ f u v, nodeCapEnds inside atPort j f = s(u,v) →
      Relation.ReflTransGen (fun a b => ∃ e, e ≠ f ∧
        nodeCapEnds inside atPort j e = s(a,b)) u v := by
  apply cap_bridgeless _ internal (cap_attached_after_deletion _ ?_)
  intro b
  obtain ⟨p,q,hpq,hset⟩ := card_eq_two.mp (capGroup_card j b)
  have hp : capGroup j p = b := (mem_filter.mp (show p ∈ univ.filter (fun i => capGroup j i = b) by rw [hset]; simp)).2
  have hq : capGroup j q = b := (mem_filter.mp (show q ∈ univ.filter (fun i => capGroup j i = b) by rw [hset]; simp)).2
  exact ⟨atPort p,atPort q,.inr (some p),.inr (some q),by simp [hpq],
    by simp [nodeCapEnds,hp],by simp [nodeCapEnds,hq]⟩


private theorem nodeCap_new_vertex_degree {A I : Type} [DecidableEq A] [Fintype I] [DecidableEq I]
    (inside : I → A × A) (atPort : Fin 4 → A) (j : Fin 3) (b : Bool) :
    (univ.filter (fun e : NodeCapEdges I => Sum.inr b ∈ nodeCapEnds inside atPort j e)).card = 3 := by
  let stubs : Fin 4 ↪ NodeCapEdges I :=
    ⟨fun p => .inr (some p),fun _ _ h => Option.some.inj (Sum.inr.inj h)⟩
  have hstub (p : Fin 4) : stubs p = .inr (some p) := rfl
  let ports := univ.filter (fun i : Fin 4 => capGroup j i = b)
  have heq : (univ.filter (fun e : NodeCapEdges I => Sum.inr b ∈ nodeCapEnds inside atPort j e)) =
      insert (.inr none) (ports.map stubs) := by
    ext e
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_map,hstub]
    cases e with
    | inl x => simp [nodeCapEnds,Sym2.mem_iff]
    | inr x =>
      cases x with
      | none => cases b <;> simp [nodeCapEnds,Sym2.mem_iff]
      | some p => simp [nodeCapEnds,Sym2.mem_iff,ports,eq_comm]
  have hnot : Sum.inr none ∉ ports.map stubs := by
    simp only [mem_map,hstub,Sum.inr.injEq,Option.some_ne_none,
      and_false,exists_false,not_false_eq_true]
  rw [heq,card_insert_of_notMem hnot,card_map,show ports.card = 2 from capGroup_card j b]


/-- A chosen orientation of the two pairs in a matching. -/
private def capPair (j : Fin 3) (b : Bool) : Fin 4 × Fin 4 :=
  if b then (0,j.succ) else
    if j = 0 then (2,3) else if j = 1 then (1,3) else (1,2)

private theorem capPair_mem : ∀ (j : Fin 3) (b : Bool) (p : Fin 4),
    capGroup j p = b ↔ p = (capPair j b).1 ∨ p = (capPair j b).2 := by decide

/-- The edge cap replaces matched pairs of stubs by a single edge. -/
private def edgeCapEnds {A I : Type} (inside : I → A × A) (atPort : Fin 4 → A)
    (j : Fin 3) : I ⊕ Bool → Sym2 A
  | .inl i => s((inside i).1,(inside i).2)
  | .inr b => s(atPort (capPair j b).1,atPort (capPair j b).2)

private theorem edgeCap_bridgeless {A I : Type} (inside : I → A × A) (atPort : Fin 4 → A) (j : Fin 3)
    (internal : ∀ f u v, Relation.ReflTransGen (fun a b => ∃ e, e ≠ f ∧
      edgeCapEnds inside atPort j e = s(a,b)) u v) :
    ∀ f u v, edgeCapEnds inside atPort j f = s(u,v) →
      Relation.ReflTransGen (fun a b => ∃ e, e ≠ f ∧
        edgeCapEnds inside atPort j e = s(a,b)) u v :=
  fun f u v _ => internal f u v

private theorem edgeCap_loopless {A I : Type} (inside : I → A × A) (atPort : Fin 4 → A) (j : Fin 3)
    (hinside : ∀ e, (inside e).1 ≠ (inside e).2)
    (hcross : ∀ b, atPort (capPair j b).1 ≠ atPort (capPair j b).2) :
    ∀ e, ¬ (edgeCapEnds inside atPort j e).IsDiag := by
  intro e
  cases e with
  | inl e => simpa [edgeCapEnds] using hinside e
  | inr b => simpa [edgeCapEnds] using hcross b


private theorem cap_tag_parity {W F : Type} [DecidableEq W] [Fintype F] [DecidableEq F]
    (newEnds : F → Sym2 W) (w : W) (f : Fin 3 ↪ F)
    (hf : ∀ e, w ∈ newEnds e ↔ ∃ i, f i = e)
    (tag : F → Finset (Fin 5))
    (heven : ∀ c, Even ((univ.filter fun e => w ∈ newEnds e ∧ c ∈ tag e).card)) :
    ∀ c, Even ((univ.filter fun i => c ∈ tag (f i)).card) := by
  intro c
  have H : (univ.filter fun i => c ∈ tag (f i)).map f =
      univ.filter (fun e => w ∈ newEnds e ∧ c ∈ tag e) := by
    ext e
    simp only [mem_map,mem_filter,mem_univ,true_and,hf]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,rfl⟩,hi⟩
    · rintro ⟨⟨i,rfl⟩,hi⟩
      exact ⟨i,hi,rfl⟩
  rw [← card_map (f := f),H]
  exact heven c

private theorem nodeCap_tags_distinct {A I : Type} [DecidableEq A] [Fintype I] [DecidableEq I]
    (inside : I → A × A) (atPort : Fin 4 → A) (j : Fin 3)
    (tag : NodeCapEdges I → Finset (Fin 5))
    (hcard : (tag (.inr none)).card = 2)
    (heven : ∀ w c, Even ((univ.filter
      fun e => w ∈ nodeCapEnds inside atPort j e ∧ c ∈ tag e).card)) :
    tag (.inr (some 0)) ≠ tag (.inr (some j.succ)) := by
  let f : Fin 3 → NodeCapEdges I :=
    ![.inr (some 0),.inr (some j.succ),.inr none]
  have inj : Function.Injective f := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp [f, Fin.succ_ne_zero, (Fin.succ_ne_zero j).symm] at h ⊢
  let i : Fin 3 ↪ NodeCapEdges I := ⟨f,inj⟩
  have hi : ∀ e, Sum.inr true ∈ nodeCapEnds inside atPort j e ↔ ∃ k, i k = e := by
    intro e
    cases e with
    | inl x =>
      simp only [nodeCapEnds,Sym2.mem_iff,reduceCtorEq,or_self, false_iff]
      rintro ⟨k,hk⟩
      change f k = .inl x at hk
      fin_cases k <;> simp [f] at hk
    | inr x =>
      cases x with
      | none => exact ⟨fun _ => ⟨2,rfl⟩,fun _ => Sym2.mem_iff.mpr (Or.inr rfl)⟩
      | some p =>
        rw [nodeCapEnds,Sym2.mem_iff]
        simp only [reduceCtorEq,Sum.inr.injEq,false_or]
        rw [eq_comm,capGroup]
        simp only [decide_eq_true_eq]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨0,rfl⟩
          · exact ⟨1,rfl⟩
        · rintro ⟨k,hk⟩
          fin_cases k
          · exact Or.inl (Option.some.inj (Sum.inr.inj hk)).symm
          · exact Or.inr (Option.some.inj (Sum.inr.inj hk)).symm
          · change (Sum.inr none : NodeCapEdges I) = Sum.inr (some p) at hk
            simp at hk
  exact vertex_tags_differ (tag ∘ i) hcard
    (cap_tag_parity _ (Sum.inr true) i hi tag (heven (Sum.inr true)))


/-- Joining the images of representatives of two components makes the
closure connected, provided every vertex of the closure reaches the image. -/
private theorem connected_after_joining_components {A B : Type} (G : SimpleGraph A)
    (H : SimpleGraph B) (map : A → B) (x y : A)
    (hpair : ∀ z, G.Reachable x z ∨ G.Reachable y z)
    (hmap : ∀ u v, G.Adj u v → H.Reachable (map u) (map v))
    (hjoin : H.Reachable (map x) (map y))
    (hexhaust : ∀ b, ∃ a, H.Reachable (map a) b) :
    H.Preconnected := by
  have lift (a b : A) (h : G.Reachable a b) : H.Reachable (map a) (map b) := by
    replace h := (G.reachable_iff_reflTransGen _ _).mp h
    induction h with
    | refl => exact SimpleGraph.Reachable.rfl
    | tail _ h ih => exact ih.trans (hmap _ _ h)
  have root (b : B) : H.Reachable (map x) b := by
    obtain ⟨a,ha⟩ := hexhaust b
    rcases hpair a with h | h
    · exact (lift _ _ h).trans ha
    · exact (hjoin.trans (lift _ _ h)).trans ha
  exact fun a b => (root a).symm.trans (root b)


/-- Index the layer containing the prescribed circuit by zero and turn
a family of cover layers into edge tags. -/
private theorem tags_of_cover {W F : Type} [DecidableEq W] [Fintype F] [DecidableEq F]
    (ends : F → Sym2 W) (C : Finset F) (D : Fin 5 → Finset F)
    (heven : ∀ c w, Even ((D c).filter fun e => w ∈ ends e).card)
    (hcard : ∀ e, (univ.filter fun c => e ∈ D c).card = 2)
    (hC : ∃ c, C ⊆ D c) :
    ∃ tag : F → Finset (Fin 5), (∀ e, (tag e).card = 2) ∧
      (∀ e ∈ C, 0 ∈ tag e) ∧
      (∀ w c, Even ((univ.filter fun e => w ∈ ends e ∧ c ∈ tag e).card)) := by
  obtain ⟨k,hk⟩ := hC
  let swap := Equiv.swap (0 : Fin 5) k
  let tag (e : F) := univ.filter fun c => e ∈ D (swap c)
  have hmap (e : F) : (tag e).map swap.toEmbedding = univ.filter (fun c => e ∈ D c) := by
    ext c
    obtain ⟨b,rfl⟩ := swap.surjective c
    simp [tag]
  refine ⟨tag, fun e => ?_,fun e he => ?_,fun w c => ?_⟩
  · rw [← card_map (f := swap.toEmbedding), hmap]
    exact hcard e
  · simpa [tag,swap] using hk he
  · have hf : (univ.filter fun e => w ∈ ends e ∧ c ∈ tag e) =
        (D (swap c)).filter (fun e => w ∈ ends e) := by
      ext e
      simp [tag,and_comm]
    rw [hf]
    exact heven (swap c) w


/-- The boundary word is the second color of each prescribed port. -/
private theorem word_of_local_cover {V E : Type} [DecidableEq V] [Fintype E]
    (ends : E → V × V) (side : V → Bool) (C : Set E) (port : Fin 4 → E)
    (hport : ∀ i, touches ends side (port i) ∧ port i ∈ C)
    (tag : E → Finset (Fin 5)) (ht : LocalCover ends C side tag) :
    ∃ word : Fin 4 → Fin 4,
      AdmitsWord ends C side port word ∧ ∀ i, tag (port i) = {0,(word i).succ} := by
  classical
  have pair (i : Fin 4) : ∃ c : Fin 4, tag (port i) = {0,c.succ} := by
    obtain ⟨hcard,hzero⟩ := ht.1 _ (hport i).1
    obtain ⟨a,b,hab,hset⟩ := card_eq_two.mp hcard
    have hz := hzero (hport i).2
    rw [hset] at hz
    simp only [mem_insert,mem_singleton] at hz
    have other (d : Fin 5) (hd : d ≠ 0) : ∃ c : Fin 4, d = c.succ := by
      refine ⟨d.pred hd,?_⟩
      simp
    rcases hz with rfl | rfl
    · obtain ⟨c,hc⟩ := other b hab.symm
      exact ⟨c,hset.trans (by rw [hc])⟩
    · obtain ⟨c,hc⟩ := other a hab
      exact ⟨c,hset.trans (by rw [hc,pair_comm])⟩
  choose word hw using pair
  exact ⟨word,⟨tag,ht,hw⟩,hw⟩


/-- The boundary word of the edge cap is constant on its two chosen pairs. -/
private theorem edgeCap_paired_word {F : Type} (tag : F → Finset (Fin 5))
    (cap : Bool → F) (j : Fin 3) (word : Fin 4 → Fin 4)
    (hw : ∀ i, tag (cap (capGroup j i)) = {0,(word i).succ}) :
    Paired j word := by
  have same (i k : Fin 4) (h : capGroup j i = capGroup j k) : word i = word k := by
    have htag : ({0,(word i).succ} : Finset (Fin 5)) = {0,(word k).succ} :=
      (hw i).symm.trans ((congrArg (tag ∘ cap) h).trans (hw k))
    have hm : (word i).succ ∈ ({0,(word k).succ} : Finset (Fin 5)) := by rw [← htag]; simp
    simpa using hm
  fin_cases j
  · exact ⟨same 0 1 (by decide),same 2 3 (by decide)⟩
  · exact ⟨same 0 2 (by decide),same 1 3 (by decide)⟩
  · exact ⟨same 0 3 (by decide),same 1 2 (by decide)⟩

/-- The first pair in the node cap supplies distinct second colors. -/
private theorem nodeCap_distinct_word {A I : Type} [DecidableEq A] [Fintype I] [DecidableEq I]
    (inside : I → A × A) (atPort : Fin 4 → A) (j : Fin 3)
    (tag : NodeCapEdges I → Finset (Fin 5)) (word : Fin 4 → Fin 4)
    (hw : ∀ i, tag (.inr (some i)) = {0,(word i).succ})
    (hcard : (tag (.inr none)).card = 2)
    (heven : ∀ w c, Even ((univ.filter
      fun e => w ∈ nodeCapEnds inside atPort j e ∧ c ∈ tag e).card)) :
    word 0 ≠ word j.succ := by
  intro h
  exact nodeCap_tags_distinct inside atPort j tag hcard heven
    ((hw 0).trans (h ▸ (hw j.succ).symm))


private abbrev OldSide {V : Type} (side : V → Bool) := {v : V // side v = true}
private abbrev Interior {V E : Type} (ends : E → V × V) (side : V → Bool) :=
  {e : E // side (ends e).1 = true ∧ side (ends e).2 = true}
private abbrev Boundary {V E : Type} (ends : E → V × V) (side : V → Bool) :=
  {e : E // side (ends e).1 ≠ side (ends e).2}

private def oldEnds {V E : Type} (ends : E → V × V) (side : V → Bool) (e : Interior ends side) :
    OldSide side × OldSide side :=
  (⟨(ends e.val).1,e.property.1⟩,⟨(ends e.val).2,e.property.2⟩)

private def portEndpoint {V E : Type} (ends : E → V × V) (side : V → Bool) (e : Boundary ends side) :
    OldSide side :=
  if h : side (ends e.val).1 = true then ⟨(ends e.val).1,h⟩
  else ⟨(ends e.val).2,by
    have hn := e.property
    cases h' : side (ends e.val).1 <;> cases h'' : side (ends e.val).2 <;> simp_all⟩

private theorem portEndpoint_incident {V E : Type} [DecidableEq V] (ends : E → V × V)
    (side : V → Bool) (e : Boundary ends side) (v : OldSide side) :
    incident ends v.val e.val ↔ portEndpoint ends side e = v := by
  unfold portEndpoint incident
  split
  · rename_i h
    rw [Subtype.ext_iff]
    change ((ends e.val).1 = v.val ∨ (ends e.val).2 = v.val) ↔ (ends e.val).1 = v.val
    refine or_iff_left ?_
    intro h'
    exact e.property (h.trans (h' ▸ v.property).symm)
  · rename_i h
    rw [Subtype.ext_iff]
    change ((ends e.val).1 = v.val ∨ (ends e.val).2 = v.val) ↔ (ends e.val).2 = v.val
    refine or_iff_right ?_
    intro h'
    exact h (h' ▸ v.property)

/-- Every edge incident to an old vertex is either interior or a boundary port. -/
private theorem split_incident_edges {V E : Type} [DecidableEq V] (ends : E → V × V)
    (side : V → Bool) (v : OldSide side) {e : E} (he : incident ends v.val e) :
    (side (ends e).1 = true ∧ side (ends e).2 = true) ∨ side (ends e).1 ≠ side (ends e).2 := by
  have hv := v.property
  rcases he with h | h
  · rw [h,hv]
    cases side (ends e).2 <;> simp
  · rw [h,hv]
    cases side (ends e).1 <;> simp

/-- The two stubs in an alternate pair have different old endpoints. -/
private theorem distinct_endpoints_from_components {V E : Type} [DecidableEq V]
    (ends : E → V × V) (side : V → Bool) (C : Finset E)
    (e f : Boundary ends side)
    (de df : SideEdges ends side C) (he : de.val = e.val) (hf : df.val = f.val)
    (hdist : (sideLineGraph ends side C).connectedComponentMk de ≠
      (sideLineGraph ends side C).connectedComponentMk df) :
    portEndpoint ends side e ≠ portEndpoint ends side f := by
  intro h
  have hne : de ≠ df := fun h' => hdist (congrArg _ h')
  let v := portEndpoint ends side e
  have h1 := (portEndpoint_incident ends side e v).mpr rfl
  have h2 := (portEndpoint_incident ends side f v).mpr h.symm
  exact hdist (SimpleGraph.ConnectedComponent.sound
    (SimpleGraph.Adj.reachable ⟨hne,v.val,v.property,he.symm ▸ h1,hf.symm ▸ h2⟩))


private def nodeImage {V E : Type} (ends : E → V × V) (side : V → Bool)
    (port : Fin 4 ≃ Boundary ends side) (e : E) : NodeCapEdges (Interior ends side) :=
  if hi : side (ends e).1 = true ∧ side (ends e).2 = true then .inl ⟨e,hi⟩
  else if hb : side (ends e).1 ≠ side (ends e).2 then .inr (some (port.symm ⟨e,hb⟩))
  else .inr none

@[simp] private theorem nodeImage_internal {V E : Type} (ends : E → V × V) (side : V → Bool)
    (port : Fin 4 ≃ Boundary ends side) (e : Interior ends side) :
    nodeImage ends side port e.val = .inl e := by simp [nodeImage,e.property]

@[simp] private theorem nodeImage_port {V E : Type} (ends : E → V × V) (side : V → Bool)
    (port : Fin 4 ≃ Boundary ends side) (i : Fin 4) :
    nodeImage ends side port (port i).val = .inr (some i) := by
  have hn := (port i).property
  have hnot : ¬ (side (ends (port i).val).1 = true ∧ side (ends (port i).val).2 = true) :=
    fun h => hn (h.1.trans h.2.symm)
  simp [nodeImage,hnot,hn]

private theorem nodeCap_incidence {V E : Type} [DecidableEq V] (ends : E → V × V)
    (side : V → Bool) (port : Fin 4 ≃ Boundary ends side) (j : Fin 3) (v : OldSide side) :
    ∃ eq : {e : E // incident ends v.val e} ≃
      {f : NodeCapEdges (Interior ends side) //
        Sum.inl v ∈ nodeCapEnds (oldEnds ends side) (portEndpoint ends side ∘ port) j f},
      ∀ e, (eq e).val = nodeImage ends side port e.val := by
  let newEnds := nodeCapEnds (oldEnds ends side) (portEndpoint ends side ∘ port) j
  have int (i : Interior ends side) :
      Sum.inl v ∈ newEnds (.inl i) ↔ incident ends v.val i.val := by
    simp [newEnds,nodeCapEnds,oldEnds,incident,Sym2.mem_iff,Subtype.ext_iff,eq_comm]
  have stub (i : Fin 4) :
      Sum.inl v ∈ newEnds (.inr (some i)) ↔ incident ends v.val (port i).val := by
    rw [portEndpoint_incident ends side (port i) v]
    simp [newEnds,nodeCapEnds,Sym2.mem_iff,eq_comm]
  have zero : Sum.inl v ∉ newEnds (.inr none) := by simp [newEnds,nodeCapEnds,Sym2.mem_iff]
  let map (e : {e : E // incident ends v.val e}) :
      {f : NodeCapEdges (Interior ends side) // Sum.inl v ∈ newEnds f} :=
    ⟨nodeImage ends side port e.val, by
      rcases split_incident_edges ends side v e.property with hi | hb
      · rw [nodeImage_internal ends side port ⟨e.val,hi⟩]
        exact (int _).mpr e.property
      · let i := port.symm ⟨e.val,hb⟩
        have he : (port i).val = e.val := congrArg Subtype.val (port.apply_symm_apply _)
        rw [← he,nodeImage_port]
        exact (stub _).mpr (he.symm ▸ e.property)⟩
  have pull (e : {e : E // incident ends v.val e}) :
      (match (map e).val with
       | .inl i => some i.val
       | .inr (some i) => some (port i).val
       | .inr none => none) = some e.val := by
    change (match nodeImage ends side port e.val with
       | .inl i => some i.val
       | .inr (some i) => some (port i).val
       | .inr none => none) = some e.val
    rcases split_incident_edges ends side v e.property with hi | hb
    · rw [nodeImage_internal ends side port ⟨e.val,hi⟩]
    · let i := port.symm ⟨e.val,hb⟩
      have he : (port i).val = e.val := congrArg Subtype.val (port.apply_symm_apply _)
      rw [← he,nodeImage_port]
  have hinj : Function.Injective map := by
    intro e f h
    apply Subtype.ext
    exact Option.some.inj ((pull e).symm.trans (h ▸ pull f))
  have hsurj : Function.Surjective map := by
    rintro ⟨f,hf⟩
    cases f with
    | inl i =>
      exact ⟨⟨i.val,(int i).mp hf⟩,Subtype.ext (nodeImage_internal ends side port i)⟩
    | inr x =>
      cases x with
      | none => exact (zero hf).elim
      | some i => exact ⟨⟨(port i).val,(stub i).mp hf⟩,Subtype.ext (nodeImage_port ends side port i)⟩
  exact ⟨Equiv.ofBijective map ⟨hinj,hsurj⟩,fun _ => rfl⟩


private def collapseCap {I : Type} (j : Fin 3) : NodeCapEdges I → I ⊕ Bool
  | .inl i => .inl i
  | .inr (some p) => .inr (capGroup j p)
  | .inr none => .inr false

private theorem collapseCap_incidence {A I : Type} [DecidableEq A]
    (inside : I → A × A) (atPort : Fin 4 → A) (j : Fin 3) (v : A)
    (hcross : ∀ b, atPort (capPair j b).1 ≠ atPort (capPair j b).2) :
    ∃ eq : {e : NodeCapEdges I // Sum.inl v ∈ nodeCapEnds inside atPort j e} ≃
      {f : I ⊕ Bool // v ∈ edgeCapEnds inside atPort j f},
      ∀ e, (eq e).val = collapseCap j e.val := by
  have no : ¬ Sum.inl v ∈ nodeCapEnds inside atPort j (.inr none) :=
    by simp [nodeCapEnds,Sym2.mem_iff]
  have hint (i : I) :
      Sum.inl v ∈ nodeCapEnds inside atPort j (.inl i) ↔
        v ∈ edgeCapEnds inside atPort j (.inl i) := by
    simp [nodeCapEnds,edgeCapEnds,Sym2.mem_iff]
  have hport (p : Fin 4) :
      Sum.inl v ∈ nodeCapEnds inside atPort j (.inr (some p)) ↔ v = atPort p := by
    simp [nodeCapEnds,Sym2.mem_iff]
  have hn (p : Fin 4) (h : v = atPort p) : v ∈ edgeCapEnds inside atPort j (.inr (capGroup j p)) := by
    have hs := (capPair_mem j (capGroup j p) p).mp rfl
    simp only [edgeCapEnds,Sym2.mem_iff]
    exact hs.elim (fun he => Or.inl (h.trans (congrArg atPort he))) (fun he => Or.inr (h.trans (congrArg atPort he)))
  let map (e : {e : NodeCapEdges I // Sum.inl v ∈ nodeCapEnds inside atPort j e}) :
      {f : I ⊕ Bool // v ∈ edgeCapEnds inside atPort j f} :=
    ⟨collapseCap j e.val,by
      obtain ⟨e,h⟩ := e
      cases e with
      | inl i => exact (hint i).mp h
      | inr p =>
        cases p with
        | none => exact (no h).elim
        | some p => exact hn p ((hport p).mp h)⟩
  have hinj : Function.Injective map := by
    rintro ⟨e,he⟩ ⟨f,hf⟩ h
    have hc : collapseCap j e = collapseCap j f := congrArg Subtype.val h
    apply Subtype.ext
    change e = f
    cases e with
    | inl e =>
      cases f with
      | inl f => exact congrArg Sum.inl (Sum.inl.inj hc)
      | inr f => cases f <;> simp [collapseCap] at hc
    | inr e =>
      cases e with
      | none => exact (no he).elim
      | some p =>
        cases f with
        | inl f => simp [collapseCap] at hc
        | inr f =>
          cases f with
          | none => exact (no hf).elim
          | some q =>
            have hb : capGroup j p = capGroup j q := Sum.inr.inj hc
            have hp := (capPair_mem j (capGroup j p) p).mp rfl
            have hq := (capPair_mem j (capGroup j p) q).mp hb.symm
            have hpq : atPort p = atPort q := ((hport p).mp he).symm.trans ((hport q).mp hf)
            have hne := hcross (capGroup j p)
            rcases hp with h | h <;> rcases hq with k | k
            · exact congrArg (fun i => Sum.inr (some i)) (h.trans k.symm)
            · exact (hne (h ▸ k ▸ hpq)).elim
            · exact (hne (k ▸ h ▸ hpq.symm)).elim
            · exact congrArg (fun i => Sum.inr (some i)) (h.trans k.symm)
  have hsurj : Function.Surjective map := by
    rintro ⟨f,hf⟩
    cases f with
    | inl i => exact ⟨⟨.inl i,(hint i).mpr hf⟩,rfl⟩
    | inr b =>
      simp only [edgeCapEnds,Sym2.mem_iff] at hf
      obtain ⟨p,hp,hv⟩ : ∃ p, capGroup j p = b ∧ v = atPort p := by
        rcases hf with h | h
        · exact ⟨(capPair j b).1,(capPair_mem j b _).mpr (Or.inl rfl),h⟩
        · exact ⟨(capPair j b).2,(capPair_mem j b _).mpr (Or.inr rfl),h⟩
      exact ⟨⟨.inr (some p),(hport p).mpr hv⟩,Subtype.ext (congrArg Sum.inr hp)⟩
  exact ⟨Equiv.ofBijective map ⟨hinj,hsurj⟩,fun _ => rfl⟩


private theorem incidence_card_congr {E F : Type} [Fintype E] [Fintype F]
    [DecidableEq E] [DecidableEq F] (P : E → Prop) (Q : F → Prop)
    [DecidablePred P] [DecidablePred Q]
    (eq : {e // P e} ≃ {f // Q f})
    (C : Finset E) (D : Finset F)
    (h : ∀ e : {e // P e}, e.val ∈ C ↔ (eq e).val ∈ D) :
    (C.filter P).card = (D.filter Q).card := by
  classical
  let A : Finset {e // P e} := univ.filter fun e => e.val ∈ C
  let B : Finset {f // Q f} := univ.filter fun f => f.val ∈ D
  have ha : A.map (Function.Embedding.subtype _) = C.filter P := by
    ext e
    simp [A]
  have hb : B.map (Function.Embedding.subtype _) = D.filter Q := by
    ext f
    simp [B]
  have hab : A.map eq.toEmbedding = B := by
    ext f
    obtain ⟨e,rfl⟩ := eq.surjective f
    simp [A,B,h]
  rw [← ha,← hb,card_map,card_map,← hab,card_map]


private noncomputable def nodeSelected {V E : Type} (ends : E → V × V) (side : V → Bool)
    [Fintype E] [DecidableEq E] (C : Finset E) : Finset (NodeCapEdges (Interior ends side)) := by
  classical
  exact univ.filter fun
    | .inl i => i.val ∈ C
    | .inr (some _) => True
    | .inr none => False

private noncomputable def edgeSelected {V E : Type} (ends : E → V × V) (side : V → Bool)
    [Fintype E] [DecidableEq E] (C : Finset E) : Finset (Interior ends side ⊕ Bool) := by
  classical
  exact univ.filter fun
    | .inl i => i.val ∈ C
    | .inr _ => True

private theorem selected_nodeImage_iff {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → V × V) (side : V → Bool) (C : Finset E)
    (port : Fin 4 ≃ Boundary ends side)
    (hp : ∀ i, (port i).val ∈ C) (v : OldSide side) (e : E)
    (he : incident ends v.val e) :
    nodeImage ends side port e ∈ nodeSelected ends side C ↔ e ∈ C := by
  rcases split_incident_edges ends side v he with hi | hb
  · rw [nodeImage_internal ends side port ⟨e,hi⟩]
    simp only [nodeSelected,mem_filter,mem_univ,true_and]
  · let i := port.symm ⟨e,hb⟩
    have h : (port i).val = e := congrArg Subtype.val (port.apply_symm_apply _)
    rw [← h,nodeImage_port]
    simp [nodeSelected, hp i]

private theorem selected_edgeImage_iff {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → V × V) (side : V → Bool) (C : Finset E)
    (port : Fin 4 ≃ Boundary ends side) (j : Fin 3)
    (hp : ∀ i, (port i).val ∈ C) (v : OldSide side) (e : E)
    (he : incident ends v.val e) :
    collapseCap j (nodeImage ends side port e) ∈ edgeSelected ends side C ↔ e ∈ C := by
  rcases split_incident_edges ends side v he with hi | hb
  · rw [nodeImage_internal ends side port ⟨e,hi⟩,collapseCap]
    simp only [edgeSelected,mem_filter,mem_univ,true_and]
  · let i := port.symm ⟨e,hb⟩
    have h : (port i).val = e := congrArg Subtype.val (port.apply_symm_apply _)
    rw [← h,nodeImage_port]
    simp [edgeSelected,collapseCap,hp i]

private theorem nodeSelected_at_new {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → V × V) (side : V → Bool) (C : Finset E)
    (port : Fin 4 ≃ Boundary ends side) (j : Fin 3) (b : Bool) :
    ((nodeSelected ends side C).filter (fun e => Sum.inr b ∈
      nodeCapEnds (oldEnds ends side) (portEndpoint ends side ∘ port) j e)).card = 2 := by
  let emb : Fin 4 ↪ NodeCapEdges (Interior ends side) :=
    ⟨fun p => .inr (some p),fun _ _ h => Option.some.inj (Sum.inr.inj h)⟩
  have hstub (p : Fin 4) : emb p = .inr (some p) := rfl
  have hEq : (nodeSelected ends side C).filter (fun e => Sum.inr b ∈
      nodeCapEnds (oldEnds ends side) (portEndpoint ends side ∘ port) j e) =
      (univ.filter (fun i => capGroup j i = b)).map emb := by
    ext e
    simp only [nodeSelected, mem_filter,mem_univ,true_and,mem_map,hstub]
    cases e with
    | inl i => simp [nodeCapEnds,Sym2.mem_iff]
    | inr p =>
      cases p with
      | none => simp
      | some p => simp [nodeCapEnds,Sym2.mem_iff,eq_comm]
  rw [hEq,card_map,capGroup_card]


private theorem edgeCap_incidence {V E : Type} [DecidableEq V] (ends : E → V × V)
    (side : V → Bool) (port : Fin 4 ≃ Boundary ends side) (j : Fin 3) (v : OldSide side)
    (hcross : ∀ b, portEndpoint ends side (port (capPair j b).1) ≠
      portEndpoint ends side (port (capPair j b).2)) :
    ∃ eq : {e : E // incident ends v.val e} ≃
      {f : Interior ends side ⊕ Bool //
        v ∈ edgeCapEnds (oldEnds ends side) (portEndpoint ends side ∘ port) j f},
      ∀ e, (eq e).val = collapseCap j (nodeImage ends side port e.val) := by
  obtain ⟨e₁,h₁⟩ := nodeCap_incidence ends side port j v
  obtain ⟨e₂,h₂⟩ :=
    collapseCap_incidence (oldEnds ends side) (portEndpoint ends side ∘ port) j v hcross
  exact ⟨e₁.trans e₂,fun e => (h₂ (e₁ e)).trans (congrArg _ (h₁ e))⟩

private theorem nodeCap_selected_even {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → V × V) (side : V → Bool) (C : Finset E)
    (port : Fin 4 ≃ Boundary ends side) (j : Fin 3)
    (hp : ∀ i, (port i).val ∈ C) (hC : EvenEdges ends C) :
    ∀ w : OldSide side ⊕ Bool, Even ((nodeSelected ends side C).filter
      (fun e => w ∈ nodeCapEnds (oldEnds ends side) (portEndpoint ends side ∘ port) j e)).card := by
  intro w
  cases w with
  | inl v =>
    obtain ⟨eq,hq⟩ := nodeCap_incidence ends side port j v
    rw [← incidence_card_congr _ _ eq C (nodeSelected ends side C) (fun e => by
      rw [hq]
      exact (selected_nodeImage_iff ends side C port hp v e.val e.property).symm)]
    exact hC v.val
  | inr b =>
    rw [nodeSelected_at_new ends side C port j b]
    exact ⟨1,rfl⟩

private theorem edgeCap_selected_even {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → V × V) (side : V → Bool) (C : Finset E)
    (port : Fin 4 ≃ Boundary ends side) (j : Fin 3)
    (hcross : ∀ b, portEndpoint ends side (port (capPair j b).1) ≠
      portEndpoint ends side (port (capPair j b).2))
    (hp : ∀ i, (port i).val ∈ C) (hC : EvenEdges ends C) :
    ∀ w : OldSide side, Even ((edgeSelected ends side C).filter
      (fun e => w ∈ edgeCapEnds (oldEnds ends side) (portEndpoint ends side ∘ port) j e)).card := by
  intro v
  obtain ⟨eq,hq⟩ := edgeCap_incidence ends side port j v hcross
  rw [← incidence_card_congr _ _ eq C (edgeSelected ends side C) (fun e => by
    rw [hq]
    exact (selected_edgeImage_iff ends side C port j hp v e.val e.property).symm)]
  exact hC v.val


private theorem orientation_exists {W F : Type} (ends : F → Sym2 W) :
    ∃ orient : F → W × W, ∀ f, ends f = s((orient f).1,(orient f).2) := by
  classical
  have h (f : F) : ∃ p : W × W, ends f = s(p.1,p.2) := by
    induction ends f using Sym2.ind with
    | h u v => exact ⟨(u,v),rfl⟩
  exact ⟨fun f => Classical.choose (h f),fun f => Classical.choose_spec (h f)⟩

private theorem incidence_orientation {W F : Type} [DecidableEq W]
    (ends : F → Sym2 W) (orient : F → W × W) (hf : ∀ f, ends f = s((orient f).1,(orient f).2))
    (w : W) (f : F) : incident orient w f ↔ w ∈ ends f := by
  simp [incident,hf,Sym2.mem_iff,eq_comm]

/-- Connectivity of the line graph of a nonempty even edge set gives the
source's minimal-even definition of a circuit. -/
private theorem minimal_even_of_connected {W F : Type} [DecidableEq W] [Fintype F] [DecidableEq F]
    (ends : F → Sym2 W) (orient : F → W × W) (hf : ∀ f, ends f = s((orient f).1,(orient f).2))
    (C : Finset F) (hcubic : ∀ w, (univ.filter fun f => w ∈ ends f).card ≤ 3)
    (heven : ∀ w, Even ((C.filter fun f => w ∈ ends f).card))
    (hconn : (sideLineGraph orient (fun _ => true) C).Preconnected) :
    ∀ X ⊆ C, X.Nonempty → (∀ w, Even ((X.filter fun f => w ∈ ends f).card)) → X = C := by
  have same (S : Finset F) (w : W) :
      S.filter (incident orient w) = S.filter (fun f => w ∈ ends f) :=
    filter_congr fun f _ => incidence_orientation ends orient hf w f
  intro X hx hne he
  refine circuit_of_connected_lineGraph orient C ?_ ?_ hconn X hx hne ?_
  · intro w
    rw [same]
    exact hcubic w
  · intro w
    rw [same]
    exact heven w
  · intro w
    rw [same]
    exact he w


/-- Incidence-preserving cap maps give a homomorphism on the selected
side's line graph. -/
private theorem selected_lineGraph_map {V E W F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq W]
    (ends : E → V × V) (side : V → Bool) (C : Finset E)
    (newEnds : F → Sym2 W) (orient : F → W × W)
    (hor : ∀ f, newEnds f = s((orient f).1,(orient f).2)) (D : Finset F)
    (inc : OldSide side → W) (lift : E → F)
    (hlift : ∀ e, touches ends side e → e ∈ C → lift e ∈ D)
    (hinc : ∀ v : OldSide side,
      ∃ eq : {e : E // incident ends v.val e} ≃ {f : F // inc v ∈ newEnds f},
        ∀ e, (eq e).val = lift e.val) :
    let map : SideEdges ends side C → SideEdges orient (fun _ => true) D :=
      fun e => ⟨lift e.val,hlift e.val e.property.2 e.property.1,Or.inl rfl⟩
    ∀ e f, (sideLineGraph ends side C).Adj e f →
      (sideLineGraph orient (fun _ => true) D).Adj (map e) (map f) := by
  dsimp only
  rintro e f ⟨hne,v,hv,hev,hfv⟩
  let w : OldSide side := ⟨v,hv⟩
  obtain ⟨eq,heq⟩ := hinc w
  refine ⟨?_,inc w,rfl,?_,?_⟩
  · intro h
    apply hne
    have hh := congrArg Subtype.val h
    change lift e.val = lift f.val at hh
    apply Subtype.ext
    have hs : (⟨e.val,hev⟩ : {g : E // incident ends v g}) = ⟨f.val,hfv⟩ :=
      eq.injective (Subtype.ext ((heq ⟨e.val,hev⟩).trans
        (hh.trans (heq ⟨f.val,hfv⟩).symm)))
    exact congrArg (fun g : {g : E // incident ends v g} => g.val) hs
  · apply (incidence_orientation newEnds orient hor _ _).mpr
    change inc w ∈ newEnds (lift e.val)
    rw [← heq ⟨e.val,hev⟩]
    exact (eq ⟨e.val,hev⟩).property
  · apply (incidence_orientation newEnds orient hor _ _).mpr
    change inc w ∈ newEnds (lift f.val)
    rw [← heq ⟨f.val,hfv⟩]
    exact (eq ⟨f.val,hfv⟩).property


private theorem two_component_reps {A : Type} [Fintype A] (G : SimpleGraph A)
    (hcard : Nat.card G.ConnectedComponent = 2) {x y : A}
    (hne : G.connectedComponentMk x ≠ G.connectedComponentMk y) :
    ∀ z, G.Reachable x z ∨ G.Reachable y z := by
  classical
  letI := Fintype.ofFinite G.ConnectedComponent
  have hC : Fintype.card G.ConnectedComponent = 2 :=
    (Nat.card_eq_fintype_card (α := G.ConnectedComponent)).symm.trans hcard
  have hs : ({G.connectedComponentMk x,G.connectedComponentMk y} : Finset G.ConnectedComponent) = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by simp [hC,hne])
  intro z
  have hz : G.connectedComponentMk z ∈
      ({G.connectedComponentMk x,G.connectedComponentMk y} : Finset G.ConnectedComponent) := by
    rw [hs]
    exact mem_univ _
  simp only [mem_insert,mem_singleton] at hz
  exact hz.elim (fun h => Or.inl (SimpleGraph.ConnectedComponent.exact h.symm))
    (fun h => Or.inr (SimpleGraph.ConnectedComponent.exact h.symm))

private theorem touches_incident {V E : Type} [DecidableEq V] (ends : E → V × V)
    (side : V → Bool) {e : E} (he : touches ends side e) :
    ∃ v : OldSide side, incident ends v.val e := by
  rcases he with h | h
  · exact ⟨⟨(ends e).1,h⟩,Or.inl rfl⟩
  · exact ⟨⟨(ends e).2,h⟩,Or.inr rfl⟩

private theorem cross_touches {V E : Type} (ends : E → V × V)
    (side : V → Bool) (e : Boundary ends side) :
    touches ends side e.val := by
  have h := e.property
  unfold touches
  cases h₁ : side (ends e.val).1 <;> cases h₂ : side (ends e.val).2 <;> simp_all

private def selectedPort {V E : Type} (ends : E → V × V) (side : V → Bool)
    (C : Finset E) (port : Fin 4 ≃ Boundary ends side)
    (hp : ∀ i, (port i).val ∈ C) (i : Fin 4) : SideEdges ends side C :=
  ⟨(port i).val,hp i,cross_touches ends side (port i)⟩

private theorem nodeCap_selected_connected {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → V × V) (side : V → Bool) (C : Finset E)
    (port : Fin 4 ≃ Boundary ends side) (j : Fin 3) (hp : ∀ i, (port i).val ∈ C)
    (hcard : Nat.card (sideLineGraph ends side C).ConnectedComponent = 2)
    (hjoin : (sideLineGraph ends side C).connectedComponentMk (selectedPort ends side C port hp 0) ≠
      (sideLineGraph ends side C).connectedComponentMk (selectedPort ends side C port hp j.succ))
    (orient : NodeCapEdges (Interior ends side) → (OldSide side ⊕ Bool) × (OldSide side ⊕ Bool))
    (hor : ∀ f, nodeCapEnds (oldEnds ends side) (portEndpoint ends side ∘ port) j f =
      s((orient f).1,(orient f).2)) :
    (sideLineGraph orient (fun _ => true) (nodeSelected ends side C)).Preconnected := by
  let G := sideLineGraph ends side C
  let D := nodeSelected ends side C
  let H := sideLineGraph orient (fun _ => true) D
  have hlift (e : E) (ht : touches ends side e) (he : e ∈ C) :
      nodeImage ends side port e ∈ D := by
    obtain ⟨v,hv⟩ := touches_incident ends side ht
    exact (selected_nodeImage_iff ends side C port hp v e hv).mpr he
  let map (e : SideEdges ends side C) : SideEdges orient (fun _ => true) D :=
    ⟨nodeImage ends side port e.val,hlift e.val e.property.2 e.property.1,Or.inl rfl⟩
  let x := selectedPort ends side C port hp 0
  let y := selectedPort ends side C port hp j.succ
  refine connected_after_joining_components G H map x y (two_component_reps G hcard hjoin)
    (fun e f h => ?_) ?_ ?_
  · exact SimpleGraph.Adj.reachable (selected_lineGraph_map ends side C _ orient hor D
      Sum.inl (nodeImage ends side port) hlift (nodeCap_incidence ends side port j) e f h)
  · have hx : (map x).val = .inr (some 0) := nodeImage_port ends side port 0
    have hy : (map y).val = .inr (some j.succ) := nodeImage_port ends side port j.succ
    apply SimpleGraph.Adj.reachable
    refine ⟨?_,Sum.inr true,rfl,?_,?_⟩
    · intro h
      have hh := hx.symm.trans ((congrArg Subtype.val h).trans hy)
      exact Fin.succ_ne_zero j (Option.some.inj (Sum.inr.inj hh)).symm
    · apply (incidence_orientation _ _ hor _ _).mpr
      rw [hx]
      exact Sym2.mem_iff.mpr (Or.inr (congrArg Sum.inr (capGroup_zero j).symm))
    · apply (incidence_orientation _ _ hor _ _).mpr
      rw [hy]
      exact Sym2.mem_iff.mpr (Or.inr (congrArg Sum.inr (capGroup_succ j).symm))
  · rintro ⟨f,hf,_⟩
    cases f with
    | inl e =>
      have he : e.val ∈ C := by simpa [D,nodeSelected] using hf
      let g : SideEdges ends side C := ⟨e.val,he,Or.inl e.property.1⟩
      have hh : map g = ⟨.inl e,hf,Or.inl rfl⟩ :=
        Subtype.ext (nodeImage_internal ends side port e)
      exact ⟨g,by rw [← hh]⟩
    | inr p =>
      cases p with
      | none => exact (by simpa [D,nodeSelected] using hf : False).elim
      | some p =>
        let g := selectedPort ends side C port hp p
        have hh : map g = ⟨.inr (some p),hf,Or.inl rfl⟩ :=
          Subtype.ext (nodeImage_port ends side port p)
        exact ⟨g,by rw [← hh]⟩


private theorem edgeCap_selected_connected {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → V × V) (side : V → Bool) (C : Finset E)
    (port : Fin 4 ≃ Boundary ends side) (j : Fin 3) (hp : ∀ i, (port i).val ∈ C)
    (hcard : Nat.card (sideLineGraph ends side C).ConnectedComponent = 2)
    (hjoin : (sideLineGraph ends side C).connectedComponentMk (selectedPort ends side C port hp 0) ≠
      (sideLineGraph ends side C).connectedComponentMk (selectedPort ends side C port hp j.succ))
    (hcross : ∀ b, portEndpoint ends side (port (capPair j b).1) ≠
      portEndpoint ends side (port (capPair j b).2))
    (orient : (Interior ends side ⊕ Bool) → OldSide side × OldSide side)
    (hor : ∀ f, edgeCapEnds (oldEnds ends side) (portEndpoint ends side ∘ port) j f =
      s((orient f).1,(orient f).2)) :
    (sideLineGraph orient (fun _ => true) (edgeSelected ends side C)).Preconnected := by
  let G := sideLineGraph ends side C
  let D := edgeSelected ends side C
  let H := sideLineGraph orient (fun _ => true) D
  let lift := collapseCap j ∘ nodeImage ends side port
  have hlift (e : E) (ht : touches ends side e) (he : e ∈ C) : lift e ∈ D := by
    obtain ⟨v,hv⟩ := touches_incident ends side ht
    exact (selected_edgeImage_iff ends side C port j hp v e hv).mpr he
  let map (e : SideEdges ends side C) : SideEdges orient (fun _ => true) D :=
    ⟨lift e.val,hlift e.val e.property.2 e.property.1,Or.inl rfl⟩
  let x := selectedPort ends side C port hp 0
  let y := selectedPort ends side C port hp j.succ
  refine connected_after_joining_components G H map x y (two_component_reps G hcard hjoin)
    (fun e f h => ?_) ?_ ?_
  · exact SimpleGraph.Adj.reachable (selected_lineGraph_map ends side C _ orient hor D
      id lift hlift (fun v => edgeCap_incidence ends side port j v hcross) e f h)
  · have hh : map x = map y := by
      apply Subtype.ext
      change lift (port 0).val = lift (port j.succ).val
      simp [lift,collapseCap,capGroup_zero,capGroup_succ]
    rw [hh]
  · rintro ⟨f,hf,_⟩
    cases f with
    | inl e =>
      have he : e.val ∈ C := by simpa [D,edgeSelected] using hf
      let g : SideEdges ends side C := ⟨e.val,he,Or.inl e.property.1⟩
      have hh : map g = ⟨.inl e,hf,Or.inl rfl⟩ :=
        Subtype.ext (by change lift e.val = _; simp [lift,collapseCap])
      exact ⟨g,by rw [← hh]⟩
    | inr b =>
      let i := (capPair j b).1
      let g := selectedPort ends side C port hp i
      have hp' : capGroup j i = b := (capPair_mem j b i).mpr (Or.inl rfl)
      have hh : map g = ⟨.inr b,hf,Or.inl rfl⟩ :=
        Subtype.ext (by change lift (port i).val = _; simp [lift,collapseCap,hp'])
      exact ⟨g,by rw [← hh]⟩


private theorem nodeCap_cubic {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → V × V) (side : V → Bool) (port : Fin 4 ≃ Boundary ends side)
    (j : Fin 3) (hcubic : ∀ v, (univ.filter (incident ends v)).card = 3) :
    ∀ w : OldSide side ⊕ Bool, (univ.filter (fun e => w ∈
       nodeCapEnds (oldEnds ends side) (portEndpoint ends side ∘ port) j e)).card = 3 := by
  intro w
  cases w with
  | inl v =>
    obtain ⟨eq,_⟩ := nodeCap_incidence ends side port j v
    rw [← incidence_card_congr _ _ eq univ univ (fun _ => by simp)]
    exact hcubic v.val
  | inr b => exact nodeCap_new_vertex_degree (oldEnds ends side) (portEndpoint ends side ∘ port) j b

private theorem edgeCap_cubic {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → V × V) (side : V → Bool) (port : Fin 4 ≃ Boundary ends side)
    (j : Fin 3) (hcubic : ∀ v, (univ.filter (incident ends v)).card = 3)
    (hcross : ∀ b, portEndpoint ends side (port (capPair j b).1) ≠
      portEndpoint ends side (port (capPair j b).2)) :
    ∀ w : OldSide side, (univ.filter (fun e => w ∈
       edgeCapEnds (oldEnds ends side) (portEndpoint ends side ∘ port) j e)).card = 3 := by
  intro w
  obtain ⟨eq,_⟩ := edgeCap_incidence ends side port j w hcross
  rw [← incidence_card_congr _ _ eq univ univ (fun _ => by simp)]
  exact hcubic w.val

private theorem nodeCap_loopless {A I : Type} (inside : I → A × A) (atPort : Fin 4 → A) (j : Fin 3)
    (hinside : ∀ e, (inside e).1 ≠ (inside e).2) :
    ∀ e, ¬ (nodeCapEnds inside atPort j e).IsDiag := by
  intro e
  cases e with
  | inl i => simpa [nodeCapEnds] using hinside i
  | inr p => cases p <;> simp [nodeCapEnds]


private theorem side_reach_all_edges {V E : Type} (ends : E → V × V) (side : V → Bool)
    (reach : ∀ r (u v : OldSide side),
      Relation.ReflTransGen (sideLink ends side r) u.val v.val)
    (port : Fin 4 ≃ Boundary ends side) {W F : Type}
    (newEnds : F → Sym2 W) (inc : OldSide side → W)
    (lift : Interior ends side ↪ F)
    (hlift : ∀ t, newEnds (lift t) = s(inc (oldEnds ends side t).1,inc (oldEnds ends side t).2)) :
    ∀ f u v, Relation.ReflTransGen
      (fun a b => ∃ e, e ≠ f ∧ newEnds e = s(a,b)) (inc u) (inc v) := by
  classical
  intro f u v
  by_cases h : ∃ t, lift t = f
  · obtain ⟨t,rfl⟩ := h
    refine lift_side_reach ends side t.val newEnds (lift t) inc (fun e he₁ he₂ => lift ⟨e,he₁,he₂⟩)
      (fun e he₁ he₂ => hlift ⟨e,he₁,he₂⟩) (fun e he₁ he₂ hn hh => ?_) (reach t.val u v)
    exact hn (congrArg Subtype.val (lift.injective hh))
  · exact lift_side_reach ends side (port 0).val newEnds f inc
      (fun e he₁ he₂ => lift ⟨e,he₁,he₂⟩) (fun e he₁ he₂ => hlift ⟨e,he₁,he₂⟩)
      (fun e he₁ he₂ _ hh => h ⟨⟨e,he₁,he₂⟩,hh⟩) (reach (port 0).val u v)

private theorem nodeCap_bridgeless_of_cut {V E : Type}
    (ends : E → V × V) (side : V → Bool) (port : Fin 4 ≃ Boundary ends side) (j : Fin 3)
    (reach : ∀ r (u v : OldSide side), Relation.ReflTransGen (sideLink ends side r) u.val v.val) :
    ∀ f u v, nodeCapEnds (oldEnds ends side) (portEndpoint ends side ∘ port) j f = s(u,v) →
      Relation.ReflTransGen (fun a b => ∃ e, e ≠ f ∧
        nodeCapEnds (oldEnds ends side) (portEndpoint ends side ∘ port) j e = s(a,b)) u v := by
  apply nodeCap_bridgeless
  exact side_reach_all_edges ends side reach port _ Sum.inl ⟨Sum.inl,fun _ _ h => Sum.inl.inj h⟩ (fun _ => rfl)

private theorem edgeCap_bridgeless_of_cut {V E : Type}
    (ends : E → V × V) (side : V → Bool) (port : Fin 4 ≃ Boundary ends side) (j : Fin 3)
    (reach : ∀ r (u v : OldSide side), Relation.ReflTransGen (sideLink ends side r) u.val v.val) :
    ∀ f u v, edgeCapEnds (oldEnds ends side) (portEndpoint ends side ∘ port) j f = s(u,v) →
      Relation.ReflTransGen (fun a b => ∃ e, e ≠ f ∧
        edgeCapEnds (oldEnds ends side) (portEndpoint ends side ∘ port) j e = s(a,b)) u v := by
  apply edgeCap_bridgeless
  exact side_reach_all_edges ends side reach port _ id ⟨Sum.inl,fun _ _ h => Sum.inl.inj h⟩ (fun _ => rfl)


private theorem bool_word_pair : ∀ f : Fin 4 → Bool, f 0 = true →
    (univ.filter (fun i => f i = true)).card = 2 → ∃ p, f = capGroup p := by decide

/-- Label the side components by the matching of four prescribed ports. -/
private theorem side_pair_index {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
    (ends : E → V × V) (side : V → Bool) (C : Finset E)
    (port : Fin 4 ≃ Boundary ends side) (hp : ∀ i, (port i).val ∈ C)
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2)
    (hcubic : ∀ v, (univ.filter (incident ends v)).card ≤ 3)
    (heven : EvenEdges ends C)
    (hmin : ∀ X ⊆ C, X.Nonempty → EvenEdges ends X → X = C) :
    ∃ p : Fin 3,
      ∀ i k, capGroup p i = capGroup p k ↔
        (sideLineGraph ends side C).connectedComponentMk (selectedPort ends side C port hp i) =
        (sideLineGraph ends side C).connectedComponentMk (selectedPort ends side C port hp k) := by
  classical
  let G := sideLineGraph ends side C
  let sp := selectedPort ends side C port hp
  let K := G.connectedComponentMk (sp 0)
  let c := fun i => G.connectedComponentMk (sp i)
  letI : DecidableRel G.Adj := Classical.decRel _
  let emb : Fin 4 ↪ SideEdges ends side C :=
    ⟨sp,fun x y h => by
      apply port.injective
      apply Subtype.ext
      exact congrArg (fun d : SideEdges ends side C => d.val) h⟩
  let ports := (univ : Finset (Fin 4)).map emb
  have hmem (e : SideEdges ends side C) :
      e ∈ ports ↔ side (ends e.val).1 ≠ side (ends e.val).2 := by
    simp only [ports,mem_map,mem_univ,true_and]
    constructor
    · rintro ⟨i,rfl⟩
      exact (port i).property
    · intro he
      obtain ⟨i,hi⟩ := port.surjective ⟨e.val,he⟩
      exact ⟨i,Subtype.ext (congrArg (fun d : Boundary ends side => d.val) hi)⟩
  have h4 : (C.filter fun e => side (ends e).1 ≠ side (ends e).2).card = 4 := by
    have hset : (univ : Finset (Fin 4)).map
        (port.toEmbedding.trans (Function.Embedding.subtype _)) =
        C.filter (fun e => side (ends e).1 ≠ side (ends e).2) := by
      ext e
      simp only [mem_map,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨hp i,(port i).property⟩
      · rintro ⟨he,hcross⟩
        obtain ⟨i,hi⟩ := port.surjective ⟨e,hcross⟩
        exact ⟨i,congrArg Subtype.val hi⟩
    rw [← hset,card_map,card_univ,Fintype.card_fin]
  have hC : 3 ≤ C.card := by
    have := card_le_card (filter_subset (fun e => side (ends e).1 ≠ side (ends e).2) C)
    omega
  have hd (e : SideEdges ends side C) : G.degree e = if e ∈ ports then 1 else 2 := by
    have hdeg := sideLineGraph_degree ends side C e hloop hcubic heven hC hmin
    by_cases hp : e ∈ ports
    · simpa [hp,(hmem e).mp hp] using hdeg
    · have hne := fun hn => hp ((hmem e).mpr hn)
      simpa [hp,not_ne_iff.mp hne] using hdeg
  have h2 := two_ports_in_component G ports hd K
    ⟨sp 0, (hmem _).mpr (port 0).property, rfl⟩
  let f : Fin 4 → Bool := fun i => decide (c i = K)
  have hf : (univ.filter (fun i => f i = true)).card = 2 := by
    have hs : (univ.filter (fun i => f i = true)).map emb =
        ports.filter (fun e => e ∈ K.supp) := by
      ext e
      simp only [ports,mem_filter,mem_map,mem_univ,true_and]
      constructor
      · rintro ⟨i,hi,rfl⟩
        exact ⟨⟨i,rfl⟩,show c i = K by simpa [f] using hi⟩
      · rintro ⟨⟨i,rfl⟩,hi⟩
        exact ⟨i,by simpa [f] using (show c i = K from hi),rfl⟩
    rw [← card_map (f := emb), hs, h2]
  obtain ⟨p,hp'⟩ := bool_word_pair f (by simp [f,c,K]) hf
  have hcard : Nat.card G.ConnectedComponent = 2 :=
    sideLineGraph_exactly_two ends side C hloop hcubic heven hmin h4
  have hmore : ∃ j, c j ≠ K := by
    by_contra! hn
    have hu : (univ.filter fun i => f i = true) = univ := by
      ext i
      simp [f,hn]
    rw [hu,card_univ,Fintype.card_fin] at hf
    omega
  obtain ⟨q,hq⟩ := hmore
  have reps := two_component_reps G hcard (x := sp 0) (y := sp q) (fun h => hq h.symm)
  have each (i : Fin 4) : c i = K ∨ c i = c q := by
    exact (reps (sp i)).elim (fun h => Or.inl (SimpleGraph.ConnectedComponent.sound h).symm)
      (fun h => Or.inr (SimpleGraph.ConnectedComponent.sound h).symm)
  refine ⟨p,fun i k => ?_⟩
  change capGroup p i = capGroup p k ↔ c i = c k
  rw [← hp']
  unfold f
  rcases each i with hi | hi <;> rcases each k with hk | hk <;> simp [hi,hk,hq,Ne.symm hq]


private theorem alternate_pair_straddles : ∀ (p j : Fin 3), p ≠ j →
    ∀ b : Bool, capGroup p (capPair j b).1 ≠ capGroup p (capPair j b).2 := by decide

private def IsCover {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (C : Finset E) : Prop :=
  ∃ D : Fin 5 → Finset E, (∀ i v, Even ((D i).filter fun e => v ∈ ends e).card) ∧
    (∀ e, (univ.filter fun i => e ∈ D i).card = 2) ∧ ∃ i, C ⊆ D i

private def SolveBelow (N : ℕ) : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V), Fintype.card V < N →
    (∀ e, ¬ (ends e).IsDiag) →
    (∀ v, (univ.filter fun e => v ∈ ends e).card = 3) →
    (∀ e u v, ends e = s(u,v) → Relation.ReflTransGen
      (fun a b => ∃ e', e' ≠ e ∧ ends e' = s(a,b)) u v) →
    ∀ C : Finset E, C.Nonempty →
    (∀ v, Even ((C.filter fun e => v ∈ ends e).card)) →
    (∀ X ⊆ C, X.Nonempty → (∀ v, Even ((X.filter fun e => v ∈ ends e).card)) → X = C) →
    IsCover ends C

private theorem side_fintype_card {V : Type} [Fintype V] (side : V → Bool) :
    Fintype.card (OldSide side) = sideSize side := by
  simp [sideSize,Fintype.card_subtype]


private theorem node_profile_of_smaller {V E : Type} [DecidableEq V] [Fintype V]
    [Fintype E] [DecidableEq E] (ends : E → V × V) (side : V → Bool)
    (C : Finset E) (port : Fin 4 ≃ Boundary ends side) (hp : ∀ i, (port i).val ∈ C)
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2)
    (hcubic : ∀ v, (univ.filter (incident ends v)).card = 3)
    (heven : EvenEdges ends C)
    (hcard : Nat.card (sideLineGraph ends side C).ConnectedComponent = 2)
    (hreach : ∀ r (u v : OldSide side), Relation.ReflTransGen (sideLink ends side r) u.val v.val)
    (j : Fin 3) (hjoin :
      (sideLineGraph ends side C).connectedComponentMk (selectedPort ends side C port hp 0) ≠
      (sideLineGraph ends side C).connectedComponentMk (selectedPort ends side C port hp j.succ))
    (hsize : sideSize side + 2 < Fintype.card V) (small : SolveBelow (Fintype.card V)) :
    ∃ w, AdmitsWord ends (↑C : Set E) side (fun i => (port i).val) w ∧ w 0 ≠ w j.succ := by
  classical
  let A := OldSide side
  let I := Interior ends side
  let atPort := portEndpoint ends side ∘ port
  let newEnds := nodeCapEnds (oldEnds ends side) atPort j
  let D := nodeSelected ends side C
  have hsmall : Fintype.card (A ⊕ Bool) < Fintype.card V := by
    simpa [A,side_fintype_card] using hsize
  have hloop' : ∀ e, ¬ (newEnds e).IsDiag :=
    nodeCap_loopless _ _ _ fun e h => hloop e.val (congrArg Subtype.val h)
  have hc := nodeCap_cubic ends side port j hcubic
  have hb := nodeCap_bridgeless_of_cut ends side port j hreach
  have hD : D.Nonempty := ⟨.inr (some 0),by simp [D,nodeSelected]⟩
  have hE := nodeCap_selected_even ends side C port j hp heven
  obtain ⟨orient,hor⟩ := orientation_exists newEnds
  have hconn := nodeCap_selected_connected ends side C port j hp hcard hjoin orient hor
  have hM := minimal_even_of_connected newEnds orient hor D (fun w => le_of_eq (hc w)) hE hconn
  obtain ⟨T,hT,hTc,hTC⟩ := small (A ⊕ Bool) (NodeCapEdges I) newEnds hsmall hloop' hc hb D hD hE hM
  obtain ⟨tag,hs,hsC,hse⟩ := tags_of_cover newEnds D T hT hTc hTC
  let extra (v : V) : A ⊕ Bool := if hv : side v = true then .inl ⟨v,hv⟩ else .inr true
  have hinc (v : V) (hv : side v = true) :
      ∃ eq : {e : E // incident ends v e} ≃ {f : NodeCapEdges I // extra v ∈ newEnds f},
        ∀ e, (eq e).val = nodeImage ends side port e.val := by
    rw [show extra v = Sum.inl ⟨v,hv⟩ by simp [extra,hv]]
    exact nodeCap_incidence ends side port j ⟨v,hv⟩
  have hc' (e : E) (ht : touches ends side e) (he : e ∈ C) :
      0 ∈ tag (nodeImage ends side port e) := by
    obtain ⟨v,hv⟩ := touches_incident ends side ht
    exact hsC _ ((selected_nodeImage_iff ends side C port hp v e hv).mpr he)
  have hlocal := local_cover_from_cap ends side (↑C : Set E) newEnds extra
    (nodeImage ends side port) hinc tag hs hc' hse
  obtain ⟨w,hw,htags⟩ := word_of_local_cover ends side (↑C : Set E) (fun i => (port i).val)
    (fun i => ⟨cross_touches ends side (port i),hp i⟩) _ hlocal
  refine ⟨w,hw,nodeCap_distinct_word (oldEnds ends side) atPort j tag w ?_ (hs _) hse⟩
  intro i
  simpa only [nodeImage_port] using htags i


private theorem edge_profile_of_smaller {V E : Type} [DecidableEq V] [Fintype V]
    [Fintype E] [DecidableEq E] (ends : E → V × V) (side : V → Bool)
    (C : Finset E) (port : Fin 4 ≃ Boundary ends side) (hp : ∀ i, (port i).val ∈ C)
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2)
    (hcubic : ∀ v, (univ.filter (incident ends v)).card = 3)
    (heven : EvenEdges ends C)
    (hcard : Nat.card (sideLineGraph ends side C).ConnectedComponent = 2)
    (hreach : ∀ r (u v : OldSide side), Relation.ReflTransGen (sideLink ends side r) u.val v.val)
    (j : Fin 3) (hjoin :
      (sideLineGraph ends side C).connectedComponentMk (selectedPort ends side C port hp 0) ≠
      (sideLineGraph ends side C).connectedComponentMk (selectedPort ends side C port hp j.succ))
    (hcross : ∀ b, portEndpoint ends side (port (capPair j b).1) ≠
      portEndpoint ends side (port (capPair j b).2))
    (hsize : sideSize side < Fintype.card V) (small : SolveBelow (Fintype.card V)) :
    ∃ w, AdmitsWord ends (↑C : Set E) side (fun i => (port i).val) w ∧ Paired j w := by
  classical
  let A := OldSide side
  let I := Interior ends side
  let atPort := portEndpoint ends side ∘ port
  let newEnds := edgeCapEnds (oldEnds ends side) atPort j
  let D := edgeSelected ends side C
  have hsmall : Fintype.card A < Fintype.card V := by
    simpa [A,side_fintype_card] using hsize
  have hloop' : ∀ e, ¬ (newEnds e).IsDiag :=
    edgeCap_loopless _ _ _ (fun e h => hloop e.val (congrArg Subtype.val h)) hcross
  have hc := edgeCap_cubic ends side port j hcubic hcross
  have hb := edgeCap_bridgeless_of_cut ends side port j hreach
  have hD : D.Nonempty := ⟨.inr true,by simp [D,edgeSelected]⟩
  have hE := edgeCap_selected_even ends side C port j hcross hp heven
  obtain ⟨orient,hor⟩ := orientation_exists newEnds
  have hconn := edgeCap_selected_connected ends side C port j hp hcard hjoin hcross orient hor
  have hM := minimal_even_of_connected newEnds orient hor D (fun w => le_of_eq (hc w)) hE hconn
  obtain ⟨T,hT,hTc,hTC⟩ := small A (I ⊕ Bool) newEnds hsmall hloop' hc hb D hD hE hM
  obtain ⟨tag,hs,hsC,hse⟩ := tags_of_cover newEnds D T hT hTc hTC
  let extra (v : V) : A := if hv : side v = true then ⟨v,hv⟩ else atPort 0
  have hinc (v : V) (hv : side v = true) :
      ∃ eq : {e : E // incident ends v e} ≃ {f : I ⊕ Bool // extra v ∈ newEnds f},
        ∀ e, (eq e).val = collapseCap j (nodeImage ends side port e.val) := by
    rw [show extra v = ⟨v,hv⟩ by simp [extra,hv]]
    exact edgeCap_incidence ends side port j ⟨v,hv⟩ hcross
  have hc' (e : E) (ht : touches ends side e) (he : e ∈ C) :
      0 ∈ tag (collapseCap j (nodeImage ends side port e)) := by
    obtain ⟨v,hv⟩ := touches_incident ends side ht
    exact hsC _ ((selected_edgeImage_iff ends side C port j hp v e hv).mpr he)
  have hlocal := local_cover_from_cap ends side (↑C : Set E) newEnds extra
    (collapseCap j ∘ nodeImage ends side port) hinc tag hs hc' hse
  obtain ⟨w,hw,htags⟩ := word_of_local_cover ends side (↑C : Set E) (fun i => (port i).val)
    (fun i => ⟨cross_touches ends side (port i),hp i⟩) _ hlocal
  refine ⟨w,hw,edgeCap_paired_word tag Sum.inr j w ?_⟩
  intro i
  simpa only [Function.comp_apply,nodeImage_port,collapseCap] using htags i


private theorem port_component_eq {V E : Type} [DecidableEq V] [DecidableEq E]
    (ends : E → V × V) (side : V → Bool) (C : Finset E)
    (port : Fin 4 ≃ Boundary ends side) (hp : ∀ i, (port i).val ∈ C)
    (K : (sideLineGraph ends side C).ConnectedComponent) (i : Fin 4) :
    (port i).val ∈ componentEdges ends side C K ↔
      (sideLineGraph ends side C).connectedComponentMk (selectedPort ends side C port hp i) = K := by
  rw [mem_componentEdges]
  constructor
  · rintro ⟨d,hd,hK⟩
    have hh : d = selectedPort ends side C port hp i := Subtype.ext hd
    subst d
    exact hK
  · exact fun hK => ⟨selectedPort ends side C port hp i,rfl,hK⟩

private def otherBoundary {V E : Type} (ends : E → V × V) (side : V → Bool) :
    Boundary ends side ≃ Boundary ends (fun v => !side v) :=
  Equiv.subtypeEquivRight fun e => by
    change (side (ends e).1 ≠ side (ends e).2) ↔ ((!side (ends e).1) ≠ (!side (ends e).2))
    cases side (ends e).1 <;> cases side (ends e).2 <;> decide

private theorem sideSize_add_complement {V : Type} [Fintype V] (side : V → Bool) :
    sideSize side + sideSize (fun v => !side v) = Fintype.card V := by
  classical
  have h : (univ.filter (fun v => (!side v) = true) : Finset V) =
      univ.filter (fun v => ¬ side v = true) := by
    ext v
    cases side v <;> simp
  unfold sideSize
  rw [h,card_filter_add_card_filter_not,card_univ]

private theorem size_cut_of_ports {V E : Type} [Fintype E]
    (ends : E → V × V) (side : V → Bool) (port : Fin 4 ≃ Boundary ends side) :
    cutSize ends side = 4 := by
  change (univ.filter (fun e => side (ends e).1 ≠ side (ends e).2)).card = 4
  rw [← Fintype.card_subtype]
  exact (Fintype.card_congr port).symm.trans (Fintype.card_fin 4)

private theorem cut_contains_ports {V E : Type} [Fintype E]
    (ends : E → V × V) (side : V → Bool) (C : Finset E)
    (port : Fin 4 ≃ Boundary ends side) (hp : ∀ i, (port i).val ∈ C) :
    (C.filter fun e => side (ends e).1 ≠ side (ends e).2).card = 4 := by
  classical
  have heq : (C.filter fun e => side (ends e).1 ≠ side (ends e).2) =
      univ.filter (fun e => side (ends e).1 ≠ side (ends e).2) := by
    ext e
    simp only [mem_filter,mem_univ,true_and,and_iff_right_iff_imp]
    intro he
    obtain ⟨i,hi⟩ := port.surjective ⟨e,he⟩
    have hv : (port i).val = e := congrArg Subtype.val hi
    exact hv ▸ hp i
  rw [heq]
  exact size_cut_of_ports ends side port


private theorem alternate_profiles {V E : Type} [DecidableEq V] [Fintype V]
    [Fintype E] [DecidableEq E] (ends : E → V × V) (side : V → Bool)
    (C : Finset E) (port : Fin 4 ≃ Boundary ends side) (hp : ∀ i, (port i).val ∈ C)
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2)
    (hcubic : ∀ v, (univ.filter (incident ends v)).card = 3)
    (heven : EvenEdges ends C)
    (hmin : ∀ X ⊆ C, X.Nonempty → EvenEdges ends X → X = C)
    (hreach : ∀ r (u v : OldSide side), Relation.ReflTransGen (sideLink ends side r) u.val v.val)
    (hsize : sideSize side + 2 < Fintype.card V)
    (small : SolveBelow (Fintype.card V)) (p : Fin 3)
    (hpair : ∀ i k, capGroup p i = capGroup p k ↔
      (sideLineGraph ends side C).connectedComponentMk (selectedPort ends side C port hp i) =
      (sideLineGraph ends side C).connectedComponentMk (selectedPort ends side C port hp k)) :
    (∀ j, j ≠ p → ∃ w, AdmitsWord ends (↑C : Set E) side (fun i => (port i).val) w ∧ Paired j w) ∧
    (∀ j, j ≠ p → ∃ w, AdmitsWord ends (↑C : Set E) side (fun i => (port i).val) w ∧ w 0 ≠ w j.succ) := by
  have hcard := sideLineGraph_exactly_two ends side C hloop (fun v => le_of_eq (hcubic v)) heven hmin
    (cut_contains_ports ends side C port hp)
  have hpair' (j : Fin 3) (hj : j ≠ p) (b : Bool) :
      (sideLineGraph ends side C).connectedComponentMk (selectedPort ends side C port hp (capPair j b).1) ≠
      (sideLineGraph ends side C).connectedComponentMk (selectedPort ends side C port hp (capPair j b).2) :=
    fun hh => alternate_pair_straddles p j hj.symm b ((hpair _ _).mpr hh)
  have hj' (j : Fin 3) (hj : j ≠ p) :
      (sideLineGraph ends side C).connectedComponentMk (selectedPort ends side C port hp 0) ≠
      (sideLineGraph ends side C).connectedComponentMk (selectedPort ends side C port hp j.succ) := by
    simpa [capPair] using hpair' j hj true
  refine ⟨fun j hj => ?_,fun j hj => ?_⟩
  · have hend (b : Bool) : portEndpoint ends side (port (capPair j b).1) ≠
        portEndpoint ends side (port (capPair j b).2) :=
      distinct_endpoints_from_components ends side C _ _ _ _ rfl rfl (hpair' j hj b)
    exact edge_profile_of_smaller ends side C port hp hloop hcubic heven hcard hreach j
      (hj' j hj) hend (by omega) small
  · exact node_profile_of_smaller ends side C port hp hloop hcubic heven hcard hreach j
      (hj' j hj) hsize small

/-- A four-cut whose four edges belong to the prescribed circuit cannot be
the obstruction in a minimum counterexample without nontrivial smaller cuts. -/
private theorem four_cut_reconstruct {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
    (ends : E → V × V) (C : Finset E) (side : V → Bool)
    (port : Fin 4 ≃ Boundary ends side) (hp : ∀ i, (port i).val ∈ C)
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2)
    (hcubic : ∀ v, (univ.filter (incident ends v)).card = 3)
    (heven : EvenEdges ends C)
    (hmin : ∀ X ⊆ C, X.Nonempty → EvenEdges ends X → X = C)
    (h3 : ∀ s : V → Bool, 0 < sideSize s → 0 < sideSize (fun v => !s v) →
      3 ≤ cutSize ends s)
    (h4 : ∀ s : V → Bool, 2 ≤ sideSize s → 2 ≤ sideSize (fun v => !s v) →
      4 ≤ cutSize ends s)
    (hL : 3 ≤ sideSize side) (hR : 3 ≤ sideSize (fun v => !side v))
    (small : SolveBelow (Fintype.card V)) :
    IsCover (fun e => s((ends e).1,(ends e).2)) C := by
  classical
  let other (v : V) := !side v
  let otherPort := port.trans (otherBoundary ends side)
  have hp' (i : Fin 4) : (otherPort i).val ∈ C := hp i
  have eqOther : (fun v => !other v) = side := funext fun v => Bool.not_not _
  have hs := sideSize_add_complement side
  have hrL (r : E) (u v : OldSide side) :
      Relation.ReflTransGen (sideLink ends side r) u.val v.val :=
    side_connected_after_deletion ends h3 h4 side hL (by omega) (size_cut_of_ports ends side port)
      r u.property v.property
  have hrR (r : E) (u v : OldSide other) :
      Relation.ReflTransGen (sideLink ends other r) u.val v.val :=
    side_connected_after_deletion ends h3 h4 other hR (by rw [eqOther]; omega)
      (size_cut_of_ports ends other otherPort) r u.property v.property
  obtain ⟨p,hpL⟩ := side_pair_index ends side C port hp hloop (fun v => le_of_eq (hcubic v)) heven hmin
  obtain ⟨q,hpR⟩ := side_pair_index ends other C otherPort hp' hloop (fun v => le_of_eq (hcubic v)) heven hmin
  let K := (sideLineGraph ends side C).connectedComponentMk (selectedPort ends side C port hp 0)
  let J := (sideLineGraph ends other C).connectedComponentMk (selectedPort ends other C otherPort hp' 0)
  have hK (i : Fin 4) : (port i).val ∈ componentEdges ends side C K ↔ capGroup p i = capGroup p 0 :=
    (port_component_eq ends side C port hp K i).trans (hpL _ _).symm
  have hJ (i : Fin 4) : (port i).val ∈ componentEdges ends other C J ↔ capGroup q i = capGroup q 0 :=
    (port_component_eq ends other C otherPort hp' J i).trans (hpR _ _).symm
  have hPQ : p ≠ q := by
    intro heq
    have out : ∃ e ∈ C, side (ends e).1 ≠ side (ends e).2 ∧ e ∉ componentEdges ends side C K := by
      let i := (capPair p false).1
      have hi : capGroup p i = false := (capPair_mem p false i).mpr (Or.inl rfl)
      exact ⟨(port i).val,hp i,(port i).property,fun hh =>
        Bool.noConfusion (hi.symm.trans (((hK i).mp hh).trans (capGroup_zero p)))⟩
    obtain ⟨e,he,hBad⟩ := different_side_pairings ends side C heven hmin K J out
    obtain ⟨i,hi⟩ := port.surjective ⟨e,he⟩
    have hh : (port i).val = e := congrArg Subtype.val hi
    exact hBad (hh ▸ (hK i).trans (heq ▸ (hJ i).symm))
  obtain ⟨ha,hna⟩ := alternate_profiles ends side C port hp hloop hcubic heven hmin hrL
    (by omega) small p hpL
  obtain ⟨hb,hnb⟩ := alternate_profiles ends other C otherPort hp' hloop hcubic heven hmin hrR
    (by change sideSize (fun v => !side v) + 2 < Fintype.card V; omega) small q hpR
  obtain ⟨D,hD,hE,hC⟩ := glue_from_alternate_closures ends hloop (↑C : Set E) side port p q hPQ ha hb hna hnb
  exact ⟨D, by simpa only [Sym2.mem_iff,eq_comm] using hD, hE,⟨0,hC⟩⟩


private def HasSmallCut {V E : Type} [Fintype V] [Fintype E] (ends : E → V × V) : Prop :=
  (∃ s : V → Bool, 0 < sideSize s ∧ 0 < sideSize (fun v => !s v) ∧ cutSize ends s ≤ 2) ∨
  (∃ s : V → Bool, 2 ≤ sideSize s ∧ 2 ≤ sideSize (fun v => !s v) ∧ cutSize ends s ≤ 3)

private def HasPrescribedFourCut {V E : Type} [Fintype V] [Fintype E]
    (ends : E → V × V) (C : Finset E) : Prop :=
  ∃ s : V → Bool, 3 ≤ sideSize s ∧ 3 ≤ sideSize (fun v => !s v) ∧
    cutSize ends s = 4 ∧ ∀ e, s (ends e).1 ≠ s (ends e).2 → e ∈ C

/-- The minimum-counterexample branch with a cut of size at most two,
or a three-cut with at least two vertices on either side. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → V × V),
    let u : E → Sym2 V := fun e => s((ends e).1,(ends e).2)
    (∀ e, ¬ (u e).IsDiag) → (∀ v, (univ.filter fun e => v ∈ u e).card = 3) →
    Bridgeless u → ∀ C, IsCircuit u C → SolveBelow (Fintype.card V) →
    HasSmallCut ends → IsCover u C

/-- The remaining minimum-counterexample branch. There are no nontrivial
cuts of size at most three, and no four-cut fully contained in the
prescribed circuit with at least three vertices on each side. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → V × V),
    let u : E → Sym2 V := fun e => s((ends e).1,(ends e).2)
    (∀ e, ¬ (u e).IsDiag) → (∀ v, (univ.filter fun e => v ∈ u e).card = 3) →
    Bridgeless u → ∀ C, IsCircuit u C → SolveBelow (Fintype.card V) →
    ¬ HasSmallCut ends → ¬ HasPrescribedFourCut ends C → IsCover u C

theorem main : H1 → H2 → type_of% @OMA.S_opg_strong_5_cycle_double_cover_conjecture.main := by
  intro h1 h2
  have all (N : ℕ) : SolveBelow N := by
    induction N using Nat.strong_induction_on with
    | h n ih =>
      intro V E _ _ _ _ u hn hl hc hb C hne hev hm
      classical
      obtain ⟨ends,hor⟩ := orientation_exists u
      have hu : u = fun e => s((ends e).1,(ends e).2) := funext hor
      subst u
      have hCi : IsCircuit (fun e => s((ends e).1,(ends e).2)) C := ⟨hne,hev,hm⟩
      by_cases hsm : HasSmallCut ends
      · exact h1 V E ends hl hc hb C hCi (ih _ hn) hsm
      by_cases hcu : HasPrescribedFourCut ends C
      · obtain ⟨side,hL,hR,hcut,hports⟩ := hcu
        have hsize : Fintype.card (Boundary ends side) = 4 := by
          rw [Fintype.card_subtype]
          exact hcut
        let port : Fin 4 ≃ Boundary ends side :=
          Fintype.equivOfCardEq ((Fintype.card_fin 4).trans hsize.symm)
        have h3 : ∀ s : V → Bool, 0 < sideSize s → 0 < sideSize (fun v => !s v) →
            3 ≤ cutSize ends s := by
          intro s hs ht
          by_contra! hn'
          exact hsm (Or.inl ⟨s,hs,ht,by omega⟩)
        have h4 : ∀ s : V → Bool, 2 ≤ sideSize s → 2 ≤ sideSize (fun v => !s v) →
            4 ≤ cutSize ends s := by
          intro s hs ht
          by_contra! hn'
          exact hsm (Or.inr ⟨s,hs,ht,by omega⟩)
        have hLoop (e : E) : (ends e).1 ≠ (ends e).2 := by simpa using hl e
        have hf (F : Finset E) (v : V) :
            F.filter (incident ends v) =
            F.filter (fun e => v ∈ (s((ends e).1,(ends e).2) : Sym2 V)) := by
          ext e
          simp [incident,Sym2.mem_iff,eq_comm]
        refine four_cut_reconstruct ends C side port (fun i => hports _ (port i).property)
          hLoop (fun v => ?_) (fun v => ?_) (fun X hX hne' hv => ?_) h3 h4 hL hR (ih _ hn)
        · rw [hf]
          exact hc v
        · rw [hf]
          exact hev v
        · apply hm X hX hne'
          intro v
          rw [← hf]
          exact hv v
      · exact h2 V E ends hl hc hb C hCi (ih _ hn) hsm hcu
  intro V E _ _ _ _ ends hl hc hb C hC
  exact all (Fintype.card V + 1) V E ends (Nat.lt_succ_self _) hl hc hb C hC.1 hC.2.1 hC.2.2

end OMA.R_opg_strong_5_cycle_double_cover_conjecture_R1
