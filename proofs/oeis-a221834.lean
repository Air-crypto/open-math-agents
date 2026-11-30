import OMAStatements.S_oeis_a221834
import Mathlib

/-!
A coefficient of the box polynomial counts compositions whose parts are at most
one more than their length. The rejected compositions are the image of the
compositions excluded by freezing their unique part 1. The map removes the 1,
decrements every other part, and adds back to the following part one more than
the new length. Every oversized part has a preimage under this map. For
`n ≥ 8`, the distinct words `[1, 2, n-3]` and `[5, 1, n-6]` map to
`[4, n-4]`, so the inequality is strict throughout that range.
-/


open OMA.S_oeis_a221834

private def PosList (xs : List ℕ) := ∀ x ∈ xs, 0 < x

private lemma pos_cons (x : ℕ) (xs : List ℕ) :
    PosList (x :: xs) ↔ 0 < x ∧ PosList xs := by
  unfold PosList
  aesop

private lemma mem_compositions {xs : List ℕ} {n : ℕ} :
    xs ∈ compositions n ↔ xs.sum = n ∧ PosList xs := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [compositions, PosList]
    | cons x xs => simp [compositions, pos_cons]; omega
  | succ n ih =>
    rw [compositions, List.mem_flatMap]
    constructor
    · rintro ⟨ys, hy, hm⟩
      rw [ih] at hy
      cases ys with
      | nil => simp at hy; obtain ⟨rfl, _⟩ := hy; simp at hm ⊢; simp [hm, PosList]
      | cons y ys =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · simpa [List.sum_cons, Nat.add_comm, pos_cons, hy.1] using hy.2
        · simp only [List.sum_cons, pos_cons] at hy ⊢
          exact ⟨by omega, by omega, hy.2.2⟩
    · rintro ⟨hs,hp⟩
      cases xs with
      | nil => simp at hs
      | cons x xs =>
        rw [pos_cons] at hp
        cases x with
        | zero => omega
        | succ x =>
          cases x with
          | zero =>
            use xs
            constructor
            · exact ih.mpr ⟨by simpa [List.sum_cons, Nat.add_comm] using hs, hp.2⟩
            · cases xs <;> simp
          | succ x =>
            use (x+1) :: xs
            constructor
            · exact ih.mpr ⟨by simp only [List.sum_cons] at hs ⊢; omega, (pos_cons _ _).2 ⟨by omega, hp.2⟩⟩
            · simp

private lemma compositions_nodup (n : ℕ) : (compositions n).Nodup := by
  induction n with
  | zero => simp [compositions]
  | succ n ih =>
    rw [compositions, List.nodup_flatMap]
    constructor
    · intro x hx
      cases x with
      | nil => simp
      | cons y ys =>
        have hy := (mem_compositions.mp hx).2
        rw [pos_cons] at hy
        simp
    · apply List.Pairwise.imp_of_mem (l := compositions n) ?_ ih
      intro x y hx hy hxy
      rw [Function.onFun, List.disjoint_left]
      intro p hp hq
      have hx' := (mem_compositions.mp hx).2
      have hy' := (mem_compositions.mp hy).2
      cases x <;> cases y <;> simp_all [pos_cons]
      rcases hp with hp | hp <;> rcases hq with hq | hq <;> rw [hp] at hq <;> simp_all

private def boxes (k : ℕ) : ℕ → ℕ → List (List ℕ)
  | 0, d => if d = 0 then [[]] else []
  | slots+1, d => (List.range k).flatMap fun j =>
      if j ≤ d then (boxes k slots (d-j)).map (j :: ·) else []

private lemma boxes_length (k slots d : ℕ) : (boxes k slots d).length = boxCoeff k slots d := by
  induction slots generalizing d with
  | zero => by_cases h : d = 0 <;> simp [boxes, boxCoeff, h]
  | succ s ih =>
    rw [boxes, boxCoeff, List.length_flatMap]
    apply congrArg List.sum
    apply List.map_congr_left
    intro j _
    split <;> simp_all

private lemma boxes_nodup (k slots d : ℕ) : (boxes k slots d).Nodup := by
  induction slots generalizing d with
  | zero => by_cases h : d = 0 <;> simp [boxes, h]
  | succ s ih =>
    rw [boxes, List.nodup_flatMap]
    constructor
    · intro j _
      split
      · exact (ih _).map fun _ _ h => (List.cons.inj h).2
      · simp
    · apply List.Pairwise.imp _ List.nodup_range
      intro x y hxy
      rw [Function.onFun, List.disjoint_left]
      intro p
      split <;> split <;> simp_all
      rintro xs _ rfl ys _ hy
      exact hxy (List.cons.inj hy).1.symm

private lemma mem_boxes {xs : List ℕ} {k slots d : ℕ} :
    xs ∈ boxes k slots d ↔ xs.length = slots ∧ xs.sum = d ∧ ∀ x ∈ xs, x < k := by
  induction slots generalizing d xs with
  | zero =>
    cases xs <;> by_cases h : d = 0 <;> simp [boxes, h, eq_comm]
  | succ s ih =>
    simp only [boxes, List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨j, hj, hm⟩
      split at hm
      · obtain ⟨ys, hy, rfl⟩ := List.mem_map.mp hm
        obtain ⟨hl, hd, hk⟩ := ih.mp hy
        simp only [List.length_cons, List.sum_cons, List.mem_cons, forall_eq_or_imp]
        exact ⟨by omega, by omega, hj, hk⟩
      · simp at hm
    · cases xs with
      | nil => simp
      | cons x xs =>
        simp only [List.length_cons, Nat.succ.injEq, List.sum_cons, List.mem_cons, forall_eq_or_imp]
        intro h
        refine ⟨x, h.2.2.1, ?_⟩
        rw [if_pos (show x ≤ d by omega)]
        apply List.mem_map.mpr
        exact ⟨xs, ih.mpr ⟨h.1, by omega, h.2.2.2⟩, rfl⟩

private lemma sum_inc (xs : List ℕ) : (xs.map (· + 1)).sum = xs.sum + xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]; omega

private lemma dec_inc (xs : List ℕ) : (xs.map (·+1)).map (·-1) = xs := by simp [List.map_map, Function.comp_def]

private lemma inc_dec {xs : List ℕ} (h : PosList xs) : (xs.map (·-1)).map (·+1) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [pos_cons] at h
    simp [ih h.2, Nat.sub_add_cancel (by omega : 1 ≤ x)]

private lemma length_le_sum {xs : List ℕ} (h : PosList xs) : xs.length ≤ xs.sum := by
  obtain hsum := sum_inc (xs.map (·-1))
  rw [inc_dec h, List.length_map] at hsum
  omega

private def admissibleComps (n : ℕ) : List (List ℕ) :=
  (List.range (n+1)).flatMap fun k => (boxes (k+1) k (n-k)).map (List.map (·+1))

private lemma admissibleComps_length (n : ℕ) : (admissibleComps n).length = a (n+1) := by
  rw [admissibleComps, List.length_flatMap, a]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  simp only [List.length_map, boxes_length]
  congr 1
  omega

private lemma admissibleComps_nodup (n : ℕ) : (admissibleComps n).Nodup := by
  rw [admissibleComps, List.nodup_flatMap]
  constructor
  · intro x _
    exact (boxes_nodup _ _ _).map (Function.LeftInverse.injective dec_inc)
  · apply List.Pairwise.imp _ List.nodup_range
    intro x y hxy
    rw [Function.onFun, List.disjoint_left]
    intro p hp hq
    obtain ⟨xs, hx, rfl⟩ := List.mem_map.mp hp
    obtain ⟨ys, hy, he⟩ := List.mem_map.mp hq
    apply hxy
    simpa [(mem_boxes.mp hx).1, (mem_boxes.mp hy).1] using (congrArg List.length he).symm

private lemma mem_admissibleComps {n : ℕ} {xs : List ℕ} :
    xs ∈ admissibleComps n ↔ xs ∈ compositions n ∧ ∀ x ∈ xs, x ≤ xs.length+1 := by
  simp only [admissibleComps, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨k, hk, ys, hy, rfl⟩
    obtain ⟨hl, hs, hparts⟩ := mem_boxes.mp hy
    refine ⟨mem_compositions.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [sum_inc, hs, hl]; omega
    · intro x hx
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
      omega
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have := hparts y hy
      rw [List.length_map, hl]
      omega
  · rintro ⟨hm, hparts⟩
    obtain ⟨hs, hp⟩ := mem_compositions.mp hm
    have hle := length_le_sum hp
    refine ⟨xs.length, by omega, xs.map (·-1), ?_, inc_dec hp⟩
    apply mem_boxes.mpr
    refine ⟨List.length_map _, ?_, ?_⟩
    · have hsum := sum_inc (xs.map (·-1))
      rw [inc_dec hp, hs, List.length_map] at hsum
      omega
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have := hparts y hy
      omega

private def rejectFrozen (xs : List ℕ) : Prop :=
  xs.count 1 = 1 ∧ xs.getLast? ≠ some 1

private def rejectBound (xs : List ℕ) : Prop :=
  ∃ x ∈ xs, xs.length+1 < x

private def frozenRejected (n : ℕ) : Finset (List ℕ) :=
  (compositions n).toFinset.filter fun xs =>
    xs.count 1 = 1 ∧ xs.getLast? ≠ some 1

private noncomputable def boundRejected (n : ℕ) : Finset (List ℕ) := by
  classical
  exact (compositions n).toFinset.filter rejectBound

private lemma frozenRejected_mem {n : ℕ} {xs : List ℕ} :
    xs ∈ frozenRejected n ↔ xs ∈ compositions n ∧ rejectFrozen xs := by
  simp [frozenRejected, rejectFrozen]

private lemma boundRejected_mem {n : ℕ} {xs : List ℕ} :
    xs ∈ boundRejected n ↔ xs ∈ compositions n ∧ rejectBound xs := by
  simp [boundRejected]

private lemma count_shift {xs : List ℕ} (h : PosList xs) :
    (xs.map (·-1)).sum + xs.length = xs.sum := by
  simpa [inc_dec h] using (sum_inc (xs.map (·-1))).symm

private lemma small_pos {xs : List ℕ} (h : ∀ x ∈ xs, 2 ≤ x) : PosList (xs.map (·-1)) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  have := h y hy
  omega

private lemma twice_lower {xs : List ℕ} (h : PosList xs) (w : 1 ∉ xs) :
    ∀ x ∈ xs, 2 ≤ x := by
  intro x hx
  have hn : x ≠ 1 := by
    intro e
    subst x
    exact w hx
  have := h x hx
  omega

private lemma frozen_decomp {xs : List ℕ} (hp : PosList xs) (hf : rejectFrozen xs) :
    ∃ pre y post, xs = pre ++ 1 :: y :: post ∧
      (∀ x ∈ pre, 2 ≤ x) ∧ 2 ≤ y ∧ (∀ x ∈ post, 2 ≤ x) := by
  have hc0 := hf.1
  have hm : 1 ∈ xs := List.count_pos_iff.mp (by omega : 0 < xs.count 1)
  obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hm
  by_cases hnil : suf = []
  · exact False.elim (hf.2 (by simp [hnil]))
  obtain ⟨y, post, rfl⟩ := List.exists_cons_of_ne_nil hnil
  have hc := hf.1
  simp only [List.count_append, List.count_cons, beq_self_eq_true, if_true] at hc
  have hp' : PosList pre := fun x hx => hp x (List.mem_append_left _ hx)
  have hy' : 0 < y := hp y (by simp)
  have hpost' : PosList post := fun x hx => hp x (by simp [hx])
  have hpre : 1 ∉ pre := List.count_eq_zero.mp (by omega)
  have hy : y ≠ 1 := by
    intro h
    subst y
    simp at hc
    omega
  have hpost : 1 ∉ post := List.count_eq_zero.mp (by omega)
  exact ⟨pre,y,post,rfl,twice_lower hp' hpre,by omega,twice_lower hpost' hpost⟩

private lemma split_unique {p p' s s' : List ℕ} (hp : 1 ∉ p) (hp' : 1 ∉ p')
    (h : p ++ 1 :: s = p' ++ 1 :: s') : p = p' ∧ s = s' := by
  induction p generalizing p' with
  | nil =>
    cases p' with
    | nil => simpa using h
    | cons y ys =>
      exfalso
      exact hp' ((List.cons.inj h).1 ▸ List.mem_cons_self)
  | cons x xs ih =>
    cases p' with
    | nil =>
      exfalso
      exact hp ((List.cons.inj h).1.symm ▸ List.mem_cons_self)
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, htail⟩ := h
      obtain ⟨rfl, rfl⟩ := ih (by simp_all) (by simp_all) htail
      exact ⟨rfl,rfl⟩

private lemma noOne {xs : List ℕ} (h : ∀ x ∈ xs, 2 ≤ x) : 1 ∉ xs := by
  intro hm
  have := h 1 hm
  omega

private def restore (pre : List ℕ) (y : ℕ) (post : List ℕ) : List ℕ :=
  pre.map (·-1) ++ (y + (pre.length + post.length + 1)) :: post.map (·-1)

private lemma restore_rejected {n : ℕ} {pre post : List ℕ} {y : ℕ}
    (hm : pre ++ 1 :: y :: post ∈ compositions n)
    (hpre : ∀ x ∈ pre, 2 ≤ x) (hy : 2 ≤ y) (hpost : ∀ x ∈ post, 2 ≤ x) :
    restore pre y post ∈ boundRejected n := by
  obtain ⟨hs, _⟩ := mem_compositions.mp hm
  have hs1 := count_shift (show PosList pre from fun x hx => by have := hpre x hx; omega)
  have hs2 := count_shift (show PosList post from fun x hx => by have := hpost x hx; omega)
  refine boundRejected_mem.mpr ⟨mem_compositions.mpr ⟨?_,?_⟩, ?_⟩
  · simp only [restore, List.sum_append, List.sum_cons] at hs ⊢
    omega
  · intro x hx
    simp only [restore, List.mem_append, List.mem_cons] at hx
    rcases hx with h | rfl | h
    · exact small_pos hpre x h
    · omega
    · exact small_pos hpost x h
  · refine ⟨y+(pre.length+post.length+1), by simp [restore], ?_⟩
    simp only [restore,List.length_append,List.length_map,List.length_cons]
    omega

private noncomputable def forgetMark (n : ℕ) (xs : frozenRejected n) : boundRejected n :=
  let h := frozen_decomp (mem_compositions.mp (frozenRejected_mem.mp xs.property).1).2
      (frozenRejected_mem.mp xs.property).2
  let pre := h.choose
  let y := h.choose_spec.choose
  let post := h.choose_spec.choose_spec.choose
  let hs := h.choose_spec.choose_spec.choose_spec
  ⟨restore pre y post, restore_rejected (hs.1 ▸ (frozenRejected_mem.mp xs.property).1)
    hs.2.1 hs.2.2.1 hs.2.2.2⟩

private lemma forgetMark_apply {n : ℕ} (xs : frozenRejected n)
    {pre post : List ℕ} {y : ℕ} (hx : xs.val = pre ++ 1 :: y :: post)
    (hpre : ∀ x ∈ pre, 2 ≤ x) : (forgetMark n xs).val = restore pre y post := by
  unfold forgetMark
  dsimp only
  generalize_proofs h
  have hs := h.choose_spec.choose_spec.choose_spec
  obtain ⟨hp, hy⟩ := split_unique (noOne hs.2.1) (noOne hpre) (hs.1.symm.trans hx)
  obtain ⟨hy, ht⟩ := List.cons.inj hy
  congr 1

private lemma frozen_mem_of_split {n : ℕ} {pre post : List ℕ} {y : ℕ}
    (hm : pre ++ 1 :: y :: post ∈ compositions n)
    (hpre : ∀ x ∈ pre, 2 ≤ x) (hy : 2 ≤ y) (hpost : ∀ x ∈ post, 2 ≤ x) :
    pre ++ 1 :: y :: post ∈ frozenRejected n := by
  refine frozenRejected_mem.mpr ⟨hm, ?_, ?_⟩
  · have h1 := List.count_eq_zero.mpr (noOne hpre)
    have h2 := List.count_eq_zero.mpr (noOne hpost)
    simp [List.count_append, h1, h2, show y ≠ 1 by omega]
  · rw [List.getLast?_append_cons]
    intro he
    exact noOne (xs := y :: post) (by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hh
      · exact hy
      · exact hpost x hh) (List.mem_of_getLast? he)

private lemma forall_inc {xs : List ℕ} (hp : PosList xs) :
    ∀ x ∈ xs.map (·+1), 2 ≤ x := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  have := hp y hy
  omega

private lemma forgetMark_surj (n : ℕ) : Function.Surjective (forgetMark n) := by
  rintro ⟨xs, hx⟩
  obtain ⟨hm, x, hmem, hbig⟩ := boundRejected_mem.mp hx
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hmem
  obtain ⟨hs, hp⟩ := mem_compositions.mp hm
  let k := pre.length + post.length + 1
  let y := x-k
  have hlen : (pre ++ x :: post).length = k := by simp [k]; omega
  rw [hlen] at hbig
  have hy : 2 ≤ y := by dsimp [y]; omega
  have hpre := forall_inc (show PosList pre from fun z hz => hp z (List.mem_append_left _ hz))
  have hpost := forall_inc (show PosList post from fun z hz => hp z (by simp [hz]))
  let ys := pre.map (·+1) ++ 1 :: y :: post.map (·+1)
  have hys : ys ∈ compositions n := by
    apply mem_compositions.mpr
    constructor
    · simp only [ys,List.sum_append,List.sum_cons,sum_inc] at hs ⊢
      dsimp [y,k]
      omega
    · intro z hz
      simp only [ys,List.mem_append,List.mem_cons] at hz
      rcases hz with h | rfl | rfl | h
      · have := hpre z h; omega
      · decide
      · omega
      · have := hpost z h; omega
  let u : frozenRejected n := ⟨ys, frozen_mem_of_split hys hpre hy hpost⟩
  refine ⟨u, Subtype.ext ?_⟩
  rw [forgetMark_apply u rfl hpre]
  simp only [restore,dec_inc,List.length_map]
  dsimp [y,k]
  rw [Nat.sub_add_cancel (by omega : pre.length+post.length+1 ≤ x)]

private lemma forgetMark_not_inj {n : ℕ} (hn : 8 ≤ n) : ¬ Function.Injective (forgetMark n) := by
  intro hinj
  have hfirst : [1,2,n-3] ∈ compositions n := by
    apply mem_compositions.mpr
    simp only [List.sum_cons,List.sum_nil,pos_cons]
    simp [PosList]
    omega
  have hsecond : [5,1,n-6] ∈ compositions n := by
    apply mem_compositions.mpr
    simp only [List.sum_cons,List.sum_nil,pos_cons]
    simp [PosList]
    omega
  have hfirstLast : ∀ x ∈ [n-3], 2 ≤ x := by simp; omega
  have hsecondHead : 2 ≤ n-6 := by omega
  have hpre : ∀ x ∈ [5], 2 ≤ x := by simp
  let u : frozenRejected n := ⟨[1,2,n-3],
    frozen_mem_of_split (pre := []) (post := [n-3]) hfirst (by simp) (by decide) hfirstLast⟩
  let v : frozenRejected n := ⟨[5,1,n-6],
    frozen_mem_of_split (pre := [5]) (post := []) hsecond hpre hsecondHead (by simp)⟩
  have hu : (forgetMark n u).val = [4,n-4] := by
    rw [forgetMark_apply u (pre := []) (post := [n-3]) rfl (by simp)]
    simp [restore]
    omega
  have hv : (forgetMark n v).val = [4,n-4] := by
    rw [forgetMark_apply v (pre := [5]) (post := []) rfl hpre]
    simp [restore]
    omega
  have he := congrArg Subtype.val (hinj (Subtype.ext (hu.trans hv.symm)))
  simp [u,v] at he

private lemma rejected_lt {n : ℕ} (hn : 8 ≤ n) :
    (boundRejected n).card < (frozenRejected n).card := by
  simpa using Fintype.card_lt_of_surjective_not_injective (forgetMark n)
    (forgetMark_surj n) (forgetMark_not_inj hn)

private lemma card_comps_frozen (n : ℕ) :
    (frozenRejected n).card + frozenCount n = (compositions n).toFinset.card := by
  have hdiff : (compositions n).toFinset \ frozenRejected n =
      (((compositions n).filter fun parts =>
        parts.count 1 != 1 || parts.getLast? == some 1)).toFinset := by
    ext xs
    simp only [Finset.mem_sdiff,List.mem_toFinset,frozenRejected_mem,rejectFrozen,
      List.mem_filter,Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
    tauto
  have hsubset : frozenRejected n ⊆ (compositions n).toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr (frozenRejected_mem.mp hx).1
  have h := Finset.card_sdiff_add_card_eq_card hsubset
  rw [hdiff, List.toFinset_card_of_nodup ((compositions_nodup n).filter _)] at h
  simpa [frozenCount,add_comm] using h

private lemma card_comps_bound (n : ℕ) :
    (boundRejected n).card + a (n+1) = (compositions n).toFinset.card := by
  classical
  have hdiff : (compositions n).toFinset \ boundRejected n = (admissibleComps n).toFinset := by
    ext xs
    simp only [Finset.mem_sdiff,List.mem_toFinset,boundRejected_mem,mem_admissibleComps,rejectBound,
      not_exists,not_and,Nat.not_lt]
    tauto
  have hsubset : boundRejected n ⊆ (compositions n).toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr (boundRejected_mem.mp hx).1
  have h := Finset.card_sdiff_add_card_eq_card hsubset
  rw [hdiff, List.toFinset_card_of_nodup (admissibleComps_nodup n), admissibleComps_length] at h
  simpa [add_comm] using h

private theorem frozen_lt_tabulated {n : ℕ} (hn : 8 ≤ n) : frozenCount n < a (n+1) := by
  have := rejected_lt hn
  have := card_comps_frozen n
  have := card_comps_bound n
  omega

private theorem frozen_eq_early {n : ℕ} (hn : n ≤ 7) : a (n+1) = frozenCount n := by
  interval_cases n <;> decide +kernel


private theorem frozen_eq_iff (n : ℕ) : a (n+1) = frozenCount n ↔ n ≤ 7 := by
  constructor
  · intro h
    by_contra! hn
    exact (Nat.ne_of_gt (frozen_lt_tabulated (by omega : 8 ≤ n))) h
  · exact frozen_eq_early

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a221834.main) := by
  intro h
  have h8 := (frozen_eq_iff 8).mp (h 8 (by decide))
  omega

