import OMAStatements.S_arxiv_2308_11005
import Mathlib

open OMA.S_arxiv_2308_11005

/-!
We use the Alexander tribracket over `ZMod 8` with operation `x + y - z`.
The four-strand braids are two crossings at position 2, and four crossings
at position 0 followed by four at position 2. Both strand permutations are
the identity. The colorings each have cardinality 8192, but the numbers
satisfying the four-torsion equation relative to a chosen coloring are 512 and
1024. The equation is expressed by two uses of the tribracket graph, so any
tribracket isomorphism preserves its solution count.

The finite counts use three free coordinates and the two differences of the
outside colors on successive crossing triples.
-/


private abbrev Color := ZMod 8

private def asColor (a : Fin 8) : Color := a

private def groupOperation {R : Type} [AddCommGroup R] (a b c : R) : R := a + b - c

private lemma group_reidemeister {R : Type} [AddCommGroup R] (a b c d : R) :
    groupOperation b (groupOperation a b c) (groupOperation a b d) =
      groupOperation c (groupOperation a b c) (groupOperation a c d) ∧
    groupOperation c (groupOperation a b c) (groupOperation a c d) =
      groupOperation d (groupOperation a b d) (groupOperation a c d) := by
  constructor <;> unfold groupOperation <;> abel

private lemma group_entropic {R : Type} [AddCommGroup R] (a b c d e f g h i : R) :
    groupOperation (groupOperation a b c) (groupOperation d e f) (groupOperation g h i) =
      groupOperation (groupOperation a d g) (groupOperation b e h) (groupOperation c f i) := by
  unfold groupOperation
  abel

private def operation (a b c : Color) : Color := groupOperation a b c

private def table : Table 8 where
  op := operation
  forward := operation
  backward := fun a c d => asColor d - asColor a + asColor c
  latin₁ := by
    intro b c
    constructor
    · intro a a' h
      change asColor a + asColor b - asColor c = asColor a' + asColor b - asColor c at h
      change asColor a = asColor a'
      linear_combination h
    · intro d
      refine ⟨asColor d - asColor b + asColor c, ?_⟩
      change (asColor d - asColor b + asColor c) + asColor b - asColor c = asColor d
      abel
  forward_spec := by
    intro a b c d
    change asColor a + asColor b - asColor d = asColor c ↔
      asColor a + asColor b - asColor c = asColor d
    rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add, add_comm (asColor c)]
  backward_spec := by
    intro a b c d
    change asColor d - asColor a + asColor c = asColor b ↔
      asColor a + asColor b - asColor c = asColor d
    constructor <;> intro h <;> linear_combination -h
  reidemeister := fun a b c d => group_reidemeister (asColor a) (asColor b) (asColor c) (asColor d)
  entropic := fun a b c d e f g h i =>
    group_entropic (asColor a) (asColor b) (asColor c) (asColor d) (asColor e)
      (asColor f) (asColor g) (asColor h) (asColor i)

private def braid (strong : Bool) : Word 3 :=
  (if strong then List.replicate 4 (0, true) else []) ++
    List.replicate (if strong then 4 else 2) (2, true)

private def leftWeight (strong : Bool) : Color := if strong then 4 else 0
private def rightWeight (strong : Bool) : Color := if strong then 4 else 2

private def rowCondition (a b : Color) (r : Row 8 3) :=
  a * (asColor (r 0) - asColor (r 2)) = 0 ∧
    b * (asColor (r 2) - asColor (r 4)) = 0

private lemma fixed_braid (r : Row 8 3) (strong : Bool) :
    r ∈ colorings table (braid strong) ↔ rowCondition (leftWeight strong) (rightWeight strong) r := by
  rw [colorings, Finset.mem_filter]
  cases strong <;>
    simp only [Finset.mem_univ, true_and, braid, leftWeight, rightWeight, rowCondition,
      Bool.false_eq_true, if_false, if_true, List.replicate_succ, List.replicate_zero,
      List.nil_append, List.cons_append, List.foldl_cons, List.foldl_nil, zero_mul, true_and]
  · constructor
    · intro h
      have h3 := congrFun h (3 : Fin 5)
      norm_num [cross, Function.update, table, operation, groupOperation, Fin.mk.injEq] at h3
      specialize h3 rfl
      change asColor (r 2) + (asColor (r 2) + asColor (r 3) - asColor (r 4)) -
        asColor (r 4) = asColor (r 3) at h3
      linear_combination h3
    · intro h
      funext i
      fin_cases i <;> norm_num [cross, Function.update, table, operation, groupOperation, Fin.mk.injEq]
      change asColor (r 2) + (asColor (r 2) + asColor (r 3) - asColor (r 4)) -
        asColor (r 4) = asColor (r 3)
      linear_combination h
  · let lhs := fun (x y z : Color) => x + (x + (x + (x + y - z) - z) - z) - z
    constructor
    · intro h
      have h1 := congrFun h (1 : Fin 5)
      have h3 := congrFun h (3 : Fin 5)
      norm_num [cross, Function.update, table, operation, groupOperation, Fin.mk.injEq] at h1 h3
      change lhs (asColor (r 0)) (asColor (r 1)) (asColor (r 2)) = asColor (r 1) at h1
      change lhs (asColor (r 2)) (asColor (r 3)) (asColor (r 4)) = asColor (r 3) at h3
      dsimp only [lhs] at h1 h3
      constructor
      · linear_combination h1
      · linear_combination h3
    · rintro ⟨h1,h3⟩
      funext i
      fin_cases i <;> norm_num [cross, Function.update, table, operation, groupOperation, Fin.mk.injEq]
      · change lhs (asColor (r 0)) (asColor (r 1)) (asColor (r 2)) = asColor (r 1)
        dsimp only [lhs]
        linear_combination h1
      · change lhs (asColor (r 2)) (asColor (r 3)) (asColor (r 4)) = asColor (r 3)
        dsimp only [lhs]
        linear_combination h3

private abbrev ScalarFiber (j : Color) := {v : Color // j * v = 0}
private abbrev PairFiber (j a : Color) := {v : Color // j * v = 0 ∧ a * v = 0}
private abbrev coordinates (j a b : Color) :=
  ScalarFiber j × ScalarFiber j × ScalarFiber j × PairFiber j a × PairFiber j b

private def Rows (j a b : Color) :=
  { r : Row 8 3 // rowCondition a b r ∧ ∀ i, j * asColor (r i) = 0 }

private def coordEquiv (j a b : Color) : Rows j a b ≃ coordinates j a b where
  toFun r :=
    ⟨⟨asColor (r.val 0), r.property.2 0⟩,
     ⟨asColor (r.val 1), r.property.2 1⟩,
     ⟨asColor (r.val 3), r.property.2 3⟩,
     ⟨asColor (r.val 0) - asColor (r.val 2),
       by linear_combination r.property.2 0 - r.property.2 2, r.property.1.1⟩,
     ⟨asColor (r.val 2) - asColor (r.val 4),
       by linear_combination r.property.2 2 - r.property.2 4, r.property.1.2⟩⟩
  invFun := by
    rintro ⟨⟨x0,h0⟩,⟨x1,h1⟩,⟨x3,h3⟩,⟨d02,hd02,ha⟩,⟨d24,hd24,hb⟩⟩
    refine ⟨![x0,x1,x0-d02,x3,x0-d02-d24], ⟨?_,?_⟩⟩
    · constructor
      · change a * (x0 - (x0-d02)) = 0
        linear_combination ha
      · change b * (x0 - d02 - (x0-d02-d24)) = 0
        linear_combination hb
    · intro i
      fin_cases i
      · exact h0
      · exact h1
      · change j * (x0-d02) = 0
        linear_combination h0-hd02
      · exact h3
      · change j * (x0-d02-d24) = 0
        linear_combination h0-hd02-hd24
  left_inv r := by
    apply Subtype.ext
    funext i
    fin_cases i
    · rfl
    · rfl
    · change asColor (r.val 0) - (asColor (r.val 0) - asColor (r.val 2)) = asColor (r.val 2)
      ring
    · rfl
    · change asColor (r.val 0) - (asColor (r.val 0) - asColor (r.val 2)) -
        (asColor (r.val 2) - asColor (r.val 4)) = asColor (r.val 4)
      ring
  right_inv r := by
    obtain ⟨⟨x0,h0⟩,⟨x1,h1⟩,⟨x3,h3⟩,⟨d02,hd02,ha⟩,⟨d24,hd24,hb⟩⟩ := r
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))))
    · change x0 - (x0-d02) = d02
      ring
    · change x0-d02 - (x0-d02-d24) = d24
      ring

private def rowEquiv (strong : Bool) :
    ↥(colorings table (braid strong)) ≃ Rows 0 (leftWeight strong) (rightWeight strong) where
  toFun r := ⟨r.val, (fixed_braid _ _).mp r.property, fun _ => zero_mul _⟩
  invFun r := ⟨r.val, (fixed_braid _ _).mpr r.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma row_sub (r b : Row 8 3) (a c : Color) (hb : rowCondition a c b) :
    rowCondition a c (fun i => asColor (r i) - asColor (b i)) ↔ rowCondition a c r := by
  unfold rowCondition at *
  change (a * ((asColor (r 0)-asColor (b 0))-(asColor (r 2)-asColor (b 2)))=0 ∧
      c * ((asColor (r 2)-asColor (b 2))-(asColor (r 4)-asColor (b 4)))=0) ↔ _
  constructor <;> rintro ⟨h0,h2⟩ <;> constructor
  · linear_combination h0+hb.1
  · linear_combination h2+hb.2
  · linear_combination h0-hb.1
  · linear_combination h2-hb.2

private lemma row_term (r b : Row 8 3) (a c : Color) (hr : rowCondition a c r)
    (hb : rowCondition a c b) :
    rowCondition a c (fun i => operation (r i) (r i) (b i)) := by
  unfold rowCondition at *
  change a * ((asColor (r 0)+asColor (r 0)-asColor (b 0)) -
      (asColor (r 2)+asColor (r 2)-asColor (b 2))) = 0 ∧
    c * ((asColor (r 2)+asColor (r 2)-asColor (b 2)) -
      (asColor (r 4)+asColor (r 4)-asColor (b 4))) = 0
  constructor
  · linear_combination 2*hr.1-hb.1
  · linear_combination 2*hr.2-hb.2

private def Quad (strong : Bool) (b : colorings table (braid strong)) :=
  { r : colorings table (braid strong) // ∃ c : colorings table (braid strong),
    graph table r.val r.val b.val c.val ∧ graph table c.val c.val b.val b.val }

private lemma quad_character {strong : Bool} (r b : colorings table (braid strong)) :
    (∃ c : colorings table (braid strong),
      graph table r.val r.val b.val c.val ∧ graph table c.val c.val b.val b.val) ↔
      ∀ i, 4 * (asColor (r.val i) - asColor (b.val i)) = 0 := by
  constructor
  · rintro ⟨c,hr,hc⟩ i
    have h1 := hr i
    have h2 := hc i
    change asColor (r.val i) + asColor (r.val i) - asColor (b.val i) = asColor (c.val i) at h1
    change asColor (c.val i) + asColor (c.val i) - asColor (b.val i) = asColor (b.val i) at h2
    linear_combination 2*h1+h2
  · intro h
    have hr := (fixed_braid _ _).mp r.property
    have hb := (fixed_braid _ _).mp b.property
    let c : colorings table (braid strong) := ⟨fun i => operation (r.val i) (r.val i) (b.val i),
      (fixed_braid _ _).mpr (row_term r.val b.val _ _ hr hb)⟩
    refine ⟨c, fun _ => rfl, fun i => ?_⟩
    let x := asColor (r.val i)
    let y := asColor (b.val i)
    change (x+x-y) + (x+x-y) - y = y
    linear_combination h i

private def quadEquiv (strong : Bool) (b : colorings table (braid strong)) :
    Quad strong b ≃ Rows 4 (leftWeight strong) (rightWeight strong) := by
  have hcenter := (fixed_braid _ _).mp b.property
  refine {
    toFun := fun r =>
      ⟨fun i => asColor (r.val.val i) - asColor (b.val i),
       (row_sub r.val.val b.val _ _ hcenter).mpr ((fixed_braid _ _).mp r.val.property),
       (quad_character r.val b).mp r.property⟩
    invFun := ?_
    left_inv := ?_
    right_inv := ?_ }
  · intro r
    let plus : Row 8 3 := fun i => asColor (r.val i) + asColor (b.val i)
    have hsub : (fun i => asColor (plus i) - asColor (b.val i) : Row 8 3) = r.val := by
      funext i
      change asColor (r.val i) + asColor (b.val i) - asColor (b.val i) = asColor (r.val i)
      ring
    have hplus := (row_sub plus b.val _ _ hcenter).mp (hsub.symm ▸ r.property.1)
    let c : colorings table (braid strong) := ⟨plus, (fixed_braid _ _).mpr hplus⟩
    refine ⟨c, (quad_character c b).mpr ?_⟩
    intro i
    have he := congrFun hsub i
    change (asColor (r.val i) + asColor (b.val i) - asColor (b.val i)) = asColor (r.val i) at he
    change 4 * (asColor (r.val i) + asColor (b.val i) - asColor (b.val i)) = 0
    rw [he]
    exact r.property.2 i
  · intro r
    apply Subtype.ext
    apply Subtype.ext
    funext i
    change (asColor (r.val.val i) - asColor (b.val i)) + asColor (b.val i) = asColor (r.val.val i)
    ring
  · intro r
    apply Subtype.ext
    funext i
    change asColor (r.val i) + asColor (b.val i) - asColor (b.val i) = asColor (r.val i)
    ring

private lemma rows_card (j a b : Color) :
    Nat.card (Rows j a b) =
      Fintype.card (ScalarFiber j) ^ 3 * Fintype.card (PairFiber j a) *
        Fintype.card (PairFiber j b) := by
  rw [Nat.card_congr (coordEquiv j a b), Nat.card_eq_fintype_card]
  simp only [coordinates, Fintype.card_prod]
  ring

private lemma card_braid (strong : Bool) :
    (colorings table (braid strong)).card = 8192 := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr (rowEquiv strong), rows_card]
  cases strong <;> decide +kernel

private lemma card_quad (strong : Bool) (b : colorings table (braid strong)) :
    Nat.card (Quad strong b) = if strong then 1024 else 512 := by
  rw [Nat.card_congr (quadEquiv strong b), rows_card]
  cases strong <;> decide +kernel

private lemma not_iso : ¬ isomorphic table (braid false) (braid true) := by
  rintro ⟨e, he⟩
  have hz : (fun _ => (0 : Fin 8)) ∈ colorings table (braid false) := by
    rw [fixed_braid]
    unfold rowCondition
    decide +kernel
  let z : colorings table (braid false) := ⟨fun _ => 0, hz⟩
  have eqv : Quad false z ≃ Quad true (e z) := by
    apply e.subtypeEquiv
    intro r
    constructor
    · rintro ⟨c,h₁,h₂⟩
      exact ⟨e c,(he r r z c).mp h₁,(he c c z z).mp h₂⟩
    · rintro ⟨c,h₁,h₂⟩
      refine ⟨e.symm c, (he r r z (e.symm c)).mpr ?_, (he (e.symm c) (e.symm c) z z).mpr ?_⟩
      · simpa only [Equiv.apply_symm_apply] using h₁
      · simpa only [Equiv.apply_symm_apply] using h₂
  have hh := Nat.card_congr eqv
  rw [card_quad, card_quad] at hh
  norm_num at hh

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_11005.main := by
  exact ⟨8, table, 3, 3, braid false, braid true,
    (card_braid false).trans (card_braid true).symm, not_iso⟩
