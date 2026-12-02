import OMAStatements.S_arxiv_2510_16190

namespace OMA.S_arxiv_2510_16190

def vertices : List IPt :=
  [(65536, 13), (15, 65534), (65535, 65534), (65535, 17),
   (25, 65527), (65538, 65527), (65538, 0), (10, 65528),
   (65517, 65528), (65517, 28), (0, 65545), (65536, 65545)]

def layers : List ℕ := [8, 10, 2, 6, 4, 9, 11, 7, 5, 3, 1, 0]

def foldPage (j : ℕ) : ℕ := [1, 0, 2][j % 3]!
def folds : List ℤ := [13, 15, 3, 17, 25, 7, 0, 10, 27, 28, 0, -9]

def inward (side : ℕ) (p : IPt) : ℤ :=
  if side = 0 then p.1 else if side = 1 then p.2 else 131072 - p.1 - p.2

def prev (i : ℕ) : ℕ := (i + 11) % 12
def next (i : ℕ) : ℕ := (i + 1) % 12

def edgeDir (i : ℕ) : IPt := [(-1, 1), (1, 0), (0, -1)][i % 3]!
def edgeLen (i : ℕ) : ℤ :=
  max (abs (vertices[next i]!.1 - vertices[i]!.1))
      (abs (vertices[next i]!.2 - vertices[i]!.2))

def foldEnds (j : ℕ) : ℕ × ℕ :=
  (min layers[prev j]! layers[j]!, max layers[prev j]! layers[j]!)

theorem width_data :
    (List.range 12).all (fun i =>
      decide (inward (foldPage i) vertices[i]! = folds[i]! ∧
        0 < edgeLen i ∧
        vertices[next i]!.1 - vertices[i]!.1 = edgeLen i * (edgeDir i).1 ∧
        vertices[next i]!.2 - vertices[i]!.2 = edgeLen i * (edgeDir i).2 ∧
        -30 ≤ folds[i]! ∧ folds[i]! ≤ 30)) = true := by decide

theorem total_length_data : ((List.range 12).map edgeLen).sum = 786228 := by decide

theorem nesting_data :
    (List.range 12).all (fun i => (List.range 12).all (fun j =>
      decide ((i ≠ j ∧ foldPage i = foldPage j) →
        (foldEnds i).1 ≠ (foldEnds j).1 ∧ (foldEnds i).1 ≠ (foldEnds j).2 ∧
        (foldEnds i).2 ≠ (foldEnds j).1 ∧ (foldEnds i).2 ≠ (foldEnds j).2 ∧
        folds[i]! ≠ folds[j]! ∧
        ((foldEnds i).1 < (foldEnds j).1 ∧ (foldEnds j).1 < (foldEnds i).2 →
          (foldEnds j).2 < (foldEnds i).2 ∧ folds[i]! < folds[j]!)))) = true := by decide



def crossing (i j : ℕ) : Option Crossing :=
  let a := vertices[i]!
  let b := vertices[j]!
  let u := isub (vertices[next i]!) a
  let v := isub (vertices[next j]!) b
  let d := isub b a
  let k := det2 u v
  if k = 0 then none else
    let s := param (det2 d v) k
    let t := param (det2 d u) k
    if proper s ∧ proper t then
      let o := decide (layers[j]! < layers[i]!)
      some ⟨i, j, s, t, o, decide (0 < k) == o⟩
    else none

def pairIds : List (ℕ × ℕ) :=
  (List.range 12).flatMap (fun i => (List.range 12).filterMap (fun j =>
    if i + 1 < j ∧ ¬ (i = 0 ∧ j = 11) then some (i, j) else none))

def crossingList : List Crossing := pairIds.filterMap (fun p => crossing p.1 p.2)

def noSingularPair (i j : ℕ) : Bool :=
  let a := vertices[i]!
  let b := vertices[j]!
  let u := isub (vertices[next i]!) a
  let v := isub (vertices[next j]!) b
  let d := isub b a
  let k := det2 u v
  if k = 0 then decide (det2 d u ≠ 0) else
    let s := param (det2 d v) k
    let t := param (det2 d u) k
    decide ((closed s ∧ closed t) → (proper s ∧ proper t))

theorem no_singular_pairs : pairIds.all (fun p => noSingularPair p.1 p.2) = true := by decide

def crossingPoint (c : Crossing) : IPt × ℤ :=
  let a := vertices[c.left]!
  let u := isub vertices[next c.left]! a
  let t := c.leftParam
  ((t.den * a.1 + t.num * u.1, t.den * a.2 + t.num * u.2), t.den)



theorem no_triples : ((crossingList.map crossingPoint).zipIdx.all (fun (p,i) =>
    (crossingList.map crossingPoint).zipIdx.all (fun (q,j) =>
      if i < j then distinctPoints p q else true))) = true := by decide



def gauss : List Visit :=
  (List.range 12).flatMap (fun i =>
    let tagged := crossingList.zipIdx.filterMap (fun (c, k) =>
      if c.left = i then some (c.leftParam, (k, c.leftOver, c.positive))
      else if c.right = i then some (c.rightParam, (k, !c.leftOver, c.positive))
      else none)
    (sortVisits tagged).map Prod.snd)

def code7 : List Visit :=
  [(1,true,true), (0,true,false), (2,false,false), (3,true,true), (4,false,true),
   (2,true,false), (5,true,false), (6,true,true), (0,false,false), (4,true,true),
   (3,false,true), (1,false,true), (6,false,true), (5,false,false)]

theorem crossing_code : gauss = code7 := by decide

def code4 : List Visit :=
  [(0,true,false), (2,false,false), (3,true,true), (4,false,true),
   (2,true,false), (0,false,false), (4,true,true), (3,false,true)]



theorem code_relabel :
    code4.map (fun (c,o,s) => ([2,0,4,3,1][c]!,o,s)) =
      standardBraidCode.reverse.rotate 1 := by decide

/-- The crossings avoid both crease ends of their two incident sheets. -/
theorem crossing_parameters_proper :
    ∀ c ∈ crossingList, proper c.leftParam ∧ proper c.rightParam := by
  have h : crossingList.all (fun c => decide
      (proper c.leftParam ∧ proper c.rightParam)) = true := by decide
  intro c hc
  exact of_decide_eq_true ((List.all_eq_true.mp h) c hc)

theorem crossing_indices :
    ∀ c ∈ crossingList, c.left < c.right ∧ c.right < 12 := by
  have h : crossingList.all (fun c => decide
      (c.left < c.right ∧ c.right < 12)) = true := by decide
  intro c hc
  exact of_decide_eq_true ((List.all_eq_true.mp h) c hc)

theorem crossing_denominators_positive :
    ∀ c ∈ crossingList, 0 < c.leftParam.den ∧ 0 < c.rightParam.den := by
  intro c hc
  rcases crossing_parameters_proper c hc with ⟨hl, hr⟩
  exact ⟨lt_trans hl.1 hl.2, lt_trans hr.1 hr.2⟩



def perturbedPolygon : PolygonProjection :=
  ⟨vertices, fun i j => decide (layers[j]! < layers[i]!)⟩

theorem perturbed_polygon_regular : perturbedPolygon.regular = true := by decide

theorem polygon_crossings_agree :
    perturbedPolygon.crossings = crossingList := by decide

theorem polygon_gauss_agrees :
    perturbedPolygon.gauss = gauss := by decide



def perturbedRegularPolygon : RegularPolygon :=
  ⟨perturbedPolygon, perturbed_polygon_regular⟩

theorem gaussOf_perturbed : gaussOf perturbedRegularPolygon = gauss :=
  polygon_gauss_agrees

theorem crossing_points_coincide :
    ∀ c ∈ crossingList, distinctPoints
      (perturbedPolygon.pointAt c.left c.leftParam)
      (perturbedPolygon.pointAt c.right c.rightParam) = false := by
  have h : crossingList.all (fun c => decide (distinctPoints
      (perturbedPolygon.pointAt c.left c.leftParam)
      (perturbedPolygon.pointAt c.right c.rightParam) = false)) = true := by decide
  intro c hc
  exact of_decide_eq_true ((List.all_eq_true.mp h) c hc)

theorem numerator_of_point_is_interior (c : Crossing) (hc : c ∈ crossingList) :
    0 < c.leftParam.num ∧ c.leftParam.num < c.leftParam.den ∧
    0 < c.rightParam.num ∧ c.rightParam.num < c.rightParam.den := by
  rcases crossing_parameters_proper c hc with ⟨hs, ht⟩
  exact ⟨hs.1, hs.2, ht.1, ht.2⟩



theorem proper_time {t : Param} (h : proper t) : 0 < t.time ∧ t.time < 1 := by
  have hd : (0 : ℝ) < t.den := by exact_mod_cast lt_trans h.1 h.2
  have hn : (0 : ℝ) < t.num := by exact_mod_cast h.1
  have hnd : (t.num : ℝ) < t.den := by exact_mod_cast h.2
  exact ⟨div_pos hn hd, (div_lt_one hd).2 hnd⟩

noncomputable def planarSegmentPoint (P : PolygonProjection) (i : ℕ) (t : Param) : ℝ × ℝ :=
  ((P.edgeStart i).1 + t.time * (P.tangent i).1,
   (P.edgeStart i).2 + t.time * (P.tangent i).2)

theorem planarSegmentPoint_fraction (P : PolygonProjection) (i : ℕ) (t : Param)
    (ht : 0 < t.den) :
    planarSegmentPoint P i t =
      (((P.pointAt i t).1.1 : ℝ) / t.den, ((P.pointAt i t).1.2 : ℝ) / t.den) := by
  have hd : (t.den : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  unfold planarSegmentPoint PolygonProjection.pointAt Param.time
  congr 1 <;> push_cast <;> field_simp [hd]

theorem crossing_real_points_coincide :
    ∀ c ∈ crossingList, planarSegmentPoint perturbedPolygon c.left c.leftParam =
      planarSegmentPoint perturbedPolygon c.right c.rightParam := by
  intro c hc
  obtain ⟨hl,hr⟩ := crossing_denominators_positive c hc
  have hl' : (c.leftParam.den : ℝ) ≠ 0 := by exact_mod_cast hl.ne'
  have hr' : (c.rightParam.den : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have h := crossing_points_coincide c hc
  unfold distinctPoints at h
  have h' := of_decide_eq_false h
  push Not at h'
  rw [planarSegmentPoint_fraction _ _ _ hl, planarSegmentPoint_fraction _ _ _ hr]
  apply Prod.ext
  · apply (div_eq_div_iff hl' hr').2
    exact_mod_cast h'.1
  · apply (div_eq_div_iff hl' hr').2
    exact_mod_cast h'.2

def code5 : List Visit := deleteVisits code7 [5, 6]

theorem bigon_certificate : CancellableBigon code7 (7, false) (13, false) := by
  unfold CancellableBigon
  decide

theorem monogon_certificate : Monogon code5 (0, false) := by
  unfold Monogon
  decide

theorem cancel_big_on_code : deleteVisits code7
    [crossingId code7 (7, false), crossingId code7 (13, false)] = code5 := by decide

theorem cancel_monogon_on_code : deleteVisits code5 [crossingId code5 (0, false)] = code4 := by decide

def names (n : ℕ) : ℕ :=
  if n < 5 then [2, 0, 4, 3, 1][n]! else n

theorem names_four (n : ℕ) : names (names (names (names n))) = n := by
  by_cases h : n < 5
  · interval_cases n <;> decide
  · simp [names, h]

theorem names_injective : Function.Injective names := by
  intro a b h
  have h' := congrArg (fun n => names (names (names n))) h
  simpa only [names_four] using h'

theorem renaming_certificate :
    code4.map (fun v => (names v.1, v.2)) = standardBraidCode.reverse.rotate 1 := by decide

theorem gauss_equiv_standard_braid : GaussEquiv gauss standardBraidCode := by
  rw [crossing_code]
  have hII := GaussEquiv.removeII (7, false) (13, false) bigon_certificate
  rw [cancel_big_on_code] at hII
  have hI := GaussEquiv.removeI (0, false) monogon_certificate
  rw [cancel_monogon_on_code] at hI
  have hNames := GaussEquiv.rename code4 names names_injective
  rw [renaming_certificate] at hNames
  exact hII.trans (hI.trans (hNames.trans
    ((GaussEquiv.rotate standardBraidCode.reverse 1).symm.trans
      (GaussEquiv.reverse standardBraidCode).symm)))

/-- Current order down the braid, and visits recorded separately on each
of the labeled strands. -/
structure BraidState where
  order : List ℕ
  visits : List (List Visit)

def braidStep (state : BraidState) (crossing : ℕ) (generator : ℤ) : BraidState :=
  let position := generator.natAbs - 1
  let left := state.order[position]!
  let right := state.order[position + 1]!
  let positive := decide (0 < generator)
  ⟨(state.order.set position right).set (position + 1) left,
    (state.visits.set left (state.visits[left]! ++ [(crossing, positive, positive)])).set
      right (state.visits[right]! ++ [(crossing, !positive, positive)])⟩

def standardBraidWord : List ℤ := [1, -2, 1, -2]

def standardBraidState : BraidState :=
  standardBraidWord.zipIdx.foldl (fun state (generator, i) =>
    braidStep state (i + 1) generator) ⟨[0, 1, 2], [[], [], []]⟩

/-- On closure the bottom strand at position i rejoins the top strand i. -/
def returnStrand (state : BraidState) (label : ℕ) : ℕ :=
  state.order.idxOf label

def closureOrder : List ℕ :=
  let next := returnStrand standardBraidState
  [0, next 0, next (next 0)]

theorem closure_is_one_component :
    closureOrder.Nodup ∧ closureOrder.length = 3 ∧
      returnStrand standardBraidState closureOrder[2]! = 0 := by decide

theorem braid_code_certificate :
    closureOrder.flatMap (fun label => standardBraidState.visits[label]!) =
      standardBraidCode := by decide

/-- A small test of the type III condition and permutation, the move
σ₁σ₂σ₁ → σ₂σ₁σ₂ inside the closure of σ₁σ₂σ₁σ₁. -/
private def braidSlideInput : List Visit :=
  [(1,true,true), (2,true,true), (2,false,true), (3,false,true),
   (4,true,true), (1,false,true), (3,true,true), (4,false,true)]

private def braidSlideOutput : List Visit :=
  [(2,true,true), (1,true,true), (3,false,true), (2,false,true),
   (4,true,true), (3,true,true), (1,false,true), (4,false,true)]

private theorem braid_slide_test : GaussEquiv braidSlideInput braidSlideOutput := by
  have h : SlidingTriangle braidSlideInput (1, false) (5, true) (3, false) := by
    unfold SlidingTriangle
    decide
  have hm := GaussEquiv.slideIII (1, false) (5, true) (3, false) h
  have he : slideTriangle braidSlideInput (1, false) (5, true) (3, false) =
      braidSlideOutput := by decide
  rwa [he] at hm

def latticeCrossings : List IPt :=
  [(21,65528), (65517,32), (65535,65527), (65517,35),
   (65517,65527), (65536,65527), (17,65528)]

theorem lattice_crossings_certificate :
    ((crossingList.map crossingPoint).zip latticeCrossings).all
      (fun ((q,d), p) => decide (q.1 = d*p.1 ∧ q.2 = d*p.2)) = true ∧
      crossingList.length = latticeCrossings.length := by decide

def bigonBoundary : List IPt :=
  [latticeCrossings[6]!, vertices[7]!, vertices[6]!, vertices[5]!,
   latticeCrossings[5]!, vertices[11]!, vertices[10]!]

/-- The under-strand is fixed while the over-strand is removed across the bigon.
Thus the boundary of the resulting monogon follows the original under-strand. -/
def monogonBoundary : List IPt :=
  [latticeCrossings[1]!, vertices[0]!, latticeCrossings[5]!, vertices[11]!,
   vertices[10]!, latticeCrossings[6]!, vertices[9]!]

def signedDoubleArea (points : List IPt) : ℤ :=
  ((points.zip (points.rotate 1)).map fun (p,q) => p.1*q.2 - p.2*q.1).sum

/-- Both face walks follow the exterior face in this chart. They can be
cancelled in the connected diagram on the sphere, where the exterior is a disk. -/
theorem exterior_face_certificate :
    signedDoubleArea bigonBoundary = 4296146715 ∧
    signedDoubleArea monogonBoundary = 4294967144 := by decide

noncomputable section



def axisDir (i : ℕ) : Pt := rPt (edgeDir i)
noncomputable def transverse (i : ℕ) : Pt :=
  if i % 3 = 0 then (-1/2,-1/2) else if i % 3 = 1 then (-1/2,1) else (1,-1/2)

noncomputable def turn (i : ℕ) : ℝ := if i % 2 = 0 then 1 else -1

def along (i : ℕ) : ℤ := ((List.range i).map edgeLen).sum

noncomputable def sheetMap (i : ℕ) (p : Pt) : Pt :=
  addP (rPt vertices[i]!) (addP (smulP (p.1 - along i) (axisDir i))
    (smulP (turn i * p.2) (transverse i)))

noncomputable def crease (i : ℕ) (v : ℝ) : ℝ := along i + turn i * v / 2

noncomputable def inStripPatch (i : ℕ) (p : Pt) : Prop :=
  |p.2| ≤ 61440 ∧ crease i p.2 ≤ p.1 ∧ p.1 ≤ crease (i+1) p.2

theorem strip_isometry (i : ℕ) (a b : Pt) :
    areaNorm (subP (sheetMap i a) (sheetMap i b)) = sqStripNorm (subP a b) := by
  unfold sheetMap axisDir edgeDir transverse turn
  have hi : i % 3 < 3 := Nat.mod_lt _ (by decide)
  have hj : i % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases hi' : i % 3 <;> interval_cases hj' : i % 2 <;>
    simp [rPt, addP, subP, smulP, areaNorm, sqStripNorm, *] <;> ring

theorem end_crease_agrees (i : Fin 11) (v : ℝ) :
    sheetMap i (crease ((i : ℕ) + 1) v,v) =
      sheetMap ((i : ℕ) + 1) (crease ((i : ℕ) + 1) v,v) := by
  fin_cases i <;> norm_num [sheetMap, crease, along, edgeLen, edgeDir, axisDir, transverse,
    turn, rPt, addP, smulP, vertices, next, List.range_succ] <;> constructor <;> ring

theorem final_crease_agrees (v : ℝ) :
    sheetMap 11 (crease 12 v,v) = sheetMap 0 (crease 0 v,v) := by
  norm_num [sheetMap, crease, along, edgeLen, edgeDir, axisDir, transverse, turn,
    rPt, addP, smulP, vertices, next, List.range_succ]
  constructor <;> ring

theorem band_partition_ordered (i : Fin 12) (v : ℝ) (hv : |v| ≤ 61440) :
    crease i v < crease ((i : ℕ)+1) v := by
  have hr := abs_le.mp hv
  fin_cases i <;> norm_num [crease, along, edgeLen, vertices, next, turn, List.range_succ] <;> linarith

noncomputable def inw (side : ℕ) (p : Pt) : ℝ :=
  if side = 0 then p.1 else if side = 1 then p.2 else 131072 - p.1 - p.2

def thirdSide (i : ℕ) : ℕ := [2,1,0][i % 3]!
def mid (i : ℕ) : ℤ := inward (thirdSide i) vertices[i]!

theorem projected_patch (i : Fin 12) (p : Pt) (h : inStripPatch i p) :
    (folds[i.val]! : ℝ) ≤ inw (foldPage i) (sheetMap i p) ∧
    (folds[next i]! : ℝ) ≤ inw (foldPage (next i)) (sheetMap i p) ∧
    |inw (thirdSide i) (sheetMap i p) - mid i| ≤ 61440 := by
  rcases p with ⟨u,v⟩
  rcases h with ⟨hW,hL,hR⟩
  have hV := abs_le.mp hW
  fin_cases i <;>
    norm_num [crease, inw, sheetMap, along, edgeLen, vertices, next, turn, axisDir,
      transverse, rPt, addP, smulP, edgeDir, foldPage, folds, thirdSide, mid, inward,
      List.range_succ] at hL hR ⊢ <;>
    constructor <;> first | linarith | (constructor <;> first | linarith | (apply abs_le.mpr; constructor <;> linarith))

theorem strict_ratio : (786228 : ℝ) / (Real.sqrt 3 * 61440) < 8 := by
  have hs : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hsq : (Real.sqrt (3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h16 : (8 / 5 : ℝ) < Real.sqrt 3 := by nlinarith
  rw [div_lt_iff₀ (mul_pos hs (by norm_num))]
  nlinarith


noncomputable def patchOrder (i : Nat) : ℝ := layers[i]!
noncomputable def foldValue (i : Nat) : ℝ :=
  ((layers[prev i]! : ℝ) + (layers[i]! : ℝ)) / 2

noncomputable def bump (i : Nat) (p : Pt) : ℝ :=
  max 0 (1 - 3 * |inw (foldPage i) p - (folds[i]! : ℝ)|)

theorem bump_nonneg (i : Nat) (p : Pt) : 0 ≤ bump i p := le_max_left _ _
theorem bump_le_one (i : Nat) (p : Pt) : bump i p ≤ 1 := by
  unfold bump
  apply max_le (by norm_num)
  linarith [abs_nonneg (inw (foldPage i) p - (folds[i]! : ℝ))]

theorem bump_pos_iff (i : Nat) (p : Pt) :
    0 < bump i p ↔ |inw (foldPage i) p - (folds[i]! : ℝ)| < 1/3 := by
  simp only [bump, lt_max_iff, lt_self_iff_false, false_or]
  constructor <;> intro h <;> linarith

theorem bump_eq_one (i : Nat) (p : Pt) :
    bump i p = 1 ↔ inw (foldPage i) p = (folds[i]! : ℝ) := by
  constructor
  · intro h
    have hh : 0 < bump i p := by linarith
    have hmax : 0 < 1 - 3 * |inw (foldPage i) p - (folds[i]! : ℝ)| := by
      simpa [bump, lt_max_iff] using hh
    rw [bump, max_eq_right hmax.le] at h
    have ha : |inw (foldPage i) p - (folds[i]! : ℝ)| = 0 := by linarith
    exact sub_eq_zero.mp (abs_eq_zero.mp ha)
  · intro h
    norm_num [bump,h]

-- Each sheet has the two crease inequalities and a transverse width bound.
def patchBounds (i : Nat) (p : Pt) : Prop :=
  (folds[i]! : ℝ) ≤ inw (foldPage i) p ∧
  (folds[next i]! : ℝ) ≤ inw (foldPage (next i)) p ∧
  |inw (thirdSide i) p - mid i| ≤ 61440

private theorem finite12 {P : ℕ → Prop} [DecidablePred P]
    (h : (List.range 12).all (fun i => decide (P i)) = true)
    (i : Fin 12) : P i := by
  exact of_decide_eq_true ((List.all_eq_true.mp h) i (List.mem_range.mpr i.isLt))

private theorem finite12' {P : ℕ → ℕ → Prop} [DecidableRel P]
    (h : (List.range 12).all (fun i => (List.range 12).all (fun j => decide (P i j))) = true)
    (i j : Fin 12) : P i j := by
  exact of_decide_eq_true ((List.all_eq_true.mp ((List.all_eq_true.mp h) i
    (List.mem_range.mpr i.isLt))) j (List.mem_range.mpr j.isLt))

theorem fold_range (i : Fin 12) : (-30 : ℤ) ≤ folds[i.val]! ∧ folds[i.val]! ≤ 30 := by
  exact finite12 (P := fun i => (-30 : ℤ) ≤ folds[i]! ∧ folds[i]! ≤ 30) (by decide) i

theorem mid_range (i : Fin 12) : (65500 : ℤ) ≤ mid i ∧ mid i ≤ 65570 := by
  exact finite12 (P := fun i => (65500 : ℤ) ≤ mid i ∧ mid i ≤ 65570) (by decide) i

theorem sides3 (i : Fin 12) :
    foldPage i < 3 ∧ foldPage (next i) < 3 ∧ thirdSide i < 3 ∧
    foldPage i ≠ foldPage (next i) ∧ foldPage i ≠ thirdSide i ∧
    foldPage (next i) ≠ thirdSide i := by
  exact finite12 (P := fun i =>
    foldPage i < 3 ∧ foldPage (next i) < 3 ∧ thirdSide i < 3 ∧
    foldPage i ≠ foldPage (next i) ∧ foldPage i ≠ thirdSide i ∧
    foldPage (next i) ≠ thirdSide i) (by decide) i

theorem excluded_sheet (i k : Fin 12)
    (hi : (foldEnds k).1 < layers[i.val]! ∧ layers[i.val]! < (foldEnds k).2)
    (p : Pt) (hp : patchBounds i p) : bump k p = 0 := by
  have ht := fold_range k
  have hmid := mid_range i
  have ht' : (-30 : ℝ) ≤ (folds[k.val]! : ℝ) ∧ (folds[k.val]! : ℝ) ≤ 30 := by exact_mod_cast ht
  have hm : (65500 : ℝ) ≤ (mid i : ℝ) := by exact_mod_cast hmid.1
  have hf : ((foldEnds k).1 < layers[i.val]! ∧ layers[i.val]! < (foldEnds k).2) →
      (foldPage k = thirdSide i ∨
       (foldPage k = foldPage i ∧ folds[k.val]! + 1 ≤ folds[i.val]!) ∨
       (foldPage k = foldPage (next i) ∧ folds[k.val]! + 1 ≤ folds[next i]!)) :=
    finite12' (P := fun i k => ((foldEnds k).1 < layers[i]! ∧ layers[i]! < (foldEnds k).2) →
      (foldPage k = thirdSide i ∨
       (foldPage k = foldPage i ∧ folds[k]! + 1 ≤ folds[i]!) ∨
       (foldPage k = foldPage (next i) ∧ folds[k]! + 1 ≤ folds[next i]!))) (by decide) i k
  have larger : (folds[k.val]! : ℝ) + 1 ≤ inw (foldPage k) p := by
    rcases hf hi with hs|⟨hs,hh⟩|⟨hs,hh⟩
    · rw [hs]
      linarith [(abs_le.mp hp.2.2).1, ht'.2]
    · rw [hs]
      have hh' : (folds[k.val]! : ℝ) + 1 ≤ (folds[i.val]! : ℝ) := by exact_mod_cast hh
      linarith [hp.1]
    · rw [hs]
      have hh' : (folds[k.val]! : ℝ) + 1 ≤ (folds[next i]! : ℝ) := by exact_mod_cast hh
      linarith [hp.2.1]
  have hn := bump_nonneg k p
  by_contra! he
  have hb := (bump_pos_iff k p).mp (lt_of_le_of_ne hn (Ne.symm he))
  have htop := le_abs_self (inw (foldPage k) p - (folds[k.val]! : ℝ))
  linarith

theorem active_is_unique (r i j : Fin 12) (p : Pt) (hp : patchBounds r p)
    (hi : 0 < bump i p) (hj : 0 < bump j p) : i = j := by
  classical
  by_contra h
  have ha := abs_lt.mp ((bump_pos_iff i p).mp hi)
  have hb := abs_lt.mp ((bump_pos_iff j p).mp hj)
  have hr := abs_le.mp hp.2.2
  have hr' : (65500 : ℝ) ≤ (mid r : ℝ) ∧ (mid r : ℝ) ≤ 65570 := by
    exact_mod_cast mid_range r
  have hi' : (-30 : ℝ) ≤ (folds[i.val]! : ℝ) ∧ (folds[i.val]! : ℝ) ≤ 30 := by
    exact_mod_cast fold_range i
  have hj' : (-30 : ℝ) ≤ (folds[j.val]! : ℝ) ∧ (folds[j.val]! : ℝ) ≤ 30 := by
    exact_mod_cast fold_range j
  have hiU : inw (foldPage i) p < 31 := by linarith
  have hjU : inw (foldPage j) p < 31 := by linarith
  have hrL : 31 < inw (thirdSide r) p := by linarith
  have hrU : inw (thirdSide r) p < 127011 := by linarith
  by_cases hh : foldPage i = foldPage j
  · have hz : i.val ≠ j.val := fun eq => h (Fin.ext eq)
    have hd : folds[i.val]! + 1 ≤ folds[j.val]! ∨ folds[j.val]! + 1 ≤ folds[i.val]! := by
      apply (finite12' (P := fun a b =>
        a ≠ b ∧ foldPage a = foldPage b →
        folds[a]! + 1 ≤ folds[b]! ∨ folds[b]! + 1 ≤ folds[a]!) (by decide) i j)
      exact ⟨hz,hh⟩
    rw [hh] at ha
    rcases hd with hd|hd
    · have hx : (folds[i.val]! : ℝ)+1 ≤ (folds[j.val]! : ℝ) := by exact_mod_cast hd
      linarith
    · have hx : (folds[j.val]! : ℝ)+1 ≤ (folds[i.val]! : ℝ) := by exact_mod_cast hd
      linarith
  · have ni : foldPage i ≠ thirdSide r := by intro he; rw [he] at hiU; linarith
    have nj : foldPage j ≠ thirdSide r := by intro he; rw [he] at hjU; linarith
    have hcolors : inw (foldPage i) p + inw (foldPage j) p + inw (thirdSide r) p = 131072 := by
      have hai := (sides3 i).1
      have hbj := (sides3 j).1
      have hcr := (sides3 r).2.2.1
      generalize foldPage (↑i : ℕ) = ai at *
      generalize foldPage (↑j : ℕ) = bj at *
      generalize thirdSide (↑r : ℕ) = cr at *
      interval_cases ai <;> interval_cases bj <;> interval_cases cr <;>
        first | contradiction | (simp [inw] <;> ring)
    linarith

def loEnd (k : Nat) : ℝ := (foldEnds k).1
def hiEnd (k : Nat) : ℝ := (foldEnds k).2

def stackHeight (i : Fin 12) (p : Pt) : ℝ :=
  patchOrder i + ∑ k : Fin 12,
    if patchOrder i = loEnd k ∨ patchOrder i = hiEnd k
    then ((loEnd k + hiEnd k)/2 - patchOrder i) * bump k p else 0

def foldedAt (a b t r : ℝ) : ℝ :=
  if r = a ∨ r = b then r + ((a + b)/2-r)*t else r

lemma stackHeight_at_active (i k : Fin 12) (p : Pt) (hp : patchBounds i p)
    (hk : 0 < bump k p) :
    stackHeight i p = foldedAt (loEnd k) (hiEnd k) (bump k p) (patchOrder i) := by
  unfold stackHeight
  rw [Finset.sum_eq_single k]
  · unfold foldedAt
    split_ifs <;> ring
  · intro j _ hj
    have hz : bump j p = 0 := by
      have hn := bump_nonneg j p
      by_contra h
      exact hj (active_is_unique i j k p hp (lt_of_le_of_ne hn (Ne.symm h)) hk)
    simp [hz]
  · simp

lemma stackHeight_no_active (i : Fin 12) (p : Pt) (h : ∀ k : Fin 12, ¬ 0 < bump k p) :
    stackHeight i p = patchOrder i := by
  have hz (k : Fin 12) : bump k p = 0 := le_antisymm (le_of_not_gt (h k)) (bump_nonneg k p)
  simp [stackHeight,hz]

lemma collapse_only_at_seam {a b t r s : ℝ} (hab : a < b)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) (hrs : r < s)
    (hr : ¬ (a < r ∧ r < b)) (hs : ¬ (a < s ∧ s < b)) :
    foldedAt a b t r < foldedAt a b t s ∨ (r = a ∧ s = b ∧ t = 1) := by
  unfold foldedAt
  split_ifs with hR hS hS
  · rcases hR with hR|hR <;> rcases hS with hS|hS <;> subst_vars
    · linarith
    · by_cases ht : t = 1
      · exact Or.inr ⟨rfl,rfl,ht⟩
      · left
        have hpos : 0 < (s-r)*(1-t) := mul_pos (by linarith) (by exact sub_pos.mpr (lt_of_le_of_ne h1 ht))
        nlinarith
    · linarith
    · linarith
  · left
    have hb : b < s := by
      rcases hR with hR|hR
      · by_contra! nh
        exact hs ⟨by linarith,lt_of_le_of_ne nh (fun h => hS (Or.inr h))⟩
      · linarith
    have u : r + ((a+b)/2-r)*t ≤ b := by
      rcases hR with hR|hR <;> subst r
      · have hpos := mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr h1)
        nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) h0]
      · nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) h0]
    linarith
  · left
    have ha : r < a := by
      rcases hS with hS|hS
      · linarith
      · by_contra! nh
        exact hr ⟨lt_of_le_of_ne nh (fun h => hR (Or.inl h.symm)),by linarith⟩
    have l : a ≤ s + ((a+b)/2-s)*t := by
      rcases hS with hS|hS <;> subst s
      · nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) h0]
      · nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr h1)]
    linarith
  · exact Or.inl hrs

lemma fold_ends_lt (k : Fin 12) : loEnd k < hiEnd k := by
  unfold loEnd hiEnd
  exact_mod_cast (finite12 (P := fun i => (foldEnds i).1 < (foldEnds i).2) (by decide) k)

theorem stack_order (i j : Fin 12) (p : Pt)
    (hi : patchBounds i p) (hj : patchBounds j p) (hOrd : patchOrder i < patchOrder j) :
    stackHeight i p < stackHeight j p ∨
      ∃ k : Fin 12, patchOrder i = loEnd k ∧ patchOrder j = hiEnd k ∧
        inw (foldPage k) p = (folds[k.val]! : ℝ) := by
  by_cases hActive : ∃ k : Fin 12, 0 < bump k p
  · obtain ⟨k,hk⟩ := hActive
    rw [stackHeight_at_active i k p hi hk, stackHeight_at_active j k p hj hk]
    have hInner (f : Fin 12) (hf : patchBounds f p) : ¬ (loEnd k < patchOrder f ∧ patchOrder f < hiEnd k) := by
      intro h
      have hh : (foldEnds k).1 < layers[f.val]! ∧ layers[f.val]! < (foldEnds k).2 := by
        unfold loEnd hiEnd patchOrder at h
        exact_mod_cast h
      linarith [excluded_sheet f k hh p hf]
    rcases collapse_only_at_seam (fold_ends_lt k) (bump_nonneg k p) (bump_le_one k p)
      hOrd (hInner i hi) (hInner j hj) with h|⟨ha,hb,hc⟩
    · exact Or.inl h
    · exact Or.inr ⟨k,ha,hb,(bump_eq_one k p).mp hc⟩
  · rw [stackHeight_no_active i p (not_exists.mp hActive),
        stackHeight_no_active j p (not_exists.mp hActive)]
    exact Or.inl hOrd

def next12 (i : Fin 12) : Fin 12 := ⟨next i, Nat.mod_lt _ (by decide)⟩
def prev12 (i : Fin 12) : Fin 12 := ⟨prev i, Nat.mod_lt _ (by decide)⟩

theorem next12_prev (i : Fin 12) : next12 (prev12 i) = i := by
  fin_cases i <;> decide

theorem rank_inj : Function.Injective (fun i : Fin 12 => patchOrder i) := by
  intro i j h
  have h' : layers[i.val]! = layers[j.val]! := by
    change (layers[i.val]! : ℝ) = (layers[j.val]! : ℝ) at h
    exact_mod_cast h
  apply Fin.ext
  exact finite12' (P := fun i j => layers[i]! = layers[j]! → i = j) (by decide) i j h'

theorem ends_rank (k : Fin 12) :
    (patchOrder k = loEnd k ∧ patchOrder (prev12 k) = hiEnd k) ∨
    (patchOrder (prev12 k) = loEnd k ∧ patchOrder k = hiEnd k) := by
  fin_cases k <;> norm_num [patchOrder, loEnd, hiEnd, layers, foldEnds, prev12, prev]

theorem start_fold_characterization (i : Fin 12) (p : Pt) :
    inw (foldPage i) (sheetMap i p) = (folds[i.val]! : ℝ) ↔ p.1 = crease i p.2 := by
  rcases p with ⟨u,v⟩
  fin_cases i <;>
    norm_num [inw,foldPage,folds,sheetMap,axisDir,edgeDir,transverse,turn,
      vertices,rPt,addP,smulP,crease,along,edgeLen,next,List.range_succ] <;>
    constructor <;> intro hh <;> linarith

theorem end_fold_characterization (i : Fin 12) (p : Pt) :
    inw (foldPage (next12 i)) (sheetMap i p) = (folds[(next12 i).val]! : ℝ) ↔
      p.1 = crease ((i : ℕ)+1) p.2 := by
  rcases p with ⟨u,v⟩
  fin_cases i <;>
    norm_num [inw,foldPage,folds,sheetMap,axisDir,edgeDir,transverse,turn,
      vertices,rPt,addP,smulP,crease,along,edgeLen,next,next12,List.range_succ] <;>
    constructor <;> intro hh <;> linarith

theorem continuous_stackHeight (i : Fin 12) : Continuous (stackHeight i) := by
  unfold stackHeight
  apply Continuous.const_add
  apply continuous_finsetSum
  intro k _
  split_ifs
  · unfold bump inw
    split_ifs <;> fun_prop
  · exact continuous_const

theorem continuous_sheetMap (i : Fin 12) : Continuous (sheetMap i) := by
  unfold sheetMap addP smulP
  fun_prop

theorem crease_lift_eq (i : Fin 12) (v : ℝ) (hw : |v| ≤ 61440) :
    stackHeight i (sheetMap i (crease ((i : ℕ)+1) v,v)) =
      stackHeight (next12 i) (sheetMap i (crease ((i : ℕ)+1) v,v)) := by
  let p : Pt := (crease ((i : ℕ)+1) v,v)
  let q := sheetMap i p
  have hq := projected_patch i p ⟨hw,(band_partition_ordered i v hw).le,le_rfl⟩
  have hq' : patchBounds (next12 i) q := by
    have h := projected_patch (next12 i) (crease (next12 i) v,v)
      ⟨hw,le_rfl,(band_partition_ordered (next12 i) v hw).le⟩
    have he : sheetMap (next12 i) (crease (next12 i) v,v) = q := by
      change sheetMap (next12 i) (crease (next12 i) v,v) = sheetMap i (crease ((i : ℕ)+1) v,v)
      by_cases hlast : i.val = 11
      · have hi : i = (11 : Fin 12) := Fin.ext hlast
        subst i
        exact (final_crease_agrees v).symm
      · have hi : i.val < 11 := by omega
        let j : Fin 11 := ⟨i.val,hi⟩
        have hn : (next12 i).val = i.val+1 := Nat.mod_eq_of_lt (by omega)
        change sheetMap (next12 i).val (crease (next12 i).val v,v) =
          sheetMap i (crease ((i : ℕ)+1) v,v)
        rw [hn]
        exact (end_crease_agrees j v).symm
    rw [he] at h
    exact h
  have hb := (bump_eq_one (next12 i) q).mpr ((end_fold_characterization i p).mpr rfl)
  have hb' : 0 < bump (next12 i) q := by linarith
  change stackHeight i q = stackHeight (next12 i) q
  rw [stackHeight_at_active i (next12 i) q hq hb',
      stackHeight_at_active (next12 i) (next12 i) q hq' hb',hb]
  have he : prev12 (next12 i) = i := by fin_cases i <;> decide
  rcases ends_rank (next12 i) with ⟨h1,h2⟩|⟨h1,h2⟩ <;>
    simp only [he] at h1 h2 <;> simp [foldedAt,h1,h2]

theorem layer_equation_at_swap (i : Fin 12) (a b : Pt) (he : sheetMap i a = sheetMap i b) :
    a = b := by
  have hn := strip_isometry i a b
  rw [he] at hn
  have hz : (a.1-b.1)^2 + (3/4 : ℝ)*(a.2-b.2)^2 = 0 := by
    simpa [areaNorm,subP,sqStripNorm] using hn.symm
  apply Prod.ext <;> nlinarith [sq_nonneg (a.1-b.1),sq_nonneg (a.2-b.2)]

theorem distinct_plate_elevation (i j : Fin 12) (a b : Pt)
    (ha : inStripPatch i a) (hb : inStripPatch j b)
    (hPlane : sheetMap i a = sheetMap j b)
    (hLift : stackHeight i (sheetMap i a) = stackHeight j (sheetMap j b))
    (hOrd : patchOrder i < patchOrder j) :
    (next12 i = j ∧ a.1 = crease ((i : ℕ)+1) a.2 ∧ b.1 = crease j b.2) ∨
    (next12 j = i ∧ b.1 = crease ((j : ℕ)+1) b.2 ∧ a.1 = crease i a.2) := by
  have hh := projected_patch i a ha
  have hh' := projected_patch j b hb
  rw [← hPlane] at hh' hLift
  rcases stack_order i j (sheetMap i a) hh hh' hOrd with hc | ⟨k,hl,hu,hk⟩
  · linarith
  · rcases ends_rank k with ⟨h0,h1⟩|⟨h0,h1⟩
    · have e0 : i = k := rank_inj (hl.trans h0.symm)
      have e1 : j = prev12 k := rank_inj (hu.trans h1.symm)
      subst i
      subst j
      have en := next12_prev k
      refine Or.inr ⟨en, (end_fold_characterization _ _).mp ?_,
        (start_fold_characterization _ _).mp hk⟩
      rwa [en, ← hPlane]
    · have e0 : i = prev12 k := rank_inj (hl.trans h0.symm)
      have e1 : j = k := rank_inj (hu.trans h1.symm)
      subst i
      subst j
      have en := next12_prev k
      refine Or.inl ⟨en, (end_fold_characterization _ _).mp ?_,
        (start_fold_characterization _ _).mp ?_⟩
      · rwa [en]
      · rwa [← hPlane]

theorem same_seam_parameter (i : Fin 12) (a b : Pt)
    (ha : a.1 = crease ((i : ℕ)+1) a.2) (hb : b.1 = crease (next12 i) b.2)
    (hPlane : sheetMap i a = sheetMap (next12 i) b) : a.2 = b.2 := by
  have ea : sheetMap i a = sheetMap (next12 i) (crease (next12 i) a.2,a.2) := by
    have h : a = (crease ((i : ℕ)+1) a.2,a.2) := Prod.ext ha rfl
    rw [h]
    by_cases hlast : i.val = 11
    · have hi : i = (11 : Fin 12) := Fin.ext hlast
      subst i
      exact final_crease_agrees _
    · have hi : i.val < 11 := by omega
      let j : Fin 11 := ⟨i.val,hi⟩
      have hn : (next12 i).val = i.val+1 := Nat.mod_eq_of_lt (by omega)
      change sheetMap i (crease ((i : ℕ)+1) a.2,a.2) =
        sheetMap (next12 i).val (crease (next12 i).val a.2,a.2)
      rw [hn]
      exact end_crease_agrees j _
  have e := layer_equation_at_swap (next12 i) (crease (next12 i) a.2,a.2) b
    (ea.symm.trans hPlane)
  simpa using congrArg (fun p : Pt => p.2) e

end

noncomputable section



def witnessStrip : ClosedStrip where
  foldsCount := 12
  two_folds := by decide
  halfWidth := 61440
  halfWidth_pos := by norm_num
  length := 786228
  length_pos := by norm_num
  reversed := false
  cut := crease
  first_cut := by norm_num [crease,along,turn]
  last_cut := by norm_num [crease,along,turn,total_length_data]
  straight := by intro i v _; simp [crease]; ring
  ordered := by intro i v hi hv; exact band_partition_ordered ⟨i,hi⟩ v hv
  closing := by intro v; norm_num [crease,along,turn,total_length_data]

lemma seam_projection (i : Fin 12) (v : ℝ) :
    sheetMap i (crease ((i : ℕ)+1) v,v) =
      sheetMap (next12 i) (crease (next12 i) v,v) := by
  by_cases hlast : i.val = 11
  · have hi : i = (11 : Fin 12) := Fin.ext hlast
    subst i
    exact final_crease_agrees v
  · have hi : i.val < 11 := by omega
    let j : Fin 11 := ⟨i.val,hi⟩
    have hn : (next12 i).val = i.val+1 := Nat.mod_eq_of_lt (by omega)
    change sheetMap i (crease ((i : ℕ)+1) v,v) =
      sheetMap (next12 i).val (crease (next12 i).val v,v)
    rw [hn]
    exact end_crease_agrees j v

lemma witness_seam_iff (i j : Fin 12) (p q : Pt) :
    witnessStrip.seam i j p q ↔
      next12 i = j ∧ p.1 = crease ((i : ℕ)+1) p.2 ∧ q.2 = p.2 ∧
      q.1 = crease j q.2 := by
  simp [ClosedStrip.seam, ClosedStrip.rightParameter, ClosedStrip.nextPlate, witnessStrip, next12, next]

theorem same_plate_or_seam (i j : Fin 12) (p q : Pt)
    (hp : inStripPatch i p) (hq : inStripPatch j q)
    (he : sheetMap i p = sheetMap j q)
    (hh : stackHeight i (sheetMap i p) = stackHeight j (sheetMap j q)) :
    (i = j ∧ p = q) ∨ witnessStrip.seam i j p q ∨ witnessStrip.seam j i q p := by
  have ordered_version (i j : Fin 12) (p q : Pt)
      (hp : inStripPatch i p) (hq : inStripPatch j q)
      (he : sheetMap i p = sheetMap j q)
      (hh : stackHeight i (sheetMap i p) = stackHeight j (sheetMap j q))
      (hord : patchOrder i < patchOrder j) :
      witnessStrip.seam i j p q ∨ witnessStrip.seam j i q p := by
    rcases distinct_plate_elevation i j p q hp hq he hh hord with ⟨hN,hL,hR⟩|⟨hN,hL,hR⟩
    · subst j
      exact Or.inl ((witness_seam_iff i (next12 i) p q).mpr
        ⟨rfl,hL,(same_seam_parameter i p q hL hR he).symm,hR⟩)
    · subst i
      exact Or.inr ((witness_seam_iff j (next12 j) q p).mpr
        ⟨rfl,hL,(same_seam_parameter j q p hL hR he.symm).symm,hR⟩)
  rcases lt_trichotomy (patchOrder i) (patchOrder j) with h|h|h
  · exact Or.inr (ordered_version i j p q hp hq he hh h)
  · have eq := rank_inj h
    subst j
    exact Or.inl ⟨rfl,layer_equation_at_swap i p q he⟩
  · exact Or.inr ((ordered_version j i q p hq hp he.symm hh.symm h).symm)

theorem witness_reverses_at_fold (i : Fin 12) :
    orientationOf (sheetMap i) = -orientationOf (sheetMap (next12 i)) := by
  fin_cases i <;>
    norm_num [orientationOf,sheetMap,axisDir,edgeDir,transverse,turn,rPt,addP,subP,smulP,
      vertices,next12,next]

def witnessRibbon : FoldedRibbon witnessStrip where
  flat i := sheetMap i
  height i p := stackHeight i (sheetMap i p)
  flat_isometry := fun i => strip_isometry i
  reverses_at_fold := by
    intro i
    change orientationOf (sheetMap i) =
      (if i.val+1 = 12 ∧ false = true then (1 : ℝ) else -1) *
        orientationOf (sheetMap (next12 i))
    simpa using witness_reverses_at_fold i
  continuous_height := fun i => (continuous_stackHeight i).comp (continuous_sheetMap i)
  glue := by
    intro i j p q hw h
    rcases (witness_seam_iff i j p q).mp h with ⟨hn,hp,hq,hq'⟩
    subst j
    have ep : p = (crease ((i : ℕ)+1) p.2,p.2) := Prod.ext hp rfl
    have eq : q = (crease (next12 i) p.2,p.2) := by
      apply Prod.ext
      · simpa [hq] using hq'
      · exact hq
    rw [ep,eq]
    have hPlane := seam_projection i p.2
    constructor
    · exact hPlane
    · rw [←hPlane]
      exact crease_lift_eq i p.2 hw
  no_extra_identification := same_plate_or_seam

theorem witness_length_lt : witnessRibbon.ribbonlength < 8 := strict_ratio



theorem ambient_refl (a : Set SpacePoint) : AmbientIsotopic a a := by
  refine ⟨fun _ => Homeomorph.refl _,rfl,?_,?_,?_⟩
  · exact continuous_snd.continuousOn
  · exact continuous_snd.continuousOn
  · simp



def alongEdge (i : ℕ) (t : ℝ) : ℝ := along i + (edgeLen i : ℝ) * t

lemma crease_zero_at (i : ℕ) : crease i 0 = along i := by simp [crease]

lemma along_succ (i : Fin 12) : (along ((i : ℕ)+1) : ℝ) = along i + edgeLen i := by
  norm_cast
  simp [along,List.range_succ]

lemma positive_edge (i : Fin 12) : (0 : ℝ) < (edgeLen i : ℝ) := by
  exact_mod_cast finite12 (P := fun i => 0 < edgeLen i) (by decide) i

lemma alongEdge_patch (i : Fin 12) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    inStripPatch i (alongEdge i t,0) := by
  have hlen := positive_edge i
  refine ⟨by norm_num,?_,?_⟩
  · simpa [alongEdge,crease_zero_at] using mul_nonneg hlen.le h0
  · simp only [crease_zero_at,along_succ,alongEdge]
    nlinarith [mul_nonneg hlen.le (sub_nonneg.mpr h1)]

lemma alongEdge_interior (i : Fin 12) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    crease i 0 < alongEdge i t ∧ alongEdge i t < crease ((i : ℕ)+1) 0 := by
  have hlen := positive_edge i
  simp only [crease_zero_at,along_succ,alongEdge]
  constructor
  · linarith [mul_pos hlen h0]
  · nlinarith [mul_pos hlen (sub_pos.mpr h1)]

lemma planar_witness (i : Fin 12) (t : ℝ) :
    sheetMap i (alongEdge i t,0) = planarAt perturbedPolygon i t := by
  fin_cases i <;>
    norm_num [sheetMap,alongEdge,planarAt,rPt,addP,smulP,axisDir,edgeDir,edgeLen,next,
      perturbedPolygon,PolygonProjection.edgeStart,PolygonProjection.edgeEnd,
      PolygonProjection.tangent,PolygonProjection.next,PolygonProjection.edgeCount,
      isub, vertices] <;> ring

lemma strict_elevation_interior (i j : Fin 12) {t u : ℝ}
    (ht : 0 < t ∧ t < 1) (hu : 0 < u ∧ u < 1)
    (hxy : planarAt perturbedPolygon i t = planarAt perturbedPolygon j u)
    (hord : patchOrder i < patchOrder j) :
    stackHeight i (planarAt perturbedPolygon i t) <
      stackHeight j (planarAt perturbedPolygon j u) := by
  have hp := projected_patch i (alongEdge i t,0) (alongEdge_patch i ht.1.le ht.2.le)
  have hq := projected_patch j (alongEdge j u,0) (alongEdge_patch j hu.1.le hu.2.le)
  rw [planar_witness] at hp hq
  rw [←hxy] at hq ⊢
  rcases stack_order i j _ hp hq hord with h | ⟨k,hL,hR,hk⟩
  · exact h
  · exfalso
    rcases ends_rank k with ⟨ha,hb⟩|⟨ha,hb⟩
    · have h : i = k := rank_inj (hL.trans ha.symm)
      subst k
      rw [←planar_witness] at hk
      exact (alongEdge_interior i ht.1 ht.2).1.ne
        ((start_fold_characterization i _).mp hk).symm
    · have h : j = k := rank_inj (hR.trans hb.symm)
      subst k
      rw [hxy,←planar_witness] at hk
      exact (alongEdge_interior j hu.1 hu.2).1.ne
        ((start_fold_characterization j _).mp hk).symm

def witnessZ (i : ℕ) (t : ℝ) : ℝ :=
  if h : i < 12 then stackHeight ⟨i,h⟩ (planarAt perturbedPolygon i t) else 0

lemma witnessZ_at (i : Fin 12) (t : ℝ) :
    witnessZ i t = stackHeight i (planarAt perturbedPolygon i t) := by
  simp [witnessZ,i.isLt]

lemma witness_welded (i : Fin 12) : witnessZ i 1 = witnessZ (next12 i) 0 := by
  rw [witnessZ_at,witnessZ_at,←planar_witness,←planar_witness]
  have he : alongEdge i 1 = crease ((i : ℕ)+1) 0 := by
    simp [alongEdge,crease_zero_at,along_succ]
  have e0 : alongEdge (next12 i) 0 = crease (next12 i) 0 := by simp [alongEdge,crease_zero_at]
  rw [he,e0,←seam_projection i]
  exact crease_lift_eq i 0 (by norm_num)

lemma crossing_over_labels (c : Crossing) (hc : c ∈ crossingList) :
    c.leftOver = decide (layers[c.right]! < layers[c.left]!) := by
  have h : crossingList.all (fun c =>
    decide (c.leftOver = decide (layers[c.right]! < layers[c.left]!))) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp h) c hc)

def witnessDiagram : HeightedPolygon where
  diagram := perturbedRegularPolygon
  z := witnessZ
  continuous_z := by
    intro i
    by_cases hi : i < 12
    · have h (t : ℝ) : witnessZ i t = stackHeight ⟨i,hi⟩ (planarAt perturbedPolygon i t) := by
        simp [witnessZ,hi]
      have he : witnessZ i = fun t => stackHeight ⟨i,hi⟩ (planarAt perturbedPolygon i t) := funext h
      rw [he]
      exact (continuous_stackHeight ⟨i,hi⟩).comp (by unfold planarAt addP smulP; fun_prop)
    · have he : witnessZ i = fun _ => 0 := by funext t; simp [witnessZ,hi]
      rw [he]
      exact continuous_const
  welded := by
    intro i hi
    exact witness_welded ⟨i,hi⟩
  crossing_heights := by
    intro c hc
    change c ∈ perturbedPolygon.crossings at hc
    rw [polygon_crossings_agree] at hc
    obtain ⟨hij,hj⟩ := crossing_indices c hc
    let i : Fin 12 := ⟨c.left,lt_trans hij hj⟩
    let j : Fin 12 := ⟨c.right,hj⟩
    obtain ⟨hT,hU⟩ := crossing_parameters_proper c hc
    have hxy : planarAt perturbedPolygon i (tReal c.leftParam) =
        planarAt perturbedPolygon j (tReal c.rightParam) :=
      crossing_real_points_coincide c hc
    have hor := crossing_over_labels c hc
    have rneq : patchOrder i ≠ patchOrder j := fun h =>
      (ne_of_lt hij) (congrArg Fin.val (rank_inj h))
    change (if c.leftOver then witnessZ j (tReal c.rightParam) < witnessZ i (tReal c.leftParam)
      else witnessZ i (tReal c.leftParam) < witnessZ j (tReal c.rightParam))
    rw [witnessZ_at,witnessZ_at]
    by_cases h : layers[c.right]! < layers[c.left]!
    · have hh : patchOrder j < patchOrder i := by
        change (layers[c.right]! : ℝ) < (layers[c.left]! : ℝ)
        exact_mod_cast h
      rw [hor,decide_eq_true h]
      exact strict_elevation_interior j i (proper_time hU) (proper_time hT) hxy.symm hh
    · have hh : patchOrder i < patchOrder j := by
        have hu : patchOrder j ≤ patchOrder i → False := by
          intro hle
          have hx : patchOrder j < patchOrder i := lt_of_le_of_ne hle rneq.symm
          apply h
          change (layers[c.right]! : ℝ) < (layers[c.left]! : ℝ) at hx
          exact_mod_cast hx
        exact lt_of_not_ge hu
      rw [hor,decide_eq_false h]
      exact strict_elevation_interior i j (proper_time hT) (proper_time hU) hxy hh

theorem witness_core_eq : witnessRibbon.core = witnessDiagram.core := by
  ext q
  constructor
  · rintro ⟨i,u,hU,rfl⟩
    change Fin 12 at i
    let a : ℝ := along i
    let b : ℝ := edgeLen i
    let t : ℝ := (u-a)/b
    have hb : 0 < b := positive_edge i
    have hU₀ : a ≤ u := by simpa [ClosedStrip.hasPoint,witnessStrip,crease_zero_at] using hU.2.1
    have hU₁ : u ≤ a+b := by
      have h := hU.2.2
      change u ≤ crease ((i : ℕ)+1) 0 at h
      rw [crease_zero_at,along_succ i] at h
      exact h
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hU₀) hb.le
    have ht1 : t ≤ 1 := (div_le_one hb).mpr (by linarith)
    have he : alongEdge i t = u := by
      unfold alongEdge
      change a + b * ((u-a)/b) = u
      field_simp [hb.ne']
      ring
    refine ⟨i,t,i.isLt,ht0,ht1,?_⟩
    change (sheetMap i (u,0),stackHeight i (sheetMap i (u,0))) =
      (planarAt perturbedPolygon i t,witnessZ i t)
    rw [witnessZ_at,←planar_witness,he]
  · rintro ⟨i,t,hi,h0,h1,rfl⟩
    let j : Fin 12 := ⟨i,hi⟩
    refine ⟨j,alongEdge j t,alongEdge_patch j h0 h1,?_⟩
    change (planarAt perturbedPolygon j t,witnessZ j t) =
      (sheetMap j (alongEdge j t,0),stackHeight j (sheetMap j (alongEdge j t,0)))
    rw [planar_witness,witnessZ_at]

theorem witness_figureEight : FigureEight witnessRibbon.core := by
  refine ⟨witnessDiagram,?_,?_⟩
  · rw [witness_core_eq]
    exact ambient_refl _
  · change GaussEquiv (gaussOf perturbedRegularPolygon) standardBraidCode
    rw [gaussOf_perturbed]
    exact gauss_equiv_standard_braid

theorem not_conjecture : ¬ Conjecture := by
  intro h
  have hlo : BddBelow figureEightLengths := by
    refine ⟨0,?_⟩
    rintro x ⟨S,R,_,rfl⟩
    exact div_nonneg S.length_pos.le
      (mul_nonneg (Real.sqrt_nonneg 3) S.halfWidth_pos.le)
  have hw : witnessRibbon.ribbonlength ∈ figureEightLengths :=
    ⟨witnessStrip,witnessRibbon,witness_figureEight,rfl⟩
  have hs := csInf_le hlo hw
  change sInf figureEightLengths = 8 at h
  rw [h] at hs
  exact (not_le_of_gt witness_length_lt) hs

end

end OMA.S_arxiv_2510_16190

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2510_16190.main) :=
  OMA.S_arxiv_2510_16190.not_conjecture
