import Mathlib

/-!
Chen, Denne, Patterson, and Patterson, Conjecture 12
([Ribbonlength upper bounds for small crossing knots and links](https://arxiv.org/abs/2510.16190)).

The conjecture identifies the infimal ratio of length to width of a folded
ribbon figure-eight knot as 8. The strip cuts and planar isometries encode
the polygonal ribbon of Section 1. Continuous compatible height information
specifies the crossings of the folded ribbon. The figure-eight knot is
represented by the closure of the braid with generators 1, -2, 1, -2.
-/

namespace OMA.S_arxiv_2510_16190

abbrev IPt := ℤ × ℤ

def isub (a b : IPt) : IPt := (a.1 - b.1, a.2 - b.2)
def det2 (a b : IPt) : ℤ := a.1 * b.2 - a.2 * b.1

structure Param where
  num : ℤ
  den : ℤ
  deriving DecidableEq, Repr

def param (num den : ℤ) : Param := if 0 < den then ⟨num, den⟩ else ⟨-num, -den⟩
def proper (t : Param) : Prop := 0 < t.num ∧ t.num < t.den
def closed (t : Param) : Prop := 0 ≤ t.num ∧ t.num ≤ t.den
instance (t : Param) : Decidable (proper t) := inferInstanceAs (Decidable (_ ∧ _))
instance (t : Param) : Decidable (closed t) := inferInstanceAs (Decidable (_ ∧ _))

structure Crossing where
  left : ℕ
  right : ℕ
  leftParam : Param
  rightParam : Param
  leftOver : Bool
  positive : Bool
  deriving DecidableEq, Repr

def distinctPoints (p q : IPt × ℤ) : Bool :=
  decide (p.1.1 * q.2 ≠ q.1.1 * p.2 ∨ p.1.2 * q.2 ≠ q.1.2 * p.2)

abbrev Visit := ℕ × Bool × Bool

def insertVisit (v : Param × Visit) : List (Param × Visit) → List (Param × Visit)
  | [] => [v]
  | w :: rest =>
    if v.1.num * w.1.den ≤ w.1.num * v.1.den then v :: w :: rest
    else w :: insertVisit v rest

def sortVisits : List (Param × Visit) → List (Param × Visit)
  | [] => []
  | v :: rest => insertVisit v (sortVisits rest)

def standardBraidCode : List Visit :=
  [(1,true,true), (2,false,false), (4,true,false), (1,false,true),
   (3,true,true), (4,false,false), (2,true,false), (3,false,true)]

/-- A cyclic polygonal projection with over labels for each ordered pair of
nonadjacent edges. A valid projection has only transverse double crossings. -/
structure PolygonProjection where
  points : List IPt
  leftOver : ℕ → ℕ → Bool

namespace PolygonProjection

def edgeCount (P : PolygonProjection) : ℕ := P.points.length

def next (P : PolygonProjection) (i : ℕ) : ℕ := (i + 1) % P.edgeCount

def edgeStart (P : PolygonProjection) (i : ℕ) : IPt := P.points[i]!

def edgeEnd (P : PolygonProjection) (i : ℕ) : IPt := P.edgeStart (P.next i)

def tangent (P : PolygonProjection) (i : ℕ) : IPt := isub (P.edgeEnd i) (P.edgeStart i)

def pairIds (P : PolygonProjection) : List (ℕ × ℕ) :=
  (List.range P.edgeCount).flatMap (fun i =>
    (List.range P.edgeCount).filterMap (fun j =>
      if i + 1 < j ∧ ¬ (i = 0 ∧ j + 1 = P.edgeCount) then some (i,j) else none))

def crossing (P : PolygonProjection) (i j : ℕ) : Option Crossing :=
  let u := P.tangent i
  let v := P.tangent j
  let d := isub (P.edgeStart j) (P.edgeStart i)
  let k := det2 u v
  if k = 0 then none else
    let s := param (det2 d v) k
    let t := param (det2 d u) k
    if proper s ∧ proper t then
      let o := P.leftOver i j
      some ⟨i, j, s, t, o, decide (0 < k) == o⟩
    else none

def crossings (P : PolygonProjection) : List Crossing :=
  P.pairIds.filterMap (fun p => P.crossing p.1 p.2)

def pointAt (P : PolygonProjection) (i : ℕ) (t : Param) : IPt × ℤ :=
  let a := P.edgeStart i
  let u := P.tangent i
  ((t.den*a.1+t.num*u.1, t.den*a.2+t.num*u.2), t.den)

def crossingPoint (P : PolygonProjection) (c : Crossing) : IPt × ℤ :=
  P.pointAt c.left c.leftParam

def disjointIntervals (a b c d : ℤ) : Prop :=
  max a b < min c d ∨ max c d < min a b

instance (a b c d : ℤ) : Decidable (disjointIntervals a b c d) :=
  inferInstanceAs (Decidable (_ ∨ _))

def noSingularPair (P : PolygonProjection) (i j : ℕ) : Bool :=
  let a := P.edgeStart i
  let b := P.edgeEnd i
  let c := P.edgeStart j
  let d := P.edgeEnd j
  let u := P.tangent i
  let v := P.tangent j
  let w := isub c a
  let k := det2 u v
  if k = 0 then
    decide (det2 w u ≠ 0 ∨ disjointIntervals a.1 b.1 c.1 d.1 ∨
      disjointIntervals a.2 b.2 c.2 d.2)
  else
    let s := param (det2 w v) k
    let t := param (det2 w u) k
    decide ((closed s ∧ closed t) → (proper s ∧ proper t))

def cornerRegular (P : PolygonProjection) (i : ℕ) : Bool :=
  let u := P.tangent i
  let v := P.tangent (P.next i)
  decide (u ≠ (0, 0) ∧ (det2 u v ≠ 0 ∨ 0 < u.1*v.1 + u.2*v.2))

def regular (P : PolygonProjection) : Bool :=
  let indexed := (P.crossings.map P.crossingPoint).zipIdx
  decide (3 ≤ P.edgeCount) &&
    (List.range P.edgeCount).all P.cornerRegular &&
    P.pairIds.all (fun (i,j) => P.noSingularPair i j) &&
    indexed.all (fun (p,i) => indexed.all (fun (q,j) =>
      if i < j then distinctPoints p q else true))

def gauss (P : PolygonProjection) : List Visit :=
  (List.range P.edgeCount).flatMap (fun i =>
    let tagged := P.crossings.zipIdx.filterMap (fun (c, k) =>
      if c.left = i then some (c.leftParam, (k, c.leftOver, c.positive))
      else if c.right = i then some (c.rightParam, (k, !c.leftOver, c.positive))
      else none)
    (sortVisits tagged).map Prod.snd)

end PolygonProjection

abbrev RegularPolygon := {P : PolygonProjection // P.regular = true}

def gaussOf (P : RegularPolygon) : List Visit := P.val.gauss

noncomputable def Param.time (t : Param) : ℝ := (t.num : ℝ) / (t.den : ℝ)

/-- A visit index and a flag for the dart pointing forward along the knot. -/
abbrev Dart := ℕ × Bool

def previousVisit (word : List Visit) (i : ℕ) : ℕ :=
  (i + word.length - 1) % word.length

/-- Traverse the underlying edge to its other end and reverse the dart. -/
def otherEnd (word : List Visit) (d : Dart) : Dart :=
  if d.2 then ((d.1 + 1) % word.length, false)
  else (previousVisit word d.1, true)

/-- The mate of a visit is the other encounter with its crossing. -/
def mate (word : List Visit) (i : ℕ) : ℕ :=
  ((List.range word.length).find? fun j =>
    j != i && word[j]!.1 == word[i]!.1).getD i

/-- Rotate counterclockwise to the next dart at the same crossing.
The sign convention is the sign of the determinant of the over- and under-tangents. -/
def counterclockwise (word : List Visit) (d : Dart) : Dart :=
  let visit := word[d.1]!
  (mate word d.1, if visit.2.1 == visit.2.2 then d.2 else !d.2)

/-- Successor when following the boundary of the face on the right. -/
def faceSuccessor (word : List Visit) (d : Dart) : Dart :=
  counterclockwise word (otherEnd word d)

def crossingId (word : List Visit) (d : Dart) : ℕ := word[d.1]!.1
def isOver (word : List Visit) (d : Dart) : Bool := word[d.1]!.2.1
def crossingSign (word : List Visit) (d : Dart) : Bool := word[d.1]!.2.2

def allDarts (word : List Visit) : List Dart :=
  (List.range word.length).flatMap fun i => [(i, false), (i, true)]

def dartIndex (d : Dart) : ℕ := 2*d.1 + d.2.toNat

def faceWalk (word : List Visit) (d : Dart) : ℕ → List Dart
  | 0 => []
  | n + 1 => d :: faceWalk word (faceSuccessor word d) n

/-- Each face is counted at its least dart in the rotation system. -/
def faceCount (word : List Visit) : ℕ :=
  ((allDarts word).filter fun d =>
    (faceWalk word d (2*word.length)).all fun e =>
      decide (dartIndex d ≤ dartIndex e)).length

/-- Valid signed single-component Gauss word whose oriented ribbon graph has
Euler characteristic two. The empty word represents the embedded circle. -/
def SphericalWord (word : List Visit) : Bool :=
  word.isEmpty ||
    ((List.range word.length).all fun i =>
      let visit := word[i]!
      let others := word.filter fun v => v.1 == visit.1
      others.length == 2 && others.contains (visit.1, !visit.2.1, visit.2.2)) &&
    (faceCount word == word.length / 2 + 2)

def Monogon (word : List Visit) (d : Dart) : Prop :=
  SphericalWord word = true ∧ d.1 < word.length ∧ faceSuccessor word d = d

def CancellableBigon (word : List Visit) (d e : Dart) : Prop :=
  SphericalWord word = true ∧ d.1 < word.length ∧ e.1 < word.length ∧
  crossingId word d ≠ crossingId word e ∧
  faceSuccessor word d = e ∧ faceSuccessor word e = d ∧
  isOver word d = isOver word (otherEnd word d) ∧
  crossingSign word d ≠ crossingSign word e

def deleteVisits (word : List Visit) (crossings : List ℕ) : List Visit :=
  word.filter fun v => !crossings.contains v.1

def edgeOverCount (word : List Visit) (d : Dart) : ℕ :=
  (isOver word d).toNat + (isOver word (otherEnd word d)).toNat

/-- A triangular disk whose three strands are totally ordered by crossing height.
The six visit indices are distinct, so the three boundary-edge swaps are disjoint. -/
def SlidingTriangle (word : List Visit) (d e f : Dart) : Prop :=
  SphericalWord word = true ∧
  d.1 < word.length ∧ e.1 < word.length ∧ f.1 < word.length ∧
  [crossingId word d, crossingId word e, crossingId word f].Nodup ∧
  faceSuccessor word d = e ∧ faceSuccessor word e = f ∧ faceSuccessor word f = d ∧
  [d.1, (otherEnd word d).1, e.1, (otherEnd word e).1, f.1, (otherEnd word f).1].Nodup ∧
  [edgeOverCount word d, edgeOverCount word e, edgeOverCount word f].Nodup

def swapEdge (word : List Visit) (d : Dart) : List Visit :=
  let j := (otherEnd word d).1
  (word.set d.1 word[j]!).set j word[d.1]!

def slideTriangle (word : List Visit) (d e f : Dart) : List Visit :=
  swapEdge (swapEdge (swapEdge word d) e) f

/-- Spherical Gauss diagram equivalence generated by the three Reidemeister moves
and by changes of traversal and crossing labels. -/
inductive GaussEquiv : List Visit → List Visit → Prop
  | refl (word) : GaussEquiv word word
  | symm {word result} : GaussEquiv word result → GaussEquiv result word
  | trans {word middle result} :
      GaussEquiv word middle → GaussEquiv middle result → GaussEquiv word result
  | removeI {word} (d : Dart) (h : Monogon word d) :
      GaussEquiv word (deleteVisits word [crossingId word d])
  | removeII {word} (d e : Dart) (h : CancellableBigon word d e) :
      GaussEquiv word (deleteVisits word [crossingId word d, crossingId word e])
  | slideIII {word} (d e f : Dart) (h : SlidingTriangle word d e f) :
      GaussEquiv word (slideTriangle word d e f)
  | rotate (word : List Visit) (i : ℕ) : GaussEquiv word (word.rotate i)
  | reverse (word : List Visit) : GaussEquiv word word.reverse
  | rename (word : List Visit) (f : ℕ → ℕ) (hf : Function.Injective f) :
      GaussEquiv word (word.map fun v => (f v.1, v.2))


noncomputable section

abbrev Pt := ℝ × ℝ

def areaNorm (p : Pt) : ℝ := p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2
def sqStripNorm (p : Pt) : ℝ := p.1 ^ 2 + 3 / 4 * p.2 ^ 2

def addP (a b : Pt) : Pt := (a.1+b.1,a.2+b.2)
def subP (a b : Pt) : Pt := (a.1-b.1,a.2-b.2)
def smulP (r : ℝ) (a : Pt) : Pt := (r*a.1,r*a.2)

def rPt (a : IPt) : Pt := (a.1,a.2)

abbrev SpacePoint := Pt × ℝ

/-- An intrinsically flat strip divided by successive straight creases.
The intrinsic metric is (du^2+rac34dv^2). The plane chart uses
the positive definite metric (dx^2+dx,dy+dy^2). Both are Euclidean. -/
structure ClosedStrip where
  foldsCount : ℕ
  two_folds : 2 ≤ foldsCount
  halfWidth : ℝ
  halfWidth_pos : 0 < halfWidth
  length : ℝ
  length_pos : 0 < length
  reversed : Bool
  cut : ℕ → ℝ → ℝ
  first_cut : cut 0 0 = 0
  last_cut : cut foldsCount 0 = length
  straight : ∀ i v, i ≤ foldsCount → cut i v = cut i 0 + v * (cut i 1-cut i 0)
  ordered : ∀ i v, i < foldsCount → |v| ≤ halfWidth → cut i v < cut (i+1) v
  closing : ∀ v, cut foldsCount v = length + cut 0 (if reversed then -v else v)

def ClosedStrip.nextPlate (S : ClosedStrip) (i : Fin S.foldsCount) : Fin S.foldsCount :=
  ⟨(i.val + 1) % S.foldsCount,Nat.mod_lt _ (by have := S.two_folds; omega)⟩

def ClosedStrip.rightParameter (S : ClosedStrip) (i : Fin S.foldsCount) (v : ℝ) : ℝ :=
  if i.val+1 = S.foldsCount ∧ S.reversed = true then -v else v

def ClosedStrip.hasPoint (S : ClosedStrip) (i : Fin S.foldsCount) (p : Pt) : Prop :=
  |p.2| ≤ S.halfWidth ∧ S.cut i.val p.2 ≤ p.1 ∧ p.1 ≤ S.cut (i.val+1) p.2

def ClosedStrip.seam (S : ClosedStrip) (i j : Fin S.foldsCount) (p q : Pt) : Prop :=
  S.nextPlate i = j ∧ p.1 = S.cut (i.val+1) p.2 ∧
    q.2 = S.rightParameter i p.2 ∧ q.1 = S.cut j.val q.2

def orientationOf (f : Pt → Pt) : ℝ :=
  let du := subP (f (1,0)) (f (0,0))
  let dv := subP (f (0,1)) (f (0,0))
  du.1 * dv.2 - du.2 * dv.1

/-- Each strip piece is mapped isometrically to the plane. Adjacent pieces agree
along the actual creases. The continuous heights encode above/below information
and identify only the pairs of strip points already glued at a crease.
Matching planar Euclidean isometries with opposite orientations differ by
reflection in their common crease line. At a reversed closing seam the
coordinate transition itself reverses orientation. Straight subdivisions
are merged and need no crease. -/
structure FoldedRibbon (S : ClosedStrip) where
  flat : Fin S.foldsCount → Pt → Pt
  height : Fin S.foldsCount → Pt → ℝ
  flat_isometry : ∀ i p q, areaNorm (subP (flat i p) (flat i q)) = sqStripNorm (subP p q)
  reverses_at_fold : ∀ i,
    orientationOf (flat i) =
      (if i.val+1 = S.foldsCount ∧ S.reversed = true then 1 else -1) *
        orientationOf (flat (S.nextPlate i))
  continuous_height : ∀ i, Continuous (height i)
  glue : ∀ i j p q, |p.2| ≤ S.halfWidth → S.seam i j p q →
    flat i p = flat j q ∧ height i p = height j q
  no_extra_identification : ∀ i j p q,
    S.hasPoint i p → S.hasPoint j q → flat i p = flat j q → height i p = height j q →
    (i = j ∧ p = q) ∨ S.seam i j p q ∨ S.seam j i q p

def FoldedRibbon.ribbonlength {S : ClosedStrip} (_ : FoldedRibbon S) : ℝ :=
  S.length / (Real.sqrt 3 * S.halfWidth)

def FoldedRibbon.core {S : ClosedStrip} (R : FoldedRibbon S) : Set SpacePoint :=
  {q | ∃ (i : Fin S.foldsCount) (u : ℝ),
    S.hasPoint i (u,0) ∧ q = (R.flat i (u,0), R.height i (u,0))}

def planarAt (P : PolygonProjection) (i : ℕ) (t : ℝ) : Pt :=
  addP (rPt (P.edgeStart i)) (smulP t (rPt (P.tangent i)))

def tReal (c : Param) : ℝ := (c.num : ℝ) / c.den

/-- A regular planar diagram with continuous heights on its oriented edges. -/
structure HeightedPolygon where
  diagram : RegularPolygon
  z : ℕ → ℝ → ℝ
  continuous_z : ∀ i, Continuous (z i)
  welded : ∀ i, i < diagram.val.edgeCount → z i 1 = z (diagram.val.next i) 0
  crossing_heights : ∀ c ∈ diagram.val.crossings,
    if c.leftOver
    then z c.right (tReal c.rightParam) < z c.left (tReal c.leftParam)
    else z c.left (tReal c.leftParam) < z c.right (tReal c.rightParam)

def HeightedPolygon.core (D : HeightedPolygon) : Set SpacePoint :=
  {q | ∃ i t, i < D.diagram.val.edgeCount ∧ 0 ≤ t ∧ t ≤ 1 ∧
      q = (planarAt D.diagram.val i t, D.z i t)}

def AmbientIsotopic (a b : Set SpacePoint) : Prop :=
  ∃ h : ℝ → (SpacePoint ≃ₜ SpacePoint),
    h 0 = Homeomorph.refl _ ∧
    ContinuousOn (fun p : ℝ × SpacePoint => h p.1 p.2)
      ((Set.Icc 0 1) ×ˢ (Set.univ : Set SpacePoint)) ∧
    ContinuousOn (fun p : ℝ × SpacePoint => (h p.1).symm p.2)
      ((Set.Icc 0 1) ×ˢ (Set.univ : Set SpacePoint)) ∧
    (h 1) '' a = b

def FigureEight (core : Set SpacePoint) : Prop :=
  ∃ D : HeightedPolygon, AmbientIsotopic core D.core ∧
      GaussEquiv (gaussOf D.diagram) standardBraidCode

def figureEightLengths : Set ℝ :=
  {l | ∃ S : ClosedStrip, ∃ R : FoldedRibbon S, FigureEight R.core ∧ l = R.ribbonlength}

/-- Chen–Denne–Patterson–Patterson, Conjecture 12. -/
def Conjecture : Prop := sInf figureEightLengths = 8


/-- The infimal folded ribbonlength of the figure-eight knot is 8. -/
theorem main : Conjecture := by sorry

end

end OMA.S_arxiv_2510_16190
