import Mathlib

/-!
# A298819: Periods of horizontal seeds in an isotropic cellular automaton

Source: https://oeis.org/A298819
Related: https://oeis.org/A268754

The planar rule is B2c3-cekq4ikt5i8/S2-in3-acky4aijry5eiky6i.
For A268754 use Rule 90 on the stated finite width, with zero exterior and one
initial live cell at the left end, as in the entry's Python definition.
The even-index equality uses the stated convention of identifying the planar
period zero with strip period one when the pattern vanishes. For odd orders
at least three, the entry conjectures the lcm of the adjacent strip periods.
-/

namespace OMA.S_oeis_a298819

def birthMasks : List Nat :=
  [5, 7, 11, 13, 14, 35, 37, 38, 41, 44, 45, 47, 65, 67, 73, 74, 97, 99, 104, 105, 131, 133, 134, 135, 137, 141, 164, 165, 193, 194, 195, 200, 203, 224, 225, 260, 262, 268, 270, 290, 292, 296, 300, 320, 322, 328, 330, 352, 354, 360, 386, 388, 390, 392, 396, 416, 422, 448, 450, 488, 495]

def survivalMasks : List Nat :=
  [3, 5, 6, 7, 9, 10, 12, 13, 14, 15, 33, 34, 35, 36, 37, 39, 41, 42, 43, 44, 45, 46, 47, 65, 66, 67, 70, 72, 73, 74, 75, 76, 96, 100, 101, 104, 106, 129, 131, 132, 134, 136, 137, 138, 139, 142, 160, 162, 163, 164, 166, 168, 169, 172, 173, 192, 193, 194, 195, 196, 197, 201, 202, 203, 224, 226, 227, 229, 232, 258, 259, 260, 262, 264, 265, 269, 288, 289, 290, 292, 294, 296, 298, 320, 323, 326, 327, 328, 332, 333, 334, 352, 353, 355, 357, 360, 362, 365, 384, 385, 386, 388, 389, 390, 392, 394, 397, 398, 418, 420, 422, 424, 448, 453, 455, 456, 480, 488]

def neighborhood : List (ℤ × ℤ) :=
  [(-1,-1), (-1,0), (-1,1), (0,-1), (0,0), (0,1), (1,-1), (1,0), (1,1)]

def neighborMask (a : ℤ → ℤ → Bool) (x y : ℤ) : Nat :=
  (neighborhood.zipIdx.map fun ((u,v),i) =>
    if i ≠ 4 ∧ a (x+u) (y+v) = true then 2^i else 0).sum

def planarStep (a : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  (if a x y then survivalMasks else birthMasks).contains (neighborMask a x y)

def lineSeed (n : Nat) (x y : ℤ) : Bool :=
  decide (0 ≤ x ∧ x < (n : ℤ) ∧ y = 0)

def planarOrbit (n t : Nat) : ℤ → ℤ → Bool :=
  planarStep^[t] (lineSeed n)

def stripStep (m : Nat) (a : Nat) : Nat :=
  ((a <<< 1) ^^^ (a >>> 1)) % 2^m

def stripOrbit (m t : Nat) : Nat := (stripStep m)^[t] 1

noncomputable def eventualPeriod {α : Type} (v : Nat → α) : Nat :=
  sInf {p | 0 < p ∧ ∃ T, ∀ t ≥ T, v (t+p) = v t}

noncomputable def stripPeriod (m : Nat) : Nat := eventualPeriod (stripOrbit m)

noncomputable def planarPeriod (n : Nat) : Nat := by
  classical
  exact if ∃ T, ∀ x y, planarOrbit n T x y = false
    then 0 else eventualPeriod (planarOrbit n)

theorem main : ∀ k : Nat, 1 ≤ k →
    (if planarPeriod (2*k) = 0 then 1 else planarPeriod (2*k)) = stripPeriod k ∧
    planarPeriod (2*k+1) = Nat.lcm (stripPeriod k) (stripPeriod (k+1)) := by
  sorry

end OMA.S_oeis_a298819
