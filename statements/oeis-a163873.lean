import Mathlib

/-!
# A163873: The delayed Hofstadter tree for every positive delay

Source: https://oeis.org/A163873

Platt conjectures the ordered C and D templates for the family
(a_k(n) = n - a_k(a_k(n-k))), with initial values zero below (k).
Regard (a_k(n)) as the parent of (n) and suppress the root self-edge.
The illustrated nontrivial positive tree starts at (k). The remaining
fixed vertices in its initial block are isolated when self-edges are
suppressed.

A positive block spreads when its center value strictly exceeds the
previous block's center value. Its vertices are (km,ldots,km+k-1).
For each parent block, the theorem gives its whole child relation.
The first child block spreads and gives one child at each parent's offset.
Only the center of a spreading parent block also gets all (k) children
in the following block. That second block is constant, so those (k)
children each have a unary continuation into a spreading block. The
first center child and the center continuation are D; the other (k-1)
continuations are C. Between the first center child and the second
child there are the (k-1) offset continuations.

A crossing in the ordered diagram is an inversion between the order of
two distinct parent labels and their two child labels. An offset
edge from a spreading parent block beyond the fixed initial block is C,
and it crosses exactly the
(k) right-hand edges from that block's center. The final clause
identifies these crossing edges by their labels.
-/

namespace OMA.S_oeis_a163873

noncomputable def aAux (k n : ℕ) : {v : ℕ // v ≤ n} :=
  Nat.strongRecOn n fun m ih =>
    if h : k = 0 ∨ m < k then ⟨0, by omega⟩
    else
      let x := ih (m - k) (by omega)
      let y := ih x.1 (by have := x.2; omega)
      ⟨m - y.1, by omega⟩

noncomputable def a (k n : ℕ) : ℕ := (aAux k n).1

def Spreads (k m : ℕ) : Prop :=
  a k (k * (m - 1)) < a k (k * m)

def Crosses (k n v : ℕ) : Prop :=
  (a k n < a k v ∧ v < n) ∨ (a k v < a k n ∧ n < v)

theorem main :
    ∀ k : ℕ, 0 < k →
    (∀ n : ℕ, n < k → a k n = 0) ∧
    (∀ n : ℕ, k ≤ n → n < 2 * k → a k n = n) ∧
    (∀ n : ℕ, 2 * k ≤ n → a k n = k ∨ (2 * k ≤ a k n ∧ a k n < n)) ∧
    (∀ m : ℕ, 0 < m → ∃ j : ℕ, m ≤ j ∧ Spreads k j ∧
      (Spreads k (j + 1) ↔ ¬ Spreads k m) ∧
      (∀ s : ℕ, s < k → ∀ n : ℕ,
        a k n = k * m + s ↔ n = k * j + s ∨
          (s = 0 ∧ Spreads k m ∧ n / k = j + 1)) ∧
      (2 ≤ m → ∀ s : ℕ, 0 < s → s < k → Spreads k m →
        ∀ v : ℕ, Crosses k (k * j + s) v ↔ v / k = j + 1)) := by
  sorry

end OMA.S_oeis_a163873
