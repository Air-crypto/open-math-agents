import Mathlib

/-!
# A163875: The child blocks of the delayed Hofstadter tree

Source: https://oeis.org/A163875

Reading the diagram by parent edges gives `a n` as the parent of `n`.
The drawing shows the nontrivial positive component rooted at 4, suppressing
the self-edge at its root. Write the four vertices of block `m` as
`4m, 4m+1, 4m+2, 4m+3`. A block spreads if it maps these four
vertices to consecutive values. For each parent block, the theorem gives
the whole child relation in terms of two blocks.

* Every vertex has one child at the same offset in the first block. This
  block spreads because its vertices map to the four parent vertices.
  The paths through the three noncentral offsets give the continuations
  denoted C in the diagram.
* Only the center of a spreading parent block has the four additional
  children in the following block. The five children of such a center give
  the D configuration. The following block is constant, so its vertices
  each continue in the first-child block at the next step. The central
  continuation leads to another spreading center.

We state the labelled edge pattern, allowing the root's suppressed
self-edge. Crossings in a particular drawing specify the placement of the
paths on the page. The one-or-five multiplicity statement follows for all
values at least 4.

The locally defined recurrence uses a bounded auxiliary value to justify
the nested recursive call.
-/

namespace OMA.S_oeis_a163875

noncomputable def aAux (n : ℕ) : {v : ℕ // v ≤ n} :=
  Nat.strongRecOn n fun m ih =>
    if h : m ≤ 3 then ⟨0, by omega⟩
    else
      let x := ih (m - 4) (by omega)
      let y := ih x.1 (by have := x.2; omega)
      ⟨m - y.1, by omega⟩

noncomputable def a (n : ℕ) : ℕ := (aAux n).1

/-- The labelled child blocks of every positive parent block. -/
theorem main : a 4 = 4 ∧
    (∀ n : ℕ, 8 ≤ n → a n = 4 ∨ (8 ≤ a n ∧ a n < n)) ∧
    (∀ m : ℕ, 0 < m →
    ∃ j : ℕ, m ≤ j ∧
      ∀ s : ℕ, s < 4 → ∀ n : ℕ,
        a n = 4 * m + s ↔
          n = 4 * j + s ∨
            (s = 0 ∧ a (4 * m + 1) = a (4 * m) + 1 ∧ n / 4 = j + 1)) := by
  sorry

end OMA.S_oeis_a163875
