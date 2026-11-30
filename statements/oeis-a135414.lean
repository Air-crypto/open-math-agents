import Mathlib

/-!
# A135414: The ordered tree of the delay-two Hofstadter recurrence

Source: https://oeis.org/A135414

A positive vertex n has parent a(n), suppressing the self-edge at 1.
The initial chain is 1, 2, 3, 4. From 4 onward, Platt's diagram exhibits
ordered branches produced by recursively continuing a small template.

We state the entire labelled child rule. Let φ be the golden-ratio
conjugate and let u be the fractional part of mφ. The four states
A, B, C, D correspond to the successive intervals with dividing
points 1−φ, φ, and 2−2φ. A vertex m ≥ 2 has the middle-labelled child
j = m + floor(mφ) and possibly its neighbors. The ordered states of
its children give the productions A → D, B → A C A, C → B A, D → B.
In particular 4 is B. Its two outer children each continue through one
unary vertex to a B, whereas its middle child branches into B and A.
This specifies all edges independently of the line lengths in the drawing.

Somos's floor formula, recorded on the sequence page, provides a
way to verify the recursive tree description.
-/

namespace OMA.S_oeis_a135414

noncomputable def phi : ℝ := (Real.sqrt 5 - 1) / 2

noncomputable def aAux (n : ℕ) : {v : ℕ // v ≤ n} :=
  Nat.strongRecOn n fun m ih =>
    if h0 : m = 0 then ⟨0, by omega⟩
    else if h : m ≤ 2 then ⟨1, by omega⟩
    else
      let x := ih (m - 2) (by omega)
      let y := ih x.1 (by have := x.2; omega)
      ⟨m - y.1, by omega⟩

noncomputable def a (n : ℕ) : ℕ := (aAux n).1

noncomputable def state (m : ℕ) : Fin 4 :=
  let u := Int.fract ((m : ℝ) * phi)
  if u < 1 - phi then 0 else if u < phi then 1 else if u < 2 - 2 * phi then 2 else 3

theorem main : a 1 = 1 ∧ a 2 = 1 ∧ a 3 = 2 ∧ a 4 = 3 ∧ state 4 = 1 ∧
    (∀ n : ℕ, 2 ≤ n → 0 < a n ∧ a n < n) ∧
    (∀ m : ℕ, 2 ≤ m →
      let j := m + (⌊(m : ℝ) * phi⌋ : ℤ).toNat
      (∀ n : ℕ, a n = m ↔
        n = j ∨ (state m = 1 ∧ n = j - 1) ∨
          ((state m = 1 ∨ state m = 2) ∧ n = j + 1)) ∧
      (state m = 0 → state j = 3) ∧
      (state m = 1 → state (j - 1) = 0 ∧ state j = 2 ∧ state (j + 1) = 0) ∧
      (state m = 2 → state j = 1 ∧ state (j + 1) = 0) ∧
      (state m = 3 → state j = 1)) := by
  sorry

end OMA.S_oeis_a135414
