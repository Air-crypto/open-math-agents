import OMAStatements.S_mo_404602
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_404602.main := by
  intro X h1 h0 h2
  have hX : X = ![![X 0 0, X 0 1, X 0 2, X 0 3], ![X 1 0, X 1 1, X 1 2, X 1 3],
      ![X 2 0, X 2 1, X 2 2, X 2 3], ![X 3 0, X 3 1, X 3 2, X 3 3]] := by
    funext i j; fin_cases i <;> fin_cases j <;> rfl
  have e01 := h2 0 1 (by decide)
  have e02 := h2 0 2 (by decide)
  have e03 := h2 0 3 (by decide)
  have e12 := h2 1 2 (by decide)
  have e13 := h2 1 3 (by decide)
  have e23 := h2 2 3 (by decide)
  simp only [Fin.sum_univ_four] at e01 e02 e03 e12 e13 e23
  have p := h1
  have a1 := h1 0 1; have a2 := h1 0 2; have a3 := h1 0 3
  have b1 := h1 1 1; have b2 := h1 1 2; have b3 := h1 1 3
  have c1 := h1 2 1; have c2 := h1 2 2; have c3 := h1 2 3
  have d1 := h1 3 1; have d2 := h1 3 2; have d3 := h1 3 3
  rw [hX]
  simp only [h0] at e01 e02 e03 e12 e13 e23 ⊢
  generalize X 0 1 = x1 at *
  generalize X 0 2 = x2 at *
  generalize X 0 3 = x3 at *
  generalize X 1 1 = y1 at *
  generalize X 1 2 = y2 at *
  generalize X 1 3 = y3 at *
  generalize X 2 1 = z1 at *
  generalize X 2 2 = z2 at *
  generalize X 2 3 = z3 at *
  generalize X 3 1 = w1 at *
  generalize X 3 2 = w2 at *
  generalize X 3 3 = w3 at *
  clear hX p h1 h2
  rcases a1 with rfl | rfl <;> rcases a2 with rfl | rfl <;> rcases a3 with rfl | rfl <;>
  rcases b1 with rfl | rfl <;> rcases b2 with rfl | rfl <;> rcases b3 with rfl | rfl <;>
  (try (exfalso; omega)) <;>
  rcases c1 with rfl | rfl <;> rcases c2 with rfl | rfl <;> rcases c3 with rfl | rfl <;>
  (try (exfalso; omega)) <;>
  rcases d1 with rfl | rfl <;> rcases d2 with rfl | rfl <;> rcases d3 with rfl | rfl <;>
  (try (exfalso; omega)) <;>
  decide
