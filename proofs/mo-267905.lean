import OMAStatements.S_mo_267905
import Mathlib

open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_267905.main := by
  intro A a b c d ha hb hc hd
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  have key : ∀ p q r s : ℤ, p ∈ A → q ∈ A → r ∈ A → s ∈ A → (p + q) - (r + s) ∈ (A + A) - (A + A) :=
    fun p q r s hp hq hr hs =>
      Finset.sub_mem_sub (Finset.add_mem_add hp hq) (Finset.add_mem_add hr hs)
  rcases hx with rfl | rfl | rfl | rfl
  · simpa using key a a a a ha ha ha ha
  · simpa using key a c b c ha hc hb hc
  · simpa using key c a d a hc ha hd ha
  · have := key a c b d ha hc hb hd
    convert this using 1; ring
