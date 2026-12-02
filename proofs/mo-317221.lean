import OMAStatements.S_mo_317221
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_317221.main := by
  intro s L n hL h0 hstep hprev hcross
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · omega
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h1 := hstep m
    have h2 := hprev m (by omega)
    omega
