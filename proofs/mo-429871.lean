import OMAStatements.S_mo_429871
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_429871.main := by
  intro C hC x
  have hle : OMA.S_mo_429871.liveNeighbours C x ≤ (C.erase x).card := by
    unfold OMA.S_mo_429871.liveNeighbours
    apply Finset.card_le_card
    intro y hy
    simp only [Finset.mem_filter] at hy
    exact Finset.mem_erase.mpr ⟨hy.2.1, hy.1⟩
  unfold OMA.S_mo_429871.IsAliveNext
  rintro (⟨hx, h⟩ | ⟨hx, h⟩)
  · have := Finset.card_erase_of_mem hx
    omega
  · rw [Finset.erase_eq_of_notMem hx] at hle
    omega
