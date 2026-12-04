import OMAStatements.S_mo_416266
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_416266.main := by
  intro G _ _ H K hH hK
  have h1 : Nat.card H ∣ Nat.card G := Subgroup.card_subgroup_dvd_card H
  have h2 : Nat.card K ∣ Nat.card G := Subgroup.card_subgroup_dvd_card K
  have hpos : 0 < Nat.card G := Nat.card_pos
  rw [hH] at h1
  rw [hK] at h2
  obtain ⟨k, hk⟩ := h1
  by_contra hlt
  push Not at hlt
  have hk1 : k = 1 := by
    rcases k with _ | _ | k
    · omega
    · rfl
    · omega
  subst hk1
  rw [hk] at h2
  norm_num at h2
