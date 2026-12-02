import OMAStatements.S_mo_212890
import Mathlib

open OMA.S_mo_212890 in
theorem OMA.solution : type_of% @OMA.S_mo_212890.main := by
  ext ⟨x, y⟩
  simp only [triangle, p0, p1, p2, Set.mem_union, Set.mem_setOf_eq, Set.mem_Icc,
    Prod.mk.injEq]
  constructor
  · rintro ⟨hx, hy, hxy⟩
    by_cases h1 : x ≤ 1 / 2
    · by_cases h2 : y ≤ 1 / 2
      · left; left
        exact ⟨2 * x, ⟨by linarith, by linarith⟩, 2 * y, ⟨by linarith, by linarith⟩, by ring, by ring⟩
      · right
        exact ⟨2 * x, ⟨by linarith, by linarith⟩, 2 - 2 * x - 2 * y, ⟨by linarith, by linarith⟩,
          by ring, by ring⟩
    · left; right
      exact ⟨2 - 2 * x - 2 * y, ⟨by linarith, by linarith⟩, 2 * y, ⟨by linarith, by linarith⟩,
        by ring, by ring⟩
  · rintro ((⟨s, ⟨hs0, hs1⟩, t, ⟨ht0, ht1⟩, rfl, rfl⟩ | ⟨s, ⟨hs0, hs1⟩, t, ⟨ht0, ht1⟩, rfl, rfl⟩) |
      ⟨s, ⟨hs0, hs1⟩, t, ⟨ht0, ht1⟩, rfl, rfl⟩) <;>
    refine ⟨by linarith, by linarith, by linarith⟩
