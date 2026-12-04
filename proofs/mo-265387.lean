import OMAStatements.S_mo_265387
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_265387.main := by
  intro V _ _ f hf
  by_contra hne
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (LinearMap.ext h)
  have hb := hf (Set.range fun n : ℕ => (n : ℝ) • v)
  rw [Metric.isBounded_iff] at hb
  obtain ⟨C, hC⟩ := hb
  obtain ⟨n, hn⟩ := exists_nat_gt (C / |f v|)
  have hpos : 0 < |f v| := abs_pos.mpr hv
  have h1 := hC ⟨(n : ℝ) • v, ⟨n, rfl⟩, rfl⟩ ⟨((0:ℕ) : ℝ) • v, ⟨0, rfl⟩, rfl⟩
  simp [Real.dist_eq, abs_mul] at h1
  rw [div_lt_iff₀ hpos] at hn
  nlinarith [abs_nonneg (f v)]
