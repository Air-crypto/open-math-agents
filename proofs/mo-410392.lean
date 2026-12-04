import OMAStatements.S_mo_410392
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_410392.main := by
  refine ⟨![(0,0),(1,0),(0,1),(1,1)], ?_, ?_, ?_⟩
  · intro k; fin_cases k <;> simp
  · intro k l hkl
    fin_cases k <;> fin_cases l <;> simp at hkl ⊢ <;>
      first
      | (rw [Real.le_sqrt (by norm_num)]; norm_num)
      | skip
  · have h3 : (3:ℝ) < Real.pi := Real.pi_gt_three
    have : Int.floor ((1 + 4 * 1) / (Real.pi * 1 ^ 2)) < 3 := by
      rw [Int.floor_lt]
      push_cast
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    omega
