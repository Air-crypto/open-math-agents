import OMAStatements.S_mo_423839
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423839.main) := by
  intro h
  obtain ⟨a, b, hab⟩ := h 2 2 1 (by norm_num) (by norm_num) (by norm_num) (1, -1, 0) (by norm_num)
  simp only [Prod.mk.injEq] at hab
  omega
