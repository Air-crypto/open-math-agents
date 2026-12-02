import OMAStatements.S_mo_380336
import Mathlib

open OMA.S_mo_380336 in
theorem OMA.solution : type_of% @OMA.S_mo_380336.main := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨SimpleGraph.Coloring.mk (fun v => Sum.elim (fun _ => (0 : Fin 2)) (fun _ => 1) v)
      (by intro u v h; rcases u with u | u <;> rcases v with v | v <;> simp_all)⟩
  · intro v; rcases v with v | v <;> fin_cases v <;> decide
  · rintro ⟨c, hm, hc⟩
    have a0 := hm (Sum.inl 0); have a1 := hm (Sum.inl 1); have a2 := hm (Sum.inl 2)
    have b0 := hm (Sum.inr 0); have b1 := hm (Sum.inr 1); have b2 := hm (Sum.inr 2)
    simp [L] at a0 a1 a2 b0 b1 b2
    have h00 := hc (Sum.inl 0) (Sum.inr 0) (by simp)
    have h01 := hc (Sum.inl 0) (Sum.inr 1) (by simp)
    have h02 := hc (Sum.inl 0) (Sum.inr 2) (by simp)
    have h10 := hc (Sum.inl 1) (Sum.inr 0) (by simp)
    have h11 := hc (Sum.inl 1) (Sum.inr 1) (by simp)
    have h12 := hc (Sum.inl 1) (Sum.inr 2) (by simp)
    have h20 := hc (Sum.inl 2) (Sum.inr 0) (by simp)
    have h21 := hc (Sum.inl 2) (Sum.inr 1) (by simp)
    have h22 := hc (Sum.inl 2) (Sum.inr 2) (by simp)
    omega
