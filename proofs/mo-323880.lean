import OMAStatements.S_mo_323880
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_323880.main := by
  intro u p q f rho E hb hp hq hf
  have hu : u 0 = p := funext hp
  have h0 : (fun t => u t 0) = fun _ => (0:ℝ) := funext fun t => (hb t).1
  have h1 : (fun t => u t 1) = fun _ => (0:ℝ) := funext fun t => (hb t).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hq 0, h0]; simp
  · rw [← hq 1, h1]; simp
  · have := hf 0
    rw [h0, hu] at this
    simp at this
    linarith
  · have := hf 1
    rw [h1, hu] at this
    simp at this
    linarith
