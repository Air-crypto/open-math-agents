import OMAStatements.S_mo_334047
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_334047.main := by
  intro K _ n
  refine ⟨fun x => ⟨∑ i, x i, ?_⟩, fun c => ⟨Pi.single 0 c, ?_⟩⟩
  · funext i; simp [Matrix.mulVec, dotProduct]
  · funext i; simp [Matrix.mulVec, dotProduct]
