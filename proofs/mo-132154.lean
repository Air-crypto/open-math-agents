import OMAStatements.S_mo_132154
import Mathlib

open TensorProduct Module in
theorem OMA.solution : type_of% @OMA.S_mo_132154.main := by
  intro K V W _ _ _ _ _ _ _
  refine ⟨?_, ?_, ?_⟩
  · have h1 : Function.Bijective (TensorProduct.map (Module.Dual.eval K V) (Module.Dual.eval K W)) :=
      (TensorProduct.congr (Module.evalEquiv K V) (Module.evalEquiv K W)).bijective
    have h2 : Function.Bijective (TensorProduct.dualDistrib K (Dual K V) (Dual K W)) :=
      (dualDistribEquiv K (Dual K V) (Dual K W)).bijective
    have h3 : Function.Bijective (TensorProduct.lcurry (RingHom.id K) (Dual K V) (Dual K W) K) :=
      (TensorProduct.lift.equiv (RingHom.id K) (Dual K V) (Dual K W) K).symm.bijective
    exact h3.comp (h2.comp h1)
  · intro v w φ ψ
    simp [OMA.S_mo_132154.evaluate]
  · intro V' W' _ _ _ _ a b t φ ψ
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul v w => simp [OMA.S_mo_132154.evaluate]
    | add x y hx hy => simp [hx, hy]
