import OMAStatements.S_mo_332514
import Mathlib

open exteriorPower Module in
theorem OMA.solution : type_of% @OMA.S_mo_332514.main := by
  intro R _ n M _ _ b
  refine ⟨fun f => ?_, fun S _ φ A => ?_⟩
  · have key : ∀ v : Fin n → M, ιMulti R n v = b.det v • ιMulti R n b := by
      intro v
      apply (b.exteriorPower n).ext_elem
      intro s
      have hs : ∀ w : Fin n → M, (b.exteriorPower n).repr (ιMulti R n w) s = ιMultiDual R n b s (ιMulti R n w) :=
        fun w => basis_repr_apply R n b _ s
      rw [hs, map_smul, Finsupp.smul_apply, hs]
      have := AlternatingMap.eq_smul_basis_det b ((ιMultiDual R n b s).compAlternatingMap (ιMulti R n))
      have h2 := congrArg (fun g => g v) this
      simp only [LinearMap.compAlternatingMap_apply, AlternatingMap.smul_apply, smul_eq_mul] at h2
      rw [h2]
      simp [mul_comm]
    apply LinearMap.ext_on (ιMulti_span R n M)
    rintro x ⟨v, rfl⟩
    rw [map_apply_ιMulti, key, key v]
    simp [Module.Basis.det_comp, mul_smul]
    rw [smul_comm]
  · exact Matrix.GeneralLinearGroup.map_det φ A
