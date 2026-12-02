import OMAStatements.S_mo_161877
import Mathlib

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_161877.main := by
  rintro ⟨f, hf⟩
  have h5 : ∀ σ : Equiv.Perm (Fin 5), Equiv.Perm.sign σ = 1 → σ ^ 4 = 1 → σ ^ 2 = 1 := by decide
  have h2 : ∀ a : Multiplicative (ZMod 2), a ^ 2 = 1 := by decide
  have hr : (DihedralGroup.r 1 : DihedralGroup 4) ^ 2 ≠ 1 := by decide
  have h4 : (DihedralGroup.r 1 : DihedralGroup 4) ^ 4 = 1 := by decide
  apply hr
  apply hf
  rw [map_pow, map_one]
  have hf4 : f (DihedralGroup.r 1) ^ 4 = 1 := by rw [← map_pow, h4, map_one]
  have hb4 : ((f (DihedralGroup.r 1)).2 : Equiv.Perm (Fin 5)) ^ 4 = 1 := by
    have := congrArg (fun x => ((x.2 : alternatingGroup (Fin 5)) : Equiv.Perm (Fin 5))) hf4
    simpa [Prod.pow_snd] using this
  have hb : (f (DihedralGroup.r 1)).2 ^ 2 = 1 := by
    have := h5 (f (DihedralGroup.r 1)).2.1 (Equiv.Perm.mem_alternatingGroup.mp (f (DihedralGroup.r 1)).2.2) hb4
    exact Subtype.ext (by simpa using this)
  exact Prod.ext (by rw [Prod.pow_fst, Prod.fst_one]; exact h2 _)
    (by rw [Prod.pow_snd, Prod.snd_one]; exact hb)
