import OMAStatements.S_mo_48705
import Mathlib

namespace OMA.T48705
open Polynomial

lemma key2 : ∀ a3 b0 : ZMod 7,
    ((-(((a3 ^ 3 - 2 * a3 * b0) * (-a3)) + (a3 ^ 2 - b0) * b0)) * b0 = 2) →
    ((-(((a3 ^ 3 - 2 * a3 * b0) * (-a3)) + (a3 ^ 2 - b0) * b0)) * (-a3) + (a3 ^ 3 - 2 * a3 * b0) * b0 = 0) →
    False := by
  decide

lemma k3 (f g : (ZMod 7)[X]) (hf : f.Monic) (hg : g.Monic) (hfg : f * g = X ^ 6 + C (2 : ZMod 7))
    (hdf : f.natDegree = 3) (hdg : g.natDegree = 3) : False := by
  have cf : ∀ j, 3 < j → f.coeff j = 0 := fun j hj => coeff_eq_zero_of_natDegree_lt (by omega)
  have cg : ∀ j, 3 < j → g.coeff j = 0 := fun j hj => coeff_eq_zero_of_natDegree_lt (by omega)
  have f3 : f.coeff 3 = 1 := by have := hf.coeff_natDegree; rwa [hdf] at this
  have g3 : g.coeff 3 = 1 := by have := hg.coeff_natDegree; rwa [hdg] at this
  have e0 := congrArg (fun q => q.coeff 0) hfg
  have e1 := congrArg (fun q => q.coeff 1) hfg
  have e2 := congrArg (fun q => q.coeff 2) hfg
  have e3 := congrArg (fun q => q.coeff 3) hfg
  have e4 := congrArg (fun q => q.coeff 4) hfg
  have e5 := congrArg (fun q => q.coeff 5) hfg
  simp [coeff_mul, Finset.Nat.antidiagonal_succ, Finset.sum_range_succ, coeff_X_pow, coeff_C, f3, g3, cf, cg] at e0 e1 e2 e3 e4 e5
  generalize f.coeff 0 = a0 at *
  generalize f.coeff 1 = a1 at *
  generalize f.coeff 2 = a2 at *
  generalize g.coeff 0 = b0 at *
  generalize g.coeff 1 = b1 at *
  generalize g.coeff 2 = b2 at *
  clear hfg cf cg f3 g3
  revert a0 a1 a2 b0 b1 b2
  decide

lemma k2 (f g : (ZMod 7)[X]) (hf : f.Monic) (hg : g.Monic) (hfg : f * g = X ^ 6 + C (2 : ZMod 7))
    (hdf : f.natDegree = 4) (hdg : g.natDegree = 2) : False := by
  have cf : ∀ j, 4 < j → f.coeff j = 0 := fun j hj => coeff_eq_zero_of_natDegree_lt (by omega)
  have cg : ∀ j, 2 < j → g.coeff j = 0 := fun j hj => coeff_eq_zero_of_natDegree_lt (by omega)
  have f3 : f.coeff 4 = 1 := by have := hf.coeff_natDegree; rwa [hdf] at this
  have g3 : g.coeff 2 = 1 := by have := hg.coeff_natDegree; rwa [hdg] at this
  have e0 := congrArg (fun q => q.coeff 0) hfg
  have e1 := congrArg (fun q => q.coeff 1) hfg
  have e2 := congrArg (fun q => q.coeff 2) hfg
  have e3 := congrArg (fun q => q.coeff 3) hfg
  have e4 := congrArg (fun q => q.coeff 4) hfg
  have e5 := congrArg (fun q => q.coeff 5) hfg
  simp [coeff_mul, Finset.Nat.antidiagonal_succ, coeff_X_pow, coeff_C, f3, g3, cf, cg] at e0 e1 e2 e3 e4 e5
  generalize f.coeff 0 = a0 at *
  generalize f.coeff 1 = a1 at *
  generalize f.coeff 2 = a2 at *
  generalize f.coeff 3 = a3 at *
  generalize g.coeff 0 = b0 at *
  generalize g.coeff 1 = b1 at *
  have hb1 : b1 = -a3 := by linear_combination e5
  subst hb1
  have hA2 : a2 = a3 ^ 2 - b0 := by linear_combination e4
  subst hA2
  have hA1 : a1 = a3 ^ 3 - 2 * a3 * b0 := by linear_combination e3
  subst hA1
  have hA0 : a0 = -(((a3 ^ 3 - 2 * a3 * b0) * (-a3)) + (a3 ^ 2 - b0) * b0) := by linear_combination e2
  subst hA0
  exact key2 a3 b0 e0 e1

lemma k1 (f g : (ZMod 7)[X]) (hf : f.Monic) (hg : g.Monic) (hfg : f * g = X ^ 6 + C (2 : ZMod 7))
    (hdf : f.natDegree = 5) (hdg : g.natDegree = 1) : False := by
  have hgm : g = X + C (g.coeff 0) := by
    have h1 : g.coeff 1 = 1 := by have := hg.coeff_natDegree; rwa [hdg] at this
    ext n
    rcases n with _ | _ | n
    · simp
    · simp [h1]
    · have : g.coeff (n + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [this, coeff_X, coeff_C]
  have := congrArg (eval (-(g.coeff 0))) hfg
  rw [eval_mul, hgm] at this
  simp at this
  generalize g.coeff 0 = b at this
  revert b
  decide

lemma irr : Irreducible (X ^ 6 + C (2 : ZMod 7) : (ZMod 7)[X]) := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hm : (X ^ 6 + C (2 : ZMod 7) : (ZMod 7)[X]).Monic := by
    apply Polynomial.monic_X_pow_add_C; norm_num
  have hnd : (X ^ 6 + C (2 : ZMod 7) : (ZMod 7)[X]).natDegree = 6 := by
    apply Polynomial.natDegree_X_pow_add_C
  rw [hm.irreducible_iff_natDegree']
  refine ⟨?_, ?_⟩
  · intro h
    have := congrArg natDegree h
    rw [hnd] at this; simp at this
  · intro f g hf hg hfg hmem
    rw [hnd] at hmem
    have hd := hf.natDegree_mul hg
    rw [hfg, hnd] at hd
    rw [Finset.mem_Ioc] at hmem
    have h3 : g.natDegree ≤ 3 := by simpa using hmem.2
    have h1 : 0 < g.natDegree := hmem.1
    interval_cases hk : g.natDegree
    · exact k1 f g hf hg hfg (by omega) hk
    · exact k2 f g hf hg hfg (by omega) hk
    · exact k3 f g hf hg hfg (by omega) hk

end OMA.T48705

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_48705.main) := by
  intro h
  apply h 0 2
  simpa using OMA.T48705.irr
