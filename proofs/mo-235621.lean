import OMAStatements.S_mo_235621
import Mathlib

namespace OMA.H235621

open Polynomial

abbrev V := ℕ → ℚ

def T : V →ₗ[ℚ] V where
  toFun v := fun a : ℕ => (a : ℚ) * v a
  map_add' x y := by funext a; simp [mul_add]
  map_smul' c x := by funext a; simp; ring

lemma T_pow (n : ℕ) (v : V) : (T ^ n) v = fun b : ℕ => (b : ℚ) ^ n * v b := by
  induction n generalizing v with
  | zero => funext b; simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    funext b; simp [T]; ring

lemma aeval_T (f : ℚ[X]) (v : V) : aeval T f v = fun b : ℕ => f.eval (b : ℚ) * v b := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => funext b; simp [hp, hq, add_mul]
  | monomial n a =>
    funext b
    rw [aeval_monomial]
    simp [T_pow, Module.algebraMap_end_apply, eval_monomial]
    ring

lemma smul_of (f : ℚ[X]) (v : V) :
    f • Module.AEval'.of T v = Module.AEval'.of T (fun b : ℕ => f.eval (b : ℚ) * v b) := by
  rw [← Module.AEval.of_aeval_smul]
  show Module.AEval'.of T (aeval T f v) = _
  rw [aeval_T]

lemma fin_of_tors (v : V)
    (h : Module.AEval'.of T v ∈ Submodule.torsion ℚ[X] (Module.AEval' T)) :
    {b : ℕ | v b ≠ 0}.Finite := by
  rw [Submodule.mem_torsion_iff] at h
  obtain ⟨⟨f, hf⟩, hfx⟩ := h
  have hf0 : f ≠ 0 := nonZeroDivisors.ne_zero hf
  have hfx' : f • Module.AEval'.of T v = 0 := hfx
  rw [smul_of] at hfx'
  have := (Module.AEval'.of T).injective (hfx'.trans (map_zero _).symm)
  have hfin := (Polynomial.finite_setOfPred_isRoot hf0).preimage (Nat.cast_injective (R := ℚ)).injOn
  refine hfin.subset (fun b hb => ?_)
  have h2 := congrFun this b
  simp only [Pi.zero_apply] at h2
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact h3
  · exact absurd h3 hb

lemma tors_of_fin (a0 : ℕ) (v : V) (h : ∀ b, b ≠ a0 → v b = 0) :
    Module.AEval'.of T v ∈ Submodule.torsion ℚ[X] (Module.AEval' T) := by
  rw [Submodule.mem_torsion_iff]
  refine ⟨⟨X - C (a0 : ℚ), mem_nonZeroDivisors_of_ne_zero (X_sub_C_ne_zero _)⟩, ?_⟩
  show (X - C (a0 : ℚ)) • Module.AEval'.of T v = 0
  rw [smul_of]
  have : (fun b : ℕ => (X - C (a0 : ℚ)).eval (b : ℚ) * v b) = 0 := by
    funext b
    by_cases hb : b = a0
    · subst hb; simp
    · simp [h b hb]
  rw [this, map_zero]

lemma part1 : ¬ ∃ D : Submodule ℚ[X] (Module.AEval' T),
    IsCompl (Submodule.torsion ℚ[X] (Module.AEval' T)) D := by
  rintro ⟨D, hC⟩
  have step1 : ∀ w : V, Module.AEval'.of T w ∈ D → w = 0 := by
    intro w hw
    funext a0
    set u : V := fun b => if b = a0 then 0 else w b / ((b : ℚ) - a0) with hu
    set y := Module.AEval'.of T u with hy
    have hz : (X - C (a0 : ℚ)) • y - Module.AEval'.of T w ∈ Submodule.torsion ℚ[X] (Module.AEval' T) := by
      rw [hy, smul_of, ← map_sub]
      apply tors_of_fin a0
      intro b hb
      have hb' : (b : ℚ) - a0 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hb)
      simp [hu, hb, hb']
      field_simp
      ring
    have hy' : y ∈ Submodule.torsion ℚ[X] (Module.AEval' T) ⊔ D := by
      rw [hC.sup_eq_top]; trivial
    obtain ⟨t, ht, c', hc', hyt⟩ := Submodule.mem_sup.mp hy'
    have h1 : (X - C (a0 : ℚ)) • c' - Module.AEval'.of T w ∈ Submodule.torsion ℚ[X] (Module.AEval' T) := by
      have : (X - C (a0 : ℚ)) • c' - Module.AEval'.of T w =
          ((X - C (a0 : ℚ)) • y - Module.AEval'.of T w) - (X - C (a0 : ℚ)) • t := by
        rw [← hyt, smul_add]; abel
      rw [this]
      exact Submodule.sub_mem _ hz (Submodule.smul_mem _ _ ht)
    have h2 : (X - C (a0 : ℚ)) • c' - Module.AEval'.of T w ∈ D :=
      D.sub_mem (D.smul_mem _ hc') hw
    have h3 := (Submodule.disjoint_def.mp hC.disjoint) _ h1 h2
    obtain ⟨u', rfl⟩ := (Module.AEval'.of T).surjective c'
    rw [smul_of, sub_eq_zero] at h3
    have := congrFun ((Module.AEval'.of T).injective h3) a0
    simpa using this.symm
  have hone : Module.AEval'.of T (fun _ => (1 : ℚ)) ∈ Submodule.torsion ℚ[X] (Module.AEval' T) ⊔ D := by
    rw [hC.sup_eq_top]; trivial
  obtain ⟨t, ht, c, hc, hsum⟩ := Submodule.mem_sup.mp hone
  obtain ⟨w, rfl⟩ := (Module.AEval'.of T).surjective c
  have hw := step1 w hc
  subst hw
  rw [map_zero, add_zero] at hsum
  subst hsum
  have := fin_of_tors _ ht
  simp at this
  exact Set.infinite_univ (α := ℕ) this

lemma part2 {F W : Type} [Field F] [AddCommGroup W] [Module F W] (S : W →ₗ[F] W)
    (hfree : Module.Free F[X] (Module.AEval' S ⧸ Submodule.torsion F[X] (Module.AEval' S))) :
    ∃ C : Submodule F[X] (Module.AEval' S),
      IsCompl (Submodule.torsion F[X] (Module.AEval' S)) C := by
  obtain ⟨g, hg⟩ := Module.projective_lifting_property
    (Submodule.mkQ (Submodule.torsion F[X] (Module.AEval' S))) LinearMap.id
    (Submodule.mkQ_surjective _)
  have hg' : ∀ q, Submodule.Quotient.mk (g q) = q := fun q => by
    simpa using congrArg (fun f => f q) hg
  refine ⟨LinearMap.range g, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro x hx ⟨q, rfl⟩
    have : q = 0 := by
      rw [← hg' q]
      exact (Submodule.Quotient.mk_eq_zero _).mpr hx
    simp [this]
  · rw [codisjoint_iff, eq_top_iff]
    intro m _
    have : m = (m - g (Submodule.Quotient.mk m)) + g (Submodule.Quotient.mk m) := by abel
    rw [this]
    refine Submodule.add_mem_sup ?_ ⟨_, rfl⟩
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, hg', sub_self]

theorem sol :
    (∃ (F V : Type) (_ : Field F) (_ : CharZero F) (_ : AddCommGroup V) (_ : Module F V)
      (T : V →ₗ[F] V), ¬ OMA.S_mo_235621.TorsionIsDirectFactor T) ∧
    (∀ (F V : Type) [Field F] [AddCommGroup V] [Module F V] (T : V →ₗ[F] V),
      Module.Free F[X] (Module.AEval' T ⧸ Submodule.torsion F[X] (Module.AEval' T)) →
      OMA.S_mo_235621.TorsionIsDirectFactor T) :=
  ⟨⟨ℚ, V, inferInstance, inferInstance, inferInstance, inferInstance, T, part1⟩,
    fun _ _ _ _ _ S h => part2 S h⟩

end OMA.H235621

theorem OMA.solution : type_of% @OMA.S_mo_235621.main := OMA.H235621.sol
