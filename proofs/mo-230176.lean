import OMAStatements.S_mo_230176
import Mathlib

open Cardinal

namespace HS230

structure Pkg where
  G : AddCommGroup ℝ
  M : @Module ℚ ℝ _ G.toAddCommMonoid

def Rtwist (_ : Pkg) : Type := ℝ

lemma exists_iso (P : Pkg) :
    ∃ f : ℝ ≃ ℝ, ∀ x y, f (x + y) = P.G.add (f x) (f y) := by
  letI : AddCommGroup (Rtwist P) := P.G
  letI : Module ℚ (Rtwist P) := P.M
  have r1 : Module.rank ℚ ℝ = continuum := Real.rank_rat_real
  have r2 : Module.rank ℚ (Rtwist P) = continuum := by
    refine (Module.Free.rank_eq_mk_of_infinite_lt ℚ (Rtwist P) ?_).trans ?_
    · have : #(Rtwist P) = continuum := mk_real
      rw [this]
      simpa using aleph0_lt_continuum
    · exact mk_real
  obtain ⟨φ⟩ := (Module.nonempty_linearEquiv_iff_rank_eq (R := ℚ) (M := ℝ) (M₁ := Rtwist P)).mpr (r1.trans r2.symm)
  exact ⟨φ.toEquiv, fun x y => φ.map_add x y⟩

end HS230

theorem OMA.solution : type_of% @OMA.S_mo_230176.main := by
  intro U
  constructor
  · rintro ⟨f, hf⟩
    let e : ℝ ≃ ℝ := f.symm
    let G : AddCommGroup ℝ := Equiv.addCommGroup e
    refine ⟨G, ?_, ⟨?_⟩⟩
    · intro x y
      show e.symm (e x + e y) = U x y
      have := hf (e x) (e y)
      simp only [e, Equiv.apply_symm_apply] at this ⊢
      simpa using this
    · exact Equiv.module ℚ e
  · rintro ⟨G, hG, hM⟩
    obtain ⟨f, hf⟩ := HS230.exists_iso ⟨G, hM.some⟩
    exact ⟨f, fun x y => by rw [hf, hG]⟩
