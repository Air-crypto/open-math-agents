import OMAStatements.S_mo_263861
import Mathlib

namespace HU6
open OMA.S_mo_263861 MeasureTheory

lemma cont (k : ℕ) (q : Plane) :
    Continuous (fun t : Plane × (Fin k → Plane) => pathLength k t.1 q t.2) := by
  induction k with
  | zero => exact (Continuous.dist continuous_fst continuous_const : Continuous (fun t : Plane × (Fin 0 → Plane) => dist t.1 q))
  | succ k ih =>
    show Continuous (fun t : Plane × (Fin (k+1) → Plane) => dist t.1 (t.2 0) + pathLength k (t.2 0) q (fun j : Fin k => t.2 j.succ))
    have h2 : Continuous (fun t : Plane × (Fin (k+1) → Plane) =>
        (t.2 0, fun j : Fin k => t.2 j.succ)) := by fun_prop
    have := ih.comp h2
    exact (Continuous.dist continuous_fst ((continuous_apply 0).comp continuous_snd)).add this

end HU6

open OMA.S_mo_263861 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_263861.main := by
  refine ⟨fun p q L => ?_, fun k p q L => ?_⟩
  · unfold hopVolume
    by_cases h : dist p q ≤ L
    · rw [if_pos h]
      have : {xs : Fin 0 → Plane | pathLength 0 p q xs ≤ L} = Set.univ := by
        ext xs; simp [pathLength, h]
      rw [this, volume_pi, Measure.pi_univ]; simp
    · rw [if_neg h]
      have : {xs : Fin 0 → Plane | pathLength 0 p q xs ≤ L} = ∅ := by
        ext xs; simp [pathLength, h]
      rw [this]; simp
  · unfold hopVolume
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => Plane) 0
    let T : Set (Plane × (Fin k → Plane)) := {t | dist p t.1 + pathLength k t.1 q t.2 ≤ L}
    have hT : MeasurableSet T := by
      apply IsClosed.measurableSet
      exact isClosed_le (by have := HU6.cont k q; fun_prop) continuous_const
    have hS : {xs : Fin (k+1) → Plane | pathLength (k+1) p q xs ≤ L} =
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => Plane) 0) ⁻¹' T := by
      ext xs; simp [T, pathLength, MeasurableEquiv.piFinSuccAbove, Fin.succAbove_zero]
      exact Iff.rfl
    rw [hS, hmp.measure_preimage hT.nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_apply hT]
    apply lintegral_congr
    intro x
    congr 1
    ext ys
    simp [T]
    constructor <;> intro h <;> linarith
