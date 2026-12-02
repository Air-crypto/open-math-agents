import OMAStatements.S_mo_345362
import Mathlib

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_345362.main := by
  intro d hd E
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let ν : Measure E := Measure.pi (fun _ : Fin d => gaussianReal 0 1)
  have hν : IsProbabilityMeasure ν := inferInstance
  have hν0 : ∀ x, ν {x} = 0 := by
    intro x
    simp only [ν]
    rw [Measure.pi_singleton]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hd⟩ : Fin d)) ((nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero).measure_singleton _)
  letI : MeasurableSpace C(E, E) := borel C(E, E)
  have hc : Continuous (fun c : E => (ContinuousMap.const E c : C(E, E))) :=
    ContinuousMap.continuous_const'
  have : BorelSpace C(E, E) := ⟨rfl⟩
  have hm : Measurable (fun c : E => (ContinuousMap.const E c : C(E, E))) := hc.measurable
  refine ⟨ν.map (fun c : E => (ContinuousMap.const E c : C(E, E))), ?_, ?_, ?_⟩
  · exact Measure.isProbabilityMeasure_map hm.aemeasurable
  · constructor
    intro f
    rw [Measure.map_apply hm (measurableSet_singleton f)]
    apply measure_mono_null _ (hν0 (f 0))
    intro c hc'
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hc'
    simp only [Set.mem_singleton_iff]
    rw [← hc']
    rfl
  · intro g
    have hcomp : Continuous (fun f : C(E, E) => f.comp g) := ContinuousMap.continuous_precomp g
    rw [Measure.map_map hcomp.measurable hm]
    rfl
