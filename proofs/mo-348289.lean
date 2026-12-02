import OMAStatements.S_mo_348289
import Mathlib

namespace HS348

open OMA.S_mo_348289

lemma dist_sq (s t : ℝ) :
    dist (γ s) (γ t) ^ 2 = 54 - 50 * Real.cos (s - t) - 4 * Real.cos (s - t) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
  simp only [Fin.sum_univ_four, γ]
  simp [Real.dist_eq, sq_abs]
  have h2 : Real.cos (2 * (s - t)) = 2 * Real.cos (s - t) ^ 2 - 1 := Real.cos_two_mul _
  have h3 : Real.cos (2 * s - 2 * t) = 2 * Real.cos (s - t) ^ 2 - 1 := by
    rw [← h2]; ring_nf
  have e1 : Real.cos (s - t) = Real.cos s * Real.cos t + Real.sin s * Real.sin t := Real.cos_sub _ _
  have e2 : Real.cos (2 * s - 2 * t) = Real.cos (2 * s) * Real.cos (2 * t) + Real.sin (2 * s) * Real.sin (2 * t) := Real.cos_sub _ _
  have a1 := Real.sin_sq_add_cos_sq s
  have a2 := Real.sin_sq_add_cos_sq t
  have a3 := Real.sin_sq_add_cos_sq (2 * s)
  have a4 := Real.sin_sq_add_cos_sq (2 * t)
  nlinarith [h3, e1, e2, a1, a2, a3, a4]

lemma cos_inj (s t s' t' : ℝ) :
    dist (γ s) (γ t) = dist (γ s') (γ t') ↔ Real.cos (s - t) = Real.cos (s' - t') := by
  have hn : ∀ a b : ℝ, 0 ≤ dist (γ a) (γ b) := fun a b => dist_nonneg
  constructor
  · intro h
    have := dist_sq s t
    have := dist_sq s' t'
    have hsq : dist (γ s) (γ t) ^ 2 = dist (γ s') (γ t') ^ 2 := by rw [h]
    have c1 := Real.cos_le_one (s - t)
    have c2 := Real.cos_le_one (s' - t')
    have c3 := Real.neg_one_le_cos (s - t)
    have c4 := Real.neg_one_le_cos (s' - t')
    set x := Real.cos (s - t)
    set y := Real.cos (s' - t')
    have : (x - y) * (50 + 4 * (x + y)) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · nlinarith
  · intro h
    have := dist_sq s t
    have := dist_sq s' t'
    rw [h] at *
    have hsq : dist (γ s) (γ t) ^ 2 = dist (γ s') (γ t') ^ 2 := by linarith
    exact (pow_left_inj₀ (hn _ _) (hn _ _) (by norm_num)).mp hsq

lemma d_inj (s t s' t' : ℝ) :
    dγ s t = dγ s' t' ↔ Real.cos (s - t) = Real.cos (s' - t') := by
  unfold dγ
  have hpos : Real.sqrt 29 ≠ 0 := by positivity
  rw [mul_right_inj' hpos]
  constructor
  · intro h
    exact Real.arccos_injOn ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
      ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩ h
  · intro h; rw [h]

lemma nonplanar : ¬ ∃ P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 4)),
          Module.finrank ℝ P.direction ≤ 2 ∧ ∀ t, γ t ∈ P := by
  rintro ⟨P, hP, hmem⟩
  set v1 := γ (Real.pi / 2) -ᵥ γ 0 with hv1
  set v2 := γ Real.pi -ᵥ γ 0 with hv2
  set v3 := γ (3 * Real.pi / 2) -ᵥ γ 0 with hv3
  have m1 : v1 ∈ P.direction := AffineSubspace.vsub_mem_direction (hmem _) (hmem _)
  have m2 : v2 ∈ P.direction := AffineSubspace.vsub_mem_direction (hmem _) (hmem _)
  have m3 : v3 ∈ P.direction := AffineSubspace.vsub_mem_direction (hmem _) (hmem _)
  have c1 : Real.cos (3 * Real.pi / 2) = 0 := by
    have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    rw [this, Real.cos_add_pi]; simp
  have s1 : Real.sin (3 * Real.pi / 2) = -1 := by
    have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    rw [this, Real.sin_add_pi]; simp
  have c2 : Real.cos (2 * (3 * Real.pi / 2)) = -1 := by
    have : 2 * (3 * Real.pi / 2) = Real.pi + 2 * Real.pi := by ring
    rw [this, Real.cos_add_two_pi]; simp
  have s2 : Real.sin (2 * (3 * Real.pi / 2)) = 0 := by
    have : 2 * (3 * Real.pi / 2) = Real.pi + 2 * Real.pi := by ring
    rw [this, Real.sin_add_two_pi]; simp
  have c3 : Real.cos (2 * (Real.pi / 2)) = -1 := by
    have : 2 * (Real.pi / 2) = Real.pi := by ring
    rw [this]; simp
  have s3 : Real.sin (2 * (Real.pi / 2)) = 0 := by
    have : 2 * (Real.pi / 2) = Real.pi := by ring
    rw [this]; simp
  have li : LinearIndependent ℝ ![v1, v2, v3] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have e0 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 4) => (v : Fin 4 → ℝ)) hg) 0
    have e1 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 4) => (v : Fin 4 → ℝ)) hg) 1
    have e3 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 4) => (v : Fin 4 → ℝ)) hg) 3
    simp [Fin.sum_univ_three, hv1, hv2, hv3, γ, c1, s1, c2, s2, c3, s3] at e0 e1 e3
    intro i
    fin_cases i <;> simp <;> nlinarith
  have h3 : Module.finrank ℝ (Submodule.span ℝ (Set.range ![v1, v2, v3])) = 3 := by
    rw [finrank_span_eq_card li]; simp
  have hle : Submodule.span ℝ (Set.range ![v1, v2, v3]) ≤ P.direction := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simpa
  have := Submodule.finrank_mono hle
  omega

end HS348

theorem OMA.solution : type_of% @OMA.S_mo_348289.main := by
  refine ⟨fun s t s' t' => ?_, HS348.nonplanar⟩
  rw [HS348.cos_inj, HS348.d_inj]
