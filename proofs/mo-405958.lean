import OMAStatements.S_mo_405958
import Mathlib

open Finset MeasureTheory ProbabilityTheory

namespace OMA.S_mo_405958

private noncomputable def weighted (β : ℝ) {k : ℕ} (z : Fin k → ℝ) : ℝ :=
  (∑ j, z j * Real.exp (β * z j)) / (∑ j, Real.exp (β * z j))

private theorem deletion_average {k : ℕ} (hk : 0 < k) {β : ℝ} (hβ : 0 ≤ β)
    (z : Fin (k + 1) → ℝ) :
    (∑ i : Fin (k + 1), weighted β (z ∘ i.succAbove)) ≤ (k + 1 : ℕ) * weighted β z := by
  classical
  let w (i : Fin (k + 1)) := Real.exp (β * z i)
  let A := ∑ i, w i
  let B := ∑ i, w i * z i
  have hw (i) : 0 < w i := Real.exp_pos _
  have hA : 0 < A := Finset.sum_pos (fun i _ => hw i) univ_nonempty
  have hleft (i : Fin (k + 1)) : 0 < A - w i := by
    have he : (∑ j ∈ univ.erase i, w j) + w i = A := sum_erase_add _ _ (mem_univ i)
    rw [← he, add_sub_cancel_right]
    have hk' : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
    obtain ⟨j⟩ := hk'
    exact Finset.sum_pos (fun t _ => hw t) ⟨i.succAbove j, by simp⟩
  let v (i : Fin (k + 1)) := (A - w i)⁻¹
  have hvmono (i j : Fin (k + 1)) (h : z i ≤ z j) : v i ≤ v j := by
    have hwij : w i ≤ w j := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hβ)
    exact inv_anti₀ (hleft j) (sub_le_sub_left hwij A)
  have hpair (i j : Fin (k + 1)) : 0 ≤ (z i-z j)*(v i-v j) := by
    rcases le_total (z i) (z j) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (hvmono i j h))
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hvmono j i h))
  have hcov : B * (∑ i, w i * v i) ≤ A * (∑ i, w i * z i * v i) := by
    let C := ∑ i, w i * z i * v i
    let D := ∑ i, w i * v i
    have hsum : 0 ≤ ∑ i, ∑ j, (w i*w j)*((z i-z j)*(v i-v j)) :=
      sum_nonneg fun i _ => sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (hw i).le (hw j).le) (hpair i j)
    have heq : (∑ i, ∑ j, (w i*w j)*((z i-z j)*(v i-v j))) = 2*(A*C-B*D) := by
      calc
        _ = ∑ i, ∑ j,
            ((w i*z i*v i)*w j + w i*(w j*z j*v j) -
              (w i*z i)*(w j*v j) - (w i*v i)*(w j*z j)) := by
          exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
        _ = _ := by
          simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, A, B, C, D]
          ring
    rw [heq] at hsum
    linarith
  have hfull : weighted β z = B / A := by
    unfold weighted B A w
    congr 1
    exact sum_congr rfl (fun _ _ => mul_comm _ _)
  have hdel (i : Fin (k + 1)) :
      weighted β (z ∘ i.succAbove) = (B - w i * z i) / (A - w i) := by
    have ha : (∑ j : Fin k, w (i.succAbove j)) + w i = A := by
      simpa [A, add_comm] using (Fin.sum_univ_succAbove w i).symm
    have hb : (∑ j : Fin k, w (i.succAbove j) * z (i.succAbove j)) + w i * z i = B := by
      simpa [B, add_comm] using (Fin.sum_univ_succAbove (fun j => w j * z j) i).symm
    unfold weighted
    simp only [Function.comp_apply]
    simp_rw [mul_comm (z (i.succAbove _))]
    congr 1
    · exact eq_sub_of_add_eq hb
    · exact eq_sub_of_add_eq ha
  have hshift (i : Fin (k + 1)) :
      weighted β (z ∘ i.succAbove) - weighted β z =
      (w i * v i) * (B - A * z i) / A := by
    rw [hdel, hfull]
    dsimp [v]
    field_simp [hA.ne', (hleft i).ne']
    ring
  have hsum : ∑ i : Fin (k + 1), (weighted β (z ∘ i.succAbove) - weighted β z) ≤ 0 := by
    simp_rw [hshift]
    rw [← sum_div]
    apply div_nonpos_of_nonpos_of_nonneg _ hA.le
    calc
      _ = B * (∑ i, w i * v i) - A * (∑ i, w i * z i * v i) := by
        rw [mul_sum, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl (fun _ _ => by ring)
      _ ≤ 0 := sub_nonpos.mpr hcov
  rwa [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sub_nonpos] at hsum

private noncomputable abbrev law (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

private theorem weighted_integrable {k : ℕ} (hk : 0 < k) (β : ℝ) :
    Integrable (weighted β) (law k) := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  have hcoord (j : Fin k) : Integrable (fun z : Fin k → ℝ => z j) (law k) :=
    integrable_eval (μ := fun _ : Fin k => gaussianReal 0 1)
      (memLp_one_iff_integrable.mp (by simpa using (memLp_id_gaussianReal (μ := 0) (v := 1) 1)))
  have hb : Integrable (fun z : Fin k → ℝ => ∑ j, ‖z j‖) (law k) :=
    integrable_finsetSum _ fun j _ => (hcoord j).norm
  apply hb.mono' (show Measurable (weighted β) from by unfold weighted; fun_prop).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun z => by
    let w (j : Fin k) := Real.exp (β * z j)
    have hw (j : Fin k) : 0 < w j := Real.exp_pos _
    have hA : 0 < ∑ j, w j := Finset.sum_pos (fun j _ => hw j) univ_nonempty
    change ‖(∑ j, z j * w j) / (∑ j, w j)‖ ≤ ∑ j, ‖z j‖
    rw [norm_div, Real.norm_of_nonneg hA.le, div_le_iff₀ hA, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hw j).le]
    exact mul_le_mul_of_nonneg_right (single_le_sum (fun _ _ => norm_nonneg _) hj) (hw j).le

private theorem delete_measure {k : ℕ} (i : Fin (k + 1)) :
    MeasurePreserving (fun z : Fin (k + 1) → ℝ => z ∘ i.succAbove) (law (k + 1)) (law k) := by
  exact (measurePreserving_snd (μ := gaussianReal 0 1) (ν := law k)).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => gaussianReal 0 1) i)

private noncomputable def singleEnergy (k : ℕ) (β : ℝ) : ℝ :=
  ∫ z, weighted β z ∂law k

private theorem singleEnergy_mono {k : ℕ} (hk : 0 < k) {β : ℝ} (hβ : 0 ≤ β) :
    singleEnergy k β ≤ singleEnergy (k + 1) β := by
  have hint (i : Fin (k + 1)) :
      Integrable (fun z : Fin (k + 1) → ℝ => weighted β (z ∘ i.succAbove)) (law (k + 1)) :=
    (delete_measure i).integrable_comp_of_integrable (weighted_integrable hk β)
  have hid (i : Fin (k + 1)) :
      (∫ z, weighted β (z ∘ i.succAbove) ∂law (k + 1)) = singleEnergy k β := by
    rw [singleEnergy, ← (delete_measure i).map_eq, integral_map]
    · exact (delete_measure i).measurable.aemeasurable
    · rw [(delete_measure i).map_eq]
      exact (weighted_integrable hk β).aestronglyMeasurable
  have h := integral_mono (integrable_finsetSum univ fun i _ => hint i)
    ((weighted_integrable (Nat.zero_lt_succ k) β).const_mul (↑(k + 1) : ℝ))
    (deletion_average hk hβ)
  rw [integral_finsetSum _ (fun i _ => hint i), integral_const_mul] at h
  simp only [hid, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact le_of_mul_le_mul_left h (by positivity)

private theorem factor_sites {n k : ℕ} (hk : 0 < k) (β : ℝ) (z : Fin n → Fin k → ℝ) :
    (∑ j : Fin n → Fin k, energy z j * Real.exp (β * energy z j)) /
      (∑ j : Fin n → Fin k, Real.exp (β * energy z j)) = ∑ i, weighted β (z i) := by
  classical
  let w (i : Fin n) (j : Fin k) := Real.exp (β * z i j)
  let A (i : Fin n) := ∑ j, w i j
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  have hA (i) : 0 < A i :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) univ_nonempty
  have hprod (j : Fin n → Fin k) : Real.exp (β * energy z j) = ∏ i, w i (j i) := by
    rw [energy, mul_sum, Real.exp_sum]
  simp_rw [hprod]
  rw [← Fintype.prod_sum]
  have hden : 0 < ∏ i, A i := Finset.prod_pos fun i _ => hA i
  apply (div_eq_iff hden.ne').mpr
  simp_rw [energy, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  let g (t : Fin n) (j : Fin k) := if t = i then z t j * w t j else w t j
  have hpoint (j : Fin n → Fin k) : z i (j i) * ∏ t, w t (j t) = ∏ t, g t (j t) := by
    have hp := Finset.prod_erase_mul (s := univ) (fun t => w t (j t)) hi
    have hq := Finset.prod_erase_mul (s := univ) (fun t => g t (j t)) hi
    have hrest : ∏ t ∈ univ.erase i, g t (j t) = ∏ t ∈ univ.erase i, w t (j t) := by
      exact prod_congr rfl fun t ht => if_neg (mem_erase.mp ht).1
    rw [hrest, show g i (j i) = z i (j i) * w i (j i) by simp [g]] at hq
    rw [← hp, ← hq]
    ring
  simp_rw [hpoint]
  rw [← Fintype.prod_sum]
  have hp := Finset.prod_erase_mul (s := univ) A hi
  have hq := Finset.prod_erase_mul (s := univ) (fun t => ∑ j, g t j) hi
  have hrest : ∏ t ∈ univ.erase i, (∑ j, g t j) = ∏ t ∈ univ.erase i, A t := by
    exact prod_congr rfl fun t ht => sum_congr rfl fun j _ => if_neg (mem_erase.mp ht).1
  rw [hrest] at hq
  rw [← hq, ← hp]
  simp only [g, if_pos rfl, weighted]
  change _ = (∑ j, z i j * w i j) / A i * _
  field_simp [(hA i).ne']

private theorem expectedEnergy_eq {n k : ℕ} (hk : 0 < k) (β : ℝ) :
    expectedEnergy n k β = n * singleEnergy k β := by
  unfold expectedEnergy
  simp_rw [factor_sites hk]
  have hEval (i : Fin n) :
      (∫ z : Fin n → Fin k → ℝ, weighted β (z i) ∂Measure.pi (fun _ => law k)) =
        singleEnergy k β :=
    integral_comp_eval (μ := fun _ : Fin n => law k) (i := i)
      (weighted_integrable hk β).aestronglyMeasurable
  rw [integral_finsetSum _ (fun i _ => integrable_comp_eval (μ := fun _ : Fin n => law k)
    (i := i) (weighted_integrable hk β))]
  simp [hEval, nsmul_eq_mul]

end OMA.S_mo_405958

open OMA.S_mo_405958 in
theorem OMA.solution : type_of% @OMA.S_mo_405958.main := by
  intro n k _ hk β hβ
  have h : 0 < k := by omega
  rw [expectedEnergy_eq h, expectedEnergy_eq (Nat.zero_lt_succ k)]
  exact mul_le_mul_of_nonneg_left (singleEnergy_mono h hβ) (Nat.cast_nonneg n)
