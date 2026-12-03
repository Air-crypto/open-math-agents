import OMAStatements.S_mo_344658
import Mathlib

open OMA.S_mo_344658

namespace HS344

lemma term_le (ε y p q Z : ℝ) (hε : 0 < ε) (hp : 0 ≤ p) (hq : 0 < q) (hZ : 0 < Z)
    (hqy : Real.log q = y / ε - Real.log Z) :
    p * y - ε * (p * Real.log p) ≤ ε * Real.log Z * p + ε * (q - p) := by
  rcases hp.eq_or_lt with rfl | hp'
  · simp; positivity
  · have h1 : Real.log (q / p) ≤ q / p - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hq.ne' hp'.ne', hqy] at h1
    have h2 : p * (y / ε - Real.log Z - Real.log p) ≤ p * (q / p - 1) := mul_le_mul_of_nonneg_left h1 hp
    have h3 : p * (q / p - 1) = q - p := by field_simp
    rw [h3] at h2
    have h4 : ε * (p * (y / ε - Real.log Z - Real.log p)) ≤ ε * (q - p) := mul_le_mul_of_nonneg_left h2 hε.le
    have h5 : ε * (p * (y / ε - Real.log Z - Real.log p)) = p * y - ε * Real.log Z * p - ε * (p * Real.log p) := by
      field_simp
    linarith

lemma formula {ι : Type} [Fintype ι] [Nonempty ι] (ε : ℝ) (hε : 0 < ε) (y : ι → ℝ) :
    entropyConjugate ε y = ε * Real.log (∑ i, Real.exp (y i / ε)) := by
  set Z : ℝ := ∑ i, Real.exp (y i / ε) with hZ
  have hZpos : 0 < Z := Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  let q : ι → ℝ := fun i => Real.exp (y i / ε) / Z
  have hqpos : ∀ i, 0 < q i := fun i => div_pos (Real.exp_pos _) hZpos
  have hqlog : ∀ i, Real.log (q i) = y i / ε - Real.log Z := fun i => by
    simp only [q]; rw [Real.log_div (Real.exp_pos _).ne' hZpos.ne', Real.log_exp]
  have hqsum : ∑ i, q i = 1 := by
    simp only [q]; rw [← Finset.sum_div, ← hZ, div_self hZpos.ne']
  have hqmem : q ∈ stdSimplex ℝ ι := ⟨fun i => (hqpos i).le, hqsum⟩
  have hub : ∀ p ∈ stdSimplex ℝ ι, entropyValue ε y p ≤ ε * Real.log Z := by
    intro p hp
    have : entropyValue ε y p ≤ ∑ i, (ε * Real.log Z * p i + ε * (q i - p i)) := by
      unfold entropyValue
      exact Finset.sum_le_sum fun i _ => term_le ε (y i) (p i) (q i) Z hε (hp.1 i) (hqpos i) hZpos (hqlog i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, hqsum, hp.2] at this
    linarith
  have hat : entropyValue ε y q = ε * Real.log Z := by
    unfold entropyValue
    have : ∀ i, q i * y i - ε * (q i * Real.log (q i)) = ε * Real.log Z * q i := by
      intro i
      rw [hqlog i]; field_simp; ring
    rw [Finset.sum_congr rfl (fun i _ => this i), ← Finset.mul_sum, hqsum, mul_one]
  unfold entropyConjugate
  exact IsGreatest.csSup_eq ⟨⟨q, hqmem, hat⟩, by rintro _ ⟨p, hp, rfl⟩; exact hub p hp⟩

end HS344

theorem OMA.solution : type_of% @OMA.S_mo_344658.main := by
  intro ι _ _ ε hε
  refine ⟨fun y => HS344.formula ε hε y, ?_⟩
  have : entropyConjugate (ι := ι) ε = fun y => ε * Real.log (∑ i, Real.exp (y i / ε)) :=
    funext fun y => HS344.formula ε hε y
  rw [this]
  refine contDiff_const.mul (ContDiff.log ?_ ?_)
  · refine ContDiff.sum fun i _ => ?_
    exact Real.contDiff_exp.comp ((contDiff_apply ℝ ℝ i).div_const ε)
  · intro y
    exact (Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty).ne'
