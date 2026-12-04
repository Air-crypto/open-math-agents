import OMAStatements.S_arxiv_2311_17052
import Mathlib

namespace OMA.T2311
open OMA.S_arxiv_2311_17052 Set MeasureTheory

lemma Lval (ζ : ℝ) (h1 : ζ < 1) : L (-ζ) = 1 / (1 - ζ) := by
  unfold L
  have hc : 0 < 1 - ζ := by linarith
  have : ∀ x : ℝ, Real.exp (-(-ζ) * x) * Real.exp (-x) = (fun y => Real.exp (-y)) ((1 - ζ) * x) := by
    intro x
    simp only
    rw [← Real.exp_add]; congr 1; ring
  simp_rw [this]
  rw [integral_comp_mul_left_Ioi (fun y => Real.exp (-y)) 0 hc]
  rw [smul_eq_mul, mul_zero, integral_exp_neg_Ioi_zero]
  simp

lemma vform (lam ζ : ℝ) (h0 : 0 < ζ) (h1 : ζ < 1) : v lam ζ = lam / (1 - ζ) + 1 / ζ := by
  unfold v
  rw [Lval ζ h1]
  have : (1 - ζ) ≠ 0 := by linarith
  field_simp
  ring

lemma vdiff (lam s ζ : ℝ) (hs : s ^ 2 = lam) (h0 : 0 < ζ) (h1 : ζ < 1) :
    lam / (1 - ζ) + 1 / ζ - (1 + s) ^ 2 = (s * ζ - (1 - ζ)) ^ 2 / (ζ * (1 - ζ)) := by
  have : (1 - ζ) ≠ 0 := by linarith
  subst hs
  field_simp
  ring

lemma vanti (lam s z1 z2 : ℝ) (hs : s ^ 2 = lam) (hs0 : 0 < s) (h1 : 0 < z1) (h12 : z1 < z2)
    (h2 : z2 ≤ 1 / (1 + s)) :
    lam / (1 - z2) + 1 / z2 < lam / (1 - z1) + 1 / z1 := by
  have hz2 : z2 * (1 + s) ≤ 1 := by
    rw [le_div_iff₀ (by linarith)] at h2; exact h2
  have hz2' : z2 < 1 := by nlinarith
  have hz1' : z1 < 1 := by linarith
  have key : 0 < (1 - z1) * (1 - z2) - lam * z1 * z2 := by
    subst hs
    nlinarith [mul_pos h1 hs0, mul_pos (by linarith : 0 < z2) hs0, mul_pos h1 (by linarith : 0 < z2)]
  have e : lam / (1 - z1) + 1 / z1 - (lam / (1 - z2) + 1 / z2) =
      (z2 - z1) * ((1 - z1) * (1 - z2) - lam * z1 * z2) / (z1 * z2 * (1 - z1) * (1 - z2)) := by
    have a1 : (1 - z1) ≠ 0 := by linarith
    have a2 : (1 - z2) ≠ 0 := by linarith
    have a3 : z1 ≠ 0 := h1.ne'
    have a4 : z2 ≠ 0 := by linarith
    field_simp
    ring
  have : 0 < lam / (1 - z1) + 1 / z1 - (lam / (1 - z2) + 1 / z2) := by
    rw [e]
    apply div_pos (mul_pos (by linarith) key)
    have : 0 < 1 - z1 := by linarith
    have : 0 < 1 - z2 := by linarith
    have : 0 < z2 := by linarith
    positivity
  linarith

end OMA.T2311

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_17052.main := by
  intro lam hlam
  set s := Real.sqrt lam with hsdef
  have hs : s ^ 2 = lam := Real.sq_sqrt hlam.le
  have hs0 : 0 < s := Real.sqrt_pos.2 hlam
  have hmin : ∀ ζ ∈ Set.Ioo (0:ℝ) 1, (1 + s) ^ 2 ≤ OMA.S_arxiv_2311_17052.v lam ζ := by
    rintro ζ ⟨h0, h1⟩
    rw [OMA.T2311.vform lam ζ h0 h1]
    have := OMA.T2311.vdiff lam s ζ hs h0 h1
    have h2 : 0 ≤ (s * ζ - (1 - ζ)) ^ 2 / (ζ * (1 - ζ)) :=
      div_nonneg (sq_nonneg _) (mul_pos h0 (by linarith)).le
    linarith
  have hEq : ∀ ζ ∈ Set.Ioo (0:ℝ) 1,
      OMA.S_arxiv_2311_17052.v lam ζ = (1 + s) ^ 2 ↔ ζ = 1 / (1 + s) := by
    rintro ζ ⟨h0, h1⟩
    rw [OMA.T2311.vform lam ζ h0 h1]
    have := OMA.T2311.vdiff lam s ζ hs h0 h1
    have hd : 0 < ζ * (1 - ζ) := mul_pos h0 (by linarith)
    constructor
    · intro h
      have h2 : (s * ζ - (1 - ζ)) ^ 2 / (ζ * (1 - ζ)) = 0 := by linarith
      rw [div_eq_zero_iff] at h2
      rcases h2 with h2 | h2
      · have : s * ζ - (1 - ζ) = 0 := pow_eq_zero_iff (by norm_num) |>.1 h2
        rw [eq_div_iff (by linarith)]
        linarith
      · exact absurd h2 hd.ne'
    · intro h
      have : s * ζ - (1 - ζ) = 0 := by
        rw [h]; field_simp; ring
      have h2 : (s * ζ - (1 - ζ)) ^ 2 / (ζ * (1 - ζ)) = 0 := by rw [this]; simp
      linarith
  have hζ0 : (1 / (1 + s)) ∈ Set.Ioo (0:ℝ) 1 := by
    constructor
    · positivity
    · rw [div_lt_one (by linarith)]; linarith
  refine ⟨fun ζ hζ => OMA.T2311.vform lam ζ hζ.1 hζ.2, ⟨⟨1 / (1 + s), hζ0, (hEq _ hζ0).2 rfl⟩, ?_⟩,
    hEq, ?_⟩
  · rintro _ ⟨ζ, hζ, rfl⟩
    exact hmin ζ hζ
  · intro w hw
    set E := w - (1 + s) ^ 2 with hE
    have hE0 : 0 ≤ E := by linarith
    have hw0 : 0 < w := by nlinarith
    set c := 1 + w - lam with hc
    have hcE : c = E + 2 + 2 * s := by rw [hc, hE, ← hs]; ring
    have hD : c ^ 2 - 4 * w = E * (E + 4 * s) := by
      rw [hcE, hE]; ring
    have hD0 : 0 ≤ c ^ 2 - 4 * w := by rw [hD]; positivity
    set r := Real.sqrt (c ^ 2 - 4 * w) with hr
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hr2 : r ^ 2 = c ^ 2 - 4 * w := Real.sq_sqrt hD0
    have hcr : r < c := by nlinarith
    set z := (c - r) / (2 * w) with hz
    have hzdef : OMA.S_arxiv_2311_17052.zetaInv lam w = z := by
      simp only [OMA.S_arxiv_2311_17052.zetaInv, hz, hr, hc]
    have hzpos : 0 < z := div_pos (by linarith) (by linarith)
    have hzle : z ≤ 1 / (1 + s) := by
      rw [hz, div_le_div_iff₀ (by linarith) (by linarith)]
      have h1 : c * (1 + s) - 2 * w = (s - 1) * E := by
        rw [hcE, hE]; ring
      have h2 : r ^ 2 = E * (E + 4 * s) := by rw [hr2, hD]
      by_contra hcon
      push Not at hcon
      have h3 : r * (1 + s) < (s - 1) * E := by nlinarith
      have h4 : 0 ≤ r * (1 + s) := by positivity
      have h5 : (r * (1 + s)) ^ 2 < ((s - 1) * E) ^ 2 := by
        apply pow_lt_pow_left₀ h3 h4 (by norm_num)
      have h6 : (r * (1 + s)) ^ 2 = E * (E + 4 * s) * (1 + s) ^ 2 := by rw [mul_pow, h2]
      nlinarith [mul_nonneg hE0 hE0, mul_nonneg hE0 hs0.le, sq_nonneg (s * E), mul_nonneg (mul_nonneg hE0 hE0) hs0.le]
    have hz1 : z < 1 := lt_of_le_of_lt hzle hζ0.2
    have hquad : w * z ^ 2 - c * z + 1 = 0 := by
      have : z * (2 * w) = c - r := by rw [hz]; field_simp
      have h2w : w ≠ 0 := hw0.ne'
      have : w * z ^ 2 - c * z + 1 = (r ^ 2 - c ^ 2 + 4 * w) / (4 * w) := by
        rw [hz]; field_simp; ring
      rw [this, hr2]; ring
    have hvz : OMA.S_arxiv_2311_17052.v lam z = w := by
      rw [OMA.T2311.vform lam z hzpos hz1]
      have a1 : (1 - z) ≠ 0 := by linarith
      have a2 : z ≠ 0 := hzpos.ne'
      rw [div_add_div _ _ a1 a2, div_eq_iff (mul_ne_zero a1 a2)]
      linear_combination hquad + z * hc
    refine ⟨?_, ?_⟩
    · rw [hzdef]; exact ⟨hzpos, hzle⟩
    · intro ζ hζ
      rw [hzdef]
      have hζ1 : ζ < 1 := lt_of_le_of_lt hζ.2 hζ0.2
      constructor
      · intro hv
        rcases lt_trichotomy ζ z with h | h | h
        · have := OMA.T2311.vanti lam s ζ z hs hs0 hζ.1 h hzle
          rw [← OMA.T2311.vform lam ζ hζ.1 hζ1, ← OMA.T2311.vform lam z hzpos hz1] at this
          linarith
        · exact h
        · have := OMA.T2311.vanti lam s z ζ hs hs0 hzpos h hζ.2
          rw [← OMA.T2311.vform lam ζ hζ.1 hζ1, ← OMA.T2311.vform lam z hzpos hz1] at this
          linarith
      · intro h; rw [h]; exact hvz
