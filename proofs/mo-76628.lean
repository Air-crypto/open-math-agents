import OMAStatements.S_mo_76628
import Mathlib

namespace MO76628

lemma norm_ne_two (d : ℕ) (hd : 5 ≤ d) (z : ℤ√(-(d : ℤ))) : z.norm ≠ 2 := by
  rw [Zsqrtd.norm_def]
  intro h
  have hd' : (5 : ℤ) ≤ d := by exact_mod_cast hd
  rcases eq_or_ne z.im 0 with h0 | h0
  · rw [h0] at h
    have : z.re * z.re = 2 := by linarith
    have h1 : z.re ≤ 1 ∨ 2 ≤ z.re := by omega
    have h2 : -1 ≤ z.re ∨ z.re ≤ -2 := by omega
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> nlinarith
  · have him : 1 ≤ z.im * z.im := by
      rcases lt_or_gt_of_ne h0 with h | h <;> nlinarith
    nlinarith [mul_self_nonneg z.re]

lemma two_irred (d : ℕ) (hd : 5 ≤ d) : Irreducible (2 : ℤ√(-(d : ℤ))) := by
  have hle : -(d : ℤ) ≤ 0 := by omega
  constructor
  · intro hu
    rw [← Zsqrtd.norm_eq_one_iff' hle] at hu
    have : (2 : ℤ√(-(d : ℤ))).norm = 4 := by
      rw [Zsqrtd.norm_def]; norm_num
    rw [this] at hu; norm_num at hu
  · intro a b hab
    have hn := congrArg Zsqrtd.norm hab
    rw [Zsqrtd.norm_mul] at hn
    have h4 : (2 : ℤ√(-(d : ℤ))).norm = 4 := by rw [Zsqrtd.norm_def]; norm_num
    rw [h4] at hn
    have ha := Zsqrtd.norm_nonneg hle a
    have hb := Zsqrtd.norm_nonneg hle b
    have ha2 := norm_ne_two d hd a
    have hb2 := norm_ne_two d hd b
    have hdvd : a.norm ∣ 4 := ⟨b.norm, hn⟩
    have hapos : 0 < a.norm := by
      rcases ha.lt_or_eq with h | h
      · exact h
      · rw [← h] at hn; norm_num at hn
    have hale : a.norm ≤ 4 := Int.le_of_dvd (by norm_num) hdvd
    interval_cases h : a.norm
    · left; exact (Zsqrtd.norm_eq_one_iff' hle a).mp h
    · exact absurd rfl ha2
    · omega
    · right
      apply (Zsqrtd.norm_eq_one_iff' hle b).mp
      linarith

end MO76628

open MO76628 in
theorem OMA.solution : type_of% @OMA.S_mo_76628.main := by
  intro d hd hd4 _ hufd
  have hd5 : 5 ≤ d := by omega
  have hp : Prime (2 : ℤ√(-(d : ℤ))) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp (two_irred d hd5)
  set u : ℤ√(-(d : ℤ)) := ⟨1, 1⟩ with hu
  set v : ℤ√(-(d : ℤ)) := ⟨1, -1⟩ with hv
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (1 + d : ℤ) = 2 * k := ⟨(1 + d) / 2, by omega⟩
  have hprod : u * v = 2 * (k : ℤ√(-(d : ℤ))) := by
    ext <;> simp [hu, hv, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> omega
  have hdiv : (2 : ℤ√(-(d : ℤ))) ∣ u * v := ⟨k, hprod⟩
  rcases hp.dvd_or_dvd hdiv with ⟨c, hc⟩ | ⟨c, hc⟩
  · have := congrArg Zsqrtd.im hc
    simp [hu, Zsqrtd.im_mul] at this
    omega
  · have := congrArg Zsqrtd.im hc
    simp [hv, Zsqrtd.im_mul] at this
    omega
