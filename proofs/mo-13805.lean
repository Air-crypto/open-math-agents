import OMAStatements.S_mo_13805
import Mathlib

namespace HS13805

open ArithmeticFunction

lemma sum_moeb (k : ℕ) (hk : 0 < k) :
    ∑ d ∈ k.divisors, (moebius d : ℤ) = if k = 1 then 1 else 0 := by
  have h := coe_mul_zeta_apply (f := (moebius : ArithmeticFunction ℤ)) (x := k)
  rw [← h, moebius_mul_coe_zeta]
  simp [one_apply]

lemma reindex {R : Type} [AddCommMonoid R] (g : ℕ) (φ : ℕ → ℕ → R) :
    ∑ d ∈ g.divisors, ∑ e ∈ (g / d).divisors, φ d e =
      ∑ k ∈ g.divisors, ∑ d ∈ k.divisors, φ d (k / d) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p => (⟨p.1 * p.2, p.1⟩ : Σ _ : ℕ, ℕ)) (fun p => (⟨p.2, p.1 / p.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d, e⟩ h
    simp only [Finset.mem_sigma, Nat.mem_divisors] at h ⊢
    obtain ⟨⟨hd, hg⟩, he, hge⟩ := h
    have hd0 : d ≠ 0 := by rintro rfl; simp at hd; exact hg hd
    have he0 : e ≠ 0 := fun h0 => hge (by rw [h0] at he; exact zero_dvd_iff.mp he)
    refine ⟨⟨(Nat.dvd_div_iff_mul_dvd hd).mp he, hg⟩, Dvd.intro _ rfl, mul_ne_zero hd0 he0⟩
  · rintro ⟨k, d⟩ h
    simp only [Finset.mem_sigma, Nat.mem_divisors] at h ⊢
    obtain ⟨⟨hk, hg⟩, hd, hk0⟩ := h
    have hdg : d ∣ g := hd.trans hk
    have hd0 : d ≠ 0 := by rintro rfl; simp at hd; exact hk0 hd
    refine ⟨⟨hdg, hg⟩, ?_, ?_⟩
    · rw [Nat.dvd_div_iff_mul_dvd hdg, Nat.mul_div_cancel' hd]; exact hk
    · exact (Nat.div_ne_zero_iff_of_dvd hdg).mpr ⟨hg, hd0⟩ |> fun h => by simpa using h
  · rintro ⟨d, e⟩ h
    simp only [Finset.mem_sigma, Nat.mem_divisors] at h
    obtain ⟨⟨hd, hg⟩, he, hge⟩ := h
    have hd0 : d ≠ 0 := by rintro rfl; simp at hd; exact hg hd
    simp [Nat.mul_div_cancel_left e (Nat.pos_of_ne_zero hd0)]
  · rintro ⟨k, d⟩ h
    simp only [Finset.mem_sigma, Nat.mem_divisors] at h
    obtain ⟨⟨hk, hg⟩, hd, hk0⟩ := h
    simp [Nat.mul_div_cancel' hd]
  · rintro ⟨d, e⟩ h
    simp only [Finset.mem_sigma, Nat.mem_divisors] at h
    obtain ⟨⟨hd, hg⟩, he, hge⟩ := h
    have hd0 : d ≠ 0 := by rintro rfl; simp at hd; exact hg hd
    simp [Nat.mul_div_cancel_left e (Nat.pos_of_ne_zero hd0)]

end HS13805

theorem OMA.solution : type_of% @OMA.S_mo_13805.main := by
  intro R _ T H m n hm hn
  set g := Nat.gcd m n with hgdef
  have hg : 0 < g := Nat.gcd_pos_of_pos_left n hm
  set F : ℕ → R := fun k => T (m * n / k ^ 2) with hF
  have step1 : ∀ d ∈ g.divisors, T (m / d) * T (n / d) = ∑ e ∈ (g / d).divisors, F (d * e) := by
    intro d hd
    have hdg : d ∣ g := (Nat.mem_divisors.mp hd).1
    have hdm : d ∣ m := hdg.trans (Nat.gcd_dvd_left m n)
    have hdn : d ∣ n := hdg.trans (Nat.gcd_dvd_right m n)
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdg hg
    have h1 := H (m / d) (n / d) (Nat.div_pos (Nat.le_of_dvd hm hdm) hd0) (Nat.div_pos (Nat.le_of_dvd hn hdn) hd0)
    rw [h1, Nat.gcd_div hdm hdn]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [hF]
    rw [Nat.div_mul_div_comm hdm hdn, Nat.div_div_eq_div_mul, show d * d * e ^ 2 = (d * e) ^ 2 by ring]
  have step2 : ∑ d ∈ g.divisors, ((ArithmeticFunction.moebius d : ℤ) : R) * (T (m / d) * T (n / d))
      = ∑ d ∈ g.divisors, ∑ e ∈ (g / d).divisors, ((ArithmeticFunction.moebius d : ℤ) : R) * F (d * e) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [step1 d hd, Finset.mul_sum]
  rw [step2, HS13805.reindex g (fun d e => ((ArithmeticFunction.moebius d : ℤ) : R) * F (d * e))]
  have step3 : ∀ k ∈ g.divisors, ∑ d ∈ k.divisors, ((ArithmeticFunction.moebius d : ℤ) : R) * F (d * (k / d))
      = if k = 1 then F 1 else 0 := by
    intro k hk
    have hk0 : 0 < k := Nat.pos_of_mem_divisors hk
    have : ∀ d ∈ k.divisors, ((ArithmeticFunction.moebius d : ℤ) : R) * F (d * (k / d)) =
        ((ArithmeticFunction.moebius d : ℤ) : R) * F k := fun d hd => by
      rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul]
    have := HS13805.sum_moeb k hk0
    have h2 : ∑ d ∈ k.divisors, ((ArithmeticFunction.moebius d : ℤ) : R) = if k = 1 then 1 else 0 := by
      rw [← Int.cast_sum, this]; split_ifs <;> simp
    rw [h2]
    split_ifs with h
    · subst h; simp
    · simp
  rw [Finset.sum_congr rfl step3, Finset.sum_ite_eq' ]
  simp [hF, Nat.one_mem_divisors.mpr hg.ne']
