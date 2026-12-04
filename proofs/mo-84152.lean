import OMAStatements.S_mo_84152
import Mathlib

namespace OMA.T84152

lemma descent (q : ℕ) (hq : q.Prime) (a : ℤ) (ha : ¬ ∃ t : ZMod q, t ^ 2 = (a : ZMod q)) :
    ∀ n : ℕ, 0 < n → ∀ k m : ℤ, k ^ 2 = q * m ^ 2 + a * (n : ℤ) ^ 2 → False := by
  haveI := Fact.mk hq
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn k m h
    have hz : (k : ZMod q) ^ 2 = (a : ZMod q) * (n : ZMod q) ^ 2 := by
      have := congrArg (fun z : ℤ => (z : ZMod q)) h
      simpa using this
    by_cases hn0 : (n : ZMod q) = 0
    · have hqn : q ∣ n := (ZMod.natCast_eq_zero_iff n q).1 hn0
      have hk0 : (k : ZMod q) = 0 := by
        rw [hn0] at hz; simpa using hz
      have hqk : (q : ℤ) ∣ k := (ZMod.intCast_zmod_eq_zero_iff_dvd k q).1 hk0
      obtain ⟨n', rfl⟩ := hqn
      obtain ⟨k', rfl⟩ := hqk
      have hqpos : 0 < q := hq.pos
      have h2 : (q : ℤ) * k' ^ 2 = m ^ 2 + a * q * (n' : ℤ) ^ 2 := by
        have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
        apply mul_left_cancel₀ hq0
        push_cast at h
        linear_combination h
      have hm : (q : ℤ) ∣ m ^ 2 := ⟨k' ^ 2 - a * n' ^ 2, by linear_combination -h2⟩
      have hm' : (q : ℤ) ∣ m := by
        have : Prime (q : ℤ) := Nat.prime_iff_prime_int.1 hq
        exact this.dvd_of_dvd_pow hm
      obtain ⟨m', rfl⟩ := hm'
      have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
      have h3 : k' ^ 2 = q * m' ^ 2 + a * (n' : ℤ) ^ 2 := by
        apply mul_left_cancel₀ hq0
        linear_combination h2
      have hn'pos : 0 < n' := by
        rcases Nat.eq_zero_or_pos n' with h0 | h0
        · subst h0; simp at hn
        · exact h0
      exact ih n' (by nlinarith [hq.two_le]) hn'pos k' m' h3
    · apply ha
      refine ⟨(k : ZMod q) / n, ?_⟩
      rw [div_pow, hz]
      field_simp

end OMA.T84152

theorem OMA.solution : type_of% @OMA.S_mo_84152.main := by
  intro q a hq ha
  have key : ∀ x y : ℚ, y ^ 2 = q * x ^ 2 + a → False := by
    intro x y h
    have hxd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
    have hyd : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_nz
    have hx := Rat.num_div_den x
    have hy := Rat.num_div_den y
    apply OMA.T84152.descent q hq a ha (x.den * y.den) (Nat.mul_pos x.den_pos y.den_pos)
      (y.num * x.den) (x.num * y.den)
    have : ((y.num * x.den : ℤ) : ℚ) ^ 2 = q * ((x.num * y.den : ℤ) : ℚ) ^ 2 + a * ((((x.den * y.den : ℕ) : ℤ)) : ℚ) ^ 2 := by
      push_cast
      rw [← hx, ← hy] at h
      field_simp at h
      linear_combination h
    exact_mod_cast this
  refine ⟨?_, ?_⟩
  · rintro ⟨x, y, h⟩; exact key x y h
  · rintro ⟨x, y, h⟩; exact key (x ^ 2) y (by rw [h]; ring)
