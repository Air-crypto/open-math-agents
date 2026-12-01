import OMAReductions.R_oeis_a088783_R1
import Mathlib

namespace OMA.Sierpinski185

/-- A residue class supplied with a modulus and a proper divisor. -/
private def valid (p d r : ℕ) : Prop :=
  2 ≤ p ∧ p ≤ 1800 ∧ 185^d % p = 1 % p ∧ (10*185^r+1) % p = 0

private lemma covered {p d r k : ℕ} (h : valid p d r) (hk : 1 ≤ k)
    (hr : k % d = r) : ¬ Nat.Prime (10*185^k+1) := by
  rcases h with ⟨hp,hp',hm,hn⟩
  have hm' : 185^d ≡ 1 [MOD p] := hm
  have he : r+d*(k/d) = k := by
    rw [← hr]
    exact Nat.mod_add_div k d
  have hmod : 185^k ≡ 185^r [MOD p] := by
    have h := (hm'.pow (k/d)).mul_left (185^r)
    simpa only [← pow_mul, ← pow_add, he, one_pow, mul_one] using h
  have hval : 10*185^k+1 ≡ 10*185^r+1 [MOD p] := (hmod.mul_left 10).add_right 1
  change (10*185^k+1)%p = (10*185^r+1)%p at hval
  have hd : p ∣ 10*185^k+1 := Nat.dvd_of_mod_eq_zero (hval.trans hn)
  have hb : 185 ≤ 185^k := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 185) hk
  exact Nat.not_prime_of_dvd_of_lt hd hp (by omega)

/-- Further residue certificates outside the first mod-60 split. -/
theorem additional_classes {k : ℕ} (hk : 1 ≤ k)
    (h : k%18=4 ∨ k%46=14 ∨ k%52=22 ∨ k%58=46 ∨ k%88=6 ∨ k%51=12) :
    ¬ Nat.Prime (10*185^k+1) := by
  rcases h with h|h|h|h|h|h
  · exact covered (p := 19) (by unfold valid; decide +kernel) hk h
  · exact covered (p := 47) (by unfold valid; decide +kernel) hk h
  · exact covered (p := 53) (by unfold valid; decide +kernel) hk h
  · exact covered (p := 59) (by unfold valid; decide +kernel) hk h
  · exact covered (p := 89) (by unfold valid; decide +kernel) hk h
  · exact covered (p := 103) (by unfold valid; decide +kernel) hk h

end OMA.Sierpinski185

theorem OMA.solution : OMA.R_oeis_a088783_R1.H1 := by
  intro k hk hc
  rcases hc with h|h|h|h
  · exact OMA.Sierpinski185.covered (p := 3) (by unfold OMA.Sierpinski185.valid; decide +kernel) hk h
  · exact OMA.Sierpinski185.covered (p := 11) (by unfold OMA.Sierpinski185.valid; decide +kernel) hk h
  · exact OMA.Sierpinski185.covered (p := 13) (by unfold OMA.Sierpinski185.valid; decide +kernel) hk h
  · exact OMA.Sierpinski185.covered (p := 41) (by unfold OMA.Sierpinski185.valid; decide +kernel) hk h
