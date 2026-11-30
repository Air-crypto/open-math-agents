import OMAStatements.S_oeis_a327597
import Mathlib

/-!
Parity rules out adjacent odd terms. Whenever an odd term is followed
by a larger even one, the next numerator has an even reduction divisor.
The parity transitions and the formula after an equality force a
strict decrease in every window of five steps. The initial four steps
show that five is optimal.
-/

open Filter

namespace NumeratorParity

open OMA.S_oeis_a327597

private def step (x y : ℕ) : ℕ := (x+y+1)/Nat.gcd (x+y+1) y

private theorem term_step (n : ℕ) : term (n+2) = step (term n) (term (n+1)) := by
  rw [term]
  unfold step
  rw [Nat.add_comm (term n)]

private theorem step_mul_gcd (x y : ℕ) : step x y * Nat.gcd (x+y+1) y = x+y+1 :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)

private theorem step_even_of_even_odd {x y : ℕ} (hx : Even x) (hy : ¬ Even y) :
    Even (step x y) := by
  have hu : Even (x+y+1) := by simp [Nat.even_add_one, Nat.even_add, hx, hy]
  have hg : ¬ Even (Nat.gcd (x+y+1) y) :=
    fun h => hy (Even.trans_dvd h (Nat.gcd_dvd_right _ _))
  have hh := hu
  rw [← step_mul_gcd, Nat.even_mul] at hh
  exact hh.resolve_right hg

private theorem step_odd_of_even_even {x y : ℕ} (hx : Even x) (hy : Even y) :
    ¬ Even (step x y) := by
  have hu : ¬ Even (x+y+1) := by simp [Nat.even_add_one, Nat.even_add, hx, hy]
  rw [← step_mul_gcd, Nat.even_mul] at hu
  exact fun h => hu (.inl h)

private theorem step_double_le {x y : ℕ} (hx : ¬ Even x) (hy : Even y) :
    2 * step x y ≤ x+y+1 := by
  have hu : Even (x+y+1) := by simp [Nat.even_add_one, Nat.even_add, hx, hy]
  have hg : 2 ∣ Nat.gcd (x+y+1) y := Nat.dvd_gcd hu.two_dvd hy.two_dvd
  have hpos : 0 < Nat.gcd (x+y+1) y := Nat.gcd_pos_of_pos_left _ (by omega)
  have htwo := Nat.le_of_dvd hpos hg
  have hmul := step_mul_gcd x y
  have hl := Nat.mul_le_mul_left (step x y) htwo
  omega

private theorem adjacent_even (n : ℕ) : Even (term n) ∨ Even (term (n+1)) := by
  induction n with
  | zero => right; decide
  | succ n ih =>
    by_cases hy : Even (term (n+1))
    · exact .inl hy
    · exact .inr (term_step n ▸ step_even_of_even_odd (ih.resolve_right hy) hy)

private theorem term_positive (n : ℕ) : 0 < term n := by
  obtain rfl|n := n
  · decide
  obtain rfl|n := n
  · decide
  change 0 < term (n+2)
  rw [term_step]
  have := step_mul_gcd (term n) (term (n+1))
  by_contra! hz
  rw [show step (term n) (term (n+1)) = 0 by omega, zero_mul] at this
  omega

private theorem step_eq_self_pair (x : ℕ) : step x x = 2*x+1 := by
  have hd : Nat.gcd (x+x+1) x = 1 := by
    have ha := Nat.gcd_dvd_left (x+x+1) x
    have hb := Nat.gcd_dvd_right (x+x+1) x
    have hc := Nat.dvd_sub ha (dvd_add hb hb)
    have hd : x+x+1-(x+x)=1 := by omega
    rw [hd] at hc
    exact Nat.dvd_one.mp hc
  simp [step,hd,two_mul]

private theorem step_after_equal (x : ℕ) : step x (2*x+1) = 3*x+2 := by
  let y := 2*x+1
  let d := Nat.gcd (x+y+1) y
  have ha : d ∣ x+y+1 := Nat.gcd_dvd_left _ _
  have hb : d ∣ y := Nat.gcd_dvd_right _ _
  have hc : d ∣ x+1 := by
    have H := Nat.dvd_sub ha hb
    rw [show x+y+1-y=x+1 by omega] at H
    exact H
  have H := Nat.dvd_sub (dvd_add hc hc) hb
  rw [show (x+1)+(x+1)-y=1 by dsimp [y]; omega] at H
  have hd := Nat.dvd_one.mp H
  change (x+y+1)/d = _
  simp [hd,y]
  omega

private theorem unreduced_of_ascent {x y : ℕ} (hxy : x ≤ y)
    (hz : y < step x y) : step x y = x+y+1 := by
  let d := Nat.gcd (x+y+1) y
  have hpos : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  have hg := step_mul_gcd x y
  change step x y * d = x+y+1 at hg
  have hd : d = 1 := by
    by_contra hn
    have H := Nat.mul_le_mul_left (step x y) (show 2 ≤ d by omega)
    omega
  simpa [hd] using hg

private theorem decrease_after_equal {m : ℕ} (he : term (m+1) = term m) :
    term (m+4) < term (m+3) := by
  let x := term m
  have hx : 0 < x := term_positive m
  have hx2 : Even x := by
    obtain H|H := adjacent_even m
    · exact H
    · simpa only [he] using H
  have h₂ : term (m+2) = 2*x+1 := by rw [term_step,he]; exact step_eq_self_pair x
  have h₃ : term (m+3) = 3*x+2 := by
    rw [show m+3=(m+1)+2 by omega,term_step,show m+1+1=m+2 by omega,he,h₂]
    exact step_after_equal x
  have hz : ¬ Even (term (m+2)) := by
    rw [h₂,Nat.even_add_one]
    exact fun H => H ((even_iff_two_dvd).2 (dvd_mul_right _ _))
  have hw : Even (term (m+3)) := by
    rw [show m+3=(m+1)+2 by omega,term_step]
    exact step_even_of_even_odd (he ▸ hx2) hz
  rw [show m+4=(m+2)+2 by omega,term_step,show m+2+1=m+3 by omega]
  have := step_double_le hz hw
  omega

private theorem drop_of_even_odd {n : ℕ} (hx : Even (term n)) (hy : ¬ Even (term (n+1)))
    (hxy : term n ≤ term (n+1)) (hyz : term (n+1) ≤ term (n+2)) :
    term (n+3) < term (n+2) := by
  have hz : Even (term (n+2)) := by rw [term_step]; exact step_even_of_even_odd hx hy
  have hyz' : term (n+1) < term (n+2) :=
    lt_of_le_of_ne hyz fun h => hy (h.symm ▸ hz)
  have h := unreduced_of_ascent hxy (term_step n ▸ hyz')
  rw [← term_step] at h
  rw [show n+3=(n+1)+2 by omega,term_step,show n+1+1=n+2 by omega]
  have := step_double_le hy hz
  have := term_positive n
  omega

/-- Every five consecutive steps include a strict decrease. -/
theorem within_five_decrease (n : ℕ) :
    ∃ m ∈ Finset.Icc n (n+4), term (m+1) < term m := by
  by_contra! h
  have h0 := h n (Finset.mem_Icc.mpr (by omega))
  have h1 := h (n+1) (Finset.mem_Icc.mpr (by omega))
  have h2 := h (n+2) (Finset.mem_Icc.mpr (by omega))
  have h3 := h (n+3) (Finset.mem_Icc.mpr (by omega))
  have h4 := h (n+4) (Finset.mem_Icc.mpr (by omega))
  change term (n+1) ≤ term (n+2) at h1
  change term (n+2) ≤ term (n+3) at h2
  change term (n+3) ≤ term (n+4) at h3
  change term (n+4) ≤ term (n+5) at h4
  by_cases hx : Even (term n)
  · by_cases hy : Even (term (n+1))
    · have hz : ¬ Even (term (n+2)) := by rw [term_step]; exact step_odd_of_even_even hx hy
      have H : term (n+4) < term (n+3) := drop_of_even_odd hy hz h1 h2
      exact (not_lt_of_ge h3) H
    · have H := drop_of_even_odd hx hy h0 h1
      exact (not_lt_of_ge h2) H
  · have hy := (adjacent_even n).resolve_left hx
    have hxy : term n < term (n+1) := lt_of_le_of_ne h0 fun he => hx (he.symm ▸ hy)
    have H := step_double_le hx hy
    rw [← term_step] at H
    have he : term (n+2) = term (n+1) := by omega
    have H' : term (n+5) < term (n+4) := decrease_after_equal (m:=n+1) he
    exact (not_lt_of_ge h4) H'

/-- The bound of five steps is attained at the initial terms. -/
theorem initial_four_nondecreasing : ∀ m : Fin 4, term m.val ≤ term (m.val+1) := by
  decide

end NumeratorParity

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a327597.main) := by
  intro h
  obtain ⟨n, hn⟩ := eventually_atTop.mp h.1
  obtain ⟨m, hm, hlt⟩ := NumeratorParity.within_five_decrease n
  have H := (hn m (Finset.mem_Icc.mp hm).1).1
  unfold OMA.S_oeis_a327597.ratio at H
  have hlt' : (OMA.S_oeis_a327597.term (m+1):ℝ) < OMA.S_oeis_a327597.term m := by
    exact_mod_cast hlt
  have hnneg : 0 ≤ (OMA.S_oeis_a327597.term (m+1):ℝ) + OMA.S_oeis_a327597.term m := by
    positivity
  have hnpos := div_nonpos_of_nonneg_of_nonpos hnneg (sub_nonpos.mpr hlt'.le)
  linarith
