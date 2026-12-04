import OMAStatements.S_mo_161931
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_161931.main := by
  intro q _ hq
  intro base twins germain both twinFraction baseFraction
  have hcard : Fintype.card (ZMod q) = q := ZMod.card q
  have hq2 : (2 : ZMod q) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hq3 : (3 : ZMod q) ≠ 0 := by
    intro h
    have : ((3 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  set h : ZMod q := -(2⁻¹) with hh
  have hgerm : ∀ x : ZMod q, 2 * x + 1 ≠ 0 ↔ x ≠ h := by
    intro x
    constructor
    · intro hx e; apply hx; rw [e, hh]; field_simp; ring
    · intro hx e; apply hx
      have : x = -(2⁻¹) := by
        field_simp
        linear_combination e
      exact this
  have hh0 : h ≠ 0 := by
    rw [hh]; simpa using hq2
  have hh2 : h ≠ -2 := by
    intro e
    rw [hh] at e
    have e2 : (2 : ZMod q)⁻¹ = 2 := by simpa using e
    have h1 := mul_inv_cancel₀ hq2
    rw [e2] at h1
    apply hq3
    linear_combination h1
  have hm2 : (-2 : ZMod q) ≠ 0 := by simpa using hq2
  have e_base : base = Finset.univ.erase 0 := by
    ext x; simp [base]
  have e_tw : twins = (Finset.univ.erase 0).erase (-2) := by
    ext x
    simp only [twins, e_base, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    have : x + 2 ≠ 0 ↔ x ≠ -2 := by rw [Ne, Ne, add_eq_zero_iff_eq_neg]
    rw [this]; tauto
  have e_ge : germain = (Finset.univ.erase 0).erase h := by
    ext x
    simp only [germain, e_base, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    rw [hgerm]; tauto
  have e_both : both = ((Finset.univ.erase 0).erase (-2)).erase h := by
    ext x
    simp only [both, e_tw, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    rw [hgerm]; tauto
  have c_base : base.card = q - 1 := by
    rw [e_base, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
  have c_tw : twins.card = q - 2 := by
    rw [e_tw, Finset.card_erase_of_mem (by simpa using hm2), Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, hcard]; omega
  have c_ge : germain.card = q - 2 := by
    rw [e_ge, Finset.card_erase_of_mem (by simpa using hh0), Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, hcard]; omega
  have c_both : both.card = q - 3 := by
    rw [e_both, Finset.card_erase_of_mem (by simp [hh2, hh0]), Finset.card_erase_of_mem (by simpa using hm2),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]; omega
  have hq5 : (5 : ℝ) ≤ q := by exact_mod_cast hq
  have hf : twinFraction = ((q : ℝ) - 3) / ((q : ℝ) - 2) := by
    show ((both.card : ℝ)) / twins.card = _
    rw [c_both, c_tw, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
  have hb : baseFraction = ((q : ℝ) - 2) / ((q : ℝ) - 1) := by
    show ((germain.card : ℝ)) / base.card = _
    rw [c_ge, c_base, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
  rw [hf, hb]
  have h2 : (q : ℝ) - 2 ≠ 0 := by linarith
  have h1 : (q : ℝ) - 1 ≠ 0 := by linarith
  refine ⟨?_, ?_⟩
  · field_simp; ring
  · rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
