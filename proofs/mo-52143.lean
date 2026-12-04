import OMAStatements.S_mo_52143
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_52143.main := by
  intro d₁ d₂ c h1 h2
  have hd : d₁ + d₂ ≠ 0 := by positivity
  have key : ∀ (a x : ℝ), HasDerivAt (fun t : ℝ => c * (t^2 + a - 1) / (2*(d₁+d₂))) (c*x/(d₁+d₂)) x := by
    intro a x
    have := ((((hasDerivAt_pow 2 x).add_const a).sub_const 1).const_mul c).div_const (2*(d₁+d₂))
    refine this.congr_deriv ?_
    simp only [Nat.cast_ofNat]
    field_simp
    ring
  refine ⟨fun x y => ⟨?_, ?_⟩, fun x y => ⟨?_, ?_, ?_⟩, fun x y h => ?_⟩
  · simpa using key (y^2) x
  · have := key (x^2) y
    simpa [add_comm] using this
  · field_simp
  · simpa using ((hasDerivAt_id x).const_mul c).div_const (d₁+d₂)
  · simpa using ((hasDerivAt_id y).const_mul c).div_const (d₁+d₂)
  · show c * (x^2 + y^2 - 1) / (2*(d₁+d₂)) = 0
    rw [h]; simp
