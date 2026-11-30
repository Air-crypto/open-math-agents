import OMAStatements.S_mo_295822
import Mathlib

namespace CubicConjugateVectors

open OMA.S_mo_295822

private theorem not_proportional {K : Type*} [Field K] [Algebra ℚ K]
    (σ : K ≃ₐ[ℚ] K) (v : Fin 3 → K) (h₀ : v 0 = 1)
    (h₁ : σ (v 1) ≠ v 1) : ¬ ProportionalToRational v := by
  rintro ⟨c, r, hr⟩
  have hz : algebraMap ℚ K (r 0) ≠ 0 := by
    intro he
    have hh := hr 0
    rw [h₀, he, mul_zero] at hh
    exact one_ne_zero hh
  have hc : σ c = c := by
    apply mul_right_cancel₀ hz
    calc
      σ c * algebraMap ℚ K (r 0) = σ (c * algebraMap ℚ K (r 0)) := by simp
      _ = σ (v 0) := by rw [hr 0]
      _ = v 0 := by simp [h₀]
      _ = c * algebraMap ℚ K (r 0) := hr 0
  apply h₁
  rw [hr 1, map_mul, σ.commutes, hc]

end CubicConjugateVectors

open CubicConjugateVectors OMA.S_mo_295822 in
theorem OMA.solution : type_of% @OMA.S_mo_295822.main := by
  intro K _ _ _ _ hK
  classical
  have hcard : Nat.card (K ≃ₐ[ℚ] K) = 3 := (IsGalois.card_aut_eq_finrank ℚ K).trans hK
  letI : Fintype (K ≃ₐ[ℚ] K) := Fintype.ofFinite _
  letI : Nontrivial (K ≃ₐ[ℚ] K) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [← Nat.card_eq_fintype_card, hcard]
    decide)
  obtain ⟨σ, hσ⟩ := exists_ne (1 : K ≃ₐ[ℚ] K)
  have hσcube : σ ^ 3 = 1 := hcard ▸ (pow_card_eq_one' (x := σ))
  have hcycle (u : K) : σ (σ (σ u)) = u := by
    have h := congrArg (fun τ : K ≃ₐ[ℚ] K => τ u) hσcube
    simpa [pow_succ] using h
  obtain ⟨a, ha⟩ : ∃ a : K, σ a ≠ a := by
    by_contra! h
    exact hσ (AlgEquiv.ext h)
  let w := a * σ a
  let b := w - σ w + σ (σ w)
  have hb : σ b + b = 2 * w := by
    dsimp [b]
    rw [map_add, map_sub, hcycle]
    ring
  let y : Fin 3 → K := ![1, 2 * a, b]
  let x : Fin 3 → K := fun i => σ (y i)
  have hy₀ : y 0 = 1 := rfl
  have hy₁ : y 1 = 2 * a := rfl
  have hy₂ : y 2 = b := rfl
  have hyMove : σ (y 1) ≠ y 1 := by
    rw [hy₁, map_mul, map_ofNat]
    intro h
    have htwo : (2 : K) ≠ 0 := by
      simpa using (algebraMap ℚ K).injective.ne (by norm_num : (2 : ℚ) ≠ 0)
    exact ha (mul_left_cancel₀ htwo h)
  refine ⟨σ, hσ, x, y, fun _ => rfl, ?_, ?_, not_proportional σ y hy₀ hyMove⟩
  · dsimp [x]
    rw [hy₀, hy₁, hy₂, map_one, map_mul, map_ofNat]
    have hz := congrArg (fun z : K => 2 * z) hb
    dsimp [w] at hz
    linear_combination hz
  · apply not_proportional σ x
    · simp [x, hy₀]
    · exact fun h => hyMove (σ.injective h)
