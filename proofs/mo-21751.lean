import OMAStatements.S_mo_21751
import Mathlib

open TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_21751.main := by
  let φ1 : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ := Algebra.TensorProduct.lift (AlgHom.id ℝ ℂ) (AlgHom.id ℝ ℂ) (fun _ _ => Commute.all _ _)
  let φ2 : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ := Algebra.TensorProduct.lift (AlgHom.id ℝ ℂ) (Complex.conjAe : ℂ →ₐ[ℝ] ℂ) (fun _ _ => Commute.all _ _)
  have hs1 : Function.Surjective φ1 := fun z => ⟨z ⊗ₜ 1, by simp [φ1]⟩
  have hs2 : Function.Surjective φ2 := fun z => ⟨z ⊗ₜ 1, by simp [φ2]⟩
  let p1 : PrimeSpectrum (ℂ ⊗[ℝ] ℂ) := ⟨RingHom.ker φ1.toRingHom, RingHom.ker_isPrime _⟩
  let p2 : PrimeSpectrum (ℂ ⊗[ℝ] ℂ) := ⟨RingHom.ker φ2.toRingHom, RingHom.ker_isPrime _⟩
  have hne : p1 ≠ p2 := by
    intro h
    have h1 : (Complex.I ⊗ₜ[ℝ] (1 : ℂ) - (1 : ℂ) ⊗ₜ[ℝ] Complex.I) ∈ RingHom.ker φ1.toRingHom := by
      simp [φ1, RingHom.mem_ker]
    have h2 : (Complex.I ⊗ₜ[ℝ] (1 : ℂ) - (1 : ℂ) ⊗ₜ[ℝ] Complex.I) ∉ RingHom.ker φ2.toRingHom := by
      simp [φ2, RingHom.mem_ker]
    apply h2
    have hI : p1.asIdeal = p2.asIdeal := congrArg PrimeSpectrum.asIdeal h
    have h1' : (Complex.I ⊗ₜ[ℝ] (1 : ℂ) - (1 : ℂ) ⊗ₜ[ℝ] Complex.I) ∈ p1.asIdeal := h1
    rw [hI] at h1'
    exact h1'
  intro hinj
  apply hne
  apply hinj
  have key : ∀ (φ : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ) (hφ : Function.Surjective φ) (j : ℂ →ₐ[ℝ] ℂ ⊗[ℝ] ℂ), Function.Injective (φ.comp j) →
      PrimeSpectrum.comap j.toRingHom ⟨RingHom.ker φ.toRingHom, RingHom.ker_isPrime _⟩ = ⟨⊥, Ideal.bot_prime⟩ := by
    intro φ hφ j hj
    apply PrimeSpectrum.ext
    simp only [PrimeSpectrum.comap_asIdeal]
    show Ideal.comap j.toRingHom (RingHom.ker φ.toRingHom) = ⊥
    rw [RingHom.comap_ker, ← RingHom.injective_iff_ker_eq_bot]
    exact hj
  have l1 : Function.Injective (φ1.comp Algebra.TensorProduct.includeLeft) := fun a b h => by simpa [φ1] using h
  have r1 : Function.Injective (φ1.comp Algebra.TensorProduct.includeRight) := fun a b h => by simpa [φ1] using h
  have l2 : Function.Injective (φ2.comp Algebra.TensorProduct.includeLeft) := fun a b h => by simpa [φ2] using h
  have r2 : Function.Injective (φ2.comp Algebra.TensorProduct.includeRight) := fun a b h => by
    have := (by simpa [φ2] using h : (starRingEnd ℂ) a = (starRingEnd ℂ) b)
    exact (starRingEnd ℂ).injective this
  simp only [Prod.mk.injEq]
  exact ⟨(key φ1 hs1 _ l1).trans (key φ2 hs2 _ l2).symm, (key φ1 hs1 _ r1).trans (key φ2 hs2 _ r2).symm⟩
