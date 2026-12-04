import OMAStatements.S_mo_471711
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_471711.main := by
  intro K _ x₁ y₁ z₁ x₂ y₂ z₂ hx1 hy1 hx2 hy2 hA hC
  dsimp only
  have cl : ∀ (a b : K), a ≠ 0 → a * (a⁻¹ * b) = b := fun a b h => mul_inv_cancel_left₀ h b
  obtain ⟨u, hu⟩ : ∃ u : K, u = -((y₂⁻¹ * x₂ - y₁⁻¹ * x₁)⁻¹ * (y₂⁻¹ * z₂ - y₁⁻¹ * z₁)) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : K, v = -((x₂⁻¹ * y₂ - x₁⁻¹ * y₁)⁻¹ * (x₂⁻¹ * z₂ - x₁⁻¹ * z₁)) := ⟨_, rfl⟩
  rw [← hu, ← hv]
  have hAu : (y₂⁻¹ * x₂ - y₁⁻¹ * x₁) * u = -(y₂⁻¹ * z₂ - y₁⁻¹ * z₁) := by
    rw [hu, mul_neg, mul_inv_cancel_left₀ hA]
  obtain ⟨v1, hv1⟩ : ∃ v1 : K, v1 = -(y₁⁻¹ * z₁) - (y₁⁻¹ * x₁) * u := ⟨_, rfl⟩
  have E1 : y₁ * v1 = -z₁ - x₁ * u := by
    rw [hv1, mul_sub, mul_neg, cl y₁ z₁ hy1, ← mul_assoc, cl y₁ x₁ hy1]
  have hv1' : v1 = -((y₂⁻¹ * x₂) * u) - y₂⁻¹ * z₂ := by
    rw [sub_mul] at hAu
    have hP : (y₂⁻¹ * x₂) * u = -(y₂⁻¹ * z₂ - y₁⁻¹ * z₁) + (y₁⁻¹ * x₁) * u := sub_eq_iff_eq_add.1 hAu
    rw [hv1, hP]; abel
  have E2 : y₂ * v1 = -z₂ - x₂ * u := by
    rw [hv1', mul_sub, mul_neg, ← mul_assoc, cl y₂ x₂ hy2, cl y₂ z₂ hy2]; abel
  have F1 : x₁⁻¹ * (y₁ * v1) = -(x₁⁻¹ * z₁) - u := by
    rw [E1, mul_sub, mul_neg, ← mul_assoc, inv_mul_cancel₀ hx1, one_mul]
  have F2 : x₂⁻¹ * (y₂ * v1) = -(x₂⁻¹ * z₂) - u := by
    rw [E2, mul_sub, mul_neg, ← mul_assoc, inv_mul_cancel₀ hx2, one_mul]
  have hCv : (x₂⁻¹ * y₂ - x₁⁻¹ * y₁) * v1 = -(x₂⁻¹ * z₂ - x₁⁻¹ * z₁) := by
    rw [sub_mul, mul_assoc, mul_assoc, F1, F2]; abel
  have hvv : v = v1 := by
    rw [hv]
    have : v1 = (x₂⁻¹ * y₂ - x₁⁻¹ * y₁)⁻¹ * ((x₂⁻¹ * y₂ - x₁⁻¹ * y₁) * v1) := by
      rw [inv_mul_cancel_left₀ hC]
    rw [this, hCv, mul_neg]
  rw [hvv]
  refine ⟨?_, ?_⟩
  · rw [mul_one, E1]; abel
  · rw [mul_one, E2]; abel
