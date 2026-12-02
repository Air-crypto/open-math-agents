import OMAStatements.S_mo_338208
import Mathlib

namespace OMA.H338208

open OMA.S_mo_338208

lemma range_rowStep {n : ℕ} (P : V n →ₗ[ℝ] V n) (a : V n →ₗ[ℝ] ℝ) :
    LinearMap.range (rowStep P a) = LinearMap.range P ⊓ LinearMap.ker a := by
  classical
  unfold rowStep
  split_ifs with h
  · set i := h.choose with hi
    have hne : a (P (Pi.basisFun ℝ (Fin n) i)) ≠ 0 := h.choose_spec
    set u := P (Pi.basisFun ℝ (Fin n) i) with hu
    have key : ∀ z, (P - ((a u)⁻¹ • (a.comp P)).smulRight u) z = P z - ((a u)⁻¹ * a (P z)) • u := by
      intro z; simp [LinearMap.smulRight_apply]
    ext x
    simp only [LinearMap.mem_range, Submodule.mem_inf, LinearMap.mem_ker]
    constructor
    · rintro ⟨z, rfl⟩
      rw [key]
      refine ⟨⟨z - ((a u)⁻¹ * a (P z)) • (Pi.basisFun ℝ (Fin n) i), ?_⟩, ?_⟩
      · simp [hu, map_sub, map_smul]
      · simp only [map_sub, map_smul, smul_eq_mul]
        field_simp
        ring
    · rintro ⟨⟨z, rfl⟩, hz⟩
      refine ⟨z, ?_⟩
      rw [key, hz]; simp
  · push Not at h
    ext x
    simp only [LinearMap.mem_range, Submodule.mem_inf, LinearMap.mem_ker]
    constructor
    · intro hx
      refine ⟨hx, ?_⟩
      obtain ⟨z, rfl⟩ := hx
      have : P z = ∑ i, z i • P (Pi.basisFun ℝ (Fin n) i) := by
        conv_lhs => rw [← (Pi.basisFun ℝ (Fin n)).sum_repr z]
        simp [map_sum, map_smul]
      rw [this, map_sum]
      exact Finset.sum_eq_zero (fun i _ => by rw [map_smul, h i]; simp)
    · exact fun hx => hx.1

lemma range_foldl {n : ℕ} (rows : List (V n →ₗ[ℝ] ℝ)) (P : V n →ₗ[ℝ] V n) :
    LinearMap.range (rows.foldl rowStep P) =
      LinearMap.range P ⊓ ⨅ a : {a // a ∈ rows}, LinearMap.ker a.val := by
  induction rows generalizing P with
  | nil => simp
  | cons b rest ih =>
    rw [List.foldl_cons, ih, range_rowStep]
    ext x
    simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall, List.mem_cons]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, fun a ha => by rcases ha with rfl | ha; exact h2; exact h3 a ha⟩
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, h3 b (Or.inl rfl)⟩, fun a ha => h3 a (Or.inr ha)⟩

theorem sol :
    ∀ (n : ℕ) (rows : List (V n →ₗ[ℝ] ℝ)),
      Submodule.span ℝ (Set.range (fun i : Fin n =>
        kernelColumns rows (Pi.basisFun ℝ (Fin n) i))) =
        ⨅ a : {a // a ∈ rows}, LinearMap.ker a.val := by
  intro n rows
  have h : Set.range (fun i : Fin n => kernelColumns rows (Pi.basisFun ℝ (Fin n) i)) =
      (kernelColumns rows) '' (Set.range (Pi.basisFun ℝ (Fin n))) := by
    ext x; simp
  rw [h, ← LinearMap.map_span, (Pi.basisFun ℝ (Fin n)).span_eq, Submodule.map_top]
  unfold kernelColumns
  rw [range_foldl]
  simp

end OMA.H338208

theorem OMA.solution : type_of% @OMA.S_mo_338208.main := OMA.H338208.sol
