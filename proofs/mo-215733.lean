import OMAStatements.S_mo_215733
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_215733.main := by
  intro n A hdet
  intro r I output x
  simp only [output, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨k, _, rfl⟩, hx⟩
    exact ⟨hx, k, rfl⟩
  · rintro ⟨hx, k, hk⟩
    refine ⟨⟨k, ?_, hk⟩, hx⟩
    have hu : IsUnit A.det := by rw [hdet]; exact isUnit_one
    have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hu
    have hk' : (fun i => (k i : ℝ)) = A⁻¹ *ᵥ x := by
      rw [← hk, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hi : (k i : ℝ) = ∑ j, A⁻¹ i j * x j := by
      have := congrFun hk' i
      simpa [Matrix.mulVec, dotProduct] using this
    have hb : |(k i : ℝ)| ≤ ∑ j, |A⁻¹ i j| := by
      rw [hi]
      calc |∑ j, A⁻¹ i j * x j| ≤ ∑ j, |A⁻¹ i j * x j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, |A⁻¹ i j| := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul]
          calc |A⁻¹ i j| * |x j| ≤ |A⁻¹ i j| * 1 := by gcongr; exact hx j
            _ = _ := mul_one _
    have h1 : (k i : ℝ) ≤ ∑ j, |A⁻¹ i j| := (le_abs_self _).trans hb
    have h2 : -(k i : ℝ) ≤ ∑ j, |A⁻¹ i j| := (neg_le_abs _).trans hb
    constructor
    · have : ((-k i : ℤ) : ℝ) ≤ ∑ j, |A⁻¹ i j| := by push_cast; exact h2
      have := Int.le_floor.mpr this
      show -r i ≤ k i
      simp only [r]; omega
    · exact Int.le_floor.mpr h1
