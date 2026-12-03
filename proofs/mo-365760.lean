import OMAStatements.S_mo_365760
import Mathlib

open OMA.S_mo_365760
open scoped Pointwise

namespace HS365

lemma hA (n : ℤ) : (((A ^ n : Matrix.SpecialLinearGroup (Fin 2) ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 2 * n; 0, 1] := by
  induction n using Int.induction_on with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [zpow_add_one, Matrix.SpecialLinearGroup.coe_mul, ih]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A] <;> ring
  | pred n ih =>
    rw [zpow_sub_one, Matrix.SpecialLinearGroup.coe_mul, ih, Matrix.SpecialLinearGroup.coe_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.adjugate_fin_two] <;> ring

lemma hB (n : ℤ) : (((B ^ n : Matrix.SpecialLinearGroup (Fin 2) ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 2 * n, 1] := by
  induction n using Int.induction_on with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [zpow_add_one, Matrix.SpecialLinearGroup.coe_mul, ih]
    ext i j; fin_cases i <;> fin_cases j <;> simp [B] <;> ring
  | pred n ih =>
    rw [zpow_sub_one, Matrix.SpecialLinearGroup.coe_mul, ih, Matrix.SpecialLinearGroup.coe_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.adjugate_fin_two] <;> ring

lemma actA (n : ℤ) (v : Fin 2 → ℤ) : (A ^ n) • v = ![v 0 + 2 * n * v 1, v 1] := by
  rw [Matrix.SpecialLinearGroup.smul_def, hA]
  ext i; fin_cases i <;> simp [Matrix.smul_eq_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma actB (n : ℤ) (v : Fin 2 → ℤ) : (B ^ n) • v = ![v 0, 2 * n * v 0 + v 1] := by
  rw [Matrix.SpecialLinearGroup.smul_def, hB]
  ext i; fin_cases i <;> simp [Matrix.smul_eq_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end HS365

namespace HS365

def X0 : Set (Fin 2 → ℤ) := {v | |v 1| < |v 0|}
def X1 : Set (Fin 2 → ℤ) := {v | |v 0| < |v 1|}

lemma A_map (n : ℤ) (hn : n ≠ 0) : (A ^ n) • X1 ⊆ X0 := by
  rintro _ ⟨v, hv, rfl⟩
  simp only [X1, Set.mem_setOf_eq] at hv
  simp only [X0, Set.mem_setOf_eq, actA]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : 1 ≤ |n| := Int.one_le_abs hn
  have h2 : |2 * n * v 1| = 2 * |n| * |v 1| := by simp [abs_mul]
  have h3 : |2 * n * v 1| ≤ |v 0 + 2 * n * v 1| + |v 0| := by
    have := abs_sub (v 0 + 2 * n * v 1) (v 0)
    simpa using this
  have h4 : 0 ≤ |v 1| := abs_nonneg _
  nlinarith

lemma B_map (n : ℤ) (hn : n ≠ 0) : (B ^ n) • X0 ⊆ X1 := by
  rintro _ ⟨v, hv, rfl⟩
  simp only [X0, Set.mem_setOf_eq] at hv
  simp only [X1, Set.mem_setOf_eq, actB]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : 1 ≤ |n| := Int.one_le_abs hn
  have h2 : |2 * n * v 0| = 2 * |n| * |v 0| := by simp [abs_mul]
  have h3 : |2 * n * v 0| ≤ |2 * n * v 0 + v 1| + |v 1| := by
    have := abs_sub (2 * n * v 0 + v 1) (v 1)
    simpa using this
  have h4 : 0 ≤ |v 0| := abs_nonneg _
  nlinarith

end HS365

theorem OMA.solution : type_of% @OMA.S_mo_365760.main := by
  have hlift : FreeGroup.lift ![A, B] =
      (Monoid.CoprodI.lift fun i : Fin 2 => FreeGroup.lift fun _ : Unit => (![A, B] : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) i).comp
        (@freeGroupEquivCoprodI (Fin 2)).toMonoidHom := by
    ext i
    simp
  rw [hlift, MonoidHom.coe_comp]
  refine Function.Injective.comp ?_ (MulEquiv.injective freeGroupEquivCoprodI)
  change Function.Injective (Monoid.CoprodI.lift fun i : Fin 2 => FreeGroup.lift fun _ : Unit => (![A, B] : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) i)
  let H : Fin 2 → Type := fun _ => FreeGroup Unit
  let f : ∀ i, H i →* Matrix.SpecialLinearGroup (Fin 2) ℤ := fun i => FreeGroup.lift fun _ => (![A, B] : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) i
  let X' : Fin 2 → Set (Fin 2 → ℤ) := ![HS365.X0, HS365.X1]
  apply Monoid.CoprodI.lift_injective_of_ping_pong f _ X'
  · intro i
    fin_cases i
    · exact ⟨![2, 0], by simp [X', HS365.X0]⟩
    · exact ⟨![0, 2], by simp [X', HS365.X1]⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · refine Set.disjoint_left.mpr ?_
      intro v h0 h1
      simp only [X', HS365.X0, HS365.X1, Set.mem_setOf_eq] at h0 h1
      simp at h0 h1
      omega
    · refine Set.disjoint_left.mpr ?_
      intro v h0 h1
      simp only [X', HS365.X0, HS365.X1, Set.mem_setOf_eq] at h0 h1
      simp at h0 h1
      omega
    · exact absurd rfl hij
  · change Pairwise fun i j => ∀ h : H i, h ≠ 1 → f i h • X' j ⊆ X' i
    rintro i j hij
    refine FreeGroup.freeGroupUnitEquivInt.forall_congr_left.mpr ?_
    intro n hne1
    have hnne0 : n ≠ 0 := by
      rintro rfl
      apply hne1
      simp [H, FreeGroup.freeGroupUnitEquivInt]
    change FreeGroup.lift (fun _ => (![A, B] : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) i) (FreeGroup.of () ^ n) • X' j ⊆ X' i
    simp only [map_zpow, FreeGroup.lift_apply_of]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact HS365.A_map n hnne0
    · exact HS365.B_map n hnne0
    · exact absurd rfl hij
  · right
    refine ⟨0, ?_⟩
    simp only [H]
    rw [FreeGroup.freeGroupUnitEquivInt.cardinal_eq, Cardinal.mk_denumerable]
    exact Cardinal.natCast_le_aleph0
