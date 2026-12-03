import OMAStatements.S_mo_248275
import Mathlib

namespace OMA.T248275
open Matrix

/-- Upper triangular 2x2 matrices as a subalgebra. -/
def T (K : Type) [Field K] : Subalgebra K (Matrix (Fin 2) (Fin 2) K) where
  carrier := {M | M 1 0 = 0}
  add_mem' := by intro a b ha hb; simp_all
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  algebraMap_mem' := by intro r; simp [Matrix.algebraMap_matrix_apply]
  zero_mem' := by simp
  one_mem' := by simp
  
def I (K : Type) [Field K] : Submodule K (T K) where
  carrier := {x | x.1 0 0 = 0}
  add_mem' := by intro a b ha hb; simp_all
  zero_mem' := by simp
  smul_mem' := by intro c x hx; simp_all

def J (K : Type) [Field K] : Submodule K (T K) where
  carrier := {x | x.1 1 1 = 0}
  add_mem' := by intro a b ha hb; simp_all
  zero_mem' := by simp
  smul_mem' := by intro c x hx; simp_all

variable {K : Type} [Field K]

lemma m00 (x y : T K) : (x * y).1 0 0 = x.1 0 0 * y.1 0 0 := by
  have hx : x.1 1 0 = 0 := x.2
  show (x.1 * y.1) 0 0 = _
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hy : y.1 1 0 = 0 := y.2
  simp [hy]

lemma m01 (x y : T K) : (x * y).1 0 1 = x.1 0 0 * y.1 0 1 + x.1 0 1 * y.1 1 1 := by
  show (x.1 * y.1) 0 1 = _
  simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma m11 (x y : T K) : (x * y).1 1 1 = x.1 1 1 * y.1 1 1 := by
  have hx : x.1 1 0 = 0 := x.2
  show (x.1 * y.1) 1 1 = _
  simp [Matrix.mul_apply, Fin.sum_univ_two, hx]

lemma m10 (x : T K) : x.1 1 0 = 0 := x.2

lemma ext2 (x y : T K) (h1 : x.1 0 0 = y.1 0 0) (h2 : x.1 0 1 = y.1 0 1) (h3 : x.1 1 1 = y.1 1 1) :
    x = y := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, x.2, y.2, show x.1 1 0 = 0 from x.2,
    show y.1 1 0 = 0 from y.2]

def e11 : T K := ⟨!![1, 0; 0, 0], by show (!![(1:K), 0; 0, 0]) 1 0 = 0; simp⟩
def e12 : T K := ⟨!![0, 1; 0, 0], by show (!![(0:K), 1; 0, 0]) 1 0 = 0; simp⟩
def e22 : T K := ⟨!![0, 0; 0, 1], by show (!![(0:K), 0; 0, 1]) 1 0 = 0; simp⟩

end OMA.T248275

open OMA.T248275 OMA.S_mo_248275 in
theorem OMA.solution : type_of% @OMA.S_mo_248275.main := by
  intro K _
  refine ⟨T K, inferInstance, inferInstance, I K, J K, ?_⟩
  have mI : ∀ x : T K, x ∈ I K ↔ x.1 0 0 = 0 := fun _ => Iff.rfl
  have mJ : ∀ x : T K, x ∈ J K ↔ x.1 1 1 = 0 := fun _ => Iff.rfl
  have e22I : (e22 : T K) ∈ I K := by rw [mI]; simp [e22]
  have e11J : (e11 : T K) ∈ J K := by rw [mJ]; simp [e11]
  have hI2 : IsTwoSided (I K) := by
    intro a x hx
    rw [mI] at hx
    refine ⟨?_, ?_⟩ <;> rw [mI, m00, hx] <;> simp
  have hJ2 : IsTwoSided (J K) := by
    intro a x hx
    rw [mJ] at hx
    refine ⟨?_, ?_⟩ <;> rw [mJ, m11, hx] <;> simp
  have II : I K * I K = I K := by
    apply le_antisymm
    · rw [Submodule.mul_le]
      intro m hm n hn
      exact (hI2 m n hn).1
    · intro x hx
      have hx' := (mI x).1 hx
      have : x = x * e22 := by
        apply ext2 <;> simp [m00, m01, m11, e22, hx']
      rw [this]
      exact Submodule.mul_mem_mul hx e22I
  have JJ : J K * J K = J K := by
    apply le_antisymm
    · rw [Submodule.mul_le]
      intro m hm n hn
      exact (hJ2 m n hn).1
    · intro x hx
      have hx' := (mJ x).1 hx
      have : x = e11 * x := by
        apply ext2 <;> simp [m00, m01, m11, e11, hx']
      rw [this]
      exact Submodule.mul_mem_mul e11J hx
  have IJ : I K * J K = ⊥ := by
    rw [eq_bot_iff, Submodule.mul_le]
    intro m hm n hn
    rw [mI] at hm
    rw [mJ] at hn
    rw [Submodule.mem_bot]
    apply ext2 <;> simp [m00, m01, m11, hm, hn]
  have JI : J K * I K = I K ⊓ J K := by
    apply le_antisymm
    · rw [le_inf_iff]
      constructor
      · rw [Submodule.mul_le]
        intro m hm n hn
        exact (hI2 m n hn).1
      · rw [Submodule.mul_le]
        intro m hm n hn
        exact (hJ2 n m hm).2
    · rintro x ⟨hxI, hxJ⟩
      have hx' := (mJ x).1 hxJ
      have : x = e11 * x := by
        apply ext2 <;> simp [m00, m01, m11, e11, hx']
      rw [this]
      exact Submodule.mul_mem_mul e11J hxI
  refine ⟨hI2, hJ2, II, JJ, IJ, JI, ?_, ?_⟩
  · intro h
    have : (e12 : T K) ∈ I K ⊓ J K := Submodule.mem_inf.2 ⟨(mI _).2 (by simp [e12]), (mJ _).2 (by simp [e12])⟩
    rw [h, Submodule.mem_bot] at this
    have := congrArg (fun x : T K => x.1 0 1) this
    simp [e12] at this
  · rw [eq_bot_iff, Submodule.mul_le]
    rintro m ⟨hm1, hm2⟩ n ⟨hn1, hn2⟩
    have hm1' := (mI m).1 hm1
    have hn1' := (mI n).1 hn1
    have hm2' := (mJ m).1 hm2
    have hn2' := (mJ n).1 hn2
    rw [Submodule.mem_bot]
    apply ext2 <;> simp [m00, m01, m11, hm1', hm2', hn1', hn2']
