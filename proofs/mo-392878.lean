import OMAStatements.S_mo_392878
import Mathlib

namespace HU8
open Matrix

abbrev Mat := Matrix (Fin 6) (Fin 6) ℚ
abbrev Vec := Fin 6 → ℚ

lemma adj (T : Mat) (v w : Vec) : (T *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (Tᵀ *ᵥ w) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

lemma skew0 (S : Mat) (hS : Sᵀ = -S) (v : Vec) : v ⬝ᵥ (S *ᵥ v) = 0 := by
  have h := adj S v v
  rw [hS, Matrix.neg_mulVec, dotProduct_neg, dotProduct_comm] at h
  linarith

structure Data (A B : Mat) : Prop where
  hA1 : Aᵀ * A = 1
  hA2 : A * A = -1
  hB1 : Bᵀ * B = 1
  hB2 : B * B = -1
  hAB : A * B + B * A = 0

variable {A B : Mat}

lemma Data.AT (h : Data A B) : Aᵀ = -A := by
  have := congrArg (fun X => Aᵀ * X) h.hA2
  simp only [← Matrix.mul_assoc, h.hA1, Matrix.one_mul, Matrix.mul_neg, Matrix.mul_one] at this
  exact neg_eq_iff_eq_neg.mp this.symm

lemma Data.BT (h : Data A B) : Bᵀ = -B := by
  have := congrArg (fun X => Bᵀ * X) h.hB2
  simp only [← Matrix.mul_assoc, h.hB1, Matrix.one_mul, Matrix.mul_neg, Matrix.mul_one] at this
  exact neg_eq_iff_eq_neg.mp this.symm

lemma Data.BA (h : Data A B) : B * A = -(A * B) := by
  have := h.hAB
  rw [add_eq_zero_iff_eq_neg] at this
  rw [this]; simp


def fam (A B : Mat) (v : Vec) : Fin 4 → Vec := ![v, A *ᵥ v, B *ᵥ v, A *ᵥ (B *ᵥ v)]

lemma Data.mulBA (h : Data A B) (v : Vec) : B *ᵥ (A *ᵥ v) = -(A *ᵥ (B *ᵥ v)) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h.BA, Matrix.neg_mulVec]

lemma Data.mulAA (h : Data A B) (v : Vec) : A *ᵥ (A *ᵥ v) = -v := by
  rw [Matrix.mulVec_mulVec, h.hA2, Matrix.neg_mulVec, Matrix.one_mulVec]

lemma Data.mulBB (h : Data A B) (v : Vec) : B *ᵥ (B *ᵥ v) = -v := by
  rw [Matrix.mulVec_mulVec, h.hB2, Matrix.neg_mulVec, Matrix.one_mulVec]

lemma Data.dotAA (h : Data A B) (v w : Vec) : (A *ᵥ v) ⬝ᵥ (A *ᵥ w) = v ⬝ᵥ w := by
  rw [adj, Matrix.mulVec_mulVec, h.hA1]; simp

lemma Data.dotBB (h : Data A B) (v w : Vec) : (B *ᵥ v) ⬝ᵥ (B *ᵥ w) = v ⬝ᵥ w := by
  rw [adj, Matrix.mulVec_mulVec, h.hB1]; simp

lemma Data.orth (h : Data A B) (v : Vec) (i j : Fin 4) (hij : i ≠ j) :
    fam A B v i ⬝ᵥ fam A B v j = 0 := by
  have sA : v ⬝ᵥ (A *ᵥ v) = 0 := skew0 A h.AT v
  have sB : v ⬝ᵥ (B *ᵥ v) = 0 := skew0 B h.BT v
  have sC : v ⬝ᵥ ((A * B) *ᵥ v) = 0 :=
    skew0 (A * B) (by rw [Matrix.transpose_mul, h.AT, h.BT, neg_mul_neg, h.BA]) v
  have d12 : (A *ᵥ v) ⬝ᵥ (B *ᵥ v) = 0 := by
    rw [adj, h.AT, Matrix.neg_mulVec, dotProduct_neg, Matrix.mulVec_mulVec, sC]; simp
  have d13 : (A *ᵥ v) ⬝ᵥ ((A * B) *ᵥ v) = 0 := by
    rw [← Matrix.mulVec_mulVec, h.dotAA]; exact sB
  have d23 : (B *ᵥ v) ⬝ᵥ ((A * B) *ᵥ v) = 0 := by
    have := skew0 A h.AT (B *ᵥ v)
    rw [dotProduct_comm, Matrix.mulVec_mulVec] at this
    rw [dotProduct_comm]; exact this
  fin_cases i <;> fin_cases j <;> simp [fam] <;>
  first
  | exact absurd rfl hij
  | exact sA | exact sB | exact sC | exact d12 | exact d13 | exact d23
  | (rw [dotProduct_comm]; exact sA) | (rw [dotProduct_comm]; exact sB) | (rw [dotProduct_comm]; exact sC)
  | (rw [dotProduct_comm]; exact d12) | (rw [dotProduct_comm]; exact d13) | (rw [dotProduct_comm]; exact d23)

lemma Data.norm (h : Data A B) (v : Vec) (i : Fin 4) :
    fam A B v i ⬝ᵥ fam A B v i = v ⬝ᵥ v := by
  fin_cases i <;> simp [fam, Matrix.mulVec_mulVec]
  · have := h.dotAA v v; exact this
  · have := h.dotBB v v; exact this
  · rw [← Matrix.mulVec_mulVec] at *
    rw [h.dotAA, h.dotBB]

lemma dot_self_pos (v : Vec) (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  rcases lt_or_eq_of_le (show 0 ≤ v ⬝ᵥ v from Finset.sum_nonneg fun i _ => mul_self_nonneg _) with h | h
  · exact h
  · exact absurd (dotProduct_self_eq_zero.mp h.symm) hv

lemma linind {ι : Type} [Fintype ι] (F : ι → Vec) (horth : ∀ a b, a ≠ b → F a ⬝ᵥ F b = 0)
    (hpos : ∀ a, 0 < F a ⬝ᵥ F a) : LinearIndependent ℚ F := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h1 : (∑ i, g i • F i) ⬝ᵥ F j = ∑ i, g i * (F i ⬝ᵥ F j) := by
    rw [sum_dotProduct]; simp only [smul_dotProduct, smul_eq_mul]
  have h2 := congrArg (fun x => x ⬝ᵥ F j) hg
  simp only [zero_dotProduct] at h2
  rw [h1, Finset.sum_eq_single j] at h2
  · exact (mul_eq_zero.mp h2).resolve_right (hpos j).ne'
  · intro b _ hb; rw [horth b j hb, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

section
variable (h : Data A B) (v : Vec)

def W (A B : Mat) (v : Vec) : Submodule ℚ Vec := Submodule.span ℚ (Set.range (fam A B v))

lemma mem_fam (k : Fin 4) : fam A B v k ∈ W A B v := Submodule.subset_span ⟨k, rfl⟩

include h in
lemma invA : ∀ w ∈ W A B v, A *ᵥ w ∈ W A B v := by
  have : W A B v ≤ (W A B v).comap A.mulVecLin := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    show A *ᵥ fam A B v k ∈ W A B v
    fin_cases k
    · exact mem_fam (A := A) (B := B) v 1
    · change A *ᵥ (A *ᵥ v) ∈ _
      rw [h.mulAA]; exact neg_mem (mem_fam (A := A) (B := B) v 0)
    · exact mem_fam (A := A) (B := B) v 3
    · change A *ᵥ (A *ᵥ (B *ᵥ v)) ∈ _
      rw [h.mulAA]; exact neg_mem (mem_fam (A := A) (B := B) v 2)
  intro w hw
  exact this hw

include h in
lemma invB : ∀ w ∈ W A B v, B *ᵥ w ∈ W A B v := by
  have : W A B v ≤ (W A B v).comap B.mulVecLin := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    show B *ᵥ fam A B v k ∈ W A B v
    fin_cases k
    · exact mem_fam (A := A) (B := B) v 2
    · change B *ᵥ (A *ᵥ v) ∈ _
      rw [h.mulBA]; exact neg_mem (mem_fam (A := A) (B := B) v 3)
    · change B *ᵥ (B *ᵥ v) ∈ _
      rw [h.mulBB]; exact neg_mem (mem_fam (A := A) (B := B) v 0)
    · change B *ᵥ (A *ᵥ (B *ᵥ v)) ∈ _
      rw [h.mulBA, h.mulBB, Matrix.mulVec_neg, neg_neg]; exact mem_fam (A := A) (B := B) v 1
  intro w hw
  exact this hw


include h in
lemma orthW (u : Vec) (hu : ∀ k, u ⬝ᵥ fam A B v k = 0) : ∀ w ∈ W A B v, u ⬝ᵥ w = 0 := by
  intro w hw
  induction hw using Submodule.span_induction with
  | mem x hx => obtain ⟨k, rfl⟩ := hx; exact hu k
  | zero => simp
  | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
  | smul a x _ hx => rw [dotProduct_smul, hx, smul_zero]

include h in
lemma cross (u : Vec) (hu : ∀ k, u ⬝ᵥ fam A B v k = 0) (i j : Fin 4) :
    fam A B u i ⬝ᵥ fam A B v j = 0 := by
  have ej := mem_fam (A := A) (B := B) v j
  have hAt : ∀ w ∈ W A B v, Aᵀ *ᵥ w ∈ W A B v := fun w hw => by
    rw [h.AT, Matrix.neg_mulVec]; exact neg_mem (invA h v w hw)
  have hBt : ∀ w ∈ W A B v, Bᵀ *ᵥ w ∈ W A B v := fun w hw => by
    rw [h.BT, Matrix.neg_mulVec]; exact neg_mem (invB h v w hw)
  fin_cases i
  · exact hu j
  · change (A *ᵥ u) ⬝ᵥ fam A B v j = 0
    rw [adj]; exact orthW h v u hu _ (hAt _ ej)
  · change (B *ᵥ u) ⬝ᵥ fam A B v j = 0
    rw [adj]; exact orthW h v u hu _ (hBt _ ej)
  · change (A *ᵥ (B *ᵥ u)) ⬝ᵥ fam A B v j = 0
    rw [adj, adj]; exact orthW h v u hu _ (hBt _ (hAt _ ej))

end

lemma no_two (A B : Mat) (h : Data A B) : False := by
  classical
  let v : Vec := Pi.single 0 1
  have hv : v ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp [v] at this
  -- find u orthogonal to the family of v
  let N : Matrix (Fin 4) (Fin 6) ℚ := fun k j => fam A B v k j
  have hker : LinearMap.ker N.mulVecLin ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hu' : ∀ k, u ⬝ᵥ fam A B v k = 0 := by
    intro k
    have := congrFun (LinearMap.mem_ker.mp hu) k
    simp only [Matrix.mulVecLin_apply, Pi.zero_apply] at this
    rw [dotProduct_comm]; exact this
  let F : Fin 2 × Fin 4 → Vec := fun p => if p.1 = 0 then fam A B v p.2 else fam A B u p.2
  have hli : LinearIndependent ℚ F := by
    apply linind
    · rintro ⟨a, i⟩ ⟨b, j⟩ hne
      fin_cases a <;> fin_cases b
      · have : i ≠ j := fun e => hne (by rw [e])
        simpa [F] using h.orth v i j this
      · simpa [F] using cross h v u hu' j i |> fun x => by rw [dotProduct_comm]; exact x
      · simpa [F] using cross h v u hu' i j
      · have : i ≠ j := fun e => hne (by rw [e])
        simpa [F] using h.orth u i j this
    · rintro ⟨a, i⟩
      fin_cases a
      · simpa [F, h.norm] using dot_self_pos v hv
      · simpa [F, h.norm] using dot_self_pos u hu0
  have := hli.fintype_card_le_finrank
  simp at this

end HU8
open OMA.S_mo_392878 in
theorem OMA.solution : type_of% @OMA.S_mo_392878.main := by
  constructor
  · let J : Matrix (Fin 6) (Fin 6) ℚ := !![0,-1,0,0,0,0; 1,0,0,0,0,0; 0,0,0,-1,0,0; 0,0,1,0,0,0;
      0,0,0,0,0,-1; 0,0,0,0,1,0]
    refine ⟨fun _ => J, fun _ => ?_, fun _ => ?_, fun i j hij => ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_succ]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_succ]
    · exact absurd (Subsingleton.elim i j) hij
  · rintro m ⟨A, h1, h2, h3⟩
    by_contra hm
    rw [not_le] at hm
    exfalso
    apply HU8.no_two (A ⟨0, by omega⟩) (A ⟨1, by omega⟩)
    exact ⟨h1 _, h2 _, h1 _, h2 _, h3 _ _ (by simp [Fin.ext_iff])⟩
