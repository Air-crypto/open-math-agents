import OMAStatements.S_oeis_a207384
import Mathlib

/-!
The integer stream has gaps at most two. In the logarithmic stream,
terms two indices apart are separated by at least two, including the
initial equality coming from log 4 = 2 log 2. Hence any half-open
interval of length two contains at most two logarithmic terms.
In the other direction, the derivative bound gives intervals of length
at most 5/4, so there are at most two integer terms in each as well.
-/

open Finset OMA.S_oeis_a207384

namespace InterleavedRanks

private theorem div_log_deriv {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun x : ℝ => x / Real.log x)
      ((Real.log x - 1) / (Real.log x)^2) x := by
  have hx₀ : x ≠ 0 := by linarith
  have hlog : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  convert (hasDerivAt_id x).div (Real.hasDerivAt_log hx₀) hlog using 1 <;>
    first | rfl' | simp [id_eq, mul_inv_cancel₀ hx₀]

private theorem div_log_mono : MonotoneOn (fun x : ℝ => x / Real.log x) (Set.Ici 3) := by
  have hd (x : ℝ) (hx : x ∈ Set.Ici 3) :
      HasDerivAt (fun x : ℝ => x / Real.log x)
        ((Real.log x-1)/(Real.log x)^2) x :=
    div_log_deriv (by have := Set.mem_Ici.mp hx; linarith)
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 3)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  · exact fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt
  · intro x hx
    have h3 := Set.mem_Ici.mp (interior_subset hx)
    have hlog : 1 ≤ Real.log x :=
      (by linarith [Real.log_three_gt_d9] : 1 ≤ Real.log 3).trans
        (Real.log_le_log (by norm_num) h3)
    exact div_nonneg (sub_nonneg.mpr hlog) (sq_nonneg _)

private theorem real_spacing_ge {a b : ℕ} (ha : 1 ≤ a) (hab : a+2 ≤ b) :
    realTerm a + 2 ≤ realTerm b := by
  have hmono {u v : ℕ} (hu : 2 ≤ u) (huv : u ≤ v) :
      (u+1:ℝ) / Real.log (u+1) ≤ (v+1:ℝ) / Real.log (v+1) := by
    apply div_log_mono
    · change (3:ℝ) ≤ u+1
      exact_mod_cast (show 3 ≤ u+1 by omega)
    · change (3:ℝ) ≤ v+1
      exact_mod_cast (show 3 ≤ v+1 by omega)
    · exact_mod_cast (show u+1 ≤ v+1 by omega)
  by_cases h : a=1
  · subst a
    have h3 : realTerm 1 + 2 = realTerm 3 := by
      norm_num [realTerm]
      rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]
      have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      field_simp
      ring
    rw [h3]
    have hb : (3:ℝ) ≤ b := by exact_mod_cast (show 3≤b by omega)
    unfold realTerm
    exact add_le_add hb (hmono (by decide : 2≤3) hab)
  · unfold realTerm
    have h₀ : (a:ℝ)+2 ≤ b := by exact_mod_cast hab
    have h₁ := hmono (show 2≤a by omega) (show a≤b by omega)
    linarith

private theorem integer_spacing (n : ℕ) :
    integerTerm n + 1 ≤ integerTerm (n+1) ∧ integerTerm (n+1) ≤ integerTerm n + 2 := by
  unfold integerTerm Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_succ Nat.Prime (n+1)]
  split <;> omega

private theorem interval_card {s : Finset ℕ} (h : ∀ i ∈ s, ∀ j ∈ s, j < i+2) :
    s.card ≤ 2 := by
  classical
  by_contra! hgt
  have hs : s.Nonempty := card_pos.mp (by omega)
  let m := s.min' hs
  have hm : m ∈ s := min'_mem s hs
  have hf : s ⊆ {m,m+1} := by
    intro j hj
    have hlo := min'_le s j hj
    have hhi := h m hm j hj
    simp only [mem_insert,mem_singleton]
    omega
  have hle := card_le_card hf
  have hne : m ≠ m+1 := by omega
  simp [hne] at hle
  omega

/-- The bound holds for every interval of length at most two in the real stream. -/
theorem real_interval_card (M : ℕ) (l u : ℝ) (hwidth : u ≤ l+2) :
    ((Finset.Icc 1 M).filter (fun k => l ≤ realTerm k ∧ realTerm k < u)).card ≤ 2 := by
  classical
  apply interval_card
  intro i hi j hj
  obtain ⟨hiR,hiL,_⟩ := mem_filter.mp hi
  obtain ⟨_,_,hjU⟩ := mem_filter.mp hj
  by_contra! h
  have hs := real_spacing_ge (mem_Icc.mp hiR).1 h
  linarith

private theorem real_spacing_le {n : ℕ} (hn : 1 ≤ n) :
    realTerm (n+1) ≤ realTerm n + 5/4 := by
  let f : ℝ → ℝ := fun x => x/Real.log x
  have hd (x : ℝ) (hx : x ∈ Set.Ici 2) :
      HasDerivAt f ((Real.log x-1)/(Real.log x)^2) x :=
    div_log_deriv (by have := Set.mem_Ici.mp hx; linarith)
  have hf₀ : ContinuousOn f (Set.Ici 2) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hf₁ : DifferentiableOn ℝ f (interior (Set.Ici 2)) :=
    fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  have hderiv (x : ℝ) (hx : x ∈ interior (Set.Ici 2)) : deriv f x ≤ 1/4 := by
    have hx' : 2≤x := Set.mem_Ici.mp (interior_subset hx)
    have hz : 0 < Real.log x := Real.log_pos (by linarith)
    rw [(hd x (interior_subset hx)).deriv]
    apply (div_le_iff₀ (sq_pos_of_pos hz)).2
    nlinarith [sq_nonneg (Real.log x-2)]
  have h₁ : (n+1:ℝ) ∈ Set.Ici 2 := by
    change (2:ℝ) ≤ n+1
    exact_mod_cast (show 2≤n+1 by omega)
  have h₂ : (n+2:ℝ) ∈ Set.Ici 2 := by
    change (2:ℝ) ≤ n+2
    exact_mod_cast (show 2≤n+2 by omega)
  have h := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Ici 2) hf₀ hf₁
    hderiv (n+1) h₁ (n+2) h₂ (by linarith)
  unfold f at h
  unfold realTerm
  push_cast
  rw [show (n:ℝ)+1+1=n+2 by ring]
  linarith

private theorem integer_spacing_ge {a b : ℕ} (h : a+2 ≤ b) :
    (integerTerm a : ℝ)+2 ≤ integerTerm b := by
  have H : a + a.primeCounting + 2 ≤ b + b.primeCounting := by
    have hc := Nat.monotone_primeCounting (show a ≤ b by omega)
    omega
  exact_mod_cast H

/-- The same cardinality bound holds for integers between consecutive
terms in the logarithmic stream, for either choice of boundary tie. -/
theorem integer_interval_card (n M : ℕ) (hn : 1 ≤ n) :
    ((Finset.Icc 1 M).filter (fun k => realTerm n ≤ (integerTerm k:ℝ) ∧
      (integerTerm k:ℝ) ≤ realTerm (n+1))).card ≤ 2 := by
  classical
  apply interval_card
  intro i hi j hj
  obtain ⟨_,hiL,_⟩ := mem_filter.mp hi
  obtain ⟨_,_,hjU⟩ := mem_filter.mp hj
  by_contra! h
  have hs := integer_spacing_ge h
  linarith [real_spacing_le hn]

theorem main : ∀ n : ℕ, 0 < n → gap n ∈ ({1,2,3} : Finset ℕ) := by
  intro n hn
  classical
  have hgap := (integer_spacing n).2
  have hcard := real_interval_card (integerTerm (n+1)) (integerTerm n : ℝ)
    (integerTerm (n+1) : ℝ) (by exact_mod_cast hgap)
  unfold gap
  simp only [mem_insert,mem_singleton]
  omega

end InterleavedRanks

theorem OMA.solution : type_of% @OMA.S_oeis_a207384.main := InterleavedRanks.main
