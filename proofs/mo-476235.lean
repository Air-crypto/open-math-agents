import OMAStatements.S_mo_476235
import Mathlib

namespace OMAProof476235

open Filter Topology OMA.S_mo_476235

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma summ_term (x y : ℕ → H) (hxy : Summable (fun k => ‖x k‖ * ‖y k‖)) (v : H) :
    Summable (fun k => inner ℂ (y k) v • x k) := by
  refine Summable.of_norm_bounded (g := fun k => ‖v‖ * (‖x k‖ * ‖y k‖)) (hxy.mul_left _) ?_
  intro k
  rw [norm_smul]
  have := norm_inner_le_norm (𝕜 := ℂ) (y k) v
  calc ‖inner ℂ (y k) v‖ * ‖x k‖ ≤ (‖y k‖ * ‖v‖) * ‖x k‖ := by gcongr
    _ = ‖v‖ * (‖x k‖ * ‖y k‖) := by ring

lemma core (T : H →L[ℂ] H) (x y : ℕ → H) (hxy : Summable (fun k => ‖x k‖ * ‖y k‖))
    (hT : ∀ v, T v = ∑' k, inner ℂ (y k) v • x k)
    (f : ℕ → H) (π : ℕ → H →L[ℂ] ℂ) (hS : IsSchauderBasis f π) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, π n (T (f n))) atTop
      (𝓝 (∑' k, inner ℂ (y k) (x k))) := by
  obtain ⟨hbi, hconv⟩ := hS
  -- partial sum operators
  let P : ℕ → H →L[ℂ] H := fun N => ∑ n ∈ Finset.range N, (π n).smulRight (f n)
  have hP : ∀ N v, P N v = ∑ n ∈ Finset.range N, π n v • f n := by
    intro N v
    simp [P]
  have hbdd : ∃ C, ∀ N, ‖P N‖ ≤ C := by
    apply banach_steinhaus
    intro v
    have h1 : Tendsto (fun N => ‖P N v‖) atTop (𝓝 ‖v‖) := by
      have := (hconv v).norm
      simpa [hP] using this
    obtain ⟨C, hC⟩ := h1.bddAbove_range
    exact ⟨C, fun N => hC ⟨N, rfl⟩⟩
  obtain ⟨C, hC⟩ := hbdd
  -- partial sum of the trace formula
  have hpart : ∀ N, ∑ n ∈ Finset.range N, π n (T (f n)) =
      ∑' k, inner ℂ (y k) (P N (x k)) := by
    intro N
    have h1 : ∀ n, π n (T (f n)) = ∑' k, inner ℂ (y k) (f n) * π n (x k) := by
      intro n
      rw [hT (f n)]
      have hs := summ_term x y hxy (f n)
      rw [show (π n) (∑' k, inner ℂ (y k) (f n) • x k) =
        ∑' k, π n (inner ℂ (y k) (f n) • x k) from
        ((π n).map_tsum hs)]
      simp
    have h2 : ∀ n, Summable (fun k => inner ℂ (y k) (f n) * π n (x k)) := by
      intro n
      have := (π n).summable (summ_term x y hxy (f n))
      simpa using this
    simp_rw [h1]
    rw [← Summable.tsum_finsetSum (fun n _ => h2 n)]
    congr 1
    ext k
    rw [hP]
    rw [inner_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [inner_smul_right]
    ring
  simp_rw [hpart]
  refine tendsto_tsum_of_dominated_convergence (bound := fun k => C * (‖x k‖ * ‖y k‖))
    (hxy.mul_left _) ?_ ?_
  · intro k
    have : Tendsto (fun N => P N (x k)) atTop (𝓝 (x k)) := by
      simpa [hP] using hconv (x k)
    exact (Continuous.tendsto (continuous_const.inner continuous_id) _).comp this
  · refine Eventually.of_forall (fun N k => ?_)
    calc ‖inner ℂ (y k) (P N (x k))‖ ≤ ‖y k‖ * ‖P N (x k)‖ := norm_inner_le_norm _ _
      _ ≤ ‖y k‖ * (‖P N‖ * ‖x k‖) := by gcongr; exact (P N).le_opNorm _
      _ ≤ ‖y k‖ * (C * ‖x k‖) := by gcongr; exact hC N
      _ = C * (‖x k‖ * ‖y k‖) := by ring

lemma trace_eq (T : H →L[ℂ] H) (x y : ℕ → H) (hxy : Summable (fun k => ‖x k‖ * ‖y k‖))
    (hT : ∀ v, T v = ∑' k, inner ℂ (y k) v • x k) {ι : Type} (b : HilbertBasis ι ℂ H) :
    ∑' i, inner ℂ (b i) (T (b i)) = ∑' k, inner ℂ (y k) (x k) := by
  have hb : ∀ i, ‖b i‖ = 1 := fun i => b.orthonormal.norm_eq_one i
  have h1 : ∀ i, inner ℂ (b i) (T (b i)) = ∑' k, inner ℂ (y k) (b i) * inner ℂ (b i) (x k) := by
    intro i
    rw [hT (b i)]
    have hs := summ_term x y hxy (b i)
    rw [show inner ℂ (b i) (∑' k, inner ℂ (y k) (b i) • x k) =
      ∑' k, inner ℂ (b i) (inner ℂ (y k) (b i) • x k) from
      ((innerSL ℂ (b i)).map_tsum hs)]
    simp
  -- Cauchy-Schwarz bound for finite sums
  have hcs : ∀ k (u : Finset ι), ∑ i ∈ u, ‖inner ℂ (y k) (b i) * inner ℂ (b i) (x k)‖
      ≤ ‖y k‖ * ‖x k‖ := by
    intro k u
    have e1 := b.orthonormal.sum_inner_products_le (y k) (s := u)
    have e2 := b.orthonormal.sum_inner_products_le (x k) (s := u)
    have e1' : ∑ i ∈ u, ‖inner ℂ (y k) (b i)‖ ^ 2 ≤ ‖y k‖ ^ 2 := by
      refine le_trans (le_of_eq ?_) e1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← inner_conj_symm, RCLike.norm_conj]
    have h3 := Finset.sum_mul_sq_le_sq_mul_sq u (fun i => ‖inner ℂ (y k) (b i)‖)
      (fun i => ‖inner ℂ (b i) (x k)‖)
    have h4 : (∑ i ∈ u, ‖inner ℂ (y k) (b i)‖ * ‖inner ℂ (b i) (x k)‖) ^ 2 ≤
        (‖y k‖ * ‖x k‖) ^ 2 := by
      calc _ ≤ _ := h3
        _ ≤ ‖y k‖ ^ 2 * ‖x k‖ ^ 2 := by
          apply mul_le_mul e1' e2 (by positivity) (by positivity)
        _ = _ := by ring
    have h5 := abs_le_of_sq_le_sq' h4 (by positivity)
    simp only [norm_mul]
    exact h5.2
  have hsum_i : ∀ k, Summable (fun i => ‖inner ℂ (y k) (b i) * inner ℂ (b i) (x k)‖) := by
    intro k
    exact summable_of_sum_le (fun i => norm_nonneg _) (hcs k)
  have hle : ∀ k, ∑' i, ‖inner ℂ (y k) (b i) * inner ℂ (b i) (x k)‖ ≤ ‖y k‖ * ‖x k‖ := by
    intro k
    exact Real.tsum_le_of_sum_le (fun i => norm_nonneg _) (hcs k)
  have hprod : Summable (fun p : ℕ × ι => ‖inner ℂ (y p.1) (b p.2) * inner ℂ (b p.2) (x p.1)‖) := by
    rw [summable_prod_of_nonneg (fun p => norm_nonneg _)]
    refine ⟨hsum_i, ?_⟩
    refine Summable.of_nonneg_of_le (fun k => tsum_nonneg (fun i => norm_nonneg _))
      (fun k => (hle k).trans_eq (mul_comm _ _)) hxy
  have hprod' : Summable (Function.uncurry
      (fun (i : ι) (k : ℕ) => inner ℂ (y k) (b i) * inner ℂ (b i) (x k))) := by
    have := (hprod.of_norm : Summable (fun p : ℕ × ι =>
      inner ℂ (y p.1) (b p.2) * inner ℂ (b p.2) (x p.1)))
    exact (Equiv.prodComm ℕ ι).summable_iff.mp (by simpa [Function.comp_def, Function.uncurry] using this)
  simp_rw [h1]
  rw [← Summable.tsum_comm hprod']
  refine tsum_congr (fun k => ?_)
  exact b.tsum_inner_mul_inner (y k) (x k)

end


/-! ### a conditional basis -/
section cond
open Finset

lemma wt (K : ℕ) (n : ℕ) : ∑ l ∈ range n, 1 / (((K:ℝ) + l + 1) * Real.sqrt (l + 1)) ≤ 8 / Real.sqrt (K + 1) := by
  set c := Real.sqrt ((K:ℝ) + 1) with hc
  have hc0 : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hc2 : c ^ 2 = (K:ℝ) + 1 := Real.sq_sqrt (by positivity)
  suffices h : ∑ l ∈ range n, 1 / (((K:ℝ) + l + 1) * Real.sqrt (l + 1)) ≤ 8 / c * (Real.sqrt n / (Real.sqrt n + c)) by
    refine h.trans ?_
    have : Real.sqrt n / (Real.sqrt n + c) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc 8 / c * (Real.sqrt n / (Real.sqrt n + c)) ≤ 8 / c * 1 := by gcongr
      _ = 8 / c := mul_one _
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    set a := Real.sqrt ((n:ℝ) + 1) with ha
    set b := Real.sqrt (n:ℝ) with hb
    have ha0 : 0 < a := Real.sqrt_pos.2 (by positivity)
    have hb0 : 0 ≤ b := Real.sqrt_nonneg _
    have ha2 : a ^ 2 = (n:ℝ) + 1 := Real.sq_sqrt (by positivity)
    have hb2 : b ^ 2 = (n:ℝ) := Real.sq_sqrt (by positivity)
    have hba : b ≤ a := by nlinarith
    have hab : (a - b) * (a + b) = 1 := by nlinarith
    have hstep : 1 / (((K:ℝ) + n + 1) * a) ≤ 8 / c * (a / (a + c) - b / (b + c)) := by
      have e1 : a / (a + c) - b / (b + c) = c * (a - b) / ((a + c) * (b + c)) := by
        field_simp; ring
      have e2 : 1 / (2 * a) ≤ a - b := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have e3 : (a + c) * (b + c) ≤ 2 * (a ^ 2 + c ^ 2) := by nlinarith [sq_nonneg (a - c)]
      have e4 : (K:ℝ) + n + 1 = a ^ 2 + c ^ 2 - 1 := by rw [ha2, hc2]; ring
      have e5 : (a ^ 2 + c ^ 2) / 2 ≤ (K:ℝ) + n + 1 := by
        rw [ha2, hc2]
        have : (0:ℝ) ≤ K := by positivity
        have : (0:ℝ) ≤ n := by positivity
        linarith
      have e6 : 1 / (((K:ℝ) + n + 1) * a) ≤ 2 / ((a ^ 2 + c ^ 2) * a) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      refine e6.trans ?_
      rw [e1]
      have e7 : c * (1 / (2 * a)) / (2 * (a ^ 2 + c ^ 2)) ≤ c * (a - b) / ((a + c) * (b + c)) := by
        apply div_le_div₀
        · exact mul_nonneg hc0.le (by linarith)
        · gcongr
        · positivity
        · exact e3
      calc 2 / ((a ^ 2 + c ^ 2) * a) = 8 / c * (c * (1 / (2 * a)) / (2 * (a ^ 2 + c ^ 2))) := by field_simp; norm_num
        _ ≤ _ := by gcongr
    have e0 : (K:ℝ) + (n:ℝ) + 1 = (K:ℝ) + n + 1 := rfl
    linarith [mul_sub (8 / c) (a / (a + c)) (b / (b + c))]

lemma hilbert (y : ℕ → ℝ) (hy : ∀ l, 0 ≤ y l) (n M : ℕ) :
    ∑ k ∈ range M, (∑ l ∈ range n, y l / ((k:ℝ) + l + 1)) ^ 2 ≤ 64 * ∑ l ∈ range n, y l ^ 2 := by
  have h1 : ∀ k : ℕ, (∑ l ∈ range n, y l / ((k:ℝ) + l + 1)) ^ 2 ≤ (8 / Real.sqrt (k + 1)) * ∑ l ∈ range n, y l ^ 2 * Real.sqrt (l + 1) / ((k:ℝ) + l + 1) := by
    intro k
    have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (range n) (r := fun l => y l / ((k:ℝ) + l + 1))
      (f := fun l => 1 / (((k:ℝ) + l + 1) * Real.sqrt (l + 1))) (g := fun l => y l ^ 2 * Real.sqrt (l + 1) / ((k:ℝ) + l + 1))
      (fun l _ => by positivity) (fun l _ => by positivity) (fun l _ => by
        have : Real.sqrt ((l:ℝ) + 1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
        refine le_of_eq ?_
        field_simp)
    refine hcs.trans ?_
    exact mul_le_mul_of_nonneg_right (wt k n) (sum_nonneg fun l _ => by positivity)
  refine (sum_le_sum fun k _ => h1 k).trans ?_
  have h2 : ∀ k : ℕ, (8 / Real.sqrt ((k:ℝ) + 1)) * ∑ l ∈ range n, y l ^ 2 * Real.sqrt (l + 1) / ((k:ℝ) + l + 1) =
      ∑ l ∈ range n, 8 * (y l ^ 2 * Real.sqrt (l + 1)) * (1 / (((l:ℝ) + k + 1) * Real.sqrt (k + 1))) := by
    intro k
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    have : Real.sqrt ((k:ℝ) + 1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have e : (k:ℝ) + l + 1 = l + k + 1 := by ring
    rw [e]
    field_simp
  simp only [h2]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun l _ => ?_
  rw [← mul_sum]
  have h3 := wt l M
  have hs : 0 < Real.sqrt ((l:ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  calc 8 * (y l ^ 2 * Real.sqrt (l + 1)) * ∑ k ∈ range M, 1 / (((l:ℝ) + k + 1) * Real.sqrt (k + 1))
      ≤ 8 * (y l ^ 2 * Real.sqrt (l + 1)) * (8 / Real.sqrt (l + 1)) := by gcongr
    _ = 64 * y l ^ 2 := by field_simp; ring

noncomputable abbrev HH := lp (fun _ : ℕ ⊕ ℕ => ℂ) 2

noncomputable def av (i : ℕ) : HH := lp.single 2 (Sum.inl i) (1:ℂ)
noncomputable def bv (j : ℕ) : HH := lp.single 2 (Sum.inr j) (1:ℂ)


lemma fin_bound (f : ℕ ⊕ ℕ → ℂ) (C : ℝ) (h : ∀ M, ∑ i ∈ range M, ‖f (.inl i)‖ ^ 2 + ∑ j ∈ range M, ‖f (.inr j)‖ ^ 2 ≤ C) (s : Finset (ℕ ⊕ ℕ)) :
    ∑ i ∈ s, ‖f i‖ ^ 2 ≤ C := by
  obtain ⟨M, hM⟩ : ∃ M, s ⊆ (range M).disjSum (range M) := by
    refine ⟨s.sup (Sum.elim id id) + 1, fun k hk => ?_⟩
    have h1 : Sum.elim id id k ≤ s.sup (Sum.elim (id : ℕ → ℕ) id) := le_sup (f := Sum.elim (id : ℕ → ℕ) id) hk
    rcases k with i | i
    · exact inl_mem_disjSum.2 (mem_range.2 (by simp at h1; omega))
    · exact inr_mem_disjSum.2 (mem_range.2 (by simp at h1; omega))
  refine (sum_le_sum_of_subset_of_nonneg hM fun _ _ _ => by positivity).trans ?_
  rw [sum_disjSum]
  exact h M

lemma hh_norm (v : HH) (C : ℝ) (hC : 0 ≤ C) (h : ∀ M, ∑ i ∈ range M, ‖v (.inl i)‖ ^ 2 + ∑ j ∈ range M, ‖v (.inr j)‖ ^ 2 ≤ C ^ 2) : ‖v‖ ≤ C := by
  refine lp.norm_le_of_forall_sum_le (by norm_num) hC fun s => ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  exact fin_bound (fun k => v k) (C ^ 2) h s

lemma hh_le (v : HH) (M : ℕ) : ∑ i ∈ range M, ‖v (.inl i)‖ ^ 2 + ∑ j ∈ range M, ‖v (.inr j)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) v ((range M).disjSum (range M))
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at this
  rwa [sum_disjSum] at this

noncomputable def gfun (j : ℕ) : ℕ ⊕ ℕ → ℂ
  | .inl i => if j < i then 1 / ((i:ℂ) - j) else 0
  | .inr i => if i = j then 1 else 0

lemma gbound (j M : ℕ) : ∑ i ∈ range M, ‖gfun j (.inl i)‖ ^ 2 + ∑ i ∈ range M, ‖gfun j (.inr i)‖ ^ 2 ≤ 81 := by
  have h1 : ∑ i ∈ range M, ‖gfun j (.inl i)‖ ^ 2 ≤ 64 := by
    have h0 : ∑ i ∈ range M, ‖gfun j (.inl i)‖ ^ 2 ≤ ∑ i ∈ range (j + 1 + M), ‖gfun j (.inl i)‖ ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => by positivity
    refine h0.trans ?_
    rw [sum_range_add]
    have z : ∑ i ∈ range (j + 1), ‖gfun j (.inl i)‖ ^ 2 = 0 := sum_eq_zero fun i hi => by
      have : ¬ j < i := by have := mem_range.1 hi; omega
      simp [gfun, this]
    rw [z, zero_add]
    have hh := hilbert (fun _ => 1) (fun _ => zero_le_one) 1 M
    simp only [sum_range_one, Nat.cast_zero, add_zero, one_pow, mul_one] at hh
    refine le_trans (le_of_eq (sum_congr rfl fun k _ => ?_)) hh
    have h2 : j < j + 1 + k := by omega
    simp only [gfun, h2, if_true]
    push_cast
    have e : (j:ℂ) + 1 + k - j = ((k + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [e, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h2 : ∑ i ∈ range M, ‖gfun j (.inr i)‖ ^ 2 ≤ 1 := by
    have : ∀ i, ‖gfun j (.inr i)‖ ^ 2 = if i = j then 1 else 0 := fun i => by
      simp only [gfun]; split_ifs <;> simp
    simp only [this, sum_ite_eq']
    split_ifs <;> norm_num
  linarith

noncomputable def gv (j : ℕ) : HH := ⟨gfun j, memℓp_gen' (C := 81) fun s => by
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  exact fin_bound (gfun j) 81 (gbound j) s⟩

lemma gv_inl (j i : ℕ) : gv j (.inl i) = if j < i then 1 / ((i:ℂ) - j) else 0 := rfl
lemma gv_inr (j i : ℕ) : gv j (.inr i) = if i = j then 1 else 0 := rfl
lemma gv_norm (j : ℕ) : ‖gv j‖ ≤ 9 := hh_norm _ 9 (by norm_num) fun M => (gbound j M).trans (by norm_num)

lemma av_inl (j i : ℕ) : av j (.inl i) = if i = j then 1 else 0 := by
  unfold av
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h, lp.single_apply_ne]; intro h2; exact h (Sum.inl_injective h2)
lemma av_inr (j i : ℕ) : av j (.inr i) = 0 := by
  unfold av; rw [lp.single_apply_ne]; exact Sum.inr_ne_inl
lemma bv_inr (j i : ℕ) : bv j (.inr i) = if i = j then 1 else 0 := by
  unfold bv
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h, lp.single_apply_ne]; intro h2; exact h (Sum.inr_injective h2)
lemma bv_inl (j i : ℕ) : bv j (.inl i) = 0 := by
  unfold bv; rw [lp.single_apply_ne]; exact Sum.inl_ne_inr

noncomputable def ev (k : ℕ ⊕ ℕ) : HH →L[ℂ] ℂ := innerSL ℂ (lp.single 2 k (1:ℂ))
lemma ev_apply (k : ℕ ⊕ ℕ) (v : HH) : ev k v = v k := by
  unfold ev
  rw [innerSL_apply_apply, lp.inner_single_left]; simp

noncomputable def ff (n : ℕ) : HH := if n % 2 = 0 then gv (n / 2) else av (n / 2)
noncomputable def pp (n : ℕ) : HH →L[ℂ] ℂ :=
  if n % 2 = 0 then ev (.inr (n / 2)) else ev (.inl (n / 2)) - ∑ j ∈ range (n / 2), (1 / (((n / 2 : ℕ) : ℂ) - j)) • ev (.inr j)

lemma ff_even (j : ℕ) : ff (2 * j) = gv j := by unfold ff; rw [if_pos (by omega)]; congr 1; omega
lemma ff_odd (j : ℕ) : ff (2 * j + 1) = av j := by unfold ff; rw [if_neg (by omega)]; congr 1; omega
lemma pp_even (j : ℕ) (v : HH) : pp (2 * j) v = v (.inr j) := by
  have h : 2 * j / 2 = j := by omega
  unfold pp; rw [if_pos (by omega), ev_apply, h]
lemma pp_odd (i : ℕ) (v : HH) : pp (2 * i + 1) v = v (.inl i) - ∑ j ∈ range i, (1 / ((i : ℂ) - j)) * v (.inr j) := by
  have h : (2 * i + 1) / 2 = i := by omega
  unfold pp; rw [if_neg (by omega), h]
  simp [ev_apply]

lemma biorth (n m : ℕ) : pp n (ff m) = if n = m then 1 else 0 := by
  obtain ⟨a, rfl | rfl⟩ : ∃ a, n = 2 * a ∨ n = 2 * a + 1 := ⟨n / 2, by omega⟩ <;>
  obtain ⟨b, rfl | rfl⟩ : ∃ b, m = 2 * b ∨ m = 2 * b + 1 := ⟨m / 2, by omega⟩
  · rw [pp_even, ff_even, gv_inr]
    by_cases h : a = b
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  · rw [pp_even, ff_odd, av_inr, if_neg (by omega)]
  · rw [pp_odd, ff_even, gv_inl, if_neg (show ¬ (2 * a + 1 = 2 * b) by omega)]
    simp only [gv_inr, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_range]
    split_ifs <;> simp
  · rw [pp_odd, ff_odd, av_inl]
    simp only [av_inr, mul_zero, sum_const_zero, sub_zero]
    by_cases h : a = b
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]

lemma sum_two {E : Type} [AddCommMonoid E] (f : ℕ → E) (n : ℕ) : ∑ m ∈ range (2 * n), f m = ∑ j ∈ range n, (f (2 * j) + f (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

noncomputable def SS (N : ℕ) : HH →L[ℂ] HH := ∑ m ∈ range N, (pp m).smulRight (ff m)
lemma SS_apply (N : ℕ) (v : HH) : SS N v = ∑ m ∈ range N, pp m v • ff m := by simp [SS]

lemma ev_sum {ι : Type} (s : Finset ι) (f : ι → HH) (k : ℕ ⊕ ℕ) : (∑ i ∈ s, f i : HH) k = ∑ i ∈ s, f i k := by
  rw [← ev_apply, map_sum]; simp only [ev_apply]

lemma smul_coord (z : ℂ) (v : HH) (k : ℕ ⊕ ℕ) : (z • v : HH) k = z * v k := by
  rw [← ev_apply, map_smul, ev_apply, smul_eq_mul]
lemma add_coord (u v : HH) (k : ℕ ⊕ ℕ) : (u + v : HH) k = u k + v k := by
  rw [← ev_apply, map_add, ev_apply, ev_apply]
lemma sub_coord (u v : HH) (k : ℕ ⊕ ℕ) : (u - v : HH) k = u k - v k := by
  rw [← ev_apply, map_sub, ev_apply, ev_apply]

lemma SS_inr (n j : ℕ) (v : HH) : SS (2 * n) v (.inr j) = if j < n then v (.inr j) else 0 := by
  rw [SS_apply, sum_two, ev_sum]
  simp only [pp_even, ff_even, ff_odd, add_coord, smul_coord, gv_inr, av_inr, mul_zero, add_zero, mul_ite, mul_one]
  rw [sum_ite_eq]
  simp

lemma SS_inl (n i : ℕ) (v : HH) : SS (2 * n) v (.inl i) =
    if i < n then v (.inl i) else ∑ j ∈ range n, v (.inr j) / ((i:ℂ) - j) := by
  rw [SS_apply, sum_two, ev_sum]
  simp only [pp_even, ff_even, ff_odd, add_coord, smul_coord, gv_inl, av_inl, mul_ite, mul_one, mul_zero]
  rw [sum_add_distrib, sum_ite_eq]
  simp only [mem_range]
  split_ifs with h
  · rw [pp_odd, ← sum_filter]
    have : (range n).filter (fun j => j < i) = range i := by
      ext x; simp only [mem_filter, mem_range]; omega
    rw [this]
    have e : ∑ a ∈ range i, v (.inr a) * (1 / ((i:ℂ) - a)) = ∑ j ∈ range i, 1 / ((i:ℂ) - j) * v (.inr j) := sum_congr rfl fun _ _ => mul_comm _ _
    rw [e]; ring
  · rw [add_zero]
    refine sum_congr rfl fun j hj => ?_
    rw [if_pos (by have := mem_range.1 hj; omega)]; ring

lemma SS_bound (n : ℕ) (v : HH) : ‖SS (2 * n) v‖ ≤ 9 * ‖v‖ := by
  refine hh_norm _ _ (by positivity) fun M => ?_
  have hn := hh_le v n
  have hA : 0 ≤ ∑ i ∈ range n, ‖v (.inl i)‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  have hB : 0 ≤ ∑ i ∈ range n, ‖v (.inr i)‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  have h2 : ∑ j ∈ range M, ‖SS (2 * n) v (.inr j)‖ ^ 2 ≤ ∑ j ∈ range n, ‖v (.inr j)‖ ^ 2 := by
    have : ∀ j, ‖SS (2 * n) v (.inr j)‖ ^ 2 = if j < n then ‖v (.inr j)‖ ^ 2 else 0 := fun j => by
      rw [SS_inr]; split_ifs <;> simp
    simp only [this]
    rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => by positivity
    exact mem_range.2 (mem_filter.1 hx).2
  have h1 : ∑ i ∈ range M, ‖SS (2 * n) v (.inl i)‖ ^ 2 ≤ ∑ i ∈ range n, ‖v (.inl i)‖ ^ 2 + 64 * ∑ j ∈ range n, ‖v (.inr j)‖ ^ 2 := by
    have h0 : ∑ i ∈ range M, ‖SS (2 * n) v (.inl i)‖ ^ 2 ≤ ∑ i ∈ range (n + M), ‖SS (2 * n) v (.inl i)‖ ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => by positivity
    refine h0.trans ?_
    rw [sum_range_add]
    refine add_le_add (le_of_eq (sum_congr rfl fun i hi => by rw [SS_inl, if_pos (mem_range.1 hi)])) ?_
    have hh := hilbert (fun l => ‖v (.inr (n - 1 - l))‖) (fun _ => norm_nonneg _) n M
    have hr : ∑ l ∈ range n, ‖v (.inr (n - 1 - l))‖ ^ 2 = ∑ j ∈ range n, ‖v (.inr j)‖ ^ 2 := sum_range_reflect (fun j => ‖v (.inr j)‖ ^ 2) n
    rw [hr] at hh
    refine le_trans (sum_le_sum fun k _ => ?_) hh
    rw [SS_inl, if_neg (by omega)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    refine (norm_sum_le _ _).trans ?_
    rw [← sum_range_reflect]
    refine sum_le_sum fun l hl => le_of_eq ?_
    have hl' := mem_range.1 hl
    rw [norm_div]
    congr 1
    have e : (((n + k : ℕ) : ℂ) - ((n - 1 - l : ℕ) : ℂ)) = ((k + l + 1 : ℝ) : ℂ) := by
      have : ((n - 1 - l : ℕ) : ℂ) = (n:ℂ) - 1 - l := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
      rw [this]; push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [mul_pow]
  nlinarith

lemma SS_ff (N m : ℕ) (h : m < N) : SS N (ff m) = ff m := by
  rw [SS_apply, sum_eq_single m]
  · rw [biorth, if_pos rfl, one_smul]
  · intro k _ hk; rw [biorth, if_neg hk, zero_smul]
  · intro hm; exact absurd (mem_range.2 h) hm

lemma SS_apart (v : HH) (hv : ∀ j, v (.inr j) = 0) : Tendsto (fun n => SS (2 * n) v) atTop (𝓝 v) := by
  have h1 : HasSum (fun k : ℕ ⊕ ℕ => lp.single 2 k (v k)) v := lp.hasSum_single (by norm_num) v
  have h2 : HasSum (fun i : ℕ => lp.single 2 (Sum.inl i : ℕ ⊕ ℕ) (v (.inl i))) v := by
    refine (Function.Injective.hasSum_iff Sum.inl_injective (f := fun k : ℕ ⊕ ℕ => lp.single 2 k (v k)) ?_).2 h1
    intro k hk
    rcases k with i | i
    · exact absurd ⟨i, rfl⟩ hk
    · simp only [hv]; simp
  refine h2.tendsto_sum_nat.congr fun n => ?_
  rw [SS_apply, sum_two]
  refine sum_congr rfl fun i _ => ?_
  rw [pp_even, hv, zero_smul, zero_add, pp_odd, ff_odd]
  simp only [hv, mul_zero, sum_const_zero, sub_zero]
  unfold av
  rw [← lp.single_smul]; simp

lemma SS_single (k : ℕ ⊕ ℕ) (z : ℂ) : Tendsto (fun n => SS (2 * n) (lp.single 2 k z)) atTop (𝓝 (lp.single 2 k z)) := by
  have hz : (lp.single 2 k z : HH) = z • lp.single 2 k (1:ℂ) := by rw [← lp.single_smul]; simp
  rw [hz]
  simp only [map_smul]
  refine Tendsto.const_smul ?_ z
  rcases k with i | j
  · exact SS_apart (av i) (av_inr i)
  · change Tendsto (fun n => SS (2 * n) (bv j)) atTop (𝓝 (bv j))
    have h1 : Tendsto (fun n => SS (2 * n) (gv j)) atTop (𝓝 (gv j)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop j] with n hn
      rw [← ff_even, SS_ff _ _ (by omega)]
    have h2 := SS_apart (gv j - bv j) (fun i => by rw [sub_coord, gv_inr, bv_inr, sub_self])
    have h3 := h1.sub h2
    have e : gv j - (gv j - bv j) = bv j := by abel
    rw [e] at h3
    refine h3.congr fun n => ?_
    rw [← map_sub, e]

lemma SS_even (v : HH) : Tendsto (fun n => SS (2 * n) v) atTop (𝓝 v) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1 : HasSum (fun k : ℕ ⊕ ℕ => lp.single 2 k (v k)) v := lp.hasSum_single (by norm_num) v
  obtain ⟨s, hs⟩ := (Metric.tendsto_atTop.1 h1) (ε / 20) (by positivity)
  have hs' := hs s le_rfl
  set q : HH := ∑ k ∈ s, lp.single 2 k (v k) with hq
  have h2 : Tendsto (fun n => SS (2 * n) q) atTop (𝓝 q) := by
    simp only [hq, map_sum]
    exact tendsto_finsetSum _ fun k _ => SS_single k _
  obtain ⟨n0, hn0⟩ := (Metric.tendsto_atTop.1 h2) (ε / 4) (by positivity)
  refine ⟨n0, fun n hn => ?_⟩
  have h3 := hn0 n hn
  rw [dist_eq_norm] at h3 hs' ⊢
  have h4 := SS_bound n (q - v)
  rw [map_sub] at h4
  have e : SS (2 * n) v - v = -(SS (2 * n) q - SS (2 * n) v) + (SS (2 * n) q - q) + (q - v) := by abel
  rw [e]
  refine lt_of_le_of_lt (norm_add₃_le) ?_
  rw [norm_neg]
  linarith

lemma coord_zero (v : HH) : Tendsto (fun n => v (.inr n)) atTop (𝓝 0) := by
  have h1 : Summable (fun k : ℕ ⊕ ℕ => ‖v k‖ ^ 2) := by
    have := (lp.memℓp v).summable (by norm_num)
    simpa using this
  have h2 := (h1.comp_injective (Sum.inr_injective)).tendsto_atTop_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h3 := h2.sqrt
  simpa [Function.comp_def, Real.sqrt_sq] using h3

lemma schauder : IsSchauderBasis ff pp := by
  refine ⟨biorth, fun v => ?_⟩
  simp only [← SS_apply]
  have h1 := SS_even v
  have h2 : Tendsto (fun n => SS (2 * n + 1) v) atTop (𝓝 v) := by
    have h3 : Tendsto (fun n => v (.inr n) • gv n) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h4 : Tendsto (fun n => ‖v (.inr n)‖ * 9) atTop (𝓝 0) := by
        have := (coord_zero v).norm.mul_const 9
        simpa using this
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h4
      rw [norm_smul]; gcongr; exact gv_norm n
    have h5 := h1.add h3
    rw [add_zero] at h5
    refine h5.congr fun n => ?_
    rw [SS_apply, SS_apply, sum_range_succ, pp_even, ff_even]
  rw [Metric.tendsto_atTop] at h1 h2 ⊢
  intro ε hε
  obtain ⟨n1, hn1⟩ := h1 ε hε
  obtain ⟨n2, hn2⟩ := h2 ε hε
  refine ⟨2 * n1 + 2 * n2, fun N hN => ?_⟩
  obtain ⟨a, rfl | rfl⟩ : ∃ a, N = 2 * a ∨ N = 2 * a + 1 := ⟨N / 2, by omega⟩
  · exact hn1 a (by omega)
  · exact hn2 a (by omega)

/-! ### the rearrangement -/
def sig : ℕ ≃ ℕ where
  toFun k := if k % 3 = 2 then 2 * (k / 3) + 1 else 2 * (2 * (k / 3) + k % 3)
  invFun m := if m % 2 = 1 then 3 * (m / 2) + 2 else 3 * (m / 2 / 2) + m / 2 % 2
  left_inv k := by
    by_cases h : k % 3 = 2
    · simp only [h, if_true]
      rw [if_pos (by omega)]; omega
    · simp only [h, if_false]
      rw [if_neg (by omega)]; omega
  right_inv m := by
    by_cases h : m % 2 = 1
    · simp only [h, if_true]
      rw [if_pos (by omega)]; omega
    · simp only [h, if_false]
      rw [if_neg (by omega)]; omega

lemma sig0 (k : ℕ) : sig (3 * k) = 2 * (2 * k) := by
  change (if 3 * k % 3 = 2 then _ else _) = _
  rw [if_neg (by omega)]; omega
lemma sig1 (k : ℕ) : sig (3 * k + 1) = 2 * (2 * k + 1) := by
  change (if (3 * k + 1) % 3 = 2 then _ else _) = _
  rw [if_neg (by omega)]; omega
lemma sig2 (k : ℕ) : sig (3 * k + 2) = 2 * k + 1 := by
  change (if (3 * k + 2) % 3 = 2 then _ else _) = _
  rw [if_pos (by omega)]; omega

lemma sum_sig (t : ℕ → ℂ) (n : ℕ) : ∑ k ∈ range (3 * n), t (sig k) = ∑ m ∈ range (2 * n), t m + ∑ j ∈ Ico n (2 * n), t (2 * j) := by
  have h1 : ∑ k ∈ range (3 * n), t (sig k) = ∑ j ∈ range (2 * n), t (2 * j) + ∑ j ∈ range n, t (2 * j + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ, ih,
        show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ _ (2 * n + 1), sum_range_succ _ (2 * n), sum_range_succ _ n,
        sig0, show 3 * n + 1 + 1 = 3 * n + 2 by ring, sig1, sig2]
      ring
  have h2 : ∑ j ∈ range (2 * n), t (2 * j) = ∑ j ∈ range n, t (2 * j) + ∑ j ∈ Ico n (2 * n), t (2 * j) :=
    (sum_range_add_sum_Ico _ (by omega)).symm
  rw [h1, h2, sum_two, sum_add_distrib]; ring

noncomputable def RR (n : ℕ) : HH →L[ℂ] HH := ∑ j ∈ Ico n (2 * n), (ev (.inr j)).smulRight (gv j)
lemma RR_apply (n : ℕ) (x : HH) : RR n x = ∑ j ∈ Ico n (2 * n), x (.inr j) • gv j := by simp [RR, ev_apply]

lemma sepHH : TopologicalSpace.SeparableSpace HH := by
  rw [← TopologicalSpace.isSeparable_univ_iff]
  have h1 : TopologicalSpace.IsSeparable (Set.range ff) := (Set.countable_range ff).isSeparable
  refine (h1.span (R := ℂ)).closure.mono fun v _ => ?_
  refine mem_closure_of_tendsto (schauder.2 v) (Eventually.of_forall fun N => ?_)
  exact Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)

lemma rank_one (φ : HH →L[ℂ] ℂ) (x : HH) : IsTraceClass (φ.smulRight x) := by
  set y := (InnerProductSpace.toDual ℂ HH).symm φ with hy
  refine ⟨fun k => if k = 0 then x else 0, fun _ => y, ?_, fun v => ?_⟩
  · refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
    have hk' : k ≠ 0 := by simpa using hk
    simp [hk']
  · rw [tsum_eq_single 0]
    · simp [hy]
    · intro k hk; simp [hk]

lemma card_eq_sum_ones_real (s : Finset ℕ) : (s.card : ℝ) = ∑ _ ∈ s, (1:ℝ) := by simp

lemma norm_bsum (n : ℕ) : ‖∑ j ∈ Ico n (2 * n), bv j‖ ≤ Real.sqrt n := by
  refine hh_norm _ _ (Real.sqrt_nonneg _) fun M => ?_
  rw [Real.sq_sqrt (by positivity)]
  simp only [ev_sum, bv_inl, bv_inr, sum_const_zero, norm_zero]
  have : ∀ i, ‖(∑ j ∈ Ico n (2 * n), if i = j then (1:ℂ) else 0)‖ ^ 2 = if i ∈ Ico n (2 * n) then 1 else 0 := fun i => by
    rw [sum_ite_eq]; split_ifs <;> simp
  simp only [this]
  rw [← sum_filter, ← card_eq_sum_ones_real]
  have h2 : ((range M).filter (fun i => i ∈ Ico n (2 * n))).card ≤ (Ico n (2 * n)).card :=
    card_le_card fun x hx => (mem_filter.1 hx).2
  rw [Nat.card_Ico] at h2
  have : (((range M).filter (fun i => i ∈ Ico n (2 * n))).card : ℝ) ≤ n := by
    exact_mod_cast h2.trans (by omega)
  simpa using this

lemma norm_asum (n : ℕ) : ‖∑ j ∈ Ico n (2 * n), av j‖ ≤ Real.sqrt n := by
  refine hh_norm _ _ (Real.sqrt_nonneg _) fun M => ?_
  rw [Real.sq_sqrt (by positivity)]
  simp only [ev_sum, av_inl, av_inr, sum_const_zero, norm_zero]
  have : ∀ i, ‖(∑ j ∈ Ico n (2 * n), if i = j then (1:ℂ) else 0)‖ ^ 2 = if i ∈ Ico n (2 * n) then 1 else 0 := fun i => by
    rw [sum_ite_eq]; split_ifs <;> simp
  simp only [this]
  rw [← sum_filter, ← card_eq_sum_ones_real]
  have h2 : ((range M).filter (fun i => i ∈ Ico n (2 * n))).card ≤ (Ico n (2 * n)).card :=
    card_le_card fun x hx => (mem_filter.1 hx).2
  rw [Nat.card_Ico] at h2
  have : (((range M).filter (fun i => i ∈ Ico n (2 * n))).card : ℝ) ≤ n := by
    exact_mod_cast h2.trans (by omega)
  simpa using this

lemma RR_b (n : ℕ) : RR n (∑ j ∈ Ico n (2 * n), bv j) = ∑ j ∈ Ico n (2 * n), gv j := by
  rw [RR_apply]
  refine sum_congr rfl fun j hj => ?_
  rw [ev_sum]
  simp only [bv_inr]
  rw [sum_ite_eq, if_pos hj, one_smul]

lemma pair (n : ℕ) : inner ℂ (∑ i ∈ Ico n (2 * n), av i) (∑ j ∈ Ico n (2 * n), gv j) =
    ((∑ m ∈ range n, ∑ l ∈ range m, 1 / ((l:ℝ) + 1) : ℝ) : ℂ) := by
  rw [sum_inner]
  have h1 : ∀ i, inner ℂ (av i) (∑ j ∈ Ico n (2 * n), gv j) = ∑ j ∈ Ico n (2 * n), gv j (.inl i) := fun i => by
    have := ev_apply (.inl i) (∑ j ∈ Ico n (2 * n), gv j)
    rw [ev_sum] at this
    rw [← this]; rfl
  simp only [h1, gv_inl]
  rw [sum_Ico_eq_sum_range, show 2 * n - n = n by omega]
  push_cast
  refine sum_congr rfl fun m hm => ?_
  have hm' := mem_range.1 hm
  rw [← sum_filter]
  have e : (Ico n (2 * n)).filter (fun j => j < n + m) = Ico n (n + m) := by
    ext x; simp only [mem_filter, mem_Ico]; omega
  rw [e, sum_Ico_eq_sum_range, show n + m - n = m by omega, ← sum_range_reflect]
  refine sum_congr rfl fun l hl => ?_
  have hl' := mem_range.1 hl
  have e2 : ((m - 1 - l : ℕ) : ℂ) = (m:ℂ) - 1 - l := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  push_cast [e2]
  congr 1; ring

theorem not_indep : ¬ OrderIndependent := by
  intro hOI
  haveI := sepHH
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ HH
  -- weak convergence to zero of the block operators
  have hweak : ∀ (x : HH) (φ : HH →L[ℂ] ℂ), Tendsto (fun n => φ (RR n x)) atTop (𝓝 0) := by
    intro x φ
    have h1 := hOI HH (φ.smulRight x) (rank_one φ x) ff pp schauder _ b sig
    have h2 := hOI HH (φ.smulRight x) (rank_one φ x) ff pp schauder _ b (Equiv.refl ℕ)
    have t3 : Tendsto (fun n : ℕ => 3 * n) atTop atTop := tendsto_id.const_mul_atTop' (by norm_num)
    have t2 : Tendsto (fun n : ℕ => 2 * n) atTop atTop := tendsto_id.const_mul_atTop' (by norm_num)
    have h3 := (h1.comp t3).sub (h2.comp t2)
    rw [sub_self] at h3
    refine h3.congr fun n => ?_
    simp only [Function.comp_apply, Equiv.refl_apply]
    rw [sum_sig (fun k => pp k ((φ.smulRight x) (ff k))) n, add_sub_cancel_left, RR_apply, map_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [ff_even, pp_even, ContinuousLinearMap.smulRight_apply, smul_coord, map_smul, smul_eq_mul]
    ring
  have hptw : ∀ x : HH, ∃ C, ∀ n, ‖RR n x‖ ≤ C := by
    intro x
    obtain ⟨C, hC⟩ := banach_steinhaus (g := fun n => innerSL ℂ (RR n x)) (fun w => by
      have h1 := (hweak x (innerSL ℂ w)).norm
      obtain ⟨C, hC⟩ := h1.bddAbove_range
      refine ⟨C, fun n => ?_⟩
      have h2 := hC ⟨n, rfl⟩
      simp only [innerSL_apply_apply] at h2 ⊢
      rwa [← inner_conj_symm, RCLike.norm_conj])
    refine ⟨C, fun n => ?_⟩
    have := hC n
    rwa [innerSL_apply_norm] at this
  obtain ⟨C, hC⟩ := banach_steinhaus hptw
  have hmain : ∀ n : ℕ, ∑ m ∈ range n, ∑ l ∈ range m, 1 / ((l:ℝ) + 1) ≤ C * n := by
    intro n
    have h1 := norm_inner_le_norm (𝕜 := ℂ) (∑ i ∈ Ico n (2 * n), av i) (RR n (∑ j ∈ Ico n (2 * n), bv j))
    rw [RR_b, pair, Complex.norm_real] at h1
    have h2 : ‖∑ j ∈ Ico n (2 * n), gv j‖ ≤ C * Real.sqrt n := by
      rw [← RR_b]
      refine ((RR n).le_opNorm _).trans ?_
      have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
      exact mul_le_mul (hC n) (norm_bsum n) (norm_nonneg _) hC0
    have h3 : ‖∑ i ∈ Ico n (2 * n), av i‖ * ‖∑ j ∈ Ico n (2 * n), gv j‖ ≤ Real.sqrt n * (C * Real.sqrt n) :=
      mul_le_mul (norm_asum n) h2 (norm_nonneg _) (Real.sqrt_nonneg _)
    have h4 : Real.sqrt n * (C * Real.sqrt n) = C * n := by
      have := Real.mul_self_sqrt (by positivity : (0:ℝ) ≤ n)
      calc _ = C * (Real.sqrt n * Real.sqrt n) := by ring
        _ = _ := by rw [this]
    exact (le_abs_self _).trans (h1.trans (h3.trans h4.le))
  have hdiv := Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨m, hm⟩ := ((hdiv.eventually_gt_atTop (2 * C)).and (eventually_gt_atTop 0)).exists
  have h1 := hmain (m + m)
  rw [sum_range_add] at h1
  have h2 : (m:ℝ) * ∑ l ∈ range m, 1 / ((l:ℝ) + 1) ≤ ∑ x ∈ range m, ∑ l ∈ range (m + x), 1 / ((l:ℝ) + 1) := by
    have : ∑ x ∈ range m, ∑ l ∈ range m, 1 / ((l:ℝ) + 1) = (m:ℝ) * ∑ l ∈ range m, 1 / ((l:ℝ) + 1) := by
      rw [sum_const, card_range, nsmul_eq_mul]
    rw [← this]
    exact sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => by positivity
  have h3 : 0 ≤ ∑ x ∈ range m, ∑ l ∈ range x, 1 / ((l:ℝ) + 1) := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm.2
  push_cast at h1
  nlinarith [hm.1]

end cond
end OMAProof476235

theorem OMA.solution : type_of% @OMA.S_mo_476235.main := by
  refine ⟨?_, OMAProof476235.not_indep⟩
  intro H _ _ _ _ T hT f π hS ι b
  obtain ⟨x, y, hxy, hT'⟩ := hT
  rw [OMAProof476235.trace_eq T x y hxy hT' b]
  exact OMAProof476235.core T x y hxy hT' f π hS
