import OMAStatements.S_mo_149604

open scoped Interval

namespace OMA.S_mo_149604

private theorem expPolyDeriv (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => 1 - Real.exp (-y) *
      ∑ j ∈ Finset.range (k + 1), y ^ j / (j.factorial : ℝ))
      (Real.exp (-x) * x ^ k / (k.factorial : ℝ)) x := by
  have he : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
    simpa using ((hasDerivAt_id x).neg.exp)
  induction k with
  | zero => simpa using (he.const_sub 1)
  | succ k ih =>
    have hd := (((hasDerivAt_id x).pow (k + 1)).div_const
      (((k + 1).factorial : ℕ) : ℝ))
    have h := ih.sub (he.mul hd)
    simp only [Finset.sum_range_succ (n := k + 1), mul_add]
    simp only [← sub_sub]
    convert h using 1 <;> try rfl
    simp only [id, Nat.add_sub_cancel, mul_one]
    rw [Nat.factorial_succ, Nat.cast_mul]
    push_cast
    have hf : ((k.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    simp [Pi.pow_apply]

private theorem pFormula (k : ℕ) (t : ℝ) :
    P k t = 1 - Real.exp (-t) * ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ) := by
  cases k with
  | zero => simp [P]
  | succ k =>
    rw [P, Real.Gamma_nat_eq_factorial]
    rw [← intervalIntegral.integral_div]
    have hc : Continuous (fun x : ℝ => Real.exp (-x) * x ^ k / (k.factorial : ℝ)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => expPolyDeriv k x) (hc.intervalIntegrable 0 t)]
    have hzero : (∑ j ∈ Finset.range (k + 1), (0 : ℝ) ^ j / (j.factorial : ℝ)) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb
        simp [zero_pow hb]
      · simp
    simp [hzero]

private theorem expSum (t : ℝ) :
    HasSum (fun j : ℕ => t ^ j / (j.factorial : ℝ)) (Real.exp t) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp t

private theorem pTail (k : ℕ) (t : ℝ) :
    P k t = Real.exp (-t) * ∑' j : ℕ, t ^ (j + k) / ((j + k).factorial : ℝ) := by
  have h := (expSum t).summable.sum_add_tsum_nat_add k
  rw [(expSum t).tsum_eq] at h
  have he : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [pFormula, ← he, ← h, mul_add]
  ring

private theorem pNonneg (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ P k t := by
  rw [pTail]
  exact mul_nonneg (Real.exp_nonneg _) (tsum_nonneg (fun j => by positivity))

private theorem pLeOne (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : P k t ≤ 1 := by
  rw [pFormula]
  have h : 0 ≤ Real.exp (-t) * ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ) := by
    positivity
  linarith

private theorem lowerWeight {k m : ℕ} (hkm : k ≤ m) {t r : ℝ}
    (ht : 0 ≤ t) (hr : 0 < r) (hr₁ : r ≤ 1) :
    1 - Real.exp (t * (r - 1)) / r ^ m ≤ P k t := by
  have hs : r ^ m * (∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ)) ≤
      Real.exp (t * r) := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ j ∈ Finset.range k, (t * r) ^ j / (j.factorial : ℝ) := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        rw [mul_pow]
        calc
          _ ≤ r ^ j * (t ^ j / (j.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_of_le_one hr.le hr₁ ((Finset.mem_range.mp hj).le.trans hkm))
              (by positivity)
          _ = _ := by ring
      _ ≤ _ := by
        rw [← (expSum (t * r)).tsum_eq]
        exact (expSum (t * r)).summable.sum_le_tsum _ (fun j _ => by positivity)
  have he : Real.exp (-t) * Real.exp (t * r) = Real.exp (t * (r - 1)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hm := mul_le_mul_of_nonneg_left hs (Real.exp_nonneg (-t))
  rw [he] at hm
  have hbound : Real.exp (-t) * (∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ)) ≤
      Real.exp (t * (r - 1)) / r ^ m := by
    apply (le_div_iff₀ (pow_pos hr _)).2
    convert hm using 1
    ring
  rw [pFormula]
  linarith

private theorem upperWeight {k m : ℕ} (hmk : m < k) {t s : ℝ}
    (ht : 0 ≤ t) (hs : 1 ≤ s) :
    P k t ≤ Real.exp (t * (s - 1)) / s ^ (m + 1) := by
  have hs₀ : 0 < s := by linarith
  have sumT := (summable_nat_add_iff k).2 (expSum t).summable
  have sumS := (summable_nat_add_iff k).2 (expSum (t * s)).summable
  have hterm : ∀ j : ℕ, s ^ (m + 1) * (t ^ (j + k) / ((j + k).factorial : ℝ)) ≤
      (t * s) ^ (j + k) / ((j + k).factorial : ℝ) := by
    intro j
    rw [mul_pow]
    calc
      _ ≤ s ^ (j + k) * (t ^ (j + k) / ((j + k).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hs (by omega)) (by positivity)
      _ = _ := by ring
  have htail : s ^ (m + 1) * (∑' j : ℕ, t ^ (j + k) / ((j + k).factorial : ℝ)) ≤
      Real.exp (t * s) := by
    rw [← tsum_mul_left]
    refine ((sumT.mul_left _).tsum_le_tsum hterm sumS).trans ?_
    have h := (expSum (t * s)).summable.sum_add_tsum_nat_add k
    rw [(expSum (t * s)).tsum_eq] at h
    have hp : 0 ≤ ∑ j ∈ Finset.range k, (t * s) ^ j / (j.factorial : ℝ) := by positivity
    linarith
  have he : Real.exp (-t) * Real.exp (t * s) = Real.exp (t * (s - 1)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hm := mul_le_mul_of_nonneg_left htail (Real.exp_nonneg (-t))
  rw [he] at hm
  rw [pTail]
  apply (le_div_iff₀ (pow_pos hs₀ _)).2
  convert hm using 1
  ring

theorem cutoffBounds (n m : ℕ) (a t r s : ℝ) (ha : 0 ≤ a) (ht : 0 < t)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hs : 1 ≤ s) :
    (1 - Real.exp (t * (r - 1)) / r ^ m) * binomCut n m a ≤ S n a t ∧
    S n a t ≤ binomCut n m a + Real.exp (t * (s - 1)) / s ^ (m + 1) *
      ((1 + a) ^ n - binomCut n m a) := by
  let low := (Finset.range (n + 1)).filter (fun k => k ≤ m)
  let high := (Finset.range (n + 1)).filter (fun k => ¬ k ≤ m)
  let w (k : ℕ) : ℝ := (n.choose k : ℝ) * a ^ k
  have hw (k : ℕ) : 0 ≤ w k := by dsimp [w]; positivity
  have hsplit : S n a t =
      (∑ k ∈ low, w k * P k t) + (∑ k ∈ high, w k * P k t) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun k => k ≤ m) _).symm
  have hbin : (1 + a) ^ n = (∑ k ∈ low, w k) + (∑ k ∈ high, w k) := by
    rw [Finset.sum_filter_add_sum_filter_not (p := fun k => k ≤ m)]
    rw [add_comm, add_pow]
    simp [w, mul_comm]
  have hhigh : (1 + a) ^ n - binomCut n m a = ∑ k ∈ high, w k := by
    rw [hbin]
    change (∑ k ∈ low, w k) + (∑ k ∈ high, w k) - (∑ k ∈ low, w k) = _
    ring
  constructor
  · rw [hsplit]
    change (1 - Real.exp (t * (r - 1)) / r ^ m) * (∑ k ∈ low, w k) ≤ _
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ k ∈ low, w k * P k t := by
        refine Finset.sum_le_sum (fun k hk => ?_)
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left
          (lowerWeight (Finset.mem_filter.mp hk).2 ht.le hr hr₁) (hw k)
      _ ≤ _ := le_add_of_nonneg_right
        (Finset.sum_nonneg (fun k _ => mul_nonneg (hw k) (pNonneg k ht.le)))
  · rw [hsplit, hhigh]
    change _ ≤ (∑ k ∈ low, w k) + Real.exp (t * (s - 1)) / s ^ (m + 1) * _
    rw [Finset.mul_sum]
    apply add_le_add
    · exact Finset.sum_le_sum (fun k _ => mul_le_of_le_one_right (hw k) (pLeOne k ht.le))
    · refine Finset.sum_le_sum (fun k hk => ?_)
      rw [mul_comm (w k)]
      exact mul_le_mul_of_nonneg_right
        (upperWeight (Nat.lt_of_not_ge (Finset.mem_filter.mp hk).2) ht.le hs) (hw k)

theorem witnesses : S 2 1 1 < binomCut 2 1 1 ∧ binomCut 2 1 10 < S 2 10 1 := by
  have hlo := Real.exp_one_gt_d9
  have hhi := Real.exp_one_lt_d9
  have he : 0 < Real.exp 1 := Real.exp_pos _
  have hfilter : (Finset.range (2 + 1)).filter (fun k => k ≤ 1) = Finset.range 2 := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp only [binomCut, hfilter]
  norm_num [S, Finset.sum_range_succ, pFormula, Nat.choose, Real.exp_neg]
  constructor <;> field_simp <;> linarith

end OMA.S_mo_149604

open OMA.S_mo_149604 in
theorem OMA.solution : type_of% @OMA.S_mo_149604.main := by
  refine ⟨?_, witnesses, cutoffBounds⟩
  intro n a t _
  simp only [S, pFormula]
