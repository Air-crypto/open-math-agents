import OMAStatements.S_mo_71471

open MeasureTheory Finset OMA.S_mo_71471

private lemma coord_integrable (b a : ℝ) (j : ℕ) :
    Integrable (fun x : ℝ => x ^ j) (volume.restrict (Set.Ioc b a)) := by
  have hc : Continuous (fun x : ℝ => x ^ j) := continuous_id.pow j
  exact hc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

private lemma coord_integral {b a : ℝ} (h : b ≤ a) (j : ℕ) :
    (∫ x in Set.Ioc b a, x ^ j) = moment b a j := by
  rw [← intervalIntegral.integral_of_le h, integral_pow]
  rfl

private lemma expand_box {n k m : ℕ} (x : Fin n → ℝ) :
    (∑ i, x i ^ 2) ^ k * (∑ i, x i) ^ m =
      ∑ p ∈ piAntidiag (univ : Finset (Fin n)) k,
        ∑ q ∈ piAntidiag (univ : Finset (Fin n)) m,
          (Nat.multinomial univ p : ℝ) * (Nat.multinomial univ q : ℝ) *
            ∏ i, x i ^ (2 * p i + q i) := by
  rw [sum_pow_eq_sum_piAntidiag, sum_pow_eq_sum_piAntidiag, sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun q _ => ?_
  simp_rw [pow_add, pow_mul, prod_mul_distrib]
  ring

private lemma integral_cube_closed {b a : ℝ} (h : b ≤ a) (n k m : ℕ) :
    boxMoment b a n k m =
      ∑ p ∈ piAntidiag (univ : Finset (Fin n)) k,
        ∑ q ∈ piAntidiag (univ : Finset (Fin n)) m,
          (Nat.multinomial univ p : ℝ) * (Nat.multinomial univ q : ℝ) *
            ∏ i, moment b a (2 * p i + q i) := by
  have hi (p q : Fin n → ℕ) :
      Integrable (fun x : Fin n → ℝ =>
        (Nat.multinomial univ p : ℝ) * (Nat.multinomial univ q : ℝ) *
          ∏ i, x i ^ (2 * p i + q i))
        (Measure.pi fun _ : Fin n => (volume : Measure ℝ).restrict (Set.Ioc b a)) :=
    (Integrable.fintype_prod fun i => coord_integrable b a (2 * p i + q i)).const_mul _
  unfold boxMoment
  simp_rw [expand_box (k := k) (m := m)]
  rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ fun q _ => hi p q)]
  refine sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ (fun q _ => hi p q)]
  refine sum_congr rfl fun q _ => ?_
  rw [integral_const_mul, integral_fintype_prod_eq_prod (fun i (x : ℝ) => x ^ (2 * p i + q i))]
  simp_rw [coord_integral h]


private lemma box_integrable (b a : ℝ) (n k m : ℕ) :
    Integrable (fun x : Fin n → ℝ => (∑ i, x i ^ 2) ^ k * (∑ i, x i) ^ m)
      (Measure.pi fun _ : Fin n => (volume : Measure ℝ).restrict (Set.Ioc b a)) := by
  simp_rw [expand_box (k := k) (m := m)]
  apply integrable_finsetSum
  intro p _
  apply integrable_finsetSum
  intro q _
  exact (Integrable.fintype_prod fun i => coord_integrable b a (2 * p i + q i)).const_mul _

private lemma expand_step (u v w : ℝ) (k m : ℕ) :
    (u ^ 2 + v) ^ k * (u + w) ^ m =
      ∑ p ∈ range (k + 1), ∑ q ∈ range (m + 1),
        (k.choose p : ℝ) * (m.choose q : ℝ) *
          (u ^ (2 * p + q) * (v ^ (k - p) * w ^ (m - q))) := by
  rw [add_pow, add_pow, sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [pow_add, pow_mul]
  ring

private lemma box_step {b a : ℝ} (h : b ≤ a) (n k m : ℕ) :
    boxMoment b a (n + 1) k m =
      ∑ p ∈ range (k + 1), ∑ q ∈ range (m + 1),
        (k.choose p : ℝ) * (m.choose q : ℝ) *
          moment b a (2 * p + q) * boxMoment b a n (k - p) (m - q) := by
  let μ := (volume : Measure ℝ).restrict (Set.Ioc b a)
  let ν := Measure.pi fun _ : Fin n => μ
  change (∫ x : Fin (n + 1) → ℝ, _ ∂Measure.pi (fun _ : Fin (n + 1) => μ)) = _
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have he : MeasurePreserving e (Measure.pi fun _ : Fin (n + 1) => μ) (μ.prod ν) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0
  rw [← (he.symm e).integral_comp']
  simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Fin.sum_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
    Fin.zero_succAbove, cast_eq, Fin.cons_zero]
  simp_rw [expand_step _ _ _ k m]
  have hi (p q : ℕ) :
      Integrable (fun x : ℝ × (Fin n → ℝ) => (k.choose p : ℝ) * (m.choose q : ℝ) *
        (x.1 ^ (2 * p + q) *
          ((∑ i, x.2 i ^ 2) ^ (k - p) * (∑ i, x.2 i) ^ (m - q)))) (μ.prod ν) :=
    ((coord_integrable b a (2 * p + q)).mul_prod (box_integrable b a n (k - p) (m - q))).const_mul _
  rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ fun q _ => hi p q)]
  refine sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ (fun q _ => hi p q)]
  refine sum_congr rfl fun q _ => ?_
  rw [integral_const_mul, integral_prod_mul (fun x : ℝ => x ^ (2 * p + q))
    (fun x : Fin n → ℝ => (∑ i, x i ^ 2) ^ (k - p) * (∑ i, x i) ^ (m - q))]
  change _ * ((∫ x in Set.Ioc b a, x ^ (2 * p + q)) * _) = _
  rw [coord_integral h]
  unfold boxMoment
  simp only [mul_assoc, ν, μ]


private lemma table_eq_box {b a : ℝ} (h : b ≤ a) (n : ℕ) :
    ∀ k m, boxMoment b a n k m = boxTable b a n k m := by
  induction n with
  | zero =>
    intro k m
    cases k <;> cases m <;> simp [boxMoment, boxTable, Measure.real]
  | succ n ih =>
    intro k m
    rw [box_step h, boxTable]
    simp_rw [ih]

private lemma moment_rev (b a : ℝ) (j : ℕ) :
    moment b a j = -moment a b j := by
  unfold moment
  rw [← neg_div, neg_sub]

private lemma table_rev (b a : ℝ) (n : ℕ) :
    ∀ k m, boxTable b a n k m = (-1 : ℝ) ^ n * boxTable a b n k m := by
  induction n with
  | zero => simp [boxTable]
  | succ n ih =>
    intro k m
    rw [boxTable, boxTable, pow_succ']
    simp_rw [mul_sum]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    rw [moment_rev b a, ih]
    ring

private lemma closed_rev (b a : ℝ) (n k m : ℕ) :
    (∑ p ∈ piAntidiag (univ : Finset (Fin n)) k,
        ∑ q ∈ piAntidiag (univ : Finset (Fin n)) m,
          (Nat.multinomial univ p : ℝ) * (Nat.multinomial univ q : ℝ) *
            ∏ i, moment b a (2 * p i + q i)) =
    (-1 : ℝ) ^ n *
      (∑ p ∈ piAntidiag (univ : Finset (Fin n)) k,
        ∑ q ∈ piAntidiag (univ : Finset (Fin n)) m,
          (Nat.multinomial univ p : ℝ) * (Nat.multinomial univ q : ℝ) *
            ∏ i, moment a b (2 * p i + q i)) := by
  simp_rw [mul_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  simp_rw [moment_rev b a, ← neg_one_mul (moment a b _), prod_mul_distrib]
  simp only [prod_const, card_univ, Fintype.card_fin]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_71471.main := by
  intro b a n k m
  by_cases h : b ≤ a
  · simpa only [orientedBoxMoment, if_pos h] using
      And.intro (table_eq_box h n k m) (integral_cube_closed h n k m)
  · have h' : a ≤ b := le_of_not_ge h
    simp only [orientedBoxMoment, if_neg h]
    exact ⟨by rw [table_eq_box h', table_rev b a],
      by rw [integral_cube_closed h', closed_rev b a]⟩

