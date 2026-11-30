import OMAStatements.S_mo_181255

open OMA.S_mo_181255 Matrix

namespace CommonKernelCount

variable {K : Type} [Field K] [Fintype K] {n : ℕ}
variable (E : Finset (Fin n × Fin n))

omit [Fintype K] in
private theorem parameterDimension :
    Module.finrank K (PatternMatrices K E) = E.card := by
  change Module.finrank K ((j : Fin n) → {i : Fin n // (i, j) ∈ E} → K) = _
  rw [Module.finrank_pi_fintype]
  simp_rw [Module.finrank_pi]
  rw [← Fintype.card_sigma]
  refine (Fintype.card_congr ?_).trans (Fintype.card_coe E)
  exact
    { toFun := fun x => ⟨(x.2.val, x.1), x.2.property⟩
      invFun := fun x => ⟨x.val.2, ⟨x.val.1, x.property⟩⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }

private noncomputable def columnMap (v : Fin n → K) :
    PatternMatrices K E →ₗ[K] (↥(neighbors E v) → K) where
  toFun A j := (v ᵥ* toMatrix A) j.val
  map_add' A B := by
    funext j
    simp only [vecMul, dotProduct, toMatrix, Pi.add_apply,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp [mul_add]
  map_smul' c A := by
    funext j
    simp only [vecMul, dotProduct, toMatrix, RingHom.id_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp [mul_left_comm]

omit [Fintype K] in
private theorem columnMap_surj (v : Fin n → K) :
    Function.Surjective (columnMap E v) := by
  classical
  intro y
  have row (j : ↥(neighbors E v)) :
      ∃ i : Fin n, (i, j.val) ∈ E ∧ v i ≠ 0 := (Finset.mem_filter.mp j.property).2
  choose i hi hv using row
  let A : PatternMatrices K E := fun j k =>
    if hj : j ∈ neighbors E v then
      if k.val = i ⟨j, hj⟩ then y ⟨j, hj⟩ / v k.val else 0
    else 0
  refine ⟨A, ?_⟩
  funext j
  change (∑ k, v k * toMatrix A k j.val) = _
  rw [Finset.sum_eq_single (i j)]
  · simp [toMatrix, A, hi j, j.property, hv j, mul_div_cancel₀]
  · intro k _ hk
    by_cases hh : (k, j.val) ∈ E <;> simp [toMatrix, A, hh, j.property, hk]
  · simp

omit [Fintype K] in
private theorem columnMap_ker (v : Fin n → K) (A : PatternMatrices K E) :
    A ∈ LinearMap.ker (columnMap E v) ↔ v ᵥ* toMatrix A = 0 := by
  classical
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    funext j
    by_cases hj : j ∈ neighbors E v
    · exact congrFun h ⟨j, hj⟩
    · have hn : ¬ ∃ i, (i, j) ∈ E ∧ v i ≠ 0 := by
        simpa [neighbors] using hj
      change (∑ i, v i * toMatrix A i j) = 0
      apply Finset.sum_eq_zero
      intro i _
      by_cases he : (i, j) ∈ E
      · have hvi : v i = 0 := by
          by_contra hv
          exact hn ⟨i, he, hv⟩
        simp [hvi]
      · simp [toMatrix, he]
  · intro h
    funext j
    exact congrFun h j.val

omit [Fintype K] in
private theorem leftKernelDim (M : Matrix (Fin n) (Fin n ⊕ Fin n) K) :
    M.rank + Module.finrank K (LinearMap.ker M.vecMulLinear) = n := by
  have h := M.vecMulLinear.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at h
  have hr : Module.finrank K (LinearMap.range M.vecMulLinear) = M.rank := by
    rw [← Matrix.mulVecLin_transpose, ← Matrix.rank, Matrix.rank_transpose]
  rwa [hr] at h

omit [Fintype K] in
private theorem parameterKernelDim (v : Fin n → K) :
    (neighbors E v).card + Module.finrank K (LinearMap.ker (columnMap E v)) = E.card := by
  have h := (columnMap E v).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (columnMap_surj E v), finrank_top, Module.finrank_pi,
    Fintype.card_coe, parameterDimension E] at h
  exact h

private theorem countAsSum {V : Type} [Fintype V] (P : V → Prop) [DecidablePred P]
    {W : Type} [Fintype W] (e : {x : V // P x} ≃ W) :
    (∑ x : V, (if P x then 1 else 0 : ℚ)) = (Fintype.card W : ℚ) := by
  rw [Finset.sum_boole, ← Fintype.card_congr e]
  congr 1
  simp [Fintype.card_subtype]

private theorem qPositive : (0 : ℚ) < (Fintype.card K : ℚ) := by
  exact_mod_cast Fintype.card_pos (α := K)

open Classical in
private theorem weightAsAverage
    (A B : PatternMatrices K E) :
    1 / (Fintype.card K : ℚ) ^ (fromCols (toMatrix A) (toMatrix B)).rank =
      (∑ v : Fin n → K, (if v ᵥ* toMatrix A = 0 ∧ v ᵥ* toMatrix B = 0 then 1 else 0 : ℚ)) /
        (Fintype.card K : ℚ) ^ n := by
  classical
  let M := fromCols (toMatrix A) (toMatrix B)
  have hh (v : Fin n → K) :
      (v ᵥ* toMatrix A = 0 ∧ v ᵥ* toMatrix B = 0) ↔ v ∈ LinearMap.ker M.vecMulLinear := by
    rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply]
    dsimp only [M]
    rw [Matrix.vecMul_fromCols]
    constructor
    · rintro ⟨ha, hb⟩
      rw [ha, hb]
      funext i
      cases i <;> rfl
    · intro h
      exact ⟨funext fun i => congrFun h (Sum.inl i), funext fun i => congrFun h (Sum.inr i)⟩
  rw [countAsSum _ (Equiv.subtypeEquivRight hh),
    Module.card_eq_pow_finrank (K := K) (V := LinearMap.ker M.vecMulLinear)]
  push_cast
  have hp : (Fintype.card K : ℚ) ≠ 0 := (qPositive (K := K)).ne'
  apply (div_eq_div_iff (pow_ne_zero _ hp) (pow_ne_zero _ hp)).2
  rw [one_mul, ← pow_add, add_comm, leftKernelDim]

open Classical in
private theorem pairAsProduct (v : Fin n → K) :
    (∑ A : PatternMatrices K E, ∑ B : PatternMatrices K E,
      (if v ᵥ* toMatrix A = 0 ∧ v ᵥ* toMatrix B = 0 then 1 else 0 : ℚ)) =
      (Fintype.card K : ℚ) ^ (2 * Module.finrank K (LinearMap.ker (columnMap E v))) := by
  classical
  have h (A : PatternMatrices K E) (B : PatternMatrices K E) :
      (if v ᵥ* toMatrix A = 0 ∧ v ᵥ* toMatrix B = 0 then 1 else 0 : ℚ) =
      (if v ᵥ* toMatrix A = 0 then 1 else 0 : ℚ) *
      (if v ᵥ* toMatrix B = 0 then 1 else 0 : ℚ) := by
    split_ifs <;> simp_all
  simp_rw [h, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [countAsSum _ (Equiv.subtypeEquivRight fun A => (columnMap_ker E v A).symm),
    Module.card_eq_pow_finrank (K := K)]
  push_cast
  rw [← pow_add, two_mul]

theorem incidenceFormula :
    score K E = (Fintype.card K : ℚ) ^ (2 * E.card) / (Fintype.card K : ℚ) ^ n *
      ∑ v : Fin n → K, 1 / (Fintype.card K : ℚ) ^ (2 * (neighbors E v).card) := by
  classical
  let b (A B : PatternMatrices K E) (v : Fin n → K) : ℚ :=
    if v ᵥ* toMatrix A = 0 ∧ v ᵥ* toMatrix B = 0 then 1 else 0
  have hswap : (∑ A, ∑ B, ∑ v, b A B v) = ∑ v, ∑ A, ∑ B, b A B v := by
    calc
      _ = ∑ A, ∑ v, ∑ B, b A B v :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  unfold score
  simp_rw [weightAsAverage E, ← Finset.sum_div]
  change (∑ A, ∑ B, ∑ v, b A B v) / (Fintype.card K : ℚ) ^ n = _
  rw [hswap, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  change (∑ A : PatternMatrices K E, ∑ B : PatternMatrices K E,
      (if v ᵥ* toMatrix A = 0 ∧ v ᵥ* toMatrix B = 0 then 1 else 0 : ℚ)) /
      (Fintype.card K : ℚ) ^ n = _
  rw [pairAsProduct E]
  have hdim := parameterKernelDim E v
  let q : ℚ := Fintype.card K
  have hq : q ≠ 0 := (qPositive (K := K)).ne'
  change q ^ (2 * Module.finrank K (LinearMap.ker (columnMap E v))) / q ^ n =
    q ^ (2 * E.card) / q ^ n * (1 / q ^ (2 * (neighbors E v).card))
  rw [div_mul_div_comm, mul_one]
  apply (div_eq_div_iff (pow_ne_zero _ hq) (mul_ne_zero (pow_ne_zero _ hq) (pow_ne_zero _ hq))).2
  simp only [← pow_add]
  congr 1
  omega

private noncomputable def support (v : Fin n → K) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => v i ≠ 0)

omit [Fintype K] in
private theorem memSupport (v : Fin n → K) (i : Fin n) :
    i ∈ support v ↔ v i ≠ 0 := by
  classical
  simp [support]

private theorem supportCounts (S : Finset (Fin n)) :
    (∑ v : Fin n → K, (if support v = S then 1 else 0 : ℚ)) =
      ((Fintype.card K : ℚ) - 1) ^ S.card := by
  classical
  let iso : {v : Fin n → K // support v = S} ≃ (↥S → {x : K // x ≠ 0}) :=
    { toFun := fun v i => ⟨v.val i.val, (memSupport v.val i.val).mp (v.property.symm ▸ i.property)⟩
      invFun := fun f => ⟨fun i => if h : i ∈ S then (f ⟨i, h⟩).val else 0, by
        ext i
        rw [memSupport]
        by_cases hi : i ∈ S
        · simpa [hi] using (f ⟨i,hi⟩).property
        · simp [hi]⟩
      left_inv := fun v => by
        apply Subtype.ext
        funext i
        change (if h : i ∈ S then v.val i else 0) = v.val i
        by_cases hi : i ∈ S
        · simp [hi]
        · have hv : v.val i = 0 := by
            by_contra h
            exact hi (v.property ▸ (memSupport v.val i).mpr h)
          simp [hi, hv]
      right_inv := fun f => by
        funext i
        apply Subtype.ext
        simp [i.property] }
  have hc : Fintype.card {x : K // x ≠ 0} = Fintype.card K - 1 := by
    simp [Fintype.card_subtype_compl (fun x : K => x = 0)]
  rw [countAsSum _ iso, Fintype.card_fun, Fintype.card_coe, hc]
  push_cast [Fintype.card_pos (α := K)]
  rfl

omit [Fintype K] in
private theorem neighborsSupport (v : Fin n → K) :
    neighbors E v = rowNeighbors E (support v) := by
  classical
  ext j
  simp only [neighbors, rowNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, memSupport]
  exact exists_congr (fun _ => and_comm)

private theorem supportSum :
    (∑ v : Fin n → K, 1 / (Fintype.card K : ℚ) ^ (2 * (neighbors E v).card)) =
      patternSum (Fintype.card K) E := by
  classical
  let c (S : Finset (Fin n)) : ℚ :=
    1 / (Fintype.card K : ℚ) ^ (2 * (rowNeighbors E S).card)
  simp only [neighborsSupport E]
  change (∑ v : Fin n → K, c (support v)) = _
  calc
    _ = ∑ v : Fin n → K, ∑ S : Finset (Fin n),
        (if support v = S then 1 else 0 : ℚ) * c S := by
      simp_rw [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    _ = ∑ S : Finset (Fin n), ∑ v : Fin n → K,
        (if support v = S then 1 else 0 : ℚ) * c S := Finset.sum_comm
    _ = _ := by
      simp_rw [← Finset.sum_mul, supportCounts]
      simp only [c, patternSum, mul_one_div]

theorem criterion :
    score K E = (Fintype.card K : ℚ) ^ (2 * E.card) / (Fintype.card K : ℚ) ^ n *
      patternSum (Fintype.card K) E ∧
      (score K (transposePattern E) ≤ score K E ↔
        patternSum (Fintype.card K) (transposePattern E) ≤ patternSum (Fintype.card K) E) := by
  have hs (F : Finset (Fin n × Fin n)) := (incidenceFormula (K := K) F).trans
    (congrArg _ (supportSum (K := K) F))
  constructor
  · exact hs E
  · rw [hs E, hs (transposePattern E)]
    simp only [transposePattern, Finset.card_map]
    have hq := qPositive (K := K)
    exact mul_le_mul_iff_right₀ (div_pos (pow_pos hq _) (pow_pos hq _))

private theorem subsetWeights {ι : Type} [DecidableEq ι] (R : Finset ι) (q : ℚ) :
    (∑ S ∈ R.powerset, (q - 1) ^ S.card) = q ^ R.card := by
  simpa only [Finset.prod_const, one_pow, mul_one, sub_add_cancel] using
    (Finset.prod_add (fun _ : ι => q - 1) (fun _ => (1 : ℚ)) R).symm

private theorem transposeRect (R C : Finset (Fin n)) :
    transposePattern (missingRect R C) = missingRect C R := by
  ext x
  obtain ⟨i, j⟩ := x
  simp [transposePattern, Finset.mem_map_equiv, missingRect, or_comm]

private theorem rectNeighbors (R C S : Finset (Fin n)) :
    rowNeighbors (missingRect R C) S =
      if S = ∅ then ∅ else if S ⊆ R then Cᶜ else Finset.univ := by
  classical
  by_cases hempty : S = ∅
  · simp [hempty, rowNeighbors]
  rw [if_neg hempty]
  by_cases hs : S ⊆ R
  · rw [if_pos hs]
    have hsne := Finset.nonempty_iff_ne_empty.mpr hempty
    ext j
    simp only [rowNeighbors, missingRect, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_compl]
    constructor
    · rintro ⟨i, hi, h | h⟩
      · exact (h (hs hi)).elim
      · exact h
    · intro hj
      obtain ⟨i, hi⟩ := hsne
      exact ⟨i, hi, Or.inr hj⟩
  · rw [if_neg hs]
    have h : ∃ i ∈ S, i ∉ R := by
      by_contra! hn
      exact hs hn
    obtain ⟨i, hi, hir⟩ := h
    ext j
    simp only [rowNeighbors, missingRect, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact ⟨i, hi, Or.inl hir⟩

private theorem rectNormalized (q : ℕ) (hq : (0 : ℚ) < q) (R C : Finset (Fin n)) :
    (q : ℚ) ^ (2 * n) * patternSum q (missingRect R C) =
      (q : ℚ) ^ (2 * n) + (q : ℚ) ^ n - 1 +
        ((q : ℚ) ^ R.card - 1) * ((q : ℚ) ^ (2 * C.card) - 1) := by
  classical
  let b (S : Finset (Fin n)) : ℚ := ((q : ℚ) - 1) ^ S.card
  let d : ℚ := (q : ℚ) ^ (2 * C.card)
  let a : ℚ := (q : ℚ) ^ (2 * n)
  have hdiv : a / (q : ℚ) ^ (2 * (Cᶜ).card) = d := by
    dsimp [a, d]
    apply (div_eq_iff (pow_ne_zero _ hq.ne')).2
    rw [← pow_add, ← Nat.mul_add, Finset.card_add_card_compl, Fintype.card_fin]
  have hpoint (S : Finset (Fin n)) :
      a * (b S / (q : ℚ) ^ (2 * (rowNeighbors (missingRect R C) S).card)) =
        b S + (if S ⊆ R then b S * (d - 1) else 0) +
          (if S = ∅ then a - d else 0) := by
    rw [rectNeighbors]
    by_cases he : S = ∅
    · subst S
      simp only [if_true, Finset.empty_subset, b, Finset.card_empty, pow_zero, Nat.mul_zero,
        div_one, mul_one, one_mul]
      ring
    rw [if_neg he]
    by_cases hs : S ⊆ R
    · simp only [hs, if_true, if_neg he, add_zero]
      calc
        _ = b S * (a / (q : ℚ) ^ (2 * (Cᶜ).card)) := by ring
        _ = _ := by rw [hdiv]; ring
    · simp only [hs, if_false, if_neg he, add_zero, Finset.card_univ, Fintype.card_fin]
      dsimp [a]
      field_simp
  have hall : (∑ S : Finset (Fin n), b S) = (q : ℚ) ^ n := by
    simpa only [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin, b] using
      subsetWeights (Finset.univ : Finset (Fin n)) (q : ℚ)
  have hsub : (∑ S : Finset (Fin n), if S ⊆ R then b S * (d - 1) else 0) =
      (q : ℚ) ^ R.card * (d - 1) := by
    rw [← Finset.sum_filter]
    have hfilter : (Finset.univ : Finset (Finset (Fin n))).filter (· ⊆ R) = R.powerset := by
      ext S
      simp
    rw [hfilter, ← Finset.sum_mul, subsetWeights]
  change a * patternSum q (missingRect R C) = _
  unfold patternSum
  rw [Finset.mul_sum]
  simp_rw [show ∀ S : Finset (Fin n), ((q : ℚ) - 1) ^ S.card = b S from fun _ => rfl, hpoint]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hall, hsub]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  change (q : ℚ) ^ n + (q : ℚ) ^ R.card * (d - 1) + (a - d) = _
  dsimp only [a, d]
  ring

theorem rectangle (R C : Finset (Fin n)) (hR : R.Nonempty) (hC : C.Nonempty) :
    score K (transposePattern (missingRect R C)) ≤ score K (missingRect R C) ↔
      R.card ≤ C.card := by
  let q := Fintype.card K
  have hq : (0 : ℚ) < q := qPositive (K := K)
  have hq₁ : (1 : ℚ) < q := by exact_mod_cast (Fintype.one_lt_card (α := K))
  rw [(criterion (K := K) (missingRect R C)).2, transposeRect]
  change patternSum q (missingRect C R) ≤ patternSum q (missingRect R C) ↔ _
  rw [← mul_le_mul_iff_right₀ (pow_pos hq (2 * n)), rectNormalized q hq, rectNormalized q hq]
  let u : ℚ := (q : ℚ) ^ R.card
  let v : ℚ := (q : ℚ) ^ C.card
  have hsquare (m : ℕ) : (q : ℚ) ^ (2 * m) = ((q : ℚ) ^ m) ^ 2 := by
    rw [Nat.mul_comm, pow_mul]
  simp only [hsquare, add_le_add_iff_left]
  change (v - 1) * (u ^ 2 - 1) ≤ (u - 1) * (v ^ 2 - 1) ↔ _
  have hu : 1 < u := by
    dsimp [u]
    exact one_lt_pow₀ hq₁ hR.card_pos.ne'
  have hv : 1 < v := by
    dsimp [v]
    exact one_lt_pow₀ hq₁ hC.card_pos.ne'
  rw [show (v - 1) * (u ^ 2 - 1) = ((u - 1) * (v - 1)) * (u + 1) by ring,
    show (u - 1) * (v ^ 2 - 1) = ((u - 1) * (v - 1)) * (v + 1) by ring,
    mul_le_mul_iff_right₀ (mul_pos (sub_pos.mpr hu) (sub_pos.mpr hv)), add_le_add_iff_right]
  exact pow_le_pow_iff_right₀ hq₁

end CommonKernelCount

theorem OMA.solution : type_of% @OMA.S_mo_181255.main := by
  intro K _ _ n
  exact ⟨CommonKernelCount.criterion, CommonKernelCount.rectangle⟩
