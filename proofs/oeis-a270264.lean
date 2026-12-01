import OMAStatements.S_oeis_a270264
import Mathlib

namespace A270264Greedy
/-- The values from a given fiber prior to stage i are exactly the values of
the fiber strictly below the choice at stage i. -/
theorem greedy_fiber_initialSegment {a f key : ℕ → ℕ}
    (ha : ∀ i, IsLeast {m | 0 < m ∧ key m = f i ∧ ∀ j < i, a j ≠ m} (a i))
    (i : ℕ) :
    {m | ∃ j < i, f j = f i ∧ a j = m} =
      {m | 0 < m ∧ key m = f i ∧ m < a i} := by
  ext m
  constructor
  · rintro ⟨j, hji, hjf, rfl⟩
    have hj := (ha j).1
    have hi := (ha i).1
    have hne : a j ≠ a i := hi.2.2 j hji
    refine ⟨hj.1, hj.2.1.trans hjf, lt_of_le_of_ne ?_ hne⟩
    apply (ha j).2
    refine ⟨hi.1, hi.2.1.trans hjf.symm, fun k hkj => hi.2.2 k (hkj.trans hji)⟩
  · rintro ⟨hp, hf, hlt⟩
    by_contra h
    have hm : ∀ j < i, a j ≠ m := by
      intro j hji hj
      exact h ⟨j, hji, (ha j).1.2.1.symm.trans (hj ▸ hf), hj⟩
    exact hlt.not_ge ((ha i).2 ⟨hp, hf, hm⟩)

theorem greedy_fiber_occurs {a f key : ℕ → ℕ}
    (ha : ∀ i, IsLeast {m | 0 < m ∧ key m = f i ∧ ∀ j < i, a j ≠ m} (a i))
    {d : ℕ} (h : {i | f i = d}.Infinite) :
    {m | 0 < m ∧ key m = d} ⊆ Set.range a := by
  intro m hm
  by_contra hn
  have hle : Set.MapsTo a {i | f i = d} (Set.Iio m) := by
    intro i hi
    have hh : ∀ j < i, a j ≠ m := fun j _ hj => hn ⟨j, hj⟩
    exact lt_of_le_of_ne ((ha i).2 ⟨hm.1, hm.2.trans hi.symm, hh⟩)
      (fun h => hn ⟨i, h⟩)
  have hinj : Function.Injective a := by
    intro i j he
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim ((ha j).1.2.2 i h he)
    · exact h
    · exact False.elim ((ha i).1.2.2 j h he.symm)
  exact h ((Set.finite_Iio m).preimage hinj.injOn |>.subset hle)

theorem greedy_fiber_frequent {a f key : ℕ → ℕ}
    (ha : ∀ i, IsLeast {m | 0 < m ∧ key m = f i ∧ ∀ j < i, a j ≠ m} (a i))
    {d : ℕ} (h : {m | 0 < m ∧ key m = d}.Infinite)
    (hr : {m | 0 < m ∧ key m = d} ⊆ Set.range a) :
    {i | f i = d}.Infinite := by
  intro hf
  apply h
  refine (hf.image a).subset ?_
  intro m hm
  obtain ⟨i, rfl⟩ := hr hm
  exact ⟨i, (ha i).1.2.1.symm.trans hm.2, rfl⟩

/-- The occurrence rank of the demand equals the chosen value's rank within its digit fiber. -/
theorem greedy_fiber_rank {a f key : ℕ → ℕ}
    (ha : ∀ i, IsLeast {m | 0 < m ∧ key m = f i ∧ ∀ j < i, a j ≠ m} (a i))
    (i : ℕ) :
    {j | j < i ∧ f j = f i}.ncard = {m | 0 < m ∧ key m = f i ∧ m < a i}.ncard := by
  rw [← greedy_fiber_initialSegment ha i]
  have himage : {m | ∃ j < i, f j = f i ∧ a j = m} =
      a '' {j | j < i ∧ f j = f i} := by
    ext m
    simp only [Set.mem_image, Set.mem_ofPred_eq, and_assoc]
  rw [himage]
  refine (Set.ncard_image_of_injective _ ?_).symm
  intro j k he
  rcases lt_trichotomy j k with h | h | h
  · exact False.elim ((ha k).1.2.2 j h he)
  · exact h
  · exact False.elim ((ha j).1.2.2 k h he.symm)
end A270264Greedy

namespace OMA.S_oeis_a270264

open A270264Greedy

private noncomputable def demand (i : ℕ) : ℕ := if i = 0 then 2 else gap (i - 1)

private theorem gap_even_late {i : ℕ} (hi : 0 < i) : Even (gap i) := by
  have hm : StrictMono primeAt := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have h2 : primeAt 0 = 2 := Nat.nth_prime_zero_eq_two
  have hlt := hm (show i < i + 1 by omega)
  have hpi : (primeAt i).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hpj : (primeAt (i + 1)).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hgt := hm hi
  have h₁ := (hpi.eq_two_or_odd).resolve_left (by omega)
  have h₂ := (hpj.eq_two_or_odd).resolve_left (by omega)
  unfold gap
  rw [Nat.even_iff]
  omega

private theorem digit_fiber_infinite {d : ℕ} (hd : 0 < d) :
    {m : ℕ | 0 < m ∧ digitSum m = d}.Infinite := by
  let m := Nat.ofDigits 10 (List.replicate d 1)
  have hm : digitSum m = d := by
    change (Nat.digits 10 (Nat.ofDigits 10 (List.replicate d 1))).sum = d
    rw [Nat.sum_digits_ofDigits_eq_sum (l := d) (by decide)]
    · simp
    · simp only [Set.mem_ofPred_eq, List.length_replicate, true_and]
      intro x hx
      have : x = 1 := List.eq_of_mem_replicate hx
      omega
  have hp : 0 < m := by
    by_contra! h
    have hz : m = 0 := by omega
    simp [hz, digitSum] at hm
    omega
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  let v := 10 ^ (B + 1) * m
  have hv : 0 < v := by dsimp [v]; positivity
  have hdv : digitSum v = d := by
    unfold v digitSum
    rw [Nat.digits_base_pow_mul (by decide) hp]
    simpa [digitSum] using hm
  have hlt : B < (10 : ℕ) ^ (B + 1) := by
    have := Nat.lt_pow_self (a := 10) (n := B + 1) (by decide)
    omega
  have hle : 10 ^ (B + 1) ≤ v := by
    dsimp [v]
    exact Nat.le_mul_of_pos_right _ hp
  exact (hlt.trans_le hle).not_ge (hB ⟨hv, hdv⟩)

/-- At each index, the number of previous terms with that digit sum determines its
zero-based rank among all positive integers having that digit sum. -/
theorem occurrence_rank {a : ℕ → ℕ} (ha : IsA270264 a) (i : ℕ) :
    {j | j < i ∧ digitSum (a j) = digitSum (a i)}.ncard =
      {m | 0 < m ∧ digitSum m = digitSum (a i) ∧ m < a i}.ncard := by
  have hv (j : ℕ) : digitSum (a j) = demand j := (ha.2.2 j).1.2.1
  simpa only [hv] using greedy_fiber_rank (f := demand) ha.2.2 i

theorem full_equivalence :
    ∀ a : ℕ → ℕ, IsA270264 a →
      (Set.range a = insert 1 {m : ℕ | 0 < m ∧ Even (digitSum m)} ↔ Polignac) := by
  intro a ha
  have hg (i : ℕ) : IsLeast {m | 0 < m ∧ digitSum m = demand i ∧ ∀ j < i, a j ≠ m} (a i) :=
    ha.2.2 i
  constructor
  · intro h d hd he B
    have hf := greedy_fiber_frequent hg (digit_fiber_infinite hd) (by
      intro m hm
      rw [h]
      exact Set.mem_insert_of_mem _ ⟨hm.1, hm.2 ▸ he⟩)
    obtain ⟨j, hj, hBj⟩ := hf.exists_notMem_finite (Set.finite_Iic (B + 1))
    have hjpos : 0 < j := by
      have : ¬ j ≤ B + 1 := hBj
      omega
    have hje : gap (j - 1) = d := by
      simpa [demand, hjpos.ne'] using hj
    exact ⟨j - 1, by
      have : ¬ j ≤ B + 1 := hBj
      omega, hje⟩
  · intro h
    apply Set.Subset.antisymm
    · rintro m ⟨i, rfl⟩
      have hi := (hg i).1
      rcases i with _ | i
      · exact Set.mem_insert_of_mem _ ⟨hi.1, by rw [hi.2.1]; decide⟩
      · cases i with
        | zero => exact Set.mem_insert_iff.2 (Or.inl ha.2.1)
        | succ i =>
          apply Set.mem_insert_of_mem
          exact ⟨hi.1, by rw [hi.2.1]; exact gap_even_late (Nat.succ_pos i)⟩
    · intro m hm
      rcases Set.mem_insert_iff.1 hm with rfl | ⟨hp, he⟩
      · exact ⟨1, ha.2.1⟩
      have hd : 0 < digitSum m := by
        by_contra! h0
        have hz : (Nat.digits 10 m).sum = 0 := Nat.eq_zero_of_le_zero h0
        have hl := Nat.getLast_digit_ne_zero 10 (Nat.ne_of_gt hp)
        have hmem := List.getLast_mem (Nat.digits_ne_nil_iff_ne_zero.2 hp.ne' : Nat.digits 10 m ≠ [])
        have hh := List.le_sum_of_mem hmem
        omega
      refine greedy_fiber_occurs hg ?_ ⟨hp, rfl⟩
      apply Set.infinite_of_not_bddAbove
      rintro ⟨B, hB⟩
      obtain ⟨i, hi, heq⟩ := h _ hd he B
      exact (show ¬ i + 1 ≤ B by omega) (hB (by simpa [demand] using heq : i + 1 ∈ _))

end OMA.S_oeis_a270264

theorem OMA.solution : type_of% @OMA.S_oeis_a270264.main :=
  OMA.S_oeis_a270264.full_equivalence
