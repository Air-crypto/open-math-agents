import OMAStatements.S_oeis_a380038

open OMA.S_oeis_a380038
open scoped BigOperators

namespace A380038

/-- The first positive row of column k in which a column input can appear. -/
private def first : ℕ → ℕ
  | 0 => 1
  | k + 1 => first k + k

private theorem first_pos (k : ℕ) : 0 < first k := by
  induction k with
  | zero => decide
  | succ k ih => rw [first]; omega

private theorem le_first (k : ℕ) : k ≤ first k := by
  cases k with
  | zero => omega
  | succ k => rw [first]; have := first_pos k; omega

private theorem first_step (k : ℕ) (hk : 0 < k) :
    first (k - 1) + k - 1 = first k := by
  cases k with
  | zero => omega
  | succ k => simp [first]

private theorem first_mono : Monotone first :=
  monotone_nat_of_le_succ (fun k => by rw [first]; omega)

private theorem first_strict {k l : ℕ} (hk : 0 < k) (hkl : k < l) :
    first k < first l := by
  have h := first_mono (show k + 1 ≤ l by omega)
  rw [first] at h
  omega

private theorem below_first (col : ℕ → ℤ) (n k : ℕ)
    (hk : 0 < k) (hn : n < first k) : entry col n k = 0 := by
  rw [entry, if_neg (by omega)]
  split
  · rfl
  · rename_i hnk
    have hs := first_step k hk
    have hpos := first_pos (k - 1)
    have hleft : n - k < first k := by omega
    rw [below_first col (n - k) k hk hleft]
    by_cases hk1 : k = 1
    · subst k
      change n < 1 at hn
      omega
    · have hright : n - k + 1 < first (k - 1) := by omega
      rw [below_first col (n - k + 1) (k - 1) (by omega) hright, sub_zero]
termination_by n + k
decreasing_by all_goals omega

private theorem depends (col col' : ℕ → ℤ) (n k : ℕ)
    (h : ∀ i, i + first k ≤ n → col i = col' i) :
    entry col n k = entry col' n k := by
  rw [entry.eq_def col n k, entry.eq_def col' n k]
  by_cases hk : k = 0
  · subst k
    by_cases hn : n = 0
    · simp [hn]
    · simp only [if_neg hn]
      apply h
      change n - 1 + 1 ≤ n
      omega
  · simp only [if_neg hk]
    split
    · rfl
    · rename_i hnk
      have hs := first_step k (by omega)
      have hp := first_pos (k - 1)
      rw [depends col col' (n - k) k (fun i hi => h i (by omega)),
        depends col col' (n - k + 1) (k - 1) (fun i hi => h i (by omega))]
termination_by n + k
decreasing_by all_goals omega

private theorem pivot (col col' : ℕ → ℤ) (n k : ℕ) (hn : first k ≤ n)
    (h : ∀ i < n - first k, col i = col' i) :
    entry col' n k - entry col n k =
      (-1 : ℤ) ^ k * (col' (n - first k) - col (n - first k)) := by
  by_cases hk : k = 0
  · subst k
    have hn0 : n ≠ 0 := by have := first_pos 0; omega
    simp [entry, first, hn0]
  · have hkn : k ≤ n := (le_first _).trans hn
    have hpos : 0 < k := by omega
    have hs := first_step k hpos
    have hp := first_pos (k - 1)
    have he : n - k + 1 - first (k - 1) = n - first k := by omega
    have hl := depends col col' (n - k) k (fun i hi => h i (by omega))
    have hr := pivot col col' (n - k + 1) (k - 1) (by omega)
      (fun i hi => h i (he ▸ hi))
    rw [he] at hr
    rw [entry.eq_def col n k, entry.eq_def col' n k]
    simp only [if_neg hk, if_neg (show ¬ n < k by omega), ← hl]
    calc
      _ = -(entry col' (n - k + 1) (k - 1) - entry col (n - k + 1) (k - 1)) := by ring
      _ = _ := by
        rw [hr]
        have hpow : (-1 : ℤ) ^ k = (-1 : ℤ) ^ (k - 1) * -1 := by
          rw [← pow_succ, show k - 1 + 1 = k by omega]
        rw [hpow]
        ring
termination_by n + k
decreasing_by all_goals omega

private theorem row_sum (col : ℕ → ℤ) (n : ℕ) (hn : 0 < n) :
    ∑ k ∈ Finset.range (n + 1), entry col n k = 0 := by
  have ht (r : ℕ) :
      (∑ k ∈ Finset.range r, (entry col (n - (k + 1)) (k + 1) - entry col (n - k) k)) =
        entry col (n - r) r - entry col n 0 := by
    induction r with
    | zero => simp
    | succ r ih => rw [Finset.sum_range_succ, ih]; ring
  rw [Finset.sum_range_succ']
  have he : (∑ k ∈ Finset.range n, entry col n (k + 1)) =
      ∑ k ∈ Finset.range n, (entry col (n - (k + 1)) (k + 1) - entry col (n - k) k) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkn := Finset.mem_range.mp hk
    rw [entry, if_neg (by omega), if_neg (by omega)]
    congr 2
    omega
  rw [he, ht, Nat.sub_self]
  have hz : entry col 0 n = 0 := below_first col 0 n hn (first_pos n)
  rw [hz]
  ring

/-- All but column one can be cancelled by choosing normalized coefficients;
column one then vanishes because the signed row sum is zero. -/
private theorem zero_normalized (n : ℕ) (hn : 2 ≤ n)
    (hgap : ∀ k : ℕ, n ≠ first k) :
    ∃ col : ℕ → ℤ, col 0 = 1 ∧ rowNorm col n = 0 := by
  have construct (s : ℕ) :
      ∃ col : ℕ → ℤ, col 0 = 1 ∧
        ∀ k, max (n - s) 1 < k → entry col n k = 0 := by
    induction s with
    | zero =>
      refine ⟨fun _ => 1, rfl, ?_⟩
      intro k hk
      exact below_first _ n k (by omega) (by have := le_first k; omega)
    | succ s ih =>
      obtain ⟨col, hzero, hcol⟩ := ih
      set b := max (n - s) 1
      set b' := max (n - (s + 1)) 1
      have hb' : b' ≤ b ∧ b ≤ b' + 1 := by
        dsimp [b, b']
        omega
      by_cases hbe : b = b'
      · exact ⟨col, hzero, fun k hk => hcol k (by omega)⟩
      have hb : 1 < b := by omega
      by_cases hfit : n < first b
      · refine ⟨col, hzero, fun k hk => ?_⟩
        rcases eq_or_lt_of_le (show b ≤ k by omega) with rfl | hlt
        · exact below_first _ _ _ (by omega) hfit
        · exact hcol _ hlt
      set j := n - first b
      have hj : 0 < j := by have := hgap b; dsimp [j]; omega
      let col' (i : ℕ) := if i = j then col i - (-1 : ℤ)^b * entry col n b else col i
      refine ⟨col', by simpa [col', show 0 ≠ j by omega] using hzero, fun k hk => ?_⟩
      rcases eq_or_lt_of_le (show b ≤ k by omega) with rfl | hlt
      · have hp := pivot col col' n b (by omega)
          (fun i hi => by
            have hne : i ≠ j := by dsimp [j]; omega
            simp [col', hne])
        simp only [← show j = n - first b by rfl, col', if_pos rfl] at hp
        have hsign : (-1 : ℤ)^b * (-1 : ℤ)^b = 1 := by
          rw [← mul_pow]
          norm_num
        rw [sub_sub_cancel_left, mul_neg, ← mul_assoc, hsign, one_mul] at hp
        change entry col' n b - entry col n b = -entry col n b at hp
        linarith only [hp]
      · rw [← depends col col' n k]
        · exact hcol _ hlt
        · intro i hi
          have hlt' := first_strict (by omega : 0 < b) hlt
          have hne : i ≠ j := by dsimp [j]; omega
          simp [col', hne]
  obtain ⟨col, hzero, hcol⟩ := construct n
  have hcol' (k : ℕ) (hk : 1 < k) : entry col n k = 0 := by
    apply hcol
    simpa using hk
  let col' (i : ℕ) := if i = n - 1 then 0 else col i
  have hzero' : col' 0 = 1 := by simpa [col', show 0 ≠ n - 1 by omega] using hzero
  have hbig (k : ℕ) (hk : 1 < k) : entry col' n k = 0 := by
    rw [← depends col col' n k]
    · exact hcol' k hk
    · intro i hi
      have h : 2 ≤ first k := (show 2 ≤ k by omega).trans (le_first k)
      have hi' : i ≠ n - 1 := by omega
      simp [col', hi']
  have h0 : entry col' n 0 = 0 := by rw [entry]; simp [col', show n ≠ 0 by omega]
  have hs := row_sum col' n (by omega)
  rw [Finset.sum_range_succ', h0, add_zero] at hs
  have hsize : Finset.range n = Finset.range ((n - 1) + 1) := by
    congr 1
    omega
  rw [hsize, Finset.sum_range_succ'] at hs
  have htail : (∑ k ∈ Finset.range (n - 1), entry col' n (k + 2)) = 0 :=
    Finset.sum_eq_zero (fun k _ => hbig _ (by omega))
  have h1 : entry col' n 1 = 0 := by simpa [htail, Nat.add_assoc] using hs
  refine ⟨col', hzero', ?_⟩
  apply Finset.sum_eq_zero
  intro k _
  rcases k with _ | _ | k
  · simp [h0]
  · simp [h1]
  · rw [hbig (k + 1 + 1) (by omega), Int.natAbs_zero]

private theorem first_square (k : ℕ) :
    8 * (first k : ℤ) - 7 = (2 * (k : ℤ) - 1) ^ 2 := by
  induction k with
  | zero => norm_num [first]
  | succ k ih =>
    rw [first]
    push_cast
    nlinarith only [ih]

/-- Even when its first entry is prescribed to be one, the initializing
column need not have a positive norm in a generalized pentagonal row. -/
theorem normalized_counterexamples (N : ℕ) :
    ∃ n ≥ N, ∃ col : ℕ → ℤ, col 0 = 1 ∧ rowNorm col n = 0 ∧
        0 < rowNorm pentagonalCoefficient n := by
  classical
  let t := 9 * N + 1
  let n := t * (6 * t + 1) + 1
  have hn : N ≤ n ∧ 2 ≤ n := by dsimp [n, t]; constructor <;> nlinarith
  have hg (k : ℕ) : n ≠ first k := by
    intro he
    have h := first_square k
    rw [← he] at h
    have hmod : ((8 : ℤ) * (n : ℤ) - 7) % 9 = 3 := by
      dsimp [n, t]
      push_cast
      ring_nf
      omega
    rw [h] at hmod
    rw [pow_two, Int.mul_emod] at hmod
    have hr := Int.emod_nonneg (2 * (k : ℤ) - 1) (by decide : (9 : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos (2 * (k : ℤ) - 1) (by decide : (0 : ℤ) < 9)
    generalize (2 * (k : ℤ) - 1) % 9 = r at hr hlt hmod
    interval_cases r <;> norm_num at hmod
  obtain ⟨col, hc, hr⟩ := zero_normalized n hn.2 hg
  refine ⟨n, hn.1, col, hc, hr, ?_⟩
  have hp : pentagonalCoefficient (n - 1) ≠ 0 := by
    have he : ∃ m : ℤ, m * (3 * m + 1) / 2 = ((n - 1 : ℕ) : ℤ) := by
      refine ⟨2 * (t : ℤ), ?_⟩
      have hx : n - 1 = t * (6 * t + 1) := by dsimp [n]
      rw [hx]
      push_cast
      have he' : 2 * (t : ℤ) * (3 * (2 * t) + 1) =
          2 * ((t : ℤ) * (6 * t + 1)) := by ring
      rw [he']
      omega
    unfold pentagonalCoefficient
    rw [dif_pos he]
    positivity
  have hentry : entry pentagonalCoefficient n 0 = pentagonalCoefficient (n - 1) := by
    rw [entry]
    simp [show n ≠ 0 by omega]
  have hpos : 0 < (entry pentagonalCoefficient n 0).natAbs := by simpa [hentry] using hp
  exact hpos.trans_le (Finset.single_le_sum (f := fun k => (entry pentagonalCoefficient n k).natAbs)
    (fun _ _ => Nat.zero_le _) (by simp))

end A380038

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a380038.main) := by
  rintro ⟨N, hN⟩
  obtain ⟨n, hn, col, _, hz, hp⟩ := A380038.normalized_counterexamples N
  have := hN n hn col
  omega
