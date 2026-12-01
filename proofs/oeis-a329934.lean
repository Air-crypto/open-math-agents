import OMAStatements.S_oeis_a329934
import Mathlib

/-! A quantitative lower bound for the frequency of large entries of A329934. -/

namespace CountingHistory

open OMA.S_oeis_a329934

def large (M : ℕ) (xs : List ℕ) : ℕ := (xs.filter (fun x => M < x)).length

def slots (M : ℕ) (xs : List ℕ) : ℕ :=
  ∑ x ∈ Finset.range (M + 1), min M (xs.count x)

private theorem count_mono (xs : List ℕ) (y x : ℕ) :
    xs.count x ≤ (y :: xs).count x := by
  simp only [List.count_cons]
  split <;> omega

private theorem slots_mono (M y : ℕ) (xs : List ℕ) :
    slots M xs ≤ slots M (y :: xs) := by
  exact Finset.sum_le_sum fun x _ => min_le_min_left _ (count_mono xs y x)

private theorem slots_increase (M y : ℕ) (xs : List ℕ) (hy : y ≤ M)
    (hc : xs.count y < M) : slots M xs < slots M (y :: xs) := by
  apply Finset.sum_lt_sum (fun x _ => min_le_min_left _ (count_mono xs y x))
  refine ⟨y, Finset.mem_range.mpr (by omega), ?_⟩
  simp only [List.count_cons_self]
  omega

private theorem prefix_budget (M k : ℕ) :
    (reverseTerms k).length ≤ slots M (reverseTerms k) + 2 * large M (reverseTerms k) +
      (if M < nextValue (reverseTerms k) then 1 else 0) + 2 := by
  induction k with
  | zero => simp [reverseTerms]
  | succ k ih =>
    let xs := reverseTerms k
    let y := nextValue xs
    change xs.length ≤ slots M xs + 2 * large M xs + (if M < y then 1 else 0) + 2 at ih
    change (y :: xs).length ≤ slots M (y :: xs) + 2 * large M (y :: xs) +
      (if M < nextValue (y :: xs) then 1 else 0) + 2
    have hm := slots_mono M y xs
    by_cases hy : M < y
    · have hb : large M (y :: xs) = large M xs + 1 := by simp [large, hy]
      rw [if_pos hy] at ih
      simp only [List.length_cons, hb]
      split <;> omega
    · have hb : large M (y :: xs) = large M xs := by simp [large, hy]
      rw [if_neg hy] at ih
      simp only [List.length_cons, hb]
      by_cases hc : xs.count y < M
      · have := slots_increase M y xs (by omega) hc
        split <;> omega
      · have hn : M < nextValue (y :: xs) := by
          simp only [nextValue, List.headD_cons, List.count_cons_self]
          omega
        rw [if_pos hn]
        omega

/-- In every prefix of length L there are at least (L - M(M+1) - 3)/2
entries greater than M, with the inequality expressed without rounding. -/
theorem lower_tail (M k : ℕ) :
    (reverseTerms k).length ≤ (M + 1) * M + 2 * large M (reverseTerms k) + 3 := by
  have h := prefix_budget M k
  have hslots : slots M (reverseTerms k) ≤ (M + 1) * M := calc
    _ ≤ ∑ _x ∈ Finset.range (M+1), M :=
      Finset.sum_le_sum fun _ _ => min_le_left _ _
    _ = _ := by simp
  split at h <;> omega

private theorem hist_length (k : ℕ) : (reverseTerms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [reverseTerms, ih, Nat.add_assoc]

private theorem hist_term (k : ℕ) {v : ℕ} (hv : v ∈ reverseTerms k) :
    ∃ i ≤ k + 2, term i = v := by
  induction k with
  | zero =>
    have : v = 1 := by simpa [reverseTerms] using hv
    exact ⟨2, by omega, by simp [term, reverseTerms, this]⟩
  | succ k ih =>
    rw [reverseTerms, List.mem_cons] at hv
    rcases hv with h | h
    · exact ⟨k + 3, by omega, by simpa [term, reverseTerms] using h.symm⟩
    · obtain ⟨i, hi, he⟩ := ih h
      exact ⟨i, by omega, he⟩

private theorem cube_le_two_pow {m : ℕ} (hm : 10 ≤ m) : m ^ 3 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ (2 : ℕ) n]
    have h : (n + 1)^3 ≤ 2 * n^3 := by
      have h₁ : 0 ≤ (n : ℤ) - 10 := by omega
      have h₂ := mul_nonneg h₁ (sq_nonneg (n : ℤ))
      have h₃ := sq_nonneg ((n : ℤ) - 1)
      exact_mod_cast (show ((n : ℤ) + 1)^3 ≤ 2 * (n : ℤ)^3 by nlinarith)
    omega

end CountingHistory

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a329934.main) := by
  open OMA.S_oeis_a329934 CountingHistory in
    rintro ⟨C, N, _, hyp⟩
    let K := (Finset.range N).sup term
    let A := K + C + 2
    let m := max 10 (A^2 + 4)
    let M := K + C * m
    have hm : 10 ≤ m := le_max_left _ _
    have hA : A^2 + 4 ≤ m := le_max_right _ _
    have hpow := cube_le_two_pow hm
    have hpow₂ : 2 ≤ 2^m := by have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ m by omega); omega
    have upper (i : ℕ) (hi : i ≤ 2^m) : term i ≤ M := by
      by_cases hN : N ≤ i
      · have hl : Nat.log 2 i ≤ m := (Nat.log_mono_right hi).trans_eq (Nat.log_pow (by decide) _)
        have := Nat.mul_le_mul_left C hl
        have := hyp i hN
        dsimp [M]
        omega
      · have h : term i ≤ K := Finset.le_sup (f := term) (Finset.mem_range.mpr (by omega))
        dsimp [M]
        omega
    let k := 2^m - 2
    have hk : k + 2 = 2^m := by dsimp [k]; omega
    have hn : large M (reverseTerms k) = 0 := by
      unfold large
      apply List.length_eq_zero_iff.mpr
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro v hv
      obtain ⟨hv, hv'⟩ := List.mem_filter.mp hv
      obtain ⟨i, hi, hvi⟩ := hist_term k hv
      have := upper i (hi.trans_eq hk)
      simp at hv'
      omega
    have hg := lower_tail M k
    rw [hist_length, hk, hn] at hg
    have hM : M + 1 ≤ A * m := by
      have h := Nat.mul_le_mul_left K (show 1 ≤ m by omega)
      dsimp [M, A]
      nlinarith
    have hsq : (M + 1) * M ≤ (A * m)^2 := by
      rw [sq]
      exact Nat.mul_le_mul hM (by omega)
    have hscale := Nat.mul_le_mul_right (m^2) hA
    have hm₂ : 2 ≤ m^2 := by nlinarith [Nat.mul_le_mul hm hm]
    nlinarith

