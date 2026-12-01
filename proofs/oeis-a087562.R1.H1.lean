import OMAReductions.R_oeis_a087562_R1
import Mathlib

open OMA.S_oeis_a087562

namespace OMA.PrimeStages

private def Eligible (p n d : ℕ) : Prop :=
  0 < d ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n → (p + k*d).Prime

private lemma positive_diff {p n : ℕ} (h : 0 < nextDiff p n) :
    Eligible p n (nextDiff p n) := by
  change 0 < sInf {d | Eligible p n d} at h
  have hn : {d | Eligible p n d}.Nonempty := by
    by_contra! he
    rw [he, Nat.sInf_empty] at h
    omega
  exact Nat.sInf_mem hn

private lemma diff_positive_of_eligible {p n d : ℕ} (h : Eligible p n d) :
    0 < nextDiff p n := by
  exact (Nat.sInf_mem (show {d | Eligible p n d}.Nonempty from ⟨d,h⟩)).1

private lemma end_succ (n : ℕ) : stageEnd (n+1) = stageEnd n + (n+1)*stageDiff (n+1) := by
  simp [stageEnd, stageDiff]

/-- If one stage fails, all following stages fail with the same endpoint. -/
theorem zero_propagates {n : ℕ} (hn : 1 ≤ n) (h : stageDiff n = 0) :
    stageDiff (n+1) = 0 := by
  have hsame : stageEnd n = stageEnd (n-1) := by
    have he : n - 1 + 1 = n := Nat.sub_add_cancel hn
    calc
      stageEnd n = stageEnd (n-1+1) := congrArg stageEnd he.symm
      _ = stageEnd (n-1) := by rw [end_succ, he, h, mul_zero, add_zero]
  by_contra! hz
  have hp : 0 < nextDiff (stageEnd n) (n+1) := by
    simpa [stageDiff] using (Nat.pos_of_ne_zero hz)
  obtain ⟨hp', ht⟩ := positive_diff hp
  exact (Nat.ne_of_gt (diff_positive_of_eligible (p := stageEnd (n-1)) (n := n)
    (d := nextDiff (stageEnd n) (n+1)) ⟨hp', fun k hk hkn => by
      rw [← hsame]
      exact ht k hk (by omega)⟩)) h

private lemma end_lower (m : ℕ) (h : 0 < stageDiff (m+1)) :
    2*m+1 ≤ stageEnd m := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hprev : 0 < stageDiff (m+1) := by
      by_contra! hz
      have hz' : stageDiff (m+1) = 0 := by omega
      have hh := zero_propagates (n := m+1) (by omega) hz'
      omega
    rw [end_succ]
    have hib := ih hprev
    have hm : m+1 ≤ (m+1)*stageDiff (m+1) := Nat.le_mul_of_pos_right _ hprev
    cases m with
    | zero =>
      have h0 : stageEnd 0 = 2 := rfl
      omega
    | succ m => omega

/-- If a block starts above q and has at least q−1 terms with a starting
point nonzero modulo q, the common difference is divisible by q. -/
private lemma prime_dvd_diff {p n d q : ℕ} (hq : q.Prime) (hp : q < p)
    (hpq : ¬ q ∣ p) (hqn : q ≤ n+1) (h : Eligible p n d) : q ∣ d := by
  by_contra hd
  letI : Fact q.Prime := ⟨hq⟩
  have hd' : (d : ZMod q) ≠ 0 := fun hz => hd ((ZMod.natCast_eq_zero_iff d q).mp hz)
  have hp' : (p : ZMod q) ≠ 0 := fun hz => hpq ((ZMod.natCast_eq_zero_iff p q).mp hz)
  let r : ZMod q := -(p : ZMod q)/(d : ZMod q)
  have hr : r ≠ 0 := div_ne_zero (neg_ne_zero.mpr hp') hd'
  let k := r.val
  have hk0 : 1 ≤ k := by
    by_contra! hz
    have he : k = 0 := by omega
    have hv := ZMod.natCast_zmod_val r
    change (k : ZMod q) = r at hv
    rw [he,Nat.cast_zero] at hv
    exact hr hv.symm
  have hkq : k < q := r.val_lt
  have hkp := h.2 k hk0 (by omega)
  have hcast : ((p+k*d : ℕ) : ZMod q) = 0 := by
    simp only [Nat.cast_add, Nat.cast_mul]
    rw [show (k : ZMod q) = r from ZMod.natCast_zmod_val r]
    dsimp [r]
    field_simp
    ring
  have hdiv := (ZMod.natCast_eq_zero_iff (p+k*d) q).mp hcast
  have he := (Nat.prime_dvd_prime_iff_eq hq hkp).mp hdiv
  omega

private theorem end_prime (n : ℕ) : (stageEnd n).Prime := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [end_succ]
    by_cases h : stageDiff (n+1) = 0
    · simpa [h] using ih
    · have hp : 0 < nextDiff (stageEnd n) (n+1) := by
        simpa [stageDiff] using (Nat.pos_of_ne_zero h)
      exact (positive_diff hp).2 (n+1) (by omega) le_rfl

/-- Every prime at most n+1 divides the stage-n difference, for n≥3.
The conclusion also holds at stages without any admissible difference. -/
theorem all_small_primes (n q : ℕ) (hn : 3 ≤ n) (hq : q.Prime) (hqn : q ≤ n+1) :
    q ∣ stageDiff n := by
  by_cases hd : stageDiff n = 0
  · simp [hd]
  have hn' : n-1+1 = n := Nat.sub_add_cancel (by omega)
  have hpos : 0 < stageDiff (n-1+1) := by rw [hn']; exact Nat.pos_of_ne_zero hd
  have hlo := end_lower (n-1) hpos
  have hpq : q < stageEnd (n-1) := by omega
  have hne : ¬ q ∣ stageEnd (n-1) := fun h =>
    (ne_of_lt hpq) ((Nat.prime_dvd_prime_iff_eq hq (end_prime _)).mp h)
  exact prime_dvd_diff hq hpq hne hqn (positive_diff (Nat.pos_of_ne_zero hd))

/-- The product of all primes through n+1 divides the stage-n difference. -/
theorem primorial_dvd (n : ℕ) (hn : 3 ≤ n) : primorial (n+1) ∣ stageDiff n := by
  unfold primorial
  refine Finset.prod_primes_dvd _ (fun q hq => (Finset.mem_filter.mp hq).2.prime) ?_
  intro q hq
  have h := Finset.mem_filter.mp hq
  exact all_small_primes n q hn h.2 (by have := Finset.mem_range.mp h.1; omega)

end OMA.PrimeStages

theorem OMA.solution : OMA.R_oeis_a087562_R1.H1 := by
  intro n hn
  have h2 := OMA.PrimeStages.all_small_primes n 2 (by omega) (by decide) (by omega)
  have h3 := OMA.PrimeStages.all_small_primes n 3 (by omega) (by decide) (by omega)
  have h5 := OMA.PrimeStages.all_small_primes n 5 (by omega) (by decide) (by omega)
  have h6 : 6 ∣ stageDiff n := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2 h3
  exact (by decide : Nat.Coprime 6 5).mul_dvd_of_dvd_of_dvd h6 h5
