import OMAStatements.S_oeis_a293858
import Mathlib

namespace A293858Proof

private def primesBelow (a : ℕ) := (Finset.range a).filter Nat.Prime

private lemma mem_primes {a p : ℕ} :
    p ∈ primesBelow a ↔ p < a ∧ p.Prime := by simp [primesBelow]

private lemma primes_mono {a b : ℕ} (h : a ≤ b) : primesBelow a ⊆ primesBelow b := by
  intro r hr
  exact mem_primes.mpr ⟨lt_of_lt_of_le (mem_primes.mp hr).1 h, (mem_primes.mp hr).2⟩

private lemma diff_count (a b : ℕ) :
    (primesBelow a \ primesBelow b).card = (primesBelow a).card - (primesBelow b).card := by
  rcases le_total b a with h | h
  · exact Finset.card_sdiff_of_subset (primes_mono h)
  · have hs := primes_mono h
    have hcard := Finset.card_le_card hs
    simp [Finset.sdiff_eq_empty_iff_subset.mpr hs, Nat.sub_eq_zero_of_le hcard]

private lemma count_primes (a : ℕ) : (primesBelow (a + 1)).card = Nat.primeCounting a := by
  simp [primesBelow, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

end A293858Proof

open A293858Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a293858.main := by
  intro goldbach m hm
  obtain ⟨a, b, ha, hb, hab⟩ := goldbach m hm
  let candidates := (Finset.range (m + 1)).filter fun r => r.Prime ∧ (2 * m - r).Prime
  have memC (r : ℕ) : r ∈ candidates ↔ r ≤ m ∧ r.Prime ∧ (2 * m - r).Prime := by
    simp [candidates]
  have hex : candidates.Nonempty := by
    rcases le_total a b with h | h
    · exact ⟨a, (memC a).mpr ⟨by omega, ha, by convert hb using 1 <;> omega⟩⟩
    · exact ⟨b, (memC b).mpr ⟨by omega, hb, by convert ha using 1 <;> omega⟩⟩
  let p := candidates.max' hex
  obtain ⟨hpm, hp, hq⟩ := (memC p).mp (candidates.max'_mem hex)
  have largest (r : ℕ) (hr : r ≤ m) (hp' : r.Prime) (hq' : (2 * m - r).Prime) : r ≤ p :=
    candidates.le_max' r ((memC r).mpr ⟨hr, hp', hq'⟩)
  let trials := primesBelow m \ primesBelow (p + 2)
  have memT (r : ℕ) : r ∈ trials ↔ r.Prime ∧ p < r ∧ r < m := by
    change r ∈ primesBelow m \ primesBelow (p + 2) ↔ _
    rw [Finset.mem_sdiff, mem_primes, mem_primes]
    constructor
    · rintro ⟨⟨hr, hrp⟩, h⟩
      exact ⟨hrp, by by_contra! hbad; exact h ⟨by omega, hrp⟩, hr⟩
    · rintro ⟨hrp, hpr, hr⟩
      refine ⟨⟨hr, hrp⟩, ?_⟩
      rintro ⟨hclose, _⟩
      have he := hp.eq_two_or_odd
      have he' := hrp.eq_two_or_odd
      have heq := hq.eq_two_or_odd
      have := hp.two_le
      omega
  refine ⟨p, trials.sort (· ≥ ·), hp, hpm, hq, Finset.sortedGT_sort _, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    simpa only [Finset.mem_sort] using memT r
  · intro r hrf hgood
    have h := (memT r).mp (by simpa only [Finset.mem_sort] using hrf)
    exact (not_lt_of_ge (largest r h.2.2.le h.1 hgood)) h.2.1
  · intro r hprime hr hgood
    have := largest r hr hprime hgood
    omega
  · intro hprime
    have his : (2 * m - m).Prime := by simpa only [show 2 * m - m = m by omega] using hprime
    have hpEq := le_antisymm hpm (largest m le_rfl hprime his)
    refine ⟨hpEq, ?_⟩
    have empty : trials = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro r hr
      have h := (memT r).mp hr
      omega)
    simp [empty]
  · rw [Finset.length_sort, show trials = primesBelow m \ primesBelow (p + 2) from rfl,
        diff_count, count_primes (p + 1)]
    have h : (primesBelow m).card = Nat.primeCounting (m - 1) := by
      simpa only [show m - 1 + 1 = m by omega] using count_primes (m - 1)
    rw [h]
