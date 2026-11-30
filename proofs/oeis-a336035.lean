import OMAStatements.S_oeis_a336035
import Mathlib

/-!
# A336035 omits at least 10·9^9 values in every complete ten-digit suffix block

The obstruction depends only on the last ten digits of a term. At each position
d from one through nine (counting the units as zero), the digit d must be excluded
to force all next terms to fail. The units digit is arbitrary. We count these
obstructions uniformly in every block with positive higher digits.
-/

namespace DigitDuplication

open OMA.S_oeis_a336035
open Finset

private abbrev Pattern := Fin 10 × (Fin 9 → Fin 9)

private def skipDigit (d x : ℕ) : ℕ := if x < d then x else x+1

private def lowDigits (p : Pattern) : List ℕ :=
  p.1.val :: List.ofFn (fun i : Fin 9 => skipDigit (i.val+1) (p.2 i).val)

private theorem length_lowDigits (p : Pattern) : (lowDigits p).length = 10 := by
  simp [lowDigits]

private theorem bounded_lowDigits (p : Pattern) : ∀ x ∈ lowDigits p, x < 10 := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact p.1.isLt
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    have h := (p.2 i).isLt
    unfold skipDigit
    split <;> omega

private theorem lowDigits_inj : Function.Injective lowDigits := by
  intro p q he
  have hh := List.cons.inj he
  apply Prod.ext (Fin.ext hh.1)
  funext i
  apply Fin.ext
  have hd := congrArg (fun l : List ℕ => l[i.val]?) hh.2
  rw [List.getElem?_ofFn, List.getElem?_ofFn, dif_pos i.isLt, dif_pos i.isLt] at hd
  simp only [Option.some.injEq, Fin.eta] at hd
  unfold skipDigit at hd
  split at hd <;> split at hd <;> omega

private theorem lowDigits_miss (p : Pattern) (d : ℕ) (h0 : 0 < d) (h1 : d < 10) :
    (lowDigits p)[d]? ≠ some d := by
  obtain ⟨k,rfl⟩ : ∃ k, d = k+1 := ⟨d-1,by omega⟩
  have hk : k < 9 := by omega
  change (List.ofFn (fun i : Fin 9 => skipDigit (i.val+1) (p.2 i).val))[k]? ≠ some (k+1)
  rw [List.getElem?_ofFn, dif_pos hk]
  simp only [ne_eq, Option.some.injEq, skipDigit]
  split <;> omega

private def blockedNumber (q : ℕ) (p : Pattern) : ℕ := q*10^10 + Nat.ofDigits 10 (lowDigits p)

private theorem blockedNumber_inj (q : ℕ) : Function.Injective (blockedNumber q) := by
  intro p p' he
  apply lowDigits_inj
  apply Nat.injOn_ofDigits (by decide : 1 < 10) 10
      ⟨length_lowDigits p, bounded_lowDigits p⟩ ⟨length_lowDigits p', bounded_lowDigits p'⟩
  exact Nat.add_left_cancel he

private theorem blockedNumber_digits (q : ℕ) (hq : 0 < q) (p : Pattern) :
    Nat.digits 10 (blockedNumber q p) = lowDigits p ++ Nat.digits 10 q := by
  have he : Nat.ofDigits 10 (lowDigits p ++ Nat.digits 10 q) = blockedNumber q p := by
    rw [Nat.ofDigits_append, Nat.ofDigits_digits, length_lowDigits]
    simp [blockedNumber, add_comm, mul_comm]
  rw [← he]
  apply Nat.digits_ofDigits 10 (by decide)
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact bounded_lowDigits p x h
    · exact Nat.digits_lt_base (by decide) h
  · intro hL
    have hq' := (Nat.digits_ne_nil_iff_ne_zero (b := 10)).mpr hq.ne'
    rw [List.getLast_append_of_right_ne_nil _ _ hq']
    exact Nat.getLast_digit_ne_zero 10 hq.ne'

private theorem blockedNumber_omitted (f : ℕ → ℕ) (hf : Admissible f)
    (q : ℕ) (hq : 0 < q) (p : Pattern) : blockedNumber q p ∉ Set.range f := by
  rintro ⟨n, hn⟩
  obtain ⟨d0,d10,h⟩ := hf.2.2.2 (n+1) (by omega)
  change (history f (n+1))[(Nat.digits 10 (f (n+1))).getLastD 0]? = _ at h
  let d := (Nat.digits 10 (f (n+1))).getLastD 0
  change 0 < d at d0
  change d < 10 at d10
  change (history f (n+1))[d]? = some d at h
  rw [history, hn, blockedNumber_digits q hq p, List.append_assoc,
    List.getElem?_append_left (by rwa [length_lowDigits])] at h
  exact lowDigits_miss p d d0 d10 h

open Classical in
/-- At least 3,874,204,890 values are omitted in each aligned block of 10^10
positive integers by every infinite sequence satisfying the digit rule. -/
theorem omitted_in_block (f : ℕ → ℕ) (hf : Admissible f) (q : ℕ) (hq : 0 < q) :
    10*9^9 ≤ ((Ico (q*10^10) ((q+1)*10^10)).filter (fun n => n ∉ Set.range f)).card := by
  let excluded := (univ : Finset Pattern).image (blockedNumber q)
  have hcard : excluded.card = 10*9^9 := by
    rw [card_image_of_injective _ (blockedNumber_inj q)]
    simp [Fintype.card_pi]
  rw [← hcard]
  apply card_le_card
  intro m hm
  obtain ⟨p,_,rfl⟩ := mem_image.mp hm
  have hl := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) (bounded_lowDigits p)
  rw [length_lowDigits] at hl
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨?_,?_⟩, blockedNumber_omitted f hf q hq p⟩
  · simp [blockedNumber]
  · unfold blockedNumber
    rw [add_mul]
    omega

end DigitDuplication

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a336035.main) := by
  classical
  intro ⟨f, hf, hs⟩
  have hc := DigitDuplication.omitted_in_block f hf.1 1 (by decide)
  obtain ⟨n, hn⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 10*9^9) hc)
  have h := Finset.mem_filter.mp hn
  exact h.2 (hs n (by have := (Finset.mem_Ico.mp h.1).1; omega))
