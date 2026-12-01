import OMAReductions.R_oeis_a333122_R1
import Mathlib

/-!
The merged R1 from @perturbedmuffin reduces the root to the frequency of six
specific prime-power translates. The upper bound below is cubic in t. Square
witnesses have just four base residues modulo 30. For the other powers the base
is below 4t² and the exponent below t. A power determines its translate by
division by 30, so the count needs no offset multiplier.

Thus the root follows if arbitrarily late blocks have more than 6t³ qualifying
translates, improving the t⁵ threshold in the original reduction. No lower
bound for those translates is asserted here.
-/

namespace OMA.A333122

open Classical Finset

private lemma scale_lt_binary (t : ℕ) (ht : 128 ≤ t) : 60 * t ^ 6 + 23 < 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    have lin : 10 * (t+1) ≤ 11*t := by omega
    have powers := Nat.pow_le_pow_left lin 6
    rw [mul_pow, mul_pow] at powers
    norm_num at powers
    have step : (t+1)^6 ≤ 2*t^6 := by omega
    rw [pow_succ (2 : ℕ) t]
    omega

private lemma lt_large_power (t : ℕ) (ht : 128 ≤ t) : 60 * t ^ 6 + 23 < 64 * t ^ 6 := by
  have h := Nat.pow_le_pow_left (show 2 ≤ t by omega) 6
  norm_num at h
  omega

def offsets : List ℕ := [7,11,13,17,19,23]

def exceptional (t : ℕ) : Finset ℕ :=
  (Icc (t ^ 6) (2 * t ^ 6)).filter fun k =>
      ∃ r ∈ offsets, IsPrimePow (30*k+r) ∧ ¬ (30*k+r).Prime

private def squareResidues : Finset ℕ := {7,13,17,23}
private lemma square_root_residue (p r : ℕ) (hr : r ∈ offsets)
    (h : p^2 % 30 = r) : p%30 ∈ squareResidues := by
  have tab : ∀ x : Fin 30, x.val^2 % 30 ∈ offsets → x.val ∈ squareResidues := by
    unfold offsets squareResidues
    decide +kernel
  have h0 : (p%30)^2 % 30 = p^2 % 30 := by
    conv_rhs => rw [Nat.pow_mod]
  exact tab ⟨p%30, Nat.mod_lt _ (by decide)⟩ (h0.trans h ▸ hr)

/-- A concrete cubic bound for the excluded translates. A prime power determines its
translate by Euclidean division by 30, so there is no extra factor for the six offsets. -/
theorem cubic_bound (t : ℕ) (ht : 128 ≤ t) :
    (exceptional t).card ≤ 6 * t ^ 3 := by
  let shell := range (8*t^3/30+1) ×ˢ squareResidues
  let squares := shell.image (fun (q,r) => (30*q+r)^2 / 30)
  let high := ((range (4*t^2)) ×ˢ range t).image (fun (p,e) => p^e / 30)
  have sub : exceptional t ⊆ squares ∪ high := by
    intro k hk
    obtain ⟨hmem,r,hr,hpp,hnp⟩ := mem_filter.mp hk
    have kr := (mem_Icc.mp hmem).2
    have rhi : r ≤ 23 := by
      have check : ∀ r ∈ offsets, r ≤ 23 := by unfold offsets; decide
      exact check r hr
    obtain ⟨p,e,hp,he,ep⟩ := (isPrimePow_nat_iff _).mp hpp
    have hexp : 2 ≤ e := by
      by_contra! h
      have : e = 1 := by omega
      subst e
      simp only [pow_one] at ep
      exact hnp (ep ▸ hp)
    have lim : p^e ≤ 60*t^6+23 := by omega
    have idx : (p^e)/30 = k := by
      omega
    by_cases h2 : e=2
    · subst e
      have pb : p < 8*t^3 := by
        by_contra! ge
        have h := Nat.pow_le_pow_left ge 2
        rw [show (8*t^3)^2 = 64*t^6 by ring] at h
        exact (not_lt_of_ge (h.trans lim)) (lt_large_power t ht)
      apply mem_union_left
      have m : p^2%30 = r := by omega
      refine mem_image.mpr ⟨(p/30,p%30), ?_, ?_⟩
      · change (p/30,p%30) ∈ range (8*t^3/30+1) ×ˢ squareResidues
        exact mem_product.mpr ⟨mem_range.mpr (by omega), square_root_residue p r hr m⟩
      · change (30*(p/30)+p%30)^2/30=k
        have pdec : 30*(p/30)+p%30=p := by omega
        rwa [pdec]
    · have el : e < t := by
        by_contra! ge
        have lower := (Nat.pow_le_pow_right (by decide : 0 < 2) ge).trans
          (Nat.pow_le_pow_left hp.two_le e)
        exact (not_lt_of_ge (lower.trans lim)) (scale_lt_binary t ht)
      have pb : p < 4*t^2 := by
        by_contra! ge
        have h := (Nat.pow_le_pow_left ge 3).trans
          (Nat.pow_le_pow_right hp.pos (show 3 ≤ e by omega))
        rw [show (4*t^2)^3 = 64*t^6 by ring] at h
        exact (not_lt_of_ge (h.trans lim)) (lt_large_power t ht)
      apply mem_union_right
      exact mem_image.mpr ⟨(p,e), mem_product.mpr ⟨mem_range.mpr pb, mem_range.mpr el⟩, idx⟩
  have bounds : squares.card ≤ 2*t^3 ∧ high.card ≤ 4*t^3 := by
    constructor
    · have h : squares.card ≤ shell.card := card_image_le
      have four : squareResidues.card = 4 := by decide
      dsimp [shell] at h
      rw [card_product, card_range, four] at h
      have ht3 : 4 ≤ t^3 := by
        have hh := Nat.pow_le_pow_left (show 2 ≤ t by omega) 3
        norm_num at hh
        omega
      omega
    · have h := card_image_le (s := (range (4*t^2)) ×ˢ range t)
        (f := fun q : ℕ × ℕ => q.1^q.2/30)
      simp only [card_product, card_range] at h
      change high.card ≤ 4*t^3
      simpa [show 4*t^2*t=4*t^3 by ring] using h
  have le := (card_le_card sub).trans (card_union_le _ _)
  omega


/-- A block containing more than the cubic bound in prime-power sextuples already
contains six primes in the prescribed positions. -/
theorem primes_of_more_than_cubic (t : ℕ) (ht : 128 ≤ t)
    (h : 6*t^3 < ((Icc (t^6) (2*t^6)).filter
        (fun k => ∀ r ∈ offsets, IsPrimePow (30*k+r))).card) :
    ∃ k ∈ Icc (t^6) (2*t^6), ∀ r ∈ offsets, (30*k+r).Prime := by
  by_contra! no
  have sub : ((Icc (t^6) (2*t^6)).filter (fun k => ∀ r ∈ offsets, IsPrimePow (30*k+r)))
      ⊆ exceptional t := by
    intro k hk
    obtain ⟨ki,all⟩ := mem_filter.mp hk
    obtain ⟨r,hr,notPrime⟩ := no k ki
    exact mem_filter.mpr ⟨ki,r,hr,all r hr,notPrime⟩
  exact (not_lt_of_ge ((card_le_card sub).trans (cubic_bound t ht))) h


/-- Cubically many prime-power sextuples suffice for the original infinitude. -/
theorem from_cubic_clusters
    (many : ∀ B : ℕ, ∃ t ≥ B, 6*t^3 <
      ((Icc (t^6) (2*t^6)).filter
        (fun k => ∀ r ∈ offsets, IsPrimePow (30*k+r))).card) :
    type_of% @OMA.S_oeis_a333122.main := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨t, ht, count⟩ := many (max 128 B)
  obtain ⟨k, hk, all⟩ := primes_of_more_than_cubic t ((le_max_left 128 B).trans ht) count
  refine ⟨(30*k+7)+(30*k+23), OMA.R_oeis_a333122_R1.sextuple_mem k all, ?_⟩
  have bt : B ≤ t := (le_max_right 128 B).trans ht
  have tk : t ≤ k := (Nat.le_self_pow (by decide : 6 ≠ 0) t).trans (mem_Icc.mp hk).1
  omega

end OMA.A333122


theorem OMA.solution : OMA.R_oeis_a333122_R1.H2 := by
  open OMA.A333122 in
  refine ⟨128, fun t ht => ?_⟩
  have bound := cubic_bound t ht
  have h2 : 6 ≤ t^2 := by
    have h := Nat.pow_le_pow_left (show 3 ≤ t by omega) 2
    norm_num at h
    omega
  calc
    _ ≤ 6*t^3 := bound
    _ ≤ t^2*t^3 := Nat.mul_le_mul_right _ h2
    _ = t^5 := by ring
