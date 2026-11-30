import OMAStatements.S_oeis_a219665
import Mathlib

/-!
The factoradic weights give a barrier: from x≥q n!, one step cannot go
below q(n!−1). Thus a trajectory from above 2n! first enters its last
factorial block at either 2n!−2 or 2n!−1. Inside that block, subtracting
n! from the current value turns the step into r ↦ parent(r)−1.
This smaller trajectory enters below 6 at 4 or 5, and both lead to 1.
Consequently all starts at least 2n! visit n!+1. Since n! and n!+1
have the same parent, uniqueness at a positive depth identifies the
desired trunk vertex.
-/

namespace A219665Lane

open OMA.S_oeis_a219665 Finset
open scoped BigOperators


private theorem digit_as_remainder (x i : ℕ) : digit x i = x % (i+1).factorial / i.factorial := by
  rw [digit,Nat.factorial_succ,Nat.mod_mul_left_div_self]

private theorem digit_zero_of_lt {x i : ℕ} (h : x < i.factorial) : digit x i = 0 := by
  simp [digit,Nat.div_eq_of_lt h]

private theorem digit_add_factorial (x i n : ℕ) (h : i < n) :
    digit (n.factorial+x) i = digit x i := by
  have hdiv := Nat.factorial_dvd_factorial (show i+1≤n by omega)
  rw [digit_as_remainder,digit_as_remainder,Nat.add_mod,
    Nat.mod_eq_zero_of_dvd hdiv,zero_add,Nat.mod_mod]

private theorem reconstruction (x k : ℕ) :
    ∑ i ∈ range k, digit x i * i.factorial = x % k.factorial := by
  induction k with
  | zero => simp [Nat.factorial_zero,Nat.mod_one]
  | succ k ih =>
    rw [sum_range_succ,ih,digit_as_remainder]
    have hdiv := Nat.factorial_dvd_factorial (Nat.le_succ k)
    conv_lhs => rw [← Nat.mod_mod_of_dvd x hdiv]
    simpa only [add_comm,mul_comm] using Nat.div_add_mod (x%(k+1).factorial) k.factorial

private theorem n_lt_factorial_succ (x : ℕ) : x < (x+1).factorial :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self x) (Nat.self_le_factorial _)

private theorem reconstruction_full (x : ℕ) :
    ∑ i ∈ range (x+1), digit x i * i.factorial = x := by
  rw [reconstruction,Nat.mod_eq_of_lt (n_lt_factorial_succ x)]

private theorem parent_truncate {x k : ℕ} (h : x < k.factorial) :
    parent x = ∑ i ∈ range k, digit x i * (i.factorial-1) := by
  unfold parent
  have hz (i : ℕ) (hi : k ≤ i) : digit x i * (i.factorial-1) = 0 := by
    rw [digit_zero_of_lt (h.trans_le (Nat.factorial_le (by omega))),zero_mul]
  rcases le_total (x+1) k with h₁ | h₁
  · apply Finset.sum_subset (Finset.range_mono h₁)
    intro i _ hi
    rw [Finset.mem_range] at hi
    rw [digit_zero_of_lt (lt_of_lt_of_le (by omega : x < i) (Nat.self_le_factorial _)),zero_mul]
  · symm
    apply Finset.sum_subset (Finset.range_mono h₁)
    intro i _ hi
    rw [Finset.mem_range] at hi
    exact hz i (by omega)

private theorem parent_strict {x : ℕ} (hx : 0 < x) : parent x < x := by
  have h : ∃ i ∈ range (x+1), digit x i ≠ 0 := by
    by_contra! h
    have s : ∑ i ∈ range (x+1), digit x i * i.factorial = 0 :=
      sum_eq_zero fun i hi => by rw [h i hi,zero_mul]
    rw [reconstruction_full] at s
    omega
  conv_rhs => rw [← reconstruction_full x]
  rw [parent]
  apply sum_lt_sum (fun i _ => Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  obtain ⟨i,hi,hd⟩ := h
  refine ⟨i,hi,Nat.mul_lt_mul_of_pos_left ?_ (Nat.pos_of_ne_zero hd)⟩
  have := Nat.factorial_pos i
  omega

private theorem parent_barrier {x n q : ℕ} (h : q*n.factorial ≤ x) :
    q*(n.factorial-1) ≤ parent x := by
  by_cases hq : q=0
  · simp [hq]
  have hF : 0 < n.factorial := Nat.factorial_pos _
  have hqpos : 1 ≤ q := by omega
  have hFx : n.factorial ≤ x := by
    calc
      _ = 1*n.factorial := by simp
      _ ≤ q*n.factorial := Nat.mul_le_mul_right _ hqpos
      _ ≤ x := h
  have hn : n ≤ x+1 := (Nat.self_le_factorial n).trans (by omega)
  let hiSet := range (x+1) \ range n
  have hdSum : ∑ i ∈ hiSet, digit x i * i.factorial = n.factorial*(x/n.factorial) := by
    have hcom := sum_sdiff (f := fun i => digit x i * i.factorial) (range_mono hn)
    rw [reconstruction,reconstruction_full] at hcom
    have hdiv := Nat.div_add_mod x n.factorial
    exact Nat.add_right_cancel (hcom.trans hdiv.symm)
  have hh (i : ℕ) (hi : i ∈ hiSet) :
      (n.factorial-1)*(digit x i*i.factorial) ≤
        n.factorial*(digit x i*(i.factorial-1)) := by
    have hni : n ≤ i := by
      have hn' := (mem_sdiff.mp hi).2
      rw [mem_range] at hn'
      omega
    have hle := Nat.factorial_le hni
    have hp := Nat.factorial_pos i
    have hm : (n.factorial-1)*i.factorial ≤ n.factorial*(i.factorial-1) := by
      rw [Nat.sub_mul,Nat.mul_sub,one_mul,mul_one,Nat.mul_comm n.factorial i.factorial]
      omega
    simpa only [mul_left_comm] using Nat.mul_le_mul_left (digit x i) hm
  have hpart : (n.factorial-1)*(n.factorial*(x/n.factorial)) ≤ n.factorial*parent x := by
    rw [← hdSum,Finset.mul_sum,parent,Finset.mul_sum]
    exact (sum_le_sum hh).trans (sum_le_sum_of_subset_of_nonneg
      (sdiff_subset : hiSet ⊆ range (x+1)) (fun _ _ _ => Nat.zero_le _))
  have hdiv : q ≤ x/n.factorial := (Nat.le_div_iff_mul_le hF).mpr h
  apply Nat.le_of_mul_le_mul_left _ hF
  calc
    _ ≤ n.factorial*((x/n.factorial)*(n.factorial-1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hdiv)
    _ = (n.factorial-1)*(n.factorial*(x/n.factorial)) := by ring
    _ ≤ _ := hpart

private theorem parent_last_block {n r : ℕ} (hn : 1 ≤ n) (hr : r < n.factorial) :
    parent (n.factorial+r) = n.factorial-1+parent r := by
  have h₁ : n.factorial+r < (n+1).factorial := by
    rw [Nat.factorial_succ]
    have h := Nat.mul_le_mul_right n.factorial (show 2≤n+1 by omega)
    omega
  rw [parent_truncate h₁,parent_truncate hr,sum_range_succ]
  have hd : digit (n.factorial+r) n = 1 := by
    unfold digit
    have h : (n.factorial+r)/n.factorial = 1 := by
      apply Nat.div_eq_of_lt_le <;> simp <;> omega
    rw [h,Nat.mod_eq_of_lt (by omega)]
  rw [hd,one_mul,add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [digit_add_factorial _ _ _ (mem_range.mp hi)]

end A219665Lane

namespace A219665Lane

open OMA.S_oeis_a219665 Finset
open scoped BigOperators

private theorem parent_zero : parent 0 = 0 := by decide
private theorem parent_one : parent 1 = 0 := by decide
private theorem parent_four : parent 4 = 2 := by decide
private theorem parent_five : parent 5 = 2 := by decide

/-- Downward trajectories enter a threshold band whenever jumps from above its
upper endpoint cannot skip the band. -/
private theorem enters_band (f : ℕ → ℕ) {lo hi : ℕ}
    (hdown : ∀ y ≥ hi, f y < y) (hbar : ∀ y ≥ hi, lo ≤ f y) :
    ∀ x ≥ lo, ∃ j : ℕ, lo ≤ (f^[j]) x ∧ (f^[j]) x < hi := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    by_cases h : x < hi
    · exact ⟨0,hx,h⟩
    · obtain ⟨j,hlo,hhi⟩ := ih (f x) (hdown x (by omega)) (hbar x (by omega))
      exact ⟨j+1,by simpa only [Function.iterate_succ_apply] using hlo,
        by simpa only [Function.iterate_succ_apply] using hhi⟩

private theorem last_block_hits {n : ℕ} (hn : 3 ≤ n) :
    ∀ r : ℕ, 4 ≤ r → r < n.factorial →
      ∃ j : ℕ, (parent^[j]) (n.factorial+r) = n.factorial+1 := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr hr'
    have h := parent_last_block (n := n) (r := r) (by omega) hr'
    have hF : 0 < n.factorial := Nat.factorial_pos _
    by_cases hr6 : r < 6
    · refine ⟨1, ?_⟩
      rw [Function.iterate_one,h]
      have hr2 : parent r=2 := by
        interval_cases r
        · exact parent_four
        · exact parent_five
      omega
    · have hb : 5 ≤ parent r := by
        have h₁ := parent_barrier (x := r) (n := 3) (q := 1) (by
          change 6 ≤ r
          omega)
        exact h₁
      have hs : parent r < r := parent_strict (by omega)
      obtain ⟨j,hj⟩ := ih (parent r-1) (by omega) (by omega) (by omega)
      refine ⟨j+1, ?_⟩
      rw [Function.iterate_succ_apply,h,show n.factorial-1+parent r =
        n.factorial+(parent r-1) by omega]
      exact hj

private theorem all_large_hit {n y : ℕ} (hn : 3 ≤ n) (hy : 2*n.factorial ≤ y) :
    ∃ j : ℕ, (parent^[j]) y = n.factorial+1 := by
  let F := n.factorial
  have hF : 6 ≤ F := Nat.factorial_le hn
  obtain ⟨i,hi,hi'⟩ := enters_band parent (lo := 2*(F-1)) (hi := 2*F)
    (fun x hx => parent_strict (by omega))
    (fun x hx => parent_barrier (n := n) (q := 2) hx)
    y (by omega)
  let r := (parent^[i]) y-F
  have hr : 4 ≤ r := by dsimp [r]; omega
  have hr' : r < F := by dsimp [r]; omega
  obtain ⟨j,hj⟩ := last_block_hits hn r hr hr'
  refine ⟨j+i, ?_⟩
  rw [Function.iterate_add_apply]
  have hsum : (parent^[i]) y = F+r := by dsimp [r]; omega
  rw [hsum]
  exact hj

private theorem parent_two : parent 2 = 1 := by decide
private theorem parent_three : parent 3 = 1 := by decide

private theorem iterate_le_start (y j : ℕ) : (parent^[j]) y ≤ y := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have h : parent ((parent^[j]) y) ≤ (parent^[j]) y := by
      by_cases hz : (parent^[j]) y = 0
      · simp [hz, parent_zero]
      · exact (parent_strict (Nat.pos_of_ne_zero hz)).le
    exact h.trans ih

private theorem exceptional_parent {n r : ℕ} (hn : 2 < n) (hr : r = 2 ∨ r = 3) :
    parent (n.factorial + r) = n.factorial := by
  have hF : 6 ≤ n.factorial := Nat.factorial_le (show 3 ≤ n by omega)
  have hpr : parent r = 1 := by
    rcases hr with rfl | rfl
    · exact parent_two
    · exact parent_three
  rw [parent_last_block (by omega) (by omega), hpr]
  omega

/-- Exactly the factorial successor itself and all starts at least three larger reach it. -/
theorem reaches_factorial_successor_iff {n y : ℕ} (hn : 2 < n) :
    (∃ j : ℕ, (parent^[j]) y = n.factorial + 1) ↔
      y = n.factorial + 1 ∨ n.factorial + 4 ≤ y := by
  let F := n.factorial
  have hF : 6 ≤ F := Nat.factorial_le (show 3 ≤ n by omega)
  change (∃ j : ℕ, (parent^[j]) y = F + 1) ↔ y = F + 1 ∨ F + 4 ≤ y
  constructor
  · rintro ⟨j, hj⟩
    have hy : F + 1 ≤ y := hj ▸ iterate_le_start y j
    by_cases hm : y = F + 1
    · exact Or.inl hm
    right
    by_contra! ht
    have hr : y - F = 2 ∨ y - F = 3 := by omega
    have he : y = F + (y - F) := by omega
    have hp : parent y = F := by
      calc
        parent y = parent (F + (y - F)) := congrArg parent he
        _ = F := exceptional_parent hn hr
    cases j with
    | zero => exact hm (by simpa only [Function.iterate_zero, id_eq] using hj)
    | succ j =>
      rw [Function.iterate_succ_apply, hp] at hj
      have := iterate_le_start F j
      omega
  · rintro (rfl | hy)
    · exact ⟨0, rfl⟩
    · by_cases hu : 2 * F ≤ y
      · exact all_large_hit hn hu
      · have he : y = F + (y - F) := by omega
        obtain ⟨j, hj⟩ := last_block_hits (n := n) hn (y - F) (by omega) (by omega)
        exact ⟨j, by
          calc
            (parent^[j]) y = (parent^[j]) (F + (y-F)) := congrArg (parent^[j]) he
            _ = F + 1 := hj⟩

/-- The factorial itself and its two children are its only descendants. -/
theorem reaches_factorial_iff {n y : ℕ} (hn : 2 < n) :
    (∃ j : ℕ, (parent^[j]) y = n.factorial) ↔
      y = n.factorial ∨ y = n.factorial + 2 ∨ y = n.factorial + 3 := by
  let F := n.factorial
  have hF : 0 < F := Nat.factorial_pos _
  change (∃ j : ℕ, (parent^[j]) y = F) ↔ y = F ∨ y = F + 2 ∨ y = F + 3
  constructor
  · rintro ⟨j, hj⟩
    have hy : F ≤ y := hj ▸ iterate_le_start y j
    by_cases hs : y = F + 1 ∨ F + 4 ≤ y
    · obtain ⟨k, hk⟩ := (reaches_factorial_successor_iff hn).mpr hs
      by_cases hjk : j ≤ k
      · have hadd : k - j + j = k := Nat.sub_add_cancel hjk
        rw [← hadd, Function.iterate_add_apply, hj] at hk
        have := iterate_le_start F (k-j)
        omega
      · have hk' : k < j := by omega
        obtain ⟨i, hi⟩ : ∃ i, j = (i+1)+k := ⟨j-k-1, by omega⟩
        rw [hi, Function.iterate_add_apply, hk, Function.iterate_succ_apply] at hj
        have hparent : parent (F + 1) = F - 1 := by
          have hF' : 6 ≤ n.factorial := Nat.factorial_le (show 3 ≤ n by omega)
          change parent (n.factorial + 1) = n.factorial - 1
          rw [parent_last_block (by omega) (by omega), parent_one, Nat.add_zero]
        rw [hparent] at hj
        have := iterate_le_start (F-1) i
        omega
    · omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, by simpa only [Function.iterate_one] using exceptional_parent hn (r := 2) (by omega)⟩
    · exact ⟨1, by simpa only [Function.iterate_one] using exceptional_parent hn (r := 3) (by omega)⟩

private theorem hits_zero (x : ℕ) : ∃ j : ℕ, (parent^[j]) x = 0 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x=0
    · exact ⟨0,hx⟩
    · obtain ⟨j,hj⟩ := ih (parent x) (parent_strict (by omega))
      exact ⟨j+1,by simpa only [Function.iterate_succ_apply] using hj⟩

private theorem depth_hits (x : ℕ) : (parent^[depth x]) x = 0 := by
  exact Nat.sInf_mem (hits_zero x)

private theorem depth_le_of_hits {x j : ℕ} (h : (parent^[j]) x = 0) : depth x ≤ j :=
  Nat.sInf_le h

private theorem depth_zero : depth 0 = 0 := by
  exact Nat.eq_zero_of_le_zero (depth_le_of_hits (j := 0) rfl)

private theorem depth_succ_of_pos {x : ℕ} (hx : 0 < x) : depth x=depth (parent x)+1 := by
  have ht := depth_hits x
  cases hd : depth x with
  | zero =>
    simp [hd] at ht
    omega
  | succ j =>
    rw [hd,Function.iterate_succ_apply] at ht
    apply le_antisymm
    · have hh : (parent^[depth (parent x)+1]) x = 0 := by
        rw [Function.iterate_succ_apply]
        exact depth_hits _
      simpa only [hd] using depth_le_of_hits hh
    · exact Nat.succ_le_succ (depth_le_of_hits ht)

private theorem depth_parent (x : ℕ) : depth (parent x)=depth x-1 := by
  by_cases hx : x=0
  · simp [hx,parent_zero,depth_zero]
  · rw [depth_succ_of_pos (show 0<x by omega)]
    omega

private theorem depth_iterate (x j : ℕ) : depth ((parent^[j]) x)=depth x-j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',depth_parent,ih]
    omega

private theorem exact_trunk {n : ℕ} (hn : 2 < n) :
    trunk (depth n.factorial)=n.factorial+1 := by
  let F := n.factorial
  have hF : 6 ≤ F := Nat.factorial_le hn
  have hsame : depth (F+1)=depth F := by
    have hp : parent (F+1)=parent F := by
      rw [parent_last_block (n := n) (r := 1) (by omega) (by omega),
        parent_one,add_zero, ← show F+0=F by simp]
      rw [parent_last_block (n := n) (r := 0) (by omega) (by omega),parent_zero,add_zero]
    rw [depth_succ_of_pos (by omega : 0<F+1),depth_succ_of_pos (by omega : 0<F),hp]
  have hpos : 0 < depth F := by
    rw [depth_succ_of_pos (by omega : 0 < F)]
    omega
  have hon : OnTrunk (F+1) := by
    intro M
    exact ⟨max M (2*F),le_max_left _ _,all_large_hit hn (le_max_right _ _)⟩
  have hs : {x : ℕ | OnTrunk x ∧ depth x=depth F} = {F+1} := by
    ext x
    constructor
    · rintro ⟨hx,hx'⟩
      obtain ⟨y,hy,k,hk⟩ := hx (2*F)
      obtain ⟨l,hl⟩ := all_large_hit hn hy
      have h₁ := (depth_iterate y k).symm.trans (congrArg depth hk)
      have h₂ := (depth_iterate y l).symm.trans (congrArg depth hl)
      rw [hx'] at h₁
      rw [hsame] at h₂
      have hkl : k=l := by omega
      exact Set.mem_singleton_iff.mpr (hk.symm.trans (hkl.symm ▸ hl))
    · intro hx
      rcases Set.mem_singleton_iff.mp hx with rfl
      exact ⟨hon,hsame⟩
  unfold trunk
  change sInf {x : ℕ | OnTrunk x ∧ depth x=depth F}=F+1
  rw [hs,csInf_singleton]

end A219665Lane


theorem OMA.solution : type_of% @OMA.S_oeis_a219665.main := by
  intro n hn
  exact A219665Lane.exact_trunk hn
