import OMAStatements.S_oeis_a383586
import Mathlib

/-!
Four-vessel pouring diameters. We prove the last sums for depths zero through three.
For depths four through ten the remaining hypotheses are finite. The largest
sum in their searches is below 8.2 million.

The tail argument pads the last vessel. If its initial total exceeds 2^d
times the sum of the other three, the last vessel cannot receive a pour
during the first d moves. Adding arbitrarily much to it therefore preserves
failure to reach zero within d moves. A single finite example handles each tail.

Independently of the seven proposed examples, a superincreasing starting tuple
gives a hard state for every total at least 1+q+q^2+q^3 with q=2^d.
The lower bound follows by tracking the sum of all earlier vessels after each pour.
Jäger and Lehtilä prove a logarithmic asymptotic lower bound by a separation
argument in Theorem 30 of arXiv:2504.03039. The exact finite checks here use
only the kernel and the move relation from the merged statement.
-/

namespace OMA.PourBound
open OMA.S_oeis_a383586

private abbrev lowerSum (a : State) (j : Fin 4) : ℕ := ∑ i ∈ Finset.Iio j, a i
private abbrev separated (d : ℕ) (a : State) : Prop :=
  ∀ j, (2^d - 1) * lowerSum a j < a j

private lemma le_prefix {i j : Fin 4} (a : State) (h : i < j) : a i ≤ lowerSum a j := by
  exact Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_Iio.mpr h)

private lemma grows_at_most (a b : State) (move : pour a b) (j : Fin 4) :
    lowerSum b j ≤ 2 * lowerSum a j := by
  obtain ⟨i,l,ne,_,rfl⟩ := move
  unfold lowerSum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  by_cases h : x = l
  · subst x
    simp only [Function.update_self]
    omega
  · rw [Function.update_of_ne h]
    by_cases e : x=i
    · subst x
      simp
    · rw [Function.update_of_ne e]
      omega

private lemma preserved {a b : State} {d : ℕ} (sep : separated (d+1) a) (move : pour a b) :
    separated d b := by
  intro j
  have grow := grows_at_most a b move j
  obtain ⟨i,l,ne,ordered,rfl⟩ := move
  have all := sep j
  have powpos : 0 < 2^d := by positivity
  have coeff : 2^(d+1)-1 = 2*(2^d-1)+1 := by rw [pow_succ];omega
  rw [coeff, Nat.add_mul, one_mul] at all
  have bound := Nat.mul_le_mul_left (2^d-1) grow
  have same : (2^d-1)*(2*lowerSum a j) = 2*(2^d-1)*lowerSum a j := by ring
  rw [same] at bound
  by_cases hj : j = l
  · subst j
    have il : i < l := by
      by_contra! h
      have li : l < i := lt_of_le_of_ne h ne.symm
      have sl := sep i
      have lp := le_prefix a li
      have one : 1 ≤ 2^(d+1)-1 := by omega
      have small := Nat.mul_le_mul_right (lowerSum a i) one
      simp only [one_mul] at small
      omega
    have low := le_prefix a il
    simp only [Function.update_self]
    omega
  · rw [Function.update_of_ne hj]
    by_cases ji : j=i
    · subst j
      simp only [Function.update_self]
      omega
    · rw [Function.update_of_ne ji]
      omega

private lemma nonzero {d : ℕ} {a : State} (h : separated d a) : ¬ hasZero a := by
  rintro ⟨i,eq⟩
  have hi := h i
  omega

private theorem no_empty {d : ℕ} {a : State} (h : separated d a) : ¬ canEmptyWithin d a := by
  induction d generalizing a with
  | zero => exact nonzero h
  | succ d ih =>
    rintro (zero|⟨b,m,done⟩)
    · exact nonzero h zero
    · exact ih (preserved h m) done

end OMA.PourBound

namespace OMA.PourBound
open OMA.S_oeis_a383586

private lemma prefix_formula (a : State) (j : Fin 4) :
    lowerSum a j = (![0, a 0, a 0+a 1, a 0+a 1+a 2] : Fin 4 → ℕ) j := by
  have h (j : Fin 4) : lowerSum a j = ∑ i : Fin 4, if i < j then a i else 0 := by
    have hs : Finset.Iio j = Finset.univ.filter (fun i : Fin 4 => i < j) := by ext; simp
    rw [lowerSum,hs,Finset.sum_filter]
  rw [h,Fin.sum_univ_four]
  fin_cases j <;> simp

theorem hard_above (d S : ℕ) (large : 1 + 2^d + (2^d)^2 + (2^d)^3 ≤ S) :
    ¬ diameterAtMost S d := by
  let q := 2^d
  have hq : 0<q := by dsimp [q]; positivity
  let a : State := ![1,q,q^2,S-(1+q+q^2)]
  have large' : 1+q+q^2+q^3 ≤ S := large
  have sum : total a = S := by
    simp [total,a,Fin.sum_univ_four]
    omega
  intro all
  apply no_empty (a:=a) (d:=d) _ (all a sum)
  intro j
  rw [prefix_formula]
  change (q-1)*_ < _
  fin_cases j <;> simp [a]
  all_goals have eq : (q-1)+1=q := by omega
  all_goals have diff := Nat.sub_add_cancel (show 1+q+q^2 ≤ S by omega)
  all_goals nlinarith [congrArg (fun t : ℕ => t*q) eq,
    congrArg (fun t : ℕ => t*q^2) eq]

end OMA.PourBound

namespace OMA.PourBound
open OMA.S_oeis_a383586

private abbrev transfer (a : State) (i j : Fin 4) : State :=
  Function.update (Function.update a i (2*a i)) j (a j-a i)

private lemma transfer_congr (a : State) (e : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    transfer (a ∘ e) i j = transfer a (e i) (e j) ∘ e := by
  funext k
  by_cases h : k=j
  · subst k; simp [transfer]
  · by_cases h' : k=i
    · subst k; simp [transfer,h,Function.update_of_ne]
    · simp [transfer,h,h',Function.update_of_ne]

private lemma perm_can {a : State} (e : Equiv.Perm (Fin 4)) (d : ℕ) :
    canEmptyWithin d (a ∘ e) → canEmptyWithin d a := by
  induction d generalizing a with
  | zero =>
    rintro ⟨i,h⟩
    exact ⟨e i,h⟩
  | succ d ih =>
    rintro (⟨i,h⟩|⟨_,⟨i,j,hne,le,rfl⟩,ok⟩)
    · exact Or.inl ⟨e i,h⟩
    · refine Or.inr ⟨_,⟨e i,e j,fun h => hne (e.injective h),le,rfl⟩,ih ?_⟩
      change canEmptyWithin d (transfer (a ∘ e) i j) at ok
      rwa [transfer_congr] at ok

private abbrev triple (s x y z : ℕ) : State := ![x,y,z,s-(x+y+z)]

private lemma total_triple {s x y z : ℕ} (h : x+y+z ≤ s) :
    total (triple s x y z) = s := by
  simp [total,triple,Fin.sum_univ_four]
  omega

end OMA.PourBound

namespace OMA.PourBound
open OMA.S_oeis_a383586

private abbrev fastMoves (rec : ℕ → ℕ → ℕ → ℕ → Bool) (x y z w : ℕ) : Bool :=
  decide (x ≤ y) && rec (2*x) (y-x) z w ||
  decide (x ≤ z) && rec (2*x) y (z-x) w ||
  decide (x ≤ w) && rec (2*x) y z (w-x) ||
  decide (y ≤ x) && rec (x-y) (2*y) z w ||
  decide (y ≤ z) && rec x (2*y) (z-y) w ||
  decide (y ≤ w) && rec x (2*y) z (w-y) ||
  decide (z ≤ x) && rec (x-z) y (2*z) w ||
  decide (z ≤ y) && rec x (y-z) (2*z) w ||
  decide (z ≤ w) && rec x y (2*z) (w-z) ||
  decide (w ≤ x) && rec (x-w) y z (2*w) ||
  decide (w ≤ y) && rec x (y-w) z (2*w) ||
  decide (w ≤ z) && rec x y (z-w) (2*w)

private abbrev has0 (x y z w : ℕ) := x == 0 || y == 0 || z == 0 || w == 0

private abbrev fast (n : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun x y z w => has0 x y z w)
    (fun _ rec x y z w => has0 x y z w || fastMoves rec x y z w) n

private lemma zero_iff (a : State) : has0 (a 0) (a 1) (a 2) (a 3) = true ↔ hasZero a := by
  simp only [has0,Bool.or_eq_true,beq_iff_eq]
  constructor
  · rintro (((h|h)|h)|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
  · rintro ⟨i,hi⟩
    fin_cases i <;> tauto

private lemma fast_iff (d : ℕ) (a : State) :
    fast d (a 0) (a 1) (a 2) (a 3) = true ↔ canEmptyWithin d a := by
  induction d generalizing a with
  | zero => exact zero_iff a
  | succ d ih =>
    change (has0 _ _ _ _ || fastMoves (fast d) _ _ _ _) = true ↔ _
    rw [Bool.or_eq_true,zero_iff]
    simp only [fastMoves,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro (h|h)
      · exact Or.inl h
      · rcases h with (((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)
        · refine Or.inr ⟨transfer a 0 1,⟨0,1,by decide,h.1,rfl⟩, (ih _).mp ?_⟩
          exact h.2
        · refine Or.inr ⟨transfer a 0 2,⟨0,2,by decide,h.1,rfl⟩, (ih _).mp ?_⟩
          exact h.2
        · refine Or.inr ⟨transfer a 0 3,⟨0,3,by decide,h.1,rfl⟩, (ih _).mp ?_⟩
          exact h.2
        · refine Or.inr ⟨transfer a 1 0,⟨1,0,by decide,h.1,rfl⟩, (ih _).mp ?_⟩
          exact h.2
        · refine Or.inr ⟨transfer a 1 2,⟨1,2,by decide,h.1,rfl⟩, (ih _).mp ?_⟩
          exact h.2
        · refine Or.inr ⟨transfer a 1 3,⟨1,3,by decide,h.1,rfl⟩, (ih _).mp ?_⟩
          exact h.2
        · refine Or.inr ⟨transfer a 2 0,⟨2,0,by decide,h.1,rfl⟩, (ih _).mp ?_⟩
          exact h.2
        · refine Or.inr ⟨transfer a 2 1,⟨2,1,by decide,h.1,rfl⟩, (ih _).mp ?_⟩
          exact h.2
        · refine Or.inr ⟨transfer a 2 3,⟨2,3,by decide,h.1,rfl⟩, (ih _).mp ?_⟩
          exact h.2
        · refine Or.inr ⟨transfer a 3 0,⟨3,0,by decide,h.1,rfl⟩, (ih _).mp ?_⟩
          exact h.2
        · refine Or.inr ⟨transfer a 3 1,⟨3,1,by decide,h.1,rfl⟩, (ih _).mp ?_⟩
          exact h.2
        · refine Or.inr ⟨transfer a 3 2,⟨3,2,by decide,h.1,rfl⟩, (ih _).mp ?_⟩
          exact h.2
    · rintro (z|⟨_,⟨i,j,ne,le,rfl⟩,good⟩)
      · exact Or.inl z
      · right
        change canEmptyWithin d (transfer a i j) at good
        have val := (ih _).mpr good
        fin_cases i <;> fin_cases j <;> first | contradiction | skip
        · left; left; left; left; left; left; left; left; left; left; left; exact ⟨le,val⟩
        · left; left; left; left; left; left; left; left; left; left; right; exact ⟨le,val⟩
        · left; left; left; left; left; left; left; left; left; right; exact ⟨le,val⟩
        · left; left; left; left; left; left; left; left; right; exact ⟨le,val⟩
        · left; left; left; left; left; left; left; right; exact ⟨le,val⟩
        · left; left; left; left; left; left; right; exact ⟨le,val⟩
        · left; left; left; left; left; right; exact ⟨le,val⟩
        · left; left; left; left; right; exact ⟨le,val⟩
        · left; left; left; right; exact ⟨le,val⟩
        · left; left; right; exact ⟨le,val⟩
        · left; right; exact ⟨le,val⟩
        · right; exact ⟨le,val⟩

end OMA.PourBound

namespace OMA.PourBound
open OMA.S_oeis_a383586

private abbrev upperCheck (s d : ℕ) : Bool :=
  (List.range (s/4+1)).all (fun x => (List.range ((s-x)/3+1)).all (fun y =>
    (List.range ((s-x-y)/2+1)).all (fun z =>
      decide (x≤y → y≤z → fast d x y z (s-(x+y+z)) = true))))

private theorem of_upper {s d : ℕ} (h : upperCheck s d = true) : diameterAtMost s d := by
  intro a ha
  let e := Tuple.sort a
  let b := a ∘ e
  have mb : Monotone b := Tuple.monotone_sort a
  have sum : total b = s := by
    calc
      total b = total a := Equiv.sum_comp e a
      _ = s := ha
  have linear := sum
  rw [total,Fin.sum_univ_four] at linear
  have xy := mb (show (0 : Fin 4) ≤ 1 by decide)
  have yz := mb (show (1 : Fin 4) ≤ 2 by decide)
  have zw := mb (show (2 : Fin 4) ≤ 3 by decide)
  have val : triple s (b 0) (b 1) (b 2) = b := by
    funext i
    fin_cases i <;> simp [triple]
    omega
  have h' := h
  simp only [upperCheck,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h'
  apply perm_can e
  have good := h' (b 0) (by omega) (b 1) (by omega) (b 2) (by omega) xy yz
  change canEmptyWithin d b
  rw [← val]
  exact (fast_iff _ _).mp good

private theorem bad_triple {s d x y z : ℕ} (h : x+y+z ≤ s)
    (fail : fast d x y z (s-(x+y+z)) = false) : ¬ diameterAtMost s d := by
  intro yes
  have pos := (fast_iff _ _).mpr (yes _ (total_triple h))
  change fast d x y z (s-(x+y+z)) = true at pos
  rw [fail] at pos
  contradiction

private lemma can_mono {a : State} {d e : ℕ} (h : d ≤ e) :
    canEmptyWithin d a → canEmptyWithin e a := by
  suffices step : ∀ d, ∀ a : State, canEmptyWithin d a → canEmptyWithin (d+1) a by
    intro done
    induction h with
    | refl => exact done
    | step h ih => exact step _ _ ih
  intro n
  induction n with
  | zero => intro a h; exact Or.inl h
  | succ n ih =>
    rintro a (z|⟨b,m,h⟩)
    · exact Or.inl z
    · exact Or.inr ⟨b,m,ih b h⟩

private lemma exact_of {s d : ℕ} (h : diameterAtMost s (d+1))
    (bad : ¬ diameterAtMost s d) : hasDiameter s (d+1) := by
  refine ⟨h,?_⟩
  intro e he yes
  exact bad (fun a ha => can_mono (by omega : e ≤ d) (yes a ha))

end OMA.PourBound

namespace OMA.PourBound
open OMA.S_oeis_a383586

private abbrev pad (a : State) (t : ℕ) := Function.update a (3 : Fin 4) (a 3+t)

private lemma preserve_total {a b : State} (move : pour a b) : total b = total a := by
  obtain ⟨i,j,ne,h,rfl⟩ := move
  fin_cases i <;> fin_cases j <;>
    simp_all [total,Fin.sum_univ_four,Function.update] <;> omega

private lemma unpad {a : State} {t d : ℕ} (h : 2^d * lowerSum a 3 < total a) :
    canEmptyWithin d (pad a t) → canEmptyWithin d a := by
  have nz {a : State} {t : ℕ} : hasZero (pad a t) → hasZero a := by
    rintro ⟨i,hi⟩
    by_cases e : i=3
    · subst i
      simp [pad] at hi
      exact ⟨3,hi.1⟩
    · exact ⟨i,by simpa [pad,e,Function.update_of_ne] using hi⟩
  induction d generalizing a with
  | zero => exact nz
  | succ d ih =>
    rintro (z|⟨_,⟨i,j,hij,le,rfl⟩,good⟩)
    · exact Or.inl (nz z)
    · have sum : total a = lowerSum a 3+a 3 := by
        rw [prefix_formula]
        simp [total,Fin.sum_univ_four]
      have p : 0<2^d := by positivity
      have mult : 2 * lowerSum a 3 ≤ 2^(d+1) * lowerSum a 3 := by
        apply Nat.mul_le_mul_right
        rw [pow_succ];omega
      have big : lowerSum a 3 < a 3 := by omega
      have largest (x : Fin 4) (hl : x ≠ 3) : a x < a 3 := by
        apply lt_of_le_of_lt (le_prefix a ?_) big
        have : x < (3 : Fin 4) := by omega
        exact this
      have hi : i ≠ 3 := by
        rintro rfl
        have lt := largest j hij.symm
        simp [pad,hij.symm,Function.update_of_ne] at le
        omega
      have legal : a i ≤ a j := by
        by_cases e : j=3
        · subst j; exact (largest i hi).le
        · simpa [pad,hi,e,Function.update_of_ne] using le
      let b := transfer a i j
      have move : pour a b := ⟨i,j,hij,legal,rfl⟩
      have ident : transfer (pad a t) i j = pad b t := by
        funext k
        by_cases e : j=3
        · subst j
          by_cases k3 : k=3
          · subst k; simp [b,transfer,pad,hi,Function.update_of_ne];omega
          · by_cases ki : k=i
            · subst k;simp [b,transfer,pad,hi,Function.update_of_ne]
            · simp [b,transfer,pad,k3,ki,Function.update_of_ne]
        · by_cases k3 : k=3
          · subst k;simp [b,transfer,pad,e,hi,Ne.symm e,Ne.symm hi,Function.update_of_ne]
          · by_cases kj : k=j
            · subst k;simp [b,transfer,pad,e,hi,Function.update_of_ne]
            · by_cases ki : k=i
              · subst k;simp [b,transfer,pad,e,hi,hij,Function.update_of_ne]
              · simp [b,transfer,pad,k3,kj,ki,Function.update_of_ne]
      have next : 2^d * lowerSum b 3 < total b := by
        rw [preserve_total move]
        have bound := Nat.mul_le_mul_left (2^d) (grows_at_most a b move 3)
        rw [← Nat.mul_assoc,← pow_succ] at bound
        exact lt_of_le_of_lt bound h
      refine Or.inr ⟨b,move,ih next ?_⟩
      change canEmptyWithin d (transfer (pad a t) i j) at good
      rwa [ident] at good

theorem reservoir_tail (x y z d : ℕ)
    (fail : ¬ canEmptyWithin d (triple (2^d*(x+y+z)+1) x y z)) :
    ∀ S : ℕ, 2^d*(x+y+z) < S → ¬ diameterAtMost S d := by
  let B := 2^d*(x+y+z)+1
  intro S large all
  have pos : 0 < 2^d := by positivity
  have le := Nat.mul_le_mul_right (x+y+z) (show 1 ≤ 2^d from pos)
  simp only [one_mul] at le
  have hb : x+y+z ≤ B := by dsimp [B];omega
  have hs : x+y+z ≤ S := by omega
  have hp : pad (triple B x y z) (S-B) = triple S x y z := by
    funext i
    fin_cases i <;> simp [pad,triple,Function.update]
    dsimp [B] at *
    omega
  have hB : 2^d*lowerSum (triple B x y z) 3 < total (triple B x y z) := by
    rw [prefix_formula,total_triple hb]
    simpa [triple,B]
  apply fail (unpad (t:=S-B) hB ?_)
  rw [hp]
  exact all _ (total_triple hs)

end OMA.PourBound

namespace OMA.PourBound
open OMA.S_oeis_a383586

private abbrev testTuple (s d : ℕ) (q : ℕ × ℕ × ℕ) :=
  decide (q.1+q.2.1+q.2.2 ≤ s) && !(fast d q.1 q.2.1 q.2.2 (s-(q.1+q.2.1+q.2.2)))

private lemma finite_tail {d lo hi : ℕ} {ws : List (ℕ × ℕ × ℕ)}
    (cert : (List.range (hi-lo-1)).all (fun j => ws.any (testTuple (lo+1+j) d)) = true) :
    ∀ s, lo<s → s<hi → ¬ diameterAtMost s d := by
  intro s hs upper
  have idx : s-(lo+1) ∈ List.range (hi-lo-1) := by simp;omega
  have hit := List.all_eq_true.mp cert _ idx
  have eq : lo+1+(s-(lo+1)) = s := by omega
  rw [eq] at hit
  obtain ⟨q,_,ht⟩ := List.any_eq_true.mp hit
  simp [testTuple] at ht
  exact bad_triple ht.1 ht.2

end OMA.PourBound

namespace OMA.PourBound
open OMA.S_oeis_a383586

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private lemma upper_0 : upperCheck 3 0 = true := by decide +kernel

private lemma exact_0 : hasDiameter 3 0 := by
  exact ⟨of_upper upper_0, by omega⟩

private lemma far_0 (s : ℕ) (hs : 3 < s) : ¬ diameterAtMost s 0 := by
  apply reservoir_tail 1 1 1 0 _ s hs
  rw [← fast_iff]
  decide +kernel

private lemma cutoff_0 (s : ℕ) (h : 3<s) : ¬ diameterAtMost s 0 := by
  exact far_0 s h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private lemma upper_1 : upperCheck 9 1 = true := by decide +kernel

private lemma exact_1 : hasDiameter 9 1 := by
  apply exact_of (of_upper upper_1)
  exact bad_triple (x:=1) (y:=1) (z:=1) (by decide) (by decide +kernel)

private lemma far_1 (s : ℕ) (hs : 12 < s) : ¬ diameterAtMost s 1 := by
  apply reservoir_tail 1 2 3 1 _ s hs
  rw [← fast_iff]
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private lemma near_1 (s : ℕ) (hs : 9 < s) (hb : s < 13) : ¬ diameterAtMost s 1 := by
  apply finite_tail (ws := [(1, 2, 3)]) _ s hs hb
  decide +kernel

private lemma cutoff_1 (s : ℕ) (h : 9<s) : ¬ diameterAtMost s 1 := by
  by_cases hb : s < 13
  · exact near_1 s h hb
  · exact far_1 s (by omega)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private lemma upper_2 : upperCheck 19 2 = true := by decide +kernel

private lemma exact_2 : hasDiameter 19 2 := by
  apply exact_of (of_upper upper_2)
  exact bad_triple (x:=1) (y:=2) (z:=3) (by decide) (by decide +kernel)

private lemma far_2 (s : ℕ) (hs : 44 < s) : ¬ diameterAtMost s 2 := by
  apply reservoir_tail 1 4 6 2 _ s hs
  rw [← fast_iff]
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private lemma near_2 (s : ℕ) (hs : 19 < s) (hb : s < 45) : ¬ diameterAtMost s 2 := by
  apply finite_tail (ws := [(1, 4, 6), (1, 4, 7), (2, 3, 7)]) _ s hs hb
  decide +kernel

private lemma cutoff_2 (s : ℕ) (h : 19<s) : ¬ diameterAtMost s 2 := by
  by_cases hb : s < 45
  · exact near_2 s h hb
  · exact far_2 s (by omega)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private lemma upper_3 : upperCheck 39 3 = true := by decide +kernel

private lemma exact_3 : hasDiameter 39 3 := by
  apply exact_of (of_upper upper_3)
  exact bad_triple (x:=1) (y:=4) (z:=6) (by decide) (by decide +kernel)

private lemma far_3 (s : ℕ) (hs : 168 < s) : ¬ diameterAtMost s 3 := by
  apply reservoir_tail 3 4 14 3 _ s hs
  rw [← fast_iff]
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private lemma near_3 (s : ℕ) (hs : 39 < s) (hb : s < 169) : ¬ diameterAtMost s 3 := by
  apply finite_tail (ws := [(1, 8, 13), (5, 9, 11), (1, 9, 13), (1, 9, 14), (1, 11, 15), (1, 10, 14)]) _ s hs hb
  decide +kernel

private lemma cutoff_3 (s : ℕ) (h : 39<s) : ¬ diameterAtMost s 3 := by
  by_cases hb : s < 169
  · exact near_3 s h hb
  · exact far_3 s (by omega)

end OMA.PourBound

namespace OMA.R_oeis_a383586_R1
open OMA.S_oeis_a383586 OMA.PourBound

/-- Exact diameters at the seven remaining explicitly listed sums. -/
def H1 : Prop := ∀ p ∈ conjecturedLastSums, 4 ≤ p.1 → hasDiameter p.2 p.1

/-- A hard quadruple for each sum in seven finite intervals. -/
def H2 : Prop :=
  ∀ p ∈ ([(4,86,593), (5,204,2017), (6,472,8065), (7,1180,47233), (8,2876,166145), (9,6880,1414657), (10,17496,8158209)] : List (ℕ × ℕ × ℕ)),
    ∀ S : ℕ, p.2.1 < S → S < p.2.2 →
      ∃ a : State, total a = S ∧ ¬ canEmptyWithin p.1 a

/-- Seven individual hard quadruples suffice to control all the infinite tails. -/
def H3 : Prop :=
  ∀ p ∈ ([(4,5,13,19), (5,13,23,27), (6,27,46,53), (7,16,62,291), (8,32,132,485), (9,236,752,1775), (10,1458,1504,5005)] : List (ℕ × ℕ × ℕ × ℕ)),
    let x := p.2.1
    let y := p.2.2.1
    let z := p.2.2.2
    ¬ canEmptyWithin p.1 (![x,y,z,(2^p.1*(x+y+z)+1)-(x+y+z)] : State)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a383586.main := by
  intro exacts finite witnesses p hp
  have endpt := hp
  simp only [conjecturedLastSums,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨exact_0,fun S h hd => cutoff_0 S h hd.1⟩
  · exact ⟨exact_1,fun S h hd => cutoff_1 S h hd.1⟩
  · exact ⟨exact_2,fun S h hd => cutoff_2 S h hd.1⟩
  · exact ⟨exact_3,fun S h hd => cutoff_3 S h hd.1⟩
  · refine ⟨exacts _ endpt (by decide),?_⟩
    intro S after hd
    by_cases small : S < 593
    · obtain ⟨a,ha,bad⟩ := finite (4,86,593) (by decide) S after small
      exact bad (hd.1 a ha)
    · exact reservoir_tail 5 13 19 4 (witnesses (4,5,13,19) (by decide))
        S (by omega) hd.1
  · refine ⟨exacts _ endpt (by decide),?_⟩
    intro S after hd
    by_cases small : S < 2017
    · obtain ⟨a,ha,bad⟩ := finite (5,204,2017) (by decide) S after small
      exact bad (hd.1 a ha)
    · exact reservoir_tail 13 23 27 5 (witnesses (5,13,23,27) (by decide))
        S (by omega) hd.1
  · refine ⟨exacts _ endpt (by decide),?_⟩
    intro S after hd
    by_cases small : S < 8065
    · obtain ⟨a,ha,bad⟩ := finite (6,472,8065) (by decide) S after small
      exact bad (hd.1 a ha)
    · exact reservoir_tail 27 46 53 6 (witnesses (6,27,46,53) (by decide))
        S (by omega) hd.1
  · refine ⟨exacts _ endpt (by decide),?_⟩
    intro S after hd
    by_cases small : S < 47233
    · obtain ⟨a,ha,bad⟩ := finite (7,1180,47233) (by decide) S after small
      exact bad (hd.1 a ha)
    · exact reservoir_tail 16 62 291 7 (witnesses (7,16,62,291) (by decide))
        S (by omega) hd.1
  · refine ⟨exacts _ endpt (by decide),?_⟩
    intro S after hd
    by_cases small : S < 166145
    · obtain ⟨a,ha,bad⟩ := finite (8,2876,166145) (by decide) S after small
      exact bad (hd.1 a ha)
    · exact reservoir_tail 32 132 485 8 (witnesses (8,32,132,485) (by decide))
        S (by omega) hd.1
  · refine ⟨exacts _ endpt (by decide),?_⟩
    intro S after hd
    by_cases small : S < 1414657
    · obtain ⟨a,ha,bad⟩ := finite (9,6880,1414657) (by decide) S after small
      exact bad (hd.1 a ha)
    · exact reservoir_tail 236 752 1775 9 (witnesses (9,236,752,1775) (by decide))
        S (by omega) hd.1
  · refine ⟨exacts _ endpt (by decide),?_⟩
    intro S after hd
    by_cases small : S < 8158209
    · obtain ⟨a,ha,bad⟩ := finite (10,17496,8158209) (by decide) S after small
      exact bad (hd.1 a ha)
    · exact reservoir_tail 1458 1504 5005 10 (witnesses (10,1458,1504,5005) (by decide))
        S (by omega) hd.1

end OMA.R_oeis_a383586_R1
