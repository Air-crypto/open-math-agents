import OMAReductions.R_arxiv_1808_00844_R1
import Mathlib

/-!
# A one-parameter test for the weighted finite harmonic sums

At depth r+1 and weight k, both sides are homogeneous of degree k in the
two initial parameters. On the line b=1 the difference vanishes at a=1 and
at a=-1,...,-r, where a common weight vanishes. When r<k, interpolation
therefore requires just k-r further values, in place of the (k+1)² grid
points in our parent reduction. If r≥k the composition sum is empty.
Homogeneity covers b≠0, and polynomial continuation on a second line
also covers b=0. This works for both strict and weak harmonic sums.

Source: Hirose, Murahara and Saito, arXiv:1808.00844, Conjecture 11.
-/
namespace OMA.R_arxiv_1808_00844_R1_H2_R1

open OMA.S_arxiv_1808_00844 Polynomial

private def comps (k r : ℕ) : Finset (Fin (r+1) → ℕ) :=
  (Fintype.piFinset (fun _ : Fin (r+1) => Finset.Icc 1 k)).filter (fun ks => ∑ i, ks i = k)

private theorem comp_pos {k r : ℕ} {ks : Fin (r+1) → ℕ} (h : ks ∈ comps k r) (i : Fin (r+1)) :
    0 < ks i := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp h).1 i)).1

private theorem comp_excess {k r : ℕ} {ks : Fin (r+1) → ℕ} (h : ks ∈ comps k r) : r < k := by
  have hs := Finset.sum_le_sum (s:=Finset.univ) (f:=fun _ : Fin (r+1) => (1:ℕ))
    (g:=ks) (fun i _ => comp_pos h i)
  rw [(Finset.mem_filter.mp h).2] at hs
  simpa using hs

private def A {R : Type*} [Semiring R] {r : ℕ} (x y : R) (i : Fin (r+1)) := x + i.val*y
private def B {R : Type*} [Semiring R] {r : ℕ} (x y : R) (i : Fin (r+1)) :=
  if i.val=0 then y else A x y i

private def W {R : Type*} [CommSemiring R] {r : ℕ} (k : ℕ) (h : (Fin (r+1) → ℕ) → R)
    (v : Fin (r+1) → R) := ∑ ks ∈ comps k r, (∏ i, v i ^ ks i)*h ks

private theorem Wscale {R : Type*} [CommSemiring R] {r k : ℕ} (h : (Fin (r+1) → ℕ) → R)
    (v : Fin (r+1) → R) (z : R) : W k h (fun i => z*v i)=z^k * W k h v := by
  unfold W
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ks hks
  simp only [mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
    (Finset.mem_filter.mp hks).2,mul_assoc]

private theorem Wzero {R : Type*} [CommSemiring R] {r k : ℕ} (h : (Fin (r+1) → ℕ) → R)
    {v : Fin (r+1) → R} {j : Fin (r+1)} (hj : v j=0) : W k h v = 0 := by
  apply Finset.sum_eq_zero
  intro ks hks
  apply mul_eq_zero_of_left
  apply Finset.prod_eq_zero (i:=j) (Finset.mem_univ _)
  rw [hj, zero_pow (comp_pos hks j).ne']

private theorem line {p k : ℕ} [Fact p.Prime] (hk : k<p) {P Q : (ZMod p)[X]}
    (hP : P.natDegree ≤ k) (hQ : Q.natDegree ≤ k)
    (h : ∀ a : Fin (k+1), P.eval (a.val : ZMod p) = Q.eval (a.val : ZMod p)) : P=Q := by
  classical
  let e : Fin (k+1) ↪ ZMod p := ⟨fun a => a.val, fun a b hab => Fin.ext <| by
    have hv := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt (by omega : a.val < p),ZMod.val_natCast_of_lt (by omega : b.val < p)] at hv⟩
  by_contra ne
  have hr : ∀ z ∈ (Finset.univ.map e : Finset (ZMod p)), z ∈ (P-Q).roots := by
    intro z hz
    obtain ⟨a,-,rfl⟩ := Finset.mem_map.mp hz
    rw [mem_roots (sub_ne_zero.mpr ne),IsRoot,eval_sub]
    exact sub_eq_zero.mpr (h a)
  have hc := (card_le_degree_of_subset_roots (p:=P-Q) (Z:=Finset.univ.map e) hr).trans
    (natDegree_sub_le_of_le hP hQ)
  simp at hc

private theorem interpolate {k r p : ℕ} [Fact p.Prime] (hk : k+1<p)
    (h : (Fin (r+1) → ℕ) → ZMod p)
    (test : r<k → ∀ u : ℕ, u+r ≤ k → u ≠ 1 →
      W k h (A (u:ZMod p) 1)=W k h (B u 1)) (x y : ZMod p) :
    W k h (A x y)=W k h (B x y) := by
  classical
  by_cases hr : r<k
  swap
  · have empty : comps k r=∅ := Finset.eq_empty_iff_forall_notMem.mpr fun ks hks => hr (comp_excess hks)
    simp [W,empty]
  let pol := fun (v : Fin (r+1) → (ZMod p)[X]) => W k (fun ks => C (h ks)) v
  have deg (v : Fin (r+1) → (ZMod p)[X]) (hv : ∀ i, (v i).natDegree ≤ 1) : (pol v).natDegree ≤ k := by
    apply natDegree_sum_le_of_forall_le
    intro ks hks
    refine (natDegree_mul_C_le _ _).trans ?_
    calc
      _ ≤ ∑ i, (v i ^ ks i).natDegree := natDegree_prod_le _ _
      _ ≤ ∑ i, ks i := Finset.sum_le_sum fun i _ => by
        simpa only [Nat.mul_one] using natDegree_pow_le_of_le (ks i) (hv i)
      _ = k := (Finset.mem_filter.mp hks).2
  have ev (v : Fin (r+1) → (ZMod p)[X]) (t : ZMod p) :
      (pol v).eval t = W k h (fun i => (v i).eval t) := by
    simp [pol,W,eval_finsetSum,eval_prod]
  have on_line (a b : (ZMod p)[X]) (ha : a.natDegree ≤ 1) (hb : b.natDegree ≤ 1)
      (hh : ∀ j : Fin (k+1), W k h (A (a.eval (j.val : ZMod p)) (b.eval (j.val : ZMod p))) =
        W k h (B (a.eval (j.val : ZMod p)) (b.eval (j.val : ZMod p)))) (t : ZMod p) :
      W k h (A (a.eval t) (b.eval t))=W k h (B (a.eval t) (b.eval t)) := by
    have da (i : Fin (r+1)) : (A a b i).natDegree ≤ 1 := by
      unfold A
      rw [← C_eq_natCast]
      exact natDegree_add_le_of_le ha ((natDegree_C_mul_le _ _).trans hb)
    have db (i : Fin (r+1)) : (B a b i).natDegree ≤ 1 := by
      unfold B; split <;> first | exact hb | exact da i
    have ea (j : ZMod p) : (pol (A a b)).eval j=W k h (A (a.eval j) (b.eval j)) := by
      rw [ev]; congr 1; funext i; simp [A]
    have eb (j : ZMod p) : (pol (B a b)).eval j=W k h (B (a.eval j) (b.eval j)) := by
      rw [ev]; congr 1; funext i; by_cases hi : i.val = 0 <;> simp [B,A,hi]
    have same := line (by omega : k<p) (deg _ da) (deg _ db) (fun j => (ea _).trans ((hh j).trans (eb _).symm))
    rw [← ea, ← eb, same]
  have slice (z : ZMod p) : W k h (A z 1)= W k h (B z 1) := by
    let P : (ZMod p)[X] := X - C (r:ZMod p)
    have dp : P.natDegree ≤ 1 := natDegree_sub_le_of_le natDegree_X_le (by simp : (C (r:ZMod p)).natDegree ≤ 1)
    have grid (j : Fin (k+1)) : W k h (A (P.eval (j.val : ZMod p)) ((1:(ZMod p)[X]).eval (j.val : ZMod p)))=
        W k h (B (P.eval (j.val : ZMod p)) ((1:(ZMod p)[X]).eval (j.val : ZMod p))) := by
      simp only [P,eval_sub,eval_X,eval_C,eval_one]
      by_cases lj : j.val<r
      · let i : Fin (r+1) := ⟨r-j.val,by omega⟩
        have ni : i.val ≠ 0 := by change r-j.val ≠ 0; omega
        have az : A ((j.val:ZMod p)-r) 1 i=0 := by
          simp only [A,i,Nat.cast_sub lj.le,mul_one]; ring
        rw [Wzero h az,Wzero h (v:=B ((j.val:ZMod p)-r) 1) (j:=i) (by simpa [B,ni] using az)]
      · rw [← Nat.cast_sub (by omega : r ≤ j.val)]
        by_cases one : j.val-r=1
        · congr 1; funext i; by_cases hi : i.val=0 <;> simp [one,B,A,hi]
        · exact test hr _ (by omega) one
    have hh := on_line P 1 dp (by simp) grid (z+r)
    simpa [P] using hh
  have nonzero (a b : ZMod p) (hb : b≠0) : W k h (A a b)=W k h (B a b) := by
    have da : (A a b : Fin (r+1) → ZMod p) = fun i => b * A (a/b) 1 i := by
      funext i; unfold A; field_simp <;> ring
    have db : (B a b : Fin (r+1) → ZMod p) = fun i => b * B (a/b) 1 i := by
      funext i; unfold B; split
      · simp
      · exact congrFun da i
    rw [da,db,Wscale,Wscale,slice]
  have grid (j : Fin (k+1)) : W k h (A ((C x).eval (j.val : ZMod p)) (((X+1):(ZMod p)[X]).eval (j.val : ZMod p)))=
      W k h (B ((C x).eval (j.val : ZMod p)) (((X+1):(ZMod p)[X]).eval (j.val : ZMod p))) := by
    apply nonzero
    simp only [eval_add,eval_X,eval_one]
    have e := ZMod.natCast_eq_zero_iff (j.val+1) p
    rw [Nat.cast_add, Nat.cast_one] at e
    exact fun he => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (e.mp he)
  simpa using on_line (C x) (X+1) (by simp) (natDegree_add_le_of_le natDegree_X_le (by simp : (1:(ZMod p)[X]).natDegree ≤ 1)) grid (y-1)
/-- Finite slope tests for strictly increasing harmonic summation. -/
def H1 : Prop := ∀ k r : ℕ, 1 ≤ r → r < k → ∃ P : ℕ, ∀ p : ℕ, p.Prime → P < p →
    ∀ u : ℕ, u+r ≤ k → u ≠ 1 → wsum p k (seqA u 1 r) = wsum p k (seqB u 1 r)

/-- The same finite slope tests for weakly increasing harmonic summation. -/
def H2 : Prop := ∀ k r : ℕ, 1 ≤ r → r < k → ∃ P : ℕ, ∀ p : ℕ, p.Prime → P < p →
    ∀ u : ℕ, u+r ≤ k → u ≠ 1 → wsumStar p k (seqA u 1 r) = wsumStar p k (seqB u 1 r)

theorem main : H1 → H2 → OMA.R_arxiv_1808_00844_R1.H2 := by
  classical
  intro strict weak k r _ hr
  have bounds : ∃ P : ℕ, ∀ p : ℕ, p.Prime → P<p → r<k → ∀ u : ℕ, u+r≤k → u≠1 →
      wsum p k (seqA u 1 r)=wsum p k (seqB u 1 r) ∧
      wsumStar p k (seqA u 1 r)=wsumStar p k (seqB u 1 r) := by
    by_cases h : r<k
    · obtain ⟨a,ha⟩ := strict k r hr h
      obtain ⟨b,hb⟩ := weak k r hr h
      exact ⟨a+b,fun p hp hbig _ u hu hne => ⟨ha p hp (by omega) u hu hne, hb p hp (by omega) u hu hne⟩⟩
    · exact ⟨0, fun _ _ _ hlt => (h hlt).elim⟩
  obtain ⟨P,hP⟩ := bounds
  refine ⟨P+k+1,?_⟩
  intro p hp hbig u v
  letI : Fact p.Prime := ⟨hp⟩
  have hpos : k+1<p := by omega
  have htests := hP p hp (by omega)
  have evalA (u v : ℕ) (i : Fin (r+1)) : ratMod p (seqA u v r i) = A (u:ZMod p) v i :=
    (OMA.R_arxiv_1808_00844_R1.nat_seq (p:=p) u v i).1
  have evalB (u v : ℕ) (i : Fin (r+1)) : ratMod p (seqB u v r i) = B (u:ZMod p) v i :=
    (OMA.R_arxiv_1808_00844_R1.nat_seq (p:=p) u v i).2
  have eval1A (u : ℕ) (i : Fin (r+1)) : ratMod p (seqA u 1 r i) = A (u:ZMod p) 1 i := by
    simpa using evalA u 1 i
  have eval1B (u : ℕ) (i : Fin (r+1)) : ratMod p (seqB u 1 r i) = B (u:ZMod p) 1 i := by
    simpa using evalB u 1 i
  constructor
  · have result := interpolate hpos (r:=r) (harm p) (fun hlt u hu hn => by
      simpa only [wsum, W, comps,eval1A,eval1B] using (htests hlt u hu hn).1) u.val v.val
    simpa only [wsum, W, comps,evalA,evalB] using result
  · have result := interpolate hpos (r:=r) (harmStar p) (fun hlt u hu hn => by
      simpa only [wsumStar, W, comps,eval1A,eval1B] using (htests hlt u hu hn).2) u.val v.val
    simpa only [wsumStar, W, comps,evalA,evalB] using result

end OMA.R_arxiv_1808_00844_R1_H2_R1
