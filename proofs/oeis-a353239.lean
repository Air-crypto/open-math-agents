import OMAStatements.S_oeis_a353239
import Mathlib

namespace OMA.A353239

open OMA.S_oeis_a353239

private def Candidate (n x : ℕ) : Prop :=
  0 < x ∧ (∀ i : Fin n, 0 < (i:ℕ) → a i ≠ x) ∧
    ((1 < Nat.gcd x (a (n-1))) ↔ ¬ (1 < Nat.gcd x (a (n-2)))) ∧
    x.primeFactors ≠ (a (n-1)).primeFactors

private theorem step_eq {n : ℕ} (hn : 3 < n) :
    a n = sInf {x : ℕ | Candidate n x} := by
  rw [a]
  simp [hn.not_ge, Candidate]

private theorem initial {n : ℕ} (hn : n ≤ 3) : a n = n := by
  rw [a]
  simp [hn]

private theorem hit_iff_pos {x y : ℕ} (hx : 0 < x) :
    1 < Nat.gcd x y ↔ ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ p ∣ y := by
  constructor
  · intro h
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (n:=Nat.gcd x y) (by omega)
    exact ⟨p,hp,hd.trans (Nat.gcd_dvd_left x y),hd.trans (Nat.gcd_dvd_right x y)⟩
  · rintro ⟨p,hp,hxp,hyp⟩
    have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left y hx) (Nat.dvd_gcd hxp hyp)
    have := hp.two_le
    omega

private theorem hit_prime {p y : ℕ} (hp : p.Prime) :
    1 < Nat.gcd p y ↔ p ∣ y := by
  rw [hit_iff_pos hp.pos]
  constructor
  · rintro ⟨q,hq,hqp,hqy⟩
    exact (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp ▸ hqy
  · exact fun h => ⟨p,hp,dvd_rfl,h⟩

private theorem hit_mul_fresh {q x y e : ℕ} (hq : q.Prime) (hx : 0 < x)
    (hy : ¬ q ∣ y) :
    1 < Nat.gcd (q^e*x) y ↔ 1 < Nat.gcd x y := by
  rw [hit_iff_pos (Nat.mul_pos (pow_pos hq.pos _) hx), hit_iff_pos hx]
  constructor
  · rintro ⟨p,hp,hpd,hpy⟩
    refine ⟨p,hp,?_,hpy⟩
    rcases hp.dvd_mul.mp hpd with h | h
    · have hqn := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h)
      exact (hy (hqn ▸ hpy)).elim
    · exact h
  · rintro ⟨p,hp,hpx,hpy⟩
    exact ⟨p,hp,dvd_mul_of_dvd_right hpx _,hpy⟩

private theorem separating_prime {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hdiff : x.primeFactors ≠ y.primeFactors) :
    ∃ p : ℕ, p.Prime ∧ ((p ∣ x) ↔ ¬ p ∣ y) ∧ (p ∣ x ∨ p ∣ y) := by
  classical
  obtain ⟨p,hp⟩ : ∃ p, ¬ (p ∈ x.primeFactors ↔ p ∈ y.primeFactors) := by
    by_contra! h
    exact hdiff (Finset.ext h)
  simp only [Nat.mem_primeFactors_of_ne_zero hx.ne', Nat.mem_primeFactors_of_ne_zero hy.ne'] at hp
  by_cases h : p.Prime
  · simp only [h,true_and] at hp
    exact ⟨p,h,by tauto,by tauto⟩
  · simp [h] at hp

private theorem fresh_pair_candidate {n p q : ℕ} (hn : 3 < n) (hp : p.Prime) (hq : q.Prime)
    (hiff : (p ∣ a (n-1)) ↔ ¬ p ∣ a (n-2))
    (hnew : ∀ i : ℕ, 0 < i → i < n → ¬ q ∣ a i) : Candidate n (p*q) := by
  refine ⟨Nat.mul_pos hp.pos hq.pos,?_,?_,?_⟩
  · intro i hi hai
    exact hnew i hi i.isLt (hai ▸ dvd_mul_left q p)
  · have changeHit (z : ℕ) (h : ¬q ∣ z) : (1 < Nat.gcd (p*q) z) ↔ p ∣ z := by
      simpa [mul_comm] using (hit_mul_fresh (e:=1) hq hp.pos h).trans (hit_prime hp)
    rw [changeHit _ (hnew (n-1) (by omega) (by omega)),
      changeHit _ (hnew (n-2) (by omega) (by omega))]
    exact hiff
  · intro he
    have hmem := hq.mem_primeFactors (dvd_mul_left q p) (Nat.mul_pos hp.pos hq.pos).ne'
    rw [he] at hmem
    exact hnew (n-1) (by omega) (by omega) (Nat.dvd_of_mem_primeFactors hmem)

private theorem fresh_candidate {n q : ℕ} (hn : 3 < n) (hq : q.Prime)
    (hx : 0 < a (n-1)) (hy : 0 < a (n-2))
    (hdiff : (a (n-1)).primeFactors ≠ (a (n-2)).primeFactors)
    (hnew : ∀ i : ℕ, 0 < i → i < n → ¬ q ∣ a i) :
    ∃ p : ℕ, p.Prime ∧ (p ∣ a (n-1) ∨ p ∣ a (n-2)) ∧ Candidate n (p*q) := by
  obtain ⟨p,hp,hiff,hpd⟩ := separating_prime hx hy hdiff
  exact ⟨p,hp,hpd,fresh_pair_candidate hn hp hq hiff hnew⟩

private theorem entry_good (n : ℕ) :
    (0 < n → 0 < a n) ∧ (2 ≤ n → (a n).primeFactors ≠ (a (n-1)).primeFactors) ∧
    (3 < n → Candidate n (a n)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n ≤ 3
    · refine ⟨by simp [initial hn], ?_, by omega⟩
      intro h₂
      interval_cases n
      · rw [initial (by decide : 2≤3), initial (by decide : 2-1≤3)]
        simp [(show Nat.Prime 2 by decide).primeFactors]
      · rw [initial (by decide : 3≤3), initial (by decide : 3-1≤3)]
        norm_num [(show Nat.Prime 3 by decide).primeFactors,
          (show Nat.Prime 2 by decide).primeFactors]
    · have h : 3 < n := by omega
      let B := (Finset.range n).sup a
      obtain ⟨q,hB,hq⟩ := Nat.exists_infinite_primes (B+1)
      have hnew (i : ℕ) (hi : 0 < i) (hin : i < n) : ¬ q ∣ a i := by
        intro hd
        have hle := Nat.le_of_dvd ((ih i hin).1 hi) hd
        have hlt : a i ≤ B := Finset.le_sup (f:=a) (Finset.mem_range.mpr hin)
        omega
      have hprev := ih (n-1) (by omega)
      obtain ⟨p,_,_,hc⟩ := fresh_candidate h hq (hprev.1 (by omega))
        ((ih (n-2) (by omega)).1 (by omega)) (by
          have hd := hprev.2.1 (by omega)
          rwa [show n - 1 - 1 = n-2 by omega] at hd) hnew
      have hs : Candidate n (a n) := by
        rw [step_eq h]
        exact Nat.sInf_mem (s := {x : ℕ | Candidate n x}) ⟨p*q,hc⟩
      exact ⟨fun _ => hs.1, fun _ => hs.2.2.2, fun _ => hs⟩

private theorem pos_a {n : ℕ} (hn : 0 < n) : 0 < a n := (entry_good n).1 hn

private theorem candidate_bound {n x : ℕ} (hn : 3 < n) (hx : Candidate n x) :
    a n ≤ x := (step_eq hn).trans_le (Nat.sInf_le hx)

private theorem candidate_self {n : ℕ} (hn : 3 < n) : Candidate n (a n) :=
  (entry_good n).2.2 hn

private theorem inj_pos {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (h : a i = a j) : i = j := by
  wlog hij : i ≤ j generalizing i j
  · exact (this hj hi h.symm (by omega)).symm
  by_contra! he
  have hlt : i < j := by omega
  by_cases hj3 : j ≤ 3
  · rw [initial (by omega),initial hj3] at h
    exact he h
  · exact (candidate_self (by omega : 3 < j)).2.1 ⟨i,hlt⟩ hi h

private theorem unbounded_prime_support (B : ℕ) :
    ∃ q n : ℕ, B < q ∧ q.Prime ∧ 0 < n ∧ q ∣ a n := by
  by_contra! h
  obtain ⟨q,hqB,hq⟩ := Nat.exists_infinite_primes (B+1)
  have hnew (i : ℕ) (hi : 0 < i) : ¬ q ∣ a i := h q i (by omega) hq hi
  have hbound (n : ℕ) : a (n+1) ≤ max 3 (B*q) := by
    by_cases hn : n+1 ≤ 3
    · rw [initial hn]
      exact hn.trans (le_max_left _ _)
    · have hn' : 3 < n+1 := by omega
      obtain ⟨p,hp,hd,hc⟩ := fresh_candidate hn' hq (pos_a (by omega))
        (pos_a (by omega)) (by
          have he := (entry_good ((n+1)-1)).2.1 (by omega)
          rwa [show n+1-1-1=n+1-2 by omega] at he) (fun i hi _ => hnew i hi)
      have hsmall : p ≤ B := by
        by_contra! hlt
        rcases hd with hd | hd
        · exact h p (n+1-1) hlt hp (by omega) hd
        · exact h p (n+1-2) hlt hp (by omega) hd
      exact (candidate_bound hn' hc).trans
        ((Nat.mul_le_mul_right q hsmall).trans (le_max_right _ _))
  have hInj : Function.Injective (fun n : ℕ => a (n+1)) := by
    intro i j hEq
    have := inj_pos (by omega) (by omega) hEq
    omega
  have hfinite : (Set.range (fun n : ℕ => a (n+1))).Finite := by
    apply (Set.finite_Iic (max 3 (B*q))).subset
    rintro _ ⟨n,rfl⟩
    exact hbound n
  exact (Set.infinite_range_of_injective hInj).not_finite hfinite

/-- Each prime divides terms arbitrarily far along the greedy sequence. -/
theorem late_prime_divisor {p : ℕ} (hp : p.Prime) (N₀ : ℕ) :
    ∃ n ≥ N₀, p ∣ a n := by
  classical
  by_contra! htail
  let N := max 4 (N₀+2)
  let B := (Finset.range N).sup a
  let e := B+1
  have hpow : B < p^e := lt_trans (by dsimp [e]; omega) (Nat.lt_pow_self hp.one_lt)
  obtain ⟨q,n₀,hqbig,hq,hn₀,hq₀⟩ := unbounded_prime_support (p^e)
  let F (i : ℕ) : Prop := 0 < i ∧ q ∣ a i
  have hF : ∃ i, F i := ⟨n₀,hn₀,hq₀⟩
  let n := Nat.find hF
  have hfirst : 0<n ∧ q∣a n := Nat.find_spec hF
  have hnew (i : ℕ) (hi : 0 < i) (hin : i < n) : ¬ q ∣ a i :=
    fun hd => Nat.find_min hF hin ⟨hi,hd⟩
  have hnN : N ≤ n := by
    by_contra! hlt
    have hqle := Nat.le_of_dvd (pos_a hfirst.1) hfirst.2
    have hna : a n ≤ B := Finset.le_sup (f:=a) (Finset.mem_range.mpr hlt)
    omega
  have hn : 3 < n := by dsimp [N] at hnN; omega
  obtain ⟨x,hx⟩ := hfirst.2
  have hxpos : 0<x := by
    by_contra! h
    have he : x = 0 := by omega
    have hh := pos_a hfirst.1
    rw [hx,he,mul_zero] at hh
    exact (lt_irrefl _ hh)
  have hold : ¬ p ∣ a (n-1) := by
    -- Strengthen the cutoff before selecting the new prime.
    apply htail
    dsimp [N] at hnN
    omega
  have hold₂ : ¬ p ∣ a (n-2) := by
    apply htail
    dsimp [N] at hnN
    omega
  have hpos : 0 < p^e*x := Nat.mul_pos (pow_pos hp.pos _) hxpos
  have hpd : p ∣ p^e*x := dvd_mul_of_dvd_left (dvd_pow_self p (by dsimp [e]; omega)) _
  have hlegal : Candidate n (p^e*x) := by
    refine ⟨hpos,?_,?_,?_⟩
    · intro i hi hei
      by_cases hlt : (i:ℕ) < N
      · have ha : a i ≤ B := Finset.le_sup (f:=a) (Finset.mem_range.mpr hlt)
        rw [hei] at ha
        have hax : p^e ≤ p^e*x := by
          simpa using Nat.mul_le_mul_left (p^e) (Nat.succ_le_of_lt hxpos)
        exact (not_le_of_gt hpow) (hax.trans ha)
      · exact htail i (by dsimp [N] at hlt; omega) (hei ▸ hpd)
    · have hprev (j : ℕ) (hpnot : ¬p ∣ a j) (hqnot : ¬q ∣ a j) :
          (1 < Nat.gcd (p^e*x) (a j)) ↔ 1 < Nat.gcd (q*x) (a j) := by
        rw [hit_mul_fresh hp hxpos hpnot]
        simpa using (hit_mul_fresh (e:=1) hq hxpos hqnot).symm
      rw [hprev _ hold (hnew (n-1) (by omega) (by omega)),
        hprev _ hold₂ (hnew (n-2) (by omega) (by omega)), ← hx]
      exact (candidate_self hn).2.2.1
    · intro he
      have hm := hp.mem_primeFactors hpd hpos.ne'
      rw [he] at hm
      exact hold (Nat.dvd_of_mem_primeFactors hm)
  have hle := candidate_bound hn hlegal
  rw [hx] at hle
  exact (Nat.mul_lt_mul_of_pos_right hqbig hxpos).not_ge hle

/-- A prime first dividing a term after the initial seed is paired with the
least prime dividing exactly one of the previous two terms. -/
theorem first_divisor_semiprime {q n : ℕ} (hq : q.Prime) (hn : 3 < n)
    (hqd : q ∣ a n)
    (hnew : ∀ i : ℕ, 0 < i → i < n → ¬ q ∣ a i) :
    ∃ p : ℕ, p.Prime ∧ ((p ∣ a (n-1)) ↔ ¬ p ∣ a (n-2)) ∧ a n = p*q ∧
      ∀ r : ℕ, r.Prime → ((r ∣ a (n-1)) ↔ ¬ r ∣ a (n-2)) → p ≤ r := by
  classical
  have hpos := pos_a (show 0 < n by omega)
  have hxor := (candidate_self hn).2.2.1
  have hs : ∃ p : ℕ, p.Prime ∧ p ∣ a n ∧
      ((p ∣ a (n-1)) ↔ ¬ p ∣ a (n-2)) ∧ (p ∣ a (n-1) ∨ p ∣ a (n-2)) := by
    by_cases h : 1 < Nat.gcd (a n) (a (n-1))
    · obtain ⟨p,hp,hd,h₁⟩ := (hit_iff_pos hpos).mp h
      have h₂ : ¬ p ∣ a (n-2) := by
        intro hd₂
        exact (hxor.mp h) ((hit_iff_pos hpos).mpr ⟨p,hp,hd,hd₂⟩)
      exact ⟨p,hp,hd,by simp [h₁,h₂],Or.inl h₁⟩
    · have hhit : 1 < Nat.gcd (a n) (a (n-2)) := by
        by_contra hmiss
        exact h (hxor.mpr hmiss)
      obtain ⟨p,hp,hd,h₂⟩ := (hit_iff_pos hpos).mp hhit
      have h₁ : ¬ p ∣ a (n-1) := by
        intro hd₁
        exact h ((hit_iff_pos hpos).mpr ⟨p,hp,hd,hd₁⟩)
      exact ⟨p,hp,hd,by simp [h₁,h₂],Or.inr h₂⟩
  obtain ⟨p,hp,hpd,hpiff,hpre⟩ := hs
  have hne : p ≠ q := by
    intro he
    subst p
    rcases hpre with h|h
    · exact hnew (n-1) (by omega) (by omega) h
    · exact hnew (n-2) (by omega) (by omega) h
  have hcop : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr (by
    intro hd
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd))
  have hle := Nat.le_of_dvd hpos (hcop.mul_dvd_of_dvd_of_dvd hpd hqd)
  have hupper := candidate_bound hn (fresh_pair_candidate hn hp hq hpiff hnew)
  have he := le_antisymm hupper hle
  refine ⟨p,hp,hpiff,he,?_⟩
  intro r hr hrif
  have hrle := candidate_bound hn (fresh_pair_candidate hn hr hq hrif hnew)
  rw [he] at hrle
  exact Nat.le_of_mul_le_mul_right hrle hq.pos

/-- Every smaller prime has already divided an earlier term when a new
prime divisor first appears after the initial seed. -/
theorem first_divisors_in_order {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hn : 3 < n) (hqd : q ∣ a n)
    (hnew : ∀ i : ℕ, 0 < i → i < n → ¬ q ∣ a i) :
    ∃ i : ℕ, 0 < i ∧ i < n ∧ p ∣ a i := by
  by_contra! hpnew
  obtain ⟨r,hr,hriff,he,_⟩ := first_divisor_semiprime hq hn hqd hnew
  have hle := candidate_bound hn (fresh_pair_candidate hn hr hp hriff hpnew)
  rw [he] at hle
  exact (Nat.mul_lt_mul_of_pos_left hpq hr.pos).not_ge hle

private theorem late_large_value (m : ℕ) :
    ∃ N, ∀ i ≥ N, m < a i := by
  let E : Set ℕ := {i | 0 < i ∧ a i ≤ m}
  have hsubset : a '' E ⊆ Set.Iic m := by
    rintro _ ⟨i,hi,rfl⟩
    exact hi.2
  have hE : E.Finite := ((Set.finite_Iic m).subset hsubset).of_finite_image
    (fun _ hi _ hj h => inj_pos hi.1 hj.1 h)
  obtain ⟨B,hB⟩ := hE.bddAbove
  refine ⟨B+1,?_⟩
  intro i hi
  by_contra! hsmall
  have h := hB (show i ∈ E from ⟨by omega,hsmall⟩)
  change i ≤ B at h
  omega

/-- Once the terms exceed a missing value, the occurrence of a common prime
factor with that value cannot switch from true to false. -/
theorem missing_hit_persists {m : ℕ} (hm : 1 < m)
    (hmiss : ∀ i > 0, a i ≠ m) :
    ∃ N ≥ 2, ∀ i ≥ N, 1 < Nat.gcd m (a i) → ∀ j ≥ i, 1 < Nat.gcd m (a j) := by
  obtain ⟨N,hN⟩ := late_large_value m
  let C := max N 2
  refine ⟨C,le_max_right _ _,?_⟩
  intro i hi hhit j hj
  have hstep (k : ℕ) (hk : C ≤ k) (hpast : 1 < Nat.gcd m (a k)) :
      1 < Nat.gcd m (a (k+1)) := by
    by_contra! hmissNow
    have hk2 : 2 ≤ k := (le_max_right N 2).trans hk
    have hlegal : Candidate (k+2) m := by
      refine ⟨by omega, fun u hu => hmiss u hu, ?_, ?_⟩
      · rw [show k+2-1=k+1 by omega,show k+2-2=k by omega]
        exact ⟨fun h => (not_lt_of_ge hmissNow h).elim, fun h => (h hpast).elim⟩
      · rw [show k+2-1=k+1 by omega]
        intro he
        obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd (n:=m) (by omega)
        have hm' := hp.mem_primeFactors hpm (by omega)
        rw [he] at hm'
        have hg := (hit_iff_pos (by omega : 0 < m)).mpr
          ⟨p,hp,hpm,Nat.dvd_of_mem_primeFactors hm'⟩
        omega
    have hsmall := candidate_bound (by omega : 3 < k+2) hlegal
    have hkN : N ≤ k+2 := (le_max_left N 2).trans (hk.trans (by omega))
    exact (hN (k+2) hkN).not_ge hsmall
  induction j, hj using Nat.le_induction with
  | base => exact hhit
  | succ k hk ih => exact hstep k (hi.trans hk) ih

/-- In particular, every prime appears as a term, not just as a divisor. -/
theorem prime_occurs {p : ℕ} (hp : p.Prime) :
    ∃ i > 0, a i = p := by
  by_contra! hmiss
  obtain ⟨N,hN,hpersist⟩ := missing_hit_persists hp.one_lt hmiss
  obtain ⟨i,hi,hpi⟩ := late_prime_divisor hp N
  have hd (j : ℕ) (hj : i ≤ j) : p ∣ a j :=
    (hit_prime hp).mp (hpersist i hi ((hit_prime hp).mpr hpi) j hj)
  have hc := (candidate_self (show 3 < i+2 by omega)).2.2.1
  rw [show i+2-1=i+1 by omega,show i+2-2=i by omega] at hc
  have hx (j : ℕ) (hj : i ≤ j) : 1 < Nat.gcd (a (i+2)) (a j) :=
    (hit_iff_pos (pos_a (by omega : 0 < i+2))).mpr ⟨p,hp,hd (i+2) (by omega),hd j hj⟩
  exact (hc.mp (hx (i+1) (by omega))) (hx i (by omega))

theorem surjective_pos (m : ℕ) (hm : 0 < m) : ∃ n > 0, a n = m := by
  by_cases hm1 : m = 1
  · exact ⟨1,by decide,(initial (by decide : 1≤3)).trans hm1.symm⟩
  by_contra! hmiss
  obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd hm1
  obtain ⟨N,hN,hpersist⟩ := missing_hit_persists (by omega : 1 < m) hmiss
  obtain ⟨i,hi,hpi⟩ := late_prime_divisor hp N
  have hhit : 1 < Nat.gcd m (a i) := (hit_iff_pos hm).mpr ⟨p,hp,hpm,hpi⟩
  let B := (Finset.range i).sup a
  obtain ⟨q,hqB,hq⟩ := Nat.exists_infinite_primes (max B m + 1)
  obtain ⟨j,hj,haj⟩ := prime_occurs hq
  have hij : i ≤ j := by
    by_contra! hlt
    have hd : a j ≤ B := Finset.le_sup (f:=a) (Finset.mem_range.mpr hlt)
    have := le_max_left B m
    omega
  have hbad := hpersist i hi hhit j hij
  rw [haj,Nat.gcd_comm] at hbad
  have hle := Nat.le_of_dvd hm ((hit_prime hq).mp hbad)
  have := le_max_right B m
  omega

end OMA.A353239

theorem OMA.solution : type_of% @OMA.S_oeis_a353239.main :=
  ⟨OMA.A353239.surjective_pos, fun _ _ => OMA.A353239.inj_pos⟩
