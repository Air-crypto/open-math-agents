import OMAStatements.S_oeis_a399797
import Mathlib

/-!
An unbounded deterministic orbit of natural numbers escapes to infinity. For this map
it must cross arbitrarily large primes whose next value is composite. Indeed, a composite
above four decreases, and a prime run cannot last forever: the affine map modulo its
second prime is a permutation, and eventually returns to zero. Multiplier one has
bounded orbits, and the two specified multiplier-two cycles are finite. This forces
a divergence witness at a multiplier of at least three if the first claim holds.
-/

namespace OMA.FactorOrbits
open OMA.S_oeis_a399797 Function Filter

private def upd (n d a : ℕ) : ℕ := if n % a = 0 then min d (a + n/a) else d

private theorem fold_bound (n b : ℕ) (l : List ℕ) : l.foldl (upd n) b ≤ b := by
  induction l generalizing b with
  | nil => rfl
  | cons a xs ih =>
    exact (ih _).trans (by unfold upd; split <;> omega)

private theorem fold_at (n b a : ℕ) (l : List ℕ) (ha : a ∈ l) (hd : a ∣ n) :
    l.foldl (upd n) b ≤ a + n/a := by
  induction l generalizing b with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | h
    · subst x
      exact (fold_bound n (upd n b a) xs).trans (by simp [upd, Nat.mod_eq_zero_of_dvd hd])
    · exact ih _ h

private theorem sum_le (n a : ℕ) (ha : 1 ≤ a) (han : a ≤ n) (hd : a ∣ n) :
    minFactorSum n ≤ a + n/a :=
  fold_at n (n+1) a (List.range' 1 n) (by simp only [List.mem_range']; exact ⟨a-1,by omega,by omega⟩) hd

private theorem sum_lower {n : ℕ} (hn : 2 ≤ n) : 2 ≤ minFactorSum n := by
  have aux (l : List ℕ) (hl : ∀ d ∈ l, 1 ≤ d ∧ d ≤ n) (b : ℕ) (hb : 2 ≤ b) :
      2 ≤ l.foldl (upd n) b := by
    induction l generalizing b with
    | nil => exact hb
    | cons d ds ih =>
      apply ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))
      obtain ⟨hd,hd'⟩ := hl d (by simp)
      have hdiv : 1 ≤ n/d := Nat.div_pos hd' hd
      unfold upd
      split <;> omega
  exact aux (List.range' 1 n) (by intro d hd; simp [List.mem_range'] at hd; omega) _ (by omega)

theorem composite_drop {n : ℕ} (hn : 4 < n) (hc : ¬ n.Prime) : minFactorSum n < n := by
  obtain ⟨a,b,ha,hb,hab⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ n)).mp hc
  have ha2 : 2 ≤ a := by by_contra! H; interval_cases a <;> simp_all
  have hb2 : 2 ≤ b := by by_contra! H; interval_cases b <;> simp_all
  have h := sum_le n a (by omega) ha.le ⟨b,hab.symm⟩
  have div : n/a = b := by rw [← hab, Nat.mul_div_cancel_left _ (by omega)]
  rw [div] at h
  by_cases a = 2
  · subst a; omega
  · have p := Nat.mul_le_mul (show 1 ≤ a-2 by omega) (show 1 ≤ b-1 by omega)
    have q : (a-2)*(b-1)+a+2*b = a*b+2 := by
      obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le ha2
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hb2
      simp only [Nat.add_sub_cancel_left]
      have : 2+d-1 = d+1 := by omega
      rw [this]; ring
    nlinarith

theorem step_two_le {k n : ℕ} (hk : 0 < k) (hn : 2 ≤ n) : 2 ≤ step k n := by
  unfold step; split
  · nlinarith [Nat.mul_le_mul (show 1 ≤ k by omega) hn]
  · exact sum_lower hn

theorem iter_two_le {k n : ℕ} (hk : 0 < k) (hn : 2 ≤ n) (t : ℕ) :
    2 ≤ (step k)^[t] n := by
  induction t with
  | zero => exact hn
  | succ t ih => rw [iterate_succ_apply']; exact step_two_le hk ih

private theorem even_trap {n : ℕ} (hn : 2 ≤ n) :
    ∃ B, ∀ t : ℕ, (step 1)^[t] n ≤ B := by
  let b := 2*(n+2)
  have nc : ¬ Nat.Prime b := by
    apply (Nat.not_prime_iff_exists_mul_eq (by dsimp [b]; omega)).mpr
    exact ⟨2,n+2,by dsimp [b]; omega,by dsimp [b]; omega,rfl⟩
  refine ⟨b,fun t => ?_⟩
  induction t with
  | zero => change n ≤ 2*(n+2); omega
  | succ t ih =>
    rw [iterate_succ_apply']
    generalize (step 1)^[t] n = v at *
    unfold step
    split
    · next hv => have : v ≠ b := fun e => nc (e ▸ hv); omega
    · next hv =>
        by_cases hh : 4 < v
        · exact (composite_drop hh hv).le.trans ih
        · have ub : minFactorSum v ≤ v+1 := fold_bound _ _ _
          dsimp [b]; omega

/-- An unbounded deterministic orbit of natural numbers escapes every finite interval. -/
theorem escape_of_unbounded {f : ℕ → ℕ} {n : ℕ}
    (h : ∀ B : ℕ, ∃ t : ℕ, B < f^[t] n) :
    ∀ B : ℕ, ∃ T : ℕ, ∀ t : ℕ, T ≤ t → B < f^[t] n := by
  have norep {i j : ℕ} (hij : i < j) (e : f^[i] n = f^[j] n) : False := by
    have per : IsPeriodicPt f (j-i) (f^[i] n) := by
      change f^[j-i] (f^[i] n) = f^[i] n
      rw [← iterate_add_apply, Nat.sub_add_cancel hij.le, ← e]
    obtain ⟨t,ht⟩ := h ((Finset.range j).sup (fun s => f^[s] n))
    have small (s : ℕ) (hs : s < j) : f^[s] n ≤ (Finset.range j).sup (fun z => f^[z] n) :=
      Finset.le_sup (f := fun z => f^[z] n) (Finset.mem_range.mpr hs)
    by_cases hti : t < i
    · exact (small _ (by omega)).not_gt ht
    · let r := (t-i) % (j-i)
      have hr : r < j-i := Nat.mod_lt _ (by omega)
      have heq : f^[r+i] n = f^[t] n := by
        rw [iterate_add_apply, per.iterate_mod_apply, ← iterate_add_apply, Nat.sub_add_cancel (by omega : i ≤ t)]
      exact (small _ (show r+i < j by omega)).not_gt (heq ▸ ht)
  have inj : Injective (fun t : ℕ => f^[t] n) := by
    intro i j e
    rcases lt_trichotomy i j with h | h | h
    · exact (norep h e).elim
    · exact h
    · exact (norep h e.symm).elim
  have conv := inj.tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at conv
  intro B
  exact eventually_atTop.mp (conv.eventually (eventually_gt_atTop B))

/-- The last prime of a consecutive run of prime terms. -/
private abbrev boundary (k p : ℕ) : Prop := p.Prime ∧ ¬ (k*p+1).Prime

private theorem stops_prime_run {k p : ℕ} (hk : 0 < k) (hp : p.Prime) :
    ∃ t : ℕ, boundary k ((step k)^[t] p) := by
  by_contra! none
  have allp (t : ℕ) : Nat.Prime ((step k)^[t] p) := by
    induction t with
    | zero => exact hp
    | succ t ih =>
      rw [iterate_succ_apply', step, if_pos ih]
      by_contra h
      exact none t ⟨ih,h⟩
  let a := fun t : ℕ => (step k)^[t] p
  have advance_eq (t : ℕ) : a (t+1) = k*a t+1 := by
    change (step k)^[t+1] p = k*((step k)^[t] p)+1
    rw [iterate_succ_apply',step,if_pos (allp t)]
  have inc : StrictMono a := strictMono_nat_of_lt_succ fun t => by
    rw [advance_eq]; have := Nat.mul_le_mul_right (a t) (show 1 ≤ k by omega); omega
  let q := a 1
  have hq : q.Prime := allp 1
  letI : Fact q.Prime := ⟨hq⟩
  have klt : k < q := by
    change k < a (0+1); rw [advance_eq]; change k < k*p+1
    nlinarith [Nat.mul_le_mul_left k hp.two_le]
  have kn : (k : ZMod q) ≠ 0 := by
    intro e; exact (Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff k q).mp e)).not_gt klt
  let F : ZMod q → ZMod q := fun z => k*z+1
  have fi : Injective F := by
    intro x y e
    exact mul_left_cancel₀ kn (add_right_cancel (show (k:ZMod q)*x+1 = k*y+1 from e))
  obtain ⟨d,hd,period⟩ := Function.mem_periodicPts.mp (fi.mem_periodicPts (0 : ZMod q))
  have iter (t : ℕ) : (a (1+t) : ZMod q) = F^[t] 0 := by
    induction t with
    | zero => change (q : ZMod q) = 0; simp
    | succ t ih =>
      rw [show 1+(t+1)=(1+t)+1 by omega, advance_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
        ih, iterate_succ_apply']
  have zero : (a (1+d) : ZMod q) = 0 := (iter d).trans period
  have divides := (ZMod.natCast_eq_zero_iff _ _).mp zero
  rcases (Nat.dvd_prime (allp (1+d))).mp divides with eq | eq
  · exact hq.ne_one eq
  · exact (inc (show 1 < 1+d by omega)).ne eq

theorem finds_boundary_or_four {k n : ℕ} (hk : 0 < k) (hn : 2 ≤ n) :
    ∃ t : ℕ, (step k)^[t] n = 4 ∨ boundary k ((step k)^[t] n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hp : n.Prime
    · obtain ⟨t,ht⟩ := stops_prime_run hk hp
      exact ⟨t, Or.inr ht⟩
    by_cases h4 : n = 4
    · exact ⟨0, Or.inl h4⟩
    have big : 4 < n := by
      by_contra! small
      interval_cases n <;> first | contradiction | norm_num at hp
    have sn : step k n = minFactorSum n := if_neg hp
    obtain ⟨t,ht⟩ := ih (step k n) (sn ▸ composite_drop big hp) (step_two_le hk hn)
    exact ⟨t+1,by simpa only [iterate_succ_apply] using ht⟩

theorem four_fixed (k : ℕ) : step k 4 = 4 := by
  change (if Nat.Prime 4 then k*4+1 else minFactorSum 4) = 4
  rw [if_neg (by decide : ¬ Nat.Prime 4)]; decide

theorem large_boundaries {k n : ℕ} (hk : 0 < k) (hn : 2 ≤ n)
    (esc : ∀ B : ℕ, ∃ T : ℕ, ∀ t : ℕ, T ≤ t → B < (step k)^[t] n) (B : ℕ) :
    ∃ t : ℕ, B < (step k)^[t] n ∧ boundary k ((step k)^[t] n) := by
  obtain ⟨T,hT⟩ := esc (max B 4)
  obtain ⟨j,hj⟩ := finds_boundary_or_four hk (iter_two_le hk hn T)
  have h := hT (j+T) (by omega)
  rw [← iterate_add_apply] at hj
  exact ⟨j+T, by omega, hj.resolve_left (by omega)⟩

end OMA.FactorOrbits

namespace OMA.R_oeis_a399797_R2
open OMA.S_oeis_a399797 OMA.FactorOrbits Function Filter

/-- A periodic last prime of a multiplier-two prime run must reach the known cycle. -/
def H1 : Prop := ∀ p d : ℕ, (p.Prime ∧ ¬ (2*p+1).Prime) → 0 < d → (step 2)^[d] p = p →
    ∃ s : ℕ, (step 2)^[s] p = 5

/-- Last primes of prime runs are bounded along each multiplier-two orbit started at one. -/
def H2 : Prop := ∀ p : ℕ, (p.Prime ∧ ¬ (2*p+1).Prime) → ∃ B : ℕ, ∀ t : ℕ,
    (Nat.Prime ((step 2)^[t] p) ∧ ¬ (2*((step 2)^[t] p)+1).Prime) → (step 2)^[t] p ≤ B

/-- One larger multiplier has arbitrarily large last primes on a single orbit. -/
def H3 : Prop := ∃ k p : ℕ, 3 ≤ k ∧ (p.Prime ∧ ¬ (k*p+1).Prime) ∧ ∀ B : ℕ, ∃ t : ℕ,
    (Nat.Prime ((step k)^[t] p) ∧ ¬ (k*((step k)^[t] p)+1).Prime) ∧ B < (step k)^[t] p

section

private def Hits (n : ℕ) : Prop := ∃ t : ℕ, (step 2)^[t] n = 4 ∨ (step 2)^[t] n = 5

private theorem pull_hits {n j : ℕ} (h : Hits ((step 2)^[j] n)) : Hits n := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t+j,by simpa only [iterate_add_apply] using ht⟩

private theorem hits_two (h₁ : H1) (h₂ : H2) {n : ℕ} (hn : 2 ≤ n) : Hits n := by
  obtain ⟨s,hs | boundary₀⟩ := finds_boundary_or_four (by decide : 0 < 2) hn
  · exact ⟨s, Or.inl hs⟩
  apply pull_hits (j := s)
  let p := (step 2)^[s] n
  change Hits p
  obtain ⟨B,hB⟩ := h₂ p boundary₀
  have noninj : ¬ Injective (fun t : ℕ => (step 2)^[t] p) := by
    intro inj
    have h := inj.tendsto_cofinite
    rw [Nat.cofinite_eq_atTop] at h
    obtain ⟨t,ht,hb⟩ := large_boundaries (k := 2) (by decide) boundary₀.1.two_le
      (fun u => eventually_atTop.mp (h.eventually (eventually_gt_atTop u))) B
    exact (hB t hb).not_gt ht
  obtain ⟨i,j,e,ne⟩ : ∃ i j : ℕ, (step 2)^[i] p = (step 2)^[j] p ∧ i ≠ j := by
    simpa only [Injective, not_forall, exists_prop] using noninj
  have repeated {u v : ℕ} (lt : u < v) (eq : (step 2)^[u] p = (step 2)^[v] p) : Hits p := by
    apply pull_hits (j := u)
    obtain ⟨a,ha | hb⟩ := finds_boundary_or_four (k := 2) (by decide) (iter_two_le (k := 2) (n := p) (by decide) boundary₀.1.two_le u)
    · exact ⟨a, Or.inl ha⟩
    apply pull_hits (j := a)
    have per : (step 2)^[v-u] ((step 2)^[a] ((step 2)^[u] p)) = (step 2)^[a] ((step 2)^[u] p) := by
      conv_lhs => rw [← iterate_add_apply, Nat.add_comm (v-u) a, iterate_add_apply,
        ← iterate_add_apply (step 2) (v-u) u, Nat.sub_add_cancel lt.le, ← eq]
    obtain ⟨t,ht⟩ := h₁ _ (v-u) hb (by omega) per
    exact ⟨t,Or.inr ht⟩
  rcases lt_or_gt_of_ne ne with lt | lt
  · exact repeated lt e
  · exact repeated lt e.symm

private theorem cycle_bound {n : ℕ} (hn : Hits n) : ∃ B, ∀ t : ℕ, (step 2)^[t] n ≤ B := by
  obtain ⟨s,hs⟩ := hn
  have per : IsPeriodicPt (step 2) 11 ((step 2)^[s] n) := by
    rcases hs with e | e
    · rw [e]; exact (show IsFixedPt (step 2) 4 from four_fixed 2).iterate 11
    · rw [e]
      change (step 2)^[11] 5 = 5
      have s5 : step 2 5 = 11 := by decide
      have s11 : step 2 11 = 23 := by decide
      have s23 : step 2 23 = 47 := by decide
      have s47 : step 2 47 = 95 := by decide
      have s95 : step 2 95 = 24 := by decide
      have s24 : step 2 24 = 10 := by decide
      have s10 : step 2 10 = 7 := by decide
      have s7 : step 2 7 = 15 := by decide
      have s15 : step 2 15 = 8 := by decide
      have s8 : step 2 8 = 6 := by decide
      have s6 : step 2 6 = 5 := by decide
      simp only [iterate_succ_apply, s5, s11, s23, s47, s95, s24, s10, s7, s15, s8, s6, iterate_zero_apply]
  refine ⟨(Finset.range (s+11)).sup (fun j => (step 2)^[j] n), fun t => ?_⟩
  have small (j : ℕ) (hj : j < s+11) :=
    Finset.le_sup (f := fun j => (step 2)^[j] n) (Finset.mem_range.mpr hj)
  by_cases lt : t < s
  · exact small t (by omega)
  let r := (t-s)%11
  have eq : (step 2)^[r+s] n = (step 2)^[t] n := by
    rw [iterate_add_apply, per.iterate_mod_apply, ← iterate_add_apply, Nat.sub_add_cancel (by omega : s ≤ t)]
  rw [← eq]; apply small; dsimp [r]; omega

/-- The original two assertions imply the strengthened witness at a multiplier of at least three. -/
theorem necessary_large_multiplier
    (h : type_of% @OMA.S_oeis_a399797.main) : H3 := by
  obtain ⟨h₂,k,n,hk,hn,esc⟩ := h
  have imposs (bound : ∃ B, ∀ t : ℕ, (step k)^[t] n ≤ B) : False := by
    obtain ⟨B,hB⟩ := bound
    obtain ⟨t,ht⟩ := esc B
    exact (hB t).not_gt (ht t le_rfl)
  have k3 : 3 ≤ k := by
    by_contra! hsmall
    interval_cases k
    · exact imposs (OMA.FactorOrbits.even_trap hn)
    · exact imposs (cycle_bound (h₂ n hn))
  obtain ⟨s,hs,hp⟩ := large_boundaries hk hn esc 4
  refine ⟨k, (step k)^[s] n, k3, hp, fun B => ?_⟩
  have tail (b : ℕ) : ∃ T : ℕ, ∀ t ≥ T, b < (step k)^[t] ((step k)^[s] n) := by
    obtain ⟨T,hT⟩ := esc b
    exact ⟨T, fun t ht => by rw [← iterate_add_apply]; exact hT _ (by omega)⟩
  obtain ⟨t,ht,hb⟩ := large_boundaries hk hp.1.two_le tail B
  exact ⟨t,hb,ht⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a399797.main := by
  rintro h₁ h₂ ⟨k,p,hk,hp,unbounded⟩
  refine ⟨fun n hn => hits_two h₁ h₂ hn,k,p,by omega,hp.1.two_le,escape_of_unbounded ?_⟩
  intro B
  obtain ⟨t,_,ht⟩ := unbounded B
  exact ⟨t,ht⟩

end

end OMA.R_oeis_a399797_R2
