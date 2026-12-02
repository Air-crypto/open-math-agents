import OMAStatements.S_oeis_a353063
import Mathlib

namespace A353063Proof
open OMA.S_oeis_a353063

def sign (x : ℕ) : ℤ := if x % 2 = 0 then -1 else 1

private theorem step_period (x z : ℕ) :
    step (x+2*z) = step x + (if x%2=0 then z else 3*z) := by
  have hp : (x+2*z)%2=x%2 := by omega
  simp only [step, hp]
  split <;> omega

theorem affine (m : ℕ) {k : ℕ} (hk : 0 < k) (hle : k ≤ 2^m) :
    ∃ s : ℕ, s%2=1 ∧ (step^[m]) k ≤ s ∧
      (k<2^m → (step^[m]) k < s) ∧
      ∀ t : ℕ, (step^[m]) (k+t*2^m) = (step^[m]) k+t*s := by
  induction m generalizing k with
  | zero =>
    exact ⟨1, rfl, by simpa using hle, by simp at hk hle ⊢, by simp⟩
  | succ m ih =>
    let L := 2^m
    have hL : 0 < L := by dsimp [L]; positivity
    have he : 2^(m+1) = 2*L := by simp [L, pow_succ, Nat.mul_comm]
    rw [he] at hle
    let r := if k ≤ L then k else k-L
    let e := if k ≤ L then (0:ℕ) else 1
    have hrep : k = r+e*L := by
      by_cases h : k ≤ L <;> simp [r,e,h] <;> omega
    have hr : 0 < r := by by_cases h : k ≤ L <;> simp [r,h] <;> omega
    have hr' : r ≤ L := by by_cases h : k ≤ L <;> simp [r,h] <;> omega
    obtain ⟨s, hsodd, hb, hbstrict, hshift⟩ := ih hr hr'
    let b := (step^[m]) r
    let c := b+e*s
    have hc : (step^[m]) k = c := by
      calc
        _ = (step^[m]) (r+e*L) := congrArg _ hrep
        _ = c := hshift e
    have hct : c ≤ 2*s := by
      by_cases h : k ≤ L <;> simp [c,e,h] <;> change b ≤ s at hb <;> omega
    have hcs (h : k < 2*L) : c < 2*s := by
      by_cases hl : k ≤ L
      · simp [c,e,hl]
        change b ≤ s at hb
        omega
      · have htt : r < L := by simp [r,hl]; omega
        have hb' := hbstrict htt
        change b < s at hb'
        simp [c,e,hl]
        omega
    let d := if c%2=0 then s else 3*s
    refine ⟨d, ?_, ?_, ?_, ?_⟩
    · dsimp [d]; split <;> omega
    · rw [Function.iterate_succ_apply', hc]
      simp only [step,d]
      split <;> omega
    · rw [he, Function.iterate_succ_apply', hc]
      intro h
      have hh := hcs h
      simp only [step,d]
      split <;> omega
    · intro t
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hc, he]
      have hh : k + t*(2*L) = r+(e+2*t)*L := by
        calc
          _ = (r+e*L)+t*(2*L) := congrArg (fun k => k+t*(2*L)) hrep
          _ = _ := by ring
      rw [hh]
      have hi := hshift (e+2*t)
      change (step^[m]) (r+(e+2*t)*L) = b+(e+2*t)*s at hi
      rw [hi, show b+(e+2*t)*s=c+2*(t*s) by dsimp [c]; ring, step_period]
      unfold d
      split <;> ring

private theorem delta_step (x : ℕ) :
    4 * ((step x : ℤ) - x) = 1 + sign x * (2*x+1 : ℤ) := by
  unfold step sign
  split <;> push_cast <;> omega

private theorem sign_shift (b s t : ℕ) (hs : s%2=1) :
    sign (b+t*s) = (-1:ℤ)^t * sign b := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, pow_succ, mul_right_comm, ← ih]
    have hh : (b+t*s+s)%2 = ((b+t*s)%2+1)%2 := by
      rw [Nat.add_mod, hs]
    unfold sign
    rw [hh]
    by_cases he : (b+t*s)%2 = 0
    · simp [he]
    · have ho : (b+t*s)%2 = 1 := by omega
      simp [ho]

private theorem coeff_unique {m k : ℕ} {A B A' B' : ℤ}
    (h : ResidueCoefficients m k A B) (h' : ResidueCoefficients m k A' B') :
    A=A' ∧ B=B' := by
  have h0 := (h 0).symm.trans (h' 0)
  have h1 := (h 1).symm.trans (h' 1)
  norm_num at h0 h1
  omega

theorem coefficients (m k : ℕ) (hk : 0<k) (hle : k≤2^m) :
    ∃! AB : ℤ × ℤ, ResidueCoefficients m k AB.1 AB.2 := by
  obtain ⟨s, hs, _, _, hshift⟩ := affine m hk hle
  let b := (step^[m]) k
  refine ⟨(sign b*(2*b+1-2*s : ℤ), sign b*s), ?_, ?_⟩
  · intro t
    have ht : (step^[m]) (k+t*2^m)=b+t*s := hshift t
    dsimp only [delta]
    rw [Function.iterate_succ_apply', ht, delta_step, sign_shift _ _ _ hs]
    push_cast
    ring
  · intro AB hab
    have hcanon : ResidueCoefficients m k (sign b*(2*b+1-2*s : ℤ)) (sign b*s) := by
      intro t
      have ht : (step^[m]) (k+t*2^m)=b+t*s := hshift t
      dsimp only [delta]
      rw [Function.iterate_succ_apply', ht, delta_step, sign_shift _ _ _ hs]
      push_cast
      ring
    exact Prod.ext (coeff_unique hab hcanon).1 (coeff_unique hab hcanon).2

theorem recover (m k : ℕ) (hk : 0<k) (hlt : k<2^m) {A B : ℤ}
    (hab : ResidueCoefficients m k A B) :
    |B| - (|A|+1)/2 = ((step^[m]) k : ℤ) := by
  obtain ⟨s, hs, _, hstrict, hshift⟩ := affine m hk hlt.le
  let b := (step^[m]) k
  have hbs : b < s := hstrict hlt
  have hn : (2*b+1-2*s : ℤ) < 0 := by omega
  have hcanon : ResidueCoefficients m k (sign b*(2*b+1-2*s : ℤ)) (sign b*s) := by
    intro t
    have ht : (step^[m]) (k+t*2^m)=b+t*s := hshift t
    dsimp only [delta]
    rw [Function.iterate_succ_apply', ht, delta_step, sign_shift _ _ _ hs]
    push_cast
    ring
  obtain ⟨rfl,rfl⟩ := coeff_unique hab hcanon
  have hs1 : |sign b| = 1 := by unfold sign; split <;> decide
  have hcast : (0:ℤ) ≤ (s:ℤ) := by positivity
  rw [abs_mul, abs_mul, hs1, one_mul, one_mul, abs_of_neg hn, abs_of_nonneg hcast]
  change (s:ℤ) - (-(2*b+1-2*s)+1)/2 = b
  omega


private theorem multiple_power (m j : ℕ) : (step^[m]) (j*2^m) = j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    have hh : step (j*2^(m+1)) = j*2^m := by
      rw [pow_succ, ← mul_assoc]
      simp [step]
    rw [hh, ih]

theorem endpoint_coefficients (m : ℕ) : ResidueCoefficients m (2^m) 1 1 := by
  intro t
  have ha : (step^[m]) (2^m+t*2^m) = 1+t := by
    rw [show 2^m+t*2^m=(1+t)*2^m by ring, multiple_power]
  dsimp only [delta]
  rw [Function.iterate_succ_apply', ha, delta_step]
  have he := sign_shift 1 1 t (by decide)
  simp only [mul_one] at he
  rw [he]
  have hs : sign 1 = 1 := rfl
  rw [hs]
  push_cast
  ring

private theorem step_pos {k : ℕ} (hk : 0 < k) : 0 < step k := by
  unfold step
  split <;> omega

private theorem iterate_pos {k : ℕ} (hk : 0 < k) (m : ℕ) : 0 < (step^[m]) k := by
  induction m with
  | zero => exact hk
  | succ m ih => rw [Function.iterate_succ_apply']; exact step_pos ih

theorem threshold_iff : Threshold ↔ ReachesOne := by
  constructor
  · intro h k hk
    obtain ⟨m,hm,A,B,hcoeff,hbound⟩ := h k hk
    rw [recover m k hk hm hcoeff] at hbound
    have hp := iterate_pos hk m
    have hor : (step^[m]) k = 1 ∨ (step^[m]) k = 2 := by omega
    rcases hor with h1 | h2
    · exact ⟨m,h1⟩
    · exact ⟨m+1,by rw [Function.iterate_succ_apply',h2]; decide⟩
  · intro h k hk
    obtain ⟨m,hm⟩ := h k hk
    let r := 2*k+m
    have hr : k < 2^r := lt_of_lt_of_le k.lt_two_pow_self
      (Nat.pow_le_pow_right (by decide) (by dsimp [r]; omega))
    obtain ⟨AB,hAB,_⟩ := coefficients r k hk hr.le
    have hp (j : ℕ) : (step^[2*j]) 1 = 1 := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Nat.mul_succ, Function.iterate_add_apply, (show (step^[2]) 1 = 1 by decide), ih]
    refine ⟨r,hr,AB.1,AB.2,hAB,?_⟩
    rw [recover r k hk hr hAB]
    change ((step^[2*k+m]) k : ℤ) ≤ 2
    rw [Function.iterate_add_apply, hm, hp]
    decide

end A353063Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a353063.main := by
  exact ⟨A353063Proof.coefficients, fun m k hk hlt _ _ hab =>
    A353063Proof.recover m k hk hlt hab, A353063Proof.endpoint_coefficients,
    A353063Proof.threshold_iff⟩
