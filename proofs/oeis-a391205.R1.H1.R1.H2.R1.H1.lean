import OMAReductions.R_oeis_a391205_R1_H1_R1_H2_R1
import Mathlib

namespace SevenNegative

open OMA.R_oeis_a391205_R1

private def noSeven (z : ℤ) : Prop := z % 10 ≠ 7 ∧ z / 10 % 10 ≠ 7

private instance (z : ℤ) : Decidable (noSeven z) := by unfold noSeven; infer_instance

private def linear (k : ℕ) (t : ℤ) : ℤ :=
  if Even k then -(k : ℤ)*t else (k : ℤ)*t-1

private def quadratic (k : ℕ) (t m : ℤ) : ℤ :=
  if Even k then (k.choose 2 : ℤ)*t^2-m else -(k.choose 2 : ℤ)*t^2+m-1

private def residues : Finset ℕ := {1, 17, 47, 49, 51, 85, 99}

private theorem classify : ∀ u : Fin 100, u.val % 10 ≠ 0 →
    (∀ k : Fin 15, noSeven (linear k.val u.val)) → u.val ∈ residues := by
  decide +kernel

private theorem obstruction : ∀ u : Fin 100, u.val ∈ residues →
    ∃ k : Fin 13, 0 < k.val ∧ 3 ∣ k.val ∧
      ∀ m : Fin 5, 0 < m.val → m.val ≤ k.val / 3 →
        ¬ noSeven (quadratic k.val u.val m.val) := by
  decide +kernel

private theorem truncated (B t : ℤ) (k : ℕ) :
    ∃ A : ℤ, (B*t-1)^k = (-1)^k + B*((-1)^(k+1)*(k:ℤ)*t) +
      B^2*((-1)^k*(k.choose 2 : ℤ)*t^2) + B^3*A := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨A,hA⟩ := ih
    refine ⟨A*(B*t-1)+(-1)^k*(k.choose 2 : ℤ)*t^3, ?_⟩
    rw [pow_succ (B*t-1), hA, Nat.choose_succ_succ k 1, Nat.choose_one_right]
    push_cast
    rw [show k + 1 + 1 = (k + 1) + 1 by rfl]
    simp only [pow_succ (-1 : ℤ)]
    ring

private theorem first_blocks (B t : ℤ) (k : ℕ) :
    ∃ A L : ℤ, L = (if Even k then 1 else B-1) ∧
      (B*t-1)^k = L + B*(linear k t + B*((if Even k then (k.choose 2 : ℤ)*t^2
        else -(k.choose 2 : ℤ)*t^2) + B*A)) := by
  obtain ⟨A,hA⟩ := truncated B t k
  refine ⟨A, _, rfl, ?_⟩
  rw [hA, pow_succ (-1 : ℤ) k, neg_one_pow_eq_ite]
  by_cases he : Even k <;> simp [he, linear] <;> ring

private theorem block {B L C U D : ℤ} (hB : 0 < B) (hL : 0 ≤ L ∧ L < B)
    (hD : 100 ∣ D) :
    (L+B*(C+D*U))/B%100 = C%100 := by
  rw [Int.add_mul_ediv_left _ _ hB.ne', Int.ediv_eq_zero_of_lt hL.1 hL.2, zero_add,
    Int.add_emod, Int.emod_eq_zero_of_dvd (hD.trans (dvd_mul_right D U)), add_zero, Int.emod_emod]

private theorem noSeven_of_mod {a b : ℤ} (h : a % 100 = b % 100)
    (ha : noSeven a) : noSeven b := by
  rcases ha with ⟨ha0,ha1⟩
  exact ⟨by omega, by omega⟩

private theorem read_digits (j v : ℕ) (h : 7 ∉ Nat.digits 10 v) :
    noSeven ((v : ℤ)/(10 : ℤ)^j) := by
  have hcast : (v : ℤ)/(10 : ℤ)^j = ((v / 10^j : ℕ) : ℤ) := by exact_mod_cast rfl
  rw [hcast]
  constructor
  · intro he
    exact h (mem7 j v (by exact_mod_cast he))
  · intro he
    apply h (mem7 (j+1) v _)
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    exact_mod_cast he

private theorem linear_mod (k t : ℕ) :
    linear k t % 100 = linear k (t%100 : ℕ) % 100 := by
  have hm : (t : ℤ) ≡ (t%100 : ℕ) [ZMOD 100] := by
    change (t : ℤ)%100 = ((t%100 : ℕ) : ℤ)%100
    exact_mod_cast (Nat.mod_mod t 100).symm
  by_cases h : Even k
  · simpa [linear,h] using (hm.mul_left (-(k : ℤ))).eq
  · have hh := (hm.mul_left (k : ℤ)).sub (Int.ModEq.refl 1)
    simpa [linear,h] using hh.eq

private theorem quadratic_mod (k t : ℕ) (m : ℤ) :
    quadratic k t m % 100 = quadratic k (t%100 : ℕ) m % 100 := by
  have hm : (t : ℤ) ≡ (t%100 : ℕ) [ZMOD 100] := by
    change (t : ℤ)%100 = ((t%100 : ℕ) : ℤ)%100
    exact_mod_cast (Nat.mod_mod t 100).symm
  by_cases h : Even k
  · have hh := ((hm.pow 2).mul_left (k.choose 2 : ℤ)).sub (Int.ModEq.refl m)
    simpa [quadratic,h] using hh.eq
  · have hh := (((hm.pow 2).mul_left (-(k.choose 2 : ℤ))).add
      (Int.ModEq.refl m)).sub (Int.ModEq.refl 1)
    simpa [quadratic,h] using hh.eq

private theorem second_blocks (B t m : ℤ) (k : ℕ) (hB : 1 < B)
    (hlo : (m-1)*B < (k:ℤ)*t) (hhi : (k:ℤ)*t ≤ m*B) :
    ∃ A L : ℤ, 0 ≤ L ∧ L < B^2 ∧
      (B*t-1)^k = L+B^2*(quadratic k t m+B*A) := by
  obtain ⟨A,L,hL,he⟩ := first_blocks B t k
  by_cases hk : Even k
  · have hx0 : 0 ≤ m*B-(k:ℤ)*t := by omega
    have hxhi : m*B-(k:ℤ)*t ≤ B-1 := by nlinarith
    refine ⟨A, 1+B*(m*B-(k:ℤ)*t), ?_, ?_, ?_⟩
    · have hh := mul_nonneg (by linarith : 0 ≤ B) hx0
      linarith
    · have hh := mul_le_mul_of_nonneg_left hxhi (by linarith : 0 ≤ B)
      nlinarith
    · rw [he,hL]; simp only [linear, quadratic, if_pos hk]; ring
  · have hx0 : 0 ≤ (k:ℤ)*t-1-(m-1)*B := by omega
    have hxhi : (k:ℤ)*t-1-(m-1)*B ≤ B-1 := by nlinarith
    refine ⟨A, B-1+B*((k:ℤ)*t-1-(m-1)*B), ?_, ?_, ?_⟩
    · have hh := mul_nonneg (by linarith : 0 ≤ B) hx0
      linarith
    · have hh := mul_le_mul_of_nonneg_left hxhi (by linarith : 0 ≤ B)
      nlinarith
    · rw [he,hL]; simp only [linear, quadratic, if_neg hk]; ring

theorem bound (t j : ℕ) (hj : 2 ≤ j) (ht : t%10 ≠ 0)
    (miss : ∀ k : ℕ, k ≤ 14 → 7 ∉ Nat.digits 10 ((10^j*t-1)^k)) :
    t%100 ∈ residues ∧ 10^j < 3*t := by
  let B := (10:ℤ)^j
  have hBN : 100 ∣ (10:ℕ)^j := pow_dvd_pow 10 hj
  have hB_eq : B = (((10:ℕ)^j : ℕ) : ℤ) := by simp [B]
  have hBD : (100:ℤ) ∣ B := by rw [hB_eq]; exact_mod_cast hBN
  have hB100 : (100:ℕ) ≤ 10^j := Nat.le_of_dvd (by positivity) hBN
  have hB100' : (100:ℤ) ≤ B := by rw [hB_eq]; exact_mod_cast hB100
  have ht0 : 0 < t := by omega
  have htb : 1 ≤ 10^j*t := Nat.mul_pos (by positivity) ht0
  have hN (k : ℕ) : ((((10^j*t-1)^k : ℕ) : ℤ)) = (B*(t:ℤ)-1)^k := by
    simp [B, Nat.cast_sub htb]
  let u : Fin 100 := ⟨t%100, Nat.mod_lt _ (by decide)⟩
  have hu : u.val ∈ residues := by
    apply classify
    · change t%100%10 ≠ 0
      omega
    · intro k
      obtain ⟨A,L,hL,hpow⟩ := first_blocks B t k.val
      have hL' : 0 ≤ L ∧ L < B := by
        rw [hL]
        split <;> omega
      have hm := block (B := B) (C := linear k.val t)
        (U := (if Even k.val then (k.val.choose 2 : ℤ)*(t:ℤ)^2 else -(k.val.choose 2 : ℤ)*(t:ℤ)^2)+B*A)
        (by omega) hL' hBD
      rw [← hpow, linear_mod] at hm
      have rd := read_digits j _ (miss k.val (by omega))
      change noSeven ((((10^j*t-1)^k.val : ℕ) : ℤ) / B) at rd
      rw [hN] at rd
      exact noSeven_of_mod hm rd
  refine ⟨hu, ?_⟩
  by_contra! hgap
  obtain ⟨k,hk0,hkd,hno⟩ := obstruction u hu
  have hgap' : (3:ℤ)*(t:ℤ) ≤ B := by rw [hB_eq]; exact_mod_cast hgap
  have hkdiv : 3 * (k.val / 3) = k.val := Nat.mul_div_cancel' hkd
  have hkdiv' : (3:ℤ) * ((k.val / 3 : ℕ) : ℤ) = k.val := by exact_mod_cast hkdiv
  have hkt : (k.val:ℤ)*(t:ℤ) ≤ ((k.val / 3 : ℕ) : ℤ)*B := calc
    _ = ((k.val / 3 : ℕ) : ℤ) * (3*t) := by rw [← hkdiv']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hgap' (by positivity)
  let m : ℤ := ((k.val:ℤ)*(t:ℤ)-1)/B+1
  have hm0 : 0 < m := by
    dsimp [m]
    have hpos : 0 < (k.val:ℤ)*(t:ℤ) := by positivity
    have := Int.ediv_nonneg (by omega : 0 ≤ (k.val:ℤ)*(t:ℤ)-1) (by omega : 0 ≤ B)
    omega
  have hmlo : (m-1)*B < (k.val:ℤ)*t := by
    have hrem := Int.emod_nonneg ((k.val:ℤ)*(t:ℤ)-1) (by omega : B ≠ 0)
    have hd := Int.emod_add_ediv_mul ((k.val:ℤ)*(t:ℤ)-1) B
    dsimp [m]
    nlinarith
  have hmhi : (k.val:ℤ)*t ≤ m*B := by
    have hrem := Int.emod_lt_of_pos ((k.val:ℤ)*(t:ℤ)-1) (by omega : 0 < B)
    have hd := Int.emod_add_ediv_mul ((k.val:ℤ)*(t:ℤ)-1) B
    dsimp [m]
    have hh : ((k.val:ℤ)*(t:ℤ)-1)%B + 1 ≤ B := by omega
    nlinarith
  have hmle : m ≤ ((k.val / 3 : ℕ) : ℤ) := by
    by_contra! hh
    have hh' := mul_le_mul_of_nonneg_right (show ((k.val / 3 : ℕ) : ℤ) ≤ m-1 by omega)
      (by omega : 0 ≤ B)
    exact (not_lt_of_ge (hkt.trans hh')) hmlo
  have hk12 : k.val ≤ 12 := by omega
  have hmnat : m.toNat ≤ k.val / 3 := by omega
  have hmnat0 : 0 < m.toNat := by omega
  let uM : Fin 5 := ⟨m.toNat, by omega⟩
  have hm_eq : (uM.val : ℤ) = m := Int.toNat_of_nonneg (by omega)
  have hmiss := hno uM hmnat0 hmnat
  rw [hm_eq] at hmiss
  obtain ⟨A,L,hL0,hLlt,hpow⟩ := second_blocks B t m k.val (by omega) hmlo hmhi
  have hm := block (B := B^2) (C := quadratic k.val t m) (U := A)
    (by positivity) ⟨hL0,hLlt⟩ hBD
  rw [← hpow, quadratic_mod] at hm
  have rd := read_digits (j*2) _ (miss k.val (by omega))
  rw [hN, pow_mul] at rd
  exact hmiss (noSeven_of_mod hm rd)

end SevenNegative

theorem OMA.solution : OMA.R_oeis_a391205_R1_H1_R1_H2_R1.H1 := by
  intro t j hj ht hm
  obtain ⟨hres, hcut⟩ := SevenNegative.bound t j hj ht hm
  exact ⟨hres, by omega⟩
