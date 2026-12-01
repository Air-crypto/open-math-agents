import OMAReductions.R_oeis_a390380_R1
import Mathlib

/-! A minimal exceptional integer above 6563 is either squarefree or the product
of one odd prime square and one of 77 explicitly listed positive kernels.
The finite witness computation and the descent are both checked in Lean. -/
namespace OMA.R_oeis_a390380_R1_H2_R1

open OMA.S_oeis_a390380

private def Represents (n : ℤ) : Prop :=
  ∃ x y z : ℤ, x ^ 2 ≤ n ∧ y ^ 2 ≤ n ∧ z ^ 2 ≤ n ∧ x ^ 2 + y ^ 2 - z ^ 2 = n

theorem of_small_square (d m : ℕ) (hd : 3 ≤ d)
    (hs : d ^ 2 ≤ m) (hlarge : 6563 < d ^ 2 * m) :
    Represents ((d : ℤ) ^ 2 * m) := by
  let r : ℤ := m.sqrt
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hds : (d : ℤ) ≤ r := by dsimp [r]; exact_mod_cast (Nat.le_sqrt'.mpr hs)
  have hr : r ^ 2 ≤ (m : ℤ) := by dsimp [r]; exact_mod_cast Nat.sqrt_le' m
  have hr' : (m : ℤ) < (r + 1) ^ 2 := by dsimp [r]; exact_mod_cast (show m < (m.sqrt + 1)^2 from Nat.lt_succ_sqrt' m)
  have hd' : (3 : ℤ) ≤ d := by exact_mod_cast hd
  have h5 : 5 ≤ r ∨ (4 : ℤ) ≤ d := by
    by_contra! small
    have d3 : (d : ℤ) = 3 := by omega
    have hm25 : (m : ℤ) < 25 := by nlinarith [mul_nonneg (show 0 ≤ 4-r by omega) (show 0 ≤ 6+r by omega)]
    have ht : (6563 : ℤ) < (d : ℤ)^2 * m := by exact_mod_cast hlarge
    rw [d3] at ht
    nlinarith
  let c : ℤ := (r - m + (d : ℤ) ^ 2) % 2
  let b : ℤ := r - c
  let t : ℤ := m - b ^ 2
  have hc : c = 0 ∨ c = 1 := Int.emod_two_eq_zero_or_one _
  have hb : 0 ≤ b ∧ b ≤ r := by dsimp [b]; omega
  have ht : 0 ≤ t ∧ t ≤ 4*r := by
    rcases hc with hc | hc <;> dsimp [t,b] <;> rw [hc] <;> constructor <;> nlinarith
  have hp : (t - (d : ℤ)^2) % 2 = 0 := by
    have hbp : b % 2 = ((m : ℤ) - (d : ℤ)^2) % 2 := by dsimp [b,c]; omega
    have hsquare : b ^ 2 % 2 = b % 2 := by
      rw [pow_two, Int.mul_emod]
      rcases Int.emod_two_eq_zero_or_one b with v | v <;> rw [v] <;> decide
    dsimp [t]
    omega
  obtain ⟨z,hz⟩ := Int.dvd_of_emod_eq_zero hp
  let y := z + (d : ℤ) ^ 2
  have hy : 2*y = t + (d : ℤ)^2 := by dsimp [y]; omega
  have hbnd : (d : ℤ)^2 + 4*r ≤ 2*(d : ℤ)*r := by
    by_cases h : (d : ℤ) = 3
    · have hr5 : 5 ≤ r := by omega
      rw [h]
      nlinarith
    · have h4 : 4 ≤ (d : ℤ) := by omega
      nlinarith [mul_nonneg (sub_nonneg.mpr hds) (show 0 ≤ (d : ℤ) by omega),
        mul_nonneg (sub_nonneg.mpr h4) hr0]
  have hprod : (d : ℤ)^2 * r^2 ≤ (d : ℤ)^2*m :=
    mul_le_mul_of_nonneg_left hr (sq_nonneg _)
  have hy0 : 0 ≤ y := by nlinarith [sq_nonneg (d : ℤ)]
  have hyd : y ≤ (d : ℤ)*r := by nlinarith
  have hysq : y^2 ≤ (d : ℤ)^2*m := by
    nlinarith [mul_self_le_mul_self hy0 hyd]
  refine ⟨d*b, y, z, ?_, hysq, ?_, ?_⟩
  · have hb2 : b^2 ≤ r^2 := by nlinarith [mul_self_le_mul_self hb.1 hb.2]
    nlinarith [mul_le_mul_of_nonneg_left hb2 (sq_nonneg (d : ℤ))]
  · have hz1 : 0 ≤ y-z := by dsimp [y]; nlinarith [sq_nonneg (d : ℤ)]
    have hz2 : 0 ≤ y+z := by dsimp [y]; omega
    nlinarith [mul_nonneg hz1 hz2]
  · dsimp [y]
    have hdesc : (d : ℤ)^2 * (t - (d : ℤ)^2) = (d : ℤ)^2 * (2*z) := by rw [hz]
    dsimp [t] at hdesc
    nlinarith

/-- The 77 nonnegative exceptions listed through 6563 in A390380. -/
private def smallKernels : List ℕ := [
  3, 6, 11, 15, 22, 27, 35, 38, 42, 55, 59, 66, 78, 83, 87, 95, 110, 118,
  123, 131, 143, 150, 187, 210, 222, 227, 255, 262, 266, 278, 299, 303, 323,
  326, 395, 402, 447, 483, 502, 551, 563, 590, 618, 635, 678, 735, 755, 838,
  843, 867, 902, 930, 942, 1003, 1007, 1034, 1091, 1162, 1190, 1295, 1326,
  1482, 1523, 1770, 1790, 2067, 2103, 2407, 2483, 2598, 2782, 3422, 3495,
  4686, 5447, 5727, 6563]

private def unionBelow (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => unionBelow f k ||| f k

private theorem union_witness {f : ℕ → ℕ} {n k : ℕ}
    (h : (unionBelow f k).testBit n = true) : ∃ i < k, (f i).testBit n = true := by
  induction k with
  | zero => simp [unionBelow] at h
  | succ k ih =>
    simp only [unionBelow, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨i,hi,hm⟩ := ih h
      exact ⟨i, by omega, hm⟩
    · exact ⟨k, by omega, h⟩

private def differences (y : ℕ) : ℕ :=
  unionBelow (fun z => 2 ^ (y^2-z^2)) (y+1)

private def representedMask : ℕ :=
  unionBelow (fun x => unionBelow differences (x+1) <<< x^2) 82

private def listMask : List ℕ → ℕ
  | [] => 0
  | h :: t => 2^h ||| listMask t

private theorem listMask_sound {l : List ℕ} {n : ℕ}
    (h : (listMask l).testBit n = true) : n ∈ l := by
  induction l with
  | nil => simp [listMask] at h
  | cons a t ih =>
    simp only [listMask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq] at h
    rcases h with rfl | h
    · simp
    · exact List.mem_cons_of_mem a (ih h)

private theorem representedMask_sound {n : ℕ} (h : representedMask.testBit n = true) :
    Represents n := by
  obtain ⟨x,_,hx⟩ := union_witness (show (unionBelow _ 82).testBit n = true from h)
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hx
  obtain ⟨y,hy,hd⟩ := union_witness hx.2
  obtain ⟨z,hz,hw⟩ := union_witness (show (unionBelow _ (y+1)).testBit _ = true from hd)
  simp only [Nat.testBit_two_pow, decide_eq_true_eq] at hw
  have hzy : z^2 ≤ y^2 := Nat.pow_le_pow_left (by omega) _
  have hyx : y^2 ≤ x^2 := Nat.pow_le_pow_left (by omega) _
  have heq : x^2+y^2 = n+z^2 := by omega
  have hn : x^2 ≤ n := hx.1
  refine ⟨x,y,z,?_,?_,?_,?_⟩
  · exact_mod_cast hn
  · exact_mod_cast hyx.trans hn
  · exact_mod_cast hzy.trans (hyx.trans hn)
  · have heq' : (x : ℤ)^2+(y : ℤ)^2 = (n : ℤ)+(z : ℤ)^2 := by exact_mod_cast heq
    omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem coverage :
    (2^6564-1) &&& (representedMask ||| listMask smallKernels) = 2^6564-1 := by
  decide +kernel

theorem small_classification {n : ℕ} (hn : n ≤ 6563) :
    Represents n ∨ n ∈ smallKernels := by
  have ht := congrArg (fun m : ℕ => m.testBit n) coverage
  have hlt : n < 6564 := by omega
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one,
    Nat.testBit_or, hlt, decide_true, Bool.true_and, Bool.or_eq_true] at ht
  exact ht.imp representedMask_sound listMask_sound

private theorem of_four (m : ℕ) (hm : 6563 < 4*m) : Represents (4*(m : ℤ)) := by
  let r : ℤ := m.sqrt
  have hr : r^2 ≤ (m : ℤ) := by dsimp [r]; exact_mod_cast Nat.sqrt_le' m
  have hr' : (m : ℤ) < (r+1)^2 := by
    dsimp [r]
    exact_mod_cast (show m < (m.sqrt+1)^2 from Nat.lt_succ_sqrt' m)
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hm' : (6563 : ℤ) < 4*m := by exact_mod_cast hm
  let t : ℤ := m-r^2
  have ht : 0 ≤ t ∧ t ≤ 2*r := by dsimp [t]; constructor <;> nlinarith
  have he : (m : ℤ) = r^2+t := by dsimp [t]; ring
  have hy : (t+1)^2 ≤ 4*m := by
    by_cases h : t = 2*r
    · rw [h] at he ⊢
      have : 1 ≤ r := by
        by_contra! h
        have : r = 0 := by omega
        rw [this] at he
        nlinarith
      nlinarith
    · have hlt : t+1 ≤ 2*r := by omega
      nlinarith [mul_self_le_mul_self (show 0 ≤ t+1 by omega) hlt]
  refine ⟨2*r,t+1,t-1,?_,hy,?_,?_⟩ <;> nlinarith

private theorem lift_square {m : ℕ} (p : ℕ) (h : Represents m) :
    Represents ((p : ℤ)^2*m) := by
  obtain ⟨x,y,z,hx,hy,hz,he⟩ := h
  refine ⟨p*x,p*y,p*z,?_,?_,?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hx (sq_nonneg (p : ℤ))]
  · nlinarith [mul_le_mul_of_nonneg_left hy (sq_nonneg (p : ℤ))]
  · nlinarith [mul_le_mul_of_nonneg_left hz (sq_nonneg (p : ℤ))]
  · rw [← he]
    ring

private theorem descend (h₁ : ∀ n : ℕ, 6563 < n → Squarefree n → Represents n)
    (h₂ : ∀ m ∈ smallKernels, ∀ p : ℕ, p.Prime → 3 ≤ p → m < p^2 →
      6563 < p^2*m → Represents ((p : ℤ)^2*m)) (n : ℕ) :
    6563 < n → Represents n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hf : Squarefree n
    · exact h₁ n hn hf
    rw [Nat.squarefree_iff_prime_squarefree] at hf
    push Not at hf
    obtain ⟨p,hp,m,hm⟩ := hf
    have he : n = p^2*m := by simpa [pow_two] using hm
    have hmpos : 0 < m := by
      by_contra! hz
      simp [show m=0 by omega] at he
      omega
    have hp2 := hp.two_le
    have hsm : m < n := by
      rw [he]
      have hs : 1 < p^2 := by nlinarith [Nat.mul_self_le_mul_self hp2]
      simpa using Nat.mul_lt_mul_of_pos_right hs hmpos
    have hlarge : 6563 < p^2*m := he ▸ hn
    rw [he, Nat.cast_mul, Nat.cast_pow]
    by_cases hbig : 6563 < m
    · exact lift_square p (ih m hsm hbig)
    rcases small_classification (by omega : m ≤ 6563) with h | h
    · exact lift_square p h
    by_cases ht : p = 2
    · subst p
      exact of_four m (by norm_num at hlarge; exact hlarge)
    by_cases hsq : p^2 ≤ m
    · exact of_small_square p m (by omega) hsq hlarge
    exact h₂ m h p hp (by omega) (by omega) hlarge

/-- Every squarefree integer above the proposed maximum has a bounded representation. -/
def H1 : Prop := ∀ n : ℕ, 6563 < n → Squarefree n →
  ∃ x y z : ℤ, x^2 ≤ (n : ℤ) ∧ y^2 ≤ (n : ℤ) ∧ z^2 ≤ (n : ℤ) ∧ x^2+y^2-z^2 = (n : ℤ)

/-- For the 77 listed small kernels only, test a single odd prime square
larger than the kernel. All smaller squares and higher cofactors are eliminated. -/
def H2 : Prop := ∀ m ∈ ([
  3, 6, 11, 15, 22, 27, 35, 38, 42, 55, 59, 66, 78, 83, 87, 95, 110, 118,
  123, 131, 143, 150, 187, 210, 222, 227, 255, 262, 266, 278, 299, 303, 323,
  326, 395, 402, 447, 483, 502, 551, 563, 590, 618, 635, 678, 735, 755, 838,
  843, 867, 902, 930, 942, 1003, 1007, 1034, 1091, 1162, 1190, 1295, 1326,
  1482, 1523, 1770, 1790, 2067, 2103, 2407, 2483, 2598, 2782, 3422, 3495,
  4686, 5447, 5727, 6563] : List ℕ), ∀ p : ℕ, p.Prime → 3 ≤ p → m < p^2 →
  6563 < p^2*m → 
  let k := (p : ℤ)^2*m
  ∃ x y z : ℤ, x^2 ≤ k ∧ y^2 ≤ k ∧ z^2 ≤ k ∧ x^2+y^2-z^2 = k

theorem main : H1 → H2 → OMA.R_oeis_a390380_R1.H2 := by
  intro h₁ h₂ k hk
  by_contra! h
  have hk0 : 0 ≤ k := by omega
  have hn : 6563 < k.toNat := by omega
  have rep := descend h₁ h₂ k.toNat hn
  rw [Int.toNat_of_nonneg hk0] at rep
  exact hk rep

theorem necessity (h : OMA.R_oeis_a390380_R1.H2) : H1 ∧ H2 := by
  have rep (n : ℕ) (hn : 6563 < n) : Represents n := by
    classical
    by_contra! hno
    have he : (n : ℤ) ∈ exceptions := hno
    have := h _ he
    omega
  refine ⟨fun n hn _ => rep n hn, ?_⟩
  intro m _ p _ _ _ hn
  exact_mod_cast rep (p^2*m) hn

end OMA.R_oeis_a390380_R1_H2_R1
