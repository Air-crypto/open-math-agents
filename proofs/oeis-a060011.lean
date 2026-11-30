import OMAStatements.S_oeis_a060011
import Mathlib

/-!
The residual of the squared truncated Catalan generating polynomial has
only nonnegative coefficients, beginning strictly at the first omitted
degree. This bounds the decimal tail from one side and gives the digit
even when the residue modulo nine is zero. For the Catalan trisection,
work directly modulo nine by expanding (1+X)^3 and observing that the
cross term squares to zero.
-/

open Polynomial Finset

namespace BalaDigits

open OMA.S_oeis_a060011

private theorem pow_add_sq_zero {R : Type*} [CommRing R] (a b : R) (hb : b^2=0)
    (n : ℕ) : (a+b)^(n+1) = a^(n+1) + (n+1 : ℕ) * a^n * b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (a+b), ih, Nat.cast_add, Nat.cast_one]
    push_cast
    simp only [pow_succ]
    linear_combination ((n:ℕ) : R) * a^n * hb + a^n * hb

private theorem choose_tripled (n k : ℕ) :
    (( (3*n).choose (3*k):ℕ):ZMod 9) = n.choose k := by
  let A : (ZMod 9)[X] := 1+X^3
  let B : (ZMod 9)[X] := C 3 * (X+X^2)
  have hB : B^2 = 0 := by
    unfold B
    rw [mul_pow, ← map_pow, show (3:ZMod 9)^2=0 by decide, map_zero, zero_mul]
  have hAB : (1+X : (ZMod 9)[X])^3 = A+B := by
    unfold A B
    rw [show C (3:ZMod 9) = (3:(ZMod 9)[X]) by exact map_ofNat C 3]
    ring
  have ha (m j : ℕ) : (A^m).coeff j = if 3 ∣ j then (m.choose (j/3):ZMod 9) else 0 := by
    have he : A^m = expand (ZMod 9) 3 ((1+X)^m) := by
      simp [A]
    rw [he,coeff_expand (by decide : 0 < 3),coeff_one_add_X_pow]
  rw [← coeff_one_add_X_pow, pow_mul, hAB]
  rcases n with _ | n
  · rw [pow_zero]
    simpa using (ha 0 (3*k))
  rw [pow_add_sq_zero A B hB, coeff_add, ha]
  have H : ((↑(n+1) : (ZMod 9)[X]) * A^n * B).coeff (3*k) = 0 := by
    unfold B
    rw [show (↑(n+1) : (ZMod 9)[X]) = C (((n+1 : ℕ) : ZMod 9)) by simp]
    rw [mul_assoc, coeff_C_mul, ← mul_assoc, mul_comm (A^n) (C 3),
      mul_assoc, coeff_C_mul, mul_add, coeff_add]
    by_cases hk : k = 0
    · subst k; simp
    · have hX : (A^n*X).coeff (3*k) = (A^n).coeff (3*k-1) := by
        simpa only [pow_one, if_pos (show 1 ≤ 3*k by omega)] using
          (coeff_mul_X_pow' (A^n) 1 (3*k))
      rw [hX, coeff_mul_X_pow', if_pos (by omega : 2 ≤ 3*k)]
      rw [ha, ha, if_neg (by omega : ¬ 3 ∣ 3*k-1), if_neg (by omega : ¬ 3 ∣ 3*k-2)]
      simp
  rw [H,add_zero,if_pos (dvd_mul_right _ _),Nat.mul_div_cancel_left _ (by decide)]

private theorem seven_pow (k : ℕ) : (7:ZMod 9)^k = 1-3*(k:ZMod 9) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,ih,Nat.cast_succ]
    have e₁ : (18:ZMod 9)=0 := by decide
    have e₂ : (9:ZMod 9)=0 := by decide
    linear_combination -(k : ZMod 9) * e₁ + e₂

private theorem catalan_mod9 (k : ℕ) :
    (catalan (3*k):ZMod 9) = ((2*k).choose k : ZMod 9)*7^k := by
  have h := Nat.div_mul_cancel (Nat.succ_dvd_centralBinom (3*k))
  rw [← catalan_eq_centralBinom_div] at h
  have he : (catalan (3*k):ZMod 9)*(3*k+1) = ((2*k).choose k:ZMod 9) := by
    have h0 : (catalan (3*k):ZMod 9)*((3*k+1:ℕ):ZMod 9) =
        ((Nat.centralBinom (3*k):ℕ):ZMod 9) := by simpa using congrArg (fun z : ℕ => (z : ZMod 9)) h
    rw [Nat.centralBinom,show 2*(3*k)=3*(2*k) by omega,choose_tripled] at h0
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using h0
  have h_inv : ((3:ZMod 9)*(k:ZMod 9)+1)*7^k = 1 := by
    rw [seven_pow]
    have e : (9:ZMod 9)=0 := by decide
    linear_combination -((k:ZMod 9)^2) * e
  calc
    _ = (catalan (3*k):ZMod 9)*(((3:ZMod 9)*(k:ZMod 9)+1)*7^k) := by rw [h_inv,mul_one]
    _ = _ := by rw [← mul_assoc,he]



private theorem central_telescopes (k : ℕ) :
    (k+1).centralBinom + 2*catalan k = 4*k.centralBinom := by
  have h₁ := Nat.succ_mul_centralBinom_succ k
  have h₂ := Nat.div_mul_cancel (Nat.succ_dvd_centralBinom k)
  rw [← catalan_eq_centralBinom_div] at h₂
  apply Nat.eq_of_mul_eq_mul_left (show 0 < k+1 by omega)
  nlinarith

private theorem prefix_mod (k : ℕ) :
    (1 : ZMod 9) - (∑ j ∈ range k, 2*(catalan j:ZMod 9)*25^(j+1)) =
      (k.centralBinom : ZMod 9)*7^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ← sub_sub, ih, show (25:ZMod 9)=7 by decide]
    have h := congrArg (fun x : ℕ => (x:ZMod 9)) (central_telescopes k)
    push_cast at h
    have he : (4:ZMod 9)*7^(k+1)=7^k := by
      rw [pow_succ,show (4:ZMod 9)*(7^k*7)=7^k*(4*7) by ring,
        show (4:ZMod 9)*7=1 by decide, mul_one]
    rw [← he]
    linear_combination -(7^(k+1):ZMod 9)*h

private theorem catalan_positive (n : ℕ) : 0 < catalan n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [catalan_succ']
    have he : (0,n) ∈ antidiagonal n := mem_antidiagonal.mpr (by simp)
    exact (by simpa using ih : 0 < catalan (0,n).1 * catalan (0,n).2).trans_le
      (single_le_sum (f:=fun i : ℕ×ℕ => catalan i.1*catalan i.2)
        (fun _ _ => Nat.zero_le _) he)

private noncomputable def truncPoly (k : ℕ) : ℝ[X] :=
  ∑ j ∈ range k, C (catalan j : ℝ) * X^(j+1)

private theorem partial_coeff_zero (k : ℕ) : (truncPoly k).coeff 0 = 0 := by
  simp [truncPoly]

private theorem partial_coeff_succ (k j : ℕ) :
    (truncPoly k).coeff (j+1) = if j < k then (catalan j : ℝ) else 0 := by
  unfold truncPoly
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, Nat.succ_inj]
  by_cases hj : j < k
  · rw [if_pos hj, sum_eq_single_of_mem j (mem_range.mpr hj)]
    · simp
    · intro i hi hne
      simp [Ne.symm hne]
  · rw [if_neg hj]
    exact sum_eq_zero fun i hi => by have := mem_range.mp hi; simp [show j ≠ i by omega]

private theorem partial_coeff_nonneg (k j : ℕ) : 0 ≤ (truncPoly k).coeff j := by
  cases j with
  | zero => simp [partial_coeff_zero]
  | succ j => rw [partial_coeff_succ]; split <;> positivity

private theorem partial_square_coeff (k j : ℕ) (h : j+2 ≤ k) :
    ((truncPoly k)^2).coeff (j+2) = catalan (j+1) := by
  rw [pow_two, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun x y => (truncPoly k).coeff x * (truncPoly k).coeff y), sum_range_succ]
  simp only [partial_coeff_zero,mul_zero,add_zero,Nat.sub_self]
  rw [sum_range_succ']
  simp only [partial_coeff_zero,zero_mul,add_zero,Nat.sub_zero]
  rw [catalan_succ,sum_range]
  push_cast
  apply sum_congr rfl
  intro i hi
  have hi' := i.isLt
  rw [show j+1-(i:ℕ)=(j-(i:ℕ))+1 by omega,partial_coeff_succ,partial_coeff_succ,
      if_pos (by omega),if_pos (by omega)]

private noncomputable def err (k : ℕ) : ℝ[X] :=
  (truncPoly k)^2 + X - truncPoly k

private theorem err_coeff_of_le {k j : ℕ} (h : j ≤ k) : (err k).coeff j = 0 := by
  unfold err
  rw [coeff_sub, coeff_add]
  rcases j with _|_|j
  · simp [pow_two, coeff_mul, partial_coeff_zero]
  · rw [pow_two, coeff_mul]
    rw [Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y => (truncPoly k).coeff x * (truncPoly k).coeff y)]
    simp [sum_range_succ, partial_coeff_zero,partial_coeff_succ, show 0<k by omega]
  · rw [partial_square_coeff _ _ h, coeff_X, if_neg (by omega), partial_coeff_succ,
      if_pos (by omega), add_zero, sub_self]

private theorem err_nonneg_coeff (k j : ℕ) : 0 ≤ (err k).coeff j := by
  by_cases h : j ≤ k
  · rw [err_coeff_of_le h]
  · rw [err,coeff_sub,coeff_add]
    have hp : (truncPoly k).coeff j = 0 := by
      obtain rfl|j := j
      · exact partial_coeff_zero k
      · rw [partial_coeff_succ,if_neg (by omega)]
    rw [hp,sub_zero]
    apply add_nonneg
    · rw [pow_two,coeff_mul]
      exact sum_nonneg fun t _ => mul_nonneg (partial_coeff_nonneg k _) (partial_coeff_nonneg k _)
    · simp [coeff_X]
      split <;> positivity

private theorem err_positive_coeff (k : ℕ) : 0 < (err k).coeff (k+1) := by
  by_cases hk : k = 0
  · subst k; simp [err,truncPoly]
  unfold err
  rw [coeff_sub,coeff_add,partial_coeff_succ,if_neg (lt_irrefl _),sub_zero,coeff_X,
    if_neg (by omega),add_zero,pow_two,coeff_mul]
  have hpos : 0 < (truncPoly k).coeff 1 * (truncPoly k).coeff k := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [partial_coeff_succ _ 0,partial_coeff_succ,if_pos (by omega),if_pos (by omega)]
    exact mul_pos (by simp) (by exact_mod_cast catalan_positive j)
  exact hpos.trans_le (single_le_sum
    (f:=fun t : ℕ×ℕ => (truncPoly k).coeff t.1 * (truncPoly k).coeff t.2)
    (fun t _ => mul_nonneg (partial_coeff_nonneg k _) (partial_coeff_nonneg k _))
    (mem_antidiagonal.mpr (by omega : (1,k).1+(1,k).2=k+1)))

private theorem err_eval_bounds (k : ℕ) {t : ℝ} (h₀ : 0 < t) (h₁ : t ≤ 1) :
    0 < (err k).eval t ∧
      (err k).eval t ≤ (∑ j ∈ (err k).support, (err k).coeff j) * t^(k+1) := by
  rw [eval_eq_sum,Polynomial.sum_def]
  constructor
  · apply sum_pos' (fun j _ => mul_nonneg (err_nonneg_coeff k j) (pow_nonneg h₀.le j))
    exact ⟨k+1, mem_support_iff.mpr (err_positive_coeff k).ne',
      mul_pos (err_positive_coeff k) (pow_pos h₀ _)⟩
  · rw [sum_mul]
    apply sum_le_sum
    intro j hj
    have hle : k+1 ≤ j := by
      by_contra! hh
      exact (mem_support_iff.mp hj) (err_coeff_of_le (by omega))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h₀.le h₁ hle)
      (err_nonneg_coeff k j)



private theorem trunc_eval (k : ℕ) (t : ℝ) :
    (truncPoly k).eval t = ∑ j ∈ range k, (catalan j : ℝ)*t^(j+1) := by
  simp [truncPoly, eval_finsetSum]

private theorem trunc_eval_bound (k : ℕ) {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    (truncPoly k).eval t ≤ (∑ j ∈ range k, (catalan j : ℝ))*t := by
  rw [trunc_eval,sum_mul]
  apply sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [pow_one] using pow_le_pow_of_le_one h₀ h₁ (show 1 ≤ i+1 by omega)

private noncomputable def approx (k : ℕ) (t : ℝ) : ℝ :=
  1 - 2*(truncPoly k).eval t

private theorem approx_bounds (k : ℕ) {t : ℝ} (h₀ : 0 < t) (h₁ : t ≤ 1/4)
    (hsmall : (∑ j ∈ range k, (catalan j : ℝ))*t ≤ 1/4) :
    0 < approx k t - Real.sqrt (1-4*t) ∧
      approx k t - Real.sqrt (1-4*t) ≤
        8*(∑ j ∈ (err k).support, (err k).coeff j)*t^(k+1) := by
  have hp : 1/2 ≤ approx k t := by
    unfold approx
    linarith [trunc_eval_bound k h₀.le (by linarith : t ≤ 1)]
  have hs := Real.sq_sqrt (show 0 ≤ 1-4*t by linarith)
  have he : (approx k t - Real.sqrt (1-4*t))*(approx k t + Real.sqrt (1-4*t)) =
      4*(err k).eval t := by
    rw [show (approx k t - Real.sqrt (1-4*t))*(approx k t + Real.sqrt (1-4*t)) =
      (approx k t)^2 - (Real.sqrt (1-4*t))^2 by ring, hs]
    simp [approx, err,eval_X,eval_pow]
    ring
  obtain ⟨he₀,he₁⟩ := err_eval_bounds k h₀ (by linarith)
  have hps : 1/2 ≤ approx k t + Real.sqrt (1-4*t) := by
    linarith [Real.sqrt_nonneg (1-4*t)]
  have hdiff : 0 < approx k t - Real.sqrt (1-4*t) := by
    have hmul : 0 < (approx k t - Real.sqrt (1-4*t)) *
      (approx k t + Real.sqrt (1-4*t)) := by rw [he]; positivity
    exact pos_of_mul_pos_left hmul (by linarith)
  have hm := mul_le_mul_of_nonneg_left hps hdiff.le
  rw [he] at hm
  exact ⟨hdiff, by linarith⟩

private theorem digitalRoot_eq_of_mod {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : (a:ZMod 9) = (b:ZMod 9)) : digitalRoot a = digitalRoot b := by
  have he := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
  rw [digitalRoot,if_neg ha.ne',digitalRoot,if_neg hb.ne']
  omega

private theorem digit_of_window {W : ℕ} {v : ℝ} (hW : 0 < W) (h10 : 10 ∣ W)
    (hl : (W:ℝ)/9-1/9 < v) (hu : v < (W:ℝ)/9) :
    ⌊v⌋₊ % 10 = digitalRoot W := by
  let q := (W-1)/9
  let r := (W-1)%9
  have hr : r < 9 := Nat.mod_lt (W-1) (by decide : 0 < 9)
  have hqr : 9*q+r+1=W := by dsimp [q,r]; omega
  have hqr' : (9:ℝ)*q+r+1=W := by exact_mod_cast hqr
  have hv : 0 ≤ v := by
    have hq : (0:ℝ) ≤ q := by positivity
    have hr' : (0:ℝ) ≤ r := by positivity
    linarith
  have hf : ⌊v⌋₊ = q := (Nat.floor_eq_iff hv).2 (by
    have hr' : (r:ℝ) ≤ 8 := by exact_mod_cast (show r ≤ 8 by omega)
    constructor <;> linarith [show (0:ℝ) ≤ r by positivity])
  rw [hf,digitalRoot,if_neg hW.ne']
  change q%10 = r+1
  have hh : W % 10 = 0 := Nat.mod_eq_zero_of_dvd h10
  omega

private theorem pow10_gt_nat (d : ℕ) : (d:ℝ) < 10^d := by
  exact_mod_cast (Nat.lt_pow_self (show 1<10 by decide) : d < 10^d)

private theorem ten_dvd_pow {s : ℕ} (hs : 0 < s) : 10 ∣ 10^s := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  rw [pow_succ]
  exact dvd_mul_left _ _

private def contribution (k n r j : ℕ) : ℕ :=
  2*catalan j*25^(j+1)*10^((k-(j+1))*n+r-2*(j+1))

private theorem contribution_value {k n r j : ℕ} (hj : j < k) (hr : 2*k+1 ≤ r) :
    (contribution k n r j : ℝ) =
      10^(k*n+r) * (2*catalan j*(1/(4*10^n))^(j+1)) := by
  let s := j+1
  let e := (k-s)*n+r-2*s
  have hs : s ≤ k := by dsimp [s]; omega
  have hr' : 2*s ≤ (k-s)*n+r := by dsimp [s]; omega
  have he : 2*s+e+n*s=k*n+r := by
    calc
      _ = ((k-s)*n+r)+s*n := by
        rw [Nat.mul_comm n s]
        dsimp [e]
        omega
      _ = (k-s+s)*n+r := by rw [Nat.add_mul (k-s) s n]; ac_rfl
      _ = _ := by rw [Nat.sub_add_cancel hs]
  have hpow : (25:ℝ)^s * 10^e * ((4:ℝ)*10^n)^s = 10^(k*n+r) := by
    rw [mul_pow, ← pow_mul]
    calc
      _ = ((25:ℝ)^s*4^s)*10^e*10^(n*s) := by ring
      _ = _ := by rw [← mul_pow,show (25:ℝ)*4=10^2 by norm_num,← pow_mul,← pow_add,← pow_add,he]
  have hval : (25:ℝ)^s*10^e = 10^(k*n+r)*(1/(4*10^n))^s := by
    rw [div_pow,one_pow,← mul_div_assoc,mul_one]
    exact (eq_div_iff (by positivity : ((4:ℝ)*10^n)^s ≠ 0)).2 hpow
  unfold contribution
  push_cast
  change (2*(catalan j:ℝ))*25^s*10^e = _
  rw [mul_assoc,show (25:ℝ)^s*10^e = _ from hval]
  ring

private theorem prefix_integer {k n r : ℕ} (hr : 2*k+1 ≤ r)
    (hpos : 0 < approx k (1/(4*10^n))) :
    ∃ W : ℕ, 0 < W ∧ 10 ∣ W ∧
      (W:ℝ) = 10^(k*n+r)*approx k (1/(4*10^n)) ∧
      (W:ZMod 9) = (k.centralBinom:ZMod 9)*7^k := by
  let D := ∑ j ∈ range k, contribution k n r j
  let U := 10^(k*n+r)
  have hval : (D:ℝ) = (U:ℝ)*2*(truncPoly k).eval (1/(4*10^n)) := by
    rw [trunc_eval,mul_sum]
    simp only [D,Nat.cast_sum]
    apply sum_congr rfl
    intro j hj
    rw [contribution_value (mem_range.mp hj) hr]
    push_cast [U]
    ring
  have hD : D < U := by
    have hpU : 0 < (U:ℝ) := by dsimp [U]; positivity
    have h : (D:ℝ) < U := by
      rw [hval]
      unfold approx at hpos
      nlinarith [mul_pos hpU hpos]
    exact_mod_cast h
  let W := U-D
  have hW : 0 < W := Nat.sub_pos_of_lt hD
  have hWD : 10 ∣ D := by
    apply Finset.dvd_sum
    intro j hj
    apply dvd_mul_of_dvd_right
    exact ten_dvd_pow (by have := mem_range.mp hj; omega)
  have hWU : 10 ∣ U := ten_dvd_pow (by omega)
  refine ⟨W,hW,Nat.dvd_sub hWU hWD,?_ ,?_⟩
  · rw [Nat.cast_sub hD.le, hval,approx]
    simp only [U,Nat.cast_pow,Nat.cast_ofNat]
    ring
  · rw [Nat.cast_sub hD.le]
    simp only [D,U,contribution,Nat.cast_pow,Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat,
      show (10:ZMod 9)=1 by decide, one_pow, mul_one]
    exact prefix_mod k

private theorem scaled_tail_pow {k n r : ℕ} (hr : r ≤ n) :
    (10:ℝ)^(k*n+r) * (1/(10:ℝ)^n)^(k+1) = 1/(10:ℝ)^(n-r) := by
  rw [div_pow,one_pow,← pow_mul,mul_one_div]
  have he : k*n+r+(n-r)=n*(k+1) := by rw [Nat.mul_succ,Nat.mul_comm n k]; omega
  rw [← he,pow_add (10:ℝ) (k*n+r) (n-r)]
  field_simp

private theorem repetitions (k : ℕ) : repeatsInBlock k (blockDigit k) := by
  intro q hq
  let A : ℝ := ∑ j ∈ range k, (catalan j:ℝ)
  let B : ℝ := ∑ j ∈ (err k).support, (err k).coeff j
  obtain ⟨d,hd⟩ := exists_nat_gt (max (2*k+1:ℝ) (max A (8*B)))
  have hd₀ : 2*k+1 ≤ d := by
    have hh : (2*(k:ℝ)+1) < d := (le_max_left _ _).trans_lt hd
    exact_mod_cast hh.le
  have hdA : A < d := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hd
  have hdB : 8*B < d := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hd
  refine ⟨q*d,?_⟩
  intro n hn r hrl hru
  have hqpos : 0 < q := by omega
  have hdr : d ≤ r := Nat.le_of_mul_le_mul_left (hn.trans hrl) hqpos
  have hrn : r ≤ n := by
    exact Nat.le_of_mul_le_mul_left (by omega : q*r ≤ q*n) hqpos
  have htail : d ≤ n-r := by
    apply Nat.le_of_mul_le_mul_left _ hqpos
    rw [Nat.mul_sub]
    omega
  have hdN : d ≤ n := hdr.trans hrn
  have hrlarge : 2*k+1 ≤ r := hd₀.trans hdr
  let z : ℝ := 1 / 10^n
  let t : ℝ := 1 / (4*10^n)
  have htn : 0 < t := by dsimp [t]; positivity
  have hzpos : 0 < z := by dsimp [z]; positivity
  have heqzt : 4*t=z := by dsimp [t,z]; field_simp
  have hpowN : (d:ℝ) < 10^n := (by exact_mod_cast hdN : (d:ℝ) ≤ n).trans_lt (pow10_gt_nat n)
  have htz : t ≤ z := by linarith
  have ht₁ : t ≤ 1/4 := by
    have h1 : (1:ℝ) ≤ 10^n := one_le_pow₀ (by norm_num)
    dsimp [t]
    have he := (div_le_iff₀ (by positivity : (0:ℝ) < 4*10^n)).2
      (show (1:ℝ) ≤ 1/4*(4*10^n) by linarith)
    exact he
  have hsmall : A*t ≤ 1/4 := by
    dsimp [t]
    rw [← mul_div_assoc,mul_one]
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hpos : 0 < approx k t := by
    have hh := trunc_eval_bound k htn.le (by linarith : t ≤ 1)
    change (truncPoly k).eval t ≤ A*t at hh
    unfold approx
    linarith
  obtain ⟨W,hW,h10,hval,hmod⟩ := prefix_integer hrlarge hpos
  have ⟨hlo,hhi⟩ := approx_bounds k htn ht₁ hsmall
  rw [heqzt] at hlo hhi
  let U : ℝ := 10^(k*n+r)
  have hU : 0 < U := by dsimp [U]; positivity
  have hscaled : U * (approx k t - Real.sqrt (1-z)) < 1 := by
    have hB : 0 ≤ B := sum_nonneg fun i _ => err_nonneg_coeff k i
    have hle : U * (approx k t - Real.sqrt (1-z)) ≤ (8*B) * (1/10^(n-r)) := by
      calc
        _ ≤ U * (8*B*t^(k+1)) := mul_le_mul_of_nonneg_left hhi hU.le
        _ ≤ U * (8*B*z^(k+1)) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ htn.le htz _) (by positivity)) hU.le
        _ = _ := by
          rw [show U*(8*B*z^(k+1))=8*B*(U*z^(k+1)) by ring]
          rw [show U*z^(k+1)=1/10^(n-r) from scaled_tail_pow hrn]
    apply hle.trans_lt
    rw [← mul_div_assoc,mul_one]
    apply (div_lt_iff₀ (by positivity)).2
    have hh : (d:ℝ) ≤ ((n-r:ℕ):ℝ) := by exact_mod_cast htail
    linarith [pow10_gt_nat (n-r)]
  have hscaled₀ : 0 < U*(approx k t-Real.sqrt (1-z)) := mul_pos hU hlo
  have hval' : (W:ℝ) = U*approx k t := hval
  have hdigit : decimalDigit (bala n) (k*n+r) = digitalRoot W := by
    unfold decimalDigit bala
    change ⌊U * (Real.sqrt (1-z)/9)⌋₊ % 10 = _
    refine digit_of_window hW h10 ?_ ?_
    · rw [hval']; nlinarith only [hscaled]
    · rw [hval']; nlinarith only [hscaled₀]
  rw [hdigit,blockDigit]
  apply digitalRoot_eq_of_mod hW
    (show 0 < (2*k).choose k * 7^k by
      exact mul_pos (Nat.centralBinom_pos k) (by positivity))
  simpa only [Nat.centralBinom,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hmod

theorem main : ∀ k : ℕ, repeatsInBlock k (blockDigit k) ∧
    blockDigit k = digitalRoot (catalan (3*k)) := by
  intro k
  refine ⟨repetitions k,?_⟩
  unfold blockDigit
  apply digitalRoot_eq_of_mod (mul_pos (Nat.centralBinom_pos k) (by positivity))
    (catalan_positive _)
  simpa only [Nat.centralBinom,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using (catalan_mod9 k).symm

end BalaDigits

theorem OMA.solution : type_of% @OMA.S_oeis_a060011.main := BalaDigits.main
