import OMAStatements.S_mo_297952
import Mathlib

open Function

namespace OMA.S_mo_297952

private theorem inConst (c : ℕ) : InS (fun _ => c) := by
  intro P hp
  induction c with
  | zero => exact hp.1
  | succ c ih =>
    simpa using hp.2.2.2.2 Nat.succ (fun _ => 1) (fun _ => c) hp.2.2.2.1 hp.2.1 ih

private theorem inIter {f g h : ℕ → ℕ} (hf : InS f) (hg : InS g) (hh : InS h) :
    InS (fun n => f^[g n] (h n)) :=
  fun P hp => hp.2.2.2.2 f g h (hf P hp) (hg P hp) (hh P hp)

private theorem inComp {f g : ℕ → ℕ} (hf : InS f) (hg : InS g) :
    InS (fun n => f (g n)) := by
  simpa using inIter hf (inConst 1) hg

private theorem iterate_succ_nat (n a : ℕ) : Nat.succ^[n] a = a + n := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply', ih, Nat.succ_eq_add_one, Nat.add_assoc]

private theorem inAdd {f g : ℕ → ℕ} (hf : InS f) (hg : InS g) :
    InS (fun n => f n + g n) := by
  simpa only [iterate_succ_nat] using inIter (fun _ hp => hp.2.2.2.1) hg hf

private theorem inMulConst (c : ℕ) {f : ℕ → ℕ} (hf : InS f) :
    InS (fun n => c * f n) := by
  induction c with
  | zero => simpa only [zero_mul] using inConst 0
  | succ c ih => simpa only [Nat.succ_mul] using inAdd ih hf

private def zeroTest (n : ℕ) : ℕ := if n = 0 then 1 else 0

private theorem zeroTest_in : InS zeroTest := by
  have he (n : ℕ) : (fun _ : ℕ => 0)^[n] 1 = zeroTest n := by
    cases n <;> simp [zeroTest, iterate_succ_apply']
  simpa only [he, id_eq] using inIter (inConst 0) (fun _ hp => hp.2.2.1) (inConst 1)

private theorem modTwo_eq (n : ℕ) : zeroTest^[n] 0 = n % 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', ih]
    unfold zeroTest
    split <;> omega

private theorem modTwo_in : InS (fun n => n % 2) := by
  simpa only [modTwo_eq, id_eq] using inIter zeroTest_in (fun _ hp => hp.2.2.1) (inConst 0)

private theorem gate {f b : ℕ → ℕ} (hf : InS f) (hb : InS b) :
    InS (fun n => if b n = 0 then 0 else f n) := by
  have he (n : ℕ) : (fun _ : ℕ => 0)^[zeroTest (b n)] (f n) =
      (if b n = 0 then 0 else f n) := by
    by_cases hh : b n = 0 <;> simp [zeroTest, hh]
  simpa only [he] using inIter (inConst 0) (inComp zeroTest_in hb) hf

private def downSmall (n : ℕ) := if n = 0 then 0 else zeroTest (n % 2)

private theorem downSmall_in : InS downSmall :=
  gate (inComp zeroTest_in modTwo_in) (fun _ hp => hp.2.2.1)

private theorem downSmall_iter (n : ℕ) : downSmall^[n] 2 = 2 - n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', ih]
    unfold downSmall zeroTest
    split <;> rename_i hh
    · omega
    · split <;> omega

private theorem oneTest_in : InS (fun n => if n = 1 then 1 else 0) := by
  have h := inComp modTwo_in (inIter downSmall_in (fun _ hp => hp.2.2.1) (inConst 2))
  have eq (n : ℕ) : (downSmall^[n] 2) % 2 = (if n = 1 then 1 else 0) := by
    rw [downSmall_iter]
    split <;> omega
  simpa only [id_eq, eq] using h

private def tick (n : ℕ) := zeroTest n + 2 * (if n = 1 then 1 else 0)

private theorem modThree_eq (n : ℕ) : tick^[n] 0 = n % 3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', ih]
    unfold tick zeroTest
    split <;> split <;> omega

private theorem modThree_in : InS (fun n => n % 3) := by
  have ht : InS tick := inAdd zeroTest_in (inMulConst 2 oneTest_in)
  simpa only [modThree_eq, id_eq] using inIter ht (fun _ hp => hp.2.2.1) (inConst 0)

private def step (n : ℕ) := if n % 3 = 2 then 13*n+2 else n+1

private theorem step_in : InS step := by
  have hc : InS (fun n => (n + 1) % 3) :=
    inComp modThree_in (inAdd (fun _ hp => hp.2.2.1) (inConst 1))
  have h := inAdd (gate (inAdd (inMulConst 13 (fun _ hp => hp.2.2.1)) (inConst 2))
    (inComp zeroTest_in hc)) (gate (inAdd (fun _ hp => hp.2.2.1) (inConst 1)) hc)
  have eq (n : ℕ) : (if zeroTest ((n+1)%3) = 0 then 0 else 13*n+2) +
       (if (n+1)%3 = 0 then 0 else n+1) = step n := by
    by_cases hn : n % 3 = 2
    · have e : (n+1)%3 = 0 := by omega
      simp [zeroTest, step, hn, e]
    · have e : (n+1)%3 ≠ 0 := by omega
      simp [zeroTest, step, hn, e]
  simpa only [id_eq, eq] using h

private def a : ℕ → ℕ
  | 0 => 1
  | n + 1 => 13 * a n + 15

private def g (n : ℕ) : ℕ := step^[n] 1

private theorem a_mod (n : ℕ) : a n % 3 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [a]; omega

private theorem g_pair (n : ℕ) : g (2*n) = a n ∧ g (2*n+1) = a n + 1 := by
  have ev (n : ℕ) : g (2*n) = a n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      unfold g at ih ⊢
      rw [show 2 * (n + 1) = (2*n+1)+1 by omega, iterate_succ_apply',
        iterate_succ_apply', ih, a]
      have ha := a_mod n
      have hn : a n % 3 ≠ 2 := by omega
      have h1 : (a n + 1) % 3 = 2 := by omega
      simp [step, hn, h1]
      omega
  refine ⟨ev n, ?_⟩
  unfold g at *
  rw [iterate_succ_apply', ev]
  simp [step, a_mod]

private theorem g_formula (n : ℕ) : g n = a (n/2) + n%2 := by
  have h := Nat.mod_add_div n 2
  have hb : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hb with h0 | h1
  · rw [h0, add_zero]
    convert (g_pair (n/2)).1 using 2
    omega
  · rw [h1]
    convert (g_pair (n/2)).2 using 2
    omega

private theorem a_closed (n : ℕ) : (4 : ℤ) * (a n : ℤ) + 5 = 9 * 13 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [a, pow_succ]
    push_cast
    linear_combination 13*ih

private theorem val_twelve : emultiplicity (2 : ℤ) 12 = 2 := by
  apply le_antisymm
  · apply (ENat.lt_natCast_add_one_iff (n := 2)).mp
    exact lt_of_not_ge (fun h => (show ¬(2:ℤ)^3 ∣ 12 by decide) (pow_dvd_iff_le_emultiplicity.mpr h))
  · exact pow_dvd_iff_le_emultiplicity.mp (show (2:ℤ)^2 ∣ 12 by decide)

private theorem a_reflect {i j k : ℕ} (h : a i ≡ a j [MOD 2 ^ k]) :
    i ≡ j [MOD 2 ^ k] := by
  suffices H : ∀ {i j : ℕ}, i ≤ j → a i ≡ a j [MOD 2 ^ k] → i ≡ j [MOD 2 ^ k] by
    rcases le_total i j with hij | hji
    · exact H hij h
    · exact (H hji h.symm).symm
  intro m n hmn hcon
  have hc : (2:ℤ) ^ k ∣ (a n : ℤ) - (a m : ℤ) := by
    exact_mod_cast hcon.dvd
  have he : (4:ℤ) * ((a n : ℤ) - (a m : ℤ)) =
      (9 * 13 ^ m) * (13 ^ (n-m) - 1) := by
    have hm := a_closed m
    have hn := a_closed n
    have hpow : (13 : ℤ)^n = 13^m * 13^(n-m) := by
      rw [← pow_add, Nat.add_sub_of_le hmn]
    rw [hpow] at hn
    linear_combination hn - hm
  have hv : emultiplicity (2:ℤ) (13 ^ (n-m) - 1) =
      2 + emultiplicity (2:ℤ) ((n-m : ℕ) : ℤ) := by
    simpa [val_twelve] using
      (Int.two_pow_sub_pow' (x := 13) (y := 1) (n-m) (by decide) (by decide))
  have hodd : emultiplicity (2 : ℤ) (9 * 13 ^ m) = 0 := by
    rw [emultiplicity_mul Int.prime_two, emultiplicity_pow Int.prime_two]
    simp [emultiplicity_eq_zero.mpr (by decide : ¬(2:ℤ) ∣ 9),
      emultiplicity_eq_zero.mpr (by decide : ¬(2:ℤ) ∣ 13)]
  have hfour : emultiplicity (2 : ℤ) 4 = 2 :=
    emultiplicity_pow_self_of_prime Int.prime_two 2
  have hvn := congrArg (emultiplicity (2:ℤ)) he
  rw [emultiplicity_mul Int.prime_two, hfour, emultiplicity_mul Int.prime_two, hodd,
    zero_add, hv] at hvn
  have heq : emultiplicity (2:ℤ) ((a n : ℤ) - (a m : ℤ)) =
      emultiplicity (2:ℤ) ((n-m : ℕ) : ℤ) :=
    ENat.add_right_injective_of_ne_top (by decide : (2 : ℕ∞) ≠ ⊤) hvn
  have hdiv := pow_dvd_iff_le_emultiplicity.mp hc
  rw [heq, ← pow_dvd_iff_le_emultiplicity] at hdiv
  exact (Nat.modEq_iff_dvd' hmn).mpr (by exact_mod_cast hdiv)

private theorem g_reflect {i j k : ℕ} (hpar : i ≡ j [MOD 2])
    (h : g i ≡ g j [MOD 2 ^ k]) : i ≡ j [MOD 2 ^ (k+1)] := by
  rw [g_formula, g_formula] at h
  have he : i % 2 = j % 2 := hpar
  rw [he] at h
  have ha := a_reflect (h.add_right_cancel' (j%2))
  have hb : 2*(i/2) ≡ 2*(j/2) [MOD 2*2^k] := ha.mul_left' 2
  have hh := hb.add_right (j%2)
  rw [← he] at hh
  convert hh using 1 <;> omega

private theorem a_le (n : ℕ) : 2*n+1 ≤ a n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [a]; omega

private theorem g_lt (n : ℕ) : n < g n := by
  rw [g_formula]
  have h := a_le (n/2)
  omega

private def orbit (n : ℕ) : ℕ := g^[n] 0

private theorem orbit_succ (n : ℕ) : orbit (n+1) = g (orbit n) :=
  iterate_succ_apply' _ _ _

private theorem orbit_mono : StrictMono orbit := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [orbit_succ]
  exact g_lt _

private theorem parity_aperiodic : ¬ EventuallyPeriodic (fun n => orbit n % 2) := by
  rintro ⟨N,p,hp,hperiod⟩
  have h (k n : ℕ) (hn : N ≤ n) : orbit n ≡ orbit (n+p) [MOD 2 ^ (k+1)] := by
    induction k generalizing n with
    | zero =>
      change orbit n % 2 = orbit (n+p) % 2
      exact (hperiod n hn).symm
    | succ k ih =>
      apply g_reflect (by exact (hperiod n hn).symm)
      have he := ih (n+1) (by omega)
      rw [show n+1+p = n+p+1 by omega, orbit_succ, orbit_succ] at he
      exact he
  let K := orbit (N+p)
  have hk := h K N le_rfl
  have hkl : K < 2 ^ (K+1) := K.lt_two_pow_self.trans_le (by simp [pow_succ])
  have hle : orbit N < orbit (N+p) := orbit_mono (by omega)
  change orbit N % (2 ^ (K+1)) = K % (2 ^ (K+1)) at hk
  rw [Nat.mod_eq_of_lt (hle.trans hkl), Nat.mod_eq_of_lt hkl] at hk
  exact hle.ne hk

end OMA.S_mo_297952

open OMA.S_mo_297952 in
theorem OMA.solution : type_of% @OMA.S_mo_297952.main := by
  have hg : InS g := inIter step_in (fun _ hp => hp.2.2.1) (inConst 1)
  refine ⟨fun n => orbit n % 2, inComp modTwo_in
    (inIter hg (fun _ hp => hp.2.2.1) (inConst 0)), ⟨1, ?_⟩, parity_aperiodic⟩
  intro n
  exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
