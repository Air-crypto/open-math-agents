import OMAStatements.S_mo_354649
import Mathlib

namespace OMA.P_mo_354649

open OMA.S_mo_354649
open Set Finset
open scoped BigOperators

private theorem scalar_gap {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha1 : a ≤ 1) (hb1 : b ≤ 1) (hdom : 0 < a → 0 < b) :
    (a - b)^2 / 4 ≤ a * Real.log (a / b) - a + b := by
  by_cases ha0 : a = 0
  · subst a
    simp only [zero_sub, neg_sq, zero_mul, sub_zero, zero_add]
    nlinarith [mul_nonneg hb (sub_nonneg.mpr hb1)]
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb' : 0 < b := hdom ha'
  let u := Real.sqrt a
  let v := Real.sqrt b
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = a := Real.sq_sqrt ha
  have hv2 : v ^ 2 = b := Real.sq_sqrt hb
  have hu1 : u ≤ 1 := by nlinarith
  have hv1 : v ≤ 1 := by nlinarith
  have hhalf := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (div_pos hb' ha'))
  rw [Real.log_sqrt (div_nonneg hb ha), Real.log_div hb'.ne' ha0,
    Real.sqrt_div hb, ← show u = Real.sqrt a from rfl, ← show v = Real.sqrt b from rfl] at hhalf
  have hmix : a * (v / u) = u * v := by
    have hu' : u ≠ 0 := (Real.sqrt_pos.2 ha').ne'
    rw [← hu2]
    field_simp
  have hcross := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ 2 * a by positivity)
  have hlog : Real.log (a / b) = Real.log a - Real.log b := Real.log_div ha0 hb'.ne'
  have hkl : (u - v)^2 ≤ a * Real.log (a / b) - a + b := by
    rw [hlog]
    have hh : 2 * a * (v / u - 1) = 2 * (a * (v / u)) - 2 * a := by ring
    rw [hh, hmix] at hcross
    nlinarith only [hcross, hu2, hv2]
  have hab : a - b = (u - v) * (u + v) := by rw [← hu2, ← hv2]; ring
  have hfactor : (u + v)^2 ≤ 4 := by
    nlinarith [mul_nonneg (show 0 ≤ 2 - (u + v) by linarith)
      (show 0 ≤ 2 + (u + v) by positivity)]
  calc
    (a - b)^2 / 4 = (u - v)^2 * ((u + v)^2 / 4) := by rw [hab]; ring
    _ ≤ (u - v)^2 * 1 := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ ≤ a * Real.log (a / b) - a + b := by simpa only [mul_one]

private noncomputable def information (p q : ℝ) : ℝ := p * Real.log (p / q)

private theorem conditional_split {p q a b : ℝ} (hp : 0 < p) (hq : 0 < q)
    (ha : 0 ≤ a) (hb : 0 < a → 0 < b) :
    information a b = a * Real.log (p / q) + p * information (a / p) (b / q) := by
  by_cases ha0 : a = 0
  · simp [ha0, information]
  have hb0 := (hb (lt_of_le_of_ne ha (Ne.symm ha0))).ne'
  have heq : a / b = (p / q) * ((a / p) / (b / q)) := by
    field_simp
  unfold information
  rw [heq, Real.log_mul (div_ne_zero hp.ne' hq.ne')
    (div_ne_zero (div_ne_zero ha0 hp.ne') (div_ne_zero hb0 hq.ne'))]
  have hcancel : p * (a / p) = a := by field_simp
  rw [← mul_assoc, hcancel]
  ring

private theorem node_bound {P R : List Bool → ℝ}
    (hp0 : ∀ x, 0 ≤ P x) (hr0 : ∀ x, 0 ≤ R x)
    (hpadd : ∀ x, P x = P (x ++ [false]) + P (x ++ [true]))
    (hradd : ∀ x, R x = R (x ++ [false]) + R (x ++ [true]))
    (hdom : ∀ x, 0 < P x → 0 < R x) (x : List Bool) :
    term P R x / 4 ≤
      information (P (x ++ [false])) (R (x ++ [false])) +
      information (P (x ++ [true])) (R (x ++ [true])) -
      information (P x) (R x) := by
  by_cases hx : P x = 0
  · have ha := hp0 (x ++ [false])
    have hb := hp0 (x ++ [true])
    have hc := hpadd x
    have hA : P (x ++ [false]) = 0 := by linarith
    have hB : P (x ++ [true]) = 0 := by linarith
    simp [term, information, hx, hA, hB]
  have hp : 0 < P x := lt_of_le_of_ne (hp0 x) (Ne.symm hx)
  have hr : 0 < R x := hdom x hp
  let p (b : Bool) := P (x ++ [b]) / P x
  let q (b : Bool) := R (x ++ [b]) / R x
  have hpSum : p false + p true = 1 := by
    dsimp [p]
    rw [← add_div, ← hpadd, div_self hp.ne']
  have hrSum : q false + q true = 1 := by
    dsimp [q]
    rw [← add_div, ← hradd, div_self hr.ne']
  have hp' (b : Bool) : 0 ≤ p b := div_nonneg (hp0 _) hp.le
  have hq' (b : Bool) : 0 ≤ q b := div_nonneg (hr0 _) hr.le
  have hp'1 (b : Bool) : p b ≤ 1 := by cases b <;> linarith [hp' false, hp' true]
  have hq'1 (b : Bool) : q b ≤ 1 := by cases b <;> linarith [hq' false, hq' true]
  have hD (b : Bool) (h : 0 < p b) : 0 < q b :=
    div_pos (hdom _ (by
      by_contra! hn
      exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hn hp.le)) h)) hr
  have hleft := scalar_gap (hp' false) (hq' false) (hp'1 false) (hq'1 false) (hD false)
  have hright := scalar_gap (hp' true) (hq' true) (hp'1 true) (hq'1 true) (hD true)
  have hsum : (p false - q false)^2 / 4 ≤
      information (p false) (q false) + information (p true) (q true) := by
    dsimp only [information]
    linarith only [hleft, hright, hpSum, hrSum, sq_nonneg (p true - q true)]
  have hscaled := mul_le_mul_of_nonneg_left hsum hp.le
  rw [conditional_split hp hr (hp0 _) (hdom _),
      conditional_split hp hr (hp0 _) (hdom _)]
  change P x * (p false - q false)^2 / 4 ≤
    P (x ++ [false]) * Real.log (P x / R x) + P x * information (p false) (q false) +
    (P (x ++ [true]) * Real.log (P x / R x) + P x * information (p true) (q true)) -
    P x * Real.log (P x / R x)
  have hcancel : P (x ++ [false]) * Real.log (P x / R x) +
        P (x ++ [true]) * Real.log (P x / R x) = P x * Real.log (P x / R x) := by
    rw [← add_mul, ← hpadd]
  linarith only [hscaled, hcancel]

private def extend (b : Bool) : List Bool ↪ List Bool where
  toFun x := x ++ [b]
  inj' := fun _ _ h => List.append_cancel_right h

@[simp] private theorem extend_apply (b : Bool) (x : List Bool) :
    extend b x = x ++ [b] := rfl

private def words : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => (words n).map (extend false) ∪ (words n).map (extend true)

private theorem mem_words {x : List Bool} {n : ℕ} : x ∈ words n ↔ x.length = n := by
  induction x using List.reverseRecOn generalizing n with
  | nil => cases n <;> simp [words]
  | append_singleton x b ih =>
    cases n with
    | zero => simp [words]
    | succ n =>
      have hcancel (y : List Bool) (t : Bool) :
          y ++ [t] = x ++ [b] ↔ y = x ∧ t = b := by
        constructor
        · intro h
          have hrev := congrArg List.reverse h
          simp at hrev
          exact ⟨hrev.2, hrev.1⟩
        · rintro ⟨rfl, rfl⟩
          rfl
      cases b <;> simp [words, hcancel, ih]

private theorem words_sum (f : List Bool → ℝ) (n : ℕ) :
    ∑ x ∈ words (n + 1), f x =
      ∑ x ∈ words n, (f (x ++ [false]) + f (x ++ [true])) := by
  have hd : Disjoint ((words n).map (extend false)) ((words n).map (extend true)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hx
    obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hy
    have h := congrArg List.reverse (ha.trans hb.symm)
    simp at h
  rw [words, Finset.sum_union hd, Finset.sum_add_distrib, Finset.sum_map, Finset.sum_map]
  rfl

private theorem total_mass {P : List Bool → ℝ} (hroot : P [] = 1)
    (hadd : ∀ x, P x = P (x ++ [false]) + P (x ++ [true])) (n : ℕ) :
    ∑ x ∈ words n, P x = 1 := by
  induction n with
  | zero => simp [words, hroot]
  | succ n ih =>
    rw [words_sum]
    simpa only [← hadd] using ih

private noncomputable def potential (P R : List Bool → ℝ) (n : ℕ) : ℝ :=
  ∑ x ∈ words n, information (P x) (R x)

private theorem potential_le {P R : List Bool → ℝ} {c : ℝ} (hc : 0 < c)
    (hP : IsTreeMeasure P) (hd : ∀ x, c * P x ≤ R x) (n : ℕ) :
    potential P R n ≤ -Real.log c := by
  unfold potential
  calc
    _ ≤ ∑ x ∈ words n, P x * (-Real.log c) := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : P x = 0
      · simp [information, hx]
      have hp : 0 < P x := lt_of_le_of_ne (hP.2.1 _) (Ne.symm hx)
      have hr : 0 < R x := (mul_pos hc hp).trans_le (hd x)
      have hfrac : P x / R x ≤ c⁻¹ := by
        rw [div_le_iff₀ hr, ← div_eq_inv_mul, le_div_iff₀ hc]
        simpa [mul_comm] using hd x
      have hlog := Real.log_le_log (div_pos hp hr) hfrac
      rw [Real.log_inv] at hlog
      exact mul_le_mul_of_nonneg_left hlog hp.le
    _ = _ := by rw [← Finset.sum_mul, total_mass hP.1 hP.2.2, one_mul]

private theorem telescope {P R : List Bool → ℝ}
    (hP : IsTreeMeasure P) (hR0 : ∀ x, 0 ≤ R x)
    (hRadd : ∀ x, R x = R (x ++ [false]) + R (x ++ [true]))
    (hdom : ∀ x, 0 < P x → 0 < R x) (n : ℕ) :
    ∑ k ∈ range n, ∑ x ∈ words k, term P R x / 4 ≤ potential P R n - potential P R 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hstep := Finset.sum_le_sum (fun x (_ : x ∈ words n) =>
      node_bound hP.2.1 hR0 hP.2.2 hRadd hdom x)
    rw [Finset.sum_sub_distrib, ← words_sum (fun x => information (P x) (R x))] at hstep
    change ∑ x ∈ words n, term P R x / 4 ≤ potential P R (n + 1) - potential P R n at hstep
    linarith only [ih, hstep]

private theorem mixture_comparison {P Q : List Bool → ℝ} {c : ℝ} (hc : 0 < c)
    (hp0 : ∀ x, 0 ≤ P x) (x : List Bool) (hx : c * P x ≤ Q x) :
    term P Q x ≤ 4 * term P (fun y => Q y + c * P y) x := by
  by_cases hpx : P x = 0
  · simp [term, hpx]
  have hp : 0 < P x := lt_of_le_of_ne (hp0 _) (Ne.symm hpx)
  have hq : 0 < Q x := (mul_pos hc hp).trans_le hx
  have hz : 0 < Q x + c * P x := add_pos hq (mul_pos hc hp)
  let a := P (x ++ [false]) / P x - Q (x ++ [false]) / Q x
  have heq : P (x ++ [false]) / P x -
        (Q (x ++ [false]) + c * P (x ++ [false])) / (Q x + c * P x) =
      (Q x / (Q x + c * P x)) * a := by
    dsimp [a]
    field_simp
    ring
  have hhalf : 1 / 2 ≤ Q x / (Q x + c * P x) := by
    rw [le_div_iff₀ hz]
    linarith only [hx]
  have hfac : 1 ≤ 4 * (Q x / (Q x + c * P x))^2 := by
    nlinarith only [hhalf, sq_nonneg (Q x / (Q x + c * P x) - 1 / 2)]
  calc
    term P Q x = P x * a^2 := rfl
    _ ≤ (4 * (Q x / (Q x + c * P x))^2) * (P x * a^2) := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hfac (mul_nonneg hp.le (sq_nonneg a))
    _ = 4 * term P (fun y => Q y + c * P y) x := by
      simp only [term, heq]
      ring

private theorem term_nonneg {P Q : List Bool → ℝ} (hp : ∀ x, 0 ≤ P x) (x : List Bool) :
    0 ≤ term P Q x := mul_nonneg (hp x) (sq_nonneg _)

private theorem small_c_bound {c : ℝ} (hc : 0 < c) (hc₂ : c < 1 / 2) :
    Bound 32 c := by
  intro P Q T hP hQ hT
  let R : List Bool → ℝ := fun x => Q x + c * P x
  have hR0 (x) : 0 ≤ R x := add_nonneg (hQ.2.1 _) (mul_nonneg hc.le (hP.2.1 _))
  have hRadd (x) : R x = R (x ++ [false]) + R (x ++ [true]) := by
    dsimp [R]
    conv_lhs => rw [hQ.2.2 x, hP.2.2 x]
    ring
  have hD (x) : c * P x ≤ R x := by dsimp [R]; linarith [hQ.2.1 x]
  have hRpos (x) (hx : 0 < P x) : 0 < R x := (mul_pos hc hx).trans_le (hD x)
  have hRroot : R [] = 1 + c := by simp [R, hP.1, hQ.1]
  have hbase : potential P R 0 = -Real.log (1 + c) := by
    simp [potential, words, information, hP.1, hRroot, one_div, Real.log_inv]
  have hl : Real.log (1 + c) ≤ -Real.log c := by
    have hcInv : (1 + c) ≤ c⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ hc]
      nlinarith [mul_nonneg hc.le (show 0 ≤ 1 / 2 - c by linarith)]
    simpa only [Real.log_inv] using Real.log_le_log (by linarith : 0 < 1 + c) hcInv
  have hpartial (n : ℕ) :
      ∑ k ∈ range n, ∑ x ∈ words k, term P R x / 4 ≤ 2 * (-Real.log c) := by
    have hs := telescope hP hR0 hRadd hRpos n
    rw [hbase] at hs
    linarith only [hs, potential_le hc hP hD n, hl]
  have hnng (x : T) : 0 ≤ term P Q x := term_nonneg hP.2.1 x
  have hfinite (F : Finset T) : ∑ x ∈ F, term P Q x ≤ 32 * (-Real.log c) := by
    let N := F.sup (fun x => x.val.length) + 1
    let B := (range N).biUnion words
    let E := Function.Embedding.subtype (fun x => x ∈ T)
    have hsub : F.map E ⊆ B := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_biUnion.mpr ⟨a.val.length, Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.le_sup (f := fun x : T => x.val.length) ha)), mem_words.mpr rfl⟩
    have hdis : ((range N : Finset ℕ) : Set ℕ).PairwiseDisjoint words := by
      intro i _ j _ hij
      change Disjoint (words i) (words j)
      rw [Finset.disjoint_left]
      intro x hxi hxj
      exact hij ((mem_words.mp hxi).symm.trans (mem_words.mp hxj))
    have hsum : ∑ x ∈ B, term P R x / 4 ≤ 2 * (-Real.log c) := by
      dsimp [B]
      rw [Finset.sum_biUnion hdis]
      exact hpartial N
    calc
      ∑ x ∈ F, term P Q x ≤ ∑ x ∈ F, 16 * (term P R x / 4) := by
        apply Finset.sum_le_sum
        intro x _
        have hcmp := mixture_comparison hc hP.2.1 x (hT x x.property).1
        change term P Q x ≤ 4 * term P R x at hcmp
        linarith only [hcmp]
      _ = 16 * ∑ x ∈ F.map E, term P R x / 4 := by rw [Finset.sum_map, Finset.mul_sum]; rfl
      _ ≤ 16 * ∑ x ∈ B, term P R x / 4 := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ =>
          div_nonneg (term_nonneg hP.2.1 x) (by norm_num))
      _ ≤ _ := by linarith only [hsum]
  exact ⟨summable_of_sum_le hnng hfinite, Real.tsum_le_of_sum_le hnng hfinite⟩

private def deterministic (b : Bool) (x : List Bool) : ℝ :=
  if x.all (· == b) then 1 else 0

private theorem is_measure_deterministic (b : Bool) : IsTreeMeasure (deterministic b) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro x
    unfold deterministic
    split <;> norm_num
  · intro x
    cases b <;> simp only [deterministic, List.all_append, List.all_cons, List.all_nil] <;>
      cases x.all (· == false) <;> cases x.all (· == true) <;> norm_num

private theorem no_all_c : ¬ (∃ C : ℝ, ∀ c : ℝ, 0 < c → c < 1 → Bound C c) := by
  rintro ⟨C, hC⟩
  let d := 2 * (|C| + 1)
  let c := Real.exp (-1 / d)
  have hd : 0 < d := by dsimp [d]; positivity
  have hc : 0 < c := Real.exp_pos _
  have hc₁ : c < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hd)
  let T : Set (List Bool) := {[]}
  let P := deterministic false
  let Q := deterministic true
  have hTPQ (x : List Bool) (hxT : x ∈ T) : c * P x ≤ Q x ∧ c * Q x ≤ P x := by
    have hx : x = [] := hxT
    subst x
    simpa [P, Q, deterministic] using hc₁.le
  obtain ⟨hss, hsum⟩ := hC c hc hc₁ P Q T
    (is_measure_deterministic false) (is_measure_deterministic true) hTPQ
  have hs := hss.le_tsum (⟨[], rfl⟩ : T) (fun x _ =>
    term_nonneg (is_measure_deterministic false).2.1 x)
  have hz : term P Q [] = 1 := by norm_num [term, P, Q, deterministic]
  rw [hz] at hs
  have hLT : C * (-Real.log c) < 1 := by
    dsimp [c]
    rw [Real.log_exp, neg_div, neg_neg, ← mul_div_assoc, mul_one, div_lt_iff₀ hd]
    dsimp [d]
    linarith [le_abs_self C, abs_nonneg C]
  exact (not_lt_of_ge (hs.trans hsum)) hLT

end OMA.P_mo_354649

open OMA.P_mo_354649 in
theorem OMA.solution : type_of% @OMA.S_mo_354649.main := by
  exact ⟨⟨32, 1 / 2, by norm_num, fun _ => small_c_bound⟩, no_all_c⟩
