import OMAStatements.S_oeis_a399306

open Finset

namespace Scout399306

open OMA.S_oeis_a399306

lemma lu_mod (a s : ℝ) (ha : a ^ 2 + a = 1) (hs : s = 1 + 2*a)
    (hsp : s ≠ 0) (i : ℕ) :
    ∃ z : ℤ, (a/s) * lucas i = z - (-a)^i / s := by
  induction i using Nat.twoStepInduction with
  | zero =>
    refine ⟨1, ?_⟩
    simp [lucas]
    field_simp
    linarith
  | one =>
    exact ⟨0, by simp [lucas, neg_div]⟩
  | more i h₀ h₁ =>
    obtain ⟨z₀,h₀⟩ := h₀
    obtain ⟨z₁,h₁⟩ := h₁
    refine ⟨z₁+z₀, ?_⟩
    simp only [lucas, Nat.cast_add, mul_add, h₀, h₁, Int.cast_add]
    rw [show i+2=i+1+1 by omega, pow_succ (-a) (i+1), pow_succ (-a) i]
    field_simp
    nlinarith [congrArg (fun x : ℝ => (-a)^i * x) ha]

lemma geom_finset (a : ℝ) (h₀ : 0 < a) (h₁ : a < 1) (S : Finset ℕ) (m : ℕ) :
    (∑ j ∈ S, a^(m+2*j)) < a^m/(1-a^2) := by
  let N := S.sup id + 1
  have hsub : S ⊆ range N := by
    intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
  calc
    _ ≤ ∑ j ∈ range N, a^(m+2*j) :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = a^m * ∑ j ∈ range N, (a^2)^j := by
      rw [mul_sum]
      simp [pow_add, pow_mul]
    _ < _ := by
      have hpos : 0 < 1 - a^2 := by nlinarith [mul_pos h₀ (sub_pos.mpr h₁)]
      rw [lt_div_iff₀ hpos]
      have he := geom_sum_mul (a^2) N
      have he' : (∑ j ∈ range N, (a^2)^j) * (1-a^2) = 1-(a^2)^N := by
        linarith
      rw [mul_assoc, he']
      have h := mul_pos (pow_pos h₀ m) (pow_pos (sq_pos_of_pos h₀) N)
      linarith

lemma geom_parity (a : ℝ) (h₀ : 0 < a) (h₁ : a < 1)
    (S : Finset ℕ) (m : ℕ) (hS : ∀ i ∈ S, m ≤ i ∧ i % 2 = m % 2) :
    (∑ j ∈ S, a^j) < a^m/(1-a^2) := by
  let T := S.image (fun i => (i-m)/2)
  have he : (∑ j ∈ T, a^(m+2*j)) = ∑ j ∈ S, a^j := by
    rw [Finset.sum_image]
    · apply sum_congr rfl
      intro i hi
      congr 1
      obtain ⟨hsize,hpar⟩ := hS i hi
      omega
    · intro i hi j hj he
      obtain ⟨hi₁,hi₂⟩ := hS i hi
      obtain ⟨hj₁,hj₂⟩ := hS j hj
      dsimp at he
      omega
  rw [← he]
  exact geom_finset a h₀ h₁ T m

lemma signed_tail (a : ℝ) (h₀ : 0 < a) (h₁ : a < 1) (ha : a^2+a=1)
    (S : Finset ℕ) (m : ℕ) (hm : m % 2 = 1) (_hp : 0 < m)
    (hS : ∀ i ∈ S, m ≤ i) :
    -(a^(m-1)) < (∑ i ∈ S, (-a)^i) ∧ (∑ i ∈ S, (-a)^i) < a^m := by
  let E := S.filter (fun i => i%2=0)
  let O := S.filter (fun i => ¬ i%2=0)
  have hE := geom_parity a h₀ h₁ E (m+1) (by
    intro i hi
    rcases mem_filter.mp hi with ⟨hi,hpar⟩
    have := hS i hi
    omega)
  have hO := geom_parity a h₀ h₁ O m (by
    intro i hi
    rcases mem_filter.mp hi with ⟨hi,hpar⟩
    have := hS i hi
    omega)
  have hrewrite : (∑ i ∈ S, (-a)^i) = (∑ i ∈ E, a^i) - ∑ i ∈ O, a^i := by
    rw [← sum_filter_add_sum_filter_not S (fun i => i%2=0)]
    change (∑ i ∈ E, (-a)^i) + (∑ i ∈ O, (-a)^i) = _
    have hpos : (∑ i ∈ E, (-a)^i) = ∑ i ∈ E, a^i := by
      apply sum_congr rfl
      intro i hi
      rw [← neg_one_mul a, mul_pow, neg_one_pow_eq_pow_mod_two,
        (mem_filter.mp hi).2]
      simp
    have hneg : (∑ i ∈ O, (-a)^i) = -∑ i ∈ O, a^i := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro i hi
      have ht : i%2 = 1 := by have := (mem_filter.mp hi).2; omega
      rw [← neg_one_mul a, mul_pow, neg_one_pow_eq_pow_mod_two, ht]
      ring
    rw [hpos,hneg,sub_eq_add_neg]
  rw [hrewrite]
  have aE : 0 ≤ ∑ i ∈ E, a^i := sum_nonneg fun i _ => by positivity
  have aO : 0 ≤ ∑ i ∈ O, a^i := sum_nonneg fun i _ => by positivity
  have hd : 1-a^2=a := by linarith
  rw [hd, pow_succ, mul_div_cancel_right₀ _ h₀.ne'] at hE
  rw [hd, show m = (m-1)+1 by omega, pow_succ, mul_div_cancel_right₀ _ h₀.ne'] at hO
  constructor <;> linarith

lemma lucas_proxy (n : ℕ) (S : Finset ℕ)
    (hsum : ∑ i ∈ S, lucas i = n)
    (hcon : ∀ i ∈ S, i+1 ∉ S) (h02 : ¬ (0 ∈ S ∧ 2 ∈ S))
    (hcan : 0 ∈ S ∨ (3 ∈ S ∧ 2 ∉ S ∧ 1 ∈ S ∧ 0 ∉ S)) :
    2 ≤ n ∧ ∃ y : ℕ,
      (0 : ℝ) < y - (1-(Real.sqrt 5)⁻¹)/2 * (n+1) ∧
      (y : ℝ) - (1-(Real.sqrt 5)⁻¹)/2 * (n+1) < 2/5 := by
  let s := Real.sqrt 5
  let a := (s-1)/2
  have s2 : s^2 = 5 := Real.sq_sqrt (by norm_num)
  have hs₀ : 0 < s := Real.sqrt_pos.2 (by norm_num)
  have hs₂ : 2 < s := by nlinarith
  have hs₃ : s < 3 := by nlinarith
  have hsa : s = 1+2*a := by dsimp [a]; ring
  have ha₀ : 0 < a := by linarith
  have ha₁ : a < 1 := by linarith
  have ha : a^2+a=1 := by nlinarith [show (s - 1)^2 = 4*a^2 by rw [hsa]; ring]
  have hφ : (1-s⁻¹)/2 = a/s := by field_simp; linarith
  rw [show Real.sqrt 5 = s by rfl, hφ]
  choose z hz using lu_mod a s ha hsa hs₀.ne'
  let I : ℤ := ∑ i ∈ S, z i
  have hmod : (a/s) * ((n:ℝ)+1) = (I:ℝ) + (a - ∑ i ∈ S, (-a)^i)/s := by
    have h := congrArg ((↑) : ℕ → ℝ) hsum
    push_cast at h
    rw [← h, mul_add, mul_sum]
    simp_rw [hz]
    simp only [sum_sub_distrib, ← sum_div, mul_one, Int.cast_sum, I]
    ring
  have hbound : 2 ≤ n ∧ ∃ J : ℤ,
        (a/s) * ((n:ℝ)+1) < J ∧ (J:ℝ) - (a/s) * ((n:ℝ)+1) < 2/5 := by
    rcases hcan with h0 | ⟨h3,h2,h1,h0⟩
    · have h1 : 1 ∉ S := hcon 0 h0
      have h2 : 2 ∉ S := fun h => h02 ⟨h0,h⟩
      have hn : 2 ≤ n := by
        rw [← hsum]
        exact (show lucas 0 ≤ _ from single_le_sum (fun i hi => Nat.zero_le _) h0)
      have ht := signed_tail a ha₀ ha₁ ha (S.erase 0) 3 (by decide) (by decide) (by
        intro i hi
        have hp := mem_erase.mp hi
        by_contra! hh
        interval_cases i <;> tauto)
      have he := sum_erase_add S (fun i => (-a)^i) h0
      simp only [pow_zero] at he
      have hpos : 0 < 1+ (∑ i ∈ S.erase 0, (-a)^i) - a := by
        norm_num at ht
        linarith
      have hneg : 1+ (∑ i ∈ S.erase 0, (-a)^i) - a < (2/5)*s := by
        calc
          _ < 1 + a^3 - a := by linarith [ht.2]
          _ = a := by nlinarith [congrArg (fun x : ℝ => a*x) ha]
          _ < _ := by linarith
      refine ⟨hn, I, ?_, ?_⟩
      · rw [hmod, ← he]
        have ht' : (a - ((∑ i ∈ S.erase 0, (-a)^i)+1))/s < 0 := by
          exact div_neg_of_neg_of_pos (by linarith) hs₀
        linarith
      · rw [hmod, ← he]
        have ht' := (div_lt_iff₀ hs₀).2 hneg
        convert ht' using 1 <;> first | rfl | ring
    · have h4 : 4 ∉ S := hcon 3 h3
      have hn : 2 ≤ n := by
        rw [← hsum]
        have ht : lucas 3 ≤ ∑ i ∈ S, lucas i := single_le_sum
          (fun i hi => Nat.zero_le _) h3
        norm_num [lucas] at ht
        omega
      have h3' : 3 ∈ S.erase 1 := mem_erase.mpr ⟨by decide,h3⟩
      have ht := signed_tail a ha₀ ha₁ ha ((S.erase 1).erase 3) 5 (by decide) (by decide) (by
        intro i hi
        have hp := mem_erase.mp hi
        have hq := mem_erase.mp hp.2
        by_contra! hh
        interval_cases i <;> tauto)
      have he := sum_erase_add S (fun i => (-a)^i) h1
      have he' := sum_erase_add (S.erase 1) (fun i => (-a)^i) h3'
      have htotal : (∑ i ∈ S, (-a)^i) = (∑ i ∈ (S.erase 1).erase 3, (-a)^i) - a - a^3 := by
        rw [← he, ← he']
        ring
      have hpow₃ : a^3 = 2*a-1 := by nlinarith [congrArg (fun x : ℝ => a*x) ha]
      have hpow₄ : a^4 = 2-3*a := by nlinarith [congrArg (fun x : ℝ => a*x) hpow₃]
      have hpow₅ : a^5 = 5*a-3 := by nlinarith [congrArg (fun x : ℝ => a*x) hpow₄]
      have hhigh : a - (∑ i ∈ S, (-a)^i) < s := by
        rw [htotal]
        norm_num at ht
        linarith [ht.1]
      have ha₆ : (3/5 : ℝ) < a := by
        have hs' : (11/5 : ℝ) < s := by nlinarith
        linarith
      have hlow : (3/5 : ℝ)*s < a - ∑ i ∈ S, (-a)^i := by
        rw [htotal]
        calc
          _ < a*s := mul_lt_mul_of_pos_right ha₆ hs₀
          _ = 2*a+a^3-a^5 := by rw [hsa,hpow₃,hpow₅]; nlinarith
          _ < _ := by linarith [ht.2]
      refine ⟨hn, I+1, ?_, ?_⟩
      · rw [hmod, Int.cast_add, Int.cast_one]
        have ht' := (div_lt_iff₀ hs₀).2 (show _ < 1*s by simpa using hhigh)
        linarith
      · rw [hmod, Int.cast_add, Int.cast_one]
        have ht' := (lt_div_iff₀ hs₀).2 hlow
        linarith
  obtain ⟨hn,J,hJ,hδ⟩ := hbound
  have hJ₀ : 0 ≤ J := by
    have hpos : 0 ≤ (a/s) * ((n:ℝ)+1) := by positivity
    exact_mod_cast hpos.trans hJ.le
  refine ⟨hn,J.toNat,?_,?_⟩ <;> rw [← Int.cast_natCast, Int.toNat_of_nonneg hJ₀]
  · linarith
  · exact hδ

lemma threshold (n y : ℕ) (hn : 2 ≤ n)
    (h₀ : (0:ℝ) < y - (1-(Real.sqrt 5)⁻¹)/2 * (n+1))
    (h₁ : (y:ℝ) - (1-(Real.sqrt 5)⁻¹)/2 * (n+1) < 2/5) :
    ∃ j : ℕ, 2*j+2 ≤ n ∧ (n-j)*(j+1) < (n-2*j)^2 ∧
      (n-(2*j+1))^2 < (n-j)*(j+1) := by
  let s := Real.sqrt 5
  let N := (n:ℝ)+1
  let A := N/s
  let δ := (y:ℝ) - (1-s⁻¹)/2 * N
  have hAδ : (y:ℝ) = (N-A)/2+δ := by
    dsimp [δ,A]
    ring
  have hδ₀ : 0 < δ := h₀
  have hδ₁ : δ < 2/5 := h₁
  have hs : 0 < s := Real.sqrt_pos.2 (by norm_num)
  have hs₂ : s^2=5 := Real.sq_sqrt (by norm_num)
  have hs₁ : 1 < s := by nlinarith
  have hs₃ : s < 3 := by nlinarith
  have hN₃ : 3 ≤ N := by dsimp [N]; exact_mod_cast (by omega : 3 ≤ n+1)
  have hAN : A < N := by
    dsimp [A]
    apply (div_lt_iff₀ hs).2
    nlinarith
  have hAy : 1 < A := by
    dsimp [A]
    apply (lt_div_iff₀ hs).2
    linarith
  have hy : 0 < y := by
    suffices (0:ℝ) < y by exact_mod_cast this
    linarith
  have hNy : 2*y ≤ n := by
    have hcast : (0:ℝ) < N - 2*y := by linarith
    have h' : (2*y:ℝ) < (n:ℝ)+1 := by dsimp [N] at hcast; linarith
    exact Nat.lt_succ_iff.1 (by exact_mod_cast h')
  have hN₂ : N^2=5*A^2 := by
    dsimp [A]
    field_simp
    exact hs₂
  let j := y-1
  have hjy : j+1=y := by dsimp [j]; omega
  have hjn : 2*j+2 ≤ n := by omega
  have h₁n : 2*j ≤ n := by omega
  have h₂n : 2*j+1 ≤ n := by omega
  have hjn' : j ≤ n := by omega
  have hxy : ((n:ℝ)-j)*(j+1) = A^2+A*δ-δ^2 := by
    have hjR : (j:ℝ)+1=y := by exact_mod_cast hjy
    have hnj : (n:ℝ)-j=N-y := by dsimp [N]; linarith
    rw [hnj,hjR,hAδ]
    nlinarith
  have hD : (n:ℝ) - (2*j+1) = A-2*δ := by
    have hjR : (j:ℝ)+1=y := by exact_mod_cast hjy
    dsimp [N] at hAδ
    linarith
  refine ⟨j,hjn,?_,?_⟩
  · have hh : ((n:ℝ)-j)*(j+1) < ((n:ℝ)-2*j)^2 := by
      rw [hxy, show (n:ℝ)-2*j=A-2*δ+1 by linarith]
      have hpos : 0 < A+δ/2 := by linarith
      have hlt : A+δ/2 < A-2*δ+1 := by linarith
      nlinarith [mul_pos (sub_pos.2 hlt) (show 0 < A+δ/2+(A-2*δ+1) by linarith),
        sq_nonneg δ]
    exact_mod_cast (by
      push_cast [Nat.cast_sub hjn',Nat.cast_sub h₁n]
      exact hh :
        ((((n-j)*(j+1) : ℕ):ℝ)) < (((n-2*j)^2 : ℕ):ℝ))
  · have hh : ((n:ℝ)-(2*j+1))^2 < ((n:ℝ)-j)*(j+1) := by
      rw [hxy,hD]
      nlinarith [mul_pos hδ₀ (show 0 < A-δ by linarith)]
    exact_mod_cast (by
      push_cast [Nat.cast_sub hjn', Nat.cast_sub h₂n]
      exact hh :
        ((((n-(2*j+1))^2 : ℕ):ℝ)) < ((((n-j)*(j+1) : ℕ):ℝ)))

private def B (n j k : ℕ) : ℕ := (n-k).choose j * (n-j).choose k

private lemma B_swap (n j k : ℕ) : B n j k = B n k j := by simp [B, mul_comm]

private lemma B_choose (j k r : ℕ) :
    B (j+k+r) j k = (j+r).choose r * (k+r).choose r := by
  unfold B
  rw [show j+k+r-k=j+r by omega, show j+k+r-j=k+r by omega]
  congr 1
  · simpa using Nat.choose_symm (n := j+r) (k := r) (by omega)
  · simpa using Nat.choose_symm (n := k+r) (k := r) (by omega)

private lemma shift_choose (j r : ℕ) :
    (j+r+1).choose r * (j+1) = (j+r).choose r * (j+r+1) := by
  have h := Nat.add_one_mul_choose_eq (j+r) j
  have h₁ := Nat.choose_symm (n := j+r) (k := r) (by omega)
  have h₂ := Nat.choose_symm (n := j+r+1) (k := r) (by omega)
  rw [show j+r-r=j by omega] at h₁
  rw [show j+r+1-r=j+1 by omega] at h₂
  rw [h₁,h₂,mul_comm (j+r+1)] at h
  exact h.symm

private lemma B_balance_step (j k r : ℕ) (h : j < k) :
    B (j+k+1+r) j (k+1) ≤ B (j+k+1+r) (j+1) k := by
  have hN₁ : j+k+1+r=j+(k+1)+r := by omega
  have hN₂ : j+k+1+r=(j+1)+k+r := by omega
  conv_lhs => rw [hN₁, B_choose]
  conv_rhs => rw [hN₂, B_choose]
  rw [show k+1+r=k+r+1 by omega, show j+1+r=j+r+1 by omega]
  apply le_of_mul_le_mul_right (a := (j+1)*(k+1)) _ (by positivity)
  calc
    _ = ((j+r).choose r * (k+r).choose r) * ((j+1)*(k+r+1)) := by
      calc
        _ = ((j+r).choose r * (j+1)) * ((k+r+1).choose r * (k+1)) := by ring
        _ = _ := by rw [shift_choose]; ring
    _ ≤ ((j+r).choose r * (k+r).choose r) * ((j+r+1)*(k+1)) := by
      apply Nat.mul_le_mul_left
      nlinarith [Nat.mul_le_mul_left r h.le]
    _ = _ := by
      calc
        _ = ((j+r).choose r * (j+r+1)) * ((k+r).choose r * (k+1)) := by ring
        _ = _ := by rw [← shift_choose j r]; ring

private lemma B_balance (n j k : ℕ) (h : j+k ≤ n) :
    B n j k ≤ B n ((j+k)/2) ((j+k+1)/2) := by
  suffices ∀ d : ℕ, ∀ j k, k-j = d → j ≤ k → j+k ≤ n →
      B n j k ≤ B n ((j+k)/2) ((j+k+1)/2) by
    by_cases hj : j ≤ k
    · exact this _ j k rfl hj h
    · rw [B_swap n j k]
      simpa only [add_comm j k] using this _ k j rfl (by omega) (by omega)
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro j k hd hj hk
    by_cases hclose : k ≤ j+1
    · have he₁ : (j+k)/2=j := by omega
      have he₂ : (j+k+1)/2=k := by omega
      rw [he₁, he₂]
    · let t := n - (j+k)
      have hn : n=j+(k-1)+1+t := by dsimp [t]; omega
      have step : B n j k ≤ B n (j+1) (k-1) := by
        have hstep := B_balance_step j (k-1) t (by omega)
        rw [← hn, show k-1+1=k by omega] at hstep
        exact hstep
      have hstep := ih ((k-1)-(j+1)) (by omega) (j+1) (k-1) rfl
        (by omega) (by omega)
      rw [show j+1+(k-1)=j+k by omega] at hstep
      exact step.trans hstep

private def C (n t : ℕ) : ℕ := B n (t/2) ((t+1)/2)

private lemma C_step (n t : ℕ) (ht : t < n) :
    C n (t+1) * ((n-t/2)*(t/2+1)) = C n t * (n-t)^2 := by
  let j := t/2
  have hj : t=2*j ∨ t=2*j+1 := by dsimp [j]; omega
  have hsub : 2*j+1 ≤ n := by omega
  let r := n-(2*j+1)
  have hn : n = 2*j+1+r := by dsimp [r]; omega
  have hs₁ := Nat.add_one_mul_choose_eq (j+r) j
  have hs₂ : (j+r+1).choose j*(r+1) = (j+r+1)*(j+r).choose j := by
    have h := Nat.add_one_mul_choose_eq (j+r) r
    have hc₁ := Nat.choose_symm (n := j+r) (k := r) (by omega)
    have hc₂ := Nat.choose_symm (n := j+r+1) (k := r+1) (by omega)
    rw [show j+r-r=j by omega] at hc₁
    rw [show j+r+1-(r+1)=j by omega] at hc₂
    rwa [← hc₁, ← hc₂, eq_comm] at h
  have hs₃ := Nat.choose_succ_right_eq (j+r) j
  rw [show j+r-j=r by omega] at hs₃
  rcases hj with he | ho
  · have h₁ : (t+1)/2=j := by omega
    have h₂ : (t+1+1)/2=j+1 := by omega
    have h₃ : n-j=j+r+1 := by omega
    have h₄ : n-(j+1)=j+r := by omega
    have h₅ : n-t=r+1 := by omega
    unfold C B
    change _ * ((n-j)*(j+1)) = _
    rw [h₁,h₂,h₃,h₄,h₅]
    calc
      _ = ((j+r+1).choose (j+1)*(j+1)) * ((j+r+1)*(j+r).choose j) := by ring
      _ = _ := by rw [← hs₁, ← hs₂]; ring
  · have h₁ : (t+1)/2=j+1 := by omega
    have h₂ : (t+1+1)/2=j+1 := by omega
    have h₃ : n-j=j+r+1 := by omega
    have h₄ : n-(j+1)=j+r := by omega
    have h₅ : n-t=r := by omega
    unfold C B
    change _ * ((n-j)*(j+1)) = _
    rw [h₁,h₂,h₃,h₄,h₅]
    apply Nat.eq_of_mul_eq_mul_right (m := j+1) (by omega)
    calc
      _ = ((j+r).choose (j+1)*(j+1))^2 * (j+r+1) := by ring
      _ = ((j+r).choose j*r)^2 * (j+r+1) := by rw [hs₃]
      _ = ((j+r+1)*(j+r).choose j) * ((j+r).choose j*r^2) := by ring
      _ = _ := by rw [hs₁]; ring

private lemma denom_le (n a b : ℕ) (hab : a ≤ b) (hb : 2*b ≤ n) :
    (n-a)*(a+1) ≤ (n-b)*(b+1) := by
  by_cases h : a=b
  · simp [h]
  have haf : a ≤ n := by omega
  have hbf : b ≤ n := by omega
  have hdiff : 0 ≤ ((b:ℤ)-(a:ℤ)) * ((n:ℤ)-a-b-1) := by
    apply mul_nonneg <;> omega
  zify [haf,hbf]
  nlinarith

private lemma C_max (n j : ℕ) (hjn : 2*j+2 ≤ n)
    (hlo : (n-j)*(j+1) < (n-2*j)^2)
    (hhi : (n-(2*j+1))^2 < (n-j)*(j+1)) :
    ∀ t ≤ n, C n t ≤ B n j (j+1) := by
  have hcenter : C n (2*j+1) = B n j (j+1) := by
    unfold C
    rw [show (2*j+1)/2=j by omega, show (2*j+1+1)/2=j+1 by omega]
  rw [← hcenter]
  have hleft : MonotoneOn (C n) (Set.Iic (2*j+1)) := by
    apply monotoneOn_of_le_add_one Set.ordConnected_Iic
    intro t _ _ ht
    have ht' : t ≤ 2*j := by simpa using ht
    have hn : t < n := by omega
    have hd := denom_le n (t/2) j (by omega) (by omega)
    have hs : (n-2*j)^2 ≤ (n-t)^2 := by gcongr
    apply le_of_mul_le_mul_right (a := (n-t/2)*(t/2+1)) _ (Nat.mul_pos (by omega) (by omega))
    rw [C_step n t hn]
    exact Nat.mul_le_mul_left _ (hd.trans (hlo.le.trans hs))
  have hright : AntitoneOn (C n) (Set.Icc (2*j+1) n) := by
    apply antitoneOn_of_add_one_le Set.ordConnected_Icc
    intro t _ hlo' hhi'
    have ht : 2*j+1 ≤ t := hlo'.1
    have ht' : t+1 ≤ n := hhi'.2
    have hn : t < n := by omega
    have hd := denom_le n j (t/2) (by omega) (by omega)
    have hs : (n-t)^2 ≤ (n-(2*j+1))^2 := by gcongr
    apply le_of_mul_le_mul_right (a := (n-t/2)*(t/2+1)) _ (Nat.mul_pos (by omega) (by omega))
    rw [C_step n t hn]
    exact Nat.mul_le_mul_left _ (hs.trans (hhi.le.trans hd))
  intro t ht
  by_cases hl : t ≤ 2*j+1
  · exact hleft (Set.mem_Iic.mpr hl) (Set.mem_Iic.mpr le_rfl) hl
  · exact hright ⟨le_rfl,by omega⟩ ⟨by omega,ht⟩ (by omega)

private lemma B_not_square (n j : ℕ) (hj : 2*j+2 ≤ n)
    (hlo : (n-j)*(j+1) < (n-2*j)^2)
    (hhi : (n-(2*j+1))^2 < (n-j)*(j+1)) :
    ¬ IsSquare (B n j (j+1)) := by
  intro h
  let d := n-(2*j+1)
  let x := n-j
  let y := j+1
  let b := (n-(j+1)).choose j
  have hb : 0 < b := Nat.choose_pos (by omega)
  have hx : n-(j+1)+1 = n-j := by omega
  have he : B n j (j+1)*y = b^2*x := by
    have hh := Nat.add_one_mul_choose_eq (n-(j+1)) j
    rw [hx] at hh
    unfold B
    change b * (n-j).choose (j+1) * (j+1) = _
    rw [mul_assoc, ← hh]
    dsimp [x]
    ring
  obtain ⟨w, hw⟩ := h
  have he' : (w:ℚ)^2*(y:ℚ) = (b:ℚ)^2*(x:ℚ) := by
    rw [hw] at he
    exact_mod_cast (by simpa [pow_two] using he : w^2*y=b^2*x)
  have hbQ : (b:ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hs : IsSquare (x*y) := by
    rw [← Rat.isSquare_natCast_iff, Nat.cast_mul]
    refine ⟨(w:ℚ)*y/b, ?_⟩
    field_simp
    linear_combination -(y:ℚ)*he'
  obtain ⟨u, hu⟩ := hs
  have hsh : x*y = u^2 := by simpa [pow_two] using hu
  have hd : n-2*j=d+1 := by dsimp [d]; omega
  change x*y < (n-2*j)^2 at hlo
  change d^2 < x*y at hhi
  rw [hsh,hd] at hlo
  rw [hsh] at hhi
  have hu₁ : d < u := by
    by_contra! hbad
    exact (not_le_of_gt hhi) (by gcongr)
  have hu₂ : u < d+1 := by
    by_contra! hbad
    exact (not_le_of_gt hlo) (by gcongr)
  omega

theorem result (n : ℕ) (hn : InA399306 n) : ¬ IsSquare (M n) := by
  rcases hn with ⟨S, ⟨hsum,hcon,h02⟩, hpat⟩
  obtain ⟨hn,y,hy₀,hy₁⟩ := lucas_proxy n S hsum hcon h02 hpat
  obtain ⟨j,hjn,hlo,hhi⟩ := threshold n y hn hy₀ hy₁
  have hmax := C_max n j hjn hlo hhi
  have he : M n = B n j (j+1) := by
    apply le_antisymm
    · unfold M
      apply Finset.sup_le
      rintro ⟨a,b⟩ hp
      simp only [mem_filter,mem_product,mem_range] at hp
      rcases hp with ⟨⟨ha,hb⟩,hle⟩
      have hjk : b+(n-a) ≤ n := by omega
      have h₁ := B_balance n b (n-a) hjk
      have h₂ := hmax (b+(n-a)) hjk
      have h₃ := h₁.trans h₂
      simpa [B,show n-(n-a)=a by omega] using h₃
    · unfold M
      have hm : (n-(j+1),j) ∈
          ((range (n+1)) ×ˢ (range (n+1))).filter (fun p : ℕ × ℕ => p.2 ≤ p.1) := by
        simp only [mem_filter,mem_product,mem_range]
        omega
      have := le_sup (f := fun p : ℕ × ℕ => Nat.choose p.1 p.2 * Nat.choose (n-p.2) (n-p.1)) hm
      simpa [B,show n-(n-(j+1))=j+1 by omega] using this
  rw [he]
  exact B_not_square n j hjn hlo hhi

end Scout399306

/-- Lucas-odd indices have a nonsquare binomial-product maximum. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a399306.main := Scout399306.result
