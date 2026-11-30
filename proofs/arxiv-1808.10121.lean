import OMAStatements.S_arxiv_1808_10121
import Mathlib

open Filter MeasureTheory
open scoped ENNReal Topology

namespace ScoutStairsCore

/-- Remaining above levels indexed by each deterministic block outside a summable
family of exceptional events implies almost-sure escape. -/
theorem blocks_escape {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T : ℕ → ℕ) (hT : StrictMono T) (X : ℕ → Ω → ℕ)
    (hs : (∑' k, μ {ω | ∃ t, T k ≤ t ∧ t < T (k+1) ∧ X t ω < k}) ≠ ∞) :
    ∀ᵐ ω ∂μ, Tendsto (fun t => X t ω) atTop atTop := by
  have h := ae_finite_setOfPred_mem hs
  filter_upwards [h] with ω hf
  have hbounded : BddAbove {k | ω ∈ {ω | ∃ t, T k ≤ t ∧ t < T (k+1) ∧ X t ω < k}} :=
    hf.bddAbove
  obtain ⟨K, hK⟩ := hbounded
  apply tendsto_atTop.2
  intro m
  let j := max m (K+1)
  refine eventually_atTop.2 ⟨T j, fun t ht => ?_⟩
  have hfnd : ∃ n, t < T n := ⟨t+1, by
    have hg : t+1 ≤ T (t+1) := hT.id_le (t+1)
    omega⟩
  have hfind := Nat.find_spec hfnd
  have hj : j < Nat.find hfnd := by
    by_contra! hbad
    exact (not_lt_of_ge (ht.trans' (show T (Nat.find hfnd) ≤ T j from hT.monotone hbad))) hfind
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hfnd ≠ 0 by omega)
  have hleft : T n ≤ t := le_of_not_gt (Nat.find_min hfnd (show n < Nat.find hfnd by omega))
  have hright : t < T (n+1) := by simpa only [hn] using hfind
  by_contra! hbad
  have hnK : K < n := by
    have h' : K+1 ≤ j := le_max_right _ _
    omega
  have hnm : m ≤ n := by
    have h' : m ≤ j := le_max_left _ _
    omega
  exact (not_le_of_gt hnK) (hK (show n ∈ _ from ⟨t,hleft,hright,hbad.trans_le hnm⟩))

noncomputable def weight (x : ℕ) : ℝ := 1 / ((x / 2 + 1 : ℕ) : ℝ) ^ 2
noncomputable def upFrac (x : ℕ) : ℝ := weight (x+1) / (weight x+weight (x+1))
noncomputable def downFrac (x : ℕ) : ℝ := if x=0 then 0 else weight (x-1)/(weight x+weight (x-1))
noncomputable def up (a : ℝ) (x : ℕ) : ℝ := (1/2+4/a)*upFrac x
noncomputable def down (a : ℝ) (x : ℕ) : ℝ := (1/2-4/a)*downFrac x

private lemma weight_pos (x : ℕ) : 0 < weight x := by
  unfold weight
  positivity

lemma acceptance_bounds (x : ℕ) :
    let j := ((x/2+1 : ℕ) : ℝ)
    1/5 ≤ upFrac x ∧ 1/2-1/(2*j) ≤ upFrac x ∧ downFrac x ≤ 1/2+1/j := by
  let j := ((x/2+1 : ℕ) : ℝ)
  have hj : 1 ≤ j := by dsimp [j]; exact_mod_cast (show 1 ≤ x/2+1 by omega)
  have hjp : 0 < j := by linarith
  have hb : (x+1)/2+1 = x/2+1 ∨ (x+1)/2+1 = x/2+1+1 := by omega
  have hd : (x-1)/2+1 = x/2+1 ∨ (x-1)/2+1 = x/2 := by omega
  have hJup (k : ℝ) (hk : 0 < k) :
      (1/k^2)/(1/j^2+1/k^2) = j^2/(j^2+k^2) := by field_simp; ring
  have hJdown (k : ℝ) (hk : 0 < k) :
      (1/k^2)/(1/j^2+1/k^2) = j^2/(j^2+k^2) := hJup k hk
  have hr : 0 < j^2 + (j+1)^2 := by positivity
  have hL : 1/5 ≤ j^2 / (j^2 + (j+1)^2) := by
    apply (le_div_iff₀ hr).2
    have h := mul_nonneg (sub_nonneg.mpr hj) (show 0 ≤ 3*j+1 by linarith)
    nlinarith
  have hU : 1/2-1/(2*j) ≤ j^2 / (j^2 + (j+1)^2) := by
    apply (le_div_iff₀ hr).2
    apply (mul_le_mul_iff_right₀ (show 0 < 2*j by positivity)).1
    field_simp
    nlinarith
  have hp : 0 < j^2 + (j-1)^2 := by positivity
  have hdU : j^2/(j^2+(j-1)^2) ≤ 1/2+1/j := by
    apply (div_le_iff₀ hp).2
    apply (mul_le_mul_iff_right₀ hjp).1
    field_simp
    have h := sq_nonneg (j-1)
    nlinarith
  change 1/5 ≤ upFrac x ∧ 1/2-1/(2*j) ≤ upFrac x ∧ downFrac x ≤ 1/2+1/j
  have hop : upFrac x = 1/2 ∨ upFrac x = j^2/(j^2+(j+1)^2) := by
    rcases hb with h | h
    · left
      simp only [upFrac, weight, h]
      change (1/j^2)/(1/j^2+1/j^2) = 1/2
      field_simp
      ring
    · right
      simp only [upFrac, weight, h, Nat.cast_add, Nat.cast_one]
      simpa [j, Nat.cast_add] using hJup (j+1) (by linarith)
  have hdo : downFrac x ≤ 1/2+1/j := by
    unfold downFrac
    split
    · positivity
    · rcases hd with h | h
      · simp only [weight, h]
        change (1/j^2)/(1/j^2+1/j^2) ≤ 1/2+1/j
        have he : (1/j^2)/(1/j^2+1/j^2) = 1/2 := by field_simp; ring
        rw [he]
        have hpos : 0 ≤ 1/j := by positivity
        linarith
      · have hx : 1 ≤ x/2 := by omega
        have hx' : 1 ≤ ((x/2 : ℕ) : ℝ) := by exact_mod_cast hx
        have he : ((x/2 : ℕ) : ℝ) = j-1 := by
          dsimp [j]
          push_cast
          ring
        simp only [weight, h, he]
        change (1/(j-1)^2)/(1/j^2+1/(j-1)^2) ≤ _
        rw [hJdown _ (by linarith)]
        exact hdU
  rcases hop with hh | hh
  · rw [hh]
    have hpos : 0 ≤ 1/(2*j) := by positivity
    exact ⟨by norm_num, by linarith, hdo⟩
  · rw [hh]
    exact ⟨hL,hU,hdo⟩

lemma high_up_lower {a : ℕ} (ha : 8 ≤ a) (x : ℕ) :
    1/10 ≤ up (a : ℝ) x := by
  have ha0 : 0 < (a : ℝ) := by positivity
  have hab := (acceptance_bounds x).1
  unfold up
  apply le_trans (b := (1/2+4/(a:ℝ)) * (1/5))
  · have hx : 0 ≤ 4 / (a : ℝ) := by positivity
    linarith
  · exact mul_le_mul_of_nonneg_left hab (by positivity)

lemma high_tail {a x : ℕ} (ha : 8 ≤ a) (hx : 4*a ≤ x) :
    1/4+1/(a : ℝ) ≤ up (a:ℝ) x ∧ down (a:ℝ) x ≤ 1/4-1/(a:ℝ) := by
  let j := ((x/2+1 : ℕ) : ℝ)
  have hj : 2 * (a : ℝ) ≤ j := by dsimp [j]; exact_mod_cast (show 2*a ≤ x/2+1 by omega)
  have ha8 : (8 : ℝ) ≤ a := by exact_mod_cast ha
  have ha0 : 0 < (a : ℝ) := by linarith
  have hj0 : 0 < j := by linarith
  have h4 : 4 / (a : ℝ) ≤ 1/2 := (div_le_iff₀ ha0).2 (by linarith)
  have hp := (acceptance_bounds x).2.1
  have hq := (acceptance_bounds x).2.2
  change 1/2-1/(2*j) ≤ upFrac x at hp
  change downFrac x ≤ 1/2+1/j at hq
  have hinv : 1/j ≤ 1/(2 * (a:ℝ)) := one_div_le_one_div_of_le (by positivity) hj
  have hinv' : 1/(2*j) ≤ 1/(a:ℝ) :=
    one_div_le_one_div_of_le ha0 (by linarith)
  have mulp := mul_le_mul_of_nonneg_left hp (show 0 ≤ 1/2+4/(a:ℝ) by positivity)
  have mulq := mul_le_mul_of_nonneg_left hq (show 0 ≤ 1/2-4/(a:ℝ) by linarith)
  have mp := mul_le_mul_of_nonneg_right (show 1/2+4/(a:ℝ) ≤ 1 by linarith)
    (show 0 ≤ 1/(2*j) by positivity)
  have h4pos : 0 ≤ 4 / (a : ℝ) := by positivity
  have mq := mul_le_mul_of_nonneg_right (show 1/2-4/(a:ℝ) ≤ 1 by linarith)
    (show 0 ≤ 1/j by positivity)
  have hm : 1/(2*(a:ℝ)) ≤ 1/(a:ℝ) := one_div_le_one_div_of_le ha0 (by linarith)
  unfold up down
  constructor
  · nlinarith only [mulp, mp, hinv', show 4/(a:ℝ) = 4*(1/(a:ℝ)) by ring]
  · nlinarith only [mulq, mq, hinv, hm, show 4/(a:ℝ) = 4*(1/(a:ℝ)) by ring]

end ScoutStairsCore

namespace ScoutStairsCore

/-- Conditional expectation after one skip-free step with holding. -/
noncomputable def stepMean (p q f : ℕ → ℝ) (x : ℕ) : ℝ :=
  p x * f (x+1) + q x * f (x-1) + (1-p x-q x) * f x

/-- Recursion for the probability of reaching a lower barrier within a finite horizon. -/
noncomputable def hitBy (p q : ℕ → ℝ) (b : ℕ) : ℕ → ℕ → ℝ
  | 0, x => if x ≤ b then 1 else 0
  | n+1, x => if x ≤ b then 1 else stepMean p q (hitBy p q b n) x

private lemma stepMean_mono {p q f g : ℕ → ℝ} {x : ℕ}
    (hp : 0 ≤ p x) (hq : 0 ≤ q x) (hs : p x+q x ≤ 1)
    (h : ∀ y, f y ≤ g y) :
    stepMean p q f x ≤ stepMean p q g x := by
  unfold stepMean
  exact add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left (h _) hp) (mul_le_mul_of_nonneg_left (h _) hq))
    (mul_le_mul_of_nonneg_left (h _) (by linarith only [hs]))

theorem hitBy_le_geometric (p q : ℕ → ℝ) (b : ℕ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hs : ∀ x, p x+q x ≤ 1)
    {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hle : Q ≤ P)
    (hup : ∀ x > b, P ≤ p x) (hdn : ∀ x > b, q x ≤ Q) :
    ∀ n x : ℕ, hitBy p q b n x ≤ (Q/P)^(x-b) := by
  let r := Q/P
  have hr : 0 < r := div_pos hQ hP
  have hr1 : r ≤ 1 := (div_le_iff₀ hP).2 (by simpa using hle)
  have hr_inv : 1 ≤ r⁻¹ := (one_le_inv₀ hr).2 hr1
  have hrQ : r*P = Q := by dsimp [r]; field_simp
  have hrI : Q*r⁻¹ = P := by
    rw [← hrQ]
    field_simp
  have step (x : ℕ) (hx : b < x) : stepMean p q (fun y => r^(y-b)) x ≤ r^(x-b) := by
    have hupm := mul_le_mul_of_nonpos_right (hup x hx) (sub_nonpos.mpr hr1)
    have hdqm := mul_le_mul_of_nonneg_right (hdn x hx) (sub_nonneg.mpr hr_inv)
    have hsum : p x*(r-1)+q x*(r⁻¹-1) ≤ 0 := by nlinarith only [hupm, hdqm, hrQ, hrI]
    have hsucc : r^(x+1-b) = r^(x-b)*r := by
      rw [show x+1-b=x-b+1 by omega,pow_succ]
    have hprev : r^(x-1-b) = r^(x-b)*r⁻¹ := by
      rw [show x-b=(x-1-b)+1 by omega, pow_succ, mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]
    calc
      _ = r^(x-b) * (1+p x*(r-1)+q x*(r⁻¹-1)) := by
        dsimp [stepMean]
        rw [hsucc,hprev]
        ring
      _ ≤ r^(x-b)*1 := by gcongr; linarith only [hsum]
      _ = r^(x-b) := mul_one _
  intro n
  induction n with
  | zero =>
      intro x
      by_cases hx : x ≤ b
      · simp [hitBy, hx, Nat.sub_eq_zero_of_le hx]
      · simpa [hitBy,hx] using pow_nonneg hr.le (x-b)
  | succ n ih =>
      intro x
      by_cases hx : x ≤ b
      · simp [hitBy, hx, Nat.sub_eq_zero_of_le hx]
      · simp only [hitBy, if_neg hx]
        exact (stepMean_mono (hp x) (hq x) (hs x) ih).trans (step x (by omega))

end ScoutStairsCore

namespace ScoutStairsCore

open ProbabilityTheory ProbabilityTheory.Kernel MeasureTheory Filter
open scoped ENNReal Topology

private lemma upFrac_range (x : ℕ) : 0 ≤ upFrac x ∧ upFrac x ≤ 1 := by
  have hx := weight_pos x
  have hy := weight_pos (x+1)
  have hp : 0 < weight x+weight (x+1) := by positivity
  exact ⟨by unfold upFrac; positivity, (div_le_one hp).2 (by linarith)⟩

private lemma downFrac_range (x : ℕ) : 0 ≤ downFrac x ∧ downFrac x ≤ 1 := by
  by_cases h : x=0
  · simp [downFrac, h]
  · rw [downFrac, if_neg h]
    have hx := weight_pos x
    have hy := weight_pos (x-1)
    have hp : 0 < weight x+weight (x-1) := by positivity
    exact ⟨by positivity, (div_le_one hp).2 (by linarith)⟩

lemma probabilities {a : ℝ} (ha : 8 ≤ a) (x : ℕ) :
    0 ≤ up a x ∧ 0 ≤ down a x ∧ up a x + down a x ≤ 1 := by
  have hpos : 0 < a := by linarith
  have h4 : 4 / a ≤ 1/2 := (div_le_iff₀ hpos).2 (by linarith)
  have hp : 0 ≤ 1/2+4/a := by positivity
  have hq : 0 ≤ 1/2-4/a := by linarith
  unfold up down
  refine ⟨mul_nonneg hp (upFrac_range x).1, mul_nonneg hq (downFrac_range x).1, ?_⟩
  have hb := mul_le_mul_of_nonneg_left (upFrac_range x).2 hp
  have hc := mul_le_mul_of_nonneg_left (downFrac_range x).2 hq
  linarith

noncomputable def row (a : ℝ) (x : ℕ) : Measure ℕ :=
  ENNReal.ofReal (up a x) • Measure.dirac (x+1) +
  ENNReal.ofReal (down a x) • Measure.dirac (x-1) +
  ENNReal.ofReal (1-up a x-down a x) • Measure.dirac x

lemma row_probability {a : ℝ} (ha : 8 ≤ a) (x : ℕ) :
    IsProbabilityMeasure (row a x) := by
  obtain ⟨hp,hq,hpq⟩ := probabilities ha x
  constructor
  simp only [row, Measure.add_apply, MeasurableSet.univ, Measure.smul_apply,
    Measure.dirac_apply_of_mem, Set.mem_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hp hq,
    ← ENNReal.ofReal_add (by linarith : 0 ≤ up a x + down a x) (by linarith)]
  rw [show up a x+down a x+(1-up a x-down a x)=1 by ring, ENNReal.ofReal_one]

noncomputable def transition (a : ℝ) (x y : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (if y=x then 1-up a x-down a x else
    if y=x+1 then up a x else if y+1=x then down a x else 0)

lemma row_singleton (a : ℝ) (x y : ℕ) :
    row a x {y} = transition a x y := by
  simp only [row, Measure.add_apply, MeasurableSet.singleton, Measure.smul_apply,
    Measure.dirac_apply', Set.indicator, Set.mem_singleton_iff, Pi.one_apply, smul_eq_mul,
    transition]
  by_cases hx : x=0
  · subst x
    by_cases he : y=0
    · subst y
      simp [down,downFrac]
    · by_cases h1 : y=1
      · subst y
        simp
      · simp [h1, Ne.symm h1, he, Ne.symm he, show y+1≠0 by omega]
  · by_cases he : y=x
    · subst y
      simp [show x+1 ≠ x by omega, show x-1 ≠ x by omega]
    · by_cases hup : y=x+1
      · subst y
        simp [show x-1≠x+1 by omega, show x+1≠x by omega]
      · have h : x-1=y ↔ y+1=x := by omega
        simp [he, Ne.symm he, hup, Ne.symm hup, h]
        split <;> simp
  
noncomputable def stairKernel (a : ℕ → ℝ) (t : ℕ) :
    Kernel (Finset.Iic t → ℕ) ℕ where
  toFun history := row (a (t+1)) (history ⟨t,Finset.mem_Iic.mpr le_rfl⟩)
  measurable' := by
    apply (measurable_of_countable (row (a (t+1)))).comp
    exact measurable_pi_apply (⟨t,Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic t)

lemma stairKernel_isMarkov (a : ℕ → ℝ) (ha : ∀ n, 8 ≤ a n) (t : ℕ) :
    IsMarkovKernel (stairKernel a t) where
  isProbabilityMeasure history := row_probability (ha (t+1)) (history ⟨t,Finset.mem_Iic.mpr le_rfl⟩)

noncomputable def pathMeasure (a : ℕ → ℝ) (ha : ∀ n, 8 ≤ a n) : Measure (ℕ → ℕ) :=
  letI : ∀ t, IsMarkovKernel (stairKernel a t) := stairKernel_isMarkov a ha
  trajMeasure (Measure.dirac 0) (stairKernel a)

lemma pathMeasure_probability (a : ℕ → ℝ) (ha : ∀ n, 8 ≤ a n) :
    IsProbabilityMeasure (pathMeasure a ha) := by
  letI : ∀ t, IsMarkovKernel (stairKernel a t) := stairKernel_isMarkov a ha
  unfold pathMeasure
  infer_instance

end ScoutStairsCore

namespace ScoutStairsCore

open ProbabilityTheory ProbabilityTheory.Kernel MeasureTheory Filter Preorder
open scoped ENNReal Topology


def history (n : ℕ) (x : ℕ → ℕ) : Set (ℕ → ℕ) :=
  {z | ∀ i ≤ n, z i = x i}

lemma history_eq_preimage (n : ℕ) (x : ℕ → ℕ) :
    history n x = ((Preorder.frestrictLe (π := fun _ : ℕ => ℕ)) n) ⁻¹' {(Preorder.frestrictLe (π := fun _ : ℕ => ℕ)) n x} := by
  ext z
  constructor
  · intro h
    change (Preorder.frestrictLe (π := fun _ : ℕ => ℕ)) n z = (Preorder.frestrictLe (π := fun _ : ℕ => ℕ)) n x
    ext j
    exact h j.1 (Finset.mem_Iic.mp j.2)
  · intro h i hi
    exact congrFun (show (Preorder.frestrictLe (π := fun _ : ℕ => ℕ)) n z = (Preorder.frestrictLe (π := fun _ : ℕ => ℕ)) n x from h)
      ⟨i, Finset.mem_Iic.mpr hi⟩

lemma history_succ_eq (n : ℕ) (x : ℕ → ℕ) :
    history (n+1) x = (fun z : ℕ → ℕ => ((Preorder.frestrictLe (π := fun _ : ℕ => ℕ)) n z,z (n+1))) ⁻¹'
      ({(Preorder.frestrictLe (π := fun _ : ℕ => ℕ)) n x} ×ˢ {x (n+1)}) := by
  ext z
  constructor
  · intro h
    have h₁ : z ∈ history n x := fun i hi => h i (by omega)
    have h₂ : z (n+1) = x (n+1) := h (n+1) le_rfl
    rw [history_eq_preimage] at h₁
    exact ⟨h₁,h₂⟩
  · intro h i hi
    by_cases he : i=n+1
    · subst i
      exact h.2
    · exact congrFun (show (Preorder.frestrictLe (π := fun _ : ℕ => ℕ)) n z = (Preorder.frestrictLe (π := fun _ : ℕ => ℕ)) n x from h.1)
        ⟨i, Finset.mem_Iic.mpr (by omega)⟩

theorem pathMeasure_history_succ (a : ℕ → ℝ) (ha : ∀ n, 8 ≤ a n) (n : ℕ) (x : ℕ → ℕ) :
    pathMeasure a ha (history (n+1) x) =
      pathMeasure a ha (history n x) * transition (a (n+1)) (x n) (x (n+1)) := by
  letI : ∀ t, IsMarkovKernel (stairKernel a t) := stairKernel_isMarkov a ha
  letI : IsProbabilityMeasure (pathMeasure a ha) := pathMeasure_probability a ha
  rw [history_succ_eq, ← Measure.map_apply (by fun_prop)
      ((MeasurableSet.singleton _).prod (MeasurableSet.singleton _))]
  have he : ((pathMeasure a ha).map ((Preorder.frestrictLe (π := fun _ : ℕ => ℕ)) n)) ⊗ₘ stairKernel a n =
      (pathMeasure a ha).map (fun x => ((Preorder.frestrictLe (π := fun _ : ℕ => ℕ)) n x,x (n+1))) :=
    map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
  rw [← he, Measure.compProd_apply_prod (MeasurableSet.singleton _) (MeasurableSet.singleton _),
    lintegral_singleton, Measure.map_apply (by fun_prop) (MeasurableSet.singleton _),
    ← history_eq_preimage, mul_comm]
  congr 1
  exact row_singleton (a (n+1)) (x n) (x (n+1))

theorem pathMeasure_history_zero (a : ℕ → ℝ) (ha : ∀ n, 8 ≤ a n) (x : ℕ → ℕ) :
    pathMeasure a ha (history 0 x) = if x 0 = 0 then 1 else 0 := by
  letI : ∀ t, IsMarkovKernel (stairKernel a t) := stairKernel_isMarkov a ha
  let history0 : Finset.Iic 0 → ℕ := fun _ => 0
  have hmap :
      (pathMeasure a ha).map ((Preorder.frestrictLe (π := fun _ : ℕ => ℕ)) 0) = Measure.dirac history0 := by
    unfold pathMeasure trajMeasure
    rw [Measure.map_dirac' (by fun_prop), Measure.dirac_bind (Kernel.measurable _),
      ← Kernel.map_apply _ (measurable_frestrictLe 0),
      traj_map_frestrictLe_of_le (show (0:ℕ) ≤ 0 by rfl)]
    exact rfl
  rw [history_eq_preimage, ← Measure.map_apply (by fun_prop)
    (MeasurableSet.singleton _), hmap, Measure.dirac_apply' _ (MeasurableSet.singleton _)]
  have hiff : history0 = (Preorder.frestrictLe (π := fun _ : ℕ => ℕ)) 0 x ↔ x 0 = 0 := by
    constructor
    · intro h
      exact (congrFun h (⟨0,Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic 0)).symm
    · intro h
      ext i
      have hi : i.1 = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp i.2)
      change 0 = x i.1
      rw [hi,h]
  simp [Set.indicator, hiff]

end ScoutStairsCore

namespace ScoutStairsCore

theorem pathMeasure_history (a : ℕ → ℝ) (ha : ∀ n, 8 ≤ a n) (x : ℕ → ℕ) (n : ℕ) :
    pathMeasure a ha (history n x) =
      if x 0 = 0 then
        ∏ i : Fin n, transition (a (i.val+1)) (x i.val) (x (i.val+1))
      else 0 := by
  induction n with
  | zero => simpa using pathMeasure_history_zero a ha x
  | succ n ih =>
      rw [pathMeasure_history_succ, ih, Fin.prod_univ_castSucc]
      by_cases h : x 0=0
      · simp only [if_pos h, Fin.val_castSucc, Fin.val_last]
      · simp [h]

theorem pathMeasure_cylinders (a : ℕ → ℝ) (ha : ∀ n, 8 ≤ a n)
    (n : ℕ) (segment : Fin (n+1) → ℕ) :
    pathMeasure a ha {path | ∀ i : Fin (n+1), path i.val=segment i} =
      if segment 0=0 then
        ∏ i : Fin n, transition (a (i.val+1)) (segment i.castSucc) (segment i.succ)
      else 0 := by
  let x := fun k => if hk : k≤n then segment ⟨k,Nat.lt_succ_iff.mpr hk⟩ else 0
  have hp : {path : ℕ → ℕ | ∀ i : Fin (n+1), path i.val=segment i} = history n x := by
    ext z
    constructor
    · intro h i hi
      change z i = x i
      rw [show x i = segment ⟨i,Nat.lt_succ_iff.mpr hi⟩ by simp [x,hi]]
      exact h ⟨i,Nat.lt_succ_iff.mpr hi⟩
    · intro h i
      have hi : i.val≤n := Nat.lt_succ_iff.mp i.isLt
      have he := h i.val hi
      simpa [x,hi] using he
  rw [hp,pathMeasure_history]
  have h0 : x 0=segment 0 := by simp [x]
  rw [h0]
  split
  · apply Finset.prod_congr rfl
    intro i _
    have hi := i.isLt
    simp only [x,dif_pos (show i.val≤n by omega),dif_pos (show i.val+1≤n by omega)]
    congr 2 <;> apply Fin.ext <;> rfl
  · rfl

end ScoutStairsCore

namespace ScoutStairsCore
open ProbabilityTheory ProbabilityTheory.Kernel MeasureTheory Filter Preorder
open scoped ENNReal Topology


/-- The three-atom transition computes the next-state expectation. -/
lemma integrate_row (a : ℝ) (ha : 8 ≤ a) (x : ℕ) (f : ℕ → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    (∫⁻ y, ENNReal.ofReal (f y) ∂row a x) = ENNReal.ofReal (stepMean (up a) (down a) f x) := by
  obtain ⟨hp,hq,hs⟩ := probabilities ha x
  have hk : 0 ≤ 1-up a x-down a x := by linarith
  have hfp := hf (x+1)
  have hfq := hf (x-1)
  have hfk := hf x
  simp only [row, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul, stepMean]
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul hp, ENNReal.ofReal_mul hq, ENNReal.ofReal_mul hk]

/-- Integrate a nonnegative function of the next state on an arbitrary measurable history event. -/
theorem integrate_step (a : ℕ → ℝ) (ha : ∀ n, 8 ≤ a n) (n : ℕ)
    (S : Set (Finset.Iic n → ℕ)) (hS : MeasurableSet S) (f : ℕ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∫⁻ z in ((Preorder.frestrictLe (π := fun _ : ℕ => ℕ)) n) ⁻¹' S, ENNReal.ofReal (f (z (n+1))) ∂pathMeasure a ha) =
    ∫⁻ z in ((Preorder.frestrictLe (π := fun _ : ℕ => ℕ)) n) ⁻¹' S, ENNReal.ofReal (stepMean (up (a (n+1))) (down (a (n+1))) f (z n))
      ∂pathMeasure a ha := by
  letI : ∀ t, IsMarkovKernel (stairKernel a t) := stairKernel_isMarkov a ha
  letI : IsProbabilityMeasure (pathMeasure a ha) := pathMeasure_probability a ha
  let μ := pathMeasure a ha
  have hg : Measurable (fun z : ℕ → ℕ => ((Preorder.frestrictLe (π := fun _ : ℕ => ℕ)) n z,z (n+1))) := by fun_prop
  have hm : Measurable ((Preorder.frestrictLe (π := fun _ : ℕ => ℕ)) n) := measurable_frestrictLe _
  let g := fun y : (Finset.Iic n → ℕ) × ℕ => S.indicator (fun _ => ENNReal.ofReal (f y.2)) y.1
  have hfg : Measurable g := by
    have hpos : Measurable (fun y : (Finset.Iic n → ℕ) × ℕ => ENNReal.ofReal (f y.2)) :=
      (measurable_of_countable (fun y : ℕ => ENNReal.ofReal (f y))).comp measurable_snd
    exact hpos.indicator (hS.preimage measurable_fst)
  have hmap : (μ.map ((Preorder.frestrictLe (π := fun _ : ℕ => ℕ)) n)) ⊗ₘ stairKernel a n =
      μ.map (fun z => ((Preorder.frestrictLe (π := fun _ : ℕ => ℕ)) n z,z (n+1))) :=
    map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
  have h₁ :
      (∫⁻ z in ((Preorder.frestrictLe (π := fun _ : ℕ => ℕ)) n) ⁻¹' S, ENNReal.ofReal (f (z (n+1))) ∂μ) =
        ∫⁻ y, g y ∂(μ.map (fun z => ((Preorder.frestrictLe (π := fun _ : ℕ => ℕ)) n z,z (n+1)))) := by
    rw [lintegral_map hfg hg, ← lintegral_indicator (hS.preimage hm)]
    rfl
  rw [h₁, ← hmap, Measure.lintegral_compProd hfg]
  have hi (h : Finset.Iic n → ℕ) :
      (∫⁻ y, g (h,y) ∂stairKernel a n h) =
        S.indicator (fun h => ENNReal.ofReal
          (stepMean (up (a (n+1))) (down (a (n+1))) f (h ⟨n,Finset.mem_Iic.mpr le_rfl⟩))) h := by
    by_cases hh : h ∈ S
    · simp only [g, Set.indicator_of_mem hh]
      exact integrate_row _ (ha _) _ f hf
    · simp [g, Set.indicator_of_notMem hh]
  simp_rw [hi]
  have hphi : Measurable (S.indicator (fun h : Finset.Iic n → ℕ => ENNReal.ofReal
        (stepMean (up (a (n+1))) (down (a (n+1))) f (h ⟨n,Finset.mem_Iic.mpr le_rfl⟩)))) :=
    ((measurable_of_countable (fun x : ℕ => ENNReal.ofReal
        (stepMean (up (a (n+1))) (down (a (n+1))) f x))).comp
      (measurable_pi_apply _)).indicator hS
  rw [lintegral_map hphi hm, ← lintegral_indicator (hS.preimage hm)]
  rfl

end ScoutStairsCore

namespace ScoutStairsCore

open ProbabilityTheory ProbabilityTheory.Kernel MeasureTheory Filter Preorder
open scoped ENNReal Topology


lemma hitBy_nonneg {a : ℝ} (ha : 8 ≤ a) (b : ℕ) :
    ∀ n x, 0 ≤ hitBy (up a) (down a) b n x := by
  intro n
  induction n with
  | zero => intro x; simp only [hitBy]; split <;> norm_num
  | succ n ih =>
    intro x
    unfold hitBy
    split
    · norm_num
    · obtain ⟨hp,hq,hs⟩ := probabilities ha x
      have hk : 0 ≤ 1-up a x-down a x := by linarith
      unfold stepMean
      have hp' := ih (x+1)
      have hq' := ih (x-1)
      have hk' := ih x
      positivity

def hitEvent (s b m : ℕ) : Set (ℕ → ℕ) := {z | ∃ j ≤ m, z (s+j) ≤ b}

lemma measurable_hitEvent (s b m : ℕ) : MeasurableSet (hitEvent s b m) := by
  have he : hitEvent s b m = ⋃ j : Fin (m+1), {z | z (s+j.val) ≤ b} := by
    ext z
    simp only [hitEvent, Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨j,hj,hz⟩
      exact ⟨⟨j,by omega⟩,hz⟩
    · rintro ⟨j,hz⟩
      exact ⟨j.val,by have := j.isLt; omega,hz⟩
  rw [he]
  exact MeasurableSet.iUnion fun j =>
    (show Measurable (fun z : ℕ → ℕ => z (s+j.val)) from measurable_pi_apply _)
      (MeasurableSet.of_discrete : MeasurableSet (Set.Iic b))

lemma hitEvent_zero (s b : ℕ) :
    hitEvent s b 0 = {z | z s ≤ b} := by
  ext z
  simp [hitEvent]

lemma hitEvent_succ (s b m : ℕ) :
    hitEvent s b (m+1) = {z | z s ≤ b} ∪ hitEvent (s+1) b m := by
  ext z
  simp only [hitEvent, Set.mem_setOf_eq, Set.mem_union]
  constructor
  · rintro ⟨j,hj,hz⟩
    cases j with
    | zero => exact Or.inl (by simpa using hz)
    | succ j => exact Or.inr ⟨j,by omega,by simpa [Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_comm 1 j] using hz⟩
  · rintro (hz | ⟨j,hj,hz⟩)
    · exact ⟨0,Nat.zero_le _,by simpa using hz⟩
    · exact ⟨j+1,by omega,by simpa [Nat.add_assoc,Nat.add_comm 1 j] using hz⟩

/-- Finite hitting probabilities for a block with a fixed parameter, integrated over a (Preorder.frestrictLe (π := fun _ : ℕ => ℕ)) event. -/
theorem measure_hitEvent (a : ℕ → ℝ) (ha : ∀ n, 8 ≤ a n) (c : ℝ) (hc : 8 ≤ c)
    (b m s : ℕ) (hconst : ∀ j : ℕ, s < j → j ≤ s + m → a j = c)
    (S : Set (Finset.Iic s → ℕ)) (hS : MeasurableSet S) :
    pathMeasure a ha (((Preorder.frestrictLe (π := fun _ : ℕ => ℕ)) s) ⁻¹' S ∩ hitEvent s b m) =
      ∫⁻ z in ((Preorder.frestrictLe (π := fun _ : ℕ => ℕ)) s) ⁻¹' S, ENNReal.ofReal (hitBy (up c) (down c) b m (z s))
        ∂ pathMeasure a ha := by
  induction m generalizing s with
  | zero =>
    let μ := pathMeasure a ha
    have hm : MeasurableSet {z : ℕ→ℕ | z s ≤ b} :=
      (show Measurable (fun z : ℕ → ℕ => z s) from measurable_pi_apply _)
        (MeasurableSet.of_discrete : MeasurableSet (Set.Iic b))
    rw [hitEvent_zero]
    change μ _ = _
    have he : (fun z : ℕ→ℕ => ENNReal.ofReal (hitBy (up c) (down c) b 0 (z s))) =
        {z : ℕ→ℕ | z s ≤ b}.indicator 1 := by
      funext z
      by_cases h : z s ≤ b <;> simp [hitBy, Set.indicator,h]
    rw [he, lintegral_indicator hm]
    change μ _ = ∫⁻ _ in {z : ℕ → ℕ | z s ≤ b}, (1 : ℝ≥0∞) ∂(μ.restrict (((Preorder.frestrictLe (π := fun _ : ℕ => ℕ)) s) ⁻¹' S))
    rw [MeasureTheory.setLIntegral_const, one_mul, Measure.restrict_apply hm, Set.inter_comm]
  | succ m ih =>
    let μ := pathMeasure a ha
    let H : Set (ℕ→ℕ) := ((Preorder.frestrictLe (π := fun _ : ℕ => ℕ)) s) ⁻¹' S
    let A : Set (ℕ→ℕ) := {z | z s ≤ b}
    let V : Set (Finset.Iic s → ℕ) := S \ {v | v ⟨s,Finset.mem_Iic.mpr le_rfl⟩ ≤ b}
    have mH : MeasurableSet H := hS.preimage (measurable_frestrictLe _)
    have mA : MeasurableSet A :=
      (show Measurable (fun z : ℕ → ℕ => z s) from measurable_pi_apply _)
        (MeasurableSet.of_discrete : MeasurableSet (Set.Iic b))
    have mV : MeasurableSet V := hS.diff
      ((show Measurable (fun v : Finset.Iic s → ℕ => v ⟨s,Finset.mem_Iic.mpr le_rfl⟩)
          from measurable_pi_apply _)
        (MeasurableSet.of_discrete : MeasurableSet (Set.Iic b)))
    have hV : ((Preorder.frestrictLe (π := fun _ : ℕ => ℕ)) s) ⁻¹' V = H \ A := rfl
    let W : Set (Finset.Iic (s+1) → ℕ) := (Preorder.frestrictLe₂ (π := fun _ : ℕ => ℕ) (Nat.le_succ s)) ⁻¹' V
    have mW : MeasurableSet W := mV.preimage (measurable_frestrictLe₂ _)
    have hW : ((Preorder.frestrictLe (π := fun _ : ℕ => ℕ)) (s+1)) ⁻¹' W = H \ A := rfl
    have hrec := ih (s+1) (fun j h₁ h₂ => hconst j (by omega) (by omega)) W mW
    rw [hW] at hrec
    have hs₁ : a (s+1) = c := hconst _ (by omega) (by omega)
    have hint := integrate_step a ha s V mV (hitBy (up c) (down c) b m) (hitBy_nonneg hc b m)
    rw [hV,hs₁] at hint
    change μ (H ∩ hitEvent s b (m+1)) = _
    rw [hitEvent_succ]
    have hpart : H ∩ (A ∪ hitEvent (s+1) b m) =
        (H ∩ A) ∪ ((H \ A) ∩ hitEvent (s+1) b m) := by
      ext z
      simp only [Set.mem_inter_iff,Set.mem_union,Set.mem_diff]
      tauto
    have hd₁ : Disjoint (H ∩ A) ((H\A) ∩ hitEvent (s+1) b m) := by
      refine Set.disjoint_left.2 fun z hz hy => hy.1.2 hz.2
    rw [hpart, measure_union hd₁ ((mH.diff mA).inter (measurable_hitEvent _ _ _)),hrec,hint]
    have hsplit : H = (H ∩ A) ∪ (H\A) := by ext z; simp
    have hd₂ : Disjoint (H ∩ A) (H\A) :=
      Set.disjoint_left.2 fun _ hz hy => hy.2 hz.2
    have hv₁ :
        (∫⁻ z in (H ∩ A), ENNReal.ofReal (hitBy (up c) (down c) b (m+1) (z s)) ∂μ) =
        μ (H ∩ A) := by
      rw [setLIntegral_congr_fun (mH.inter mA) (g := fun _ => 1),lintegral_one,Measure.restrict_apply_univ]
      intro z hz
      simp [hitBy,show z s ≤ b from hz.2]
    have hv₂ :
        (∫⁻ z in (H\A), ENNReal.ofReal (hitBy (up c) (down c) b (m+1) (z s)) ∂μ) =
        ∫⁻ z in (H\A), ENNReal.ofReal (stepMean (up c) (down c) (hitBy (up c) (down c) b m) (z s)) ∂μ := by
      apply setLIntegral_congr_fun (mH.diff mA)
      intro z hz
      exact congrArg ENNReal.ofReal (by simp [hitBy,show ¬ z s ≤ b from hz.2])
    change _ = ∫⁻ z in H, _ ∂μ
    conv_rhs => rw [hsplit]
    rw [lintegral_union (mH.diff mA) hd₂,hv₁,hv₂]

end ScoutStairsCore

namespace ScoutStairsCore
open ProbabilityTheory ProbabilityTheory.Kernel MeasureTheory Filter Preorder
open scoped ENNReal Topology


lemma measure_geometric_hit (a : ℕ → ℝ) (ha : ∀ n, 8 ≤ a n) (c : ℕ) (hc : 8 ≤ c)
    (b L m s : ℕ) (hb : 4*c ≤ b) (hL : b ≤ L) (hconst : ∀ j : ℕ, s < j → j ≤ s+m → a j = c)
    (S : Set (Finset.Iic s → ℕ)) (hS : MeasurableSet S)
    (hhigh : ∀ z ∈ ((Preorder.frestrictLe (π := fun _ : ℕ => ℕ)) s) ⁻¹' S, L ≤ z s) :
    pathMeasure a ha (((Preorder.frestrictLe (π := fun _ : ℕ => ℕ)) s) ⁻¹' S ∩ hitEvent s b m) ≤
      ENNReal.ofReal ((((c:ℝ)-4)/((c:ℝ)+4))^(L-b)) * pathMeasure a ha (((Preorder.frestrictLe (π := fun _ : ℕ => ℕ)) s) ⁻¹' S) := by
  have hc8 : (8 : ℝ) ≤ c := by exact_mod_cast hc
  rw [measure_hitEvent a ha (c : ℝ) hc8 b m s hconst S hS]
  rw [← MeasureTheory.setLIntegral_const]
  have hcr : 0 < (c:ℝ) := by positivity
  have hP : 0 < 1/4 + 1/(c:ℝ) := by positivity
  have hQ : 0 < 1/4 - 1/(c:ℝ) := by
    have h1 : 1/(c:ℝ) < 1/4 := (div_lt_iff₀ hcr).2 (by linarith)
    linarith
  have hle : 1/4 - 1/(c:ℝ) ≤ 1/4 + 1/(c:ℝ) := by
    have h1 : 0 ≤ 1/(c:ℝ) := by positivity
    linarith
  have ht := hitBy_le_geometric (up c) (down c) b
      (fun x => (probabilities hc8 x).1) (fun x => (probabilities hc8 x).2.1)
      (fun x => (probabilities hc8 x).2.2) hP hQ hle
      (fun x hx => (high_tail hc (show 4*c ≤ x by omega)).1)
      (fun x hx => (high_tail hc (show 4*c ≤ x by omega)).2)
  have hratio : (1/4-1/(c:ℝ))/(1/4+1/(c:ℝ)) = ((c:ℝ)-4)/((c:ℝ)+4) := by
    field_simp
  rw [hratio] at ht
  apply setLIntegral_mono' (hS.preimage (measurable_frestrictLe _))
  intro z hz
  refine ENNReal.ofReal_le_ofReal ((ht m (z s)).trans ?_)
  have hr0 : 0 ≤ ((c:ℝ)-4)/((c:ℝ)+4) := by
    exact div_nonneg (by linarith) (by positivity)
  have hr1 : ((c:ℝ)-4)/((c:ℝ)+4) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  exact pow_le_pow_of_le_one hr0 hr1 (Nat.sub_le_sub_right (hhigh z hz) b)

end ScoutStairsCore

namespace ScoutStairsCore
open ProbabilityTheory ProbabilityTheory.Kernel MeasureTheory Filter Preorder
open scoped ENNReal Topology


lemma global_up_lower {a : ℝ} (ha : 8 ≤ a) (x : ℕ) : 1/10 ≤ up a x := by
  have ha0 : 0 < a := by linarith
  have hab := (acceptance_bounds x).1
  unfold up
  apply le_trans (b := (1/2+4/a) * (1/5))
  · have hx : 0 ≤ 4/a := by positivity
    linarith
  · exact mul_le_mul_of_nonneg_left hab (by positivity)

/-- From any history event, a trial of length R ends at least R with
probability at least its mass times (1/10)^R. -/
lemma reach_trial (a : ℕ → ℝ) (ha : ∀ n, 8 ≤ a n) (s R : ℕ)
    (S : Set (Finset.Iic s → ℕ)) (hS : MeasurableSet S) :
    (ENNReal.ofReal (1 / 10 : ℝ))^R * pathMeasure a ha (((Preorder.frestrictLe (π := fun _ : ℕ => ℕ)) s) ⁻¹' S) ≤
      pathMeasure a ha (((Preorder.frestrictLe (π := fun _ : ℕ => ℕ)) s) ⁻¹' S ∩ {z | R ≤ z (s+R)}) := by
  let μ := pathMeasure a ha
  let H : Set (ℕ→ℕ) := ((Preorder.frestrictLe (π := fun _ : ℕ => ℕ)) s) ⁻¹' S
  induction R with
  | zero => simp
  | succ R ih =>
    let n := s+R
    let S' : Set (Finset.Iic n → ℕ) :=
      (Preorder.frestrictLe₂ (π := fun _ : ℕ => ℕ) (show s ≤ n by omega)) ⁻¹' S ∩
        {h | R ≤ h ⟨n,Finset.mem_Iic.mpr le_rfl⟩}
    let H' : Set (ℕ→ℕ) := ((Preorder.frestrictLe (π := fun _ : ℕ => ℕ)) n) ⁻¹' S'
    let A : Set (ℕ→ℕ) := {z | R+1 ≤ z (n+1)}
    have hH' : H' = H ∩ {z | R ≤ z (s+R)} := rfl
    have hS' : MeasurableSet S' := by
      apply (hS.preimage (measurable_frestrictLe₂ _)).inter
      exact (show Measurable (fun h : Finset.Iic n → ℕ => h ⟨n,Finset.mem_Iic.mpr le_rfl⟩)
          from measurable_pi_apply _) (MeasurableSet.of_discrete : MeasurableSet (Set.Ici R))
    have hA : MeasurableSet A :=
      (show Measurable (fun z : ℕ→ℕ => z (n+1)) from measurable_pi_apply _)
        (MeasurableSet.of_discrete : MeasurableSet (Set.Ici (R+1)))
    let f : ℕ → ℝ := fun y => if R+1≤y then 1 else 0
    have hf : ∀ y, 0 ≤ f y := fun y => by dsimp [f]; split <;> norm_num
    have hi := integrate_step a ha n S' hS' f hf
    have he : (fun z : ℕ→ℕ => ENNReal.ofReal (f (z (n+1)))) =
        A.indicator (fun _ => (1:ℝ≥0∞)) := by
      funext z
      by_cases h : R+1 ≤ z (n+1) <;> simp only [f,A,Set.indicator,Set.mem_ofPred_eq,h,if_true,if_false,ENNReal.ofReal_zero,ENNReal.ofReal_one]
    change (∫⁻ z in H', ENNReal.ofReal (f (z (n+1))) ∂μ) = _ at hi
    rw [he,lintegral_indicator hA,MeasureTheory.setLIntegral_const,one_mul,Measure.restrict_apply hA,Set.inter_comm] at hi
    have hstep : (ENNReal.ofReal (1 / 10 : ℝ)) * μ H' ≤ μ (H'∩A) := by
      rw [hi, ← MeasureTheory.setLIntegral_const]
      apply setLIntegral_mono' (hS'.preimage (measurable_frestrictLe _))
      intro z hz
      refine ENNReal.ofReal_le_ofReal ?_
      have hR : R ≤ z n := by
        change z ∈ H' at hz
        rw [hH'] at hz
        exact hz.2
      have hff : f (z n+1) = 1 := if_pos (Nat.succ_le_succ hR)
      obtain ⟨hp,hq,hpq⟩ := probabilities (ha (n+1)) (z n)
      have hs : 0 ≤ 1-up (a (n+1)) (z n)-down (a (n+1)) (z n) := by linarith
      have hqf := mul_nonneg hq (hf (z n-1))
      have hsf := mul_nonneg hs (hf (z n))
      have hup := global_up_lower (ha (n+1)) (z n)
      dsimp [stepMean]
      rw [hff,mul_one]
      linarith
    calc
      _ = (ENNReal.ofReal (1 / 10 : ℝ)) * ((ENNReal.ofReal (1 / 10 : ℝ))^R * μ H) := by rw [pow_succ']; ac_rfl
      _ ≤ (ENNReal.ofReal (1 / 10 : ℝ)) * μ H' := by rw [hH']; gcongr
      _ ≤ μ (H'∩A) := hstep
      _ ≤ _ := by
        apply measure_mono
        intro z hz
        rw [hH'] at hz
        refine ⟨hz.1.1, ?_⟩
        simpa [A,n,Nat.add_assoc] using hz.2

end ScoutStairsCore

namespace ScoutStairsCore
open ProbabilityTheory ProbabilityTheory.Kernel MeasureTheory Filter Preorder
open scoped ENNReal Topology

def PrefixEvent (s : ℕ) (A : Set (ℕ → ℕ)) : Prop :=
  ∃ U : Set (Finset.Iic s → ℕ), MeasurableSet U ∧ A = (Preorder.frestrictLe (π := fun _ : ℕ => ℕ)) s ⁻¹' U

lemma PrefixEvent.measurable {s A} (h : PrefixEvent s A) : MeasurableSet A := by
  obtain ⟨U, hU, rfl⟩ := h
  exact hU.preimage (measurable_frestrictLe _)

lemma PrefixEvent.extend {s t A} (h : PrefixEvent s A) (hst : s ≤ t) : PrefixEvent t A := by
  obtain ⟨U, hU, rfl⟩ := h
  exact ⟨(Preorder.frestrictLe₂ (π := fun _ : ℕ => ℕ) hst) ⁻¹' U,
    hU.preimage (measurable_frestrictLe₂ _), rfl⟩

lemma PrefixEvent.inter {s A B} (hA : PrefixEvent s A) (hB : PrefixEvent s B) :
    PrefixEvent s (A ∩ B) := by
  obtain ⟨U, hU, rfl⟩ := hA
  obtain ⟨V, hV, rfl⟩ := hB
  exact ⟨U ∩ V, hU.inter hV, rfl⟩

lemma prefix_coord (s : ℕ) (D : Set ℕ) : PrefixEvent s {z | z s ∈ D} := by
  let i : Finset.Iic s := ⟨s, Finset.mem_Iic.mpr le_rfl⟩
  exact ⟨(fun h => h i) ⁻¹' D, (measurable_pi_apply i) MeasurableSet.of_discrete, rfl⟩

def trialMiss (s R : ℕ) : ℕ → Set (ℕ → ℕ)
  | 0 => Set.univ
  | j+1 => trialMiss s R j ∩ {z | z (s+(j+1)*R) < R}

lemma trialMiss_prefix (s R j : ℕ) : PrefixEvent (s+j*R) (trialMiss s R j) := by
  induction j with
  | zero => exact ⟨Set.univ,MeasurableSet.univ,rfl⟩
  | succ j ih =>
    have ht : s+j*R ≤ s+(j+1)*R := by rw [Nat.add_mul]; omega
    exact (ih.extend ht).inter (prefix_coord _ (Set.Iio R))

lemma trialMiss_bound (a : ℕ → ℝ) (ha : ∀ n, 8 ≤ a n) (s R j : ℕ) :
    pathMeasure a ha (trialMiss s R j) ≤ (1-(ENNReal.ofReal (1 / 10 : ℝ))^R)^j := by
  let μ := pathMeasure a ha
  letI : IsProbabilityMeasure μ := pathMeasure_probability a ha
  induction j with
  | zero => simp [trialMiss,μ,pathMeasure_probability a ha]
  | succ j ih =>
    let M := trialMiss s R j
    let G := {z : ℕ → ℕ | R ≤ z (s+(j+1)*R)}
    have hm := trialMiss_prefix s R j
    have hg := (prefix_coord (s+(j+1)*R) (Set.Ici R)).measurable
    obtain ⟨U, hU, hM⟩ := hm
    have ht := reach_trial a ha (s+j*R) R U hU
    have he : s+j*R+R = s+(j+1)*R := by rw [Nat.add_mul,one_mul,Nat.add_assoc]
    rw [← hM, he] at ht
    change (ENNReal.ofReal (1 / 10 : ℝ))^R * μ M ≤ μ (M∩G) at ht
    have hsplit : M = trialMiss s R (j+1) ∪ (M∩G) := by
      ext z
      change z∈M ↔ (z∈M ∧ z (s+(j+1)*R) < R) ∨ (z∈M ∧ R ≤ z (s+(j+1)*R))
      by_cases hz : R ≤ z (s+(j+1)*R) <;> simp [hz,not_lt_of_ge,lt_of_not_ge]
    have hd : Disjoint (trialMiss s R (j+1)) (M∩G) :=
      Set.disjoint_left.mpr fun z hz hw => Nat.not_lt_of_ge hw.2 hz.2
    have hsum : μ (trialMiss s R (j+1)) + μ (M∩G) = μ M := by
      rw [← measure_union hd (((trialMiss_prefix s R j).measurable.inter hg)), ← hsplit]
    have hfin : μ M ≠ ∞ := measure_ne_top μ _
    have hsub : μ (trialMiss s R (j+1)) ≤ μ M - (ENNReal.ofReal (1 / 10 : ℝ))^R * μ M := by
      apply ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top (measure_ne_top μ _) ht)
      exact (add_le_add_right ht _).trans hsum.le
    have hmultip : (1-(ENNReal.ofReal (1 / 10 : ℝ))^R) * μ M = μ M - (ENNReal.ofReal (1 / 10 : ℝ))^R * μ M := by
      rw [ENNReal.sub_mul (fun _ _ => hfin), one_mul]
    rw [← hmultip] at hsub
    rw [pow_succ']
    exact hsub.trans (mul_le_mul_right ih _)

end ScoutStairsCore

namespace ScoutStairsCore
open ProbabilityTheory ProbabilityTheory.Kernel MeasureTheory Filter Preorder
open scoped ENNReal Topology BigOperators

def trialFirst (s R j : ℕ) : Set (ℕ → ℕ) :=
  trialMiss s R j ∩ {z | R ≤ z (s+(j+1)*R)}

lemma trialFirst_prefix (s R j : ℕ) : PrefixEvent (s+(j+1)*R) (trialFirst s R j) := by
  have ht : s+j*R ≤ s+(j+1)*R := by rw [Nat.add_mul]; omega
  exact ((trialMiss_prefix s R j).extend ht).inter (prefix_coord _ (Set.Ici R))

lemma trialMiss_earlier (s R : ℕ) {j : ℕ} (z : ℕ → ℕ) (hz : z ∈ trialMiss s R j) :
    ∀ i < j, z (s+(i+1)*R) < R := by
  induction j with
  | zero => omega
  | succ j ih =>
    intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
    · exact ih hz.1 i hi
    · exact hz.2

lemma trialFirst_disjoint (s R : ℕ) : Pairwise (fun i j => Disjoint (trialFirst s R i) (trialFirst s R j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro z hz hw
  rcases lt_or_gt_of_ne hij with h | h
  · exact Nat.not_lt_of_ge hz.2 (trialMiss_earlier s R z hw.1 i h)
  · exact Nat.not_lt_of_ge hw.2 (trialMiss_earlier s R z hz.1 j h)

lemma trialMiss_or_first (s R j : ℕ) (z : ℕ → ℕ) :
    z ∈ trialMiss s R j ∨ ∃ i < j, z ∈ trialFirst s R i := by
  induction j with
  | zero => exact Or.inl trivial
  | succ j ih =>
    rcases ih with h | ⟨i,hi,hw⟩
    · by_cases hg : R ≤ z (s+(j+1)*R)
      · exact Or.inr ⟨j,Nat.lt_succ_self j,h,hg⟩
      · exact Or.inl ⟨h,Nat.lt_of_not_ge hg⟩
    · exact Or.inr ⟨i,by omega,hw⟩

lemma endpoint_bound (a : ℕ → ℝ) (ha : ∀ n, 8 ≤ a n) (c s R J L : ℕ)
    (hc : 8 ≤ c) (hb : 4*c ≤ L) (hR : L ≤ R)
    (hconst : ∀ j, s < j → j ≤ s+J*R → a j = c) :
    pathMeasure a ha {z | z (s+J*R) ≤ L} ≤
      (1-(ENNReal.ofReal (1 / 10 : ℝ))^R)^J + ENNReal.ofReal ((((c:ℝ)-4)/((c:ℝ)+4))^(R-L)) := by
  let μ := pathMeasure a ha
  letI : IsProbabilityMeasure μ := pathMeasure_probability a ha
  let B : Set (ℕ → ℕ) := {z | z (s+J*R) ≤ L}
  let C := ENNReal.ofReal ((((c:ℝ)-4)/((c:ℝ)+4))^(R-L))
  let G := trialFirst s R
  have hGi : ∀ i < J, μ (G i ∩ B) ≤ C * μ (G i) := by
    intro i hi
    let t := s+(i+1)*R
    have htime : t ≤ s+J*R :=
      Nat.add_le_add_left (Nat.mul_le_mul_right R (Nat.succ_le_of_lt hi)) s
    have hend : t+(s+J*R-t) = s+J*R := Nat.add_sub_of_le htime
    obtain ⟨U,hU,hE⟩ := trialFirst_prefix s R i
    have hhigh : ∀ z ∈ (Preorder.frestrictLe (π := fun _ : ℕ => ℕ)) t ⁻¹' U, R ≤ z t := by
      intro z hz
      change G i = (Preorder.frestrictLe (π := fun _ : ℕ => ℕ)) t ⁻¹' U at hE
      rw [←hE] at hz
      exact hz.2
    change G i = (Preorder.frestrictLe (π := fun _ : ℕ => ℕ)) t ⁻¹' U at hE
    have hbound := measure_geometric_hit a ha c hc L R (s+J*R-t) t hb hR
      (fun j hj hj' => hconst j (by dsimp [t] at hj; omega) (by simpa [hend] using hj'))
      U hU hhigh
    rw [←hE] at hbound
    apply le_trans _ hbound
    apply measure_mono
    intro z hz
    exact ⟨hz.1,s+J*R-t,le_rfl,by simpa only [hend] using (show z (s+J*R) ≤ L from hz.2)⟩
  have hsum : ∑ i ∈ Finset.range J, μ (G i) ≤ 1 := by
    rw [← measure_biUnion_finset
      (fun i _ j _ hij => trialFirst_disjoint s R hij)
      (fun i _ => (trialFirst_prefix s R i).measurable)]
    exact prob_le_one
  have hcover : B ⊆ trialMiss s R J ∪ ⋃ i ∈ Finset.range J, G i ∩ B := by
    intro z hz
    rcases trialMiss_or_first s R J z with h | ⟨i,hi,hg⟩
    · exact Or.inl h
    · exact Or.inr (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hi,hg,hz⟩⟩)
  calc
    _ ≤ μ (trialMiss s R J ∪ ⋃ i ∈ Finset.range J, G i ∩ B) := measure_mono hcover
    _ ≤ μ (trialMiss s R J) + μ (⋃ i ∈ Finset.range J, G i ∩ B) := measure_union_le _ _
    _ ≤ (1-(ENNReal.ofReal (1 / 10 : ℝ))^R)^J + ∑ i ∈ Finset.range J, μ (G i ∩ B) :=
      add_le_add (trialMiss_bound a ha s R J) (measure_biUnion_finset_le _ _)
    _ ≤ (1-(ENNReal.ofReal (1 / 10 : ℝ))^R)^J + C := by
      gcongr
      calc
        _ ≤ ∑ i ∈ Finset.range J, C * μ (G i) :=
          Finset.sum_le_sum fun i hi => hGi i (Finset.mem_range.mp hi)
        _ = C * ∑ i ∈ Finset.range J, μ (G i) := (Finset.mul_sum _ _ _).symm
        _ ≤ C := (mul_le_mul_right hsum C).trans_eq (mul_one C)

end ScoutStairsCore

namespace ScoutStairsCore
open ProbabilityTheory ProbabilityTheory.Kernel MeasureTheory Filter Preorder
open scoped ENNReal Topology BigOperators
noncomputable def escapeRatio (c : ℕ) : ℝ≥0∞ := ENNReal.ofReal (((c:ℝ)-4)/((c:ℝ)+4))

lemma choose_pow_lt (r ε : ℝ≥0∞) (hr : r < 1) (hε : 0 < ε) :
    ∃ d : ℕ, 0 < d ∧ r^d < ε := by
  have h := (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr).eventually (gt_mem_nhds hε)
  obtain ⟨d,hd⟩ := eventually_atTop.mp h
  exact ⟨d+1,by omega,hd (d+1) (by omega)⟩

lemma ratio_lt (c : ℕ) (hc : 8 ≤ c) : escapeRatio c < 1 := by
  unfold escapeRatio
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr
  apply (div_lt_iff₀ (by positivity)).2
  linarith

lemma miss_ratio_lt (R : ℕ) : 1-(ENNReal.ofReal (1 / 10 : ℝ))^R < 1 := by
  apply ENNReal.sub_lt_self (by norm_num) (by norm_num)
  exact pow_ne_zero R (by norm_num)

lemma block_exists (T : ℕ → ℕ) (hT : StrictMono T) (n : ℕ) :
    ∃ k, n ≤ T (k+1) := ⟨n,(Nat.le_succ n).trans (hT.id_le (n+1))⟩

noncomputable def currentBlock (T : ℕ → ℕ) (hT : StrictMono T) (n : ℕ) : ℕ :=
  Nat.find (block_exists T hT n)

lemma currentBlock_upper (T : ℕ → ℕ) (hT : StrictMono T) (n : ℕ) :
    n ≤ T (currentBlock T hT n + 1) := Nat.find_spec (block_exists T hT n)

lemma currentBlock_mono (T : ℕ → ℕ) (hT : StrictMono T) :
    Monotone (currentBlock T hT) := by
  intro n m h
  apply Nat.find_min'
  exact h.trans (currentBlock_upper T hT m)

lemma currentBlock_eq (T : ℕ → ℕ) (hT : StrictMono T) (k n : ℕ)
    (hlo : T k < n) (hhi : n ≤ T (k+1)) : currentBlock T hT n = k := by
  apply le_antisymm (Nat.find_min' (block_exists T hT n) hhi)
  by_contra! h
  exact (not_le_of_gt hlo) ((currentBlock_upper T hT n).trans
    (hT.monotone (Nat.succ_le_of_lt h)))

lemma currentBlock_unbounded (T : ℕ → ℕ) (hT : StrictMono T) (k : ℕ) :
    k ≤ currentBlock T hT (T k+1) := by
  by_contra! h
  have hh := (currentBlock_upper T hT (T k+1)).trans
    (hT.monotone (Nat.succ_le_of_lt h))
  omega

def blockBoundary (length : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => blockBoundary length k + length k

lemma blockBoundary_mono (length : ℕ → ℕ) (h : ∀ k, 0 < length k) :
    StrictMono (blockBoundary length) :=
  strictMono_nat_of_lt_succ fun k => Nat.lt_add_of_pos_right (h k)

end ScoutStairsCore

namespace ScoutStairsCore
open ProbabilityTheory ProbabilityTheory.Kernel MeasureTheory Filter Preorder
open scoped ENNReal Topology BigOperators


theorem escape_schedule :
    ∃ a : ℕ → ℝ, ∃ ha : ∀ n, 8 ≤ a n, Monotone a ∧ Tendsto a atTop atTop ∧
      pathMeasure a ha {path | Tendsto path atTop atTop} = 1 := by
  classical
  let c (k : ℕ) := k+8
  let b (k : ℕ) := 4*c k
  let r : ℝ≥0∞ := 1/2
  let ε (k : ℕ) := r^k
  have hc (k) : 8 ≤ c k := by dsimp [c]; omega
  have hρ (k) : 0 ≤ ((c k:ℝ)-4)/((c k:ℝ)+4) := by
    have h : (8:ℝ) ≤ c k := by exact_mod_cast hc k
    exact div_nonneg (by linarith) (by positivity)
  have he (k) : 0 < ε k := pos_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num [r]))
  choose d hd using fun k => choose_pow_lt (escapeRatio (c k)) (ε k) (ratio_lt _ (hc k)) (he k)
  let L (k : ℕ) := b k + d k
  choose e he' using fun k => choose_pow_lt (escapeRatio (c k)) (ε k) (ratio_lt _ (hc k)) (he k)
  let R (k : ℕ) := L (k+1) + e k
  choose J hJ using fun k => choose_pow_lt (1-(ENNReal.ofReal (1 / 10 : ℝ))^(R k)) (ε k) (miss_ratio_lt _) (he k)
  let length (k : ℕ) := J k * R k
  let T := blockBoundary length
  have hT : StrictMono T := blockBoundary_mono length fun k =>
    Nat.mul_pos (hJ k).1 (by dsimp [R]; have := (he' k).1; omega)
  have hTs (k) : T (k+1) = T k + J k * R k := rfl
  let a (n : ℕ) : ℝ := c (currentBlock T hT n)
  have ha (n : ℕ) : 8 ≤ a n := by dsimp [a]; exact_mod_cast hc (currentBlock T hT n)
  have ha_mono : Monotone a := by
    intro i j hij
    dsimp [a,c]
    exact_mod_cast Nat.add_le_add_right (currentBlock_mono T hT hij) 8
  have ha_top : Tendsto a atTop atTop := by
    apply ha_mono.tendsto_atTop_atTop
    intro x
    obtain ⟨k,hk⟩ := exists_nat_ge x
    refine ⟨T k+1,hk.trans ?_⟩
    dsimp [a,c]
    exact_mod_cast (currentBlock_unbounded T hT k).trans (Nat.le_add_right _ _)
  have hconst (k j : ℕ) (hlo : T k < j) (hhi : j ≤ T (k+1)) : a j = c k := by
    dsimp [a]
    rw [currentBlock_eq T hT k j hlo hhi]
  let μ := pathMeasure a ha
  letI : IsProbabilityMeasure μ := pathMeasure_probability a ha
  let Bad (k : ℕ) : Set (ℕ → ℕ) :=
    {z | ∃ t, T k ≤ t ∧ t < T (k+1) ∧ z t < k}
  have hEnd (k) : μ {z | z (T (k+1)) ≤ L (k+1)} ≤ ε k + ε k := by
    have hb : 4*c k ≤ L (k+1) := by
      dsimp [L,b,c]; omega
    have hr : L (k+1) ≤ R k := Nat.le_add_right _ _
    have h := endpoint_bound a ha (c k) (T k) (R k) (J k) (L (k+1)) (hc k) hb hr
      (fun j hj hj' => hconst k j hj (by rwa [hTs]))
    rw [←hTs] at h
    apply h.trans (add_le_add (hJ k).2.le _)
    rw [show R k-L (k+1) = e k by simp [R]]
    rw [ENNReal.ofReal_pow (hρ k)]
    exact (he' k).2.le
  have hBad (k) : μ (Bad (k+1)) ≤ ε k + ε k + ε (k+1) := by
    let j := k+1
    let A : Set (ℕ → ℕ) := {z | z (T j) ≤ L j}
    let U : Set (Finset.Iic (T j) → ℕ) :=
      {v | L j < v ⟨T j, Finset.mem_Iic.mpr le_rfl⟩}
    let H := (Preorder.frestrictLe (π := fun _ : ℕ => ℕ)) (T j) ⁻¹' U
    have hU : MeasurableSet U := (measurable_pi_apply _)
      (MeasurableSet.of_discrete : MeasurableSet (Set.Ioi (L j)))
    have hHi : ∀ z ∈ H, L j ≤ z (T j) := fun z hz => Nat.le_of_lt (show L j < z (T j) from hz)
    have h := measure_geometric_hit a ha (c j) (hc j) (b j) (L j) (length j) (T j)
      le_rfl (Nat.le_add_right _ _) (fun i hi hi' => hconst j i hi (by rwa [hTs])) U hU hHi
    have hbase : j ≤ b j := by dsimp [b,c]; omega
    have hcover : Bad j ⊆ A ∪ (H ∩ hitEvent (T j) (b j) (length j)) := by
      intro z hz
      by_cases hlow : z (T j) ≤ L j
      · exact Or.inl hlow
      · obtain ⟨t,ht,ht',hz'⟩ := hz
        have heq := Nat.add_sub_of_le ht
        refine Or.inr ⟨Nat.lt_of_not_ge hlow,t-T j,?_,?_⟩
        · rw [hTs] at ht'
          dsimp [length]
          omega
        · rw [heq]
          omega
    calc
      μ (Bad j) ≤ μ A + μ (H ∩ hitEvent (T j) (b j) (length j)) :=
        (measure_mono hcover).trans (measure_union_le _ _)
      _ ≤ (ε k + ε k) + ENNReal.ofReal ((((c j:ℝ)-4)/((c j:ℝ)+4))^(L j-b j)) * μ H :=
        add_le_add (hEnd k) h
      _ ≤ (ε k + ε k) + ε j := by
        gcongr
        rw [show L j-b j = d j by simp [L],
          ENNReal.ofReal_pow (hρ j)]
        exact (mul_le_mul_right (show μ H ≤ 1 from prob_le_one) _).trans
          (by simpa [escapeRatio] using (hd j).2.le)
  have hsum : (∑' k, μ (Bad k)) ≠ ∞ := by
    intro ht
    have ht' := ENNReal.tsum_add_one_eq_top ht (measure_ne_top μ _)
    have hlim := ENNReal.tsum_le_tsum hBad
    rw [ht'] at hlim
    have hfinite : (∑' k, (ε k + ε k + ε (k+1))) ≠ ∞ := by
      simp only [ε,ENNReal.tsum_add,ENNReal.tsum_geometric,ENNReal.tsum_geometric_add_one]
      norm_num [r]
    exact hfinite (top_unique hlim)
  have hdvg := blocks_escape μ T hT (fun n z => z n) hsum
  refine ⟨a,ha,ha_mono,ha_top,(mem_ae_iff_prob_eq_one ?_).mp hdvg⟩
  have hset : {z : ℕ → ℕ | Tendsto z atTop atTop} =
      ⋂ j : ℕ, ⋃ n : ℕ, ⋂ t : ℕ, {z | n ≤ t → j ≤ z t} := by
    ext z
    simp [tendsto_atTop, eventually_atTop]
  rw [hset]
  refine MeasurableSet.iInter fun j => MeasurableSet.iUnion fun n =>
    MeasurableSet.iInter fun t => ?_
  exact (MeasurableSet.of_discrete : MeasurableSet {x : ℕ | n ≤ t → j ≤ x}).preimage
    (show Measurable (fun z : ℕ → ℕ => z t) from measurable_pi_apply t)

end ScoutStairsCore

private noncomputable def sourceStairTransition (a : ℝ) (x y : ℕ) : ℝ≥0∞ :=
  let up := ScoutStairsCore.up a x
  let down := if x=0 then 0 else
    (1/2-4/a) * (ScoutStairsCore.weight (x-1) /
      (ScoutStairsCore.weight x+ScoutStairsCore.weight (x-1)))
  ENNReal.ofReal (if y=x then 1-up-down else
    if y=x+1 then up else if y+1=x then down else 0)

private lemma stairTransition_eq (a : ℝ) (x y : ℕ) :
    ScoutStairsCore.transition a x y = sourceStairTransition a x y := by
  by_cases hx : x=0 <;>
    simp [ScoutStairsCore.transition, ScoutStairsCore.down, ScoutStairsCore.downFrac,
      sourceStairTransition, hx]

/-- A single nondecreasing schedule gives almost-sure escape. -/
theorem OMA.solution : type_of% @OMA.S_arxiv_1808_10121.main := by
  obtain ⟨a, ha, hmono, htop, hescape⟩ := ScoutStairsCore.escape_schedule
  refine ⟨a, ha, hmono, htop, ScoutStairsCore.pathMeasure a ha,
    ScoutStairsCore.pathMeasure_probability a ha, ?_, hescape⟩
  intro n segment
  change _ = if segment 0=0 then
    ∏ i : Fin n, sourceStairTransition (a (i.val+1)) (segment i.castSucc) (segment i.succ)
    else 0
  rw [ScoutStairsCore.pathMeasure_cylinders]
  simp only [stairTransition_eq]
