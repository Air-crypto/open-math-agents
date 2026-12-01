import OMAStatements.S_oeis_a358312
import Mathlib

/-! Over the published integer symmetry-graph embedding, ordinary unbounded
Dickson suffices. An auxiliary prime is selected for each forbidden nonproportional
linear form. Restricting the parameter to the resulting progression preserves
local admissibility of the wanted prime tuple. This replaces the quantitative
lower bound and the upper sieve of Kalmynin, Integers 21 (2021), Theorem 2. -/


namespace OMA.LinearPrimeIsolation

private abbrev Form := ℤ × ℤ

private def eval (f : Form) (x : ℤ) : ℤ := f.1 * x + f.2

private def zEval {p : ℕ} (f : Form) (x : ZMod p) : ZMod p := (f.1 : ZMod p) * x + f.2

private def admissible (fs : List Form) : Prop := ∀ p : ℕ, p.Prime →
  ∃ x : ZMod p, ∀ f ∈ fs, zEval f x ≠ 0

private def Dickson : Prop := ∀ fs : List Form, (∀ f ∈ fs, 0 < f.1) →
  admissible fs → ∀ B : ℕ, ∃ t : ℕ, B < t ∧ ∀ f ∈ fs, (eval f t).natAbs.Prime

private def substitute (p : ℕ) (r : ℤ) (f : Form) : Form := (f.1 * p, eval f r)

lemma eval_substitute (p : ℕ) (r x : ℤ) (f : Form) :
    eval (substitute p r f) x = eval f (p*x+r) := by simp [eval, substitute]; ring

lemma zEval_substitute {q : ℕ} (p : ℕ) (r : ℤ) (x : ZMod q) (f : Form) :
    zEval (substitute p r f) x = zEval f ((p : ZMod q)*x+(r : ZMod q)) := by
  simp [zEval, eval, substitute]
  ring

lemma cast_ne_zero {p : ℕ} {z : ℤ} (hz : z ≠ 0) (hp : z.natAbs < p) :
    (z : ZMod p) ≠ 0 := by
  intro h
  have hd : (p : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp h
  have hn : p ∣ z.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)
  exact (not_le_of_gt hp) (Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hn)

lemma choose_modulus (fs : List Form) (f : Form) (hpos : 0 < f.1)
    (hdet : ∀ g ∈ fs, f.1*g.2 ≠ g.1*f.2) :
    ∃ p : ℕ, p.Prime ∧ ∃ r : ℕ, r < p ∧ zEval f (r : ZMod p) = 0 ∧
      ∀ g ∈ fs, zEval g (r : ZMod p) ≠ 0 := by
  classical
  let P : ℤ := f.1 * ∏ g ∈ fs.toFinset, (f.1*g.2 - g.1*f.2)
  have hP : P ≠ 0 := mul_ne_zero (ne_of_gt hpos) <|
    Finset.prod_ne_zero_iff.mpr fun g hg => sub_ne_zero.mpr (hdet g (List.mem_toFinset.mp hg))
  obtain ⟨p, hp, hpr⟩ := Nat.exists_infinite_primes (P.natAbs+1)
  letI : Fact p.Prime := ⟨hpr⟩
  have hpc := cast_ne_zero hP (show P.natAbs < p by omega)
  have hpProd : (f.1 : ZMod p) * ∏ g ∈ fs.toFinset,
      ((f.1 : ZMod p)*g.2 - (g.1 : ZMod p)*f.2) ≠ 0 := by
    simpa [P] using hpc
  have hfc : (f.1 : ZMod p) ≠ 0 := (mul_ne_zero_iff.mp hpProd).1
  let r : ZMod p := -(f.2 : ZMod p) / f.1
  have hfroot : zEval f r = 0 := by
    unfold zEval r
    field_simp
    ring
  refine ⟨p, hpr, r.val, r.val_lt, ?_, ?_⟩
  · simpa only [ZMod.natCast_zmod_val] using hfroot
  intro g hg
  rw [ZMod.natCast_zmod_val]
  intro hgroot
  have hgc := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hpProd).2 g
    (List.mem_toFinset.mpr hg)
  apply hgc
  unfold zEval at hfroot hgroot
  linear_combination (f.1 : ZMod p) * hgroot - (g.1 : ZMod p) * hfroot

lemma admissible_substitute {fs : List Form} (ha : admissible fs)
    {p : ℕ} (hp : p.Prime) (r : ℤ)
    (h : ∀ f ∈ fs, zEval f (r : ZMod p) ≠ 0) :
    admissible (fs.map (substitute p r)) := by
  intro q hq
  letI : Fact q.Prime := ⟨hq⟩
  by_cases he : p = q
  · subst q
    use 0
    intro f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    simpa [zEval_substitute] using h g hg
  · have hpq : (p : ZMod q) ≠ 0 := by
      intro hz
      have hd := (ZMod.natCast_eq_zero_iff p q).mp hz
      exact he ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd).symm
    obtain ⟨s,hs⟩ := ha q hq
    use (s-r)/p
    intro f hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    rw [zEval_substitute]
    have he' : (p : ZMod q) * ((s - (r : ZMod q)) / p) + (r : ZMod q) = s := by
      field_simp
      ring
    rw [he']
    exact hs g hg

/-- Distinct-root linear forms can all be forced composite by progression
restrictions without destroying admissibility of the desired prime tuple. -/
theorem isolate (D : Dickson) (fs bs : List Form)
    (hfs : ∀ f ∈ fs, 0 < f.1) (hbs : ∀ f ∈ bs, 0 < f.1) (ha : admissible fs)
    (hdet : ∀ f ∈ bs, ∀ g ∈ fs, f.1*g.2 ≠ g.1*f.2) (B : ℕ) :
    ∃ t : ℕ, B < t ∧ (∀ f ∈ fs, (eval f t).natAbs.Prime) ∧
      ∀ f ∈ bs, ¬ (eval f t).natAbs.Prime := by
  have aux : ∀ k : ℕ, ∀ fs bs : List Form, bs.length = k →
      (∀ f ∈ fs, 0 < f.1) → (∀ f ∈ bs, 0 < f.1) → admissible fs →
      (∀ f ∈ bs, ∀ g ∈ fs, f.1*g.2 ≠ g.1*f.2) → ∀ B : ℕ,
      ∃ t : ℕ, B < t ∧ (∀ f ∈ fs, (eval f t).natAbs.Prime) ∧
        ∀ f ∈ bs, ¬ (eval f t).natAbs.Prime := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro fs bs hlen hfs hbs ha hdet B
      cases bs with
      | nil =>
        obtain ⟨t, ht, hf⟩ := D fs hfs ha B
        exact ⟨t, ht, hf, by simp⟩
      | cons f bs =>
        have hfpos := hbs f (by simp)
        obtain ⟨p, hp, r, hr, hf, hg⟩ :=
          choose_modulus fs f hfpos (hdet f (by simp))
        have hmr (g : Form) (hg : 0 < g.1) : 0 < (substitute p r g).1 :=
          mul_pos hg (by exact_mod_cast hp.pos)
        have hdet' (u g : Form) (hne : u.1*g.2 ≠ g.1*u.2) :
            (substitute p r u).1*(substitute p r g).2 ≠
              (substitute p r g).1*(substitute p r u).2 := by
          intro he
          have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
          have hzero : (p : ℤ) * (u.1*g.2 - g.1*u.2) = 0 := by
            simp only [substitute, eval] at he
            linear_combination he
          exact hne (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hp0))
        have hcross : ∀ u ∈ bs.map (substitute p r), ∀ g ∈ fs.map (substitute p r),
            u.1 * g.2 ≠ g.1 * u.2 := by
          intro u hu g hg
          obtain ⟨u',hu',rfl⟩ := List.mem_map.mp hu
          obtain ⟨g',hg',rfl⟩ := List.mem_map.mp hg
          exact hdet' u' g' (hdet u' (List.mem_cons_of_mem _ hu') g' hg')
        have hk : (bs.map (substitute p r)).length < k := by simp at hlen ⊢; omega
        obtain ⟨x,hx,hgood,hbad⟩ :=
          ih _ hk (fs.map (substitute p r)) (bs.map (substitute p r)) rfl
          (by intro g hg; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hg; exact hmr u (hfs u hu))
          (by intro g hg; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hg; exact hmr u (hbs u (List.mem_cons_of_mem _ hu)))
          (admissible_substitute ha hp r (by simpa using hg))
          hcross (B + p + f.2.natAbs)
        let t := p*x+r
        have hxt : x ≤ t := by dsimp [t]; nlinarith [hp.two_le]
        refine ⟨t, by omega, ?_, ?_⟩
        · intro g hg
          have hh := hgood (substitute p r g) (List.mem_map_of_mem hg)
          rwa [eval_substitute, ← Nat.cast_mul, ← Nat.cast_add] at hh
        · intro g hg
          rcases List.mem_cons.mp hg with rfl | hmem
          · have hcast : (eval g t : ZMod p) = 0 := by
              simpa [eval, t, zEval] using hf
            have hd : p ∣ (eval g t).natAbs := Int.natCast_dvd_natCast.mp <|
              Int.dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast)
            intro hprime
            have he := (Nat.dvd_prime_two_le hprime hp.two_le).mp hd
            have hft : (p : ℤ) < eval g t := by
              unfold eval
              have hx' : (B : ℤ) + p + g.2.natAbs < (x : ℤ) := by exact_mod_cast hx
              have hxt' : (x : ℤ) ≤ t := by exact_mod_cast hxt
              have hc : -(g.2.natAbs : ℤ) ≤ g.2 := by omega
              nlinarith
            have hpv : (p : ℤ) = (eval g t).natAbs := by exact_mod_cast he
            rw [Int.natAbs_of_nonneg (by omega : 0 ≤ eval g t)] at hpv
            omega
          · have hh := hbad (substitute p r g) (List.mem_map_of_mem hmem)
            rwa [eval_substitute, ← Nat.cast_mul, ← Nat.cast_add] at hh
  exact aux _ fs bs rfl hfs hbs ha hdet B

end OMA.LinearPrimeIsolation

namespace OMA.LinearPrimeIsolation

private def wanted {n : ℕ} (a : Fin n → ℕ) : List Form :=
  (1, 0) :: List.ofFn (fun i => ((a i : ℤ), 1))

private lemma mem_wanted {n : ℕ} (a : Fin n → ℕ) (f : Form) :
    f ∈ wanted a ↔ f = (1, 0) ∨ ∃ i, f = ((a i : ℤ), 1) := by
  simp only [wanted, List.mem_cons, List.mem_ofFn']
  constructor
  · rintro (h | ⟨i, hi⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, hi.symm⟩
  · rintro (h | ⟨i, hi⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, hi.symm⟩

private lemma wanted_admissible {n : ℕ} (a : Fin n → ℕ)
    (ha : ∀ i, (n + 1).factorial ∣ a i) : admissible (wanted a) := by
  classical
  intro p hp
  letI : Fact p.Prime := ⟨hp⟩
  by_cases hsmall : p ≤ n + 1
  · use 1
    intro f hf
    rcases (mem_wanted a f).mp hf with rfl | ⟨i, rfl⟩
    · simp [zEval]
    · have hi := (ZMod.natCast_eq_zero_iff (a i) p).mpr
        ((hp.dvd_factorial.mpr hsmall).trans (ha i))
      simpa [zEval, hi]
  · let roots : Fin n → ZMod p := fun i => -((a i : ZMod p)⁻¹)
    let bad := insert (0 : ZMod p) (Finset.univ.image roots)
    have hcard : bad.card ≤ n + 1 := by
      exact (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_image_le).trans_eq (by simp)) _)
    have hb : bad.card < ENat.card (ZMod p) := by
      rw [ENat.card_eq_coe_fintype_card, ZMod.card, ENat.natCast_lt_natCast]
      omega
    obtain ⟨x, hx⟩ := Finset.exists_not_mem_of_card_lt_enatCard hb
    use x
    intro f hf hz
    rcases (mem_wanted a f).mp hf with rfl | ⟨i, rfl⟩
    · have he : x = 0 := by simpa [zEval] using hz
      exact hx (by simp [bad, he])
    · have hc : (a i : ZMod p) * x + 1 = 0 := by simpa [zEval] using hz
      have hne : (a i : ZMod p) ≠ 0 := by intro h; simp [h] at hc
      have he : x = roots i := by
        dsimp [roots]
        apply (mul_left_cancel₀ hne)
        rw [mul_neg, mul_inv_cancel₀ hne]
        linear_combination hc
      apply hx
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, he.symm⟩)

private def neighbors (a d : ℕ) : List Form :=
  [((a : ℤ), 1 + (d : ℤ)), ((a : ℤ), 1 - (d : ℤ)),
    ((a : ℤ) + (d : ℤ), 1), ((a : ℤ) - (d : ℤ), 1)]

private noncomputable def candidateForms {n : ℕ} (a : Fin n → ℕ) : List Form :=
  (List.ofFn a).flatMap fun c => c.divisors.toList.flatMap (neighbors c)

private lemma mem_candidate {n : ℕ} (a : Fin n → ℕ) (i : Fin n) {d : ℕ}
    (ha : 0 < a i) (hd : d ∣ a i) {f : Form} (hf : f ∈ neighbors (a i) d) :
    f ∈ candidateForms a := by
  apply List.mem_flatMap.mpr
  refine ⟨a i, (List.mem_ofFn' _ _).mpr ⟨i, rfl⟩, ?_⟩
  exact List.mem_flatMap.mpr ⟨d, Finset.mem_toList.mpr
    (Nat.mem_divisors.mpr ⟨hd, ne_of_gt ha⟩), hf⟩

private lemma natAbs_ne_one_of_gt_one {a : ℤ} (ha : 1 < a) : a.natAbs ≠ 1 := by omega

private lemma proportional_composite {n : ℕ} (a : Fin n → ℕ) (t : ℕ)
    (ht : 1 < t) (hf : ¬ f ∈ wanted a) (hpos : 0 < f.1)
    (hprime : ∀ g ∈ wanted a, (eval g t).natAbs.Prime)
    (hdet : ∃ g ∈ wanted a, f.1*g.2 = g.1*f.2) :
    ¬ (eval f t).natAbs.Prime := by
  obtain ⟨g, hg, h⟩ := hdet
  rcases (mem_wanted a g).mp hg with rfl | ⟨i, rfl⟩
  · have hzero : f.2 = 0 := by simpa using h.symm
    have hs : 1 < f.1 := by
      by_contra! hn
      have he : f.1 = 1 := by omega
      exact hf ((mem_wanted a f).mpr (Or.inl (Prod.ext he hzero)))
    unfold eval
    rw [hzero, add_zero, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.not_prime_mul (natAbs_ne_one_of_gt_one hs) (by omega)
  · have he : f.1 = (a i : ℤ) * f.2 := by simpa using h
    have hbpos : 0 < f.2 := by
      have hi : 0 ≤ (a i : ℤ) := by positivity
      by_contra! hn
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hi hn)) (he ▸ hpos)
    have hb : 1 < f.2 := by
      by_contra! hn
      have h1 : f.2 = 1 := by omega
      exact hf ((mem_wanted a f).mpr (Or.inr ⟨i, Prod.ext (by simpa [h1] using he) h1⟩))
    have he' : eval f t = f.2 * eval ((a i : ℤ), 1) t := by
      simp [eval, he]
      ring
    rw [he', Int.natAbs_mul]
    exact Nat.not_prime_mul (natAbs_ne_one_of_gt_one hb) (hprime _ hg).ne_one

/-- The finite neighborhood of a fixed coefficient set can be isolated with
ordinary Dickson, using only congruence restrictions and forced composites. -/
theorem isolated_pattern (D : Dickson) {n : ℕ} (hn2 : 2 ≤ n) (a : Fin n → ℕ)
    (ha : ∀ i, 0 < a i ∧ (n+1).factorial ∣ a i) :
  ∃ t : ℕ, t.Prime ∧ (∀ i, a i < t) ∧ (∀ i, (a i*t+1).Prime) ∧
    ∀ i d, 0 < d → d ∣ a i →
      ¬ (a i*t+1+d).Prime ∧ ¬ (a i*t+1-d).Prime ∧
      ((∀ j, a i+d ≠ a j) → ¬ ((a i+d)*t+1).Prime) ∧
      ((∀ j, a i-d ≠ a j) → ¬ ((a i-d)*t+1).Prime) := by
  classical
  let fs := wanted a
  let bs := (candidateForms a).filter fun f =>
    0 < f.1 ∧ ∀ g ∈ fs, f.1*g.2 ≠ g.1*f.2
  have hb (g : Form) (hg : g ∈ bs) :
      0 < g.1 ∧ ∀ f ∈ fs, g.1*f.2 ≠ f.1*g.2 := (List.mem_filter.mp hg).2 |> decide_eq_true_eq.mp
  have hfs (g : Form) (hg : g ∈ fs) : 0 < g.1 := by
    rcases (mem_wanted a g).mp hg with rfl | ⟨i, rfl⟩
    · decide
    · change 0 < (a i : ℤ)
      exact_mod_cast (ha i).1
  obtain ⟨t, ht, primes, notprimes⟩ := isolate D fs bs hfs (fun g hg => (hb g hg).1)
    (wanted_admissible a (fun i => (ha i).2)) (fun g hg => (hb g hg).2)
    (1 + ∑ i, a i)
  have hlarge (i : Fin n) : a i < t := by
    have hi : a i ≤ ∑ j, a j := Finset.single_le_sum (fun (j : Fin n) _ => Nat.zero_le (a j))
      (Finset.mem_univ i)
    omega
  have htp : t.Prime := by simpa [eval] using primes (1,0) ((mem_wanted a _).mpr (Or.inl rfl))
  have hpr (i : Fin n) : (a i*t+1).Prime := by
    have hp := primes ((a i : ℤ), 1) ((mem_wanted a _).mpr (Or.inr ⟨i,rfl⟩))
    rw [show eval ((a i : ℤ),1) t = ((a i*t+1 : ℕ) : ℤ) by simp [eval]] at hp
    simpa only [Int.natAbs_natCast] using hp
  have hbad (f : Form) (hf : f ∈ candidateForms a) (hpos : 0 < f.1) (hn : f ∉ fs) :
      ¬ (eval f t).natAbs.Prime := by
    by_cases hcross : ∀ g ∈ fs, f.1*g.2 ≠ g.1*f.2
    · exact notprimes f (List.mem_filter.mpr ⟨hf, decide_eq_true ⟨hpos,hcross⟩⟩)
    · push Not at hcross
      exact proportional_composite a t (by omega) hn hpos primes hcross
  refine ⟨t, htp, hlarge, hpr, fun i d hd hdvd => ⟨?_, ?_, ?_, ?_⟩⟩
  · let f : Form := ((a i : ℤ), 1 + (d : ℤ))
    have hn : f ∉ fs := by
      intro h
      rcases (mem_wanted a f).mp h with hh | ⟨j, hh⟩
      all_goals have := congrArg Prod.snd hh; dsimp [f] at this; omega
    have hh := hbad f (mem_candidate a i (ha i).1 hdvd (by simp [f,neighbors]))
      (by change 0 < (a i : ℤ); exact_mod_cast (ha i).1) hn
    rw [show eval f t = ((a i*t+1+d : ℕ) : ℤ) by simp [f,eval]; ring] at hh
    simpa only [Int.natAbs_natCast] using hh
  · let f : Form := ((a i : ℤ), 1 - (d : ℤ))
    have hn : f ∉ fs := by
      intro h
      rcases (mem_wanted a f).mp h with hh | ⟨j, hh⟩
      · have hfa := congrArg Prod.fst hh
        have hfd := congrArg Prod.snd hh
        dsimp [f] at hfa hfd
        have htwo : 2 ∣ (n+1).factorial := Nat.dvd_factorial (by decide) (by omega)
        have hdiv : 2 ∣ a i := htwo.trans (ha i).2
        have : 2 ≤ a i := Nat.le_of_dvd (ha i).1 hdiv
        omega
      · have := congrArg Prod.snd hh
        dsimp [f] at this
        omega
    have hh := hbad f (mem_candidate a i (ha i).1 hdvd (by simp [f,neighbors]))
      (by change 0 < (a i : ℤ); exact_mod_cast (ha i).1) hn
    have hdt : d ≤ a i*t+1 := by calc
      d ≤ a i := Nat.le_of_dvd (ha i).1 hdvd
      _ ≤ a i*t+1 := by exact (Nat.le_mul_of_pos_right _ htp.pos).trans (Nat.le_succ _)
    rw [show eval f t = ((a i*t+1-d : ℕ) : ℤ) by
      rw [Int.ofNat_sub hdt]; simp [f,eval]; ring] at hh
    simpa only [Int.natAbs_natCast] using hh
  · intro hdiff
    let f : Form := ((a i : ℤ) + (d : ℤ), 1)
    have hn : f ∉ fs := by
      intro h
      rcases (mem_wanted a f).mp h with hh | ⟨j, hh⟩
      · simpa [f] using congrArg Prod.snd hh
      · exact hdiff j (by have h := congrArg Prod.fst hh; dsimp [f] at h; exact_mod_cast h)
    have hh := hbad f (mem_candidate a i (ha i).1 hdvd (by simp [f,neighbors]))
      (by dsimp [f]; positivity) hn
    rw [show eval f t = (((a i+d)*t+1 : ℕ) : ℤ) by simp [f,eval]] at hh
    simpa only [Int.natAbs_natCast] using hh
  · intro hdiff
    have hle := Nat.le_of_dvd (ha i).1 hdvd
    by_cases he : a i = d
    · simp [he, Nat.not_prime_one]
    let f : Form := ((a i : ℤ) - (d : ℤ), 1)
    have hn : f ∉ fs := by
      intro h
      rcases (mem_wanted a f).mp h with hh | ⟨j, hh⟩
      · simpa [f] using congrArg Prod.snd hh
      · apply hdiff j
        exact_mod_cast (show ((a i-d : ℕ) : ℤ) = (a j : ℤ) by
          rw [Int.ofNat_sub hle]
          exact congrArg Prod.fst hh)
    have hh := hbad f (mem_candidate a i (ha i).1 hdvd (by simp [f,neighbors]))
      (by dsimp [f]; omega) hn
    rw [show eval f t = (((a i-d)*t+1 : ℕ) : ℤ) by
      simp [f, eval, Int.ofNat_sub hle, Nat.cast_mul, Nat.cast_add]] at hh
    simpa only [Int.natAbs_natCast] using hh

end OMA.LinearPrimeIsolation

namespace OMA.R_oeis_a358312_R1

open OMA.S_oeis_a358312

private lemma divisor_split {d a t : ℕ} (ht : t.Prime) (h : d ∣ a * t) :
    d ∣ a ∨ ∃ e, e ∣ a ∧ d = e * t := by
  by_cases hd : t ∣ d
  · obtain ⟨e, rfl⟩ := hd
    right
    refine ⟨e, ?_, Nat.mul_comm _ _⟩
    obtain ⟨k, hk⟩ := h
    refine ⟨k, Nat.eq_of_mul_eq_mul_left ht.pos ?_⟩
    calc
      t * a = a * t := Nat.mul_comm _ _
      _ = (t * e) * k := hk
      _ = t * (e * k) := Nat.mul_assoc _ _ _
  · exact Or.inl ((ht.coprime_iff_not_dvd.mpr hd).symm.dvd_of_dvd_mul_right h)

private theorem graph_component {U V : Type*} {H : SimpleGraph U} {G : SimpleGraph V}
    (conn : H.Connected) (f : U → V) (inj : Function.Injective f)
    (adj : ∀ i j, G.Adj (f i) (f j) ↔ H.Adj i j)
    (closed : ∀ i y, G.Adj (f i) y → y ∈ Set.range f) :
    ∃ p, Nonempty (H ≃g (G.connectedComponentMk p).toSimpleGraph) := by
  classical
  obtain ⟨i⟩ := conn.nonempty
  let C := G.connectedComponentMk (f i)
  let g : H →g G := ⟨f, fun h => (adj _ _).mpr h⟩
  have mem (j : U) : f j ∈ C := by
    change G.connectedComponentMk (f j) = G.connectedComponentMk (f i)
    apply SimpleGraph.ConnectedComponent.sound
    exact (conn.preconnected j i).map g
  let e : U → C := fun j => ⟨f j, mem j⟩
  have step {v w : V} (p : G.Walk v w) :
      v ∈ Set.range f → w ∈ Set.range f := by
    induction p with
    | nil => exact id
    | cons h _ ih =>
      rintro ⟨j, rfl⟩
      exact ih (closed j _ h)
  have surj : Function.Surjective e := by
    rintro ⟨v, hv⟩
    change G.connectedComponentMk v = G.connectedComponentMk (f i) at hv
    obtain ⟨p⟩ := (SimpleGraph.ConnectedComponent.exact hv).symm
    obtain ⟨j, hj⟩ := step p ⟨i, rfl⟩
    exact ⟨j, Subtype.ext hj⟩
  let b := Equiv.ofBijective e ⟨fun _ _ h => inj (congrArg Subtype.val h), surj⟩
  exact ⟨f i, ⟨⟨b, fun {j k} => adj j k⟩⟩⟩

/-- Kalmynin's existence of an induced embedding into the symmetry graph of
the positive integers. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → ∀ G : SimpleGraph (Fin n), G.Connected →
  ∃ a : Fin n → ℕ, Function.Injective a ∧ (∀ i, 0 < a i) ∧
    ∀ i j, i ≠ j → (Nat.dist (a i) (a j) = Nat.gcd (a i) (a j) ↔ G.Adj i j)

/-- Ordinary qualitative Dickson for admissible finite lists of linear
integer forms of positive slope, with arbitrarily large parameters. -/
def H2 : Prop := ∀ fs : List (ℤ × ℤ), (∀ f ∈ fs, 0 < f.1) →
    (∀ p : ℕ, p.Prime → ∃ x : ZMod p, ∀ f ∈ fs,
      (f.1 : ZMod p) * x + (f.2 : ZMod p) ≠ 0) →
    ∀ B : ℕ, ∃ t : ℕ, B < t ∧
      ∀ f ∈ fs, (f.1 * (t : ℤ) + f.2).natAbs.Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a358312.main := by
  intro h1 h2 n hn G conn
  obtain ⟨b, binj, bpos, badj⟩ := h1 n hn G conn
  let c := (n+1).factorial
  have hc : 0 < c := Nat.factorial_pos _
  have heven : 2 ∣ c := Nat.dvd_factorial (by decide) (by omega)
  let a : Fin n → ℕ := fun i => c * b i
  have ainj : Function.Injective a := fun i j h =>
    binj (Nat.eq_of_mul_eq_mul_left hc h)
  have ha (i : Fin n) : 0 < a i ∧ c ∣ a i :=
    ⟨Nat.mul_pos hc (bpos i), dvd_mul_right _ _⟩
  obtain ⟨t, tprime, tlarge, primes, avoid⟩ :=
    OMA.LinearPrimeIsolation.isolated_pattern h2 hn a ha
  let f : Fin n → OddPrime := fun i =>
    ⟨a i * t + 1, primes i, by
      have hdiv : 2 ∣ a i*t := (heven.trans (ha i).2).trans (dvd_mul_right _ _)
      obtain ⟨k, hk⟩ := hdiv
      exact ⟨k, by omega⟩⟩
  have finj : Function.Injective f := by
    intro i j h
    have he : a i * t = a j * t := Nat.add_right_cancel (congrArg Subtype.val h)
    exact ainj (Nat.eq_of_mul_eq_mul_right tprime.pos he)
  apply graph_component conn f finj
  · intro i j
    by_cases hij : i = j
    · subst j
      simp [symmetryGraph]
    have ff : f i ≠ f j := fun h => hij (finj h)
    change (f i ≠ f j ∧
        Nat.dist (a i * t + 1) (a j * t + 1) = Nat.gcd (a i * t + 1 - 1) (a j * t + 1 - 1)) ↔ _
    rw [and_iff_right ff, Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.dist_add_add_right,
        Nat.dist_mul_right, Nat.gcd_mul_right]
    simp only [a, Nat.dist_mul_left, Nat.gcd_mul_left]
    rw [mul_left_inj' tprime.ne_zero, mul_right_inj' (ne_of_gt hc)]
    exact badj i j hij
  · intro i q hadj
    have h : q.val ≠ a i * t + 1 := fun he => hadj.1 (Subtype.ext he.symm)
    let d := Nat.dist (a i * t + 1) q.val
    have hd : 0 < d := by
      by_contra! hz
      apply h
      unfold d Nat.dist at hz
      omega
    have dd : d ∣ a i * t := by
      have he := hadj.2
      change d = Nat.gcd (a i * t + 1 - 1) (q.val - 1) at he
      rw [he, Nat.add_sub_cancel]
      exact Nat.gcd_dvd_left _ _
    have hp : q.val.Prime := q.property.1
    have qform : q.val = a i * t + 1 + d ∨ q.val = a i * t + 1 - d := by
      unfold d Nat.dist
      omega
    rcases divisor_split tprime dd with hda | ⟨k, hka, hdk⟩
    · rcases qform with he | he
      · exact ((avoid i d hd hda).1 (he ▸ hp)).elim
      · exact ((avoid i d hd hda).2.1 (he ▸ hp)).elim
    · have hk : 0 < k := by
        by_contra! hz
        have : k = 0 := by omega
        simp [this, hdk] at hd
      have hbound := Nat.le_of_dvd (ha i).1 hka
      rcases qform with he | he
      · have he' : q.val = (a i + k) * t + 1 := by rw [he, hdk, Nat.add_mul]; omega
        by_contra hn
        apply (avoid i k hk hka).2.2.1 _ (he' ▸ hp)
        intro j hj
        exact hn ⟨j, Subtype.ext (by change a j * t + 1 = q.val; rw [he', hj])⟩
      · have he' : q.val = (a i - k) * t + 1 := by
          rw [he, hdk, Nat.sub_mul]
          have := Nat.mul_le_mul_right t hbound
          omega
        by_contra hn
        apply (avoid i k hk hka).2.2.2 _ (he' ▸ hp)
        intro j hj
        exact hn ⟨j, Subtype.ext (by change a j * t + 1 = q.val; rw [he', hj])⟩

end OMA.R_oeis_a358312_R1
