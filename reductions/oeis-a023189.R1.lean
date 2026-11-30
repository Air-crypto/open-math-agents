import OMAStatements.S_oeis_a023189
import Mathlib

namespace OMA.R_oeis_a023189_R1
open OMA.S_oeis_a023189

private def allowed (w r : ℕ) : Finset ℕ :=
  (Finset.range w).filter (fun i => (r+i)%2≠0 ∧ (r+i)%3≠0)

private def observed (w a : ℕ) : Finset ℕ :=
  (Finset.range w).filter (fun i => (a+i).Prime)

private theorem sieve_table :
    ∀ n : Fin 7, ∀ j : Fin 6, ∀ p ∈ (allowed (2*n.val+1) j.val).powerset,
      0 ∈ p → 2*n.val ∈ p → p ∈ table (n.val+1) := by decide

private theorem recorded (n a : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 7) (ha : 3 < a)
    (h0 : 0 ∈ observed (2*n-1) a) (hl : 2*n-2 ∈ observed (2*n-1) a) :
    observed (2*n-1) a ∈ table n := by
  let j : Fin 6 := ⟨a%6,Nat.mod_lt _ (by decide)⟩
  have hs : observed (2*n-1) a ⊆ allowed (2*n-1) j.val := by
    intro i hi
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hi
    apply Finset.mem_filter.mpr ⟨hi,?_⟩
    change (a%6+i)%2≠0 ∧ (a%6+i)%3≠0
    have nd (d : ℕ) (hd : 1 < d) (hdl : d ≤ 3) : ¬ d ∣ a+i := by
      intro h
      rcases (Nat.dvd_prime hp).mp h with h|h <;> omega
    have two := nd 2 (by decide) (by decide)
    have three := nd 3 (by decide) (by decide)
    omega
  let v : Fin 7 := ⟨n-1,by omega⟩
  have e : 2*v.val+1=2*n-1 := by dsimp [v];omega
  have e' : 2*v.val=2*n-2 := by dsimp [v];omega
  have e'' : v.val+1=n := by dsimp [v];omega
  have lemma' := sieve_table v j
  rw [e,e',e''] at lemma'
  exact lemma' _ (Finset.mem_powerset.mpr hs) h0 hl

private theorem exact_at {w a : ℕ} {p : Finset ℕ} (hs : p ⊆ Finset.range w)
    (hp : ∀ i < w, (a+i).Prime ↔ i ∈ p) : observed w a=p := by
  ext i
  simp only [observed,Finset.mem_filter,Finset.mem_range]
  constructor
  · intro ⟨hw,hi⟩
    exact (hp i hw).mp hi
  · intro hi
    have hw := Finset.mem_range.mp (hs hi)
    exact ⟨hw,(hp i hw).mpr hi⟩

private theorem necessary {n : ℕ} {p : Finset ℕ} (hn : 1 ≤ n) (hn' : n ≤ 7)
    (h : recurring (2*n-1) p) : p ∈ table n := by
  obtain ⟨hs,h0,he,hi⟩ := h
  obtain ⟨a,⟨_,hp⟩,ha⟩ := hi.exists_gt 3
  have hactual := exact_at hs hp
  rw [←hactual] at h0 he ⊢
  exact recorded n a hn hn' ha h0 (by simpa [Nat.sub_sub] using he)

private theorem windows :
    ∀ n : Fin 7, ∀ p ∈ table (n.val+1),
      0 ∈ p ∧ 2*n.val ∈ p ∧ ∃ q ∈ table 7, ∃ d ∈ Finset.range (13-2*n.val),
      p = (Finset.range (2*n.val+1)).filter (fun i => d+i ∈ q) := by decide

private theorem shrink {w d : ℕ} {p q : Finset ℕ} (hd : d+w ≤ 13)
    (h0 : 0 ∈ p) (he : w-1 ∈ p)
    (hp : p=(Finset.range w).filter (fun i => d+i ∈ q)) (hq : recurring 13 q) :
    recurring w p := by
  refine ⟨hp ▸ Finset.filter_subset ..,h0,he,Set.infinite_iff_exists_gt.mpr ?_⟩
  intro N
  obtain ⟨a,⟨ha,hpatt⟩,hN⟩ := hq.2.2.2.exists_gt N
  refine ⟨a+d,⟨by omega,?_⟩,by omega⟩
  intro i hi
  rw [hp,Finset.mem_filter]
  simpa [Nat.add_assoc,Finset.mem_range,hi] using hpatt (d+i) (by omega)

private theorem sufficient (n : ℕ) {p : Finset ℕ} (hn : 1 ≤ n) (hn' : n ≤ 7)
    (hp : p ∈ table n) (h : ∀ q ∈ table 7, recurring 13 q) : recurring (2*n-1) p := by
  let v : Fin 7 := ⟨n-1,by omega⟩
  have e : v.val+1=n := by dsimp [v];omega
  have hwin := windows v
  rw [e] at hwin
  obtain ⟨h0,he,q,hq,d,hd,hs⟩ := hwin p hp
  have hd' := Finset.mem_range.mp hd
  have ew : 2*v.val+1=2*n-1 := by dsimp [v];omega
  rw [ew] at hs
  apply shrink (d:=d) (q:=q) (by omega) h0 _ hs (h q hq)
  convert he using 1
  omega

private def quints : Finset (Finset ℕ) := {{0,2,6,8,12},{0,4,6,10,12}}
private def residues : Finset ℕ := {1,17,19,29,31,47,67,89,137,139,529,551}
private def units (r : ℕ) : Finset ℕ :=
  (Finset.range 13).filter (fun i => (r+i).Coprime 2310)

private theorem maximal_words :
    ∀ q ∈ quints, 0 ∈ q ∧ 12 ∈ q ∧ q ⊆ Finset.range 13 ∧
      ∀ p ∈ table 7, q ⊆ p → p=q := by decide

private theorem every_other_word :
    ∀ p ∈ table 7, p ∉ quints → ∃ r ∈ residues, units r=p := by decide

private theorem residue_bounds :
    ∀ r ∈ residues, 0 ∈ units r ∧ 12 ∈ units r ∧ (units r).card ≤ 4 := by decide

private theorem quint_exact {q : Finset ℕ} (hq : q ∈ quints)
    (h : Set.Infinite {a : ℕ | ∀ i ∈ q, (a+i).Prime}) : recurring 13 q := by
  obtain ⟨h0,h12,hs,hm⟩ := maximal_words q hq
  refine ⟨hs,h0,h12,Set.infinite_iff_exists_gt.mpr ?_⟩
  intro N
  obtain ⟨a,ha,hn⟩ := h.exists_gt (max N 3)
  have incl : q ⊆ observed 13 a := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨hs hi,ha i hi⟩
  have actual : observed 13 a ∈ table 7 := recorded 7 a (by decide) (by decide) (by omega)
    (incl h0) (incl h12)
  have eq := hm _ actual incl
  refine ⟨a,⟨by omega,?_⟩,by omega⟩
  intro i hi
  rw [←eq]
  simp [observed,hi]

private theorem progression_exact {r : ℕ} (hr : r ∈ residues)
    (h : Set.Infinite {t : ℕ | ∀ i ∈ units r, (2310*t+r+i).Prime}) :
    recurring 13 (units r) := by
  obtain ⟨h0,h12,_⟩ := residue_bounds r hr
  refine ⟨Finset.filter_subset ..,h0,h12,Set.infinite_iff_exists_gt.mpr ?_⟩
  intro N
  obtain ⟨t,ht,hn⟩ := h.exists_gt (max N 1)
  refine ⟨2310*t+r,⟨by omega,?_⟩,by omega⟩
  intro i hi
  refine ⟨?_,fun hm => ht i hm⟩
  intro hp
  apply Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,?_⟩
  have cop : (2310*t+r+i).Coprime 2310 :=
    hp.coprime_iff_not_dvd.mpr (by intro hd;have := Nat.le_of_dvd (by decide : 0 < 2310) hd;omega)
  rw [show 2310*t+r+i=(r+i)+2310*t by omega,Nat.coprime_add_mul_left_left] at cop
  exact cop

/-- Each tuple of linear forms has no fixed prime divisor of its product.
    Two explicitly bounded test parameters suffice in each of the fourteen cases. -/
theorem no_local_obstruction (p : ℕ) (hp : p.Prime) :
    (∀ q ∈ quints, ∃ a : ℕ, ∀ i ∈ q, ¬ p ∣ a+i) ∧
    (∀ r ∈ residues, ∃ t : ℕ, ∀ i ∈ units r, ¬ p ∣ 2310*t+r+i) := by
  have pair {I : Finset ℕ} (f : ℕ → ℕ → ℕ) {a b : ℕ}
      (hc : (∏ i ∈ I, f a i).Coprime (∏ i ∈ I, f b i)) :
      ∃ t : ℕ, ∀ i ∈ I, ¬ p ∣ f t i := by
    have test (t : ℕ) (h : ¬ p ∣ ∏ i ∈ I, f t i) : ∀ i ∈ I, ¬ p ∣ f t i := by
      intro i hi hd
      exact h (dvd_trans hd (Finset.dvd_prod_of_mem _ hi))
    by_cases ha : p ∣ ∏ i ∈ I, f a i
    · refine ⟨b,test b (fun hb => ?_)⟩
      have := Nat.dvd_gcd ha hb
      rw [hc.gcd_eq_one] at this
      exact hp.not_dvd_one this
    · exact ⟨a,test a ha⟩
  constructor
  · have cert : ∀ q ∈ quints, ∃ b ∈ ([17,47] : List ℕ),
        (∏ i ∈ q, (1+i)).Coprime (∏ i ∈ q, (b+i)) := by decide
    intro q hq
    obtain ⟨b,_,hc⟩ := cert q hq
    exact pair (fun t i => t+i) hc
  · have cert : ∀ r ∈ residues, ∃ b ∈ ([1,2] : List ℕ),
        (∏ i ∈ units r, (r+i)).Coprime (∏ i ∈ units r, (2310*b+r+i)) := by decide
    intro r hr
    obtain ⟨b,_,hc⟩ := cert r hr
    apply pair (fun t i => 2310*t+r+i) (a:=0) (b:=b)
    simpa using hc

/-- Infinitely many prime translates of each of the two admissible quintuples.
    For large translates the other eight entries are automatically composite. -/
def H1 : Prop := ∀ p ∈ ({{0,2,6,8,12},{0,4,6,10,12}} : Finset (Finset ℕ)),
  Set.Infinite {a : ℕ | ∀ i ∈ p, (a+i).Prime}

/-- Twelve explicit prime-tuple problems. Each residue selects at most four
    affine forms; every unselected offset has a fixed small prime divisor. -/
def H2 : Prop := ∀ r ∈ ({1,17,19,29,31,47,67,89,137,139,529,551} : Finset ℕ),
  Set.Infinite {t : ℕ | ∀ i ∈ (Finset.range 13).filter (fun j => (r+j).Coprime 2310),
    (2310*t+r+i).Prime}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a023189.main := by
  intro h1 h2 n hn hn' p
  refine ⟨necessary hn hn',fun hp => sufficient n hn hn' hp ?_⟩
  intro q hq
  by_cases hmax : q ∈ quints
  · exact quint_exact hmax (h1 q hmax)
  · obtain ⟨r,hr,he⟩ := every_other_word q hq hmax
    exact he ▸ progression_exact hr (h2 r hr)

end OMA.R_oeis_a023189_R1
