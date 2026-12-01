import OMAStatements.S_oeis_a347637
import Mathlib

/-!
# A347637: reduce the K4 pebbling conjecture to unbounded odd losing totals

Source: Barker et al., Conjecture 3, https://cs.uwaterloo.ca/journals/JIS/VOL27/Wong/wong43.pdf
and https://oeis.org/A347637.
Every even total has a losing position: put the same number on a paired set
of two vertices, and answer each move with its image under the involution
swapping the two pairs of vertices. The reply stays legal and restores both
equalities, including when the first move goes between paired vertices.
Distribute smaller totals with no legal move. The uniform-level alternation
from the source paper then makes unbounded odd losing totals sufficient.
-/

namespace OMA.R_oeis_a347637_R1
open OMA.S_oeis_a347637
open scoped BigOperators

private def total (c : Position) : ℕ := ∑ i, c i

private theorem move_total (k : ℕ) (c : Position) (i j : Fin 4)
    (hn : i ≠ j) (hi : k+1 ≤ c i) : total (move k c i j) + 1 = total c := by
  fin_cases i <;> fin_cases j <;>
    simp [move, total, Fin.sum_univ_four] at hn hi ⊢ <;> omega

private theorem legal_of_big (k : ℕ) (c : Position) (h : 4*k < total c) :
    ∃ i j : Fin 4, i ≠ j ∧ k+1 ≤ c i := by
  by_contra! hn
  have h0 : c 0 ≤ k := by
    have := hn 0 1 (by decide)
    omega
  have h1 : c 1 ≤ k := by
    have := hn 1 0 (by decide)
    omega
  have h2 : c 2 ≤ k := by
    have := hn 2 0 (by decide)
    omega
  have h3 : c 3 ≤ k := by
    have := hn 3 0 (by decide)
    omega
  simp [total, Fin.sum_univ_four] at h
  omega

private theorem wins_iff (k : ℕ) (c : Position) :
    nextWins k c = true ↔
      ∃ i j : Fin 4, i ≠ j ∧ k+1 ≤ c i ∧ nextWins k (move k c i j) = false := by
  cases heq : total c with
  | zero =>
    have hand (i : Fin 4) : c i = 0 := by
      have := Finset.single_le_sum (f := c) (fun a _ => Nat.zero_le (c a))
        (Finset.mem_univ i)
      change c i ≤ total c at this
      omega
    constructor
    · change winsWithFuel k (total c) c = true → _
      rw [heq]
      simp [winsWithFuel]
    · rintro ⟨i,j,_,hi,_⟩
      rw [hand i] at hi
      omega
  | succ n =>
    unfold nextWins
    change winsWithFuel k (total c) c = true ↔ _
    rw [heq, winsWithFuel]
    simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
      decide_eq_true_eq, Bool.not_eq_true']
    constructor
    · rintro ⟨i,j,⟨hn,hi⟩,hw⟩
      refine ⟨i,j,hn,hi,?_⟩
      have ht := move_total k c i j hn hi
      have hft : total (move k c i j) = n := by omega
      change winsWithFuel k (total (move k c i j)) (move k c i j) = false
      rwa [hft]
    · rintro ⟨i,j,hn,hi,hw⟩
      have ht := move_total k c i j hn hi
      have hft : total (move k c i j) = n := by omega
      exact ⟨i,j,⟨hn,hi⟩, hft ▸ hw⟩

private def flip (i : Fin 4) : Fin 4 := ![1,0,3,2] i
private def Paired (c : Position) : Prop := c 0 = c 1 ∧ c 2 = c 3

private theorem paired_reply {k : ℕ} {c : Position} (hc : Paired c)
    {i j : Fin 4} (hij : i ≠ j) (hi : k+1 ≤ c i) :
    flip i ≠ flip j ∧ k+1 ≤ move k c i j (flip i) ∧
      Paired (move k (move k c i j) (flip i) (flip j)) := by
  fin_cases i <;> fin_cases j <;> simp [flip, Paired, move] at hc hij hi ⊢ <;> omega

private theorem paired_losing (k : ℕ) (c : Position) (hc : Paired c) :
    nextWins k c = false := by
  have all : ∀ n : ℕ, ∀ c : Position, total c = n → Paired c → nextWins k c = false := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a ht ha
      by_contra hnl
      have hw : nextWins k a = true := Bool.eq_true_of_not_eq_false hnl
      obtain ⟨i,j,hn,hi,hwin⟩ := (wins_iff k a).mp hw
      obtain ⟨hn',hi',hp⟩ := paired_reply ha hn hi
      let b := move k a i j
      let d := move k b (flip i) (flip j)
      have ht1 : total b + 1 = total a := move_total k a i j hn hi
      have ht2 : total d + 1 = total b := move_total k b (flip i) (flip j) hn' hi'
      have hd := ih (total d) (by omega) d rfl hp
      have hb := (wins_iff k b).mpr ⟨flip i,flip j,hn',hi',hd⟩
      change nextWins k b = false at hwin
      rw [hwin] at hb
      contradiction
  exact all (total c) c rfl hc

theorem even_exists (k m : ℕ) (he : Even m) :
    ∃ c : Position, total c = m ∧ nextWins k c = false := by
  obtain ⟨t,rfl⟩ := he
  refine ⟨![t,t,0,0], ?_, paired_losing _ _ ?_⟩
  · simp [total, Fin.sum_univ_four]
  · simp [Paired]

theorem terminal_exists (k m : ℕ) (h : m ≤ 4*k) :
    ∃ c : Position, total c = m ∧ nextWins k c = false := by
  let c : Position := ![min m k, min (m-k) k, min (m-2*k) k, min (m-3*k) k]
  have ht : total c = m := by
    simp [c, total, Fin.sum_univ_four]
    omega
  have hc (i : Fin 4) : c i ≤ k := by
    fin_cases i <;> simp [c]
  refine ⟨c,ht,?_⟩
  by_contra hbad
  obtain ⟨i,j,_,hi,_⟩ := (wins_iff k c).mp (Bool.eq_true_of_not_eq_false hbad)
  have := hc i
  omega

/-- The first total above the terminal range is still covered. -/
theorem first_odd_after_terminal (k : ℕ) (hk : 0 < k) :
    ∃ c : Position, total c = 4*k+1 ∧ nextWins k c = false := by
  let c : Position := ![k+1,k,k,k]
  refine ⟨c,by simp [c,total,Fin.sum_univ_four] <;> omega,?_⟩
  by_contra hb
  obtain ⟨i,j,hn,hi,hbad⟩ := (wins_iff k c).mp (Bool.eq_true_of_not_eq_false hb)
  have hij : j ≠ i := Ne.symm hn
  have hr : k+1 ≤ move k c i j j := by
    fin_cases i <;> fin_cases j <;> simp [c,move] at hn hi ⊢ <;> omega
  let d := move k (move k c i j) j i
  have hd (t : Fin 4) : d t ≤ k := by
    fin_cases i <;> fin_cases j <;> fin_cases t <;> simp [d,c,move] at hn hi ⊢ <;> omega
  have hdl : nextWins k d = false := by
    by_contra hbd
    obtain ⟨u,v,_,hu,_⟩ := (wins_iff k d).mp (Bool.eq_true_of_not_eq_false hbd)
    exact (Nat.not_le_of_lt (Nat.lt_succ_of_le (hd u))) hu
  have h := (wins_iff k (move k c i j)).mpr ⟨j,i,hij,hr,hdl⟩
  rw [hbad] at h
  contradiction

/-- Above the terminal range a uniform winning level forces alternating levels. -/
private theorem uniform_alt (k m : ℕ) (hm : 4*k < m)
    (hwin : ∀ c : Position, total c = m → nextWins k c = true) :
    ∀ d : ℕ, ∀ c : Position, total c = m+d → (nextWins k c = true ↔ Even d) := by
  intro d
  induction d with
  | zero =>
    intro c hc
    simp [hwin c (by omega : total c = m)]
  | succ d ih =>
    intro c hc
    rw [wins_iff]
    constructor
    · rintro ⟨i,j,hn,hi,hl⟩
      have ht := move_total k c i j hn hi
      rw [Nat.even_iff] at ⊢
      by_contra h
      have hd : Even d := by rw [Nat.even_iff]; omega
      have bad := (ih (move k c i j) (by omega)).mpr hd
      rw [hl] at bad
      contradiction
    · intro hd
      obtain ⟨i,j,hn,hi⟩ := legal_of_big k c (by omega)
      have ht := move_total k c i j hn hi
      have he : ¬Even d := by rw [Nat.even_iff] at hd ⊢; omega
      have hntrue := mt (ih (move k c i j) (by omega)).mp he
      exact ⟨i,j,hn,hi,Bool.eq_false_of_not_eq_true hntrue⟩

private theorem all_totals_from_unbounded_odd (k : ℕ)
    (hu : ∀ B : ℕ, ∃ m > B, Odd m ∧ ∃ c : Position,
      total c = m ∧ nextWins k c = false) :
    ∀ m : ℕ, ∃ c : Position, total c = m ∧ nextWins k c = false := by
  intro m
  by_cases hm : m ≤ 4*k
  · exact terminal_exists k m hm
  by_cases hme : Even m
  · exact even_exists k m hme
  by_contra hno
  have hwi (c : Position) (hc : total c = m) : nextWins k c = true := by
    apply Bool.eq_true_of_not_eq_false
    exact fun h => hno ⟨c,hc,h⟩
  obtain ⟨m',hmm,hm',c,hcm,hc⟩ := hu m
  have hd : Even (m'-m) := by
    rw [Nat.even_iff] at hme ⊢
    rw [Nat.odd_iff] at hm'
    omega
  have h := (uniform_alt k m (by omega) hwi (m'-m) c (by omega)).mpr hd
  rw [hc] at h
  contradiction


/-- Unbounded odd losing totals in the first open parameter. -/
def H1 : Prop := ∀ B : ℕ, ∃ m > B, Odd m ∧ ∃ c : Position,
  (∑ i, c i) = m ∧ nextWins 3 c = false

/-- Unbounded odd losing totals for each larger odd parameter. -/
def H2 : Prop := ∀ k : ℕ, Odd k → 5 ≤ k → ∀ B : ℕ, ∃ m > B, Odd m ∧ ∃ c : Position,
  (∑ i, c i) = m ∧ nextWins k c = false

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a347637.main := by
  intro h1 h2 k hk hmin m _
  by_cases h : k = 3
  · subst k
    exact all_totals_from_unbounded_odd 3 h1 m
  have h5 : 5 ≤ k := by rw [Nat.odd_iff] at hk; omega
  exact all_totals_from_unbounded_odd k (h2 k hk h5) m

/-- The registered claim in turn implies both unboundedness hypotheses. -/
theorem converse : (type_of% @OMA.S_oeis_a347637.main) → H1 ∧ H2 := by
  intro h
  constructor
  · intro B
    refine ⟨2*B+1, by omega, ⟨B, by omega⟩, ?_⟩
    exact h 3 (by decide) (by decide) (2*B+1) (by omega)
  · intro k hk h5 B
    refine ⟨2*B+1, by omega, ⟨B, by omega⟩, ?_⟩
    exact h k hk (by omega) (2*B+1) (by omega)

end OMA.R_oeis_a347637_R1
