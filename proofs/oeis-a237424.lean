import OMAStatements.S_oeis_a237424
import Mathlib

namespace DecimalFamilies
open OMA.S_oeis_a237424

private def R (es : List ℕ) := (es.map repunit).sum
private def P (es : List ℕ) := (es.map fun e => 10^e).sum

private theorem rep_mul (k : ℕ) : 9*repunit k+1=10^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [repunit,pow_succ,←ih]
    ring

private theorem relation (es : List ℕ) : 9*R es+es.length=P es := by
  induction es with
  | nil => rfl
  | cons k ks ih =>
    change 9*(repunit k+R ks)+(ks.length+1)=10^k+P ks
    linarith [rep_mul k]

private def down : List ℕ → List ℕ
  | [] => []
  | 0::ks => down ks
  | (k+1)::ks => k::down ks

private theorem desc (es : List ℕ) :
    (down es).length+es.count 0=es.length ∧
    P es=es.count 0+10*P (down es) ∧ R es=(down es).length+10*R (down es) := by
  induction es with
  | nil => simp [down,P,R]
  | cons k es ih =>
    obtain ⟨a,b,c⟩ := ih
    cases k with
    | zero =>
      simp only [down,List.count_cons_self,List.length_cons]
      change _ ∧ 1+P es=_ ∧ 0+R es=_
      omega
    | succ k =>
      simp only [down,List.length_cons,List.count_cons,beq_iff_eq,Nat.succ_ne_zero,if_false]
      change _ ∧ 10^(k+1)+P es= _ ∧ repunit (k+1)+R es=_
      change _ ∧ 10^(k+1)+P es=es.count 0+10*(10^k+P (down es)) ∧
        repunit (k+1)+R es=(down es).length+1+10*(repunit k+R (down es))
      rw [pow_succ,repunit]
      omega

private theorem down_count (es : List ℕ) (i : ℕ) : (down es).count i = es.count (i+1) := by
  induction es with
  | nil => rfl
  | cons k es ih => cases k <;> simp [down,List.count_cons,ih]

private theorem down_mem (es : List ℕ) (i : ℕ) : i ∈ down es ↔ i+1 ∈ es := by
  simp only [←List.count_pos_iff,down_count]

private theorem decimal_sum (es : List ℕ) (h : ∀ k, es.count k < 10) :
    (Nat.digits 10 (P es)).sum = es.length := by
  suffices aux : ∀ N : ℕ, ∀ l : List ℕ, (∀ k ∈ l, k < N) → (∀ k, l.count k < 10) →
      (Nat.digits 10 (P l)).sum=l.length by
    exact aux (es.sum+1) es (fun k hk => Nat.lt_succ_of_le (List.le_sum_of_mem hk)) h
  intro N
  induction N with
  | zero =>
    intro l h _
    have : l=[] := List.eq_nil_iff_forall_not_mem.mpr (by intro k hk; have := h k hk; omega)
    simp [this,P]
  | succ N ih =>
    intro l hb hc
    obtain ⟨hlen,hp,_⟩ := desc l
    have htail := ih (down l) (fun k hk => by have := hb _ ((down_mem l k).mp hk);omega)
      (fun k => (down_count l k) ▸ hc _)
    rw [hp]
    by_cases hz : l.count 0 ≠ 0 ∨ P (down l) ≠ 0
    · rw [Nat.digits_add _ (by decide) _ _ (hc 0) hz,List.sum_cons,htail]
      omega
    · push Not at hz
      simp only [hz.1,hz.2,Nat.zero_add,mul_zero, Nat.digits_zero,List.sum_nil] at *
      simp_all
      omega

private theorem increasing_rep (es : List ℕ) (hl : es.length ≤ 9) : IncreasingDigits (R es) := by
  suffices aux : ∀ N : ℕ, ∀ l : List ℕ, (∀ k ∈ l, k < N) → ∃ ds : List ℕ,
      Nat.ofDigits 10 ds = R l ∧ (∀ k ∈ ds,k ≤ l.length) ∧ ds.Pairwise (fun a b => b ≤ a) by
    obtain ⟨ds,hd,hb,hp⟩ := aux (es.sum+1) es (fun k hk => Nat.lt_succ_of_le (List.le_sum_of_mem hk))
    exact ⟨ds,hd,fun k hk => by have := hb k hk; omega,hp⟩
  intro N
  induction N with
  | zero =>
    intro l h
    have he : l=[] := List.eq_nil_iff_forall_not_mem.mpr (by intro k hk; have := h k hk; omega)
    exact ⟨[],by simp [he,R],by simp,by simp⟩
  | succ N ih =>
    intro l hb
    obtain ⟨ds,hd,hmax,hpair⟩ := ih (down l) (fun k hk => by have := hb _ ((down_mem l k).mp hk);omega)
    have ⟨hlen,_,hr⟩ := desc l
    refine ⟨(down l).length::ds,?_,?_,List.pairwise_cons.mpr ⟨hmax,hpair⟩⟩
    · rw [Nat.ofDigits_cons,hd]
      exact hr.symm
    · intro k hk
      rcases List.mem_cons.mp hk with rfl|hm <;> first | omega | exact (hmax k hm).trans (by omega)

private theorem rep_of_increasing {x : ℕ} (hx : IncreasingDigits x) :
    ∃ es : List ℕ, es.length=9 ∧ P es=9*x+9 := by
  obtain ⟨ds,hv,hmax,hp⟩ := hx
  have aux (l : List ℕ) (hl : l.Pairwise (fun a b => b ≤ a)) :
      ∃ es : List ℕ, es.length=l.headD 0 ∧ R es=Nat.ofDigits 10 l := by
    induction l with
    | nil => exact ⟨[],rfl,rfl⟩
    | cons k t ih =>
      obtain ⟨es,hlen,he⟩ := ih (List.pairwise_cons.mp hl).2
      have hle : es.length ≤ k := by
        rw [hlen]
        cases t with
        | nil => simp
        | cons v tail => exact (List.pairwise_cons.mp hl).1 v (by simp)
      refine ⟨es.map Nat.succ ++ List.replicate (k-es.length) 1,?_,?_⟩
      · simp [Nat.add_sub_of_le hle]
      · have hsucc (z : List ℕ) : R (z.map Nat.succ)=z.length+10*R z := by
          induction z with
          | nil => rfl
          | cons i t ih =>
            change repunit (i+1)+R (t.map Nat.succ)=t.length+1+10*(repunit i+R t)
            rw [repunit,ih]
            omega
        change R (_ ++ _) = k+10*Nat.ofDigits 10 t
        have happ (u v : List ℕ) : R (u++v)=R u+R v := by simp [R]
        rw [happ,hsucc,←he]
        simp [R,repunit]
        omega
  obtain ⟨es,hlen,he⟩ := aux ds hp
  have hb : es.length ≤ 9 := by
    rw [hlen]
    cases ds with
    | nil => simp
    | cons a t => exact Nat.le_of_lt_succ (hmax a (by simp))
  let l := es ++ List.replicate (9-es.length) 0
  have hlen' : l.length=9 := by simp [l]; omega
  refine ⟨l,hlen',?_⟩
  rw [← relation,hlen']
  have hr : R l=R es := by simp [l,R,repunit]
  rw [hr,he,hv]

private theorem increasing_of_powers {x : ℕ} (es : List ℕ) (hlen : es.length=9)
    (hp : P es=9*x+9) : IncreasingDigits x := by
  have := relation es
  have hR : R es=x := by omega
  rw [←hR]
  exact increasing_rep _ hlen.le

-- A nondecreasing decimal numeral is the sum of at most nine repunits.
private theorem digit_test {x : ℕ} (hx : IncreasingDigits x) :
    (Nat.digits 10 (9*x+9)).sum=9 := by
  obtain ⟨es,hlen,he⟩ := rep_of_increasing hx
  rw [←he,←hlen]
  exact decimal_sum es (fun k => by have := List.count_le_length (a:=k) (l:=es);omega)

-- The exceptional elements are 167, 1667, 16667, and so on.
private def tag (t : ℕ) := 15*repunit (t+2)+2
private def left (i : ℕ) := 1+3*repunit i
private def right (i : ℕ) := 1+6*repunit i

private theorem tag_three (t : ℕ) : 3*tag t = 5*10^(t+2)+1 := by
  unfold tag
  linarith [rep_mul (t+2)]

private theorem left_three (i : ℕ) : 3*left i = 10^i+2 := by
  unfold left
  linarith [rep_mul i]

private theorem right_three (i : ℕ) : 3*right i = 2*10^i+1 := by
  unfold right
  linarith [rep_mul i]

private theorem product_of_powers {x y : ℕ} (es : List ℕ) (hl : es.length=9)
    (hp : P es=(3*x)*(3*y)+9) : IncreasingDigits (x*y) :=
  increasing_of_powers es hl (hp.trans (by ring))

private theorem whole_good {x y : ℕ} (hx : x ∈ whole) (hy : y ∈ whole) :
    IncreasingDigits (x*y) := by
  obtain ⟨i,j,hi⟩ := hx
  obtain ⟨k,l,hk⟩ := hy
  apply product_of_powers [i+k,i+l,i,j+k,j+l,j,k,l,1] rfl
  rw [hi,hk]
  simp [P,pow_add]
  ring

private theorem left_whole (i : ℕ) : left i ∈ whole := by
  exact ⟨i,0,by simpa [Nat.add_assoc] using left_three i⟩

private theorem right_whole (i : ℕ) : right i ∈ whole := by
  exact ⟨i,i,by rw [right_three]; omega⟩

private theorem tag_left (i j : ℕ) : IncreasingDigits (tag i*left j) := by
  let k := i+2+j
  apply product_of_powers [k,k,k,k,k,i+3,j,1,0] rfl
  rw [tag_three,left_three]
  simp [P,k,pow_add]
  ring

private theorem tag_right (i j : ℕ) : IncreasingDigits (tag i*right j) := by
  let k := i+2
  apply product_of_powers [k+j+1,k,k,k,k,k,j,j,1] rfl
  rw [tag_three,right_three]
  simp [P,k,pow_add]
  ring

private theorem tag_square (i : ℕ) : IncreasingDigits (tag i*tag i) := by
  let k := i+i+4
  apply product_of_powers [k+1,k+1,k,k,k,k,k,i+3,1] rfl
  rw [tag_three]
  simp [P,k,pow_add]
  ring

private theorem tags_clash {i j : ℕ} (hij : i ≠ j) : ¬IncreasingDigits (tag i*tag j) := by
  let k := i+j+4
  let es := List.replicate 2 (k+1) ++ List.replicate 5 k ++
    List.replicate 5 (i+2) ++ List.replicate 5 (j+2) ++ [1]
  have hcount (v : ℕ) : es.count v < 10 := by
    simp [es,List.count_cons]
    split_ifs <;> dsimp [k] at * <;> omega
  have hp : P es = 9*(tag i*tag j)+9 := by
    calc
      P es = (3*tag i)*(3*tag j)+9 := by
        rw [tag_three,tag_three]
        simp [P,es,k,pow_add]
        ring
      _ = _ := by ring
  intro h
  have hg := digit_test h
  rw [←hp,decimal_sum es hcount] at hg
  change 18=9 at hg
  omega

private theorem tag_outside (i : ℕ) : tag i ∉ whole := by
  rintro ⟨p,q,h⟩
  rw [←rep_mul p,←rep_mul q] at h
  unfold tag at h
  omega
private def seed (t : ℕ) := insert (tag t) (leftFamily ∪ rightFamily)

private theorem family_whole {x : ℕ} (h : x ∈ leftFamily ∪ rightFamily) : x ∈ whole := by
  rcases h with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact left_whole i
  · exact right_whole i

private theorem tag_family {x : ℕ} (i : ℕ) (h : x ∈ leftFamily ∪ rightFamily) :
    IncreasingDigits (tag i*x) := by
  rcases h with ⟨j,rfl⟩|⟨j,rfl⟩
  · exact tag_left i j
  · exact tag_right i j

private theorem seed_good (t : ℕ) : HasProperty (seed t) := by
  constructor
  · intro x hx
    rcases hx with rfl|⟨i,rfl⟩|⟨i,rfl⟩ <;> first | exact Nat.succ_pos _ | simp
  · intro x hx y hy
    rcases hx with rfl|hx <;> rcases hy with rfl|hy
    · exact tag_square t
    · exact tag_family t hy
    · rw [Nat.mul_comm]
      exact tag_family t hx
    · exact whole_good (family_whole hx) (family_whole hy)

private theorem extend_seed (t : ℕ) :
    ∃ m, seed t ⊆ m ∧ Maximal HasProperty m := by
  apply zorn_subset_nonempty {s | HasProperty s} _ (seed t) (seed_good t)
  intro c hc hchain _
  refine ⟨⋃₀ c, ⟨?_,?_⟩, fun _ hs => Set.subset_sUnion_of_mem hs⟩
  · rintro x ⟨s,hs,hx⟩
    exact (hc hs).1 x hx
  · rintro x ⟨s,hs,hx⟩ y ⟨u,hu,hy⟩
    obtain ⟨v,hv,hsv,huv⟩ := hchain.directedOn s hs u hu
    exact (hc hv).2 x (hsv hx) y (huv hy)

private theorem left_sep (i j : ℕ) : left (i+1) ≠ right j := by
  cases j <;> simp [left,right,repunit] <;> omega

private theorem right_sep (i j : ℕ) : right (i+1) ≠ left j := by
  cases j <;> simp [left,right,repunit] <;> omega

private theorem left_strict : StrictMono left := by
  apply strictMono_nat_of_lt_succ
  intro i
  simp [left,repunit]
  omega

private theorem right_strict : StrictMono right := by
  apply strictMono_nat_of_lt_succ
  intro i
  simp [right,repunit]
  omega

private theorem tag_compatibility (i : ℕ) {y : ℕ} (hy : y ∈ whole) :
    IncreasingDigits (tag i*y) ↔ y ∈ leftFamily ∪ rightFamily := by
  refine ⟨?_,tag_family i⟩
  obtain ⟨p,q,hpq⟩ := hy
  intro hg
  by_cases hp : p=0
  · subst p
    exact Or.inl ⟨q,by change left q=y; have := left_three q; simp at hpq; omega⟩
  by_cases hq : q=0
  · subst q
    exact Or.inl ⟨p,by change left p=y; have := left_three p; simp at hpq; omega⟩
  by_cases heq : p=q
  · subst q
    exact Or.inr ⟨p,by change right p=y; have := right_three p; omega⟩
  let k := i+2
  let es := List.replicate 5 (k+p) ++ List.replicate 5 (k+q) ++ List.replicate 5 k ++ [p,q,1]
  have hcounts (v : ℕ) : es.count v < 10 := by
    simp [es,List.count_cons]
    split_ifs <;> omega
  have hsum : P es = 9*(tag i*y)+9 := by
    calc
      P es = (3*tag i)*(3*y)+9 := by
        rw [tag_three,hpq]
        simp [P,es,k,pow_add]
        ring
      _ = _ := by ring
  have hd := digit_test hg
  rw [←hsum,decimal_sum es hcounts] at hd
  change 18=9 at hd
  omega

private theorem intersection_exact {t : ℕ} {m : Set ℕ} (hs : seed t ⊆ m) (hm : HasProperty m) :
    m ∩ whole = leftFamily ∪ rightFamily := by
  ext x
  constructor
  · rintro ⟨hx,hw⟩
    exact (tag_compatibility t hw).mp (hm.2 _ (hs (Set.mem_insert _ _)) _ hx)
  · intro hx
    exact ⟨hs (Or.inr hx),family_whole hx⟩

def Exceptional (s : Set ℕ) : Prop :=
  s ≠ whole ∧ (∀ e : Set ℕ, e.Finite → s ≠ e ∪ leftFamily) ∧
    (∀ e : Set ℕ, e.Finite → s ≠ e ∪ rightFamily)

private theorem seed_exceptional {m : Set ℕ} {t : ℕ} (h : seed t ⊆ m) : Exceptional m := by
  refine ⟨?_,?_,?_⟩
  · intro he
    exact tag_outside t (he ▸ h (Set.mem_insert _ _))
  · intro e hf he
    have ht : Set.range (fun i => right (i+1)) ⊆ e := by
      rintro x ⟨i,rfl⟩
      have hr : right (i+1) ∈ m := h (Or.inr (Or.inr ⟨i+1,rfl⟩))
      have derive_mem : right (i+1) ∈ e ∪ leftFamily := he ▸ hr
      rcases derive_mem with hmem|⟨j,hj⟩
      · exact hmem
      · exact (right_sep i j hj.symm).elim
    exact Set.infinite_range_of_injective (right_strict.injective.comp Nat.succ_injective) (hf.subset ht)
  · intro e hf he
    have ht : Set.range (fun i => left (i+1)) ⊆ e := by
      rintro x ⟨i,rfl⟩
      have hl : left (i+1) ∈ m := h (Or.inr (Or.inl ⟨i+1,rfl⟩))
      have derive_mem : left (i+1) ∈ e ∪ rightFamily := he ▸ hl
      rcases derive_mem with hmem|⟨j,hj⟩
      · exact hmem
      · exact (left_sep i j hj.symm).elim
    exact Set.infinite_range_of_injective (left_strict.injective.comp Nat.succ_injective) (hf.subset ht)

/-- Infinitely many distinct maximal counterexamples, each meeting the original
    candidate set in exactly its two named subfamilies. -/
theorem many_exceptions :
    ∃ M : ℕ → Set ℕ, Function.Injective M ∧ ∀ i, Maximal HasProperty (M i) ∧
      Exceptional (M i) ∧ M i ∩ whole = leftFamily ∪ rightFamily := by
  choose M hseed hmax using extend_seed
  refine ⟨M,?_,fun i => ⟨hmax i, seed_exceptional (hseed i),intersection_exact (hseed i) (hmax i).1⟩⟩
  intro i j he
  by_contra hij
  have hi : tag i ∈ M i := hseed i (Set.mem_insert _ _)
  have hj : tag j ∈ M j := hseed j (Set.mem_insert _ _)
  exact tags_clash hij ((hmax j).1.2 _ (he ▸ hi) _ hj)

end DecimalFamilies

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a237424.main) := by
  intro h
  obtain ⟨M,_,hm⟩ := DecimalFamilies.many_exceptions
  obtain ⟨hmax,⟨hother,hl,hr⟩,_⟩ := hm 0
  rcases h (M 0) hmax with he|⟨e,hf,he⟩|⟨e,hf,he⟩
  · exact hother he
  · exact hl e hf he
  · exact hr e hf he
