import OMAStatements.S_arxiv_2210_12821
import Mathlib

namespace OMA.T2210

def rootSet {K : Type} [Field K] (β : K) : Set K := {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}

lemma three_ne {K : Type} [Field K] [Fintype K] (h : Fintype.card K % 3 ≠ 0) : (3 : K) ≠ 0 := by
  intro h3
  obtain ⟨p, hp⟩ := CharP.exists K
  haveI := hp
  have hpp : p.Prime := CharP.char_is_prime K p
  haveI := Fact.mk hpp
  obtain ⟨n, hn, hcard⟩ := FiniteField.card K p
  have : p ∣ 3 := by
    have := (CharP.cast_eq_zero_iff K p 3).1 (by simpa using h3)
    exact this
  have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_three).1 this
  subst hp3
  apply h
  rw [hcard]
  exact Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 n.ne_zero)

lemma key {K : Type} [Field K] (h3 : (3 : K) ≠ 0) (β x y : K)
    (hx : x ^ 3 - 3 * β * x ^ 2 - 1 = 0)
    (hE : x ^ 2 + x * y + y ^ 2 - 3 * β * (x + y) = 0) (h2 : 3 * β = 2 * x + y) :
    1 + 4 * β ^ 3 = 0 := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have h1 : x * (x + 2 * y) = 0 := by
    rw [h2] at hE; linear_combination -hE
  have h4 : x = -2 * y := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h hx0
    · linear_combination h
  have h5 : β = -y := by
    apply mul_left_cancel₀ h3
    rw [h2, h4]; ring
  subst h5
  rw [h4] at hx
  linear_combination (-1 : K) * hx

lemma double_root {K : Type} [Field K] (h3 : (3 : K) ≠ 0) (β : K)
    (h : (rootSet β).ncard = 2) : 1 + 4 * β ^ 3 = 0 := by
  obtain ⟨a, b, hab, hS⟩ := Set.ncard_eq_two.1 h
  have ha : a ^ 3 - 3 * β * a ^ 2 - 1 = 0 := by
    have : a ∈ rootSet β := by rw [hS]; simp
    exact this
  have hb : b ^ 3 - 3 * β * b ^ 2 - 1 = 0 := by
    have : b ∈ rootSet β := by rw [hS]; simp
    exact this
  have E1 : a ^ 2 + a * b + b ^ 2 - 3 * β * (a + b) = 0 := by
    have : (a - b) * (a ^ 2 + a * b + b ^ 2 - 3 * β * (a + b)) = 0 := by
      linear_combination ha - hb
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hab
    · exact h
  set c := 3 * β - a - b with hc
  have hfc : c ^ 3 - 3 * β * c ^ 2 - 1 = 0 := by
    rw [hc]; linear_combination ha + (3 * β - a - b - a) * E1
  have hcm : c ∈ ({a, b} : Set K) := by
    rw [← hS]; exact hfc
  have hsym : ∀ x y : K, x ^ 3 - 3 * β * x ^ 2 - 1 = 0 →
      x ^ 2 + x * y + y ^ 2 - 3 * β * (x + y) = 0 → 3 * β = 2 * x + y → 1 + 4 * β ^ 3 = 0 :=
    fun x y hx hE h2 => key h3 β x y hx hE h2
  have hcm' : c = a ∨ c = b := by simpa using hcm
  rcases hcm' with h | h
  · -- c = a
    have : 3 * β = 2 * a + b := by rw [hc] at h; linear_combination h
    exact hsym a b ha E1 this
  · have : 3 * β = 2 * b + a := by rw [hc] at h; linear_combination h
    exact hsym b a hb (by linear_combination E1) this

lemma part3 {K : Type} [Field K] (h3 : (3 : K) ≠ 0) (β : K) (h : 1 + 4 * β ^ 3 = 0) :
    {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0} = {-β, 2 * β} ∧ -β ≠ 2 * β := by
  refine ⟨?_, ?_⟩
  · ext t
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    have e : t ^ 3 - 3 * β * t ^ 2 - 1 = (t + β) * (t - 2 * β) ^ 2 := by
      linear_combination (-1 : K) * h
    rw [e]
    constructor
    · intro h0
      rcases mul_eq_zero.1 h0 with h1 | h1
      · left; linear_combination h1
      · right; have := pow_eq_zero_iff (two_ne_zero) |>.1 h1; linear_combination this
    · rintro (h1 | h1)
      · rw [h1]; ring
      · rw [h1]; ring
  · intro h0
    have : 3 * β = 0 := by linear_combination -h0
    have hb : β = 0 := by
      rcases mul_eq_zero.1 this with h1 | h1
      · exact absurd h1 h3
      · exact h1
    rw [hb] at h; norm_num at h

lemma set_eq {K : Type} [Field K] [Finite K] (h3 : (3 : K) ≠ 0) :
    {β : K | (rootSet β).ncard = 2} = {β : K | 1 + 4 * β ^ 3 = 0} := by
  ext β
  simp only [Set.mem_setOf_eq]
  constructor
  · exact double_root h3 β
  · intro h
    obtain ⟨h1, h2⟩ := part3 h3 β h
    show (rootSet β).ncard = 2
    unfold rootSet
    rw [h1]
    exact Set.ncard_pair h2

lemma cube_inj {K : Type} [Field K] [Fintype K] (hc : Fintype.card K % 3 = 2) :
    Function.Injective (fun x : K => x ^ 3) := by
  classical
  intro x y hxy
  simp only at hxy
  by_cases hy : y = 0
  · subst hy
    simpa using hxy
  have hx : x ≠ 0 := by
    rintro rfl
    apply hy
    have : y ^ 3 = 0 := by simpa using hxy.symm
    exact pow_eq_zero_iff (by norm_num) |>.1 this
  let u : Kˣ := Units.mk0 x hx / Units.mk0 y hy
  have hu3 : u ^ 3 = 1 := by
    simp only [u, div_pow]
    rw [div_eq_one]
    ext
    simpa using hxy
  have h1 : orderOf u ∣ 3 := orderOf_dvd_of_pow_eq_one hu3
  have h2 : orderOf u ∣ Fintype.card K - 1 := by
    rw [← Fintype.card_units]
    exact orderOf_dvd_card
  have hpos : 0 < Fintype.card K := Fintype.card_pos
  have h3 : orderOf u = 1 := by
    rcases (Nat.dvd_prime Nat.prime_three).1 h1 with h | h
    · exact h
    · rw [h] at h2; omega
  have : u = 1 := orderOf_eq_one_iff.1 h3
  have : x / y = 1 := by
    have := congrArg (fun z : Kˣ => (z : K)) this
    simpa [u] using this
  exact (div_eq_one_iff_eq hy).1 this

end OMA.T2210

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_12821.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ _ h2 hc
    have h3 : (3 : K) ≠ 0 := OMA.T2210.three_ne (by omega)
    have := OMA.T2210.set_eq h3 (K := K)
    show {β : K | (OMA.T2210.rootSet β).ncard = 2}.ncard = 1
    rw [this]
    have hinj := OMA.T2210.cube_inj hc
    have hsurj : Function.Surjective (fun x : K => x ^ 3) := Finite.surjective_of_injective hinj
    have h4 : (4 : K) ≠ 0 := by
      have : (4 : K) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2
    obtain ⟨b, hb⟩ := hsurj (-(1 / 4))
    rw [Set.ncard_eq_one]
    refine ⟨b, ?_⟩
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    simp only at hb
    constructor
    · intro hx
      apply hinj
      simp only
      rw [hb]
      field_simp
      linear_combination hx
    · rintro rfl
      rw [hb]
      field_simp
      ring
  · intro K _ _ h2 hc hno
    have h3 : (3 : K) ≠ 0 := OMA.T2210.three_ne (by omega)
    have := OMA.T2210.set_eq h3 (K := K)
    show {β : K | (OMA.T2210.rootSet β).ncard = 2}.ncard = 0
    rw [this, Set.ncard_eq_zero]
    ext β
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    apply hno
    refine ⟨-2 * β, ?_⟩
    linear_combination (-2 : K) * h
  · intro K _ h3 β h
    exact OMA.T2210.part3 h3 β h
