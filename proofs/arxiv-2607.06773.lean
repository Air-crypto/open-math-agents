import OMAStatements.S_arxiv_2607_06773
import Mathlib

namespace AC2607

lemma vsplit (r : ℕ) (hr : 3 ≤ r) :
    padicValNat 2 (r ^ 2 - 1) = padicValNat 2 (r + 1) + padicValNat 2 (r - 1) := by
  have h : r ^ 2 - 1 = (r + 1) * (r - 1) := by
    have := Nat.sq_sub_sq r 1
    simpa using this
  rw [h, padicValNat.mul (by omega) (by omega)]

lemma lte_bound (r m k : ℕ) (hr : 3 ≤ r) (hro : ¬ 2 ∣ r)
    (hkv : padicValNat 2 (r ^ 2 - 1) ≤ k) (hdiv : 2 ^ k ∣ r ^ m - 1) :
    2 ^ (k - padicValNat 2 (r ^ 2 - 1) + 1) ∣ m := by
  set v := padicValNat 2 (r ^ 2 - 1) with hv
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  have hrm : 1 < r ^ m := Nat.one_lt_pow hm.ne' (by omega)
  have hne : r ^ m - 1 ≠ 0 := by omega
  have hk : k ≤ padicValNat 2 (r ^ m - 1) := (padicValNat_dvd_iff_le hne).mp hdiv
  rcases Nat.even_or_odd m with he | ho
  · have h := padicValNat.pow_two_sub_one (by omega : 1 < r) hro hm.ne' he
    rw [← vsplit r hr] at h
    rw [padicValNat_dvd_iff_le hm.ne']
    omega
  · exfalso
    have he2 : Even (2 * m) := even_two_mul m
    have h := padicValNat.pow_two_sub_one (by omega : 1 < r) hro (by omega : 2 * m ≠ 0) he2
    rw [← vsplit r hr] at h
    have hvm : padicValNat 2 m = 0 := padicValNat.eq_zero_of_not_dvd (by
      rintro ⟨j, hj⟩; obtain ⟨i, hi⟩ := ho; omega)
    rw [padicValNat.mul (by norm_num) hm.ne', hvm] at h
    simp at h
    have hfac : r ^ (2 * m) - 1 = (r ^ m - 1) * (r ^ m + 1) := by
      rw [pow_mul', mul_comm]
      have := Nat.sq_sub_sq (r ^ m) 1
      simp at this
      rw [this]
    have hpos : r ^ m + 1 ≠ 0 := by omega
    rw [hfac, padicValNat.mul hne hpos] at h
    have h2 : 1 ≤ padicValNat 2 (r ^ m + 1) := by
      apply one_le_padicValNat_of_dvd hpos
      have : Odd (r ^ m) := Odd.pow (Nat.odd_iff.mpr (by omega))
      obtain ⟨j, hj⟩ := this
      exact ⟨j + 1, by omega⟩
    omega

lemma odd_coprime (t : ℤ) (ht : Odd t) : IsCoprime (2 : ℤ) t := by
  obtain ⟨j, rfl⟩ := ht
  exact ⟨-j, 1, by ring⟩

end AC2607

open AC2607 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2607_06773.main := by
  intro k r ℓ A hk hr hro hℓ
  set v := padicValNat 2 (r ^ 2 - 1) with hv
  set S := (Finset.range (2 ^ k)).filter fun n => ℓ * (r : ℤ) ^ n ≡ A [ZMOD 2 ^ k] with hS
  by_cases hkv : k + 1 ≤ v
  · calc S.card ≤ (Finset.range (2 ^ k)).card := Finset.card_filter_le _ _
      _ = 2 ^ k := Finset.card_range _
      _ ≤ 2 ^ (v - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · push Not at hkv
    have hvk : v ≤ k := by omega
    have hro' : ¬ 2 ∣ r := by
      intro h; obtain ⟨i, hi⟩ := hro; omega
    have hv1 : 1 ≤ v := by
      have h1 : r ^ 2 - 1 ≠ 0 := by
        have : 9 ≤ r ^ 2 := by nlinarith
        omega
      apply one_le_padicValNat_of_dvd h1
      rw [vsplit r hr] at *
      have : (r ^ 2 - 1) = (r + 1) * (r - 1) := by
        have := Nat.sq_sub_sq r 1; simpa using this
      rw [this]
      exact Dvd.dvd.mul_right (by obtain ⟨i, hi⟩ := hro; exact ⟨i + 1, by omega⟩) _
    set M := 2 ^ (k - v + 1) with hM
    have hMpos : 0 < M := by positivity
    have hsplit : 2 ^ k = M * 2 ^ (v - 1) := by
      rw [hM, ← pow_add]; congr 1; omega
    have key : ∀ n1 ∈ S, ∀ n2 ∈ S, n1 ≤ n2 → M ∣ n2 - n1 := by
      intro n1 h1 n2 h2 hle
      simp only [hS, Finset.mem_filter] at h1 h2
      obtain ⟨m, rfl⟩ : ∃ m, n2 = n1 + m := ⟨n2 - n1, by omega⟩
      rw [Nat.add_sub_cancel_left]
      have hd : (2 : ℤ) ^ k ∣ ℓ * (r : ℤ) ^ n1 * ((r : ℤ) ^ m - 1) := by
        have := (h1.2.trans h2.2.symm).dvd
        have he : ℓ * (r : ℤ) ^ (n1 + m) - ℓ * (r : ℤ) ^ n1 = ℓ * (r : ℤ) ^ n1 * ((r : ℤ) ^ m - 1) := by
          rw [pow_add]; ring
        rwa [he] at this
      have hcop : IsCoprime ((2 : ℤ) ^ k) (ℓ * (r : ℤ) ^ n1) := by
        apply IsCoprime.pow_left
        apply IsCoprime.mul_right (odd_coprime ℓ hℓ)
        apply IsCoprime.pow_right
        apply odd_coprime
        obtain ⟨i, hi⟩ := hro
        exact ⟨i, by rw [hi]; push_cast; ring⟩
      have hd2 : (2 : ℤ) ^ k ∣ (r : ℤ) ^ m - 1 := hcop.dvd_of_dvd_mul_left hd
      have hcast : (((r ^ m - 1 : ℕ)) : ℤ) = (r : ℤ) ^ m - 1 := by
        rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]; push_cast; ring
      have hd3 : 2 ^ k ∣ r ^ m - 1 := by
        rw [← hcast] at hd2
        exact_mod_cast hd2
      exact lte_bound r m k hr hro' hvk hd3
    have hinj : Set.InjOn (fun n => n / M) (S : Set ℕ) := by
      intro n1 h1 n2 h2 heq
      simp only at heq
      have hmod : n1 % M = n2 % M := by
        rcases le_total n1 n2 with h | h
        · exact ((Nat.modEq_iff_dvd' h).mpr (key n1 h1 n2 h2 h))
        · exact ((Nat.modEq_iff_dvd' h).mpr (key n2 h2 n1 h1 h)).symm
      rw [← Nat.div_add_mod n1 M, ← Nat.div_add_mod n2 M, heq, hmod]
    have hmaps : ∀ n ∈ S, n / M ∈ Finset.range (2 ^ (v - 1)) := by
      intro n hn
      simp only [hS, Finset.mem_filter, Finset.mem_range] at hn ⊢
      rw [Nat.div_lt_iff_lt_mul hMpos, mul_comm, ← hsplit]
      exact hn.1
    calc S.card ≤ (Finset.range (2 ^ (v - 1))).card :=
          Finset.card_le_card_of_injOn _ hmaps hinj
      _ = 2 ^ (v - 1) := Finset.card_range _
