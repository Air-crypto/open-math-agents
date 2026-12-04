import OMAStatements.S_arxiv_2011_03268
import Mathlib

namespace AC2011

open Finset

lemma geom_mul (x a b : ℕ) :
    ∑ i ∈ range (a * b), x ^ i = (∑ i ∈ range a, x ^ i) * ∑ i ∈ range b, (x ^ a) ^ i := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    rw [Finset.sum_mul, ← pow_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add]; ring

lemma geom_dvd (x a c : ℕ) : (∑ i ∈ range a, x ^ i) ∣ ∑ i ∈ range (a * c), x ^ i := by
  rw [geom_mul]; exact dvd_mul_right _ _

lemma ell_dvd_geom (ℓ y : ℕ) (hy : (y : ZMod ℓ) = 1) : ℓ ∣ ∑ i ∈ range ℓ, y ^ i := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [hy]; simp

lemma pow_dvd_geom (ℓ x : ℕ) (hx : (x : ZMod ℓ) = 1) :
    ∀ e : ℕ, ℓ ^ e ∣ ∑ i ∈ range (ℓ ^ e), x ^ i := by
  intro e
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, geom_mul]
    apply mul_dvd_mul ih
    apply ell_dvd_geom
    push_cast; rw [hx]; simp

lemma pp_dvd (N S : ℕ) (hN : N ≠ 0) (hS : S ≠ 0)
    (h : ∀ ℓ e : ℕ, ℓ.Prime → ℓ ^ e ∣ N → ℓ ^ e ∣ S) : N ∣ S := by
  rw [← Nat.factorization_le_iff_dvd hN hS]
  intro ℓ
  by_cases hℓ : ℓ.Prime
  · exact (hℓ.pow_dvd_iff_le_factorization hS).mp (h ℓ _ hℓ (Nat.ordProj_dvd N ℓ))
  · simp [Nat.factorization_eq_zero_of_not_prime _ hℓ]

end AC2011

open AC2011 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2011_03268.main := by
  intro N p q hp hpN hq1 hqN hqp d N' q' hd hNd hq'd k _
  have hN2 : 2 ≤ N := by omega
  have hN0 : N ≠ 0 := by omega
  -- q is coprime to N
  have hqcop : Nat.Coprime q N := by
    have := Nat.ModEq.gcd_eq hqp
    unfold Nat.Coprime; rw [this]; exact hpN
  have hdN : d ∣ N := hd ▸ Nat.gcd_dvd_left N (q - 1)
  have hdg : d ∣ q - 1 := hd ▸ Nat.gcd_dvd_right N (q - 1)
  have hqd : Nat.Coprime q d := Nat.Coprime.coprime_dvd_right hdN hqcop
  set L := N * d ^ (k + 1) with hL
  set m := Nat.totient L with hm
  have hqL : Nat.Coprime q L := Nat.Coprime.mul_right hqcop (Nat.Coprime.pow_right _ hqd)
  -- reduce from p to q
  have key : N ∣ ∑ i ∈ Finset.range m, q ^ i := by
    have hd0 : d ≠ 0 := by
      intro h0; rw [h0] at hdN; exact hN0 (Nat.eq_zero_of_zero_dvd hdN)
    have hL0 : L ≠ 0 := by positivity
    have hS0 : (∑ i ∈ Finset.range m, q ^ i) ≠ 0 := by
      have hm0 : 0 < m := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hL0)
      apply Nat.pos_iff_ne_zero.mp
      exact Finset.sum_pos (fun i _ => by positivity) ⟨0, Finset.mem_range.mpr hm0⟩
    apply pp_dvd N _ hN0 hS0
    intro ℓ e hℓ hℓN
    rcases Nat.eq_zero_or_pos e with he | he
    · subst he; simp
    by_cases hg : ℓ ∣ q - 1
    · -- ℓ divides d
      have hℓN1 : ℓ ∣ N := (dvd_pow_self ℓ he.ne').trans hℓN
      have hℓd : ℓ ∣ d := hd ▸ Nat.dvd_gcd hℓN1 hg
      have hpowL : ℓ ^ (e + 1) ∣ L := by
        rw [pow_succ]
        exact mul_dvd_mul hℓN (hℓd.trans (dvd_pow_self d (Nat.succ_ne_zero k)))
      have hem : ℓ ^ e ∣ m := by
        have := Nat.totient_dvd_of_dvd hpowL
        rw [Nat.totient_prime_pow_succ hℓ] at this
        exact (dvd_mul_right _ _).trans this
      obtain ⟨c, hc⟩ := hem
      rw [hc]
      refine (pow_dvd_geom ℓ q ?_ e).trans (geom_dvd q (ℓ ^ e) c)
      have h1 : ((q - 1 : ℕ) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hg
      have h2 : q = (q - 1) + 1 := by omega
      rw [h2]; push_cast; rw [h1]; simp
    · have hcop : Nat.Coprime (ℓ ^ e) (q - 1) :=
        Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hg)
      have hLd : L ∣ q ^ m - 1 :=
        (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mp (Nat.ModEq.pow_totient hqL).symm
      have hgeom : (∑ i ∈ Finset.range m, q ^ i) * (q - 1) + 1 = q ^ m := by
        have := geom_sum_mul_add (q - 1) m
        rwa [Nat.sub_add_cancel hq1] at this
      have : ℓ ^ e ∣ (q - 1) * ∑ i ∈ Finset.range m, q ^ i := by
        have h3 : q ^ m - 1 = (q - 1) * ∑ i ∈ Finset.range m, q ^ i := by
          rw [← hgeom]; simp [mul_comm]
        rw [← h3]
        exact (hℓN.trans (dvd_mul_right N _)).trans hLd
      exact hcop.dvd_of_dvd_mul_left this
  have hpq : ((p : ℕ) : ZMod N) = (q : ZMod N) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hqp.symm
  rw [← ZMod.natCast_eq_zero_iff] at key ⊢
  push_cast at key ⊢
  rw [hpq]; exact key
