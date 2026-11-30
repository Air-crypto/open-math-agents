import OMAStatements.S_oeis_a120890
import Mathlib

/-!
For each odd prime p, count primitive parametrizations with e - d = 2p.
These disjoint strips imply that the number of even legs through X divided
by X grows without bound, so the ratio of the nth even leg to n tends to zero.
-/

namespace A120890Even

open Finset Filter Topology OMA.S_oeis_a120890

private theorem odd_prime_sum (C : ℝ) :
    ∃ P : Finset Nat.Primes, (∀ p ∈ P, 3 ≤ p.val) ∧ C < ∑ p ∈ P, (1 : ℝ) / p.val := by
  classical
  let two : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hu : ∃ P : Finset Nat.Primes, C + 1 < ∑ p ∈ P, (1 : ℝ) / p.val := by
    by_contra! h
    apply Nat.Primes.not_summable_one_div
    exact summable_of_sum_le (fun p => by positivity) h
  obtain ⟨P,hP⟩ := hu
  refine ⟨P.erase two, ?_, ?_⟩
  · intro p hp
    have hn := (Finset.mem_erase.mp hp).1
    have hb := p.prop.two_le
    by_contra! h
    apply hn
    exact Subtype.ext (show p.val = 2 by omega)
  · by_cases htwo : two ∈ P
    · have he := Finset.sum_erase_add P (fun p : Nat.Primes => (1 : ℝ) / p.val) htwo
      have ht : (1 : ℝ) / two.val = 1 / 2 := rfl
      rw [ht] at he
      linarith
    · simpa [Finset.erase_eq_of_notMem htwo] using (show C < ∑ p ∈ P, (1 : ℝ) / p.val by linarith)

private def blockSize (p : Nat.Primes) : ℕ := 4 * p.val ^ 2

private def fiber (X : ℕ) (p : Nat.Primes) : Finset (ℕ × ℕ) :=
  range (X / blockSize p) ×ˢ range (p.val / 2)

private def stripPoint (u : Σ _ : Nat.Primes, ℕ × ℕ) : ℕ × ℕ :=
  let d := 2 * u.1.val * u.2.1 + 2 * u.2.2 + 1
  (d, d + 2 * u.1.val)

private theorem vast_even_count (M : ℕ) :
    ∃ N : ℕ, ∀ X ≥ N, M * X ≤ (legsThrough false X).card := by
  classical
  obtain ⟨P,hP,hlarge⟩ := odd_prime_sum (24 * M)
  refine ⟨P.sup (fun p => 2 * blockSize p), fun X hX => ?_⟩
  have hcard : ∑ p ∈ P, (X / blockSize p) * (p.val / 2) ≤ (legsThrough false X).card := by
    calc
      _ = (P.sigma (fiber X)).card := by simp [Finset.card_sigma, fiber]
      _ ≤ _ := by
        apply Finset.card_le_card_of_injOn stripPoint
        · intro u hu
          obtain ⟨p, i, j⟩ := u
          have ⟨hp, hij⟩ := Finset.mem_sigma.mp (show (⟨p, i, j⟩ : Σ _ : Nat.Primes, ℕ × ℕ) ∈ _ from hu)
          rcases Finset.mem_product.mp hij with ⟨hi,hj⟩
          have hi := Finset.mem_range.mp hi
          have hj := Finset.mem_range.mp hj
          change i < X / blockSize p at hi
          change j < p.val / 2 at hj
          have hp3 := hP p hp
          let d := 2 * p.val * i + 2 * j + 1
          have hd : d + p.val ≤ 2 * p.val * (i+1) := by
            have hj' : 2*j+1 < p.val := by omega
            dsimp [d]
            rw [Nat.mul_succ]
            omega
          have hcop : d.Coprime (d + 2 * p.val) := by
            rw [Nat.coprime_self_add_right, Nat.coprime_mul_iff_right]
            constructor
            · exact Nat.coprime_two_right.mpr ⟨p.val*i+j, by dsimp [d]; ring⟩
            · rw [Nat.coprime_comm, p.prop.coprime_iff_not_dvd]
              have hd' : d % p.val = 2*j+1 := by
                have hj' : 2*j+1 < p.val := by omega
                dsimp [d]
                rw [show 2*p.val*i+2*j+1 = (2*i)*p.val+(2*j+1) by ring]
                simp [Nat.add_mod, Nat.mod_eq_of_lt hj']
              rw [Nat.dvd_iff_mod_eq_zero, hd']
              omega
          have hleg : leg false d (d + 2 * p.val) = 2 * p.val * (d + p.val) := by
            simp only [leg, Bool.false_eq_true, if_false]
            have hsub : (d + 2*p.val)^2 - d^2 = 2 * (2*p.val*(d+p.val)) := by
              have he : (d + 2*p.val)^2 = 2 * (2*p.val*(d+p.val)) + d^2 := by ring
              omega
            rw [hsub]
            omega
          have hl : leg false d (d+2*p.val) ≤ X := by
            rw [hleg]
            calc
              _ ≤ 2*p.val*(2*p.val*(i+1)) := Nat.mul_le_mul_left _ hd
              _ = (i+1)*blockSize p := by unfold blockSize; ring
              _ ≤ (X / blockSize p)*blockSize p := Nat.mul_le_mul_right _ (by omega)
              _ ≤ X := Nat.div_mul_le_self _ _
          have hdX : d+2*p.val ≤ X := by
            rw [hleg] at hl
            refine le_trans ?_ hl
            have hm : d+p.val ≤ p.val * (d+p.val) := Nat.le_mul_of_pos_left _ p.prop.pos
            calc
              _ ≤ 2*(d+p.val) := by omega
              _ ≤ 2*(p.val*(d+p.val)) := Nat.mul_le_mul_left _ hm
              _ = _ := by ring
          have hdodd : d % 2 = 1 := by
            dsimp [d]
            rw [Nat.mul_assoc]
            omega
          change (d, d+2*p.val) ∈ legsThrough false X
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, ?_⟩
          exact ⟨by dsimp [d]; omega, by omega, hdodd, by omega, hcop, hl⟩
        · intro u hu v hv he
          obtain ⟨p, i, j⟩ := u
          obtain ⟨q, k, l⟩ := v
          have p_mem := (Finset.mem_sigma.mp hu).2
          have q_mem := (Finset.mem_sigma.mp hv).2
          have hj := Finset.mem_range.mp (Finset.mem_product.mp p_mem).2
          have hl := Finset.mem_range.mp (Finset.mem_product.mp q_mem).2
          have h1 := congrArg Prod.fst he
          have h2 := congrArg Prod.snd he
          simp only [stripPoint] at h1 h2
          have hpq : p.val = q.val := by omega
          have heq : p = q := Subtype.ext hpq
          subst q
          have hp := p.prop.pos
          have hmod (u v : ℕ) (hv : v < p.val / 2) :
              (2*p.val*u+2*v+1) % (2*p.val) = 2*v+1 := by
            have hlt : 2*v+1 < 2*p.val := by omega
            rw [show 2*p.val*u+2*v+1 = u*(2*p.val)+(2*v+1) by ring]
            simp [Nat.add_mod, Nat.mod_eq_of_lt hlt]
          have hrem := congrArg (· % (2*p.val)) h1
          rw [hmod i j hj, hmod k l hl] at hrem
          have hjl : j=l := by omega
          subst l
          have hmul : (2*p.val)*i = (2*p.val)*k := by omega
          have hik : i=k := Nat.eq_of_mul_eq_mul_left (by positivity) hmul
          simp [hik]
  have each (p : Nat.Primes) (hp : p ∈ P) :
      (X : ℝ) * (1 / p.val) ≤ 24 * ((X / blockSize p) * (p.val / 2) : ℕ) := by
    let D := blockSize p
    let A := X / D
    let B := p.val / 2
    have hD : 0 < D := by have := p.prop.pos; unfold D blockSize; positivity
    have hDle : 2*D ≤ X := (Finset.le_sup (f := fun p => 2*blockSize p) hp).trans hX
    have hA : 1 ≤ A := Nat.le_div_iff_mul_le hD |>.mpr (by omega)
    have hm : X % D < D := Nat.mod_lt _ hD
    have he : X % D + D*A = X := Nat.mod_add_div _ _
    have hDA : D ≤ D*A := by simpa using Nat.mul_le_mul_left D hA
    have h1 : X ≤ 2*(D*A) := by omega
    have h2 : p.val ≤ 3*B := by have := hP p hp; dsimp [B]; omega
    have hp0 : (0 : ℝ) < p.val := by exact_mod_cast p.prop.pos
    have h1r : (X : ℝ) ≤ 8 * (p.val : ℝ)^2 * A := by
      unfold D blockSize at h1
      exact_mod_cast (show X ≤ 8 * p.val^2 * A by linarith only [h1])
    have h2r : (p.val : ℝ) ≤ 3 * B := by exact_mod_cast h2
    change (X : ℝ) * (1 / p.val) ≤ 24 * (↑(A * B) : ℝ)
    rw [mul_one_div, div_le_iff₀ hp0, Nat.cast_mul]
    have hab : (0 : ℝ) ≤ A := Nat.cast_nonneg _
    calc
      _ ≤ 8 * (p.val : ℝ)^2 * A := h1r
      _ ≤ _ := by
        have hnn := mul_nonneg (sub_nonneg.mpr h2r) (show (0 : ℝ) ≤ 8 * p.val * A by positivity)
        nlinarith only [hnn]
  have hsum := Finset.sum_le_sum each
  simp only [← Finset.mul_sum, ← Nat.cast_sum] at hsum
  have hbound : (∑ p ∈ P, (X / blockSize p) * (p.val / 2) : ℕ) ≤ (legsThrough false X).card := hcard
  have hb : ((∑ p ∈ P, (X / blockSize p) * (p.val / 2) : ℕ) : ℝ) ≤ ((legsThrough false X).card : ℝ) := by
    exact_mod_cast hbound
  have h := mul_le_mul_of_nonneg_left hlarge.le (Nat.cast_nonneg X)
  exact_mod_cast (show (M : ℝ)*X ≤ (legsThrough false X).card by nlinarith only [h,hsum,hb])

theorem even_limit :
    Tendsto (fun n : ℕ => (nthLeg false n : ℝ) / n) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    exact Filter.Eventually.of_forall (fun n => ha.trans_le (by positivity))
  · intro a ha
    obtain ⟨M,hM⟩ := exists_nat_gt (max 1 (2/a))
    have hM0 : 0 < M := by
      have := (le_max_left (1:ℝ) (2/a)).trans_lt hM
      exact_mod_cast (show (0 : ℝ) < M by linarith)
    have hMa : 2 / (M : ℝ) < a := by
      have hm := (le_max_right (1:ℝ) (2/a)).trans_lt hM
      have h := (div_lt_iff₀ ha).mp hm
      exact (div_lt_iff₀ (by positivity)).mpr (by simpa [mul_comm] using h)
    obtain ⟨N,hN⟩ := vast_even_count M
    filter_upwards [eventually_ge_atTop (M * (N+1))] with n hn
    have hnM : M ≤ n := (Nat.le_mul_of_pos_right _ (by omega)).trans hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hM0.trans_le hnM
    let X := n/M+1
    have hX : N ≤ X := by
      have aux : N+1 ≤ n/M := (Nat.le_div_iff_mul_le hM0).mpr (by simpa [mul_comm] using hn)
      dsimp [X]
      omega
    have hMX : n ≤ M * X := by
      have hmod := Nat.mod_lt n hM0
      have heq := Nat.mod_add_div n M
      dsimp [X]
      rw [Nat.mul_succ]
      omega
    have hleg : nthLeg false n ≤ X := Nat.sInf_le (hMX.trans (hN _ hX))
    have hXr : (X : ℝ) ≤ (n : ℝ) / M + 1 := by
      have hdiv : ((n/M : ℕ) : ℝ) ≤ (n : ℝ) / M := by
        apply (le_div_iff₀ (by positivity)).mpr
        exact_mod_cast Nat.div_mul_le_self n M
      simpa [X] using add_le_add_right hdiv (1 : ℝ)
    calc
      _ ≤ (X : ℝ) / n := div_le_div_of_nonneg_right (by exact_mod_cast hleg) hn0.le
      _ ≤ ((n : ℝ) / M + 1) / n := div_le_div_of_nonneg_right hXr hn0.le
      _ ≤ 2 / (M : ℝ) := by
        have hMn : (M : ℝ) ≤ n := by exact_mod_cast hnM
        have hMpos : (0 : ℝ) < M := by positivity
        apply (div_le_iff₀ hn0).mpr
        have h1 : (1 : ℝ) ≤ (n : ℝ) / M := (le_div_iff₀ hMpos).2 (by simpa using hMn)
        calc
          _ ≤ (n : ℝ) / M + (n : ℝ) / M := by
            simpa [add_comm] using add_le_add_left h1 ((n : ℝ) / M)
          _ = (2 / (M : ℝ)) * n := by ring
      _ < a := hMa

end A120890Even

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a120890.main) := by
  intro h
  have he : (0 : ℝ) = 1 / Real.pi := tendsto_nhds_unique A120890Even.even_limit h.2
  exact (one_div_pos.mpr Real.pi_pos).ne' he.symm
