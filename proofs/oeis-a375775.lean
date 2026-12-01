import OMAStatements.S_oeis_a375775

open OMA.S_oeis_a375775

private lemma avoiding_shift (r : ℕ) (hr : r.Prime) :
    ∃ a : ZMod r, ∀ i : ℕ, a + (i : ZMod r) * ((i : ZMod r) + 1) ≠ 0 := by
  let : Fact r.Prime := ⟨hr⟩
  by_cases h : r = 2
  · subst r
    refine ⟨1, fun i => ?_⟩
    generalize (i : ZMod 2) = z
    fin_cases z <;> decide +revert
  · obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod r) (by simpa [ZMod.ringChar_zmod_n] using h)
    have htwo : (2 : ZMod r) ≠ 0 := by
      change ((2 : ℕ) : ZMod r) ≠ 0
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      intro hn
      have := Nat.le_of_dvd (by decide : 0 < 2) hn
      exact h (by have := hr.two_le; omega)
    have hfour : (4 : ZMod r) ≠ 0 := by
      simpa only [show (4 : ZMod r) = 2 * 2 by ring] using mul_ne_zero htwo htwo
    refine ⟨(1 - a) / 4, fun i hz => ha ?_⟩
    refine ⟨2 * (i : ZMod r) + 1, ?_⟩
    have hm := congrArg (fun z : ZMod r => z * 4) hz
    change (((1 - a) / 4) + (i : ZMod r) * ((i : ZMod r) + 1)) * 4 = 0 * 4 at hm
    rw [add_mul, div_mul_cancel₀ _ hfour, zero_mul] at hm
    linear_combination -hm

/-- Under Dickson's conjecture, every positive finite run length occurs at
arbitrarily large lower twin primes. -/
theorem OMA.exact_run_of_dickson (hD : Dickson) (K B : ℕ) (hK : 1 ≤ K) :
    ∃ p > B, p.Prime ∧ (p + 2).Prime ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ K → (p + i * (i + 1)).Prime) ∧
      ¬ (p + (K + 1) * (K + 2)).Prime := by
  let c : ℕ := (K + 1) * (K + 2)
  obtain ⟨q, hqc, hq⟩ := Nat.exists_infinite_primes (c + 1)
  let f : Fin (K + 1) → ℤ := fun i => (i : ℕ) * ((i : ℕ) + (1 : ℤ)) - c
  have hl (r : ℕ) (hr : r.Prime) : ∃ x : ℤ, ∀ i, ¬ (r : ℤ) ∣ q * x + f i := by
    let : Fact r.Prime := ⟨hr⟩
    by_cases h : r = q
    · subst r
      refine ⟨0, fun i hd => ?_⟩
      have hi : (i : ℕ) * ((i : ℕ) + 1) < c := by
        have hi := i.isLt
        dsimp [c]
        exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (show (i : ℕ) < K + 1 by omega)
          (by omega)) (Nat.mul_le_mul_left _ (by omega))
      have hi' : (i : ℕ) * ((i : ℕ) + 1) ≤ c := hi.le
      have he : (q : ℤ) ∣ ((c - (i : ℕ) * ((i : ℕ) + 1) : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub hi']
        apply dvd_sub_comm.mpr
        simpa only [f, mul_zero, zero_add] using hd
      have hd' : q ∣ c - (i : ℕ) * ((i : ℕ) + 1) := by exact_mod_cast he
      have := Nat.le_of_dvd (show 0 < c - (i : ℕ) * ((i : ℕ) + 1) by omega) hd'
      omega
    · obtain ⟨a, ha⟩ := avoiding_shift r hr
      have hq0 : (q : ZMod r) ≠ 0 := by
        rw [ne_eq, ZMod.natCast_eq_zero_iff]
        intro hd
        exact h ((Nat.dvd_prime hq).mp hd |>.resolve_left hr.ne_one)
      let y : ZMod r := (a + c) / q
      refine ⟨y.val, fun i hd => ha i ?_⟩
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).2 hd
      push_cast [f] at hz
      rw [ZMod.natCast_zmod_val, show (q : ZMod r) * y = a + c by
        change (q : ZMod r) * ((a + c) / q) = a + c
        rw [mul_div_cancel₀ _ hq0]] at hz
      linear_combination hz
  obtain ⟨y, hy, hp⟩ := hD (K + 1) (fun _ => q) f (by omega)
    (fun _ => by exact_mod_cast hq.pos) hl (B + c + 2)
  let p := q * y - c
  have hcy : c ≤ q * y := by
    have := Nat.le_mul_of_pos_left y hq.pos
    omega
  have hpB : B < p := by
    have := Nat.le_mul_of_pos_left y hq.pos
    dsimp [p]
    omega
  have hprime (i : ℕ) (hi : i ≤ K) : (p + i * (i + 1)).Prime := by
    convert hp ⟨i, by omega⟩ using 1
    have hcast : (q : ℤ) * y + f ⟨i, by omega⟩ =
        ((p + i * (i + 1) : ℕ) : ℤ) := by
      dsimp [f, p]
      push_cast [Nat.cast_sub hcy]
      ring
    rw [hcast, Int.toNat_natCast]
  refine ⟨p, hpB, by simpa using hprime 0 (by omega),
    by simpa using hprime 1 hK, fun i _ hi => hprime i hi, ?_⟩
  change ¬ (p + c).Prime
  rw [show p + c = q * y by exact Nat.sub_add_cancel hcy]
  intro hp'
  rcases (Nat.dvd_prime hp').mp (dvd_mul_right q y) with h | h
  · exact hq.ne_one h
  · have := hq.two_le
    nlinarith

theorem OMA.solution : type_of% @OMA.S_oeis_a375775.main := by
  intro hD K
  obtain ⟨p, _, h₀, h₁, hs, _⟩ := OMA.exact_run_of_dickson hD (max K 1) 0 (le_max_right _ _)
  exact ⟨p, h₀, h₁, fun i hi hik => hs i hi (hik.trans (le_max_left _ _))⟩
