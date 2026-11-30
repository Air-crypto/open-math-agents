import OMAStatements.S_oeis_a327263

/-!
Halve the even entries of the multiplication table for row 3. The
products in the even/even case are the multiples of 3. In either
mixed-parity case they are the multiples of some `3*v+1` with `v>0`.
The odd/odd case gives odd table entries.

A composite integer congruent to 2 modulo 3 has a proper factor
congruent to 1 modulo 3. This identifies the missing even entries
above 2 as twice the primes congruent to 2 modulo 3.
Sources: https://oeis.org/A327263 and https://oeis.org/A307002.
-/

open OMA.S_oeis_a327263

private theorem even_table (m : ℕ) (hm : 0 < m) :
    (∃ a b : ℕ, 1 < a ∧ 1 < b ∧ U 3 a b = 2*m) ↔
      3 ∣ m ∨ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ m = u*(3*v+1) := by
  constructor
  · rintro ⟨a,b,ha,hb,he⟩
    have hpa : 0 < a/2 := by omega
    have hpb : 0 < b/2 := by omega
    by_cases ha' : a%2=0 <;> by_cases hb' : b%2=0
    · left
      refine ⟨(a/2)*(b/2), ?_⟩
      simp [U,offset,ha',hb'] at he
      have hh : 2*m = 2*(3*((a/2)*(b/2))) := by rw [← he]; ring
      omega
    · right
      refine ⟨a/2,b/2,hpa,hpb,?_⟩
      simp [U,offset,ha',hb'] at he
      have haeq : a = 2*(a/2) := by omega
      have hh : 2*m = 2*((a/2)*(3*(b/2)+1)) := by
        rw [← he]
        nth_rw 2 [haeq]
        ring
      omega
    · right
      refine ⟨b/2,a/2,hpb,hpa,?_⟩
      simp [U,offset,ha',hb'] at he
      have hbeq : b = 2*(b/2) := by omega
      have hh : 2*m = 2*((b/2)*(3*(a/2)+1)) := by
        rw [← he]
        nth_rw 2 [hbeq]
        ring
      omega
    · simp [U,offset,ha',hb'] at he
      have hodd : (a+b-1)%2 = 1 := by omega
      have hm0 := congrArg (fun n : ℕ => n % 2) he
      rw [Nat.add_mod, show (6*(a/2)*(b/2))%2 = 0 by
        rw [show 6*(a/2)*(b/2) = 2*(3*(a/2)*(b/2)) by ring]
        simp, hodd] at hm0
      omega
  · rintro (⟨v,hv⟩ | ⟨u,v,hu,hv,he⟩)
    · refine ⟨2,2*v,by decide,by omega,?_⟩
      rw [hv]
      have hmod : (2*v)%2 = 0 := by omega
      have hdiv : (2*v)/2 = v := by omega
      simp [U,offset,hmod,hdiv]
      ring
    · refine ⟨2*u,2*v+1,by omega,by omega,?_⟩
      rw [he]
      have hmod : (2*u)%2 = 0 := by omega
      have hdiv : (2*u)/2 = u := by omega
      have hdiv' : (2*v+1)/2 = v := by omega
      simp [U,offset,hmod,hdiv,hdiv']
      ring

private theorem prime_half_iff (m : ℕ) (hm : 1 < m) :
    Row 3 (2*m) ↔ m%3=2 ∧ m.Prime := by
  constructor
  · intro h
    have hmiss := h.2
    rw [even_table m (by omega)] at hmiss
    have h0 : m%3 ≠ 0 := fun hz => hmiss (Or.inl (Nat.dvd_of_mod_eq_zero hz))
    have h1 : m%3 ≠ 1 := by
      intro hz
      have he : m = 3*(m/3)+1 := by omega
      exact hmiss (Or.inr ⟨1,m/3,by decide,by omega,by simpa using he⟩)
    have h2 : m%3=2 := by omega
    refine ⟨h2,?_⟩
    by_contra! hn
    obtain ⟨u,v,hu,hv,he⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp hn
    have hUgt : 1 < u := by
      by_contra! hh
      interval_cases u <;> simp_all
    have hVgt : 1 < v := by
      by_contra! hh
      interval_cases v <;> simp_all
    have hp : (u*v)%3=2 := by rw [he]; exact h2
    rw [Nat.mul_mod] at hp
    have hr : u%3=1 ∨ v%3=1 := by
      have hbU := Nat.mod_lt u (by decide : 0 < 3)
      have hbV := Nat.mod_lt v (by decide : 0 < 3)
      interval_cases hU : u%3 <;> interval_cases hV : v%3 <;> omega
    apply hmiss
    right
    rcases hr with hU | hV
    · refine ⟨v,u/3,by omega,by omega,?_⟩
      have he' : u = 3*(u/3)+1 := by omega
      rw [← he',mul_comm]
      exact he.symm
    · refine ⟨u,v/3,by omega,by omega,?_⟩
      have he' : v = 3*(v/3)+1 := by omega
      rw [← he']
      exact he.symm
  · rintro ⟨h2,hp⟩
    refine ⟨by omega,?_⟩
    rw [even_table m (by omega)]
    rintro (h3 | ⟨u,v,hu,hv,he⟩)
    · have := Nat.mod_eq_zero_of_dvd h3
      omega
    · have hd : 3*v+1 ∣ m := ⟨u, by rw [he,mul_comm]⟩
      rcases (Nat.dvd_prime hp).mp hd with hz | hz <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a327263.main := by
  intro x hx hxEven
  let m := x/2
  have he : x = 2*m := by dsimp [m]; omega
  have hm : 1 < m := by omega
  rw [he, prime_half_iff m hm]
  constructor
  · rintro ⟨hmod,hp⟩
    exact ⟨by omega,2,m,Nat.prime_two,hp,rfl⟩
  · rintro ⟨hmod,p,q,hp,hq,heq⟩
    refine ⟨by omega,?_⟩
    have hd : 2 ∣ p*q := ⟨m, heq.symm⟩
    rcases Nat.prime_two.dvd_mul.mp hd with hd | hd
    · have hp2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
      have hq' : q=m := by rw [← hp2] at heq; omega
      simpa [hq'] using hq
    · have hq2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hd
      have hp' : p=m := by rw [← hq2,mul_comm p] at heq; omega
      simpa [hp'] using hp
