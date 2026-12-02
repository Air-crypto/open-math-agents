import OMAStatements.S_mo_403284
import Mathlib

namespace OMA.S_mo_403284.H

theorem exists_two_vals (K : Type) [Field K] [CharZero K] (n : ℕ) (f : MvPolynomial (Fin n) K)
    (hf : ∀ c : K, f ≠ MvPolynomial.C c) :
    ∃ p q : Fin n → K, MvPolynomial.eval p f ≠ MvPolynomial.eval q f := by
  by_contra h
  simp only [not_exists, not_not] at h
  apply hf (MvPolynomial.eval 0 f)
  apply MvPolynomial.funext
  intro x
  rw [MvPolynomial.eval_C]
  exact h x 0

end OMA.S_mo_403284.H

open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_403284.main := by
  intro K _ _ n hn f hf
  obtain ⟨p, q, hpq⟩ := OMA.S_mo_403284.H.exists_two_vals K n f hf
  let L := AlgebraicClosure K
  let i0 : Fin n := ⟨0, by omega⟩
  let u : Fin n → MvPolynomial (Fin n) K :=
    fun i => MvPolynomial.C (p i) + MvPolynomial.C (q i - p i) * MvPolynomial.X i0 ^ 2
  refine ⟨u, ?_⟩
  intro v
  let ρ : MvPolynomial (Fin n) L →ₐ[L] Polynomial L :=
    MvPolynomial.aeval (fun i => if i = i0 then Polynomial.X else 0)
  let ι : Polynomial L →ₐ[L] MvPolynomial (Fin n) L :=
    Polynomial.aeval (MvPolynomial.X i0)
  have ev : ∀ (t : L) (s : K), t ^ 2 = algebraMap K L s →
      Polynomial.eval t (ρ v) =
        algebraMap K L (MvPolynomial.eval (fun i => p i + (q i - p i) * s) f) := by
    intro t s hts
    have h : ((Polynomial.evalRingHom t).comp ρ.toRingHom).comp
        ((MvPolynomial.map (algebraMap K L)).comp (MvPolynomial.eval₂Hom MvPolynomial.C u)) =
        (algebraMap K L).comp (MvPolynomial.eval (fun i => p i + (q i - p i) * s)) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [ρ]
      · intro i
        simp [ρ, u, hts]
    have := congrArg (fun g => g f) h
    simpa [v] using this
  have hv : ι (ρ v) = v := by
    have h : (ι.toRingHom.comp ρ.toRingHom).comp
        ((MvPolynomial.map (algebraMap K L)).comp (MvPolynomial.eval₂Hom MvPolynomial.C u)) =
        ((MvPolynomial.map (algebraMap K L)).comp (MvPolynomial.eval₂Hom MvPolynomial.C u)) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [ρ, ι]
      · intro i
        simp [ρ, ι, u]
    have := congrArg (fun g => g f) h
    simpa [v] using this
  have hρι : ∀ A : Polynomial L, ρ (ι A) = A := by
    intro A
    have : ρ.comp ι = AlgHom.id L (Polynomial L) := by
      apply Polynomial.algHom_ext
      simp [ρ, ι]
    simpa using congrArg (fun g => g A) this
  set Q := ρ v with hQ
  have hne : algebraMap K L (MvPolynomial.eval p f) ≠ algebraMap K L (MvPolynomial.eval q f) :=
    fun h => hpq ((algebraMap K L).injective h)
  have e0 : Polynomial.eval 0 Q = algebraMap K L (MvPolynomial.eval p f) := by
    rw [ev 0 0 (by simp)]; simp
  have e1 : Polynomial.eval 1 Q = algebraMap K L (MvPolynomial.eval q f) := by
    rw [ev 1 1 (by simp)]; simp
  have e2 : Polynomial.eval (-1) Q = algebraMap K L (MvPolynomial.eval q f) := by
    rw [ev (-1) 1 (by simp)]; simp
  have hQ0 : Q ≠ 0 := by
    intro h
    rw [h] at e0 e1
    simp at e0 e1
    exact hne (by rw [← e0, ← e1])
  have hdeg : 2 ≤ Q.natDegree := by
    set b := algebraMap K L (MvPolynomial.eval q f)
    have hne' : Q - Polynomial.C b ≠ 0 := by
      intro h
      have := congrArg (Polynomial.eval 0) h
      simp [e0] at this
      exact hne (sub_eq_zero.mp this)
    have hsub : ({1, -1} : Finset L) ⊆ (Q - Polynomial.C b).roots.toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne']
      rcases hx with rfl | rfl <;> simp [e1, e2]
    have h1 : ({1, -1} : Finset L).card = 2 := by
      rw [Finset.card_pair]
      intro h
      have : (2 : L) = 0 := by linear_combination h
      exact two_ne_zero this
    have h2 := Finset.card_le_card hsub
    have h3 := Multiset.toFinset_card_le (Q - Polynomial.C b).roots
    have h4 := Polynomial.card_roots' (Q - Polynomial.C b)
    rw [Polynomial.natDegree_sub_C] at h4
    omega
  have hnu : ¬ IsUnit Q := by
    intro h
    have := Polynomial.natDegree_eq_zero_of_isUnit h
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro h
    apply hQ0
    rw [hQ, h, map_zero]
  · intro h
    exact hnu (h.map ρ)
  · intro hirr
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root Q (by
      intro h
      have h0 : Q.natDegree = 0 := Polynomial.natDegree_eq_of_degree_eq_some h
      omega : Q.degree ≠ 0)
    have hfac : Q = (Polynomial.X - Polynomial.C r) * (Q /ₘ (Polynomial.X - Polynomial.C r)) :=
      ((Polynomial.mul_divByMonic_eq_iff_isRoot).mpr hr).symm
    set Q' := Q /ₘ (Polynomial.X - Polynomial.C r)
    have hQ'0 : Q' ≠ 0 := by
      intro h; apply hQ0; rw [hfac, h, mul_zero]
    have hnat : Q.natDegree = 1 + Q'.natDegree := by
      conv_lhs => rw [hfac]
      rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hQ'0,
        Polynomial.natDegree_X_sub_C]
    have hQ'nu : ¬ IsUnit Q' := by
      intro h
      have := Polynomial.natDegree_eq_zero_of_isUnit h
      omega
    have hvfac : v = ι (Polynomial.X - Polynomial.C r) * ι Q' := by
      rw [← map_mul, ← hfac, hQ, hv]
    rcases hirr.isUnit_or_isUnit hvfac with h | h
    · have := h.map ρ
      rw [hρι] at this
      exact Polynomial.not_isUnit_X_sub_C r this
    · have := h.map ρ
      rw [hρι] at this
      exact hQ'nu this
