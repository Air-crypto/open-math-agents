import OMAStatements.S_arxiv_2604_15288
import Mathlib

open OMA.S_arxiv_2604_15288

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_15288.main := by
  intro U X Z Y _ _ _ _ pU pX pZ pY hU _ hX hXs hZ hZs hY hYs hpos xs y
  set Px : X → ℝ := fun x => ∑ u, pU u * pX u x with hPx
  set A : X → Z → ℝ := fun x z => ∑ u, pU u * pX u x * pY z u y with hA
  have h_obs : ∀ x z, obs pU pX pZ pY x z y = pZ x z * A x z := by
    intro x z
    simp only [obs, hA, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u _; ring
  have h_xz : ∀ x z, obsXZ pU pX pZ pY x z = pZ x z * Px x := by
    intro x z
    simp only [obsXZ, obs, hPx]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u _
    rw [← Finset.mul_sum, hYs]; ring
  have h_x : ∀ x, obsX pU pX pZ pY x = Px x := by
    intro x
    simp only [obsX, h_xz, ← Finset.sum_mul, hZs, one_mul]
  have h_obs_nn : ∀ x z y', 0 ≤ obs pU pX pZ pY x z y' := by
    intro x z y'
    unfold obs
    exact Finset.sum_nonneg (fun u _ => mul_nonneg (mul_nonneg (mul_nonneg (hU u) (hX u x)) (hZ x z)) (hY z u y'))
  have h_xz_pos : ∀ x z, 0 < pZ x z * Px x := by
    intro x z
    rw [← h_xz]
    unfold obsXZ
    calc 0 < obs pU pX pZ pY x z y := hpos x z y
      _ ≤ ∑ y', obs pU pX pZ pY x z y' :=
        Finset.single_le_sum (fun y' _ => h_obs_nn x z y') (Finset.mem_univ y)
  have hPx_ne : ∀ x z, Px x ≠ 0 := fun x z h => by
    have := h_xz_pos x z; rw [h, mul_zero] at this; exact lt_irrefl _ this
  have hpZ_ne : ∀ x z, pZ x z ≠ 0 := fun x z h => by
    have := h_xz_pos x z; rw [h, zero_mul] at this; exact lt_irrefl _ this
  unfold frontDoor doEffect
  simp only [h_obs, h_xz, h_x]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  have h1 : pZ xs z * Px xs / Px xs = pZ xs z := by field_simp [hPx_ne xs z]
  have h2 : ∀ x, pZ x z * A x z / (pZ x z * Px x) * Px x = A x z := by
    intro x; field_simp [hPx_ne x z, hpZ_ne x z]
  rw [h1, Finset.sum_congr rfl (fun x _ => h2 x)]
  simp only [hA]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun x u => pU u * pX u x * pY z u y),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  have h3 : ∑ x, pU u * pX u x * pY z u y = pU u * pY z u y := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hXs, mul_one]
  rw [h3]; ring
