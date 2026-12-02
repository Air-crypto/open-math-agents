import OMAStatements.S_mo_98869
import Mathlib

namespace OMA.T98869
open OMA.S_mo_98869

lemma colA {G : Type} [Group G] [Fintype G] [DecidableEq G] (W : Finset G) (x : G) :
    ∑ y : G, (if x * y ∈ W then (1:ℝ) else 0) = W.card := by
  rw [Fintype.sum_equiv (Equiv.mulLeft x) (fun y => if x * y ∈ W then (1:ℝ) else 0)
    (fun z => if z ∈ W then (1:ℝ) else 0) (fun y => rfl)]
  rw [Finset.sum_boole]
  congr 1
  simp

lemma colB {G : Type} [Group G] [Fintype G] [DecidableEq G] (W : Finset G) (y : G) :
    ∑ x : G, (if x * y ∈ W then (1:ℝ) else 0) = W.card := by
  rw [Fintype.sum_equiv (Equiv.mulRight y) (fun x => if x * y ∈ W then (1:ℝ) else 0)
    (fun z => if z ∈ W then (1:ℝ) else 0) (fun y => rfl)]
  rw [Finset.sum_boole]
  congr 1
  simp

end OMA.T98869

open OMA.S_mo_98869 in
theorem OMA.solution : type_of% @OMA.S_mo_98869.main := by
  intro G _ _ _
  have hn : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  refine ⟨⟨⟨⟨fun f => (∑ x, f x) / Fintype.card G, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro f g; simp [Finset.sum_add_distrib, add_div]
  · intro c f; simp [← Finset.mul_sum, mul_div_assoc]
  · intro f; rfl
  · simp
  · exact fun f hf => div_nonneg (Finset.sum_nonneg fun x _ => hf x) hn.le
  · intro g f
    show (∑ x, f (g * x)) / _ = (∑ x, f x) / _
    rw [Fintype.sum_equiv (Equiv.mulLeft g) (fun x => f (g * x)) f (fun x => rfl)]
  · intro m h1 hinv f
    have key : m (fun x => ∑ g, f (g * x)) = ∑ g, m (fun x => f (g * x)) := by
      have : (fun x => ∑ g, f (g * x)) = ∑ g, (fun x => f (g * x)) := by
        funext x; simp
      rw [this, map_sum]
    have hc : (fun x => ∑ g, f (g * x)) = fun _ => ∑ x, f x := by
      funext x
      exact Fintype.sum_equiv (Equiv.mulRight x) (fun g => f (g * x)) f (fun g => rfl)
    have h2 : m (fun _ => ∑ x, f x) = ∑ x, f x := by
      have : (fun _ : G => ∑ x, f x) = (∑ x, f x) • (fun _ => (1:ℝ)) := by
        funext x; simp
      rw [this, map_smul, h1]; simp
    rw [hc, h2] at key
    simp only [hinv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
    field_simp
    linarith
  · intro W μ ν hμ hμ1 hν hν1
    have e1 : ∀ μ : G → ℝ, ∑ x, μ x = 1 →
        payoff W μ (fun _ => 1 / (Fintype.card G : ℝ)) = W.card / Fintype.card G := by
      intro μ hμ1
      unfold payoff
      simp_rw [← Finset.mul_sum, OMA.T98869.colA]
      have : ∑ x, μ x * (1 / (Fintype.card G : ℝ)) * (W.card : ℝ)
          = (∑ x, μ x) * (1 / (Fintype.card G : ℝ)) * W.card := by
        rw [Finset.sum_mul, Finset.sum_mul]
      rw [this, hμ1]; ring
    have e3 : ∀ ν : G → ℝ, ∑ y, ν y = 1 →
        payoff W (fun _ => 1 / (Fintype.card G : ℝ)) ν = W.card / Fintype.card G := by
      intro ν hν1
      unfold payoff
      rw [Finset.sum_comm]
      have : ∀ y, ∑ x, 1 / (Fintype.card G : ℝ) * ν y * (if x * y ∈ W then (1:ℝ) else 0)
          = 1 / (Fintype.card G : ℝ) * ν y * W.card := by
        intro y
        rw [← Finset.mul_sum, OMA.T98869.colB]
      simp_rw [this]
      have : ∑ y, 1 / (Fintype.card G : ℝ) * ν y * (W.card : ℝ)
          = 1 / (Fintype.card G : ℝ) * (∑ y, ν y) * W.card := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [this, hν1]; ring
    have hu : ∑ x : G, (1 / (Fintype.card G : ℝ)) = 1 := by
      simp
    rw [e1 μ hμ1, e1 _ hu, e3 ν hν1]
    exact ⟨le_refl _, le_refl _⟩
