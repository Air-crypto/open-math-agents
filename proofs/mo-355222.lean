import OMAStatements.S_mo_355222
import Mathlib

open Filter Topology

namespace HS355

lemma mono_conv (g : ℕ → ℝ) (A : Set ℕ) (N : ℕ) (hA : A.Infinite)
    (hm : MonotoneOn g (A ∩ Set.Ici N)) (C : ℝ) (hC : ∀ n, |g n| ≤ C) :
    ∃ l, Tendsto g (atTop ⊓ 𝓟 A) (𝓝 l) := by
  set S := g '' (A ∩ Set.Ici N) with hS
  have hne : S.Nonempty := by
    obtain ⟨n, hn, _⟩ := hA.exists_gt N
    exact ⟨g n, n, ⟨hn, Nat.le_of_lt ‹_›⟩, rfl⟩
  have hbdd : BddAbove S := ⟨C, by
    rintro _ ⟨n, _, rfl⟩
    exact (le_abs_self _).trans (hC n)⟩
  refine ⟨sSup S, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨_, ⟨n0, hn0, rfl⟩, h0⟩ := exists_lt_of_lt_csSup hne (show sSup S - ε < sSup S by linarith)
  rw [eventually_inf_principal]
  filter_upwards [eventually_ge_atTop n0] with n hn hnA
  have hnS : n ∈ A ∩ Set.Ici N := ⟨hnA, le_trans hn0.2 hn⟩
  have h1 : g n ≤ sSup S := le_csSup hbdd ⟨n, hnS, rfl⟩
  have h2 : g n0 ≤ g n := hm hn0 hnS hn
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma anti_conv (g : ℕ → ℝ) (A : Set ℕ) (N : ℕ) (hA : A.Infinite)
    (hm : AntitoneOn g (A ∩ Set.Ici N)) (C : ℝ) (hC : ∀ n, |g n| ≤ C) :
    ∃ l, Tendsto g (atTop ⊓ 𝓟 A) (𝓝 l) := by
  obtain ⟨l, hl⟩ := mono_conv (fun n => - g n) A N hA
    (fun a ha b hb hab => neg_le_neg (hm ha hb hab)) C (by simpa using hC)
  refine ⟨-l, ?_⟩
  have := hl.neg
  simpa using this

end HS355

theorem OMA.solution : type_of% @OMA.S_mo_355222.main := by
  refine ⟨?_, ?_⟩
  · intro κ hM f hb
    obtain ⟨A, hA, h⟩ := hM f
    refine ⟨A, hA, fun α => ?_⟩
    obtain ⟨N, hN | hN⟩ := h α
    · obtain ⟨C, hC⟩ := hb α
      exact HS355.mono_conv (fun n => f n α) A N hA hN C hC
    · obtain ⟨C, hC⟩ := hb α
      exact HS355.anti_conv (fun n => f n α) A N hA hN C hC
  · intro h
    have hM : OMA.S_mo_355222.M Unit := by
      intro f
      obtain ⟨g, hg⟩ := exists_increasing_or_nonincreasing_subseq (· ≤ ·) (fun n => f n ())
      refine ⟨Set.range g, Set.infinite_range_of_injective g.injective, fun α => ⟨0, ?_⟩⟩
      rcases hg with hg | hg
      · left
        rintro _ ⟨⟨m, rfl⟩, -⟩ _ ⟨⟨n, rfl⟩, -⟩ hab
        have hmn : m ≤ n := g.le_iff_le.mp hab
        rcases hmn.eq_or_lt with rfl | hlt
        · exact le_rfl
        · exact hg m n hlt
      · right
        rintro _ ⟨⟨m, rfl⟩, -⟩ _ ⟨⟨n, rfl⟩, -⟩ hab
        have hmn : m ≤ n := g.le_iff_le.mp hab
        rcases hmn.eq_or_lt with rfl | hlt
        · exact le_rfl
        · exact not_le.mp (hg m n hlt) |>.le
    obtain ⟨A, hA, hc⟩ := h Unit hM (fun n _ => (n : ℝ)) (fun n => ⟨n, fun _ => by simp⟩)
    obtain ⟨l, hl⟩ := hc ()
    have := (Metric.tendsto_nhds.mp hl) 1 one_pos
    rw [eventually_inf_principal] at this
    obtain ⟨N, hN⟩ := eventually_atTop.mp this
    obtain ⟨n, hnA, hn⟩ := hA.exists_gt (max N (⌈l⌉₊ + 1))
    have h1 := hN n (le_trans (le_max_left _ _) hn.le) hnA
    rw [Real.dist_eq, abs_lt] at h1
    have h2 : (⌈l⌉₊ : ℝ) + 1 < n := by
      have : ⌈l⌉₊ + 1 < n := lt_of_le_of_lt (le_max_right _ _) hn
      exact_mod_cast this
    have h3 : l ≤ ⌈l⌉₊ := Nat.le_ceil l
    linarith [h1.1, h1.2]
