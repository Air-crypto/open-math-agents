import OMAStatements.S_mo_166228
import Mathlib

open OMA.S_mo_166228

namespace MO166228

lemma notin (a b c : ℝ) (T : Set (ℝ × ℝ)) (p : ℝ × ℝ) (h : a * p.1 + b * p.2 < c)
    (hT : ∀ q ∈ T, c ≤ a * q.1 + b * q.2) : p ∉ convexHull ℝ T := by
  intro hp
  have hlin : IsLinearMap ℝ (fun q : ℝ × ℝ => a * q.1 + b * q.2) :=
    ⟨by intro x y; simp; ring, by intro r x; simp [smul_eq_mul]; ring⟩
  have hc := convex_halfSpace_ge hlin c
  have h2 : c ≤ a * p.1 + b * p.2 := convexHull_min (fun q hq => hT q hq) hc hp
  linarith

lemma mid (T : Set (ℝ × ℝ)) (x y p : ℝ × ℝ) (hx : x ∈ T) (hy : y ∈ T)
    (hp : p = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) : p ∈ convexHull ℝ T :=
  segment_subset_convexHull hx hy ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hp.symm⟩

end MO166228

open MO166228 in
theorem OMA.solution : type_of% @OMA.S_mo_166228.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    refine ⟨hp, ?_⟩
    simp only [G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · apply notin 1 1 1
      · norm_num
      · intro q hq
        obtain ⟨hq1, hq2⟩ := hq
        simp only [G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hq1 hq2
        rcases hq1 with rfl | rfl | rfl | rfl <;> (try norm_num at hq2) <;> (try norm_num)
    · apply notin (-1) 1 0
      · norm_num
      · intro q hq
        obtain ⟨hq1, hq2⟩ := hq
        simp only [G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hq1 hq2
        rcases hq1 with rfl | rfl | rfl | rfl <;> (try norm_num at hq2) <;> (try norm_num)
    · apply notin (-1) (-1) (-1)
      · norm_num
      · intro q hq
        obtain ⟨hq1, hq2⟩ := hq
        simp only [G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hq1 hq2
        rcases hq1 with rfl | rfl | rfl | rfl <;> (try norm_num at hq2) <;> (try norm_num)
    · apply notin 1 (-1) 0
      · norm_num
      · intro q hq
        obtain ⟨hq1, hq2⟩ := hq
        simp only [G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hq1 hq2
        rcases hq1 with rfl | rfl | rfl | rfl <;> (try norm_num at hq2) <;> (try norm_num)
  · intro p hp
    refine ⟨hp, ?_⟩
    simp only [G₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · apply notin 1 1 3
      · norm_num
      · intro q hq
        obtain ⟨hq1, hq2⟩ := hq
        simp only [G₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hq1 hq2
        rcases hq1 with rfl | rfl | rfl | rfl <;> (try norm_num at hq2) <;> (try norm_num)
    · apply notin (-1) 1 (-2)
      · norm_num
      · intro q hq
        obtain ⟨hq1, hq2⟩ := hq
        simp only [G₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hq1 hq2
        rcases hq1 with rfl | rfl | rfl | rfl <;> (try norm_num at hq2) <;> (try norm_num)
    · apply notin (-1) (-1) (-3)
      · norm_num
      · intro q hq
        obtain ⟨hq1, hq2⟩ := hq
        simp only [G₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hq1 hq2
        rcases hq1 with rfl | rfl | rfl | rfl <;> (try norm_num at hq2) <;> (try norm_num)
    · apply notin 1 (-1) 2
      · norm_num
      · intro q hq
        obtain ⟨hq1, hq2⟩ := hq
        simp only [G₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hq1 hq2
        rcases hq1 with rfl | rfl | rfl | rfl <;> (try norm_num at hq2) <;> (try norm_num)
  · intro p hp hc
    apply hc.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact mid _ (0, 0) (2, 0) _ (by simp [G₁]) (by simp [G₂]) (by ext <;> norm_num)
    · exact mid _ (0, 1) (2, 1) _ (by simp [G₁]) (by simp [G₂]) (by ext <;> norm_num)
    · exact mid _ (1, 0) (3, 0) _ (by simp [G₁]) (by simp [G₂]) (by ext <;> norm_num)
    · exact mid _ (1, 1) (3, 1) _ (by simp [G₁]) (by simp [G₂]) (by ext <;> norm_num)
