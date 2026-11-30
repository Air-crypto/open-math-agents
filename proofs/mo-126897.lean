import OMAStatements.S_mo_126897
import Mathlib

namespace OMA.P_mo_126897
open Set Filter
open scoped Topology

private inductive Rays where
  | root
  | point (i : ℕ) (t : {r : ℝ // 0 < r})

private def branch : Rays → ℕ
  | .root => 0
  | .point i _ => i

private def height : Rays → ℝ
  | .root => 0
  | .point _ t => t

private theorem height_nonneg (x : Rays) : 0 ≤ height x := by
  cases x with
  | root => exact le_rfl
  | point i t => exact t.property.le

private theorem height_zero {x : Rays} : height x = 0 ↔ x = .root := by
  cases x with
  | root => simp [height]
  | point i t => simp [height, t.property.ne']

private theorem rays_ext {x y : Rays} (hi : branch x = branch y) (ht : height x = height y) :
    x = y := by
  cases x <;> cases y <;> simp_all [height, branch, Subtype.ext_iff]
  all_goals rename_i t; have htpos := t.property; linarith

private def radius (w : ℕ → ℝ) (x : Rays) : ℝ := w (branch x) * height x

private theorem rad_nonneg {w : ℕ → ℝ} (hw : ∀ i, 0 < w i) (x : Rays) :
    0 ≤ radius w x := mul_nonneg (hw _).le (height_nonneg x)

private theorem rad_eq_zero {w : ℕ → ℝ} (hw : ∀ i, 0 < w i) (x : Rays) :
    radius w x = 0 ↔ x = .root := by
  simp [radius, (hw _).ne', height_zero]

private def rayDist (w : ℕ → ℝ) (x y : Rays) : ℝ :=
  if branch x = branch y then |radius w x - radius w y| else radius w x + radius w y

private noncomputable def mkMetric (w : ℕ → ℝ) (hw : ∀ i, 0 < w i) : MetricSpace Rays where
  dist := rayDist w
  dist_self := by intro x; simp [rayDist]
  dist_comm := by
    intro x y; by_cases h : branch x = branch y
    · simp [rayDist, h, abs_sub_comm]
    · simp [rayDist, h, Ne.symm h, add_comm]
  dist_triangle := by
      intro x y z
      have hx := rad_nonneg hw x
      have hy := rad_nonneg hw y
      have hz := rad_nonneg hw z
      by_cases hxy : branch x = branch y <;>
        by_cases hyz : branch y = branch z <;>
        by_cases hxz : branch x = branch z
      all_goals simp_all only [rayDist, if_true, if_false, not_true_eq_false]
      all_goals have hbound : |radius w x - radius w z| ≤ radius w x + radius w z :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      all_goals have hxyL := le_abs_self (radius w x - radius w y)
      all_goals have hxyR := neg_le_abs (radius w x - radius w y)
      all_goals have hyzL := le_abs_self (radius w y - radius w z)
      all_goals have hyzR := neg_le_abs (radius w y - radius w z)
      all_goals try linarith
      · exact abs_sub_le _ _ _
  eq_of_dist_eq_zero := by
      intro x y h
      by_cases hi : branch x = branch y
      · simp only [rayDist, hi, if_true, abs_eq_zero, sub_eq_zero, radius] at h
        exact rays_ext hi (mul_left_cancel₀ (hw _).ne' h)
      · simp only [rayDist, hi, if_false] at h
        have hx := rad_nonneg hw x
        have hy := rad_nonneg hw y
        exact ((rad_eq_zero hw x).1 (by linarith)).trans
          ((rad_eq_zero hw y).1 (by linarith)).symm

private noncomputable def ray (i : ℕ) (t : ℝ) : Rays :=
  if ht : 0 < t then .point i ⟨t, ht⟩ else .root

private theorem ray_pos (i : ℕ) {t : ℝ} (ht : 0 < t) :
    ray i t = .point i ⟨t, ht⟩ := dif_pos ht

@[simp] private theorem ray_zero (i : ℕ) : ray i 0 = .root := by
  simp [ray]

private theorem dist_root {w : ℕ → ℝ} (hw : ∀ i, 0 < w i) (x : Rays) :
    rayDist w x .root = radius w x := by
  have hz : radius w .root = 0 := by simp [radius, height]
  simp [rayDist, hz, abs_of_nonneg (rad_nonneg hw x)]

private theorem rayDist_swap (w : ℕ → ℝ) (hw : ∀ i, 0 < w i) (x y : Rays) :
    rayDist w x y = rayDist w y x :=
  @dist_comm Rays (mkMetric w hw).toPseudoMetricSpace x y

private theorem dist_ray {w : ℕ → ℝ} (hw : ∀ i, 0 < w i) (i : ℕ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    rayDist w (ray i a) (ray i b) = w i * |a - b| := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [ray_zero, rayDist_swap w hw, dist_root hw, zero_sub, abs_neg, abs_of_nonneg hb]
    rcases hb.eq_or_lt with rfl | hb
    · simp [radius, height]
    · simp [ray_pos i hb, radius, branch, height]
  · rcases hb.eq_or_lt with rfl | hb
    · simp [ray_pos i ha, dist_root hw, radius, branch, height, abs_of_nonneg ha.le]
    · simp [ray_pos i ha, ray_pos i hb, rayDist, radius, branch, height, ← mul_sub,
        abs_mul, abs_of_nonneg (hw i).le]

private theorem continuous_ray {w : ℕ → ℝ} (hw : ∀ i, 0 < w i) (i : ℕ) :
    let := mkMetric w hw
    ContinuousOn (ray i) (Ici 0) := by
  let := mkMetric w hw
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  refine ⟨ε / w i, div_pos hε (hw i), ?_⟩
  intro y hy hxy
  change rayDist w (ray i y) (ray i x) < ε
  rw [dist_ray hw i hy hx]
  rw [Real.dist_eq, lt_div_iff₀ (hw i)] at hxy
  linarith only [hxy, mul_comm (w i) |y - x|]

private def side (w : ℕ → ℝ) (i : ℕ) (x : Rays) : ℝ :=
  if branch x = i then radius w x else -radius w x

private theorem side_root (w : ℕ → ℝ) (i : ℕ) :
    side w i .root = 0 := by simp [side, radius, height]

private theorem side_ray {w : ℕ → ℝ} {i : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    side w i (ray i t) = w i * t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [side_root]
  · simp [ray_pos i ht, side, radius, branch, height]

private theorem side_ray_other {w : ℕ → ℝ} {i j : ℕ} (hij : i ≠ j) {t : ℝ} (ht : 0 < t) :
    side w j (ray i t) = -(w i * t) := by
  simp [ray_pos i ht, side, radius, branch, height, hij]

private theorem side_zero {w : ℕ → ℝ} (hw : ∀ i, 0 < w i) {i : ℕ} {x : Rays} :
    side w i x = 0 → x = .root := by
  simp only [side]
  split <;> simp only [neg_eq_zero, rad_eq_zero hw, imp_self]

private theorem side_eq {w : ℕ → ℝ} (hw : ∀ i, 0 < w i) {i : ℕ} {x : Rays} {t : ℝ}
    (ht : 0 ≤ t) (h : side w i x = w i * t) : x = ray i t := by
  rcases ht.eq_or_lt with rfl | ht
  · exact (side_zero hw (by simpa using h)).trans (ray_zero i).symm
  · have hp := mul_pos (hw i) ht
    unfold side at h
    split at h
    next hi =>
      exact rays_ext (by simpa [ray_pos i ht, branch] using hi)
        (mul_left_cancel₀ (hw i).ne' (by simpa [radius, hi, ray_pos i ht, height] using h))
    next _ => linarith [rad_nonneg hw x]

private theorem continuous_side {w : ℕ → ℝ} (hw : ∀ i, 0 < w i) (i : ℕ) :
    let := mkMetric w hw
    Continuous (side w i) := by
  let := mkMetric w hw
  apply (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
  intro x y
  change |side w i x - side w i y| ≤ (1 : ℝ) * rayDist w x y
  rw [one_mul]
  have hx := rad_nonneg hw x
  have hy := rad_nonneg hw y
  by_cases h : branch x = branch y
  · rw [rayDist, if_pos h]
    simp only [side, h]
    split
    · exact le_rfl
    · rw [show -radius w x - -radius w y = -(radius w x - radius w y) by ring, abs_neg]
  · rw [rayDist, if_neg h]
    have hb : |radius w x - radius w y| ≤ radius w x + radius w y :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    simp only [side]
    split <;> split <;> apply abs_le.mpr <;> constructor <;> linarith

private def timesOn (S : Set Rays) (i : ℕ) : Set ℝ := Ici 0 ∩ ray i ⁻¹' S

private def ArcClosed (S : Set Rays) : Prop :=
  (∀ i, (timesOn S i).OrdConnected) ∧
    (∀ i j a b, i ≠ j → 0 < a → 0 < b → ray i a ∈ S → ray j b ∈ S → Rays.root ∈ S)

private theorem preconnected_arc {w : ℕ → ℝ} (hw : ∀ i, 0 < w i) {S : Set Rays} :
    let := mkMetric w hw
    IsPreconnected S ↔ ArcClosed S := by
  let := mkMetric w hw
  constructor
  · intro hc
    constructor
    · intro i
      constructor
      intro a ha b hb t ht
      have hI := isPreconnected_iff_ordConnected.mp (hc.image _ (continuous_side hw i).continuousOn)
      have ha' : w i * a ∈ side w i '' S :=
        ⟨ray i a, ha.2, side_ray ha.1⟩
      have hb' : w i * b ∈ side w i '' S :=
        ⟨ray i b, hb.2, side_ray hb.1⟩
      have ht0 : 0 ≤ t := ha.1.trans ht.1
      have ht' : w i * t ∈ Icc (w i * a) (w i * b) :=
        ⟨mul_le_mul_of_nonneg_left ht.1 (hw i).le, mul_le_mul_of_nonneg_left ht.2 (hw i).le⟩
      obtain ⟨x, hx, he⟩ := hI.out ha' hb' ht'
      exact ⟨ht0, show ray i t ∈ S from side_eq hw ht0 he ▸ hx⟩
    · intro i j a b hij ha hb hsa hsb
      have hI := isPreconnected_iff_ordConnected.mp (hc.image _ (continuous_side hw i).continuousOn)
      have ha' : w i * a ∈ side w i '' S := ⟨ray i a, hsa, side_ray ha.le⟩
      have hb' : -(w j * b) ∈ side w i '' S := ⟨ray j b, hsb, side_ray_other hij.symm hb⟩
      have hz : (0 : ℝ) ∈ Icc (-(w j * b)) (w i * a) :=
        ⟨neg_nonpos.mpr (mul_pos (hw j) hb).le, (mul_pos (hw i) ha).le⟩
      obtain ⟨x, hx, he⟩ := hI.out hb' ha' hz
      exact side_zero hw he ▸ hx
  · rintro ⟨hi, hj⟩
    have hp (i : ℕ) : IsPreconnected (ray i '' timesOn S i) :=
      (isPreconnected_iff_ordConnected.mpr (hi i)).image _ ((continuous_ray hw i).mono inter_subset_left)
    have hsub (i : ℕ) : ray i '' timesOn S i ⊆ S := by
      rintro _ ⟨t, ht, rfl⟩
      exact ht.2
    by_cases hr : Rays.root ∈ S
    · have hUnion : S = ⋃ i : ℕ, ray i '' timesOn S i := by
        apply Subset.antisymm
        · intro x hx
          cases x with
          | root => exact mem_iUnion.mpr ⟨0, 0, ⟨show (0 : ℝ) ≤ 0 from le_rfl, by simpa⟩, ray_zero 0⟩
          | point i t =>
            exact mem_iUnion.mpr ⟨i, t, ⟨t.property.le, by simpa [ray_pos i t.property]⟩,
              ray_pos i t.property⟩
        · exact iUnion_subset hsub
      rw [hUnion]
      apply isPreconnected_iUnion _ hp
      exact ⟨.root, mem_iInter.mpr fun i => ⟨0, ⟨show (0 : ℝ) ≤ 0 from le_rfl, by simpa⟩, ray_zero i⟩⟩
    · obtain rfl | ⟨x, hx⟩ := S.eq_empty_or_nonempty
      · exact isPreconnected_empty
      cases x with
      | root => exact (hr hx).elim
      | point i t =>
        have hEq : S = ray i '' timesOn S i := by
          apply Subset.antisymm _ (hsub i)
          intro y hy
          cases y with
          | root => exact (hr hy).elim
          | point j u =>
            have hji : j = i := by
              by_contra hne
              apply hr
              exact hj j i u t hne u.property t.property
                (by simpa [ray_pos j u.property]) (by simpa [ray_pos i t.property])
            subst j
            exact ⟨u, ⟨u.property.le, by simpa [ray_pos i u.property]⟩, ray_pos i u.property⟩
        rw [hEq]
        exact hp i

private theorem dist_ray_center {w : ℕ → ℝ} (hw : ∀ i, 0 < w i)
    (x : Rays) (i : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    rayDist w (ray i t) x =
      if i = branch x then |w i * t - radius w x| else w i * t + radius w x := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [ray_zero, rayDist_swap w hw, dist_root hw, mul_zero]
    split <;> simp [abs_of_nonneg (rad_nonneg hw x)]
  · rw [ray_pos i ht, rayDist]
    rfl

private theorem complete_rays {w : ℕ → ℝ} (hw : ∀ i, 0 < w i) :
    let := mkMetric w hw
    CompleteSpace Rays := by
  let := mkMetric w hw
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  have hrad : LipschitzWith 1 (radius w) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change |radius w x - radius w y| ≤ (1 : ℝ) * rayDist w x y
    rw [one_mul, rayDist]
    split
    · exact le_rfl
    · have hx := rad_nonneg hw x
      have hy := rad_nonneg hw y
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (hrad.uniformContinuous.comp_cauchySeq hu)
  have hL0 : 0 ≤ L := le_of_tendsto_of_tendsto' tendsto_const_nhds hL (fun n => rad_nonneg hw (u n))
  by_cases hz : L = 0
  · refine ⟨.root, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL ε hε
    refine ⟨N, fun n hn => ?_⟩
    change rayDist w (u n) .root < ε
    rw [dist_root hw]
    simpa [hz, Real.dist_eq, abs_of_nonneg (rad_nonneg hw (u n))] using hN n hn
  · have hp : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hz)
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hL (L / 2) (by linarith)
    obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp hu (L / 2) (by linarith)
    let N := max N₁ N₂
    let i := branch (u N)
    have heq (n) (hn : N ≤ n) : branch (u n) = i := by
      have hClose := hN₂ n ((le_max_right _ _).trans hn) N (le_max_right _ _)
      change rayDist w (u n) (u N) < L / 2 at hClose
      have hFar := hN₁ n ((le_max_left _ _).trans hn)
      rw [Real.dist_eq, abs_lt] at hFar
      change -(L / 2) < radius w (u n) - L ∧ _ at hFar
      by_contra hi
      rw [rayDist, if_neg hi] at hClose
      linarith [hFar.1, rad_nonneg hw (u N)]
    have hPos : 0 < L / w i := div_pos hp (hw i)
    refine ⟨ray i (L / w i), Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hL ε hε
    refine ⟨max M N, fun n hn => ?_⟩
    change rayDist w (u n) (ray i (L / w i)) < ε
    rw [rayDist_swap w hw, dist_ray_center hw _ _ hPos.le,
      if_pos ((heq n ((le_max_right _ _).trans hn)).symm),
      show w i * (L / w i) = L by field_simp [(hw i).ne'], abs_sub_comm]
    exact hM n ((le_max_left _ _).trans hn)

private theorem preconnected_ball {w : ℕ → ℝ} (hw : ∀ i, 0 < w i)
    (x : Rays) (e : ℝ) :
    let := mkMetric w hw
    IsPreconnected (Metric.ball x e) := by
  let := mkMetric w hw
  apply (preconnected_arc hw).2
  constructor
  · intro i
    constructor
    intro a ha b hb t ht
    have ha0 : 0 ≤ a := ha.1
    have hb0 : 0 ≤ b := hb.1
    have ht0 : 0 ≤ t := ha0.trans ht.1
    refine ⟨ht0, ?_⟩
    have hA : rayDist w (ray i a) x < e := ha.2
    have hB : rayDist w (ray i b) x < e := hb.2
    change rayDist w (ray i t) x < e
    rw [dist_ray_center hw x i ha0] at hA
    rw [dist_ray_center hw x i hb0] at hB
    rw [dist_ray_center hw x i ht0]
    have hat := mul_le_mul_of_nonneg_left ht.1 (hw i).le
    have htb := mul_le_mul_of_nonneg_left ht.2 (hw i).le
    by_cases hi : i = branch x
    · simp only [hi, if_true, abs_lt] at hA hB ⊢
      rw [hi] at hat htb
      constructor <;> linarith
    · simp only [hi, if_false] at hB ⊢
      linarith
  · intro i j a b hij ha hb hA hB
    change rayDist w .root x < e
    rw [rayDist_swap w hw, dist_root hw]
    by_cases hi : i = branch x
    · have hj : j ≠ branch x := fun h => hij (hi.trans h.symm)
      change rayDist w (ray j b) x < e at hB
      rw [dist_ray_center hw x j hb.le, if_neg hj] at hB
      linarith [mul_pos (hw j) hb]
    · change rayDist w (ray i a) x < e at hA
      rw [dist_ray_center hw x i ha.le, if_neg hi] at hA
      linarith [mul_pos (hw i) ha]

private theorem connected_rays {w : ℕ → ℝ} (hw : ∀ i, 0 < w i) :
    let := mkMetric w hw
    ConnectedSpace Rays := by
  let := mkMetric w hw
  apply connectedSpace_iff_univ.mpr
  refine ⟨⟨.root, mem_univ _⟩, (preconnected_arc hw).2 ?_⟩
  constructor
  · intro i
    simpa [timesOn] using (show (Ici (0 : ℝ)).OrdConnected from inferInstance)
  · simp

private theorem locally_connected_rays {w : ℕ → ℝ} (hw : ∀ i, 0 < w i) :
    let := mkMetric w hw
    LocallyConnectedSpace Rays := by
  let := mkMetric w hw
  exact locallyConnectedSpace_of_connected_bases (fun x : Rays => Metric.ball x) (fun _ (e : ℝ) => 0 < e)
    (fun _ => Metric.nhds_basis_ball) (fun x e _ => preconnected_ball hw x e)

end OMA.P_mo_126897

open OMA.P_mo_126897 Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_126897.main) := by
  intro h
  let unitWeight : ℕ → ℝ := fun _ => 1
  let shrinkingWeight : ℕ → ℝ := fun i => 1 / ((i : ℝ) + 1)
  have hu (i : ℕ) : 0 < unitWeight i := by norm_num [unitWeight]
  have hs (i : ℕ) : 0 < shrinkingWeight i := by dsimp [shrinkingWeight]; positivity
  let d₀ := mkMetric unitWeight hu
  let d₁ := mkMetric shrinkingWeight hs
  have hTopo := h Rays d₀ d₁ (complete_rays hu) (connected_rays hu)
    (locally_connected_rays hu) (complete_rays hs) (connected_rays hs) (locally_connected_rays hs)
    (fun S => by
      change (_ ∧ _) ↔ (_ ∧ _)
      exact and_congr_right fun _ =>
        (preconnected_arc hu (S := S)).trans (preconnected_arc hs (S := S)).symm)
  let ball₀ : Set Rays := @Metric.ball Rays d₀.toPseudoMetricSpace .root 1
  have hOpen : @IsOpen Rays d₀.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace ball₀ :=
    @Metric.isOpen_ball Rays d₀.toPseudoMetricSpace _ _
  rw [hTopo] at hOpen
  have hroot : Rays.root ∈ ball₀ := by
    change rayDist unitWeight .root .root < 1
    norm_num [rayDist]
  obtain ⟨ε, hε, hball⟩ := (@Metric.isOpen_iff Rays d₁.toPseudoMetricSpace _).mp hOpen .root hroot
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  have hpoint : ray n 1 ∈ @Metric.ball Rays d₁.toPseudoMetricSpace .root ε := by
    change rayDist shrinkingWeight (ray n 1) .root < ε
    rw [dist_root hs, ray_pos n zero_lt_one]
    change (1 / ((n : ℝ) + 1)) * 1 < ε
    rw [mul_one, div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have hprod : 1 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
    linarith only [hprod, hε]
  have hbad := hball hpoint
  change rayDist unitWeight (ray n 1) .root < 1 at hbad
  rw [dist_root hu, ray_pos n zero_lt_one] at hbad
  change (1 : ℝ) * 1 < 1 at hbad
  norm_num at hbad
