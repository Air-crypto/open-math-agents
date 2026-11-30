import OMAStatements.S_mo_501062
import Mathlib

namespace OMA.P_mo_501062

open Set Function
open scoped Cardinal

private def BelowSequence {Y : Type*} [LinearOrder Y] (δ : Y) (s : ℕ → Y) : Prop :=
  (∀ n, s n < δ) ∧ ∀ y < δ, ∃ n, y ≤ s n

private theorem exists_below_sequence {Y : Type*} [LinearOrder Y] (F : Set Y) (δ : Y)
    (hδ : (F ∩ Iio δ).Infinite) (hmin : ∀ y < δ, (F ∩ Iio y).Finite) :
    ∃ s, BelowSequence δ s := by
  let e := hδ.natEmbedding _
  let s (n : ℕ) : Y := (e n).val
  have hsF (n : ℕ) : s n ∈ F := (e n).property.1
  have hsLt (n : ℕ) : s n < δ := (e n).property.2
  refine ⟨s, hsLt, fun y hy => ?_⟩
  by_contra! h
  have hsub : range s ⊆ F ∩ Iio y := by
    rintro _ ⟨n, rfl⟩
    exact ⟨hsF n, h n⟩
  have hfin := (hmin y hy).subset hsub
  have hinj : Injective s := Subtype.val_injective.comp e.injective
  exact (infinite_range_of_injective hinj) hfin

private noncomputable def cutRank {Y : Type*} [LinearOrder Y] (δ y : Y) : ℕ := by
  classical
  exact if h : ∃ s, BelowSequence δ s then
    if hy : ∃ n, y ≤ h.choose n then Nat.find hy else 0
  else 0

private theorem cutRank_unbounded {Y : Type*} [LinearOrder Y] (F : Set Y) (δ : Y)
    (hδ : (F ∩ Iio δ).Infinite) (hmin : ∀ y < δ, (F ∩ Iio y).Finite) (n : ℕ) :
    ∃ y ∈ F, n ≤ cutRank δ y := by
  classical
  have hseq := exists_below_sequence F δ hδ hmin
  let s := hseq.choose
  have hs : BelowSequence δ s := hseq.choose_spec
  let B := ⋃ j : Fin n, (F ∩ Iic (s j))
  have hB : B.Finite := by
    apply Set.finite_iUnion
    intro j
    refine ((hmin (s j) (hs.1 j)).union (Set.finite_singleton (s j))).subset ?_
    intro y hy
    rcases lt_or_eq_of_le hy.2 with hylt | rfl
    · exact Or.inl ⟨hy.1, hylt⟩
    · exact Or.inr rfl
  obtain ⟨y, hy, hyB⟩ := (hδ.sdiff hB).nonempty
  have hle : ∃ m, y ≤ s m := hs.2 y hy.2
  refine ⟨y, hy.1, ?_⟩
  rw [cutRank, dif_pos hseq, dif_pos hle]
  by_contra! hn
  apply hyB
  exact Set.mem_iUnion.mpr ⟨⟨Nat.find hle, hn⟩, hy.1, Nat.find_spec hle⟩

private noncomputable def outbound {Y : Type*} [LinearOrder Y] [Nonempty Y]
    (tag : (Y × Y × ℕ) ↪ Y) (z y : Y) : ℕ := by
  classical
  let t := Function.invFun tag z
  exact max (cutRank t.1 y) (if y = t.2.1 then t.2.2 else 0)

private noncomputable def score {Y : Type*} [LinearOrder Y] [Nonempty Y]
    (stage : Y → ℕ) (tag : (Y × Y × ℕ) ↪ Y) (x y : Y) : ℕ :=
  max (max (stage x) (stage y)) (max (outbound tag x y) (outbound tag y x))

private theorem score_comm {Y : Type*} [LinearOrder Y] [Nonempty Y] (stage : Y → ℕ)
    (tag : (Y × Y × ℕ) ↪ Y) (x y : Y) : score stage tag x y = score stage tag y x := by
  simp only [score, max_comm (stage x) (stage y), max_comm (outbound tag x y) (outbound tag y x)]

private theorem score_cut {Y : Type*} [LinearOrder Y] [Nonempty Y] (stage : Y → ℕ)
    (tag : (Y × Y × ℕ) ↪ Y) (δ x y : Y) (k : ℕ) :
    cutRank δ y ≤ score stage tag (tag (δ, x, k)) y := by
  have h := Function.leftInverse_invFun tag.injective (δ, x, k)
  unfold score outbound
  rw [h]
  exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))

private theorem score_target {Y : Type*} [LinearOrder Y] [Nonempty Y] (stage : Y → ℕ)
    (tag : (Y × Y × ℕ) ↪ Y) (δ x : Y) (k : ℕ) :
    k ≤ score stage tag x (tag (δ, x, k)) := by
  have h := Function.leftInverse_invFun tag.injective (δ, x, k)
  unfold score outbound
  rw [h]
  dsimp only
  simp only [if_pos (rfl : x = x)]
  exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))

private theorem closed_rank {Y : Type*} [LinearOrder Y] [WellFoundedLT Y] [Nonempty Y]
    (stage : Y → ℕ) (hstage : ∀ n, ∃ b : Y, ∀ y, stage y ≤ n → y < b)
    (tag : (Y × Y × ℕ) ↪ Y) (F : Set Y) (hF : F.Infinite)
    (hclose : ∀ x, (∀ n, ∃ y ∈ F, n ≤ score stage tag x y) → x ∈ F) :
    F = univ := by
  by_cases hUnbounded : ∀ n, ∃ y ∈ F, n ≤ stage y
  · apply Set.eq_univ_of_forall
    intro x
    apply hclose
    intro n
    obtain ⟨y, hy, hny⟩ := hUnbounded n
    exact ⟨y, hy, hny.trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  · push_neg at hUnbounded
    obtain ⟨N, hN⟩ := hUnbounded
    obtain ⟨b, hb⟩ := hstage N
    have hInf : (F ∩ Iio b).Infinite := hF.mono fun y hy => ⟨hy, hb y (hN y hy).le⟩
    let cuts : Set Y := {δ | (F ∩ Iio δ).Infinite}
    obtain ⟨δ, hδ, hlow⟩ := wellFounded_lt.has_min cuts ⟨b, hInf⟩
    have hmin (y : Y) (hy : y < δ) : (F ∩ Iio y).Finite := by
      by_contra! hi
      exact hlow y hi hy
    apply Set.eq_univ_of_forall
    intro x
    have hw (n : ℕ) : tag (δ, x, n) ∈ F := by
      apply hclose
      intro m
      obtain ⟨y, hy, hmy⟩ := cutRank_unbounded F δ hδ hmin m
      exact ⟨y, hy, hmy.trans (score_cut stage tag δ x y n)⟩
    exact hclose x fun n => ⟨tag (δ, x, n), hw n, score_target stage tag δ x n⟩

private noncomputable def rankedDistance {Y : Type*} (r : Y → Y → ℕ) (x y : Y) : ℝ := by
  classical
  exact if x = y then 0 else 1 / ((r x y : ℝ) + 1)

private theorem rankDist_nonneg {Y : Type*} (r : Y → Y → ℕ) (x y : Y) :
    0 ≤ rankedDistance r x y := by
  unfold rankedDistance
  split <;> positivity

private theorem rankDist_zero {Y : Type*} (r : Y → Y → ℕ) (x y : Y) :
    rankedDistance r x y = 0 ↔ x = y := by
  unfold rankedDistance
  split
  · simp_all
  · have hpos : 0 < (r x y : ℝ) + 1 := by positivity
    simp_all [hpos.ne']

private theorem ranked_open {Y : Type*} (r : Y → Y → ℕ)
    (hDense : ∀ F : Set Y, F.Infinite →
      (∀ x, (∀ n, ∃ y ∈ F, n ≤ r x y) → x ∈ F) → F = univ)
    (U : Set Y) :
    (U.Nonempty → Uᶜ.Finite) ↔
      ∀ x ∈ U, ∃ ε : ℝ, 0 < ε ∧ {y | rankedDistance r x y < ε} ⊆ U := by
  classical
  constructor
  · intro h x hx
    obtain ⟨n, hn⟩ := ((h ⟨x, hx⟩).image (r x)).bddAbove
    refine ⟨1 / ((n : ℝ) + 1), by positivity, ?_⟩
    intro y hy
    by_contra hny
    have hr : r x y ≤ n := hn ⟨y, hny, rfl⟩
    have hxy : x ≠ y := fun hyx => hny (hyx ▸ hx)
    have hc : rankedDistance r x y < 1 / ((n : ℝ) + 1) := hy
    rw [rankedDistance, if_neg hxy] at hc
    have hcast : (r x y : ℝ) + 1 ≤ n + 1 := by exact_mod_cast (Nat.add_le_add_right hr 1)
    exact not_lt_of_ge (one_div_le_one_div_of_le (by positivity) hcast) hc
  · intro h hU
    by_contra hInf
    have hf : Uᶜ.Infinite := hInf
    have hClosed : ∀ x, (∀ n, ∃ y ∈ Uᶜ, n ≤ r x y) → x ∈ Uᶜ := by
      intro x hx hxU
      obtain ⟨ε, hε, hball⟩ := h x hxU
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
      obtain ⟨y, hy, hny⟩ := hx n
      have hxy : x ≠ y := fun he => hy (he ▸ hxU)
      apply hy
      apply hball
      change rankedDistance r x y < ε
      rw [rankedDistance, if_neg hxy, div_lt_iff₀ (by positivity : 0 < (r x y : ℝ) + 1)]
      have hnn : (n : ℝ) ≤ r x y := by exact_mod_cast hny
      have hprod : 1 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
      nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hnn)]
    obtain ⟨x, hx⟩ := hU
    exact (show x ∉ Uᶜ from not_not.mpr hx) (hDense Uᶜ hf hClosed ▸ mem_univ x)

private theorem transfer_rank {Y X : Type*} (e : CofiniteTopology X ≃ Y)
    (r : Y → Y → ℕ) (hr : ∀ x y, r x y = r y x)
    (hDense : ∀ F : Set Y, F.Infinite →
      (∀ x, (∀ n, ∃ y ∈ F, n ≤ r x y) → x ∈ F) → F = univ) :
    ∃ d : CofiniteTopology X → CofiniteTopology X → ℝ,
      (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧ (∀ x y, d x y = d y x) ∧
      ∀ U : Set (CofiniteTopology X), IsOpen U ↔
        ∀ x ∈ U, ∃ ε : ℝ, 0 < ε ∧ {y | d x y < ε} ⊆ U := by
  classical
  let rX (x y : CofiniteTopology X) := r (e x) (e y)
  refine ⟨rankedDistance rX, rankDist_nonneg rX, rankDist_zero rX, ?_, ?_⟩
  · intro x y
    simp only [rankedDistance, rX, eq_comm, hr (e x) (e y)]
  · intro U
    rw [CofiniteTopology.isOpen_iff]
    apply ranked_open
    intro F hf h
    have himg (x : Y) (hx : ∀ n, ∃ y ∈ e '' F, n ≤ r x y) : x ∈ e '' F := by
      refine ⟨e.symm x, h _ ?_, e.apply_symm_apply x⟩
      intro n
      obtain ⟨_, ⟨y, hy, rfl⟩, hn⟩ := hx n
      exact ⟨y, hy, by simpa [rX] using hn⟩
    have hU := hDense (e '' F) (hf.image e.injective.injOn) himg
    apply eq_univ_of_forall
    intro x
    have hx : e x ∈ e '' F := hU ▸ mem_univ _
    obtain ⟨y, hy, he⟩ := hx
    exact e.injective he ▸ hy

private theorem infinite_case (X : Type*) [Infinite X] :
    ∃ d : CofiniteTopology X → CofiniteTopology X → ℝ,
      (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧ (∀ x y, d x y = d y x) ∧
      ∀ U : Set (CofiniteTopology X), IsOpen U ↔
        ∀ x ∈ U, ∃ ε : ℝ, 0 < ε ∧ {y | d x y < ε} ⊆ U := by
  classical
  let K := (Cardinal.mk X).ord.ToType
  have hK : Cardinal.mk K = Cardinal.mk X := by simp [K, Cardinal.mk_toType]
  have hℵ : ℵ₀ ≤ Cardinal.mk K := hK ▸ Cardinal.aleph0_le_mk X
  let Y := ℕ ×ₗ K
  have hY : Cardinal.mk Y = Cardinal.mk X := by
    change Cardinal.mk (ℕ × K) = Cardinal.mk X
    simpa only [Cardinal.mk_prod, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_uzero,
      Cardinal.aleph0_mul_eq hℵ] using hK
  obtain ⟨e⟩ := Cardinal.eq.mp hY.symm
  have hℵY : ℵ₀ ≤ Cardinal.mk Y := hY ▸ Cardinal.aleph0_le_mk X
  have hTag : Cardinal.mk (Y × Y × ℕ) ≤ Cardinal.mk Y := by
    simp only [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_nat, Cardinal.lift_aleph0,
      Cardinal.lift_uzero, Cardinal.mul_aleph0_eq hℵY, Cardinal.mul_eq_max hℵY hℵY,
      max_self, le_refl]
  obtain ⟨tag⟩ := (Cardinal.le_def _ _).mp hTag
  let : Nonempty Y := Nonempty.map e inferInstance
  let stage : Y → ℕ := fun x => (ofLex x).1
  have hstage (n : ℕ) : ∃ b : Y, ∀ x, stage x ≤ n → x < b := by
    have hKnon : Nonempty K := ⟨(ofLex (Classical.choice (inferInstance : Nonempty Y))).2⟩
    obtain ⟨k⟩ := hKnon
    refine ⟨toLex (n + 1, k), fun x hx => Prod.Lex.lt_iff.mpr (Or.inl ?_)⟩
    exact Nat.lt_succ_of_le hx
  exact transfer_rank ((CofiniteTopology.of (X := X)).symm.trans e)
    (score stage tag) (score_comm stage tag) (closed_rank stage hstage tag)

private theorem finite_case (X : Type*) [Finite X] :
    ∃ d : CofiniteTopology X → CofiniteTopology X → ℝ,
      (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧ (∀ x y, d x y = d y x) ∧
      ∀ U : Set (CofiniteTopology X), IsOpen U ↔
        ∀ x ∈ U, ∃ ε : ℝ, 0 < ε ∧ {y | d x y < ε} ⊆ U := by
  classical
  let : Finite (CofiniteTopology X) := Finite.of_equiv X CofiniteTopology.of
  let d (x y : CofiniteTopology X) : ℝ := if x = y then 0 else 1
  refine ⟨d, fun x y => by dsimp [d]; split <;> norm_num, ?_, ?_, ?_⟩
  · intro x y
    by_cases h : x = y <;> simp [d, h]
  · intro x y
    simp [d, eq_comm]
  · intro U
    rw [CofiniteTopology.isOpen_iff]
    constructor
    · intro _ x hx
      refine ⟨1, zero_lt_one, ?_⟩
      intro y hy
      change d x y < 1 at hy
      by_cases h : x = y
      · exact h ▸ hx
      · simp [d, h] at hy
    · exact fun _ _ => Set.toFinite _

end OMA.P_mo_501062

open OMA.P_mo_501062 in
theorem OMA.solution : type_of% @OMA.S_mo_501062.main := by
  intro X
  cases finite_or_infinite X with
  | inl h => exact finite_case X
  | inr h => exact infinite_case X
