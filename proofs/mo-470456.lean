import OMAStatements.S_mo_470456
import Mathlib

namespace MO470456
open SimpleGraph OMA.S_mo_470456

private theorem raw_loops {V : Type} (G H : SimpleGraph V) :
    (∃ x, rawAdjacent G H x x) ↔ ∃ a b, (G ⊔ H).Adj a b := by
  constructor
  · rintro ⟨⟨a, b⟩, hab | hba⟩
    · exact ⟨a, b, hab⟩
    · exact ⟨b, a, hba⟩
  · rintro ⟨a, b, hab⟩
    exact ⟨(a, b), Or.inl hab⟩

private theorem raw_colorable {V : Type} (G H : SimpleGraph V) :
    (∃ (k : ℕ) (f : V × V → Fin k),
      ∀ x y, rawAdjacent G H x y → f x ≠ f y) ↔ ¬ ∃ a b, (G ⊔ H).Adj a b := by
  constructor
  · rintro ⟨k, f, hf⟩ he
    obtain ⟨x, hx⟩ := (raw_loops G H).2 he
    exact hf x x hx rfl
  · intro h
    refine ⟨1, fun _ => 0, ?_⟩
    rintro x y (hadj | hadj)
    · exact (h ⟨_, _, hadj⟩).elim
    · exact (h ⟨_, _, hadj⟩).elim

private theorem diagonal_bound {V : Type} (G H : SimpleGraph V) :
    (G ⊔ H).chromaticNumber ≤ (crossed G H).chromaticNumber := by
  apply chromaticNumber_mono_of_hom
  refine ⟨fun v => (v, v), fun {x y} h => ?_⟩
  exact ⟨fun he => h.ne (congrArg Prod.fst he), Or.inl h⟩

private abbrev Palette {V : Type} {k : ℕ} (c : V → Fin k) :=
  Fin k ⊕ {x : V × V // c x.1 < c x.2}

private def assign {V : Type} {k : ℕ} (c : V → Fin k) (x : V × V) : Palette c :=
  if h : c x.1 = c x.2 then .inl (c x.1)
  else if h' : c x.1 < c x.2 then .inr ⟨x, h'⟩
  else .inr ⟨x.swap, lt_of_le_of_ne (le_of_not_gt h') (fun hne => h hne.symm)⟩

private def assign_proper {V : Type} (G H : SimpleGraph V) {k : ℕ}
    (c : V → Fin k) (hc : ∀ x y, (G ⊔ H).Adj x y → c x ≠ c y) :
    (crossed G H).Coloring (Palette c) := by
  refine Coloring.mk (assign c) (fun {x y} hxy he => ?_)
  change x ≠ y ∧ ((G ⊔ H).Adj x.1 y.2 ∨ (G ⊔ H).Adj x.2 y.1) at hxy
  unfold assign at he
  split_ifs at he <;> simp at he
  · have hx : c x.1 = c x.2 := by assumption
    have hy : c y.1 = c y.2 := by assumption
    obtain ⟨_, hadj | hadj⟩ := hxy
    · exact hc _ _ hadj (he.trans hy)
    · exact hc _ _ hadj (hx.symm.trans he)
  · exact hxy.1 he
  · have hswap : x = y.swap := he
    subst x
    exact hxy.2.elim (fun h => (G ⊔ H).irrefl h) (fun h => (G ⊔ H).irrefl h)
  · have hswap : x.swap = y := he
    subst y
    exact hxy.2.elim (fun h => (G ⊔ H).irrefl h) (fun h => (G ⊔ H).irrefl h)
  · exact hxy.1 he

private theorem upper {V : Type} [Fintype V] (G H : SimpleGraph V) {k : ℕ}
    (c : V → Fin k) (hc : ∀ x y, (G ⊔ H).Adj x y → c x ≠ c y) :
    (crossed G H).chromaticNumber ≤ colorBound k c := by
  classical
  simpa [Palette, colorBound, Nat.card_eq_fintype_card] using
    (assign_proper G H c hc).colorable.chromaticNumber_le

private theorem sharp {V : Type} [Fintype V] (G H : SimpleGraph V) {k : ℕ}
    (c : V → Fin k) (hs : Function.Surjective c)
    (hc : ∀ x y, (G ⊔ H).Adj x y ↔ c x ≠ c y) :
    (crossed G H).chromaticNumber = colorBound k c := by
  classical
  apply le_antisymm (upper G H c fun x y => (hc x y).mp)
  choose rep hrep using hs
  let clique : Palette c → V × V :=
    Sum.elim (fun i => (rep i, rep i)) Subtype.val
  have hcard : colorBound k c ≤ Nat.card (Palette c) := by
    simp [Palette, colorBound, Nat.card_eq_fintype_card]
  apply le_chromaticNumber_of_pairwise_adj hcard clique
  intro s t hst
  have hd : clique s ≠ clique t := by
    intro he
    cases s with
    | inl i =>
      cases t with
      | inl j =>
        apply hst
        have he' : c (rep i) = c (rep j) := congrArg (c ∘ Prod.fst) he
        simpa [hrep] using he'
      | inr y =>
        have h1 : rep i = y.val.1 := congrArg Prod.fst he
        have h2 : rep i = y.val.2 := congrArg Prod.snd he
        exact (ne_of_lt y.property) (congrArg c (h1.symm.trans h2))
    | inr x =>
      cases t with
      | inl j =>
        have h1 : x.val.1 = rep j := congrArg Prod.fst he
        have h2 : x.val.2 = rep j := congrArg Prod.snd he
        exact (ne_of_lt x.property) (congrArg c (h1.trans h2.symm))
      | inr y =>
        exact hst (congrArg Sum.inr (Subtype.ext he))
  refine ⟨hd, ?_⟩
  rw [rawAdjacent, hc, hc]
  by_contra! hh
  have h1 := hh.1
  have h2 := hh.2
  cases s with
  | inl i =>
    cases t with
    | inl j =>
      apply hst
      simpa [clique, hrep] using h1
    | inr y =>
      change c (rep i) = c y.val.2 at h1
      change c (rep i) = c y.val.1 at h2
      exact (ne_of_lt y.property) (h2.symm.trans h1)
  | inr x =>
    cases t with
    | inl j =>
      change c x.val.1 = c (rep j) at h1
      change c x.val.2 = c (rep j) at h2
      exact (ne_of_lt x.property) (h1.trans h2.symm)
    | inr y =>
      change c x.val.1 = c y.val.2 at h1
      change c x.val.2 = c y.val.1 at h2
      exact (not_lt_of_gt y.property) (h1 ▸ h2 ▸ x.property)

end MO470456

theorem OMA.solution : type_of% @OMA.S_mo_470456.main := by
  intro V _ G H
  exact ⟨MO470456.raw_loops G H, MO470456.raw_colorable G H,
    MO470456.diagonal_bound G H, fun _ => MO470456.upper G H,
    fun _ => MO470456.sharp G H⟩
