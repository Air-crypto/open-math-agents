import OMAStatements.S_mo_472149
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_472149.main := by
  intro n M hM π
  have uniq : ∀ a b c, (M.map π.toEmbedding).Adj a b → (M.map π.toEmbedding).Adj a c → b = c := by
    intro a b c hb hc
    rw [SimpleGraph.map_adj] at hb hc
    obtain ⟨u, w, huw, rfl, rfl⟩ := hb
    obtain ⟨u', w', hu'w', h1, rfl⟩ := hc
    have : u' = u := π.injective h1
    subst this
    obtain ⟨z, _, hz⟩ := hM u'
    have e1 := hz w huw
    have e2 := hz w' hu'w'
    rw [e1, ← e2]
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro a b hab
  rw [SimpleGraph.isBridge_iff]
  intro hr
  obtain ⟨p⟩ := hr
  cases p with
  | nil => exact hab.ne rfl
  | cons h p =>
    rename_i w
    have h1 := h
    rw [SimpleGraph.deleteEdges_adj] at h1
    obtain ⟨h1, h2⟩ := h1
    have : w = b := uniq _ _ _ h1 hab
    subst this
    exact h2 (by simp)
