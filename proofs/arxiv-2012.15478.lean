import OMAStatements.S_arxiv_2012_15478
import Mathlib

open scoped Quandles in
theorem OMA.solution : type_of% @OMA.S_arxiv_2012_15478.main := by
  intro Q _ a b c t h1 h2 h3 h4 h5
  simp only [OMA.S_arxiv_2012_15478.ex, OMA.S_arxiv_2012_15478.exInv,
    OMA.S_arxiv_2012_15478.exIter] at *
  set p : Q → Q := fun z => a ◃ (b ◃ z) with hp
  set q : Q → Q := fun z => b ◃ (a ◃ z) with hq
  have hd : ∀ u v z : Q, u ◃ (v ◃ z) = (u ◃ v) ◃ (u ◃ z) := fun u v z => Shelf.self_distrib
  have hpq : ∀ z, p (q z) = z := by intro z; simp only [hp, hq]; rw [h2, h1]
  have hqp : ∀ z, q (p z) = z := by intro z; simp only [hp, hq]; rw [h1, h2]
  have FG : ∀ z, p^[t] (q^[t] z) = z := fun z =>
    (Function.LeftInverse.iterate (f := q) (g := p) hpq t) z
  have GF : ∀ z, q^[t] (p^[t] z) = z := fun z =>
    (Function.LeftInverse.iterate (f := p) (g := q) hqp t) z
  -- automorphism property
  have autp : ∀ u z, p (u ◃ z) = p u ◃ p z := by
    intro u z; simp only [hp]; rw [hd b u z, hd a (b ◃ u) (b ◃ z)]
  have autq : ∀ u z, q (u ◃ z) = q u ◃ q z := by
    intro u z; simp only [hq]; rw [hd a u z, hd b (a ◃ u) (a ◃ z)]
  have autF : ∀ n : ℕ, ∀ u z, p^[n] (u ◃ z) = p^[n] u ◃ p^[n] z := by
    intro n; induction n with
    | zero => intro u z; rfl
    | succ n ih => intro u z; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', ih, autp]
  have hac : a ◃ c = b ◃ c := by
    have := congrArg (fun x => b ◃ x) h3
    simp only [h2] at this
    exact this
  have pc : p c = c := by
    simp only [hp]; rw [← hac, h1]
  have qc : q c = c := by simp only [hq]; exact h3
  have Fc : p^[t] c = c := Function.iterate_fixed pc t
  have comF : ∀ z, p^[t] (c ◃ z) = c ◃ p^[t] z := by
    intro z; rw [autF, Fc]
  have hY : c ◃ b = p^[t] a := by
    have := congrArg (p^[t]) h5
    rw [comF, FG] at this
    exact this
  have e4 : c ◃ (b ◃ (c ◃ b)) = b := by rw [hY]; exact h4
  have e2 : Rack.invAct c (p^[t] a) = b := by rw [← hY]; exact Rack.invAct_act_eq c b
  have e1 : p^[t] (Rack.invAct c a) = b := by
    have : p^[t] (Rack.invAct c a) = Rack.invAct c (p^[t] a) := by
      have h6 : c ◃ p^[t] (Rack.invAct c a) = p^[t] a := by
        rw [← comF, Rack.act_invAct_eq]
      rw [← h6, Rack.invAct_act_eq]
    rw [this]; exact e2
  have e3 : c ◃ (a ◃ (c ◃ a)) = a := by
    have s2 : p^[t] (a ◃ (c ◃ a)) = b := by
      calc p^[t] (a ◃ (c ◃ a)) = (p^[t] a) ◃ (p^[t] (c ◃ a)) := autF t a (c ◃ a)
        _ = (c ◃ b) ◃ (c ◃ (p^[t] a)) := by rw [hY, comF]
        _ = (c ◃ b) ◃ (c ◃ (c ◃ b)) := by rw [hY]
        _ = c ◃ (b ◃ (c ◃ b)) := (hd c b (c ◃ b)).symm
        _ = b := e4
    have s3 : a ◃ (c ◃ a) = q^[t] b := by
      rw [← s2, GF]
    rw [s3]; exact h5
  exact ⟨e1, e2, e3, e4⟩
