import OMAStatements.S_mo_456216
import Mathlib

open OMA.S_mo_456216 in
theorem OMA.solution : type_of% @OMA.S_mo_456216.main := by
  intro X _ f g h
  have h0 : ∀ f : X → X, iterateDist f f = 0 := by
    intro f
    simp [iterateDist]
  refine ⟨h0 f, ?_, ?_, ?_⟩
  · simp only [iterateDist]
    simp_rw [edist_comm]
  · unfold iterateDist
    refine iSup_le fun x => iSup_le fun n => ?_
    calc edist (f^[n] x) (h^[n] x) ≤ edist (f^[n] x) (g^[n] x) + edist (g^[n] x) (h^[n] x) :=
          edist_triangle _ _ _
      _ ≤ _ := by
        gcongr
        · exact (le_iSup (fun n => edist (f^[n] x) (g^[n] x)) n).trans
            (le_iSup (fun x => ⨆ n, edist (f^[n] x) (g^[n] x)) x)
        · exact (le_iSup (fun n => edist (g^[n] x) (h^[n] x)) n).trans
            (le_iSup (fun x => ⨆ n, edist (g^[n] x) (h^[n] x)) x)
  · constructor
    · intro hfg
      funext x
      have : edist (f^[1] x) (g^[1] x) = 0 := by
        have := le_iSup (fun n => edist (f^[n] x) (g^[n] x)) 1
        have h2 := (le_iSup (fun x => ⨆ n, edist (f^[n] x) (g^[n] x)) x)
        unfold iterateDist at hfg
        rw [hfg] at h2
        exact le_antisymm (this.trans h2) bot_le
      simpa using this
    · rintro rfl
      exact h0 f
