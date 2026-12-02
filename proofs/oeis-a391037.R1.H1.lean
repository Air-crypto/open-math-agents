import OMAReductions.R_oeis_a391037_R1
import Mathlib

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a391037_R1.H1 := by
  intro c hc n h1 h2
  have hc' : c = 1 ∨ c = 5 ∨ c = 7 := by simpa using hc
  rcases hc' with rfl | rfl | rfl
  · interval_cases n
    · exact ⟨1, 1, 1, 1, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 1, 3, 1, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 3, 1, 1, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 1, 1, 3, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 3, 3, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 1, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 3, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 5, 3, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 1, 5, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 3, 5, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 1, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 3, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 5, 5, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 5, 5, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 5, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 1, 7, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 3, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 7, 5, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 3, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 5, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 5, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 5, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 3, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 1, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 7, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 11, 1, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 3, 7, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 11, 1, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 1, 11, 3, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 11, 3, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 11, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 3, 11, 3, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 7, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 11, 5, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 3, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 1, 11, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 3, 11, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 1, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 3, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 5, 11, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 11, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 5, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 11, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 1, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 7, 11, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 7, 11, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 7, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 5, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 1, 13, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 3, 13, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 1, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 13, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 5, 13, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 13, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 5, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 3, 5, 13, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 1, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 7, 13, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 11, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 7, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 11, 11, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 11, 11, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 11, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 3, 11, 11, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 17, 1, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 5, 7, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 17, 1, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 1, 17, 3, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 11, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 17, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 5, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 13, 11, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 17, 5, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 11, 13, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 17, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 11, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 3, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 13, 3, 3, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 11, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 17, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 1, 17, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 3, 17, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 1, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 3, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 5, 17, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 17, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 5, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 17, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 1, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 7, 17, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 17, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 7, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 5, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 5, 5, 17, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 7, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 11, 7, 11, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 19, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 7, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 19, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 1, 19, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 3, 19, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 1, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 3, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 5, 19, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 19, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 11, 17, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 11, 17, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 11, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 7, 19, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 7, 19, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 7, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 5, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 17, 13, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 11, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 17, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 3, 17, 13, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 13, 17, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 1, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 13, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 3, 13, 17, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 17, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 23, 1, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 11, 17, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 23, 1, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 1, 11, 19, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 11, 19, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 11, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 3, 11, 19, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 17, 1, 1, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 1, 19, 13, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 17, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 19, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 11, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 5, 11, 19, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 13, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 13, 19, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 23, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 13, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 23, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 23, 1, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 17, 5, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 17, 5, 5, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 11, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 1, 23, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 3, 23, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 1, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 3, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 5, 23, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 5, 23, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 5, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 3, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 1, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 7, 23, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 13, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 7, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 5, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 23, 11, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 23, 11, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 23, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 3, 23, 11, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 7, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 19, 17, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 3, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 17, 19, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 23, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 17, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 13, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 17, 5, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 11, 23, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 23, 13, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 11, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 23, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 3, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 13, 3, 19, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 23, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 5, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 11, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 23, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 19, 3, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 13, 23, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 19, 19, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 13, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 19, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 3, 19, 19, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 17, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 13, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 11, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 13, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 19, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 5, 19, 19, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 19, 11, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 19, 11, 3, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 17, 17, 1, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 11, 1, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 3, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 17, 17, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 29, 1, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 7, 13, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 29, 1, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 1, 29, 3, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 17, 17, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 23, 17, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 7, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 23, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 29, 5, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 29, 5, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 29, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 17, 23, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 23, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 17, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 19, 1, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 29, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 29, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 29, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 29, 1, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 5, 17, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 3, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 29, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 11, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 29, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 23, 19, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 23, 19, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 23, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 3, 23, 19, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 1, 29, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 3, 29, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 1, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 3, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 5, 29, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 29, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 5, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 29, 11, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 1, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 7, 29, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 19, 17, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 7, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 5, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 5, 5, 29, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 23, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 29, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 31, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 7, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 31, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 3, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 29, 13, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 23, 1, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 29, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 3, 29, 13, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 31, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 11, 29, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 23, 1, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 11, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 29, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 5, 29, 13, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 29, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 1, 31, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 3, 31, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 1, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 3, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 5, 31, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 13, 29, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 5, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 13, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 1, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 7, 31, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 19, 5, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 7, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 5, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 13, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 5, 13, 29, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 23, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 29, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 7, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 31, 13, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 3, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 31, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 29, 17, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 5, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 29, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 17, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 11, 31, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 31, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 11, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 7, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 29, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 5, 29, 17, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 19, 11, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 19, 11, 19, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 17, 29, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 17, 19, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 17, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 13, 31, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 23, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 13, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 29, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 29, 19, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 17, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 29, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 11, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 13, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 5, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 13, 5, 29, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 23, 11, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 29, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 5, 29, 19, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 19, 29, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 17, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 19, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 17, 19, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 13, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 13, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 11, 13, 29, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 31, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 19, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 7, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 23, 11, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 29, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 13, 29, 13, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 19, 23, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 17, 31, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 17, 31, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 17, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 23, 1, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 19, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 31, 19, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 19, 17, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 31, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 37, 3, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 3, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 37, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 11, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 5, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 37, 5, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 37, 5, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 37, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 37, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 19, 31, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 17, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 19, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 29, 23, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 37, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 29, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 31, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 7, 31, 19, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 19, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 23, 29, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 23, 29, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 23, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 29, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 13, 29, 17, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 37, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 7, 37, 5, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 11, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 23, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 19, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 19, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 17, 5, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 29, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 19, 29, 1, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 1, 37, 11, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 1, 37, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 3, 37, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 1, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 3, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 5, 37, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 5, 37, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 5, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 37, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 31, 23, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 7, 37, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 31, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 7, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 37, 13, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 19, 29, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 37, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 3, 37, 13, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 23, 31, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 7, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 23, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 3, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 37, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 5, 37, 13, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 5, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 17, 1, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 23, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 11, 37, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 31, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 11, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 17, 13, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 29, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 37, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 17, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 17, 7, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 11, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 23, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 23, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 13, 37, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 13, 37, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 13, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 37, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 41, 1, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 17, 31, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 41, 1, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 1, 41, 3, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 37, 17, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 41, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 37, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 29, 1, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 41, 5, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 37, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 41, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 41, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 37, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 5, 37, 17, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 13, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 41, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 41, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 41, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 41, 1, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 11, 7, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 29, 29, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 41, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 29, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 37, 19, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 17, 37, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 37, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 17, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 29, 1, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 29, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 5, 29, 29, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨5, 7, 13, 37, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 37, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 17, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 41, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 7, 41, 7, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 41, 11, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 5, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 41, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 29, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 7, 29, 29, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 1, 41, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 3, 41, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 1, 41, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 3, 41, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 5, 41, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 5, 41, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 5, 41, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 17, 17, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 41, 13, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 7, 41, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 41, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 29, 31, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 5, 41, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 29, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 37, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 17, 37, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 43, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 7, 41, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 43, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 29, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 17, 37, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 17, 37, 5, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 5, 41, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 29, 13, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 43, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 11, 41, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 41, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 37, 23, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 13, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 37, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 29, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 29, 17, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 41, 1, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 5, 11, 41, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 43, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 37, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 13, 41, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 13, 41, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 13, 41, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 3, 13, 41, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 31, 31, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 23, 37, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 31, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 1, 43, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 3, 43, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 1, 43, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 3, 43, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 5, 43, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 31, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 43, 13, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 1, 41, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 43, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 7, 43, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 7, 43, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 7, 43, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 5, 43, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 17, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 43, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 31, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 41, 19, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 7, 43, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 41, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 3, 43, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 7, 3, 43, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 17, 41, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 5, 43, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 17, 41, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 41, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 11, 43, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 11, 43, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 11, 43, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 3, 11, 43, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
  · interval_cases n
    · exact ⟨1, 1, 1, 1, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 1, 3, 1, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 3, 1, 1, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 1, 1, 3, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 3, 3, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 1, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 3, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 5, 3, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 1, 5, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 3, 5, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 1, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 3, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 5, 5, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 1, 5, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 5, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 1, 7, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 3, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 7, 5, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 3, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 5, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 5, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 5, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 3, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 1, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 7, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 11, 1, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 3, 7, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 11, 1, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 1, 11, 3, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 7, 7, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 11, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 3, 7, 7, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 7, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 11, 5, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 3, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 1, 11, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 3, 11, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 1, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 3, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 5, 11, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 11, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 5, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 11, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 1, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 7, 11, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 11, 7, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 7, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 5, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 1, 13, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 3, 13, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 1, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 13, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 5, 13, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 13, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 5, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 3, 1, 13, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 1, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 7, 13, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 11, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 7, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 11, 11, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 5, 1, 13, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 11, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 7, 11, 7, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 17, 1, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 5, 7, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 17, 1, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 1, 17, 3, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 11, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 17, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 5, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 13, 11, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 17, 5, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 11, 13, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 17, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 11, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 3, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 17, 5, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 11, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 17, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 1, 17, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 3, 17, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 1, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 3, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 5, 17, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 17, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 5, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 17, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 1, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 7, 17, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 17, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 7, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 5, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 5, 1, 17, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 7, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 7, 17, 5, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 19, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 7, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 19, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 1, 19, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 3, 19, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 1, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 3, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 5, 19, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 19, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 11, 17, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 3, 1, 19, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 11, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 7, 19, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 5, 19, 7, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 7, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 5, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 17, 13, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 11, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 17, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 3, 7, 19, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 13, 17, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 1, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 13, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 3, 17, 13, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 17, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 23, 1, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 11, 17, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 23, 1, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 1, 11, 19, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 5, 17, 13, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 11, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 11, 17, 5, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 17, 1, 1, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 1, 19, 13, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 17, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 19, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 11, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 17, 1, 1, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 7, 13, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 13, 19, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 23, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 13, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 23, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 23, 1, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 17, 5, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 23, 7, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 11, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 1, 23, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 3, 23, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 1, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 3, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 5, 23, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 1, 23, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 5, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 3, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 1, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 7, 23, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 13, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 7, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 5, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 23, 11, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 7, 23, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 23, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 3, 7, 23, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 7, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 19, 17, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 3, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 17, 19, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 23, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 17, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 13, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 17, 5, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 11, 23, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 23, 13, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 11, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 23, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 3, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 11, 23, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 23, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 5, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 11, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 23, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 19, 3, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 13, 23, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 19, 19, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 13, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 19, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 19, 3, 7, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 17, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 13, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 11, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 13, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 19, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 13, 17, 13, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 19, 11, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 7, 11, 23, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 17, 17, 1, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 11, 1, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 3, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 17, 17, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 29, 1, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 7, 13, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 29, 1, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 1, 29, 3, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 17, 17, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 23, 17, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 7, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 23, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 29, 5, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 17, 17, 5, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 29, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 17, 23, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 23, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 17, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 19, 1, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 29, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 29, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 29, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 29, 1, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 5, 17, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 3, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 29, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 11, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 29, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 23, 19, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 13, 3, 23, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 23, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 11, 11, 23, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 1, 29, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 3, 29, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 1, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 3, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 5, 29, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 29, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 5, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 29, 11, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 1, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 7, 29, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 19, 17, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 7, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 5, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 5, 1, 29, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 23, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 29, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 31, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 7, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 31, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 3, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 29, 13, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 23, 1, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 29, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 3, 31, 7, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 31, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 11, 29, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 23, 1, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 11, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 29, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 5, 31, 7, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 29, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 1, 31, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 3, 31, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 1, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 3, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 5, 31, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 13, 29, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 5, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 13, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 1, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 7, 31, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 19, 5, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 7, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 5, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 13, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 7, 31, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 23, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 29, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 7, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 31, 13, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 3, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 31, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 29, 17, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 5, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 29, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 17, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 11, 31, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 31, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 11, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 7, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 29, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 11, 31, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 19, 11, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 3, 11, 31, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 17, 29, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 17, 19, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 17, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 13, 31, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 23, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 13, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 29, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 29, 19, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 17, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 29, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 11, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 13, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 5, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 5, 17, 29, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 23, 11, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 29, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 5, 13, 31, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 19, 29, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 17, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 19, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 17, 19, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 13, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 13, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 7, 17, 29, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 31, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 19, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 7, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 23, 11, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 29, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 13, 31, 7, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 19, 23, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 17, 31, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 23, 11, 13, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 17, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 23, 1, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 19, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 31, 19, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 19, 17, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 31, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 37, 3, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 3, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 37, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 11, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 5, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 37, 5, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 13, 3, 31, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 37, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 37, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 19, 31, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 17, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 19, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 29, 23, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 37, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 29, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 31, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 3, 19, 31, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 19, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 23, 29, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 3, 29, 23, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 23, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 29, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 5, 19, 31, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 37, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨5, 13, 29, 3, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 11, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 23, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 19, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 19, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 17, 5, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 29, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 19, 29, 1, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 1, 37, 11, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 1, 37, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 3, 37, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 1, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 3, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 5, 37, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 1, 37, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 5, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 37, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 31, 23, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 7, 37, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 31, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 7, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 37, 13, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 19, 29, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 37, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 3, 31, 23, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 23, 31, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 7, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 23, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 3, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 37, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 23, 31, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 5, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 17, 1, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 23, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 11, 37, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 31, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 11, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 17, 13, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 29, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 37, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 17, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 17, 7, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 11, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 23, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 23, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 13, 37, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 17, 7, 31, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 13, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 37, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 41, 1, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 17, 31, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 41, 1, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 1, 41, 3, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 37, 17, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 41, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 37, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 29, 1, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 41, 5, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 37, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 41, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 41, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 37, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 41, 5, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 13, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 41, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 41, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 41, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 41, 1, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 11, 7, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 29, 29, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 41, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 29, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 37, 19, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 17, 37, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 37, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 17, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 29, 1, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 29, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 17, 37, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 3, 37, 19, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 37, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 17, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 41, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨5, 7, 19, 31, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 41, 11, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 5, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 41, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 29, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨5, 1, 37, 11, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 1, 41, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 3, 41, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 1, 41, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 3, 41, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 5, 41, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 1, 41, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 5, 41, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 17, 17, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 41, 13, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 7, 41, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 41, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 29, 31, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 5, 41, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 29, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 37, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 17, 37, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 43, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 7, 41, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 43, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 29, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 17, 37, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 43, 7, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 5, 41, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 29, 13, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 43, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 11, 41, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 41, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 37, 23, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 13, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 37, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 29, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 29, 17, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 41, 1, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 5, 11, 41, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 43, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 37, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 13, 41, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 13, 41, 1, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 3, 13, 41, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 7, 43, 7, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 31, 31, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 23, 37, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 31, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 1, 43, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 3, 43, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 1, 43, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 3, 43, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 5, 43, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 31, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 43, 13, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 1, 41, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 43, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 7, 43, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 5, 31, 31, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 7, 43, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 5, 43, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 17, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 43, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 31, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 41, 19, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 7, 43, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 41, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 3, 43, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 7, 31, 31, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 17, 41, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 5, 43, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 17, 41, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 41, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 11, 43, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 17, 41, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 11, 43, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 3, 17, 41, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
  · interval_cases n
    · exact ⟨1, 1, 1, 1, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 1, 3, 1, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 3, 1, 1, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 1, 1, 3, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 3, 3, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 1, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 3, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 5, 3, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 1, 5, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 3, 5, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 1, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 3, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 5, 5, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 3, 3, 3, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 5, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 1, 7, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 3, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 7, 5, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 3, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 5, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 5, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 5, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 3, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 1, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 7, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 11, 1, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 3, 7, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 11, 1, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 1, 11, 3, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 7, 3, 3, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 11, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 7, 7, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 7, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 11, 5, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 3, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 1, 11, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 3, 11, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 1, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 3, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 5, 11, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 11, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 5, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 11, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 1, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 7, 11, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 3, 3, 11, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 7, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 5, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 1, 13, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 3, 13, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 1, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 13, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 5, 13, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 13, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 5, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 1, 13, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 1, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 7, 13, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 11, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 7, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 11, 11, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 3, 5, 13, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 11, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 5, 1, 13, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 17, 1, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 5, 7, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 17, 1, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 1, 17, 3, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 11, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 17, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 5, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 13, 11, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 17, 5, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 11, 13, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 17, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 11, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 3, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 7, 5, 13, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 11, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 17, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 1, 17, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 3, 17, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 1, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 3, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 5, 17, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 17, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 5, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 17, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 1, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 7, 17, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 17, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 7, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 5, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 3, 5, 17, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 7, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 5, 1, 17, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 19, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 7, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 19, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 1, 19, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 3, 19, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 1, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 3, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 5, 19, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 19, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 11, 17, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 1, 19, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 11, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 7, 19, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 3, 3, 19, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 7, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 5, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 17, 13, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 11, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 17, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 7, 19, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 13, 17, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 1, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 13, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 17, 13, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 17, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 23, 1, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 11, 17, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 23, 1, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 1, 11, 19, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 3, 13, 17, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 11, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 5, 17, 13, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 17, 1, 1, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 1, 19, 13, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 17, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 19, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 11, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 3, 11, 19, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 13, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 13, 19, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 23, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 13, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 23, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 23, 1, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 17, 5, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 7, 13, 17, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 11, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 1, 23, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 3, 23, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 1, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 3, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 5, 23, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨5, 1, 3, 11, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 5, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 3, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 1, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 7, 23, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 13, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 7, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 5, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 23, 11, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 11, 3, 19, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 23, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 7, 23, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 7, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 19, 17, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 3, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 17, 19, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 23, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 17, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 13, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 17, 5, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 11, 23, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 23, 13, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 11, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 23, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 3, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 11, 13, 17, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 23, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 5, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 11, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 23, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 19, 3, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 13, 23, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 19, 19, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 13, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 19, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 5, 11, 23, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 17, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 13, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 11, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 13, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 19, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 3, 19, 19, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 19, 11, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 13, 17, 13, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 17, 17, 1, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 11, 1, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 3, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 17, 17, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 29, 1, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 7, 13, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 29, 1, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 1, 29, 3, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 17, 17, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 23, 17, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 7, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 23, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 29, 5, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 3, 29, 1, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 3, 29, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 17, 23, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 23, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 17, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 19, 1, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 29, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 29, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 29, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 29, 1, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 5, 17, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 3, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 29, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 11, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 29, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 23, 19, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 7, 29, 1, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 3, 23, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 13, 3, 23, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 1, 29, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 3, 29, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 1, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 3, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 5, 29, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 29, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 5, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 29, 11, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 1, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 7, 29, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 19, 17, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 7, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 5, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 3, 5, 29, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 23, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 29, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 31, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 7, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 31, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 3, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 29, 13, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 23, 1, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 29, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 31, 7, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 31, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 11, 29, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 23, 1, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 11, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 29, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 3, 29, 13, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 29, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 1, 31, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 3, 31, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 1, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 3, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 5, 31, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 13, 29, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 5, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 13, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 1, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 7, 31, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 19, 5, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 7, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 5, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 13, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 3, 13, 29, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 23, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 29, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 7, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 31, 13, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 3, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 31, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 29, 17, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 5, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 29, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 17, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 11, 31, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 31, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 11, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 7, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 29, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 3, 29, 17, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 19, 11, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 11, 31, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 17, 29, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 17, 19, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 17, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 13, 31, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 23, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 13, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 29, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 29, 19, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 17, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 29, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 11, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 13, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 5, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 7, 29, 17, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 23, 11, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 29, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 3, 29, 19, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 19, 29, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 17, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 19, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 17, 19, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 13, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 13, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨5, 1, 29, 3, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 31, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 19, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 7, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 23, 11, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 29, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 11, 13, 29, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 19, 23, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 17, 31, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 5, 19, 29, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 17, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 23, 1, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 19, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 31, 19, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 19, 17, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 31, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 37, 3, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 3, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 37, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 11, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 5, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 37, 5, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 3, 31, 19, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 37, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 37, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 19, 31, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 17, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 19, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 29, 23, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 37, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 29, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 31, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 19, 31, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 19, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 23, 29, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 29, 23, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 23, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 29, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 7, 31, 19, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 37, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 5, 19, 31, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 11, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 23, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 19, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 19, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 17, 5, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 29, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 19, 29, 1, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 1, 37, 11, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 1, 37, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 3, 37, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 1, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 3, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 5, 37, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 19, 29, 1, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 3, 5, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 37, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 31, 23, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 7, 37, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 31, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 7, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 37, 13, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 19, 29, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 37, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 31, 23, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 23, 31, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 7, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 23, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 3, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 37, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 3, 37, 13, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 5, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 17, 1, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 23, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 11, 37, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 31, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 11, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 17, 13, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 29, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 37, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 17, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 17, 7, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 11, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 23, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 23, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 13, 37, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 7, 37, 13, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 13, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 37, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 41, 1, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 17, 31, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 41, 1, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 1, 41, 3, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 37, 17, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 41, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 37, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 29, 1, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 41, 5, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 37, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 41, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 41, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 37, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 3, 37, 17, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 13, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 41, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 41, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 41, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 41, 1, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 11, 7, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 29, 29, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 41, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 29, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 37, 19, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 17, 37, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 37, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 17, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 29, 1, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 29, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 3, 29, 29, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 37, 19, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 37, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 17, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 41, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 29, 1, 11, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 41, 11, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 5, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 41, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 29, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 5, 17, 37, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 1, 41, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 3, 41, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 1, 41, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 3, 41, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 5, 41, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 7, 29, 29, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 5, 41, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 17, 17, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 41, 13, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 7, 41, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 41, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 29, 31, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 5, 41, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 29, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 37, 17, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 17, 37, 3, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 43, 7, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 7, 41, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 43, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 29, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 17, 37, 5, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 11, 37, 17, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 5, 41, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 29, 13, 11, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 43, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 11, 41, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 41, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 37, 23, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 13, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 37, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 29, 29, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 29, 17, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 41, 1, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 5, 11, 41, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 43, 7, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 37, 23, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 13, 41, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 11, 29, 29, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 13, 41, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 13, 41, 1, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, by norm_num⟩
    · exact ⟨1, 1, 31, 31, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 23, 37, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 31, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 1, 43, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 3, 43, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 1, 43, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 3, 43, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 5, 43, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 31, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 43, 13, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 11, 1, 41, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 43, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 7, 43, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 3, 3, 43, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 7, 43, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 5, 43, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 13, 17, 37, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 43, 13, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 31, 31, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 41, 19, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 7, 43, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 41, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 3, 43, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 13, 17, 37, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 17, 41, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 7, 5, 43, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 17, 41, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 5, 41, 19, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 1, 11, 43, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 7, 3, 43, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨1, 3, 11, 43, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
    · exact ⟨3, 1, 17, 41, Or.inr ⟨by norm_num, by decide⟩, Or.inl rfl, Or.inr ⟨by norm_num, by decide⟩, Or.inr ⟨by norm_num, by decide⟩, by norm_num⟩
