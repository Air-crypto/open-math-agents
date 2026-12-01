import OMAReductions.R_oeis_a179240_R1
import Mathlib

namespace FareyDenominatorRows

open OMA.S_oeis_a179240

private theorem one_mem (m : ℕ) : 1 ∈ fareyRow (m+1) := by
  unfold fareyRow
  apply List.mem_map.mpr
  refine ⟨0, (Finset.mem_sort (· ≤ ·)).mpr ?_, by decide⟩
  refine Finset.mem_image.mpr ⟨(0,1), ?_, by simp⟩
  simp

private theorem rowLength (l : List ℕ) :
    l.length ≤ (l.flatMap (fun m => fareyRow (m+1))).length := by
  induction l with
  | nil => simp
  | cons m l ih =>
    have h := List.length_pos_of_mem (one_mem m)
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    omega

theorem positive (n : ℕ) : 1 ≤ A006843 (n+1) := by
  classical
  let l := (List.range (n+1+1)).flatMap (fun m => fareyRow (m+1))
  have len : n < l.length := by
    have h := rowLength (List.range (n+1+1))
    simp only [List.length_range] at h
    exact lt_of_lt_of_le (by omega) h
  change 1 ≤ l.getD n 0
  rw [List.getD_eq_getElem _ _ len]
  have hm := List.getElem_mem len
  change l[n] ∈ (List.range (n+1+1)).flatMap (fun m => fareyRow (m+1)) at hm
  obtain ⟨m, _, hrow⟩ := List.mem_flatMap.mp hm
  obtain ⟨q, _, hq⟩ := List.mem_map.mp hrow
  exact hq ▸ q.den_pos

end FareyDenominatorRows

theorem OMA.solution : OMA.R_oeis_a179240_R1.H2 := FareyDenominatorRows.positive
