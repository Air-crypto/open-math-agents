import OMAStatements.S_mo_496974
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_496974.main := by
  intro A hA hAA
  have hdet : A.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.1 hA).2
  rw [Matrix.det_fin_two] at hdet
  have e00 := congrFun (congrFun hAA 0) 0
  have e01 := congrFun (congrFun hAA 0) 1
  have e10 := congrFun (congrFun hAA 1) 0
  have e11 := congrFun (congrFun hAA 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
  have hA' : A = !![A 0 0, A 0 1; A 1 0, A 1 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hA']
  generalize A 0 0 = a at *
  generalize A 0 1 = b at *
  generalize A 1 0 = c at *
  generalize A 1 1 = d at *
  have ht : a + d ≠ 0 := by
    intro h
    have : d = -a := by linear_combination h
    subst this
    have : (2 : ℂ) = 0 := by linear_combination -e00 - hdet
    norm_num at this
  have hb : b = 0 := by
    have : b * (a + d) = 0 := by linear_combination e01
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h ht
  have hc : c = 0 := by
    have : c * (a + d) = 0 := by linear_combination e10
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h ht
  subst hb hc
  have h2 : a * a = 1 := by linear_combination e00
  have h3 : a * d = 1 := by linear_combination hdet
  have h1 : d = a := by
    have : a * (d - a) = 0 := by linear_combination h3 - h2
    rcases mul_eq_zero.1 this with h | h
    · rw [h] at h2; simp at h2
    · linear_combination h
  subst h1
  have : (d - 1) * (d + 1) = 0 := by linear_combination h2
  rcases mul_eq_zero.1 this with h | h
  · left
    have ha : d = 1 := by linear_combination h
    subst ha
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · right
    have ha : d = -1 := by linear_combination h
    subst ha
    ext i j; fin_cases i <;> fin_cases j <;> simp
