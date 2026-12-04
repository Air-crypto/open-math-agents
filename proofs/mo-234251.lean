import OMAStatements.S_mo_234251
import Mathlib

open OMA.S_mo_234251

namespace MO234251

def blk (m : ℕ) (i : Fin m) : Set ℝ :=
  {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ ⌊((m : ℝ) ^ 2) * x⌋₊ % m = i}

lemma mem_pt (m : ℕ) (hm : 0 < m) (i : Fin m) (k : ℕ) (hk : k ≤ m ^ 2) (hki : k % m = i) :
    ((k : ℝ) / (m : ℝ) ^ 2) ∈ blk m i := by
  have hm' : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  refine ⟨⟨by positivity, ?_⟩, ?_⟩
  · rw [div_le_one hm']; exact_mod_cast hk
  · rw [mul_div_cancel₀ _ hm'.ne', Nat.floor_natCast, hki]

end MO234251

open MO234251 in
theorem OMA.solution : type_of% @OMA.S_mo_234251.main := by
  intro V
  obtain ⟨m, hm⟩ : ∃ m : ℕ, max V 0 + 2 < m := exists_nat_gt _
  have hmR : (2 : ℝ) < m := by linarith [le_max_right V 0]
  have hm0 : 0 < m := by exact_mod_cast (show (0 : ℝ) < m by linarith)
  have hmR0 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  refine ⟨m, blk m, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    exact ⟨_, mem_pt m hm0 i i (by nlinarith [i.isLt]) (Nat.mod_eq_of_lt i.isLt)⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hx hy
    exact hij (Fin.ext (hx.2.symm.trans hy.2))
  · ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩; exact hi.1
    · intro hx
      exact ⟨⟨⌊((m : ℝ) ^ 2) * x⌋₊ % m, Nat.mod_lt _ hm0⟩, hx, rfl⟩
  · have key : ∀ i : Fin m, ((m : ℝ) - 1) / m ≤ sSup (blk m i) - sInf (blk m i) := by
      intro i
      have hb := mem_pt m hm0 i i (by nlinarith [i.isLt]) (Nat.mod_eq_of_lt i.isLt)
      have hk : m * (m - 1) + (i : ℕ) ≤ m ^ 2 := by
        have := i.isLt
        rcases m with _ | m
        · omega
        · simp [Nat.succ_sub_one, sq]; nlinarith
      have hkm : (m * (m - 1) + (i : ℕ)) % m = i := by
        rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt i.isLt
      have ha := mem_pt m hm0 i _ hk hkm
      have hup : BddAbove (blk m i) := ⟨1, fun y hy => hy.1.2⟩
      have hlo : BddBelow (blk m i) := ⟨0, fun y hy => hy.1.1⟩
      have h1 := le_csSup hup ha
      have h2 := csInf_le hlo hb
      have hcast : ((m * (m - 1) + (i : ℕ) : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) + (i : ℝ) := by
        have : 1 ≤ m := hm0
        push_cast [Nat.cast_sub this]; ring
      rw [hcast] at h1
      have : ((m : ℝ) - 1) / m = ((m : ℝ) * ((m : ℝ) - 1) + (i : ℝ)) / (m : ℝ) ^ 2 - (i : ℝ) / (m : ℝ) ^ 2 := by
        field_simp; ring
      linarith
    calc V < (m : ℝ) - 1 := by linarith [le_max_left V 0]
      _ = ∑ _i : Fin m, ((m : ℝ) - 1) / m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      _ ≤ _ := Finset.sum_le_sum (fun i _ => key i)
