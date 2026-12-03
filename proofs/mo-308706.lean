import OMAStatements.S_mo_308706
import Mathlib

namespace OMA.T308706
open OMA.S_mo_308706 Equiv

abbrev P4 := Equiv.Perm (Fin 4)

/-- Stabilizer of the partition into blocks given by `blk`. -/
def Dsub (blk : Fin 4 → Fin 2) : Subgroup P4 where
  carrier := {σ | ∀ i j, (blk i = blk j ↔ blk (σ i) = blk (σ j))}
  mul_mem' := by
    intro a b ha hb i j
    rw [hb i j]
    have := ha (b i) (b j)
    simpa [Equiv.Perm.mul_apply] using this
  one_mem' := by intro i j; simp
  inv_mem' := by
    intro a ha i j
    have := ha (a⁻¹ i) (a⁻¹ j)
    simpa using this.symm

lemma Dcard (blk : Fin 4 → Fin 2) (hb : blk = ![0, 0, 1, 1] ∨ blk = ![0, 1, 0, 1]) :
    Nat.card (Dsub blk) = 8 := by
  rcases hb with rfl | rfl
  · show Nat.card {σ : P4 // ∀ i j, (![0, 0, 1, 1] i = ![0, 0, 1, 1] j ↔
      ![0, 0, 1, 1] (σ i) = ![0, 0, 1, 1] (σ j))} = 8
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide
  · show Nat.card {σ : P4 // ∀ i j, (![0, 1, 0, 1] i = ![0, 1, 0, 1] j ↔
      ![0, 1, 0, 1] (σ i) = ![0, 1, 0, 1] (σ j))} = 8
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide

lemma nil_of_le (blk : Fin 4 → Fin 2) (hb : blk = ![0, 0, 1, 1] ∨ blk = ![0, 1, 0, 1]) (y z : P4)
    (hy : y ∈ Dsub blk) (hz : z ∈ Dsub blk) :
    Group.IsNilpotent (Subgroup.closure ({y, z} : Set P4)) := by
  have hle : Subgroup.closure ({y, z} : Set P4) ≤ Dsub blk := by
    rw [Subgroup.closure_le]
    intro a ha
    rcases ha with rfl | ha
    · exact hy
    · rw [Set.mem_singleton_iff] at ha; rw [ha]; exact hz
  have hcard : Nat.card (Subgroup.closure ({y, z} : Set P4)) ∣ 2 ^ 3 := by
    have := Subgroup.card_dvd_of_le hle
    rw [Dcard blk hb] at this
    simpa using this
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (IsPGroup.of_card_dvd_pow hcard).isNilpotent

lemma cent : ∀ z : P4, z * (swap 0 1 * swap 2 3) = (swap 0 1 * swap 2 3) * z →
    z * (swap 0 1 * swap 0 2) = (swap 0 1 * swap 0 2) * z → z = 1 := by
  decide

end OMA.T308706

open OMA.T308706 OMA.S_mo_308706 Equiv in
theorem OMA.solution : type_of% @OMA.S_mo_308706.main := by
  rintro ⟨H, hH⟩
  have hA : (![0, 0, 1, 1] : Fin 4 → Fin 2) = ![0, 0, 1, 1] ∨ (![0, 0, 1, 1] : Fin 4 → Fin 2) = ![0, 1, 0, 1] :=
    Or.inl rfl
  have hB : (![0, 1, 0, 1] : Fin 4 → Fin 2) = ![0, 0, 1, 1] ∨ (![0, 1, 0, 1] : Fin 4 → Fin 2) = ![0, 1, 0, 1] :=
    Or.inr rfl
  have hg : swap (0 : Fin 4) 1 ∈ nilpotentizer (swap (0 : Fin 4) 1 * swap 2 3) :=
    nil_of_le _ hA _ _ (by show ∀ i j, _; decide) (by show ∀ i j, _; decide)
  have hh : swap (0 : Fin 4) 2 ∈ nilpotentizer (swap (0 : Fin 4) 1 * swap 2 3) :=
    nil_of_le _ hB _ _ (by show ∀ i j, _; decide) (by show ∀ i j, _; decide)
  have hg' : swap (0 : Fin 4) 1 ∈ H := by
    rw [← SetLike.mem_coe, hH]; exact hg
  have hh' : swap (0 : Fin 4) 2 ∈ H := by
    rw [← SetLike.mem_coe, hH]; exact hh
  have hc : swap (0 : Fin 4) 1 * swap 0 2 ∈ H := H.mul_mem hg' hh'
  rw [← SetLike.mem_coe, hH] at hc
  have hnil : Group.IsNilpotent (Subgroup.closure ({swap (0 : Fin 4) 1 * swap 2 3, swap (0 : Fin 4) 1 * swap 0 2} : Set P4)) := hc
  set K := Subgroup.closure ({swap (0 : Fin 4) 1 * swap 2 3, swap (0 : Fin 4) 1 * swap 0 2} : Set P4) with hK
  have hxK : (swap (0 : Fin 4) 1 * swap 2 3) ∈ K := Subgroup.subset_closure (by simp)
  have hcK : (swap (0 : Fin 4) 1 * swap 0 2) ∈ K := Subgroup.subset_closure (by simp)
  haveI : Nontrivial K := ⟨⟨⟨_, hxK⟩, 1, by
    intro h
    have := congrArg Subtype.val h
    exact (by decide : (swap (0 : Fin 4) 1 * swap 2 3 : P4) ≠ 1) this⟩⟩
  have hne := Group.IsNilpotent.center_ne_bot (G := K)
  obtain ⟨a, ha⟩ := (Subgroup.ne_bot_iff_exists_ne_one).1 hne
  have h1 := Subgroup.mem_center_iff.1 a.2 ⟨_, hxK⟩
  have h2 := Subgroup.mem_center_iff.1 a.2 ⟨_, hcK⟩
  apply ha
  apply Subtype.ext
  apply Subtype.ext
  show (a : K).1 = 1
  exact cent _ (by simpa using congrArg Subtype.val h1.symm) (by simpa using congrArg Subtype.val h2.symm)
