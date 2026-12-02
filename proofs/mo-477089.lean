import OMAStatements.S_mo_477089
import Mathlib

namespace MO477089

open OMA.S_mo_477089

def phi (n k : ℕ) : ℤ × ℤ →+ ZMod n where
  toFun z := ((z.1 + k * z.2 : ℤ) : ZMod n)
  map_zero' := by simp
  map_add' a b := by simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring

lemma tile (n k : ℕ) (S : Finset (ℤ × ℤ))
    (hex : ∀ r : ZMod n, ∃ p ∈ S, phi n k p = r)
    (huniq : ∀ p ∈ S, ∀ p' ∈ S, phi n k p = phi n k p' → p = p') :
    ∃ L' : AddSubgroup (ℤ × ℤ), ∀ z : ℤ × ℤ,
      ∃! q : (ℤ × ℤ) × (ℤ × ℤ), q.1 ∈ L' ∧ q.2 ∈ S ∧ q.1 + q.2 = z := by
  refine ⟨(phi n k).ker, fun z => ?_⟩
  obtain ⟨p, hp, hpz⟩ := hex (phi n k z)
  refine ⟨(z - p, p), ⟨?_, hp, by simp⟩, ?_⟩
  · rw [AddMonoidHom.mem_ker, map_sub, hpz, sub_self]
  · rintro ⟨q1, q2⟩ ⟨hq1, hq2, hsum⟩
    simp only at hq1 hq2 hsum
    have h2 : phi n k q2 = phi n k p := by
      rw [hpz, ← hsum, map_add, AddMonoidHom.mem_ker.mp hq1, zero_add]
    have := huniq q2 hq2 p hp h2
    subst this
    ext <;> simp [← hsum]

end MO477089

open MO477089 in
theorem OMA.solution : type_of% @OMA.S_mo_477089.main := by
  constructor
  · apply tile 5 2
    · intro r
      simp only [phi, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      revert r; decide
    · simp only [phi, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      decide
  · apply tile 7 2
    · intro r
      simp only [phi, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      revert r; decide
    · simp only [phi, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      decide
