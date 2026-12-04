import OMAStatements.S_mo_324534
import Mathlib

open OMA.S_mo_324534

namespace HS324

def g (r : ℕ) : ℤ := if r = 0 then 1 else if r = 1 then -1 else 0

lemma Z0 (d : ℕ) (hd : 2 ≤ d) : ∑ t ∈ Finset.range d, g (t % d) = 0 := by
  have : ∀ t ∈ Finset.range d, g (t % d) = g t := fun t ht => by
    rw [Nat.mod_eq_of_lt (Finset.mem_range.mp ht)]
  rw [Finset.sum_congr rfl this]
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have : ∑ k ∈ Finset.range e, g (k + 1 + 1) = 0 :=
    Finset.sum_eq_zero fun k _ => by simp [g]
  rw [this]; simp [g]

lemma Zs (d : ℕ) (hd : 2 ≤ d) : ∀ s : ℕ, ∑ t ∈ Finset.range d, g ((s + t) % d) = 0 := by
  intro s
  induction s with
  | zero => simpa using Z0 d hd
  | succ s ih =>
    have h1 : ∑ t ∈ Finset.range d, g ((s + 1 + t) % d) =
        ∑ t ∈ Finset.range d, g ((s + t) % d) - g (s % d) + g ((s + d) % d) := by
      have e1 : ∑ t ∈ Finset.range (d + 1), g ((s + t) % d) =
          ∑ t ∈ Finset.range d, g ((s + t) % d) + g ((s + d) % d) := Finset.sum_range_succ _ _
      have e2 : ∑ t ∈ Finset.range (d + 1), g ((s + t) % d) =
          ∑ t ∈ Finset.range d, g ((s + 1 + t) % d) + g (s % d) := by
        rw [Finset.sum_range_succ' (fun t => g ((s + t) % d)) d]
        simp only [add_zero]
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [show s + (t + 1) = s + 1 + t by ring]
      linarith
    rw [h1, ih]; simp [Nat.add_mod_right]

lemma period (d i w : ℕ) (hd : 2 ≤ d) (hw : d ∣ w) :
    ∑ t ∈ Finset.range w, g ((i + t) % d) = 0 := by
  obtain ⟨q, rfl⟩ := hw
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, zero_add]
    have := Zs d hd (i + d * q)
    rw [← this]
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    rw [← add_assoc]

end HS324

theorem OMA.solution : type_of% @OMA.S_mo_324534.main := by
  intro n w hw2 hwn hgcd
  set d := Nat.gcd n w with hdd
  have hdn : d ∣ n := Nat.gcd_dvd_left n w
  have hdw : d ∣ w := Nat.gcd_dvd_right n w
  have hn : 0 < n := by omega
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun j => HS324.g (j.val % d), ?_, ?_⟩
  · intro h
    have := congrFun h ⟨0, hn⟩
    simp [HS324.g] at this
  · ext i
    simp only [Matrix.mulVec, dotProduct, cyclicBand, Matrix.of_apply, Pi.zero_apply]
    have key : ∑ j : Fin n, (if ∃ t < w, (i.val + t) % n = j.val then (1:ℤ) else 0) * HS324.g (j.val % d)
        = ∑ t ∈ Finset.range w, HS324.g ((i.val + t) % d) := by
      classical
      let φ : ℕ → Fin n := fun t => ⟨(i.val + t) % n, Nat.mod_lt _ hn⟩
      have hinj : Set.InjOn φ (Finset.range w : Set ℕ) := by
        intro t ht t' ht' h
        have h1 : (i.val + t) % n = (i.val + t') % n := congrArg Fin.val h
        have h2 : Nat.ModEq n (i.val + t) (i.val + t') := h1
        have h3 := Nat.ModEq.add_left_cancel' i.val h2
        have ht1 : t < n := lt_of_lt_of_le (Finset.mem_range.mp ht) hwn
        have ht2 : t' < n := lt_of_lt_of_le (Finset.mem_range.mp ht') hwn
        have := h3
        unfold Nat.ModEq at this
        rwa [Nat.mod_eq_of_lt ht1, Nat.mod_eq_of_lt ht2] at this
      have himg : (Finset.range w).image φ = Finset.univ.filter (fun j : Fin n => ∃ t < w, (i.val + t) % n = j.val) := by
        ext j
        simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩
        · rintro ⟨t, ht, h⟩; exact ⟨t, ht, Fin.ext h⟩
      simp_rw [ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_filter, ← himg, Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun t _ => ?_
      show HS324.g (((i.val + t) % n) % d) = _
      rw [Nat.mod_mod_of_dvd _ hdn]
    rw [key]
    exact HS324.period d i.val w hgcd hdw
