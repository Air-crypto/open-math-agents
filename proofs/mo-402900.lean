import OMAStatements.S_mo_402900
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_402900.main := by
  intro m hm hp
  have H : ∀ s : ℕ, Nat.Prime (m + s) → ∀ q : ℕ, Nat.Prime q → (m + s) % q = 0 → m + s = q := by
    intro s hs q hq h
    have hd : q ∣ m + s := Nat.dvd_of_mod_eq_zero h
    rcases (Nat.dvd_prime hs).mp hd with h1 | h1
    · exact absurd h1 hq.one_lt.ne'
    · exact h1.symm
  have mem : ∀ s ∈ OMA.S_mo_402900.offsets, Nat.Prime (m + s) := hp
  have p1 := mem 1 (by simp [OMA.S_mo_402900.offsets])
  have p31 := mem 31 (by simp [OMA.S_mo_402900.offsets])
  have p33 := mem 33 (by simp [OMA.S_mo_402900.offsets])
  have p39 := mem 39 (by simp [OMA.S_mo_402900.offsets])
  have p63 := mem 63 (by simp [OMA.S_mo_402900.offsets])
  have p91 := mem 91 (by simp [OMA.S_mo_402900.offsets])
  have p159 := mem 159 (by simp [OMA.S_mo_402900.offsets])
  have p169 := mem 169 (by simp [OMA.S_mo_402900.offsets])
  have p219 := mem 219 (by simp [OMA.S_mo_402900.offsets])
  have p235 := mem 235 (by simp [OMA.S_mo_402900.offsets])
  have a2 : m % 2 = 0 := by
    by_contra hc
    have hc2 : m % 2 = 1 := by omega
    rcases hc2 with h
    · have := H 1 p1 2 (by norm_num) (by omega)
      omega
  have a3 : m % 3 = 1 := by
    by_contra hc
    have hc2 : m % 3 = 0 ∨ m % 3 = 2 := by omega
    rcases hc2 with h | h
    · have := H 33 p33 3 (by norm_num) (by omega)
      omega
    · have := H 1 p1 3 (by norm_num) (by omega)
      omega
  have a5 : m % 5 = 3 := by
    by_contra hc
    have hc2 : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 4 := by omega
    rcases hc2 with h | h | h | h
    · have := H 235 p235 5 (by norm_num) (by omega)
      omega
    · have := H 39 p39 5 (by norm_num) (by omega)
      omega
    · have := H 33 p33 5 (by norm_num) (by omega)
      omega
    · have := H 1 p1 5 (by norm_num) (by omega)
      omega
  have a7 : m % 7 = 1 := by
    by_contra hc
    have hc2 : m % 7 = 0 ∨ m % 7 = 2 ∨ m % 7 = 3 ∨ m % 7 = 4 ∨ m % 7 = 5 ∨ m % 7 = 6 := by omega
    rcases hc2 with h | h | h | h | h | h
    · have := H 63 p63 7 (by norm_num) (by omega)
      omega
    · have := H 33 p33 7 (by norm_num) (by omega)
      omega
    · have := H 39 p39 7 (by norm_num) (by omega)
      omega
    · have := H 31 p31 7 (by norm_num) (by omega)
      omega
    · have := H 219 p219 7 (by norm_num) (by omega)
      omega
    · have := H 1 p1 7 (by norm_num) (by omega)
      omega
  exact ⟨a2, a3, a5, a7⟩
