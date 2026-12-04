import OMAStatements.S_arxiv_2512_24346
import Mathlib

namespace HS2512

def w {m : ℕ} (c : Composition m) : ℚ :=
  (-1 : ℚ) ^ c.length / ((c.blocks.map Nat.factorial).prod : ℚ)

lemma fin_sum (n : ℕ) : ∑ b ∈ Finset.range (n+1),
    - (1 / ((b + 1).factorial : ℚ)) * ((-1 : ℚ) ^ (n - b) / ((n - b).factorial : ℚ))
    = (-1 : ℚ) ^ (n+1) / ((n+1).factorial : ℚ) := by
  set N := n + 1 with hN
  let g : ℕ → ℚ := fun j => (-1 : ℚ) ^ (N - j) / ((j.factorial : ℚ) * ((N - j).factorial : ℚ))
  have hg : ∀ j ∈ Finset.range (N+1), g j = (-1 : ℚ) ^ N / (N.factorial : ℚ) * ((-1 : ℚ) ^ j * (N.choose j : ℤ)) := by
    intro j hj
    have hjN : j ≤ N := by simpa [Nat.lt_succ_iff] using hj
    rw [Int.cast_natCast, Nat.cast_choose ℚ hjN]
    have h1 : (-1 : ℚ) ^ (N - j) = (-1) ^ N * (-1) ^ j := by
      have : (-1 : ℚ) ^ N = (-1) ^ (N - j) * (-1) ^ j := by
        rw [← pow_add]; congr 1; omega
      rw [this, mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp
    simp only [g, h1]
    have : (j.factorial : ℚ) ≠ 0 := by positivity
    have : ((N - j).factorial : ℚ) ≠ 0 := by positivity
    have : (N.factorial : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
  have hz : ∑ j ∈ Finset.range (N+1), g j = 0 := by
    rw [Finset.sum_congr rfl hg, ← Finset.mul_sum]
    have := Int.alternating_sum_range_choose (n := N)
    have hN1 : N ≠ 0 := by omega
    simp [hN1] at this
    have h2 : ∑ i ∈ Finset.range (N+1), (-1 : ℚ) ^ i * ((N.choose i : ℤ) : ℚ) = 0 := by
      exact_mod_cast this
    rw [h2]; simp
  rw [Finset.sum_range_succ'] at hz
  have e : ∀ b ∈ Finset.range N, - (1 / ((b + 1).factorial : ℚ)) * ((-1 : ℚ) ^ (n - b) / ((n - b).factorial : ℚ)) = - g (b+1) := by
    intro b hb
    simp only [g, hN]
    have : n + 1 - (b + 1) = n - b := by omega
    rw [this]
    have : ((b+1).factorial : ℚ) ≠ 0 := by positivity
    have : ((n - b).factorial : ℚ) ≠ 0 := by positivity
    field_simp
  rw [Finset.sum_congr rfl e, Finset.sum_neg_distrib]
  have h0 : g 0 = (-1 : ℚ) ^ N / (N.factorial : ℚ) := by simp [g]
  linarith

def mk (n : ℕ) (x : Σ b : Fin (n+1), Composition (n - b)) : Composition (n+1) :=
  ⟨(x.1.val + 1) :: x.2.blocks, by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | h
    · omega
    · exact x.2.blocks_pos h, by
    have := x.2.blocks_sum
    have h2 := x.1.isLt
    simp [this]; omega⟩

lemma mk_bij (n : ℕ) : Function.Bijective (mk n) := by
  constructor
  · rintro ⟨b, c⟩ ⟨b', c'⟩ h
    have h1 := congrArg Composition.blocks h
    simp [mk] at h1
    obtain ⟨hb, hc⟩ := h1
    have hb' : b = b' := Fin.ext hb
    subst hb'
    have : c = c' := Composition.ext hc
    subst this; rfl
  · rintro ⟨bl, hp, hs⟩
    cases bl with
    | nil => exfalso; simp at hs
    | cons h t =>
      have hh : 0 < h := hp (List.mem_cons_self)
      have hs' : h + t.sum = n + 1 := by simpa using hs
      have hlt : h - 1 < n + 1 := by omega
      refine ⟨⟨⟨h - 1, hlt⟩, ⟨t, fun hi => hp (List.mem_cons_of_mem _ hi), by simp; omega⟩⟩, ?_⟩
      apply Composition.ext
      simp [mk]
      omega

lemma w_mk (n : ℕ) (x : Σ b : Fin (n+1), Composition (n - b)) :
    w (mk n x) = - (1 / ((x.1.val + 1).factorial : ℚ)) * w x.2 := by
  unfold w mk
  simp [Composition.length, pow_succ]
  field_simp

lemma A_eq : ∀ m : ℕ, ∑ c : Composition m, w c = (-1 : ℚ) ^ m / (m.factorial : ℚ)
  | 0 => by
    have : (Finset.univ : Finset (Composition 0)) = {Composition.ones 0} := by
      ext c
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      apply Composition.ext
      have := c.blocks_sum
      have : c.blocks = [] := by
        rcases h : c.blocks with _ | ⟨a, t⟩
        · rfl
        · have := c.blocks_pos (i := a) (by simp [h]); have hs := c.blocks_sum; rw [h] at hs; simp at hs; omega
      simp [this]
    rw [this]; simp [w]
  | n + 1 => by
    rw [← Fintype.sum_bijective (mk n) (mk_bij n) (fun x => w (mk n x)) w (fun x => rfl)]
    rw [Fintype.sum_sigma]
    have ih : ∀ b : Fin (n+1), ∑ c : Composition (n - b), w c
        = (-1 : ℚ) ^ (n - b) / ((n - b).factorial : ℚ) := fun b => A_eq (n - b)
    simp_rw [w_mk, ← Finset.mul_sum, ih]
    -- now: ∑ b : Fin (n+1), -(1/(b+1)!) * ((-1)^(n-b)/(n-b)!) = (-1)^(n+1)/(n+1)!
    rw [Fin.sum_univ_eq_sum_range (fun b => - (1 / ((b + 1).factorial : ℚ)) * ((-1 : ℚ) ^ (n - b) / ((n - b).factorial : ℚ))) (n+1)]
    exact fin_sum n
termination_by m => m

end HS2512

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_24346.main := by
  intro m _
  have h := HS2512.A_eq m
  have key : ∀ c : Composition m, (-1 : ℚ) ^ (m - c.length) / ((c.blocks.map Nat.factorial).prod : ℚ)
      = (-1) ^ m * HS2512.w c := by
    intro c
    have hl : c.length ≤ m := c.length_le
    unfold HS2512.w
    have : (-1 : ℚ) ^ (m - c.length) = (-1) ^ m * (-1) ^ c.length := by
      have h1 : (-1 : ℚ) ^ m = (-1) ^ (m - c.length) * (-1) ^ c.length := by
        rw [← pow_add]; congr 1; omega
      rw [h1, mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp
    rw [this]; ring
  simp_rw [key, ← Finset.mul_sum, h]
  have : ((-1 : ℚ) ^ m) * ((-1) ^ m) = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
  field_simp
  rw [sq]; exact this
