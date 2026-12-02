import OMAStatements.S_arxiv_2203_11037
import Mathlib

open OMA.S_arxiv_2203_11037 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_11037.main := by
  intro w Z hw hZ11 hoff hrec
  have hpos : ∀ s, ∀ n m, n + m = s → 1 ≤ m → m ≤ n → 0 < Z n m := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro n m hs h1 h2
      by_cases hnm : (n, m) = (1, 1)
      · simp only [Prod.mk.injEq] at hnm
        obtain ⟨rfl, rfl⟩ := hnm
        exact hZ11
      · have hr := hrec n m h1 h2 hnm
        have hnn : ∀ x y, x + y < s → 0 ≤ Z x y := by
          intro x y hxy
          by_cases hin : 1 ≤ y ∧ y ≤ x
          · exact (ih _ hxy x y rfl hin.1 hin.2).le
          · rw [hoff x y hin]
        have hA := hnn (n - 1) m (by omega)
        have hB := hnn n (m - 1) (by omega)
        rw [hr]
        apply mul_pos (hw n m)
        rcases Nat.lt_or_ge 1 m with hm | hm
        · have : 0 < Z n (m - 1) := ih (n + (m - 1)) (by omega) n (m - 1) rfl (by omega) (by omega)
          linarith
        · have hm1 : m = 1 := by omega
          subst hm1
          have hn2 : 2 ≤ n := by
            by_contra hn
            apply hnm
            have : n = 1 := by omega
            rw [this]
          have : 0 < Z (n - 1) 1 := ih ((n - 1) + 1) (by omega) (n - 1) 1 rfl le_rfl (by omega)
          linarith
  have hP : ∀ n m, 1 ≤ m → m ≤ n → 0 < Z n m := fun n m h1 h2 => hpos _ n m rfl h1 h2
  refine ⟨hP, ?_, ?_⟩
  · intro n m hm hmn
    have hr := hrec n m (by omega) (by omega) (by intro h; simp only [Prod.mk.injEq] at h; omega)
    have p1 := hP (n - 1) (m - 1) (by omega) (by omega)
    have p2 := hP (n - 1) m (by omega) (by omega)
    have p3 := hP n (m - 1) (by omega) (by omega)
    have p4 := hP n m (by omega) (by omega)
    unfold U V
    rw [hr]
    constructor
    · field_simp
    · field_simp
      ring
  · intro k
    have hZ1 : ∀ n, 2 ≤ n → Z n 1 = w n 1 * Z (n - 1) 1 := by
      intro n hn
      have := hrec n 1 le_rfl (by omega) (by intro h; simp only [Prod.mk.injEq] at h; omega)
      rw [this, hoff n 0 (by omega)]; ring
    have hZ1p : ∀ n, 2 ≤ n → Z n 1 = Z 2 1 * ∏ i ∈ Finset.Icc 3 n, w i 1 := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        rw [hZ1 (n + 1) (by omega), show n + 1 - 1 = n by omega, ih,
          Finset.prod_Icc_succ_top (by omega)]
        ring
    have hZ22 : Z 2 2 = w 2 2 * Z 2 1 := by
      have := hrec 2 2 (by norm_num) le_rfl (by simp)
      rw [this, hoff 1 2 (by omega)]; norm_num
    have hZ2 : ∀ n, 3 ≤ n → Z n 2 = w n 2 * (Z (n - 1) 2 + Z n 1) := by
      intro n hn
      have := hrec n 2 (by norm_num) (by omega) (by intro h; simp only [Prod.mk.injEq] at h; omega)
      simpa using this
    have h21 : 0 < Z 2 1 := hP 2 1 le_rfl (by norm_num)
    have h22 : 0 < Z 2 2 := hP 2 2 (by norm_num) le_rfl
    induction k with
    | zero =>
      simp only [add_zero, div_self h22.ne']
      simp
      exact (inv_mul_cancel₀ (hw 2 2).ne').symm
    | succ k ih =>
      rw [show 2 + (k + 1) = (2 + k) + 1 by ring]
      rw [hZ2 (2 + k + 1) (by omega), show 2 + k + 1 - 1 = 2 + k by omega, hZ1p (2 + k + 1) (by omega)]
      have e1 : (w (2 + k + 1) 2 * (Z (2 + k) 2 + Z 2 1 * ∏ i ∈ Finset.Icc 3 (2 + k + 1), w i 1)) / Z 2 2
          = w (2 + k + 1) 2 * (Z (2 + k) 2 / Z 2 2 + (∏ i ∈ Finset.Icc 3 (2 + k + 1), w i 1) / w 2 2) := by
        rw [hZ22]
        have := (hw 2 2).ne'
        have := h21.ne'
        field_simp
      rw [e1, ih]
      rw [show k + 1 + 2 = (k + 2) + 1 by ring]
      have e2 : ∀ l ∈ Finset.Icc 2 (k + 2), (∏ i ∈ Finset.Icc 3 l, w i 1) * ∏ j ∈ Finset.Icc l (k + 2 + 1), w j 2
          = w (2 + k + 1) 2 * ((∏ i ∈ Finset.Icc 3 l, w i 1) * ∏ j ∈ Finset.Icc l (k + 2), w j 2) := by
        intro l hl
        rw [Finset.mem_Icc] at hl
        rw [Finset.prod_Icc_succ_top (by omega), show k + 2 + 1 = 2 + k + 1 by ring]
        ring
      have e3 : ∏ j ∈ Finset.Icc (k + 2 + 1) (k + 2 + 1), w j 2 = w (2 + k + 1) 2 := by
        simp [show k + 2 + 1 = 2 + k + 1 by ring]
      have hs : ∑ l ∈ Finset.Icc 2 (k + 2 + 1), (∏ i ∈ Finset.Icc 3 l, w i 1) * ∏ j ∈ Finset.Icc l (k + 2 + 1), w j 2
          = w (2 + k + 1) 2 * (∑ l ∈ Finset.Icc 2 (k + 2), (∏ i ∈ Finset.Icc 3 l, w i 1) * ∏ j ∈ Finset.Icc l (k + 2), w j 2)
            + w (2 + k + 1) 2 * ∏ i ∈ Finset.Icc 3 (2 + k + 1), w i 1 := by
        rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_congr rfl e2, ← Finset.mul_sum, e3,
          show k + 2 + 1 = 2 + k + 1 by ring]
        ring
      rw [hs]
      ring
