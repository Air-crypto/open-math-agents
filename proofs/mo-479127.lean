import OMAStatements.S_mo_479127
import Mathlib

namespace CommutatorRank

open OMA.S_mo_479127
open Matrix

private def a (g : G) : K := g.left.toAdd.1
private def b (g : G) : K := g.left.toAdd.2
private def s (g : G) : K := g.right.1
private def q (g : G) : K := s g * g.right.2.toAdd
private def d (g : G) : K := s g - 1

private lemma a_mul (g h : G) : a (g * h) = a g + s g * a h := rfl

private lemma b_mul (g h : G) : b (g * h) = b g + s g * b h + q g * a h := by
  change b g + s g * (b h + g.right.2.toAdd * a h) = _
  unfold q
  ring

private lemma s_one_of_right_one {g : G} (h : g.right = 1) : s g = 1 := by
  simp [s, h]

private lemma q_zero_of_right_one {g : G} (h : g.right = 1) : q g = 0 := by
  change s g * g.right.2.toAdd = 0
  rw [h]
  change s g * 0 = 0
  exact mul_zero _

private lemma s_ne_zero (g : G) : s g ≠ 0 := Units.ne_zero _

private lemma comm_right (g h : G) : (comm g h).right = 1 := by
  unfold OMA.S_mo_479127.comm
  simp [mul_assoc]

private lemma comm_mul_swap (g h : G) : comm g h * (h * g) = g * h := by
  unfold OMA.S_mo_479127.comm
  simp [mul_assoc]

private lemma a_comm (g h : G) : a (comm g h) = d g * a h - a g * d h := by
  have e := congrArg a (comm_mul_swap g h)
  simp only [a_mul, s_one_of_right_one (comm_right g h), one_mul] at e
  unfold d
  linear_combination e

private lemma b_comm (g h : G) :
    b (comm g h) = d g * b h - b g * d h + q g * a h - a g * q h := by
  have e := congrArg b (comm_mul_swap g h)
  simp only [b_mul, s_one_of_right_one (comm_right g h),
    q_zero_of_right_one (comm_right g h), one_mul, zero_mul, add_zero] at e
  unfold d
  linear_combination e

private lemma inv_translation (z : G) (hz : z.right = 1) : (z⁻¹).left = z.left⁻¹ := by
  simp [hz]

private lemma conj_translation (h z : G) (hz : z.right = 1) :
    (h⁻¹ * z * h).left = action h.right⁻¹ z.left := by
  simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
    SemidirectProduct.inv_left, SemidirectProduct.inv_right, hz, mul_one, ← map_mul]
  congr 1
  simp [mul_comm]

private lemma det_outer (u v w z : Fin 3 → K) :
    (Matrix.of fun (i j : Fin 3) => u i * v j - w i * z j).det = 0 := by
  simp only [Matrix.det_fin_three, Matrix.of_apply]
  ring

private lemma det_comm_b {L R : Fin 3 → G}
    (hcross : ∀ i j, d (L i) * a (R j) = a (L i) * d (R j)) :
    (Matrix.of fun i j => b (comm (L i) (R j))).det = 0 := by
  have reduce (u v w z : Fin 3 → K)
      (hr : ∀ i j, b (comm (L i) (R j)) = u i * v j - w i * z j) :
      (Matrix.of fun i j => b (comm (L i) (R j))).det = 0 := by
    have hM : (Matrix.of fun i j => b (comm (L i) (R j))) =
        (Matrix.of fun i j => u i * v j - w i * z j) := Matrix.ext hr
    rw [hM, det_outer]
  by_cases hl : ∃ i, d (L i) ≠ 0
  · obtain ⟨i₀, hi⟩ := hl
    by_cases hr : ∃ j, d (R j) ≠ 0
    · obtain ⟨j₀, hj⟩ := hr
      let c := a (L i₀) / d (L i₀)
      have hR j : a (R j) = c * d (R j) := by
        dsimp [c]
        rw [div_mul_eq_mul_div, eq_div_iff hi]
        rw [mul_comm (a (R j))]
        exact hcross i₀ j
      have hL i : a (L i) = c * d (L i) := by
        have e := hcross i j₀
        rw [hR j₀] at e
        apply mul_right_cancel₀ hj
        linear_combination -e
      apply reduce (fun i => d (L i)) (fun j => b (R j) - c * q (R j))
        (fun i => b (L i) - c * q (L i)) (fun j => d (R j))
      intro i j
      rw [b_comm, hL, hR]
      ring
    · push Not at hr
      have ha j : a (R j) = 0 := by
        have e := hcross i₀ j
        rw [hr j, mul_zero] at e
        exact (mul_eq_zero.mp e).resolve_left hi
      apply reduce (fun i => d (L i)) (fun j => b (R j))
        (fun i => a (L i)) (fun j => q (R j))
      intro i j
      simp [b_comm, hr, ha]
  · push Not at hl
    by_cases hr : ∃ j, d (R j) ≠ 0
    · obtain ⟨j₀, hj⟩ := hr
      have ha i : a (L i) = 0 := by
        have e := hcross i j₀
        rw [hl i, zero_mul] at e
        exact (mul_eq_zero.mp e.symm).resolve_right hj
      apply reduce (fun i => q (L i)) (fun j => a (R j))
        (fun i => b (L i)) (fun j => d (R j))
      intro i j
      rw [b_comm, hl, ha]
      ring
    · push Not at hr
      apply reduce (fun i => q (L i)) (fun j => a (R j))
        (fun i => a (L i)) (fun j => q (R j))
      intro i j
      simp [b_comm, hl, hr]

private lemma det_triangle (M : Matrix (Fin 3) (Fin 3) K)
    (h01 : M 0 1 = 0) (h02 : M 0 2 = 0) (h12 : M 1 2 = 0) :
    M.det = M 0 0 * M 1 1 * M 2 2 := by
  rw [Matrix.det_fin_three, h01, h02, h12]
  ring

theorem impossible (r11 t11 r12 t12 r21 t21 r22 t22 z : G) (hz : z ≠ 1)
    (h : Relations r11 t11 r12 t12 r21 t21 r22 t22 z) : False := by
  obtain ⟨_, hR2, hR3, hR4, _, _, hR7, hR8, hR9, _, _, hT2, hT3, hT4, _⟩ := h
  have hzR : z.right = 1 := by
    have e := congrArg SemidirectProduct.right hR4
    rw [comm_right, SemidirectProduct.inv_right] at e
    exact inv_eq_one.mp e.symm
  let L : Fin 3 → G := ![r11, t11, r12]
  let R : Fin 3 → G := ![t21, r21, t22]
  let M (f : G → K) := Matrix.of fun i j => f (comm (L i) (R j))
  have diag (f : G → K) (hf : f 1 = 0) :
      (M f).det = f z⁻¹ * f (t21⁻¹ * z * t21) * f z⁻¹ := by
    have e01 : M f 0 1 = 0 := by simpa [M, L, R, hR2] using hf
    have e02 : M f 0 2 = 0 := by simpa [M, L, R, hR3] using hf
    have e12 : M f 1 2 = 0 := by simpa [M, L, R, hT3] using hf
    rw [det_triangle _ e01 e02 e12]
    simp [M, L, R, hR4, hT2, hR8]
  have da : (M a).det = 0 := by
    have e : M a = Matrix.of fun i j => d (L i) * a (R j) - a (L i) * d (R j) :=
      Matrix.ext fun i j => a_comm (L i) (R j)
    rw [e, det_outer]
  have az_inv : a z⁻¹ = -a z := by
    unfold a
    rw [inv_translation z hzR]
    rfl
  have bz_inv : b z⁻¹ = -b z := by
    unfold b
    rw [inv_translation z hzR]
    rfl
  have az_conj (g : G) : a (g⁻¹ * z * g) = s g⁻¹ * a z := by
    unfold a s
    rw [conj_translation g z hzR]
    rfl
  have ha : a z = 0 := by
    rw [diag a rfl, az_inv, az_conj t21] at da
    by_contra ha
    exact (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha) (mul_ne_zero (s_ne_zero _) ha))
      (neg_ne_zero.mpr ha)) da
  have bz_conj : b (t21⁻¹ * z * t21) = s t21⁻¹ * b z := by
    unfold b s
    rw [conj_translation t21 z hzR]
    change s t21⁻¹ * (b z + (t21⁻¹).right.2.toAdd * a z) = s t21⁻¹ * b z
    rw [ha, mul_zero, add_zero]
  have hcomm_left (g : G) : a (comm z⁻¹ g) = 0 := by
    have hright : (z⁻¹).right = 1 := by simp [hzR]
    simp [a_comm, d, s_one_of_right_one hright, az_inv, ha]
  have hcomm_right (g : G) : a (comm g z) = 0 := by
    simp [a_comm, d, s_one_of_right_one hzR, ha]
  have h7 : a (z⁻¹ * r21 * r22⁻¹ * z * r22 * r21⁻¹) = 0 := by
    have hw : z⁻¹ * r21 * r22⁻¹ * z * r22 * r21⁻¹ =
        z⁻¹ * ((r22 * r21⁻¹)⁻¹ * z * (r22 * r21⁻¹)) := by
      simp [mul_assoc]
    rw [hw, a_mul, az_inv, az_conj, ha]
    simp
  have a_one : a 1 = 0 := rfl
  have hcrossA (i j : Fin 3) : a (comm (L i) (R j)) = 0 := by
    fin_cases i <;> fin_cases j
    · change a (comm r11 t21) = 0
      rw [hR4, az_inv, ha, neg_zero]
    · change a (comm r11 r21) = 0
      rw [hR2, a_one]
    · change a (comm r11 t22) = 0
      rw [hR3, a_one]
    · change a (comm t11 t21) = 0
      rw [hT4, hcomm_right]
    · change a (comm t11 r21) = 0
      rw [hT2, az_conj, ha, mul_zero]
    · change a (comm t11 t22) = 0
      rw [hT3, a_one]
    · change a (comm r12 t21) = 0
      rw [hR9, hcomm_left]
    · change a (comm r12 r21) = 0
      rw [hR7, h7]
    · change a (comm r12 t22) = 0
      rw [hR8, az_inv, ha, neg_zero]
  have hcross (i j : Fin 3) : d (L i) * a (R j) = a (L i) * d (R j) := by
    apply sub_eq_zero.mp
    rw [← a_comm]
    exact hcrossA i j
  have db : (M b).det = 0 := det_comm_b hcross
  have hb : b z = 0 := by
    rw [diag b rfl, bz_inv, bz_conj] at db
    by_contra hb
    exact (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hb) (mul_ne_zero (s_ne_zero _) hb))
      (neg_ne_zero.mpr hb)) db
  exact hz (SemidirectProduct.ext (Prod.ext ha hb) hzR)

end CommutatorRank

open OMA.S_mo_479127 in
theorem OMA.solution : type_of% @OMA.S_mo_479127.main := by
  intro r11 t11 r12 t12 r21 t21 r22 t22 z _ _ _ _ _ _ _ _ hz h
  exact CommutatorRank.impossible r11 t11 r12 t12 r21 t21 r22 t22 z hz h
