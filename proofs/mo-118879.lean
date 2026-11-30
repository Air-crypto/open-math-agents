import OMAStatements.S_mo_118879
import Mathlib

open Set Filter
open scoped Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_118879.main) := by
  intro h
  obtain ⟨u, hu, -⟩ := h ℝ (Ioo (-3) 3) isOpen_Ioo
    (isCompact_Icc.isBounded.subset Ioo_subset_Icc_self) (isConnected_Ioo (by norm_num))
    (fun _ s => Real.exp s) (fun _ _ s => (Real.exp_pos s).le)
    (fun _ _ => Real.exp_strictMono)
  obtain ⟨hcont, hb, htest⟩ := hu
  rw [closure_Ioo (by norm_num : (-3 : ℝ) ≠ 3)] at hcont
  have hb' : u (-3) = 0 ∧ u 3 = 0 := by
    rw [frontier_Ioo (by norm_num : (-3 : ℝ) < 3)] at hb
    exact ⟨hb _ (by simp), hb _ (by simp)⟩
  let F (z : ℝ) := Real.exp (-u z) - z ^ 2 / 6
  have hF : ContinuousOn F (Icc (-3) 3) :=
    (Real.continuous_exp.comp_continuousOn hcont.neg).sub
      ((continuous_id.pow 2).div_const 6).continuousOn
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (-3 : ℝ) 3).Nonempty from ⟨0, by norm_num⟩) hF
  have hx0 : 0 < F x := by
    have hp := Real.exp_pos (-u 0)
    exact lt_of_lt_of_le (show 0 < F 0 by simpa [F] using hp)
      (hmax (show (0 : ℝ) ∈ Icc (-3) 3 by norm_num))
  have hx' : x ∈ Ioo (-3 : ℝ) 3 := by
    refine ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩
    · intro he
      subst x
      norm_num [F, hb'.1] at hx0
    · intro he
      subst x
      norm_num [F, hb'.2] at hx0
  let w : ℝ := Real.exp (-u x)
  have hw : 0 < w := Real.exp_pos _
  let p (y : ℝ) := w + (y ^ 2 - x ^ 2) / 6
  let φ (y : ℝ) := -Real.log (p y)
  have hpx : p x = w := by simp [p]
  have hpcont : Continuous p := continuous_const.add
    (((continuous_id.pow 2).sub continuous_const).div_const _)
  have hd_p : HasDerivAt p (x / 3) x := by
    convert (hasDerivAt_const x w).add
      ((((hasDerivAt_id x).pow 2).sub_const (x ^ 2)).div_const 6) using 1
    all_goals first | rfl | (simp [id]; ring)
  have hφ : ContDiffAt ℝ 1 φ x := by
    have hp' : ContDiffAt ℝ 1 p x := by unfold p; fun_prop
    have hl := (Real.contDiffAt_log (n := 1)).mpr
      (show p x ≠ 0 by rw [hpx]; exact hw.ne')
    exact (hl.comp x hp').neg
  have hφx : φ x = u x := by simp [φ, hpx, w]
  have hlocal : IsLocalMin (fun y => u y - φ y) x := by
    have hi : Icc (-3 : ℝ) 3 ∈ 𝓝 x :=
      mem_of_superset (Ioo_mem_nhds hx'.1 hx'.2) Ioo_subset_Icc_self
    have hp_pos : ∀ᶠ y in 𝓝 x, 0 < p y :=
      hpcont.continuousAt.eventually (Ioi_mem_nhds (show 0 < p x by rw [hpx]; exact hw))
    filter_upwards [hi, hp_pos] with y hy hypos
    have hineq : Real.exp (-u y) ≤ p y := by
      have hh := hmax hy
      change Real.exp (-u y) - y ^ 2 / 6 ≤ w - x ^ 2 / 6 at hh
      dsimp [p]
      linarith
    have hlog := Real.strictMonoOn_log.monotoneOn (Real.exp_pos (-u y)) hypos hineq
    rw [Real.log_exp] at hlog
    change u x - φ x ≤ u y - φ y
    rw [hφx]
    dsimp [φ]
    linarith
  have hder : HasDerivAt φ (-(w⁻¹ * (x / 3))) x := by
    have hh := ((Real.hasDerivAt_log (show p x ≠ 0 by rw [hpx]; exact hw.ne')).comp x hd_p).neg
    rw [hpx] at hh
    exact hh
  have hs := (htest x hx' φ hφ).2 hlocal
  change Real.exp (u x) ≤ ‖fderiv ℝ φ x‖ at hs
  rw [hder.hasFDerivAt.fderiv, ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs,
    abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hw), abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at hs
  have hw_inv : w⁻¹ = Real.exp (u x) := by simp [w, Real.exp_neg]
  rw [← hw_inv] at hs
  have hx_abs : |x| < 3 := abs_lt.mpr hx'
  have hh : w⁻¹ * (|x| / 3) < w⁻¹ * 1 :=
    mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr hw)
  rw [mul_one] at hh
  exact (not_lt_of_ge hs) hh
