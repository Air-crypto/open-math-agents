import OMAStatements.S_arxiv_1905_03369
import Mathlib

namespace HU12
open OMA.S_arxiv_1905_03369

def FF (f : ℝ → ℝ → ℝ) : ℝ × ℝ → ℝ := fun p => f p.1 p.2
abbrev Sm (f : ℝ → ℝ → ℝ) : Prop := ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (FF f)

lemma hasx {f : ℝ → ℝ → ℝ} (hf : Sm f) (x t : ℝ) :
    HasDerivAt (fun y => f y t) (fderiv ℝ (FF f) (x, t) (1, 0)) x := by
  have hd : DifferentiableAt ℝ (FF f) (x, t) := (hf.differentiable (by simp)) _
  have h2 : HasDerivAt (fun y : ℝ => (y, t)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  exact hd.hasFDerivAt.comp_hasDerivAt x h2

lemma hast {f : ℝ → ℝ → ℝ} (hf : Sm f) (x t : ℝ) :
    HasDerivAt (fun s => f x s) (fderiv ℝ (FF f) (x, t) (0, 1)) t := by
  have hd : DifferentiableAt ℝ (FF f) (x, t) := (hf.differentiable (by simp)) _
  have h2 : HasDerivAt (fun s : ℝ => (x, s)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact hd.hasFDerivAt.comp_hasDerivAt t h2

lemma dx_eq {f : ℝ → ℝ → ℝ} (hf : Sm f) : dx f = fun x t => fderiv ℝ (FF f) (x, t) (1, 0) := by
  funext x t; exact (hasx hf x t).deriv

lemma dt_eq {f : ℝ → ℝ → ℝ} (hf : Sm f) : dt f = fun x t => fderiv ℝ (FF f) (x, t) (0, 1) := by
  funext x t; exact (hast hf x t).deriv

lemma sm_dx {f : ℝ → ℝ → ℝ} (hf : Sm f) : Sm (dx f) := by
  rw [dx_eq hf]
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ (FF f)) := hf.fderiv_right (by simp)
  have h2 := h1.clm_apply (contDiff_const (c := ((1 : ℝ), (0 : ℝ))))
  exact h2

lemma sm_dt {f : ℝ → ℝ → ℝ} (hf : Sm f) : Sm (dt f) := by
  rw [dt_eq hf]
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ (FF f)) := hf.fderiv_right (by simp)
  have h2 := h1.clm_apply (contDiff_const (c := ((0 : ℝ), (1 : ℝ))))
  exact h2


lemma second {f : ℝ → ℝ → ℝ} (hf : Sm f) (x t : ℝ) (v w : ℝ × ℝ) :
    fderiv ℝ (fun p => fderiv ℝ (FF f) p v) (x, t) w = fderiv ℝ (fderiv ℝ (FF f)) (x, t) w v := by
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ (FF f)) := hf.fderiv_right (by simp)
  have hc : DifferentiableAt ℝ (fderiv ℝ (FF f)) (x, t) := (h1.differentiable (by simp)) _
  have := fderiv_clm_apply hc (differentiableAt_const v) (𝕜 := ℝ) (x := (x, t))
  rw [show (fun p => fderiv ℝ (FF f) p v) = fun p => (fderiv ℝ (FF f) p) ((fun _ : ℝ × ℝ => v) p) from rfl, this]
  simp

lemma comm {f : ℝ → ℝ → ℝ} (hf : Sm f) (x t : ℝ) : dt (dx f) x t = dx (dt f) x t := by
  have hs : IsSymmSndFDerivAt ℝ (FF f) (x, t) := (hf.contDiffAt).isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField]; exact (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
  have e1 : dt (dx f) x t = fderiv ℝ (fun p => fderiv ℝ (FF f) p (1, 0)) (x, t) (0, 1) := by
    rw [dt_eq (sm_dx hf), dx_eq hf]
    rfl
  have e2 : dx (dt f) x t = fderiv ℝ (fun p => fderiv ℝ (FF f) p (0, 1)) (x, t) (1, 0) := by
    rw [dx_eq (sm_dt hf), dt_eq hf]
    rfl
  rw [e1, e2, second hf, second hf]
  exact hs _ _


lemma hasx' {f : ℝ → ℝ → ℝ} (hf : Sm f) (x t : ℝ) : HasDerivAt (fun y => f y t) (dx f x t) x := by
  rw [dx_eq hf]; exact hasx hf x t

lemma hast' {f : ℝ → ℝ → ℝ} (hf : Sm f) (x t : ℝ) : HasDerivAt (fun s => f x s) (dt f x t) t := by
  rw [dt_eq hf]; exact hast hf x t

lemma dxxx_eq (f : ℝ → ℝ → ℝ) (x t : ℝ) : dxxx f x t = dx (dx (dx f)) x t := by
  simp [dxxx, dx, iteratedDeriv_succ]

lemma miura {q : ℝ → ℝ → ℝ} (hq : Sm q) (hM : IsMKdV q) :
    IsKdV (fun x t => q x t ^ 2 - dx q x t) := by
  have s1 := sm_dx hq
  have s2 := sm_dx s1
  have s3 := sm_dx s2
  intro x t
  have hM' : ∀ y s, dt q y s - 6 * q y s ^ 2 * dx q y s + dx (dx (dx q)) y s = 0 := by
    intro y s; rw [← dxxx_eq]; exact hM y s
  -- derivative in x of M
  have hMx : dt (dx q) x t - 12 * q x t * dx q x t ^ 2 - 6 * q x t ^ 2 * dx (dx q) x t
      + dx (dx (dx (dx q))) x t = 0 := by
    have h : HasDerivAt (fun y => dt q y t - 6 * q y t ^ 2 * dx q y t + dx (dx (dx q)) y t)
        (dx (dt q) x t - 6 * (2 * q x t * dx q x t * dx q x t + q x t ^ 2 * dx (dx q) x t)
          + dx (dx (dx (dx q))) x t) x := by
      have a1 := hasx' (sm_dt hq) x t
      have a2 := ((hasx' hq x t).pow 2).const_mul 6 |>.mul (hasx' s1 x t)
      have a3 := hasx' s3 x t
      have := (a1.sub a2).add a3
      refine HasDerivAt.congr_deriv this ?_
      simp only [Nat.cast_ofNat, Pi.pow_apply]
      ring
    have h0 : HasDerivAt (fun y => dt q y t - 6 * q y t ^ 2 * dx q y t + dx (dx (dx q)) y t) 0 x := by
      have : (fun y => dt q y t - 6 * q y t ^ 2 * dx q y t + dx (dx (dx q)) y t) = fun _ => 0 := by
        funext y; exact hM' y t
      rw [this]; exact hasDerivAt_const x 0
    have := h.unique h0
    rw [comm hq] at *
    linarith [comm hq x t]
  have s4 := sm_dx s3
  have dx_of : ∀ (g g' : ℝ → ℝ → ℝ), (∀ y s, HasDerivAt (fun z => g z s) (g' y s) y) → dx g = g' := by
    intro g g' h; funext y s; exact (h y s).deriv
  have U1 : dx (fun y s => q y s ^ 2 - dx q y s) =
      fun y s => 2 * q y s * dx q y s - dx (dx q) y s := by
    apply dx_of
    intro y s
    have := ((hasx' hq y s).pow 2).sub (hasx' s1 y s)
    refine HasDerivAt.congr_deriv this ?_
    simp only [Nat.cast_ofNat, Pi.pow_apply]; ring
  have U2 : dx (fun y s => 2 * q y s * dx q y s - dx (dx q) y s) =
      fun y s => 2 * dx q y s ^ 2 + 2 * q y s * dx (dx q) y s - dx (dx (dx q)) y s := by
    apply dx_of
    intro y s
    have := (((hasx' hq y s).const_mul 2).mul (hasx' s1 y s)).sub (hasx' s2 y s)
    refine HasDerivAt.congr_deriv this ?_
    ring
  have U3 : dx (fun y s => 2 * dx q y s ^ 2 + 2 * q y s * dx (dx q) y s - dx (dx (dx q)) y s) =
      fun y s => 6 * dx q y s * dx (dx q) y s + 2 * q y s * dx (dx (dx q)) y s
        - dx (dx (dx (dx q))) y s := by
    apply dx_of
    intro y s
    have := ((((hasx' s1 y s).pow 2).const_mul 2).add (((hasx' hq y s).const_mul 2).mul (hasx' s2 y s))).sub (hasx' s3 y s)
    refine HasDerivAt.congr_deriv this ?_
    simp only [Nat.cast_ofNat, Pi.pow_apply]; ring
  have hdt : dt (fun y s => q y s ^ 2 - dx q y s) x t = 2 * q x t * dt q x t - dt (dx q) x t := by
    have := ((hast' hq x t).pow 2).sub (hast' s1 x t)
    refine (HasDerivAt.congr_deriv this ?_).deriv
    simp only [Nat.cast_ofNat, Pi.pow_apply]; ring
  have hxxx : dxxx (fun y s => q y s ^ 2 - dx q y s) x t =
      6 * dx q x t * dx (dx q) x t + 2 * q x t * dx (dx (dx q)) x t - dx (dx (dx (dx q))) x t := by
    rw [dxxx_eq, U1, U2, U3]
  have hx1 : dx (fun y s => q y s ^ 2 - dx q y s) x t = 2 * q x t * dx q x t - dx (dx q) x t := by
    rw [U1]
  show dt (fun y s => q y s ^ 2 - dx q y s) x t - 6 * (q x t ^ 2 - dx q x t) *
      dx (fun y s => q y s ^ 2 - dx q y s) x t + dxxx (fun y s => q y s ^ 2 - dx q y s) x t = 0
  rw [hdt, hx1, hxxx]
  have hM0 := hM' x t
  linear_combination (2 * q x t) * hM0 - hMx

end HU12

open HU12 OMA.S_arxiv_1905_03369 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_03369.main := by
  intro q hq hM
  have hq' : Sm q := hq
  refine ⟨miura hq' hM, ?_⟩
  have dxneg : ∀ f : ℝ → ℝ → ℝ, dx (fun y s => - f y s) = fun y s => - dx f y s := by
    intro f; funext y s; simp [dx]
  have dtneg : ∀ f : ℝ → ℝ → ℝ, dt (fun y s => - f y s) = fun y s => - dt f y s := by
    intro f; funext y s; simp [dt]
  have hneg : Sm (fun y s => - q y s) := by
    show ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => - q p.1 p.2)
    exact hq.neg
  have hM2 : IsMKdV (fun y s => - q y s) := by
    intro x t
    have e3 : dxxx (fun y s => - q y s) x t = - dxxx q x t := by
      rw [dxxx_eq, dxxx_eq, dxneg, dxneg, dxneg]
    rw [e3, dtneg, dxneg]
    have := hM x t
    linarith
  have := miura hneg hM2
  intro x t
  have h := this x t
  rw [dxneg] at h
  have hh : (fun x t => (-q x t) ^ 2 - -dx q x t) = fun x t => q x t ^ 2 + dx q x t := by
    funext x t; ring
  simp only [hh] at h
  have e : (-q x t) ^ 2 - -dx q x t = q x t ^ 2 + dx q x t := by ring
  rw [e] at h
  exact h
