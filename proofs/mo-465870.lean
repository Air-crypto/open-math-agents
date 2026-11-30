import OMAStatements.S_mo_465870
import Mathlib

open Set Filter MeasureTheory
open scoped Matrix.Norms.Elementwise

namespace OMA.S_mo_465870

private noncomputable def rotation (t : ℝ) : Mat :=
  !![Real.cos t, -Real.sin t; Real.sin t, Real.cos t]

private noncomputable def stretch (t : ℝ) : Mat :=
  !![Real.exp t, 0; 0, Real.exp (-t)]

private def turn : Mat := !![0, -1; 1, 0]

private noncomputable def displacement (N t : ℝ) := 4 * Real.sin (2 * (N * t))
private noncomputable def velocity (N t : ℝ) := 8 * N * Real.cos (2 * (N * t))
private noncomputable def angular (N t : ℝ) := -N / Real.cosh (2 * displacement N t)
private noncomputable def shear (N t : ℝ) := N * Real.tanh (2 * displacement N t)

private noncomputable def first (N t : ℝ) :=
  velocity N t * Real.cos (2 * (N * t)) - shear N t * Real.sin (2 * (N * t))
private noncomputable def second (N t : ℝ) :=
  velocity N t * Real.sin (2 * (N * t)) + shear N t * Real.cos (2 * (N * t))

/-- The two rotations keep the stretch uniformly bounded at every frequency. -/
private noncomputable def path (N t : ℝ) : Mat :=
  rotation (N * t) * stretch (displacement N t) * rotation (∫ u in (0 : ℝ)..t, angular N u)

private theorem displacement_deriv (N t : ℝ) :
    HasDerivAt (displacement N) (velocity N t) t := by
  have h := ((((hasDerivAt_id t).const_mul N).const_mul 2).sin.const_mul 4)
  convert h using 1 <;> try rfl
  dsimp [velocity]
  ring

private theorem continuous_angular (N : ℝ) : Continuous (angular N) := by
  exact continuous_const.div
    (Real.continuous_cosh.comp (continuous_const.mul
      (continuous_iff_continuousAt.mpr fun t => (displacement_deriv N t).continuousAt)))
    (fun _ => (Real.cosh_pos _).ne')

private theorem continuous_tanh' : Continuous Real.tanh := by
  rw [show Real.tanh = fun t => Real.sinh t / Real.cosh t from funext Real.tanh_eq_sinh_div_cosh]
  exact Real.continuous_sinh.div Real.continuous_cosh (fun t => (Real.cosh_pos t).ne')

private theorem continuous_first (N : ℝ) : Continuous (first N) := by
  have h : Continuous (fun t => Real.tanh (2 * displacement N t)) := by
    exact continuous_tanh'.comp (continuous_const.mul
      (continuous_iff_continuousAt.mpr fun t => (displacement_deriv N t).continuousAt))
  unfold first velocity shear
  fun_prop

private theorem continuous_second (N : ℝ) : Continuous (second N) := by
  have h : Continuous (fun t => Real.tanh (2 * displacement N t)) := by
    exact continuous_tanh'.comp (continuous_const.mul
      (continuous_iff_continuousAt.mpr fun t => (displacement_deriv N t).continuousAt))
  unfold second velocity shear
  fun_prop

private theorem mul_deriv {A B : ℝ → Mat} {a b : Mat} {t : ℝ}
    (hA : ∀ i j, HasDerivAt (fun u => A u i j) (a i j) t)
    (hB : ∀ i j, HasDerivAt (fun u => B u i j) (b i j) t) (i j : Fin 2) :
    HasDerivAt (fun u => (A u * B u) i j) ((a * B t + A t * b) i j) t := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply]
  have h := ((hA i 0).mul (hB 0 j)).add ((hA i 1).mul (hB 1 j))
  convert h using 1 <;> first | rfl | ring

private theorem rotation_deriv {f : ℝ → ℝ} {d t : ℝ} (hf : HasDerivAt f d t)
    (i j : Fin 2) :
    HasDerivAt (fun u => rotation (f u) i j) ((d • (turn * rotation (f t)) : Mat) i j) t := by
  fin_cases i <;> fin_cases j
  · simpa [rotation, turn, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using hf.cos
  · simpa [rotation, turn, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using (show HasDerivAt (fun u => -Real.sin (f u)) (-(Real.cos (f t) * d)) t from hf.sin.neg)
  · simpa [rotation, turn, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using hf.sin
  · simpa [rotation, turn, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using hf.cos

private theorem stretch_deriv {f : ℝ → ℝ} {d t : ℝ} (hf : HasDerivAt f d t)
    (i j : Fin 2) :
    HasDerivAt (fun u => stretch (f u) i j)
      (((!![d, 0; 0, -d] : Mat) * stretch (f t)) i j) t := by
  fin_cases i <;> fin_cases j
  · simpa [stretch, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using hf.exp
  · simpa [stretch, Matrix.mul_apply, Fin.sum_univ_two] using (hasDerivAt_const t (0 : ℝ))
  · simpa [stretch, Matrix.mul_apply, Fin.sum_univ_two] using (hasDerivAt_const t (0 : ℝ))
  · simpa [stretch, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using hf.neg.exp

private theorem turn_commute (u : ℝ) : turn * rotation u = rotation u * turn := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turn, rotation, Matrix.mul_apply, Fin.sum_univ_two]

/-- The right rotation cancels the skew-symmetric part of the derivative. -/
private theorem angular_identity (N p : ℝ) :
    N • (turn * stretch p) + (-N / Real.cosh (2*p)) • (stretch p * turn) =
      (!![0, N * Real.tanh (2*p); N * Real.tanh (2*p), 0] : Mat) * stretch p := by
  have hc := (Real.cosh_pos (2*p)).ne'
  have he₁ : Real.exp (2*p) * Real.exp (-p) = Real.exp p := by
    rw [← Real.exp_add]
    congr 1
    ring
  have he₂ : Real.exp (-(2*p)) * Real.exp p = Real.exp (-p) := by
    rw [← Real.exp_add]
    congr 1
    ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [turn, stretch, Matrix.mul_apply, Fin.sum_univ_two, Real.tanh_eq_sinh_div_cosh]
  · change -(N * Real.exp (-p)) + -((-N / Real.cosh (2*p)) * Real.exp p) =
      (N * (Real.sinh (2*p) / Real.cosh (2*p))) * Real.exp (-p)
    have h : (Real.cosh (2*p) + Real.sinh (2*p)) * Real.exp (-p) = Real.exp p := by
      rw [Real.cosh_add_sinh, he₁]
    field_simp [hc]
    simp only [mul_comm p 2]
    linear_combination -N * h
  · have h : (Real.cosh (2*p) - Real.sinh (2*p)) * Real.exp p = Real.exp (-p) := by
      rw [Real.cosh_sub_sinh, he₂]
    field_simp [hc]
    linear_combination N * h

private theorem rotation_identity (u d k : ℝ) :
    (coefficient (fun _ => d * Real.cos (2*u) - k * Real.sin (2*u))
       (fun _ => d * Real.sin (2*u) + k * Real.cos (2*u)) 0) * rotation u =
      rotation u * (!![d, k; k, -d] : Mat) := by
  have h := Real.sin_sq_add_cos_sq u
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coefficient, rotation, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_two_mul',
      Real.sin_two_mul]
  all_goals
    first
    | linear_combination (d * Real.cos u - k * Real.sin u) * h
    | linear_combination (-d * Real.cos u + k * Real.sin u) * h
    | linear_combination (d * Real.sin u + k * Real.cos u) * h

private theorem path_deriv (N t : ℝ) (i j : Fin 2) :
    HasDerivAt (fun u => path N u i j)
      ((coefficient (first N) (second N) t * path N t) i j) t := by
  have hθ : HasDerivAt (fun u => N * u) N t := by
    simpa using (hasDerivAt_id t).const_mul N
  have hφ : HasDerivAt (fun v => ∫ u in (0 : ℝ)..v, angular N u) (angular N t) t :=
    intervalIntegral.integral_hasDerivAt_right ((continuous_angular N).intervalIntegrable _ _)
      (continuous_angular N).stronglyMeasurable.stronglyMeasurableAtFilter
      (continuous_angular N).continuousAt
  let R := rotation (N*t)
  let S := stretch (displacement N t)
  let T := rotation (∫ u in (0 : ℝ)..t, angular N u)
  let D : Mat := !![velocity N t, 0; 0, -velocity N t]
  let B : Mat := !![0, shear N t; shear N t, 0]
  have hderiv := mul_deriv (mul_deriv (rotation_deriv hθ) (stretch_deriv (displacement_deriv N t)))
    (rotation_deriv hφ) i j
  change HasDerivAt (fun u => path N u i j)
    (((N • (turn*R) * S + R * (D*S))*T + (R*S) * (angular N t • (turn*T))) i j) t at hderiv
  have hcomm : turn * R = R * turn := turn_commute _
  have hang : N • (turn*S) + angular N t • (S*turn) = B*S := angular_identity _ _
  have hrot : coefficient (first N) (second N) t * R = R * (D+B) := by
    have hh : D+B = (!![velocity N t, shear N t; shear N t, -velocity N t] : Mat) := by
      ext u v
      fin_cases u <;> fin_cases v <;> simp [D, B]
    rw [hh]
    exact rotation_identity _ _ _
  have heq :
      (N • (turn*R) * S + R*(D*S))*T + (R*S)*(angular N t • (turn*T)) =
        coefficient (first N) (second N) t * ((R*S)*T) := by
    rw [hcomm]
    calc
      _ = (R * (D*S + (N • (turn*S) + angular N t • (S*turn)))) * T := by
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, Matrix.mul_assoc]
        abel
      _ = _ := by
        rw [hang, ← add_mul, ← Matrix.mul_assoc R (D+B) S, ← hrot]
        simp only [Matrix.mul_assoc]
  rw [heq] at hderiv
  exact hderiv

private theorem path_is_solution (N : ℝ) : IsOrderedExponential (first N) (second N) (path N) := by
  constructor
  · apply Continuous.continuousOn
    exact continuous_matrix fun i j =>
      continuous_iff_continuousAt.mpr fun t => (path_deriv N t i j).continuousAt
  refine ⟨?_, fun t _ i j => (path_deriv N t i j).hasDerivWithinAt⟩
  have hrot : rotation 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [rotation, Matrix.one_apply]
  have hst : stretch 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [stretch, Matrix.one_apply]
  simp [path, displacement, hrot, hst]


/-- The main diagonal term integrates to a linear drift plus a bounded oscillation. -/
private theorem primitive_estimate {N t : ℝ} (hN : 0 ≤ N) (ht : 0 ≤ t) :
    2 * (3 * N * t - 1) ≤ primitive (first N) t ∧
      primitive (first N) t ≤ 2 * (5 * N * t + 1) := by
  let W : ℝ → ℝ := fun u => 4 * N * u + Real.sin (4 * (N * u))
  let w : ℝ → ℝ := fun u => velocity N u * Real.cos (2 * (N * u))
  let e : ℝ → ℝ := fun u => shear N u * Real.sin (2 * (N * u))
  have hw : Continuous w := by unfold w velocity; fun_prop
  have he : Continuous e := by
    have h : Continuous (fun t => Real.tanh (2 * displacement N t)) := by
      exact continuous_tanh'.comp (continuous_const.mul
        (continuous_iff_continuousAt.mpr fun t => (displacement_deriv N t).continuousAt))
    unfold e shear
    fun_prop
  have hW (u : ℝ) : HasDerivAt W (w u) u := by
    have hd := ((hasDerivAt_id u).const_mul (4*N)).add
      ((((hasDerivAt_id u).const_mul N).const_mul 4).sin)
    convert hd using 1 <;> try rfl
    dsimp [w, velocity]
    have hc : Real.cos (4 * (N*u)) = 2 * Real.cos (2 * (N*u)) ^ 2 - 1 := by
      rw [show 4 * (N*u) = 2 * (2 * (N*u)) by ring]
      exact Real.cos_two_mul _
    simp only [mul_one, hc]
    ring
  have hexact : (∫ u in (0 : ℝ)..t, w u) = W t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hW u) (hw.intervalIntegrable _ _)]
    simp [W]
  have habs (u : ℝ) : ‖e u‖ ≤ N := by
    rw [Real.norm_eq_abs, show e u = N * Real.tanh (2 * displacement N u) *
      Real.sin (2 * (N * u)) from rfl, abs_mul, abs_mul, abs_of_nonneg hN]
    exact (mul_le_of_le_one_right (mul_nonneg hN (abs_nonneg _))
      (Real.abs_sin_le_one _)).trans
      (mul_le_of_le_one_right hN (Real.abs_tanh_lt_one _).le)
  have herr : |∫ u in (0 : ℝ)..t, e u| ≤ N * t := by
    simpa [Real.norm_eq_abs, abs_of_nonneg ht] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
        (fun u _ => habs u))
  rw [primitive, show first N = fun u => w u - e u from rfl,
    intervalIntegral.integral_sub (hw.intervalIntegrable _ _) (he.intervalIntegrable _ _), hexact]
  dsimp [W]
  obtain ⟨hlo, hhi⟩ := abs_le.mp herr
  constructor <;> linarith [Real.neg_one_le_sin (4*(N*t)), Real.sin_le_one (4*(N*t))]

private theorem variance_eq {g : ℝ → ℝ} (hg : Continuous g) :
    unitVariance g = ∫ t in (0 : ℝ)..1, (g t - (∫ q in (0 : ℝ)..1, g q)) ^ 2 := by
  let m := ∫ q in (0 : ℝ)..1, g q
  have hcomb : ∀ t, (g t - m)^2 = (g t)^2 - (2*m) * g t + m^2 := by
    intro t
    ring
  change unitVariance g = ∫ t in (0 : ℝ)..1, (g t - m)^2
  simp_rw [hcomb]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
  · change _ = (∫ t in (0 : ℝ)..1, g t ^ 2) - (2*m)*m + (1-0) * m^2
    unfold unitVariance
    change (∫ t in (0 : ℝ)..1, g t ^ 2) - m^2 = _
    ring
  · exact (hg.pow 2).intervalIntegrable _ _
  · exact (continuous_const.mul hg).intervalIntegrable _ _
  · exact ((hg.pow 2).sub (continuous_const.mul hg)).intervalIntegrable _ _
  · exact continuous_const.intervalIntegrable _ _

/-- At least one of the first and last quarter intervals lies far from the mean. -/
private theorem variance_bound {N : ℝ} (hN : 2 ≤ N) :
    (N - 2)^2 / 4 ≤ secondCoefficient (first N) (second N) := by
  let g := primitive (first N)
  have hg : Continuous g :=
    continuous_const.mul (intervalIntegral.differentiable_integral_of_continuous
      (continuous_first N)).continuous
  have hsecond : Continuous (primitive (second N)) :=
    continuous_const.mul (intervalIntegral.differentiable_integral_of_continuous
      (continuous_second N)).continuous
  have hnonneg : 0 ≤ unitVariance (primitive (second N)) := by
    rw [variance_eq hsecond]
    exact intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  suffices h : (N - 2)^2 / 4 ≤ unitVariance g by
    exact h.trans (le_add_of_nonneg_right hnonneg)
  rw [variance_eq hg]
  let m := ∫ t in (0 : ℝ)..1, g t
  let v : ℝ → ℝ := fun t => (g t - m)^2
  have hv : Continuous v := (hg.sub continuous_const).pow 2
  have hvn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] v :=
    Eventually.of_forall fun _ => sq_nonneg _
  have hslice {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
      (hlen : b - a = 1/4) (h : ∀ t ∈ Icc a b, (N-2)^2 ≤ v t) :
      (N - 2)^2 / 4 ≤ ∫ t in (0 : ℝ)..1, v t := by
    have hle := intervalIntegral.integral_mono_on (μ := volume) hab
      (continuous_const.intervalIntegrable a b) (hv.intervalIntegrable _ _) h
    rw [intervalIntegral.integral_const, hlen, smul_eq_mul] at hle
    refine (le_of_eq ?_).trans (hle.trans (intervalIntegral.integral_mono_interval
      ha hab hb hvn (hv.intervalIntegrable _ _)))
    ring
  change _ ≤ ∫ t in (0 : ℝ)..1, v t
  by_cases hm : m ≤ 7*N/2
  · apply hslice (a := 3/4) (b := 1) (by norm_num) (by norm_num) le_rfl (by norm_num)
    intro t ht
    have ht0 : 0 ≤ t := (by norm_num : (0 : ℝ) ≤ 3/4).trans ht.1
    have h := (primitive_estimate (show 0 ≤ N by linarith) ht0).1
    have hmul := mul_le_mul_of_nonneg_left ht.1 (show 0 ≤ 3*N by linarith)
    have hgap : N-2 ≤ g t - m := by change _ ≤ primitive (first N) t - m; linarith
    exact pow_le_pow_left₀ (by linarith) hgap 2
  · apply hslice (a := 0) (b := 1/4) le_rfl (by norm_num) (by norm_num) (by norm_num)
    intro t ht
    have h := (primitive_estimate (show 0 ≤ N by linarith) ht.1).2
    have hmul := mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ 5*N by linarith)
    have hgap : N-2 ≤ m - g t := by change _ ≤ m - primitive (first N) t; linarith
    have hp := pow_le_pow_left₀ (by linarith : 0 ≤ N-2) hgap 2
    dsimp [v]
    nlinarith only [hp]


private theorem mul_entry_bound {A B : Mat} {x y : ℝ}
    (hA : ∀ i j, |A i j| ≤ x) (hB : ∀ i j, |B i j| ≤ y) (i j : Fin 2) :
    |(A*B) i j| ≤ 2 * x * y := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  have hy : 0 ≤ y := (abs_nonneg _).trans (hB 0 j)
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul]
  have h0 := mul_le_mul (hA i 0) (hB 0 j) (abs_nonneg _) ((abs_nonneg _).trans (hA i 0))
  have h1 := mul_le_mul (hA i 1) (hB 1 j) (abs_nonneg _) ((abs_nonneg _).trans (hA i 1))
  linarith

private theorem rotation_bound (u : ℝ) (i j : Fin 2) : |rotation u i j| ≤ 1 := by
  fin_cases i <;> fin_cases j <;>
    simp [rotation, Real.abs_cos_le_one, Real.abs_sin_le_one]

private theorem stretch_bound {p : ℝ} (hp : |p| ≤ 4) (i j : Fin 2) :
    |stretch p i j| ≤ Real.exp 4 := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hp
  fin_cases i <;> fin_cases j <;> simp [stretch, abs_of_pos (Real.exp_pos _)]
  · exact hhi
  · positivity
  · positivity
  · linarith

private theorem path_bound (N t : ℝ) (i j : Fin 2) : |path N t i j| ≤ 4 * Real.exp 4 := by
  have hp : |displacement N t| ≤ 4 := by
    rw [displacement, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact mul_le_of_le_one_right (by norm_num) (Real.abs_sin_le_one _)
  have h := mul_entry_bound
    (mul_entry_bound (rotation_bound (N*t)) (stretch_bound hp))
    (rotation_bound (∫ u in (0 : ℝ)..t, angular N u)) i j
  unfold path
  convert h using 1
  ring

private noncomputable def entryCap : ℝ := 2 * (4 * Real.exp 4) ^ 2

private theorem determinant_bound (N : ℝ) :
    determinantIntegral (path N) ≤ 2 * entryCap ^ 2 := by
  let M := ∫ t in (0 : ℝ)..1, path N t * (path N t).transpose
  have hcap : 0 ≤ entryCap := by unfold entryCap; positivity
  have hnorm : ‖M‖ ≤ entryCap := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (f := fun t => path N t * (path N t).transpose)
      (C := entryCap) (fun t _ => (Matrix.norm_le_iff hcap).mpr fun i j => by
        rw [Real.norm_eq_abs]
        have hT : ∀ i j, |(path N t).transpose i j| ≤ 4 * Real.exp 4 :=
          fun i j => path_bound N t j i
        simpa [entryCap, pow_two, ← mul_assoc] using mul_entry_bound (path_bound N t) hT i j)
    simpa [M] using h
  have hentry (i j : Fin 2) : |M i j| ≤ entryCap := by
    rw [← Real.norm_eq_abs]
    exact (Matrix.norm_entry_le_entrywise_sup_norm M).trans hnorm
  change M.det ≤ _
  rw [Matrix.det_fin_two]
  calc
    _ ≤ |M 0 0 * M 1 1 - M 0 1 * M 1 0| := le_abs_self _
    _ ≤ |M 0 0 * M 1 1| + |M 0 1 * M 1 0| := abs_sub _ _
    _ ≤ 2 * entryCap ^ 2 := by
      simp only [abs_mul]
      have h₁ := mul_le_mul (hentry 0 0) (hentry 1 1) (abs_nonneg _) hcap
      have h₂ := mul_le_mul (hentry 0 1) (hentry 1 0) (abs_nonneg _) hcap
      nlinarith only [h₁, h₂]

end OMA.S_mo_465870

/-- A rapidly rotating, bounded solution can have unbounded variance of its integrated coefficient. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_465870.main) := by
  open OMA.S_mo_465870 in
  intro h
  let B := 2 * entryCap ^ 2
  let N := 2 * (B + 1) + 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hN : 2 ≤ N := by dsimp [N]; linarith
  have hv := variance_bound hN
  have hd := determinant_bound N
  have hgot := h (first N) (second N) (continuous_first N).continuousOn
    (continuous_second N).continuousOn (path N) (path_is_solution N)
  have hg : B + 1 ≤ (N - 2) ^ 2 / 4 := by
    dsimp [N]
    nlinarith only [sq_nonneg B, hB]
  change determinantIntegral (path N) ≤ B at hd
  linarith
