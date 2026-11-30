import Mathlib

/-!
# Can the trace be computed in any Schauder basis?

Source: https://mathoverflow.net/questions/476235
Credit: @Air-crypto

Let `H` be a separable complex Hilbert space, `T` a trace-class operator and `(f n)` a Schauder
basis of `H` with coordinate functionals `π n`. The question asks whether
`tr T = ∑ n, π n (T (f n))` (the finite-dimensional trace formula in an arbitrary basis), and then
whether the sum is independent of the order.

Conventions chosen here.
* Trace class is defined by a nuclear representation `T v = ∑ₖ ⟨v, yₖ⟩ xₖ` with
  `∑ₖ ‖xₖ‖ ‖yₖ‖ < ∞`; on a Hilbert space this is the usual class of trace-class operators.
* `tr T` is the usual `∑ᵢ ⟨T eᵢ, eᵢ⟩` over a Hilbert (orthonormal) basis `b` of `H`; the statement
  quantifies over every such `b`. In Mathlib's convention `⟨T e, e⟩` is `inner ℂ e (T e)`.
* A Schauder basis is given as `f : ℕ → H` together with continuous functionals `π n` with
  `π n (f m) = δ_{nm}` and `x = ∑ₙ π n x • f n` (limit of partial sums) for every `x`.
  Coordinate functionals of a Schauder basis are automatically continuous, so this is the usual
  notion.
* The series `∑ₙ π n (T (f n))` is understood as the limit of its partial sums in the given order.
* "Is the sum always independent of order?" asks whether every rearrangement of the series, for every
  Schauder basis and every trace-class operator, converges to the trace.
* The first question has a positive answer and the second a negative one (conditional bases), so the
  statement is: the formula always holds, and it is not true that the sum is always independent of
  the order. The remaining question (what if one restricts to unconditional bases) is asked only in
  case the formula fails in general, which it does not.
-/

namespace OMA.S_mo_476235

open Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `T` is trace class: it has a nuclear representation `T v = ∑ₖ ⟨v, yₖ⟩ xₖ` with
`∑ₖ ‖xₖ‖‖yₖ‖ < ∞` (here `⟨v, y⟩ = inner ℂ y v`, linear in `v`). -/
def IsTraceClass (T : H →L[ℂ] H) : Prop :=
  ∃ x y : ℕ → H, Summable (fun k => ‖x k‖ * ‖y k‖) ∧
    ∀ v, T v = ∑' k, inner ℂ (y k) v • x k

/-- `(f n)` with coordinate functionals `(π n)` is a Schauder basis of `H`. -/
def IsSchauderBasis (f : ℕ → H) (π : ℕ → H →L[ℂ] ℂ) : Prop :=
  (∀ n m, π n (f m) = if n = m then 1 else 0) ∧
    ∀ v, Tendsto (fun N => ∑ n ∈ Finset.range N, π n v • f n) atTop (𝓝 v)

/-- The trace formula in the given order, for all trace-class operators and Schauder bases. -/
def TraceFormula : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (T : H →L[ℂ] H), IsTraceClass T →
    ∀ (f : ℕ → H) (π : ℕ → H →L[ℂ] ℂ), IsSchauderBasis f π →
    ∀ (ι : Type) (b : HilbertBasis ι ℂ H),
      Tendsto (fun N => ∑ n ∈ Finset.range N, π n (T (f n))) atTop
        (𝓝 (∑' i, inner ℂ (b i) (T (b i))))

/-- Every rearrangement of the series converges to the trace as well. -/
def OrderIndependent : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (T : H →L[ℂ] H), IsTraceClass T →
    ∀ (f : ℕ → H) (π : ℕ → H →L[ℂ] ℂ), IsSchauderBasis f π →
    ∀ (ι : Type) (b : HilbertBasis ι ℂ H) (σ : ℕ ≃ ℕ),
      Tendsto (fun N => ∑ n ∈ Finset.range N, π (σ n) (T (f (σ n)))) atTop
        (𝓝 (∑' i, inner ℂ (b i) (T (b i))))

theorem main : TraceFormula ∧ ¬ OrderIndependent := by
  sorry

end OMA.S_mo_476235
