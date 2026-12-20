module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Poisson point processes and shot noise

A Poisson point process of intensity `λ` on the real line is a random measure `N` whose counts
`N(A)` on sets `A` of finite length `|A|` have the Poisson law of mean `λ |A|`, and are independent
on disjoint sets. The shot noise of a pulse `f` is `t ↦ ∑ₖ f(t + tₖ)` over the points `tₖ` of the
process, that is `t ↦ ∫ f(t + s) dN(s)`.

## Main definitions

* `InformationTheory.IsPoissonPointProcess`
* `InformationTheory.shotNoise`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace InformationTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `N` is a Poisson point process on `ℝ` of intensity `rate` under `P`: the counts `N ω A` are
measurable in `ω`; on a measurable set of finite length `|A|` the count has the Poisson law of
mean `rate * |A|`; counts on pairwise disjoint measurable sets are independent. -/
structure IsPoissonPointProcess (N : Ω → Measure ℝ) (rate : NNReal) (P : Measure Ω) : Prop where
  measurable_count : ∀ A, MeasurableSet A → Measurable fun ω ↦ N ω A
  hasLaw_count : ∀ A, MeasurableSet A → volume A ≠ ⊤ →
    HasLaw (fun ω ↦ N ω A)
      ((poissonMeasure (rate * (volume A).toNNReal)).map fun k : ℕ ↦ (k : ENNReal)) P
  iIndepFun_count : ∀ (k : ℕ) (A : Fin k → Set ℝ), (∀ i, MeasurableSet (A i)) →
    Pairwise (Function.onFun Disjoint A) → iIndepFun (fun i ω ↦ N ω (A i)) P

/-- The shot noise of the pulse `f` on the points of `N ω`: `t ↦ ∫ f(t + s) dN ω (s)`, which is
`∑ₖ f(t + tₖ)` when `N ω` is the counting measure of the points `tₖ`. -/
noncomputable def shotNoise (f : ℝ → ℝ) (N : Ω → Measure ℝ) (ω : Ω) (t : ℝ) : ℝ :=
  ∫ s, f (t + s) ∂(N ω)

end InformationTheory
