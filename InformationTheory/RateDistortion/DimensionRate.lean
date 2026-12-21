module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

/-! # The dimension rate of an ensemble

For an ensemble of functions (a measure `μ` on a space of functions) and distances `d T` measuring
the discrepancy of two functions over the time `T` (the root mean square discrepancy, for example),
`N(ε, δ, T)` is the least number of functions such that all the functions of the ensemble apart
from a set of measure `δ` are within the distance `ε` of one of them (`coveringNumber`). The
dimension rate is the triple limit
`λ = lim_{δ → 0} lim_{ε → 0} lim_{T → ∞} log N(ε, δ, T) / (T log (1/ε))`, the number of dimensions
per unit of time needed to specify a member of the ensemble: a measure-type version of the
dimension of a set in topology.

## Main definitions

* `InformationTheory.coveringNumber`
* `InformationTheory.HasDimensionRate`
-/

@[expose] public section

open MeasureTheory Real Filter Topology

namespace InformationTheory

variable {X : Type*} [MeasurableSpace X]

/-- The least number of points such that all points apart from a set of `μ`-measure at most `δ`
are within the distance `ε` of one of them, `⊤` when no finite set of points has this property. -/
noncomputable def coveringNumber (μ : Measure X) (d : X → X → ℝ) (ε δ : ℝ) : ℕ∞ :=
  ⨅ (s : Finset X) (_ : μ (⋃ x ∈ s, {y | d x y ≤ ε})ᶜ ≤ ENNReal.ofReal δ), (s.card : ℕ∞)

/-- The ensemble `μ` has the dimension rate `dim` for the distances `d T` over the times `T`:
`dim = lim_{δ → 0} lim_{ε → 0} lim_{T → ∞} log N(ε, δ, T) / (T log (1/ε))`, each limit existing
(the inner ones for all small enough `δ > 0` and `ε > 0`), with `N(ε, δ, T)` finite for large
`T`. -/
def HasDimensionRate (μ : Measure X) (d : ℝ → X → X → ℝ) (dim : ℝ) : Prop :=
  ∃ (g : ℝ → ℝ → ℝ) (h : ℝ → ℝ),
    (∀ᶠ δ in 𝓝[>] 0, ∀ᶠ ε in 𝓝[>] 0,
      (∀ᶠ T in atTop, coveringNumber μ (d T) ε δ ≠ ⊤) ∧
      Tendsto (fun T : ℝ ↦ log ((coveringNumber μ (d T) ε δ).toNat) / (T * log (1 / ε))) atTop
        (𝓝 (g δ ε))) ∧
    (∀ᶠ δ in 𝓝[>] 0, Tendsto (g δ) (𝓝[>] 0) (𝓝 (h δ))) ∧
    Tendsto h (𝓝[>] 0) (𝓝 dim)

end InformationTheory
