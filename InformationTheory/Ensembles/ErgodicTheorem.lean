module

public import InformationTheory.Ensembles.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Dynamics.Ergodic.Ergodic

/-! # The ergodic theorem

The pointwise ergodic theorem of Birkhoff (1931), in its continuous-time form for measurable
flows (Khinchin 1933): for an ergodic measure-preserving flow `S` and an integrable function `φ`,
the time average `T⁻¹ ∫₀ᵀ φ (S t x) dt` tends to the space average `∫ φ dμ` for almost every
`x`. The discrete-time form, for one ergodic measure-preserving map, is the same with
`n⁻¹ ∑_{k < n} φ (f^[k] x)`.

For an ergodic ensemble of continuous functions of time, the average of a statistic over the
ensemble equals, with probability `1`, its average over the time shifts of one function.

## Main statements

* `InformationTheory.tendsto_flowAverage_of_isErgodicUnder`: the ergodic theorem for flows.
* `InformationTheory.tendsto_birkhoffAverage_of_ergodic`: the ergodic theorem for one map.
* `InformationTheory.tendsto_timeAverage_of_isErgodicUnder_continuousTimeShift`: ensemble average
  equals time average for ergodic ensembles of continuous functions.
* `InformationTheory.measurable_uncurry_continuousTimeShift`: the shifts of continuous functions
  form a jointly measurable flow.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace InformationTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- **The ergodic theorem for flows** (Birkhoff 1931; Khinchin 1933). For a jointly measurable
flow `S` (`S 0 = id`, `S (s + t) = S s ∘ S t`) under which `μ` is ergodic, and an integrable
`φ`, the time average of `φ` along almost every orbit tends to `∫ φ dμ`. -/
theorem tendsto_flowAverage_of_isErgodicUnder {S : ℝ → X → X}
    (hS : Measurable (Function.uncurry S)) (hS₀ : ∀ x, S 0 x = x)
    (hS_add : ∀ s t x, S (s + t) x = S s (S t x)) (hμ : IsErgodicUnder S μ) {φ : X → ℝ}
    (hφ : Integrable φ μ) :
    ∀ᵐ x ∂μ, Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, φ (S t x)) atTop
      (𝓝 (∫ x, φ x ∂μ)) := by
  sorry

/-- **The ergodic theorem for one map** (Birkhoff 1931). For an ergodic measure-preserving map
`f` and an integrable `φ`, `n⁻¹ ∑_{k < n} φ (f^[k] x)` tends to `∫ φ dμ` for almost every `x`. -/
theorem tendsto_birkhoffAverage_of_ergodic {f : X → X} (hf : Ergodic f μ) {φ : X → ℝ}
    (hφ : Integrable φ μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, φ (f^[k] x)) atTop
      (𝓝 (∫ x, φ x ∂μ)) := by
  sorry

/-- The shifts of continuous functions of time form a jointly measurable flow. -/
theorem measurable_uncurry_continuousTimeShift :
    Measurable (Function.uncurry continuousTimeShift) := by
  sorry

theorem continuousTimeShift_zero (f : C(ℝ, ℝ)) : continuousTimeShift 0 f = f := by
  ext t
  simp [continuousTimeShift]

theorem continuousTimeShift_add (s t : ℝ) (f : C(ℝ, ℝ)) :
    continuousTimeShift (s + t) f = continuousTimeShift s (continuousTimeShift t f) := by
  ext u
  simp [continuousTimeShift, add_assoc]

/-- For an ergodic ensemble of continuous functions of time and an integrable statistic `φ`, the
average of `φ` over the time shifts of almost every function of the ensemble equals its average
over the ensemble. -/
theorem tendsto_timeAverage_of_isErgodicUnder_continuousTimeShift {μ : Measure C(ℝ, ℝ)}
    [IsProbabilityMeasure μ] (hμ : IsErgodicUnder continuousTimeShift μ) {φ : C(ℝ, ℝ) → ℝ}
    (hφ : Integrable φ μ) :
    ∀ᵐ f ∂μ, Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, φ (continuousTimeShift t f)) atTop
      (𝓝 (∫ f, φ f ∂μ)) :=
  tendsto_flowAverage_of_isErgodicUnder measurable_uncurry_continuousTimeShift
    continuousTimeShift_zero continuousTimeShift_add hμ hφ

end InformationTheory
