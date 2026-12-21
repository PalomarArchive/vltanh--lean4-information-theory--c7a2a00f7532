module

public import InformationTheory.Ensembles.Basic
public import InformationTheory.Ensembles.Samples
public import InformationTheory.Sampling.Basic

/-! # Band-limited ensembles and their samples

An ensemble of functions `ℝ → ℝ` is limited to the band `W` if almost every function of the
ensemble is the sum of its cardinal series, `f(t) = ∑ₙ f(n / 2W) sinc (π (2Wt - n))`
(`InformationTheory.sincSeries`, the limit of the symmetric partial sums): the functions are
determined by their samples at the points `k / 2W`. The samples of the functions of an ensemble
form a sequence of random variables on the ensemble, `samplesAt W k f = f (k / 2W)`; the shift by
one sample is the time shift by `1 / 2W`, so the samples of a stationary ensemble form a stationary
sequence.

## Main definitions

* `InformationTheory.samplesAt`
* `InformationTheory.IsBandLimitedEnsemble`

## Main statements

* `InformationTheory.IsStationaryEnsemble.isStationarySequence_samplesAt`
-/

@[expose] public section

open MeasureTheory

namespace InformationTheory

/-- The sample at `k / 2W` of a function of time. -/
noncomputable def samplesAt (W : ℝ) (k : ℤ) (f : ℝ → ℝ) : ℝ :=
  f (k / (2 * W))

/-- An ensemble limited to the band `W`: almost every function is the sum of its cardinal series
`∑ₙ f(n / 2W) sinc (π (2Wt - n))`. -/
def IsBandLimitedEnsemble (W : ℝ) (μ : Measure (ℝ → ℝ)) : Prop :=
  ∀ᵐ f ∂μ, f = sincSeries W fun n ↦ f (n / (2 * W))

/-- The samples at the points `k / 2W` of a stationary ensemble form a stationary sequence. -/
theorem IsStationaryEnsemble.isStationarySequence_samplesAt {W : ℝ} (hW : 0 < W)
    {μ : Measure (ℝ → ℝ)} (hμ : IsStationaryEnsemble μ) :
    IsStationarySequence (samplesAt W) μ := by
  have hR : Measurable fun (f : ℝ → ℝ) (k : ℤ) ↦ samplesAt W k f :=
    Measurable.of_eval fun k ↦ measurable_pi_apply _
  have hS : Measurable sampleShift := Measurable.of_eval fun k ↦ measurable_pi_apply _
  refine ⟨hS, ?_⟩
  rw [sampleLaw, Measure.map_map hS hR]
  conv_rhs => rw [← hμ (1 / (2 * W)), Measure.map_map hR (measurable_timeShift _)]
  congr 1
  ext f k
  simp only [Function.comp_apply, sampleShift, samplesAt, timeShift]
  congr 1
  push_cast
  ring

end InformationTheory
