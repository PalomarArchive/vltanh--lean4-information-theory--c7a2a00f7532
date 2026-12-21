module

public import InformationTheory.ContinuousChannel.Basic
public import InformationTheory.Ensembles.Samples
public import InformationTheory.Sampling.Basic
public import Mathlib.Probability.ConditionalProbability

/-! # Signals of limited peak power

A signal of band `W` and duration `T` is the sum `f(t) = ∑ₖ xₖ sinc (π (2Wt - k))` of its `n = 2TW`
samples `xₖ = f(k / 2W)`, `0 ≤ k < n`. Its peak power is at most `S` if `f(t)² ≤ S` at every time
`t`, not only at the sample points (`peakConstraint`). Then each sample satisfies `xₖ² ≤ S`, so the
mean of the squared samples, the average power, is at most `S`. Among densities on `ℝⁿ` whose
samples satisfy `xₖ² ≤ S`, the uniform density on the cube `[-√S, √S]ⁿ` has the largest entropy,
`(n/2) log 4S`.

The filter of triangular characteristic `1 - |f| / W` on the band `[-W, W]` keeps the peak
limitation. The pulse `sin 2πWt / 2πWt`, of flat spectrum `1 / 2W`, becomes
`(1/2) sin² πWt / (πWt)²`, which is never negative, and the shifted pulses at the sample points sum
to `1` at every time (the filter has unit gain at frequency `0`). So a sequence of samples bounded
by `√S` gives, after the filter, a function bounded by `√S` at all times. The mean over the band of
the logarithm of the squared gain is `(1/W) ∫₀^W log ((W - f) / W)² df = -2`.

Independent samples with a common density `f` have the product densities and the entropy `H(f)`
per sample.

## Main definitions

* `InformationTheory.peakConstraint`
* `InformationTheory.triangleGain`

## Main statements

* `InformationTheory.peakConstraint_subset_powerConstraint`
* `InformationTheory.diffEntropy_le_of_sq_le`, `InformationTheory.diffEntropy_uniform_cube`
* `InformationTheory.bandLimitedOfSpectrum_const`, `InformationTheory.bandLimitedOfSpectrum_triangle`:
  the pulse and its response.
* `InformationTheory.hasSum_half_sinc_sq`, `InformationTheory.abs_tsum_triangle_pulse_le`: the
  peak limitation of the output.
* `InformationTheory.integral_log_triangleGain_sq`
* `InformationTheory.hasBlockDensities_of_iIndepFun`, `InformationTheory.hasDiffEntropyRate_prod`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal

namespace InformationTheory

variable {n : ℕ} {W S : ℝ}

/-- The input laws on `ℝⁿ` whose signals have peak power at most `S`: almost surely the function
of band `W` with the samples `x`, `t ↦ ∑ₖ xₖ sinc (π (2Wt - k))`, has its square at most `S` at
every time. -/
def peakConstraint (W S : ℝ) (n : ℕ) : Set (Measure (Fin n → ℝ)) :=
  {μ | IsProbabilityMeasure μ ∧
    ∀ᵐ x ∂μ, ∀ t : ℝ, (∑ k : Fin n, x k * sinc (π * (2 * W * t - (k : ℕ)))) ^ 2 ≤ S}

/-- A signal of peak power `S` has samples bounded by `√S`. -/
theorem sq_le_of_mem_peakConstraint (hW : 0 < W) {μ : Measure (Fin n → ℝ)}
    (hμ : μ ∈ peakConstraint W S n) : ∀ᵐ x ∂μ, ∀ k, x k ^ 2 ≤ S := by
  sorry

/-- Since the average power is at most the peak power, an ensemble of peak power `S` has average
power at most `S`. -/
theorem peakConstraint_subset_powerConstraint (hW : 0 < W) :
    peakConstraint W S n ⊆ powerConstraint n S := by
  sorry

/-- A density on `ℝⁿ` that vanishes outside the cube `xₖ² ≤ S` has entropy at most
`(n/2) log 4S`. -/
theorem diffEntropy_le_of_sq_le (hS : 0 < S) {p : (Fin n → ℝ) → ℝ} (hp : IsProbDensity p)
    (hp₀ : ∀ x, (∃ k, S < x k ^ 2) → p x = 0) (hint : Integrable fun x ↦ negMulLog (p x)) :
    diffEntropy p ≤ n / 2 * log (4 * S) := by
  sorry

/-- The uniform density on the cube `[-√S, √S]ⁿ` has entropy `(n/2) log 4S`. -/
theorem diffEntropy_uniform_cube (hS : 0 < S) :
    diffEntropy ((Set.univ.pi fun _ : Fin n ↦ Set.Icc (-√S) √S).indicator
      fun _ ↦ (1 / (2 * √S)) ^ n) = n / 2 * log (4 * S) := by
  sorry

/-- The characteristic `1 - |f| / W` of the triangular filter on the band `[-W, W]`, and `0`
outside. -/
noncomputable def triangleGain (W f : ℝ) : ℝ :=
  max (1 - |f| / W) 0

/-- The pulse of flat spectrum `1 / 2W` on the band `[-W, W]` is `sin 2πWt / 2πWt`. -/
theorem bandLimitedOfSpectrum_const (hW : 0 < W) (t : ℝ) :
    bandLimitedOfSpectrum W (fun _ ↦ (1 / (2 * W) : ℂ)) t = (sinc (2 * π * W * t) : ℂ) := by
  sorry

/-- The triangular filter turns the pulse `sin 2πWt / 2πWt` into `(1/2) sin² πWt / (πWt)²`. -/
theorem bandLimitedOfSpectrum_triangle (hW : 0 < W) (t : ℝ) :
    bandLimitedOfSpectrum W (fun f ↦ (triangleGain W f / (2 * W) : ℂ)) t =
      ((1 / 2 * sinc (π * W * t) ^ 2 : ℝ) : ℂ) := by
  sorry

/-- The responses of the triangular filter to the pulses at the sample points sum to `1` at every
time: `∑ₖ (1/2) sinc² (πW (t - k / 2W)) = 1`. -/
theorem hasSum_half_sinc_sq (hW : 0 < W) (t : ℝ) :
    HasSum (fun k : ℤ ↦ 1 / 2 * sinc (π * W * (t - k / (2 * W))) ^ 2) 1 := by
  sorry

/-- The output of the triangular filter for samples bounded by `√S` is bounded by `√S` at all
times: `|∑ₖ xₖ (1/2) sinc² (πW (t - k / 2W))| ≤ √S` when every `|xₖ| ≤ √S`. -/
theorem abs_tsum_triangle_pulse_le (hW : 0 < W) {x : ℤ → ℝ} (hx : ∀ k, |x k| ≤ √S) (t : ℝ) :
    |∑' k : ℤ, x k * (1 / 2 * sinc (π * W * (t - k / (2 * W))) ^ 2)| ≤ √S := by
  sorry

/-- The mean over the band of the logarithm of the squared gain of the triangular filter:
`∫₀^W log ((W - f) / W)² df = -2W`. -/
theorem integral_log_triangleGain_sq (hW : 0 < W) :
    ∫ f in (0 : ℝ)..W, log (((W - f) / W) ^ 2) = -2 * W := by
  sorry

section Independent

variable {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]

/-- Independent samples with the common density `f` have the product densities. -/
theorem hasBlockDensities_of_iIndepFun {X : ℤ → Ω → ℝ} {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hfm : AEMeasurable f) (hX : ∀ k, Measurable (X k)) (hind : iIndepFun X prob)
    (hlaw : ∀ k, HasLaw (X k) (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) prob) :
    HasBlockDensities X prob fun _ x ↦ ∏ i, f (x i) :=
  hasBlockDensities_of_iIndepFun_withDensity hf hfm hX hind fun k ↦ (hlaw k).map_eq

/-- The product of `n` copies of a density `f` of finite entropy has the entropy `n H(f)`. -/
theorem diffEntropy_prod (n : ℕ) {f : ℝ → ℝ} (hf : IsProbDensity f)
    (hint : Integrable fun x ↦ negMulLog (f x)) :
    diffEntropy (fun x : Fin n → ℝ ↦ ∏ i, f (x i)) = n * diffEntropy f :=
  diffEntropy_fintype_prod n hf.2.1 hf.2.2 hint

/-- Independent samples with a common density `f` of finite entropy have the entropy `H(f)` per
sample. -/
theorem hasDiffEntropyRate_prod {f : ℝ → ℝ} (hf : IsProbDensity f)
    (hint : Integrable fun x ↦ negMulLog (f x)) :
    HasDiffEntropyRate (fun _ x ↦ ∏ i, f (x i)) (diffEntropy f) := by
  sorry

end Independent

end InformationTheory
