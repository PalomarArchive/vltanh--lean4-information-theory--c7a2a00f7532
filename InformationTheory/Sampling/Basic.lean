module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! # The sampling theorem

A function of time `f` contains no frequencies over `W` (cycles per unit of time) if
`f(t) = ∫_{-W}^{W} F(ν) e^{2πiνt} dν` for a square integrable spectrum `F` on `[-W, W]`
(`IsBandLimited W f`). Such an `f` is determined by its samples at the points `n / 2W`:
`f(t) = ∑ₙ f(n / 2W) sinc (π (2Wt - n))`, with `sinc x = sin x / x`; the series converges
absolutely, since the samples are square summable. Conversely every square summable sequence is
the sequence of samples of one such function. The functions `t ↦ sinc (π (2Wt - n))` are
orthogonal, each of squared norm `1 / 2W`, so the energy `∫ f²` of a finite sum
`∑ₙ xₙ sinc (π (2Wt - n))` is `∑ₙ xₙ² / 2W`.

A filter of characteristic `Y` acts on a function of spectrum `F` by multiplying the spectrum by
`Y`. On the samples it acts by the discrete convolution with the coefficients
`(1/2W) ∫_{-W}^{W} Y(ν) e^{2πiνj/2W} dν` of the Fourier series of `Y` on `[-W, W]`.

## Main definitions

* `InformationTheory.bandLimitedOfSpectrum`, `InformationTheory.IsBandLimited`
* `InformationTheory.sincSeries`
* `InformationTheory.filterCoeff`

## Main statements

* `InformationTheory.hasSum_sinc_of_isBandLimited`: the sampling theorem (Whittaker 1915,
  Kotelnikov 1933, Shannon 1949).
* `InformationTheory.isBandLimited_of_fourier`: a continuous integrable function whose Fourier
  transform vanishes outside `[-W, W]` contains no frequencies over `W`.
* `InformationTheory.eq_of_isBandLimited_of_sample_eq`,
  `InformationTheory.isBandLimited_tsum_sinc`: samples and band-limited functions correspond one
  to one.
* `InformationTheory.integral_sinc_mul_sinc`, `InformationTheory.integral_sum_sinc_sq`
* `InformationTheory.hasSum_sinc_mul_sinc`: `∑ₙ sinc (π (2Wt - n)) sinc (π (2Ws - n)) =
  sinc (2πW (t - s))`.
* `InformationTheory.hasSum_filterCoeff_mul_sample`: a filter acts on the samples by a discrete
  convolution.
-/

@[expose] public section

open MeasureTheory Real Filter Topology

namespace InformationTheory

/-- The function `t ↦ ∫_{-W}^{W} F(ν) e^{2πiνt} dν` whose spectrum on the band `[-W, W]` is `F`. -/
noncomputable def bandLimitedOfSpectrum (W : ℝ) (F : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ ν in (-W)..W, F ν * Complex.exp (2 * π * Complex.I * ν * t)

/-- `f` contains no frequencies over `W`: `f(t) = ∫_{-W}^{W} F(ν) e^{2πiνt} dν` for a square
integrable `F`. -/
def IsBandLimited (W : ℝ) (f : ℝ → ℂ) : Prop :=
  ∃ F : ℝ → ℂ, MemLp F 2 (volume.restrict (Set.Ioc (-W) W)) ∧ f = bandLimitedOfSpectrum W F

/-- The series `∑ₙ xₙ sinc (π (2Wt - n))`, as the limit of its symmetric partial sums over
`-M ≤ n ≤ M`. -/
noncomputable def sincSeries (W : ℝ) (x : ℤ → ℝ) (t : ℝ) : ℝ :=
  limUnder atTop fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M, x n * sinc (π * (2 * W * t - n))

/-- The coefficients `(1/2W) ∫_{-W}^{W} Y(ν) e^{2πiνj/2W} dν` of the Fourier series of a filter
characteristic `Y` on `[-W, W]`: the filter acts on samples at the points `n / 2W` by the
discrete convolution with them. -/
noncomputable def filterCoeff (W : ℝ) (Y : ℝ → ℂ) (j : ℤ) : ℂ :=
  1 / (2 * W) * ∫ ν in (-W)..W, Y ν * Complex.exp (2 * π * Complex.I * ν * (j / (2 * W)))

variable {W : ℝ}

/-- **The sampling theorem** (Whittaker 1915; Kotelnikov 1933; Shannon 1949). A function that
contains no frequencies over `W` is the sum of the absolutely convergent series
`∑ₙ f(n / 2W) sinc (π (2Wt - n))`. -/
theorem hasSum_sinc_of_isBandLimited (hW : 0 < W) {f : ℝ → ℂ} (hf : IsBandLimited W f)
    (t : ℝ) :
    HasSum (fun n : ℤ ↦ f (n / (2 * W)) * (sinc (π * (2 * W * t - n)) : ℂ)) (f t) := by
  sorry

open scoped FourierTransform in
/-- A continuous integrable function whose Fourier transform vanishes outside `[-W, W]` contains
no frequencies over `W`. -/
theorem isBandLimited_of_fourier {f : ℝ → ℂ} (hf : Integrable f) (hc : Continuous f)
    (hF : ∀ ν, W < |ν| → 𝓕 f ν = 0) : IsBandLimited W f := by
  sorry

/-- Two functions that contain no frequencies over `W` and have the same samples at the points
`n / 2W` are equal. -/
theorem eq_of_isBandLimited_of_sample_eq (hW : 0 < W) {f g : ℝ → ℂ} (hf : IsBandLimited W f)
    (hg : IsBandLimited W g) (hfg : ∀ n : ℤ, f (n / (2 * W)) = g (n / (2 * W))) : f = g := by
  sorry

/-- Every square summable sequence is the sequence of samples of a function that contains no
frequencies over `W`: the sum of `∑ₙ xₙ sinc (π (2Wt - n))`. -/
theorem isBandLimited_tsum_sinc (hW : 0 < W) {x : ℤ → ℂ} (hx : Summable fun n ↦ ‖x n‖ ^ 2) :
    IsBandLimited W (fun t ↦ ∑' n, x n * (sinc (π * (2 * W * t - n)) : ℂ)) ∧
      ∀ m : ℤ, ∑' n, x n * (sinc (π * (2 * W * (m / (2 * W)) - n)) : ℂ) = x m := by
  sorry

/-- The series `∑ₙ xₙ sinc (π (2Wt - n))` takes the value `xₖ` at `t = k / 2W`. -/
theorem sincSeries_div (hW : 0 < W) (x : ℤ → ℝ) (k : ℤ) : sincSeries W x (k / (2 * W)) = x k := by
  sorry

/-- The functions `t ↦ sinc (π (2Wt - n))` are orthogonal, each of squared norm `1 / 2W`. -/
theorem integral_sinc_mul_sinc (hW : 0 < W) (n m : ℤ) :
    ∫ t, sinc (π * (2 * W * t - n)) * sinc (π * (2 * W * t - m)) =
      if n = m then 1 / (2 * W) else 0 := by
  sorry

/-- The energy of a finite sum `∑ₙ xₙ sinc (π (2Wt - n))` is `∑ₙ xₙ² / 2W`. -/
theorem integral_sum_sinc_sq (hW : 0 < W) (s : Finset ℤ) (x : ℤ → ℝ) :
    ∫ t, (∑ n ∈ s, x n * sinc (π * (2 * W * t - n))) ^ 2 = (∑ n ∈ s, x n ^ 2) / (2 * W) := by
  sorry

/-- `∑ₙ sinc (π (2Wt - n)) sinc (π (2Ws - n)) = sinc (2πW (t - s))`. -/
theorem hasSum_sinc_mul_sinc (hW : 0 < W) (t s : ℝ) :
    HasSum (fun n : ℤ ↦ sinc (π * (2 * W * t - n)) * sinc (π * (2 * W * s - n)))
      (sinc (2 * π * W * (t - s))) := by
  sorry

/-- A filter of square integrable characteristic `Y` acts on the samples of a function of
spectrum `F` by the discrete convolution with `filterCoeff W Y`: the output, of spectrum `Y F`,
has at `k / 2W` the value `∑ⱼ filterCoeff W Y j * f ((k - j) / 2W)`. -/
theorem hasSum_filterCoeff_mul_sample (hW : 0 < W) {F Y : ℝ → ℂ}
    (hF : MemLp F 2 (volume.restrict (Set.Ioc (-W) W)))
    (hY : MemLp Y 2 (volume.restrict (Set.Ioc (-W) W))) (k : ℤ) :
    HasSum (fun j : ℤ ↦ filterCoeff W Y j * bandLimitedOfSpectrum W F ((k - j) / (2 * W)))
      (bandLimitedOfSpectrum W (fun ν ↦ Y ν * F ν) (k / (2 * W))) := by
  sorry

end InformationTheory
