module

public import InformationTheory.Ensembles.Samples
public import InformationTheory.Sampling.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # The entropy per sample of a filtered sequence

A filter acts on a sequence of samples by the discrete convolution
`Y k = ∑ⱼ h j * X (k - j)` with a summable impulse response `h : ℤ → ℝ`; its frequency response is
`H(ν) = ∑ⱼ h j e^{-2πijν}`, of period `1`. For a stationary sequence of finite power with entropy
`H₁` per sample, the output has entropy `H₁ + ∫_{-1/2}^{1/2} log |H(ν)| dν` per sample. For
Gaussian sequences this is the formula of Kolmogorov and Szegő for the entropy per sample in terms
of the spectral density.

A filter of characteristic `Y` on the band `[-W, W]` acts on the samples at the points `k / 2W` by
the discrete convolution with `filterCoeff W Y` (`InformationTheory.hasSum_filterCoeff_mul_sample`);
for a real filter (`Y(-f) = conj (Y f)`) these coefficients are real, and the frequency response of
the convolution is `ν ↦ Y(2Wν)`.

The power gain of a filter over the band `[0, W]`, `exp ((1/W) ∫₀^W log A(f)² df)` for the gain
`A(f) = |Y(f)|`, is the geometric mean of `A²` over the band.

## Main definitions

* `InformationTheory.filterSeq`, `InformationTheory.freqResponse`
* `InformationTheory.filterPowerGain`

## Main statements

* `InformationTheory.HasDiffEntropyRate.filterSeq`
* `InformationTheory.freqResponse_filterCoeff`
-/

@[expose] public section

open MeasureTheory Real Filter Topology

namespace InformationTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The sequence `Y k = ∑ⱼ h j * X (k - j)`, the output of the filter of impulse response `h`. -/
noncomputable def filterSeq (h : ℤ → ℝ) (X : ℤ → Ω → ℝ) : ℤ → Ω → ℝ :=
  fun k ω ↦ ∑' j, h j * X (k - j) ω

/-- The frequency response `ν ↦ ∑ⱼ h j e^{-2πijν}` of the filter of impulse response `h`. -/
noncomputable def freqResponse (h : ℤ → ℝ) (ν : ℝ) : ℂ :=
  ∑' j : ℤ, (h j : ℂ) * Complex.exp (-(2 * π * Complex.I * j * ν))

/-- The power gain of a filter of gain `A` over the band `[0, W]`:
`exp ((1/W) ∫₀^W log A(f)² df)`, the geometric mean of `A²` over the band. -/
noncomputable def filterPowerGain (W : ℝ) (A : ℝ → ℝ) : ℝ :=
  exp ((1 / W) * ∫ f in (0 : ℝ)..W, log (A f ^ 2))

/-- The entropy per sample of a filtered stationary sequence of finite power: if the input has
entropy `H₁` per sample and the output has block densities of finite entropy, the output has
entropy `H₁ + ∫_{-1/2}^{1/2} log |H(ν)| dν` per sample. -/
theorem HasDiffEntropyRate.filterSeq {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℤ → Ω → ℝ} {p q : (n : ℕ) → (Fin n → ℝ) → ℝ} {H₁ : ℝ} {h : ℤ → ℝ}
    (hH₁ : HasDiffEntropyRate p H₁) (hX : ∀ k, Measurable (X k))
    (hstat : IsStationarySequence X P) (h₂ : Integrable (fun ω ↦ X 0 ω ^ 2) P)
    (hp : HasBlockDensities X P p) (hpint : ∀ n, Integrable fun x ↦ negMulLog (p n x))
    (hh : Summable h) (hlog : IntervalIntegrable (fun ν ↦ log ‖freqResponse h ν‖) volume (-1 / 2)
      (1 / 2))
    (hq : HasBlockDensities (InformationTheory.filterSeq h X) P q)
    (hqint : ∀ n, Integrable fun x ↦ negMulLog (q n x)) :
    HasDiffEntropyRate q (H₁ + ∫ ν in (-1 / 2 : ℝ)..(1 / 2), log ‖freqResponse h ν‖) := by
  sorry

/-- For a real filter of square integrable characteristic `Y` on `[-W, W]` with summable
coefficients, the frequency response of the discrete convolution with `filterCoeff W Y` is
`ν ↦ Y(2Wν)` almost everywhere on `(-1/2, 1/2]`. -/
theorem freqResponse_filterCoeff {W : ℝ} (hW : 0 < W) {Y : ℝ → ℂ}
    (hY : MemLp Y 2 (volume.restrict (Set.Ioc (-W) W)))
    (hYconj : ∀ f, Y (-f) = (starRingEnd ℂ) (Y f))
    (hsum : Summable fun j ↦ (filterCoeff W Y j).re) :
    ∀ᵐ ν ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))),
      freqResponse (fun j ↦ (filterCoeff W Y j).re) ν = Y (2 * W * ν) := by
  sorry

end InformationTheory
