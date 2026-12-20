module

public import InformationTheory.Ensembles.Samples
public import InformationTheory.Sampling.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # The entropy per sample of a filtered sequence

A filter acts on a sequence of samples by the discrete convolution
`Y k = ∑ⱼ h j * X (k - j)`; its frequency response is `H(ν) = ∑ⱼ h j e^{-2πijν}`, of period `1`, and
`h j = ∫_{-1/2}^{1/2} H(ν) e^{2πijν} dν` (`impulseResponse`). For a summable `h` the convolution is
the sum `filterSeq h X`; for a square integrable frequency response, `h` is only square summable,
and the output is the limit in `L²` of the symmetric partial sums (`IsFilterOutput`). For a
stationary sequence of finite power with entropy `H₁` per sample, the output has entropy
`H₁ + ∫_{-1/2}^{1/2} log |H(ν)| dν` per sample. For Gaussian sequences this is the formula of
Kolmogorov and Szegő for the entropy per sample in terms of the spectral density.

A filter of characteristic `Y` on the band `[-W, W]` acts on the samples at the points `k / 2W` by
the discrete convolution with `filterCoeff W Y` (`InformationTheory.hasSum_filterCoeff_mul_sample`);
for a real filter (`Y(-f) = conj (Y f)`) these coefficients are real, and the frequency response of
the convolution is `ν ↦ Y(2Wν)`.

The power gain of a filter over the band `[0, W]`, `exp ((1/W) ∫₀^W log A(f)² df)` for the gain
`A(f) = |Y(f)|`, is the geometric mean of `A²` over the band.

## Main definitions

* `InformationTheory.filterSeq`, `InformationTheory.freqResponse`
* `InformationTheory.impulseResponse`, `InformationTheory.IsFilterOutput`
* `InformationTheory.filterPowerGain`

## Main statements

* `InformationTheory.HasDiffEntropyRate.filterSeq`,
  `InformationTheory.HasDiffEntropyRate.of_isFilterOutput`
* `InformationTheory.freqResponse_filterCoeff`, `InformationTheory.filterCoeff_eq_impulseResponse`
* `InformationTheory.filterPowerGain_comp_div`: the power gain does not depend on the width of the
  band when the gain is a function of `f / W`.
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

/-- The impulse response `j ↦ ∫_{-1/2}^{1/2} R(ν) e^{2πijν} dν` of the filter of frequency
response `R` on `(-1/2, 1/2]`. -/
noncomputable def impulseResponse (R : ℝ → ℂ) (j : ℤ) : ℂ :=
  ∫ ν in (-1 / 2 : ℝ)..(1 / 2), R ν * Complex.exp (2 * π * Complex.I * j * ν)

/-- `Z` is the output of the filter of impulse response `h` on `X`: for every `k`, the symmetric
partial sums `∑_{|j| ≤ M} h j * X (k - j)` tend to `Z k` in `L²(P)`. -/
def IsFilterOutput (h : ℤ → ℝ) (X Z : ℤ → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ k, Tendsto (fun M : ℕ ↦
    eLpNorm (fun ω ↦ ∑ j ∈ Finset.Icc (-(M : ℤ)) M, h j * X (k - j) ω - Z k ω) 2 P) atTop (𝓝 0)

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

/-- For a summable impulse response and a stationary sequence of finite power, the sum
`filterSeq h X` is the output of the filter. -/
theorem isFilterOutput_filterSeq {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ}
    {h : ℤ → ℝ} (hX : ∀ k, Measurable (X k)) (hstat : IsStationarySequence X P)
    (h₂ : Integrable (fun ω ↦ X 0 ω ^ 2) P) (hh : Summable h) :
    IsFilterOutput h X (InformationTheory.filterSeq h X) P := by
  sorry

/-- The entropy per sample of a filtered stationary sequence of finite power, for a real filter of
square integrable frequency response `R` (`R(-ν) = conj R(ν)`): if the input has entropy `H₁` per
sample and the output `Z` has block densities of finite entropy, the output has entropy
`H₁ + ∫_{-1/2}^{1/2} log |R(ν)| dν` per sample. -/
theorem HasDiffEntropyRate.of_isFilterOutput {P : Measure Ω} [IsProbabilityMeasure P]
    {X Z : ℤ → Ω → ℝ} {p q : (n : ℕ) → (Fin n → ℝ) → ℝ} {H₁ : ℝ} {R : ℝ → ℂ}
    (hH₁ : HasDiffEntropyRate p H₁) (hX : ∀ k, Measurable (X k))
    (hstat : IsStationarySequence X P) (h₂ : Integrable (fun ω ↦ X 0 ω ^ 2) P)
    (hp : HasBlockDensities X P p) (hpint : ∀ n, Integrable fun x ↦ negMulLog (p n x))
    (hR : MemLp R 2 (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))))
    (hRconj : ∀ ν, R (-ν) = (starRingEnd ℂ) (R ν))
    (hlog : IntervalIntegrable (fun ν ↦ log ‖R ν‖) volume (-1 / 2) (1 / 2))
    (hZ : IsFilterOutput (fun j ↦ (impulseResponse R j).re) X Z P)
    (hq : HasBlockDensities Z P q) (hqint : ∀ n, Integrable fun x ↦ negMulLog (q n x)) :
    HasDiffEntropyRate q (H₁ + ∫ ν in (-1 / 2 : ℝ)..(1 / 2), log ‖R ν‖) := by
  sorry

/-- The coefficients `filterCoeff W Y` of a filter of characteristic `Y` on `[-W, W]` are the
impulse response of the frequency response `ν ↦ Y(2Wν)` on `(-1/2, 1/2]`. -/
theorem filterCoeff_eq_impulseResponse {W : ℝ} (hW : 0 < W) (Y : ℝ → ℂ) (j : ℤ) :
    filterCoeff W Y j = impulseResponse (fun ν ↦ Y (2 * W * ν)) j := by
  sorry

/-- The power gain of the gain `f ↦ G (f / W)` over the band `[0, W]` is that of `G` over
`[0, 1]`. -/
theorem filterPowerGain_comp_div {W : ℝ} (hW : W ≠ 0) (G : ℝ → ℝ) :
    filterPowerGain W (fun f ↦ G (f / W)) = filterPowerGain 1 G := by
  simp only [filterPowerGain]
  rw [intervalIntegral.integral_comp_div (fun x ↦ log (G x ^ 2)) hW]
  simp [hW]

end InformationTheory
