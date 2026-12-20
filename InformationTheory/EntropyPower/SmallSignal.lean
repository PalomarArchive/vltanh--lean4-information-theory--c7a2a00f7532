module

public import InformationTheory.EntropyPower.Basic
public import Mathlib.Probability.Moments.Variance

/-! # The entropy power of white Gaussian noise plus a small signal

Let `Z` be white Gaussian noise on `ℝⁿ` (independent centred coordinates of variance `N`) and `S`
an independent signal of finite power with law `μ`. The density of `Z + √t S` is
`x ↦ ∫ φ_N(x - √t s) dμ(s)`, with `φ_N` the density of `Z`, and its entropy power is
`N + t n⁻¹ ∑ᵢ Var(Sᵢ) + o(t)` as `t → 0`: white noise absorbs a small signal, with an entropy power
equal to the noise power plus the signal power measured from the mean. The expansion follows from
the relation between mutual information and minimum mean square error at low signal-to-noise
ratio (Guo, Shamai and Verdú 2005).

## Main statements

* `InformationTheory.tendsto_entropyPower_gaussian_add_sub_div`
-/

@[expose] public section

open MeasureTheory Real ProbabilityTheory Filter Topology

namespace InformationTheory

/-- The entropy power of white Gaussian noise of variance `N` plus `√t` times an independent signal
of law `μ` with finite second moments is `N + t n⁻¹ ∑ᵢ Var(Sᵢ) + o(t)` as `t → 0⁺`. -/
theorem tendsto_entropyPower_gaussian_add_sub_div {n : ℕ} (hn : 0 < n) {N : ℝ} (hN : 0 < N)
    (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (h₂ : Integrable (fun s ↦ ∑ i, s i ^ 2) μ) :
    Tendsto
      (fun t : ℝ ↦ (entropyPower
        (fun x ↦ ∫ s, ∏ i, gaussianPDFReal 0 N.toNNReal (x i - √t * s i) ∂μ) - N) / t)
      (𝓝[>] 0) (𝓝 ((∑ i, variance (fun s ↦ s i) μ) / n)) := by
  sorry

end InformationTheory
