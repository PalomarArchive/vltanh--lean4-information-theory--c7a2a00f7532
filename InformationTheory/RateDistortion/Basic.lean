module

public import InformationTheory.ContinuousChannel.Basic
public import InformationTheory.EntropyPower.Basic

/-! # The rate of a source relative to a fidelity criterion

A fidelity criterion is given by a distance function `ρ(x, y)`, how bad it is to receive `y` when
`x` is sent; a system of transmission is a Markov kernel `κ` from the messages to the recovered
messages, and its fidelity is the average `∫∫ ρ(x, y) dP(x, y)` over the joint law
`P = μ ⊗ₘ κ`, for the source law `μ`. The rate of the source for the fidelity `v` is the least
mutual information of the systems of fidelity exactly `v` (`rateAtFidelity`), and `⊤` when no
system has the fidelity `v`.

For a source of `2W` samples per unit of time, the messages of duration `T` are the blocks of
`n = ⌊2WT⌋` samples, with the laws `ν n` and the distance functions `ρ n`; the rate per unit of time
is `R = lim_{T → ∞} R_{⌊2WT⌋}(v) / T` (`HasRatePerTime`). The mean square error of two blocks is
`(1/n) ∑ᵢ (xᵢ - yᵢ)²` (`meanSqError`); a distance `d` on single samples gives the block distance
`(1/n) ∑ᵢ d(xᵢ, yᵢ)` (`blockDistortion`). For independent samples with a common law, the rate of
the blocks is `n` times the rate of one sample.

For white Gaussian noise of power `Q` on `n` samples and the mean square error `N`, the rate is
`(n/2) log (Q / N)` for `N ≤ Q` and `0` for `N ≥ Q`. For a source of density `p` on `ℝⁿ` with
entropy power `Q₁` and average power `Q` per sample, `(n/2) log (Q₁ / N) ≤ R ≤ (n/2) log (Q / N)`:
the lower bound because the entropy of `x` given `y` is at most `(n/2) log 2πeN` when the mean
square error is `N`, with equality when the error is white Gaussian noise independent of `y`, the
upper bound by a Gaussian test channel.

## Main definitions

* `InformationTheory.rateAtFidelity`
* `InformationTheory.HasRatePerTime`
* `InformationTheory.meanSqError`, `InformationTheory.blockDistortion`

## Main statements

* `InformationTheory.rateAtFidelity_pi`: independent samples.
* `InformationTheory.condDiffEntropy_le_of_meanSqError`,
  `InformationTheory.condDiffEntropy_eq_of_whiteError`: the largest equivocation for a given mean
  square error, attained by a white Gaussian error.
* `InformationTheory.rateAtFidelity_whiteNoise_meanSqError`: white Gaussian noise.
* `InformationTheory.ofReal_le_rateAtFidelity_meanSqError`,
  `InformationTheory.rateAtFidelity_meanSqError_le`: the bounds for any source.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal

namespace InformationTheory

section Rate

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The rate of the source of law `μ` for the fidelity `v` measured by the distance function `ρ`:
the greatest lower bound of the mutual information of `μ ⊗ₘ κ` over the Markov kernels `κ` (the
systems of transmission, `κ x` the law of the recovered message when `x` is sent) whose fidelity
`∫ ρ d(μ ⊗ₘ κ)` is `v`. -/
noncomputable def rateAtFidelity (μ : Measure α) (ρ : α → β → ℝ) (v : ℝ) : ℝ≥0∞ :=
  ⨅ (κ : Kernel α β) (_ : IsMarkovKernel κ) (_ : Integrable (fun z ↦ ρ z.1 z.2) (μ ⊗ₘ κ))
    (_ : ∫ z, ρ z.1 z.2 ∂(μ ⊗ₘ κ) = v), mutualInfoMeasure (μ ⊗ₘ κ)

end Rate

/-- The rate per unit of time of a source of `2W` samples per unit of time, with the laws `ν n` of
its blocks of `n` samples and the distance functions `ρ n`, for the fidelity `v`: the real number
`R ≥ 0` with `R = lim_{T → ∞} R_{⌊2WT⌋}(v) / T`. -/
def HasRatePerTime (ν : (n : ℕ) → Measure (Fin n → ℝ))
    (ρ : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (W v R : ℝ) : Prop :=
  0 ≤ R ∧ Tendsto (fun T : ℝ ↦ rateAtFidelity (ν ⌊2 * W * T⌋₊) (ρ ⌊2 * W * T⌋₊) v /
    ENNReal.ofReal T) atTop (𝓝 (ENNReal.ofReal R))

variable {n : ℕ}

/-- The mean square error `(1/n) ∑ᵢ (xᵢ - yᵢ)²` of two blocks of `n` samples. -/
noncomputable def meanSqError (x y : Fin n → ℝ) : ℝ :=
  (∑ i, (x i - y i) ^ 2) / n

/-- The block distance `(1/n) ∑ᵢ d(xᵢ, yᵢ)` given by a distance `d` on single samples. -/
noncomputable def blockDistortion (d : ℝ → ℝ → ℝ) (x y : Fin n → ℝ) : ℝ :=
  (∑ i, d (x i) (y i)) / n

/-- The block distance of a continuous distance is measurable. -/
theorem measurable_uncurry_blockDistortion {d : ℝ → ℝ → ℝ}
    (hd : Continuous (Function.uncurry d)) (n : ℕ) :
    Measurable (Function.uncurry (blockDistortion (n := n) d)) := by
  have : Continuous (Function.uncurry (blockDistortion (n := n) d)) := by
    unfold blockDistortion
    refine Continuous.div_const (continuous_finsetSum _ fun i _ ↦ ?_) _
    exact hd.comp (((continuous_apply i).comp continuous_fst).prodMk
      ((continuous_apply i).comp continuous_snd) : Continuous fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦
        (z.1 i, z.2 i))
  exact this.measurable

theorem meanSqError_eq_blockDistortion (x y : Fin n → ℝ) :
    meanSqError x y = blockDistortion (fun a b ↦ (a - b) ^ 2) x y :=
  rfl

/-- For independent samples with the common law `μ₀` and the block distance of a nonnegative
distance `d`, the rate of the blocks of `n ≥ 1` samples is `n` times the rate of one sample. -/
theorem rateAtFidelity_pi (hn : 0 < n) (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    {d : ℝ → ℝ → ℝ} (hd : Measurable (Function.uncurry d)) (hd₀ : ∀ x y, 0 ≤ d x y) (v : ℝ) :
    rateAtFidelity (Measure.pi fun _ : Fin n ↦ μ₀) (blockDistortion d) v =
      n * rateAtFidelity μ₀ d v := by
  sorry

/-- For a joint density `j(x, y)` on `ℝⁿ × ℝⁿ` (`n ≥ 1`) with mean square error `N`,
`∫∫ j(x, y) ∑ᵢ (xᵢ - yᵢ)² = n N`, the entropy of `x` when `y` is known is at most
`(n/2) log 2πeN`, the value when `x - y` is white Gaussian noise of power `N` independent of `y`. -/
theorem condDiffEntropy_le_of_meanSqError (hn : 0 < n) {j : (Fin n → ℝ) × (Fin n → ℝ) → ℝ}
    (hj : IsProbDensity j (volume.prod volume))
    (hint : Integrable (fun z ↦ negMulLog (j z)) (volume.prod volume))
    (hint₂ : Integrable fun y ↦ negMulLog (densitySnd j volume y)) {N : ℝ} (hN : 0 < N)
    (herr : ∫ z, j z * ∑ i, (z.1 i - z.2 i) ^ 2 ∂(volume.prod volume) = n * N) :
    condDiffEntropy (fun z ↦ j z.swap) volume volume ≤ n / 2 * log (2 * π * exp 1 * N) := by
  sorry

/-- The largest entropy of `x` given `y` for a given mean square error is attained when `x - y` is
white Gaussian noise independent of `y`: for a density `g` of `y` and the joint density
`j(x, y) = g(y) ∏ᵢ φ_N(xᵢ - yᵢ)`, the mean square error is `N` and the entropy of `x` when `y` is
known is `(n/2) log 2πeN`. -/
theorem condDiffEntropy_eq_of_whiteError {g : (Fin n → ℝ) → ℝ} (hg : IsProbDensity g)
    {N : ℝ} (hN : 0 < N) :
    ∫ z : (Fin n → ℝ) × (Fin n → ℝ),
        (g z.2 * ∏ i, gaussianPDFReal 0 N.toNNReal (z.1 i - z.2 i)) * ∑ i, (z.1 i - z.2 i) ^ 2
          ∂(volume.prod volume) = n * N ∧
      condDiffEntropy (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦
          g z.1 * ∏ i, gaussianPDFReal 0 N.toNNReal (z.2 i - z.1 i)) volume volume =
        n / 2 * log (2 * π * exp 1 * N) := by
  sorry

/-- The rate of white Gaussian noise of power `Q > 0` on `n ≥ 1` samples for the mean square error
`N > 0` is `(n/2) log (Q / N)` when `N ≤ Q`, and `0` when `N ≥ Q` (an independent recovered message
of power `N - Q` has the mean square error `N`). -/
theorem rateAtFidelity_whiteNoise_meanSqError (hn : 0 < n) {Q N : ℝ} (hQ : 0 < Q) (hN : 0 < N) :
    rateAtFidelity (whiteNoise n Q) meanSqError N = ENNReal.ofReal (n / 2 * log (Q / N)) := by
  sorry

/-- For a source of density `p` on `ℝⁿ` (`n ≥ 1`) with finite entropy and finite power, the rate
for the mean square error `N` is at least `(n/2) log (Q₁ / N)`, with `Q₁` the entropy power of `p`
per sample. -/
theorem ofReal_le_rateAtFidelity_meanSqError (hn : 0 < n) {p : (Fin n → ℝ) → ℝ}
    (hp : IsProbDensity p) (hint : Integrable fun x ↦ negMulLog (p x))
    (h₂ : Integrable fun x ↦ (∑ i, x i ^ 2) * p x) {N : ℝ} (hN : 0 < N) :
    ENNReal.ofReal (n / 2 * log (entropyPower p / N)) ≤
      rateAtFidelity (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) meanSqError N := by
  sorry

/-- For a source of density `p` on `ℝⁿ` (`n ≥ 1`) with finite power `Q` per sample, the rate for
the mean square error `N > 0` is at most `(n/2) log (Q / N)`: for `N ≤ Q` by the test channel
`y = (1 - N/Q) x + z` with `z` white Gaussian noise of power `N (1 - N/Q)`, independent of `x`, and
for `N ≥ Q` the rate is `0`, by an independent recovered message of power `N - Q`. -/
theorem rateAtFidelity_meanSqError_le (hn : 0 < n) {p : (Fin n → ℝ) → ℝ} (hp : IsProbDensity p)
    (h₂ : Integrable fun x ↦ (∑ i, x i ^ 2) * p x) {N : ℝ} (hN : 0 < N) :
    rateAtFidelity (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) meanSqError N ≤
      ENNReal.ofReal (n / 2 * log (averagePower p / N)) := by
  sorry

end InformationTheory
