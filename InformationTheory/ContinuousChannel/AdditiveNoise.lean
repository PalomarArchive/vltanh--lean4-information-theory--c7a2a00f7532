module

public import InformationTheory.ContinuousChannel.Basic
public import InformationTheory.Ensembles.Samples
public import InformationTheory.EntropyPower.Basic
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Distributions.Gaussian.Basic

/-! # Channels with additive noise

When the noise is independent of the signal and added to it, the rate of transmission for an input
law `μ` is `H(y) - H(n)`, the entropy of the received signal less the entropy of the noise: the
received signal `y = x + n` has the density `r(y) = ∫ q(y - x) dμ(x)` when the noise has the
density `q`. With an input density `p`, the joint density of `(x, y)` is `p(x) q(y - x)` and
`H(x) - H_y(x) = H(y) - H(n)`. The capacity is the least upper bound of `H(y) - H(n)`.

For white Gaussian noise of power `N` and input power at most `P`, the capacity of `n` samples is
`(n/2) log ((P + N) / N)`, attained by white Gaussian signals of power `P`. For any noise of
density `q` on `ℝⁿ`, with average power `N` and entropy power `N̄` per sample, the capacity under
the power `P` lies between `(n/2) log ((P + N̄) / N̄)` (the entropy power inequality, for white
Gaussian signals of power `P`) and `(n/2) log ((P + N) / N̄)` (the maximum entropy of a received
signal of power at most `P + N`). For a noise sequence whose mean squared sample over the first `n`
samples tends to `N` and whose entropy per sample is `H`, the capacity per unit of time, when it
exists, lies between `W log ((P + N₁) / N₁)` and `W log ((P + N) / N₁)`, with
`N₁ = exp (2H) / 2πe`; for a stationary noise it exists (the capacities of blocks are
superadditive). The capacity of a power constraint is the least upper bound of `H(y) - H(n)` with
no further condition when the noise has finite power: the received signals then have finite
entropies.

Signals that approach the capacity of white Gaussian noise make the received signal approximate
white noise: if the rate per sample of input laws of power `P` tends to `(1/2) log ((P + N) / N)`,
the divergence per sample of the received law from white Gaussian noise of power `P + N` tends to
`0` (Shamai and Verdú 1997, for codes). The received signal is exactly white Gaussian only if the
noise is Gaussian: if the sum of two independent random vectors is Gaussian, each of them is
Gaussian (Cramér 1936).

For a stationary Gaussian noise sequence with spectral density `S` on `[-1/2, 1/2]` (covariances
`E Z₀ Zₖ = ∫ S(ν) cos 2πkν dν`), positive almost everywhere with `log S` integrable, the entropy per
sample is `(1/2) log 2πe + (1/2) ∫ log S` (Szegő's limit theorem for Toeplitz determinants, Szegő
1920, Kolmogorov 1941), so that its entropy power is the geometric mean `exp ∫ log S` of the
spectral density. Positivity almost everywhere is part of the hypothesis: the logarithm of `0` is
`0` in this library, so the integrability of `log S` alone does not make `∫ log S` the finite
integral of the theorem.

## Main definitions

* `InformationTheory.spectralCovariance`, `InformationTheory.spectralToeplitz`

## Main statements

* `InformationTheory.mutualInfoMeasure_compProd_additiveNoiseKernel`,
  `InformationTheory.diffEntropy_sub_condDiffEntropy_additive`,
  `InformationTheory.channelCapacity_additiveNoiseKernel_eq_iSup`: the rate `H(y) - H(n)`.
* `InformationTheory.channelCapacity_whiteNoise_powerConstraint`,
  `InformationTheory.channelCapacity_gaussianReal_costConstraint`,
  `InformationTheory.hasCapacityPerTime_whiteNoise`: white Gaussian noise.
* `InformationTheory.channelCapacity_additiveNoiseKernel_eq_iSup_of_subset`: under a power
  constraint, with no condition on the received signals.
* `InformationTheory.tendsto_klDiv_whiteNoise_div`: good signals make the received signal
  approximately white.
* `InformationTheory.isGaussian_of_isGaussian_conv`, `InformationTheory.isGaussian_whiteNoise`:
  Cramér's theorem.
* `InformationTheory.channelCapacity_additiveNoiseKernel_powerConstraint_mem_Icc`,
  `InformationTheory.exists_hasCapacityPerTime_additiveNoise`,
  `InformationTheory.HasCapacityPerTime.mem_Icc_of_additiveNoise`: arbitrary noise.
* `InformationTheory.hasDiffEntropyRate_gaussianDensity_spectralToeplitz`: Gaussian noise with a
  spectral density.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal

namespace InformationTheory

variable {n : ℕ}

section Rate

/-- For an input law `μ` and a noise of density `q` added independently, with finite entropies of
the noise and of the received signal (of density `y ↦ ∫ q(y - x) dμ(x)`), the rate of
transmission is `H(y) - H(n)`. -/
theorem mutualInfoMeasure_compProd_additiveNoiseKernel (μ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] {q : (Fin n → ℝ) → ℝ} (hq : IsProbDensity q)
    (hqint : Integrable fun x ↦ negMulLog (q x))
    (hrint : Integrable fun y ↦ negMulLog (∫ x, q (y - x) ∂μ)) :
    mutualInfoMeasure
        (μ ⊗ₘ additiveNoiseKernel (volume.withDensity fun x ↦ ENNReal.ofReal (q x))) =
      ENNReal.ofReal (diffEntropy (fun y ↦ ∫ x, q (y - x) ∂μ) - diffEntropy q) := by
  sorry

/-- For an input density `p` and a noise density `q` added independently, the joint density of
`(x, y)` is `p(x) q(y - x)`, and `H(x) - H_y(x) = H(y) - H(n)`, the received signal having the
density `convDensity p q`. -/
theorem diffEntropy_sub_condDiffEntropy_additive {p q : (Fin n → ℝ) → ℝ} (hp : IsProbDensity p)
    (hq : IsProbDensity q) (hpint : Integrable fun x ↦ negMulLog (p x))
    (hqint : Integrable fun x ↦ negMulLog (q x))
    (hrint : Integrable fun y ↦ negMulLog (convDensity p q y)) :
    diffEntropy p -
        condDiffEntropy (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ p z.2 * q (z.1 - z.2)) volume
          volume =
      diffEntropy (convDensity p q) - diffEntropy q := by
  sorry

/-- The capacity of the additive noise channel with noise density `q` is the least upper bound of
`H(y) - H(n)` over the input laws of the constraint, when the received signals have finite
entropies. -/
theorem channelCapacity_additiveNoiseKernel_eq_iSup {q : (Fin n → ℝ) → ℝ} (hq : IsProbDensity q)
    (hqint : Integrable fun x ↦ negMulLog (q x)) {S : Set (Measure (Fin n → ℝ))}
    (hS : ∀ μ ∈ S, IsProbabilityMeasure μ ∧
      Integrable fun y ↦ negMulLog (∫ x, q (y - x) ∂μ)) :
    channelCapacity (additiveNoiseKernel (volume.withDensity fun x ↦ ENNReal.ofReal (q x))) S =
      ⨆ μ ∈ S, ENNReal.ofReal (diffEntropy (fun y ↦ ∫ x, q (y - x) ∂μ) - diffEntropy q) := by
  sorry

/-- For a noise of density `q` with finite entropy and finite power, and input laws of power at
most `P`, the received signals have finite entropies, and the capacity is the least upper bound of
`H(y) - H(n)` over the input laws of the constraint. -/
theorem channelCapacity_additiveNoiseKernel_eq_iSup_of_subset {q : (Fin n → ℝ) → ℝ}
    (hq : IsProbDensity q) (hqint : Integrable fun x ↦ negMulLog (q x))
    (hq₂ : Integrable fun x ↦ (∑ i, x i ^ 2) * q x) {P : ℝ} {S : Set (Measure (Fin n → ℝ))}
    (hS : S ⊆ powerConstraint n P) :
    channelCapacity (additiveNoiseKernel (volume.withDensity fun x ↦ ENNReal.ofReal (q x))) S =
      ⨆ μ ∈ S, ENNReal.ofReal (diffEntropy (fun y ↦ ∫ x, q (y - x) ∂μ) - diffEntropy q) := by
  sorry

/-- The law of the received signal through the additive noise channel is the convolution of the
input law and the noise law. -/
theorem additiveNoiseKernel_comp_eq_conv (μ ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : additiveNoiseKernel ν ∘ₘ μ = μ ∗ ν := by
  sorry

end Rate

section White

/-- White Gaussian signals of power `P` are admissible under the power `P` and, through white
Gaussian noise of power `N`, give the rate `(n/2) log ((P + N) / N)`. -/
theorem mutualInfoMeasure_whiteNoise_compProd {P N : ℝ} (hP : 0 ≤ P) (hN : 0 < N) :
    whiteNoise n P ∈ powerConstraint n P ∧
      mutualInfoMeasure (whiteNoise n P ⊗ₘ additiveNoiseKernel (whiteNoise n N)) =
        ENNReal.ofReal (n / 2 * log ((P + N) / N)) := by
  sorry

/-- The capacity of `n` samples of white Gaussian noise of power `N` under the average power `P`
is `(n/2) log ((P + N) / N)`. -/
theorem channelCapacity_whiteNoise_powerConstraint {P N : ℝ} (hP : 0 ≤ P) (hN : 0 < N) :
    channelCapacity (additiveNoiseKernel (whiteNoise n N)) (powerConstraint n P) =
      ENNReal.ofReal (n / 2 * log ((P + N) / N)) := by
  sorry

/-- The capacity of one sample of Gaussian noise of variance `N` under the power `P` is
`(1/2) log ((P + N) / N)`. -/
theorem channelCapacity_gaussianReal_costConstraint {P N : ℝ} (hP : 0 ≤ P) (hN : 0 < N) :
    channelCapacity (additiveNoiseKernel (gaussianReal 0 N.toNNReal))
        (costConstraint (fun x ↦ x ^ 2) P) =
      ENNReal.ofReal (1 / 2 * log ((P + N) / N)) := by
  sorry

/-- With `2W` samples per unit of time, white Gaussian noise of power `N` and the average power
`P` give the capacity `W log ((P + N) / N)` per unit of time. -/
theorem hasCapacityPerTime_whiteNoise {P N W : ℝ} (hP : 0 ≤ P) (hN : 0 < N) (hW : 0 < W) :
    HasCapacityPerTime (fun n ↦ additiveNoiseKernel (whiteNoise n N))
      (fun n ↦ powerConstraint n P) W (W * log ((P + N) / N)) := by
  sorry

/-- **Good signals make the received signal approximately white** (Shamai and Verdú 1997, for
codes). If input laws `μ n` of power at most `P` give through white Gaussian noise of power `N` a
rate per sample tending to `(1/2) log ((P + N) / N)`, the divergence per sample of the received law
from white Gaussian noise of power `P + N` tends to `0`. Proof: the divergence is at most
`(n/2) log ((P + N) / N) - I(x; y)`, since the received signal has a power at most `P + N`. -/
theorem tendsto_klDiv_whiteNoise_div {P N : ℝ} (hP : 0 ≤ P) (hN : 0 < N)
    {μ : (n : ℕ) → Measure (Fin n → ℝ)} (hμ : ∀ n, μ n ∈ powerConstraint n P)
    (hrate : Tendsto (fun n : ℕ ↦
      mutualInfoMeasure (μ n ⊗ₘ additiveNoiseKernel (whiteNoise n N)) / n) atTop
        (𝓝 (ENNReal.ofReal (1 / 2 * log ((P + N) / N))))) :
    Tendsto (fun n : ℕ ↦
      klDiv (additiveNoiseKernel (whiteNoise n N) ∘ₘ μ n) (whiteNoise n (P + N)) / n) atTop
        (𝓝 0) := by
  sorry

/-- White Gaussian noise is a Gaussian measure. -/
theorem isGaussian_whiteNoise (n : ℕ) (N : ℝ) : IsGaussian (whiteNoise n N) := by
  sorry

/-- **Cramér's theorem** (Cramér 1936), for random vectors: if the sum of two independent random
vectors is Gaussian, each of them is Gaussian. Proof: by Cramér's theorem on the real line (the
characteristic functions are entire of order at most `2`, Hadamard's factorization) applied to
every linear form. -/
theorem isGaussian_of_isGaussian_conv (μ ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : IsGaussian (μ ∗ ν)) : IsGaussian ν := by
  sorry

end White

section Arbitrary

/-- For a noise of density `q` on `ℝⁿ` with finite entropy and finite power, the capacity under
the average power `P` lies between `(n/2) log ((P + N̄) / N̄)` and `(n/2) log ((P + N) / N̄)`, with
`N` the average power and `N̄` the entropy power of the noise per sample. -/
theorem channelCapacity_additiveNoiseKernel_powerConstraint_mem_Icc (hn : 0 < n)
    {q : (Fin n → ℝ) → ℝ} (hq : IsProbDensity q) (hqint : Integrable fun x ↦ negMulLog (q x))
    (hq₂ : Integrable fun x ↦ (∑ i, x i ^ 2) * q x) {P : ℝ} (hP : 0 ≤ P) :
    channelCapacity (additiveNoiseKernel (volume.withDensity fun x ↦ ENNReal.ofReal (q x)))
        (powerConstraint n P) ∈
      Set.Icc (ENNReal.ofReal (n / 2 * log ((P + entropyPower q) / entropyPower q)))
        (ENNReal.ofReal (n / 2 * log ((P + averagePower q) / entropyPower q))) := by
  sorry

variable {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
  {Z : ℤ → Ω → ℝ} {q : (n : ℕ) → (Fin n → ℝ) → ℝ} {H : ℝ}

/-- For a stationary noise sequence of finite power and finite entropy per sample, the capacity
per unit of time under the average power `P` exists. -/
theorem exists_hasCapacityPerTime_additiveNoise (hZ : ∀ k, Measurable (Z k))
    (hstat : IsStationarySequence Z prob) (hq : HasBlockDensities Z prob q)
    (hqint : ∀ n, Integrable fun x ↦ negMulLog (q n x)) (hH : HasDiffEntropyRate q H)
    (h₂ : Integrable (fun ω ↦ Z 0 ω ^ 2) prob) {P W : ℝ} (hP : 0 ≤ P) (hW : 0 < W) :
    ∃ C, HasCapacityPerTime (fun n ↦ additiveNoiseKernel (prob.map (sampleBlock Z n)))
      (fun n ↦ powerConstraint n P) W C := by
  sorry

/-- For a noise sequence whose mean squared sample over the first `n` samples tends to `N`, with
block densities of finite entropy and entropy `H` per sample, and entropy power
`N₁ = exp (2H) / 2πe`, the capacity per unit of time `C` under the average power `P` satisfies
`W log ((P + N₁) / N₁) ≤ C ≤ W log ((P + N) / N₁)`. Proof: the bounds for each block, by the entropy
power inequality and by the maximum entropy for a given power, pass to the limit. -/
theorem HasCapacityPerTime.mem_Icc_of_additiveNoise (hZ : ∀ k, Measurable (Z k))
    (hq : HasBlockDensities Z prob q) (hqint : ∀ n, Integrable fun x ↦ negMulLog (q n x))
    (hH : HasDiffEntropyRate q H) (h₂ : ∀ k, Integrable (fun ω ↦ Z k ω ^ 2) prob) {N : ℝ}
    (hN : Tendsto (fun n : ℕ ↦ (∑ i : Fin n, ∫ ω, Z (i : ℕ) ω ^ 2 ∂prob) / n) atTop (𝓝 N))
    {P W C : ℝ} (hP : 0 ≤ P) (hW : 0 < W)
    (hC : HasCapacityPerTime (fun n ↦ additiveNoiseKernel (prob.map (sampleBlock Z n)))
      (fun n ↦ powerConstraint n P) W C) :
    C ∈ Set.Icc (W * log ((P + entropyPowerOf H) / entropyPowerOf H))
      (W * log ((P + N) / entropyPowerOf H)) := by
  sorry

end Arbitrary

section Spectral

/-- The covariance `∫_{-1/2}^{1/2} S(ν) cos 2πkν dν` at lag `k` of a stationary sequence with
spectral density `S`. -/
noncomputable def spectralCovariance (S : ℝ → ℝ) (k : ℤ) : ℝ :=
  ∫ ν in (-1 / 2 : ℝ)..(1 / 2), S ν * cos (2 * π * k * ν)

/-- The covariance matrix `(R(i - j))ᵢⱼ` of `n` successive samples of a stationary sequence with
spectral density `S`. -/
noncomputable def spectralToeplitz (S : ℝ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ spectralCovariance S ((i : ℤ) - j)

/-- For an integrable spectral density, nonnegative and positive almost everywhere, the
covariance matrices are positive definite. -/
theorem posDef_spectralToeplitz {S : ℝ → ℝ} (hS₀ : ∀ ν, 0 ≤ S ν)
    (hSpos : ∀ᵐ ν ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))), 0 < S ν)
    (hS : IntervalIntegrable S volume (-1 / 2) (1 / 2)) (n : ℕ) :
    (spectralToeplitz S n).PosDef := by
  sorry

/-- **The entropy of a Gaussian sequence with a spectral density** (Szegő 1920; Kolmogorov 1941).
The centred Gaussian densities with the covariance matrices of a spectral density `S`, nonnegative,
positive almost everywhere and integrable, with `log S` integrable, have the entropy
`(1/2) log 2πe + (1/2) ∫_{-1/2}^{1/2} log S` per sample. -/
theorem hasDiffEntropyRate_gaussianDensity_spectralToeplitz {S : ℝ → ℝ} (hS₀ : ∀ ν, 0 ≤ S ν)
    (hSpos : ∀ᵐ ν ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))), 0 < S ν)
    (hS : IntervalIntegrable S volume (-1 / 2) (1 / 2))
    (hlog : IntervalIntegrable (fun ν ↦ log (S ν)) volume (-1 / 2) (1 / 2)) :
    HasDiffEntropyRate (fun n ↦ gaussianDensity (spectralToeplitz S n)⁻¹)
      (1 / 2 * log (2 * π * exp 1) + 1 / 2 * ∫ ν in (-1 / 2 : ℝ)..(1 / 2), log (S ν)) := by
  sorry

/-- The entropy power of the entropy `(1/2) log 2πe + (1/2) ∫ log S` per sample is the geometric
mean `exp ∫_{-1/2}^{1/2} log S` of the spectral density. -/
theorem entropyPowerOf_spectral (S : ℝ → ℝ) :
    entropyPowerOf (1 / 2 * log (2 * π * exp 1) + 1 / 2 * ∫ ν in (-1 / 2 : ℝ)..(1 / 2),
      log (S ν)) = exp (∫ ν in (-1 / 2 : ℝ)..(1 / 2), log (S ν)) := by
  set I := ∫ ν in (-1 / 2 : ℝ)..(1 / 2), log (S ν)
  unfold entropyPowerOf
  rw [show 2 * (1 / 2 * log (2 * π * exp 1) + 1 / 2 * I) = log (2 * π * exp 1) + I by ring,
    exp_add, exp_log (by positivity)]
  field_simp

end Spectral

end InformationTheory
