module

public import InformationTheory.EntropyPower.Basic
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Probability.HasLaw
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Sequences of samples and their entropy per sample

A band-limited ensemble of functions of time is described by its samples at the points `k / 2W`,
`k ∈ ℤ`: a sequence `X : ℤ → Ω → ℝ` of random variables on a probability space `(Ω, P)`. The
sequence is stationary if the shift by one sample preserves its law, and ergodic if the shift is
ergodic for its law. `p n` is the joint density of the `n` successive samples
`X 0, …, X (n - 1)`; the entropy per sample (per degree of freedom) is `H = lim H(p n) / n`.

A sequence of independent centred Gaussian samples of variance `N` has entropy `log √(2πeN)` per
sample, the largest entropy per sample of any stationary sequence of power `E X₀² = N`; so the
entropy power `exp (2H) / (2πe)` of a stationary sequence is at most its power. With `2W`
samples per unit of time, the entropy per unit of time is `2W H`.

## Main definitions

* `InformationTheory.sampleBlock`, `InformationTheory.sampleLaw`, `InformationTheory.sampleShift`
* `InformationTheory.IsStationarySequence`, `InformationTheory.IsErgodicSequence`
* `InformationTheory.HasBlockDensities`, `InformationTheory.HasDiffEntropyRate`

## Main statements

* `InformationTheory.hasBlockDensities_of_iIndepFun_gaussian`,
  `InformationTheory.diffEntropy_prod_gaussianPDFReal`,
  `InformationTheory.hasDiffEntropyRate_prod_gaussianPDFReal`: independent Gaussian samples.
* `InformationTheory.HasDiffEntropyRate.le_log_sqrt`,
  `InformationTheory.HasDiffEntropyRate.entropyPowerOf_le`: maximum entropy for a given power.
* `InformationTheory.HasDiffEntropyRate.tendsto_div_time`: the entropy per unit of time.
-/

@[expose] public section

open MeasureTheory Real ProbabilityTheory Filter Topology

namespace InformationTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The vector `(X 0, …, X (n - 1))` of `n` successive samples. -/
def sampleBlock (X : ℤ → Ω → ℝ) (n : ℕ) (ω : Ω) : Fin n → ℝ :=
  fun i ↦ X ((i : ℕ) : ℤ) ω

/-- The law of the sequence of samples, a measure on `ℤ → ℝ`. -/
noncomputable def sampleLaw (X : ℤ → Ω → ℝ) (P : Measure Ω) : Measure (ℤ → ℝ) :=
  P.map fun ω k ↦ X k ω

/-- The shift by one sample. -/
def sampleShift (x : ℤ → ℝ) : ℤ → ℝ :=
  fun k ↦ x (k + 1)

/-- The sequence of samples is stationary: the shift by one sample preserves its law. -/
def IsStationarySequence (X : ℤ → Ω → ℝ) (P : Measure Ω) : Prop :=
  MeasurePreserving sampleShift (sampleLaw X P) (sampleLaw X P)

/-- The sequence of samples is ergodic: the shift by one sample is ergodic for its law. -/
def IsErgodicSequence (X : ℤ → Ω → ℝ) (P : Measure Ω) : Prop :=
  Ergodic sampleShift (sampleLaw X P)

/-- `p n` is a joint density of the `n` successive samples `X 0, …, X (n - 1)`, for every `n`. -/
def HasBlockDensities (X : ℤ → Ω → ℝ) (P : Measure Ω) (p : (n : ℕ) → (Fin n → ℝ) → ℝ) :
    Prop :=
  ∀ n, (∀ x, 0 ≤ p n x) ∧
    P.map (sampleBlock X n) = volume.withDensity fun x ↦ ENNReal.ofReal (p n x)

/-- The entropy per sample of the densities `p n` of `n` successive samples is `H`:
`H(p n) / n → H`. -/
def HasDiffEntropyRate (p : (n : ℕ) → (Fin n → ℝ) → ℝ) (H : ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ diffEntropy (p n) / n) atTop (𝓝 H)

variable {P : Measure Ω} [IsProbabilityMeasure P]

section Gaussian

/-- Independent centred Gaussian samples of variance `N` have the product densities. -/
theorem hasBlockDensities_of_iIndepFun_gaussian {X : ℤ → Ω → ℝ} {N : ℝ} (hN : 0 < N)
    (hX : ∀ k, Measurable (X k)) (hind : iIndepFun X P)
    (hlaw : ∀ k, HasLaw (X k) (gaussianReal 0 N.toNNReal) P) :
    HasBlockDensities X P fun _ x ↦ ∏ i, gaussianPDFReal 0 N.toNNReal (x i) := by
  sorry

/-- The product of `n` centred Gaussian densities of variance `N` has entropy
`n log √(2πeN)`. -/
theorem diffEntropy_prod_gaussianPDFReal (n : ℕ) {N : ℝ} (hN : 0 < N) :
    diffEntropy (fun x : Fin n → ℝ ↦ ∏ i, gaussianPDFReal 0 N.toNNReal (x i)) =
      n * log √(2 * π * exp 1 * N) := by
  sorry

/-- Independent centred Gaussian samples of variance `N` have the entropy `log √(2πeN)` per
sample. -/
theorem hasDiffEntropyRate_prod_gaussianPDFReal {N : ℝ} (hN : 0 < N) :
    HasDiffEntropyRate (fun _ x ↦ ∏ i, gaussianPDFReal 0 N.toNNReal (x i))
      (log √(2 * π * exp 1 * N)) := by
  sorry

end Gaussian

section Power

variable {X : ℤ → Ω → ℝ} {p : (n : ℕ) → (Fin n → ℝ) → ℝ} {H : ℝ}

/-- A stationary sequence of power `E X₀² = N` has entropy at most `log √(2πeN)` per sample, the
entropy of independent Gaussian samples of variance `N`. -/
theorem HasDiffEntropyRate.le_log_sqrt (hH : HasDiffEntropyRate p H)
    (hX : ∀ k, Measurable (X k)) (hstat : IsStationarySequence X P) (hp : HasBlockDensities X P p)
    (hint : ∀ n, Integrable fun x ↦ negMulLog (p n x))
    (h₂ : Integrable (fun ω ↦ X 0 ω ^ 2) P) :
    H ≤ log √(2 * π * exp 1 * ∫ ω, X 0 ω ^ 2 ∂P) := by
  sorry

/-- The entropy power `exp (2H) / (2πe)` of a stationary sequence is at most its power
`E X₀²`. -/
theorem HasDiffEntropyRate.entropyPowerOf_le (hH : HasDiffEntropyRate p H)
    (hX : ∀ k, Measurable (X k)) (hstat : IsStationarySequence X P) (hp : HasBlockDensities X P p)
    (hint : ∀ n, Integrable fun x ↦ negMulLog (p n x))
    (h₂ : Integrable (fun ω ↦ X 0 ω ^ 2) P) :
    entropyPowerOf H ≤ ∫ ω, X 0 ω ^ 2 ∂P := by
  sorry

end Power

/-- With `2W` samples per unit of time, the entropy of the samples in a time `T`, divided by
`T`, tends to `2W H`. -/
theorem HasDiffEntropyRate.tendsto_div_time {p : (n : ℕ) → (Fin n → ℝ) → ℝ} {H : ℝ}
    (hH : HasDiffEntropyRate p H) {W : ℝ} (hW : 0 < W) :
    Tendsto (fun T : ℝ ↦ diffEntropy (p ⌊2 * W * T⌋₊) / T) atTop (𝓝 (2 * W * H)) := by
  sorry

end InformationTheory
