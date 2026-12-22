module

public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn

/-!
# The definitions of the entry `EntropyPowerInequality`

The differential entropy of a law, its entropy power, and the entropy per sample of a stationary
sequence, stated with Mathlib alone. `palomar/EntropyPowerInequality/Challenge.lean` holds a copy of
the marked block, kept in sync by `scripts/sync_challenge_defs.py`;
`palomar/EntropyPowerInequality/Solution.lean` relates these definitions to those of the library.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Real

-- BEGIN SHARED DEFINITIONS: entropyPower

namespace EntropyPowerInequality

/-- The law `μ` has a density, and a finite entropy: the logarithm of the density is integrable
for `μ`. -/
structure HasFiniteEntropy {E : Type*} [MeasureSpace E] (μ : Measure E) : Prop where
  absolutelyContinuous : μ ≪ volume
  integrable : Integrable (llr μ volume) μ

/-- The differential entropy of the law `μ`: minus the mean, for `μ`, of the logarithm of the
density of `μ` (`llr μ volume` is the logarithm of `dμ / d volume`). It is meaningful when
`HasFiniteEntropy μ` holds. -/
noncomputable def entropy {E : Type*} [MeasureSpace E] (μ : Measure E) : ℝ :=
  -∫ x, llr μ volume x ∂μ

/-- The entropy power of a law on `ℝⁿ`: `exp (2 h / n) / (2πe)`, with `h` its entropy. -/
noncomputable def entropyPower {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n))) : ℝ :=
  exp (2 * entropy μ / n) / (2 * π * exp 1)

/-- The matrix of the covariances of the coordinates of a random vector of law `μ`. -/
noncomputable def covMatrix {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ cov[fun x ↦ x i, fun x ↦ x j; μ]

section Sequences

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The law of the samples `X 0, …, X (n - 1)` of a random sequence. -/
noncomputable def blockLaw (X : ℤ → Ω → ℝ) (P : Measure Ω) (n : ℕ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  P.map fun ω ↦ WithLp.toLp 2 fun i ↦ X i ω

/-- The sequence is stationary: the sequence moved by one unit of time has the same law. -/
def IsStationary (X : ℤ → Ω → ℝ) (P : Measure Ω) : Prop :=
  P.map (fun ω k ↦ X (k + 1) ω) = P.map fun ω k ↦ X k ω

/-- The sequence has the entropy `h` for each sample: every block of samples has a finite entropy,
and the entropy of `n` samples divided by `n` tends to `h`. -/
def HasEntropyRate (X : ℤ → Ω → ℝ) (P : Measure Ω) (h : ℝ) : Prop :=
  (∀ n, HasFiniteEntropy (blockLaw X P n)) ∧
    Tendsto (fun n : ℕ ↦ entropy (blockLaw X P n) / n) atTop (𝓝 h)

end Sequences

end EntropyPowerInequality

-- END SHARED DEFINITIONS: entropyPower
