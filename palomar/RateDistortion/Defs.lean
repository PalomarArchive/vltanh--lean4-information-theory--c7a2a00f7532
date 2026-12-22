module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.UniformOn

/-!
# The definitions of the entry `RateDistortion`

The mutual information and the mean distance of a system of transmission, the rate of a source for a
fidelity, and the rate for each sample of a source of sequences, stated with Mathlib alone.
`palomar/RateDistortion/Challenge.lean` holds a copy of the marked block, kept in sync by
`scripts/sync_challenge_defs.py`; `palomar/RateDistortion/Solution.lean` relates these definitions
to those of the library.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

-- BEGIN SHARED DEFINITIONS: rate

namespace RateDistortion

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The mutual information of the message `x`, of law `μ`, and the recovered message `y`, of law
`κ x` given `x`: the Kullback–Leibler divergence of their joint law from the product of the two
marginal laws, in `[0, ∞]`. -/
noncomputable def mutualInfo (μ : Measure α) (κ : Kernel α β) : ℝ≥0∞ :=
  InformationTheory.klDiv (μ ⊗ₘ κ) (μ.prod (κ ∘ₘ μ))

/-- The mean distance of the message and the recovered message, in `[0, ∞]`. -/
noncomputable def distortion (μ : Measure α) (κ : Kernel α β) (d : α → β → ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ z, d z.1 z.2 ∂(μ ⊗ₘ κ)

/-- The rate of the source `μ` for the mean distance `D`: the greatest lower bound of the mutual
information over the systems of transmission (the Markov kernels) of mean distance at most `D`. -/
noncomputable def rate (μ : Measure α) (d : α → β → ℝ≥0) (D : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (κ : Kernel α β) (_ : IsMarkovKernel κ) (_ : distortion μ κ d ≤ D), mutualInfo μ κ

/-- The distance of two blocks of `n` samples: the average of the distances of the samples. -/
noncomputable def blockDist (d : ℝ → ℝ → ℝ≥0) (n : ℕ) (x y : Fin n → ℝ) : ℝ≥0 :=
  (∑ i, d (x i) (y i)) / n

/-- The square of the difference of two samples. Its `blockDist` is the mean square error. -/
def sqDist (a b : ℝ) : ℝ≥0 := ‖a - b‖₊ ^ 2

/-- The law of the samples at the times `0, …, n - 1` of a random sequence of law `μ`. -/
noncomputable def blockLaw (μ : Measure (ℤ → ℝ)) (n : ℕ) : Measure (Fin n → ℝ) :=
  μ.map fun x i ↦ x i

/-- The shift of a sequence by one unit of time. -/
def shift (x : ℤ → ℝ) : ℤ → ℝ := fun k ↦ x (k + 1)

/-- The rate for each sample of the source of sequences `μ`: the greatest lower bound, over the
lengths `n ≥ 1`, of the rate of the blocks of `n` samples divided by `n`. -/
noncomputable def sourceRate (μ : Measure (ℤ → ℝ)) (d : ℝ → ℝ → ℝ≥0) (D : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (_ : 0 < n), rate (blockLaw μ n) (blockDist d n) D / n

end RateDistortion

-- END SHARED DEFINITIONS: rate
