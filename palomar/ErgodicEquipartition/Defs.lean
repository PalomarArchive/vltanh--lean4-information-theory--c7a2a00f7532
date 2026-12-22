module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Moments.Covariance

/-!
# The definitions of the entry `ErgodicEquipartition`

The blocks of the values of a random variable along the orbits of a measure-preserving map, their
laws, the entropy of the blocks for each value, and the filters of a sequence, stated with Mathlib
alone. `palomar/ErgodicEquipartition/Challenge.lean` holds a copy of the marked block, kept in sync
by `scripts/sync_challenge_defs.py`; `palomar/ErgodicEquipartition/Solution.lean` relates these
definitions to those of the library.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Real

-- BEGIN SHARED DEFINITIONS: equipartition

namespace ErgodicEquipartition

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

variable {Ω E : Type*}

/-- The values `x ω, x (T ω), …, x (T^(n-1) ω)` of `x` at the first `n` points of the orbit of `ω`
under the map `T`. -/
def block (T : Ω → Ω) (x : Ω → E) (n : ℕ) (ω : Ω) : Fin n → E := fun i ↦ x (T^[i] ω)

variable [MeasurableSpace Ω]

/-- The law of the block of `n` values. -/
noncomputable def blockLaw [MeasurableSpace E] (T : Ω → Ω) (x : Ω → E) (μ : Measure Ω) (n : ℕ) :
    Measure (Fin n → E) :=
  μ.map (block T x n)

/-- The sequence `x (T^k ω)` has the entropy `h` for each sample: every block has a finite entropy,
and the entropy of `n` samples divided by `n` tends to `h`. -/
def HasEntropyRate (T : Ω → Ω) (x : Ω → ℝ) (μ : Measure Ω) (h : ℝ) : Prop :=
  (∀ n, HasFiniteEntropy (blockLaw T x μ n)) ∧
    Tendsto (fun n : ℕ ↦ entropy (blockLaw T x μ n) / n) atTop (𝓝 h)

/-- The matrix of the covariances of `n` successive samples of a sequence of spectral density `S`:
the entry at `i, j` is `∫ S(ν) cos (2π(i - j)ν) dν` over `[-1/2, 1/2]`. -/
noncomputable def toeplitz (S : ℝ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∫ ν in (-1 / 2 : ℝ)..(1 / 2), S ν * cos (2 * π * ((i : ℝ) - j) * ν)

/-- The response of a filter at the time `j` to a unit impulse at the time `0`: the Fourier
coefficient `∫ R(ν) e^{2πijν} dν` over `[-1/2, 1/2]` of its frequency response `R`. It is real when
`R (-ν)` is the conjugate of `R ν`. -/
noncomputable def impulseResponse (R : ℝ → ℂ) (j : ℤ) : ℝ :=
  (∫ ν in (-1 / 2 : ℝ)..(1 / 2), R ν * Complex.exp (2 * π * Complex.I * j * ν)).re

/-- `z` is the output at the time `0` of the filter of frequency response `R` for the input
`x (T^k ω)`: the sums `∑_{|j| ≤ M} r j * x (T^(-j) ω)`, with `r` the impulse response, tend to `z`
in the mean square. The output at the time `k` is then `z (T^k ω)`. -/
def IsFilterOutput (T : Equiv.Perm Ω) (R : ℝ → ℂ) (x z : Ω → ℝ) (μ : Measure Ω) : Prop :=
  Tendsto (fun M : ℕ ↦ eLpNorm (fun ω ↦
    ∑ j ∈ Finset.Icc (-(M : ℤ)) M, impulseResponse R j * x ((T ^ (-j)) ω) - z ω) 2 μ)
    atTop (𝓝 0)

end ErgodicEquipartition

-- END SHARED DEFINITIONS: equipartition
