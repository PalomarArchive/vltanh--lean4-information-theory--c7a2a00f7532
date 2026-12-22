module

public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn

/-!
# Challenge: the entropy power inequality

The entropy power of a random vector of `ℝⁿ` is the variance of the white Gaussian noise that has
the same entropy. The entropy power inequality says that the entropy power of a sum of two
independent vectors is at least the sum of their entropy powers. The entry proves it for vectors
and, for each sample, for stationary sequences, with the case of equality for normal laws. It also
proves the two facts on normal laws that go with it: they have the largest entropy for given
covariances, and a normal law is the convolution of normal laws only. The sources of the results are

* C. E. Shannon, *A mathematical theory of communication*, Bell System Tech. J. 27 (1948), 623–656:
  the statement of the inequality, the maximum entropy of normal laws;
* A. J. Stam, *Some inequalities satisfied by the quantities of information of Fisher and Shannon*,
  Inform. and Control 2 (1959), 101–112, and N. M. Blachman, *The convolution inequality for entropy
  powers*, IEEE Trans. Inform. Theory 11 (1965), 267–271: the first proofs of the inequality;
* O. Rioul, *Yet another proof of the entropy power inequality*, IEEE Trans. Inform. Theory 63
  (2017), 3595–3599: the proof that is formalized;
* H. Cramér, *Über eine Eigenschaft der normalen Verteilungsfunktion*, Math. Z. 41 (1936), 405–414:
  the decomposition of normal laws.

## Conventions

* A random vector is given by its law, a probability measure on `EuclideanSpace ℝ (Fin n)`; the law
  of the sum of two independent vectors is the convolution `μ ∗ ν`. `multivariateGaussian m S` is
  Mathlib's normal law of mean `m` and covariance matrix `S`.
* `entropy μ` is the differential entropy in nats, minus the mean of the logarithm of the density.
  `HasFiniteEntropy μ` says that `μ` has a density with respect to Lebesgue measure and that the
  mean exists and is finite. `entropy_withDensity` gives both in terms of a density.
* `MemLp id 2 μ` says that the vector has a finite mean square norm.
* A random sequence is a family `X k` of real random variables, `k ∈ ℤ`. It is stationary if the
  sequence `X (k + 1)` has the same law. Its entropy for each sample is the limit of the entropy of
  `n` successive samples divided by `n`.

## Statements

* `entropy_withDensity`, `entropy_uniform`, `entropy_multivariateGaussian`,
  `entropyPower_multivariateGaussian`: the entropy of a law given by a density, and known values,
  which test the definitions.
* `entropy_le_of_covMatrix`, `entropyPower_le`: the maximum of the entropy for given covariances,
  attained by the normal law alone, and the bound of the entropy power by the mean square.
* `entropyPower_add_le`: the entropy power inequality.
* `entropyPower_add_eq_iff`: its case of equality for two normal laws.
* `exists_hasEntropyRate_add`: the inequality for stationary sequences; the sum has an entropy for
  each sample.
* `isGaussian_conv_iff`: Cramér's theorem, in a separable normed space of any dimension.

The definitions are those of `palomar/EntropyPowerInequality/Defs.lean`, copied by
`scripts/sync_challenge_defs.py`; the theorems are proved in
`palomar/EntropyPowerInequality/Solution.lean`.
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

namespace EntropyPowerInequalityChallenge

open EntropyPowerInequality

/-- The entropy of the law of density `f` is `-∫ f log f`, and it is finite exactly when this
integral converges. -/
theorem entropy_withDensity {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hfi : Integrable f) (hf1 : ∫ x, f x = 1) :
    entropy (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) = -∫ x, f x * log (f x) ∧
      (HasFiniteEntropy (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) ↔
        Integrable fun x ↦ f x * log (f x)) := by
  sorry

/-- The entropy of the uniform law on a set of finite positive volume is the logarithm of the
volume. -/
theorem entropy_uniform {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s)
    (h0 : volume s ≠ 0) (htop : volume s ≠ ⊤) :
    HasFiniteEntropy volume[|s] ∧ entropy volume[|s] = log (volume.real s) := by
  sorry

/-- The entropy of the normal law of covariance matrix `S` is `(1/2) log ((2πe)ⁿ det S)`. -/
theorem entropy_multivariateGaussian {n : ℕ} (m : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    HasFiniteEntropy (multivariateGaussian m S) ∧
      entropy (multivariateGaussian m S) = 1 / 2 * log ((2 * π * exp 1) ^ n * S.det) := by
  sorry

/-- The entropy power of the normal law of covariance matrix `S` is `(det S)^{1/n}`. For `S = v I`,
that is for independent coordinates of variance `v`, it is `v`. -/
theorem entropyPower_multivariateGaussian {n : ℕ} (hn : 0 < n) (m : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    entropyPower (multivariateGaussian m S) = S.det ^ (1 / n : ℝ) := by
  sorry

/-- **The normal law has the largest entropy for its covariances.** Let `μ` be a law with a finite
entropy and a finite mean square. Its covariance matrix `S` is positive definite, its entropy is at
most that of a normal law with the covariance matrix `S`, and the two are equal only when `μ` is
normal. -/
theorem entropy_le_of_covMatrix {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hμ : HasFiniteEntropy μ) (h2 : MemLp id 2 μ) :
    (covMatrix μ).PosDef ∧
      entropy μ ≤ 1 / 2 * log ((2 * π * exp 1) ^ n * (covMatrix μ).det) ∧
      (entropy μ = 1 / 2 * log ((2 * π * exp 1) ^ n * (covMatrix μ).det) ↔
        μ = multivariateGaussian (∫ x, x ∂μ) (covMatrix μ)) := by
  sorry

/-- The entropy power is at most the mean square distance to any point `c`, divided by the number
of coordinates. For the mean `c`, it is at most the average of the variances of the coordinates. -/
theorem entropyPower_le {n : ℕ} (hn : 0 < n) {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hμ : HasFiniteEntropy μ) (h2 : MemLp id 2 μ)
    (c : EuclideanSpace ℝ (Fin n)) :
    entropyPower μ ≤ (∫ x, ‖x - c‖ ^ 2 ∂μ) / n := by
  sorry

/-- **The entropy power inequality.** For two independent vectors with finite entropies and finite
mean squares, the sum has a finite entropy, and its entropy power is at least the sum of the two
entropy powers. -/
theorem entropyPower_add_le {n : ℕ} (hn : 0 < n) {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : HasFiniteEntropy μ)
    (hν : HasFiniteEntropy ν) (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) :
    HasFiniteEntropy (μ ∗ ν) ∧ entropyPower μ + entropyPower ν ≤ entropyPower (μ ∗ ν) := by
  sorry

/-- Two independent normal vectors give equality in the entropy power inequality exactly when their
covariance matrices are proportional. -/
theorem entropyPower_add_eq_iff {n : ℕ} (hn : 0 < n) (m m' : EuclideanSpace ℝ (Fin n))
    {S T : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (hT : T.PosDef) :
    entropyPower (multivariateGaussian m S) + entropyPower (multivariateGaussian m' T) =
        entropyPower (multivariateGaussian m S ∗ multivariateGaussian m' T) ↔
      ∃ K : ℝ, 0 < K ∧ S = K • T := by
  sorry

/-- **The entropy power inequality for stationary sequences.** Let `X` and `Y` be independent
stationary sequences of finite variance, with the entropies `h₁` and `h₂` for each sample. Their sum
has an entropy `h` for each sample, and the entropy powers, here without the common factor
`1 / (2πe)`, satisfy the same inequality. -/
theorem exists_hasEntropyRate_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℤ → Ω → ℝ} {h₁ h₂ : ℝ} (hX : ∀ k, Measurable (X k))
    (hY : ∀ k, Measurable (Y k)) (hXs : IsStationary X P) (hYs : IsStationary Y P)
    (hXY : IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ Y k ω) P)
    (hX2 : MemLp (X 0) 2 P) (hY2 : MemLp (Y 0) 2 P)
    (h₁X : HasEntropyRate X P h₁) (h₂Y : HasEntropyRate Y P h₂) :
    ∃ h, HasEntropyRate (fun k ω ↦ X k ω + Y k ω) P h ∧
      exp (2 * h₁) + exp (2 * h₂) ≤ exp (2 * h) := by
  sorry

/-- **Cramér's theorem.** In a separable normed space, the sum of two independent vectors is normal
exactly when both are normal. A normal law may be degenerate: a point mass is normal. -/
theorem isGaussian_conv_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsGaussian (μ ∗ ν) ↔ IsGaussian μ ∧ IsGaussian ν := by
  sorry

end EntropyPowerInequalityChallenge
