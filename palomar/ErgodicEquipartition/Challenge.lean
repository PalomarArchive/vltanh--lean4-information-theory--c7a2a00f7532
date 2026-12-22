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
# Challenge: equipartition and the entropy of stationary sequences

Let `T` be a map that preserves a probability measure `μ`, and `x` a random variable. The values
`x ω, x (T ω), x (T² ω), …` form a stationary sequence, and every stationary sequence is of this
form. For a long block of an ergodic sequence, the logarithm of the probability of the block, or of
its density, divided by the length, is near to a constant: minus the entropy for each sample. The
entry proves this equipartition for letters of a finite alphabet and for real samples, and the
pointwise ergodic theorem on which it rests. It also gives the entropy of a normal sequence with a
spectral density, and the change of the entropy by a filter. The sources of the results are

* G. D. Birkhoff, *Proof of the ergodic theorem*, Proc. Nat. Acad. Sci. USA 17 (1931), 656–660, and
  A. Khinchin, *Zu Birkhoffs Lösung des Ergodenproblems*, Math. Ann. 107 (1932), 485–488: the
  ergodic theorem for maps and for flows;
* C. E. Shannon, *A mathematical theory of communication*, Bell System Tech. J. 27 (1948), 379–423,
  623–656, for equipartition and the change of the entropy by a filter, and B. McMillan, *The basic
  theorems of information theory*, Ann. Math. Statist. 24 (1953), 196–219, for equipartition;
* S.-T. C. Moy, *Generalizations of Shannon–McMillan theorem*, Pacific J. Math. 11 (1961), 705–714,
  and A. R. Barron, *The strong ergodic theorem for densities: generalized Shannon–McMillan–Breiman
  theorem*, Ann. Probab. 13 (1985), 1292–1303: equipartition for densities, in the mean and almost
  surely;
* G. Szegő, *Beiträge zur Theorie der Toeplitzschen Formen*, Math. Z. 6 (1920), 167–202: the
  determinants of Toeplitz matrices.

## Conventions

* `block T x n ω` is the block of the `n` values `x (T^k ω)`, `k < n`, and `blockLaw T x μ n` is its
  law, a measure on `Fin n → ℝ`, or on `Fin n → A` for the letters of an alphabet `A`.
* `entropy` is the differential entropy in nats, minus the mean of the logarithm `llr μ volume` of
  the density. `HasFiniteEntropy` says that the density exists and that the mean is finite.
  `HasEntropyRate T x μ h` says that this holds for the blocks and that their entropy divided by the
  length tends to `h`, the entropy rate, which may be negative.
* Frequencies are in cycles for each unit of time, in `(-1/2, 1/2]`. In Lean `log 0 = 0`; so a
  theorem on the integral of `log (S ν)` or of `log ‖R ν‖` assumes `S` or `R` nonzero almost
  everywhere.
* A filter is given by its frequency response `R`, square integrable, with `R (-ν)` the conjugate of
  `R ν`, so that it takes real sequences to real sequences. Its output depends on the input at all
  times, so `T` is then invertible.

## Statements

* `tendsto_birkhoffAverage`, `tendsto_flowAverage`: the pointwise ergodic theorem.
* `integral_neg_log_blockLaw`, `tendsto_neg_log_blockLaw`: equipartition for letters, in the mean.
* `entropy_withDensity`, `hasEntropyRate_of_iIndepFun`: the entropy of a law given by a density, and
  that of independent samples, which test the definitions.
* `tendsto_neg_llr_blockLaw`, `ae_tendsto_neg_llr_blockLaw`: equipartition for densities, in the
  mean for any stationary sequence, and almost surely for an ergodic one.
* `tendsto_log_det_toeplitz`, `hasEntropyRate_of_isGaussianProcess`: Szegő's theorem, and the
  entropy of a normal sequence with a spectral density.
* `isFilterOutput_tsum`: a filter with a summable impulse response is a convolution.
* `hasEntropyRate_of_isFilterOutput`, `tendsto_entropy_atBot_of_isFilterOutput`: a filter adds the
  mean of the logarithm of its gain to the entropy, also when this mean is `-∞`.

The definitions are those of `palomar/ErgodicEquipartition/Defs.lean`, copied by
`scripts/sync_challenge_defs.py`; the theorems are proved in
`palomar/ErgodicEquipartition/Solution.lean`.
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

namespace ErgodicEquipartitionChallenge

open ErgodicEquipartition

section Systems

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω}

/-- **The pointwise ergodic theorem.** For an ergodic map, the averages of an integrable function
along almost every orbit tend to its mean. -/
theorem tendsto_birkhoffAverage (hT : Ergodic T μ) {φ : Ω → ℝ} (hφ : Integrable φ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T φ n ω) atTop (𝓝 (∫ ω, φ ω ∂μ)) := by
  sorry

/-- **The pointwise ergodic theorem for flows.** Here `S t` moves the points by the time `t`, each
`S t` preserves `μ`, and a set that every `S t` leaves invariant, up to a null set, has the measure
`0` or `1`. -/
theorem tendsto_flowAverage {S : ℝ → Ω → Ω} (hS : Measurable (Function.uncurry S))
    (hS0 : ∀ ω, S 0 ω = ω) (hSadd : ∀ s t ω, S (s + t) ω = S s (S t ω))
    (hμ : ∀ t, MeasurePreserving (S t) μ μ)
    (hinv : ∀ A, MeasurableSet A → (∀ t, S t ⁻¹' A =ᵐ[μ] A) → μ A = 0 ∨ μ A = 1)
    {φ : Ω → ℝ} (hφ : Integrable φ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun a : ℝ ↦ a⁻¹ * ∫ t in (0 : ℝ)..a, φ (S t ω)) atTop
      (𝓝 (∫ ω, φ ω ∂μ)) := by
  sorry

/-- For letters of a finite alphabet, the mean of minus the logarithm of the probability of the
block is Shannon's entropy `-∑ P(w) log P(w)` of the law of the block. -/
theorem integral_neg_log_blockLaw {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (hT : MeasurePreserving T μ μ) {a : Ω → A} (ha : Measurable a)
    (n : ℕ) :
    ∫ ω, -log ((blockLaw T a μ n).real {block T a n ω}) ∂μ =
      ∑ w, negMulLog ((blockLaw T a μ n).real {w}) := by
  sorry

/-- **Equipartition for letters** (Shannon, McMillan). For a stationary sequence of letters of a
finite alphabet, the entropy of a block for each letter has a limit `h`. Minus the logarithm of the
probability of the block that occurs, divided by its length, converges in the mean to an invariant
function `G` of mean `h`. For an ergodic sequence `G` is the constant `h`. -/
theorem tendsto_neg_log_blockLaw {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (hT : MeasurePreserving T μ μ) {a : Ω → A} (ha : Measurable a) :
    ∃ (h : ℝ) (G : Ω → ℝ),
      Tendsto (fun n : ℕ ↦ (∑ w, negMulLog ((blockLaw T a μ n).real {w})) / n) atTop (𝓝 h) ∧
      Integrable G μ ∧ G ∘ T =ᵐ[μ] G ∧ ∫ ω, G ω ∂μ = h ∧
      Tendsto (fun n : ℕ ↦ ∫ ω, |-log ((blockLaw T a μ n).real {block T a n ω}) / n - G ω| ∂μ)
        atTop (𝓝 0) ∧
      (Ergodic T μ → G =ᵐ[μ] fun _ ↦ h) := by
  sorry

/-- The entropy of the law of density `f` is `-∫ f log f`, and it is finite exactly when this
integral converges. -/
theorem entropy_withDensity {E : Type*} [MeasureSpace E] [SigmaFinite (volume : Measure E)]
    {f : E → ℝ} (hf : ∀ y, 0 ≤ f y) (hfi : Integrable f) (hf1 : ∫ y, f y = 1) :
    entropy (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) = -∫ y, f y * log (f y) ∧
      (HasFiniteEntropy (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) ↔
        Integrable fun y ↦ f y * log (f y)) := by
  sorry

variable {x : Ω → ℝ} {h : ℝ}

/-- For independent samples, the entropy for each sample is the entropy of one sample. -/
theorem hasEntropyRate_of_iIndepFun (hT : MeasurePreserving T μ μ) (hx : Measurable x)
    (hind : iIndepFun (fun (k : ℕ) ω ↦ x (T^[k] ω)) μ) (hent : HasFiniteEntropy (μ.map x)) :
    HasEntropyRate T x μ (entropy (μ.map x)) := by
  sorry

/-- **Equipartition for densities, in the mean.** For a stationary sequence of real samples with
the entropy `h` for each sample, minus the logarithm of the density of the block that occurs,
divided by its length, converges in the mean to an invariant function of mean `h`. -/
theorem tendsto_neg_llr_blockLaw (hT : MeasurePreserving T μ μ) (hx : Measurable x)
    (hh : HasEntropyRate T x μ h) :
    ∃ G : Ω → ℝ, Integrable G μ ∧ G ∘ T =ᵐ[μ] G ∧ ∫ ω, G ω ∂μ = h ∧
      Tendsto (fun n : ℕ ↦ ∫ ω, |-llr (blockLaw T x μ n) volume (block T x n ω) / n - G ω| ∂μ)
        atTop (𝓝 0) := by
  sorry

/-- **Equipartition for densities, almost surely** (Barron). For an ergodic sequence of real samples
with the entropy `h` for each sample, minus the logarithm of the density of the block that occurs,
divided by its length, tends to `h` almost surely. -/
theorem ae_tendsto_neg_llr_blockLaw (hT : Ergodic T μ) (hx : Measurable x)
    (hh : HasEntropyRate T x μ h) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ -llr (blockLaw T x μ n) volume (block T x n ω) / n) atTop
      (𝓝 h) := by
  sorry

end Systems

section Gaussian

variable {S : ℝ → ℝ}

/-- **Szegő's theorem.** Let `S` be an even spectral density, positive almost everywhere, with
`S` and `log S` integrable. The matrices of the covariances are positive definite, and the logarithm
of their determinant, divided by the size, tends to the integral of `log S`. -/
theorem tendsto_log_det_toeplitz (hS0 : ∀ ν, 0 ≤ S ν)
    (hSpos : ∀ᵐ ν ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))), 0 < S ν)
    (hSeven : ∀ ν, S (-ν) = S ν) (hS : IntervalIntegrable S volume (-1 / 2) (1 / 2))
    (hlog : IntervalIntegrable (fun ν ↦ log (S ν)) volume (-1 / 2) (1 / 2)) :
    (∀ n, (toeplitz S n).PosDef) ∧
      Tendsto (fun n : ℕ ↦ log (toeplitz S n).det / n) atTop
        (𝓝 (∫ ν in (-1 / 2 : ℝ)..(1 / 2), log (S ν))) := by
  sorry

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω}
  {x : Ω → ℝ}

/-- **The entropy of a normal sequence with a spectral density.** Let the samples `x (T^k ω)` be
jointly normal, with the covariances `∫ S(ν) cos (2πkν) dν`, `S` as in Szegő's theorem. Their
entropy for each sample is `(1/2) log (2πe) + (1/2) ∫ log S`. For white noise of variance `N`, `S`
is the constant `N` and the entropy is `(1/2) log (2πeN)`. -/
theorem hasEntropyRate_of_isGaussianProcess (hS0 : ∀ ν, 0 ≤ S ν)
    (hSpos : ∀ᵐ ν ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))), 0 < S ν)
    (hSeven : ∀ ν, S (-ν) = S ν) (hS : IntervalIntegrable S volume (-1 / 2) (1 / 2))
    (hlog : IntervalIntegrable (fun ν ↦ log (S ν)) volume (-1 / 2) (1 / 2))
    (hT : MeasurePreserving T μ μ) (hx : Measurable x)
    (hG : IsGaussianProcess (fun (k : ℕ) ω ↦ x (T^[k] ω)) μ)
    (hcov : ∀ k : ℕ, cov[fun ω ↦ x (T^[k] ω), x; μ] =
      ∫ ν in (-1 / 2 : ℝ)..(1 / 2), S ν * cos (2 * π * k * ν)) :
    HasEntropyRate T x μ
      (1 / 2 * log (2 * π * exp 1) + 1 / 2 * ∫ ν in (-1 / 2 : ℝ)..(1 / 2), log (S ν)) := by
  sorry

end Gaussian

section Filter

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {T : Equiv.Perm Ω} {x z : Ω → ℝ} {R : ℝ → ℂ} {h : ℝ}

/-- Let `r` be summable and `R ν = ∑ r j e^{-2πijν}`. Then `r` is the impulse response of `R`, and
the output of the filter is the convolution `∑ r j x (T^(-j) ω)`. -/
theorem isFilterOutput_tsum (hT : MeasurePreserving T μ μ) (hT' : Measurable T.symm)
    (hx : Measurable x) (hx2 : MemLp x 2 μ) {r : ℤ → ℝ} (hr : Summable r)
    (hR : ∀ ν, R ν = ∑' j : ℤ, (r j : ℂ) * Complex.exp (-(2 * π * Complex.I * j * ν))) :
    (∀ j, impulseResponse R j = r j) ∧
      IsFilterOutput T R x (fun ω ↦ ∑' j : ℤ, r j * x ((T ^ (-j)) ω)) μ := by
  sorry

/-- **The entropy of the output of a filter.** Let `x (T^k ω)` be a stationary sequence of finite
variance with the entropy `h` for each sample, and `R` the frequency response of a filter, square
integrable, nonzero almost everywhere, with `log ‖R‖` integrable. The blocks of the output have a
finite entropy, and the output has the entropy `h + ∫ log ‖R ν‖ dν` for each sample. -/
theorem hasEntropyRate_of_isFilterOutput (hT : MeasurePreserving T μ μ) (hT' : Measurable T.symm)
    (hx : Measurable x) (hx2 : MemLp x 2 μ) (hz : Measurable z)
    (hR : MemLp R 2 (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))))
    (hRconj : ∀ ν, R (-ν) = (starRingEnd ℂ) (R ν))
    (hR0 : ∀ᵐ ν ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))), R ν ≠ 0)
    (hlog : IntervalIntegrable (fun ν ↦ log ‖R ν‖) volume (-1 / 2) (1 / 2))
    (hout : IsFilterOutput T R x z μ) (hh : HasEntropyRate T x μ h) :
    HasEntropyRate T z μ (h + ∫ ν in (-1 / 2 : ℝ)..(1 / 2), log ‖R ν‖) := by
  sorry

/-- When the filter stops a set of frequencies of positive measure, or when `log ‖R‖` is not
integrable, and the blocks of the output have a finite entropy, this entropy divided by the length
tends to `-∞`. -/
theorem tendsto_entropy_atBot_of_isFilterOutput (hT : MeasurePreserving T μ μ)
    (hT' : Measurable T.symm) (hx : Measurable x) (hx2 : MemLp x 2 μ) (hz : Measurable z)
    (hR : MemLp R 2 (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))))
    (hRconj : ∀ ν, R (-ν) = (starRingEnd ℂ) (R ν))
    (hR0 : ¬((∀ᵐ ν ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))), R ν ≠ 0) ∧
      IntervalIntegrable (fun ν ↦ log ‖R ν‖) volume (-1 / 2) (1 / 2)))
    (hout : IsFilterOutput T R x z μ) (hent : ∀ n, HasFiniteEntropy (blockLaw T z μ n)) :
    Tendsto (fun n : ℕ ↦ entropy (blockLaw T z μ n) / n) atTop atBot := by
  sorry

end Filter

end ErgodicEquipartitionChallenge
