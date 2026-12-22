module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.UniformOn

/-!
# Challenge: the rate of a source for a fidelity criterion

A message `x` with a continuous law cannot be sent exactly at a finite rate. How many bits, or here
nats, are needed to recover it with a mean distance at most `D`? The answer is the least mutual
information of the message and the recovered message, over all the systems that keep the mean
distance at most `D`. The entry proves this for stationary ergodic sources of real samples, gives
the rate of white Gaussian noise and bounds for the other sources, and describes the systems that
attain the rate. The sources of the results are

* C. E. Shannon, *A mathematical theory of communication*, Bell System Tech. J. 27 (1948), 623–656,
  and *Coding theorems for a discrete source with a fidelity criterion*, IRE Nat. Conv. Rec. 7
  (1959), part 4, 142–163: the definition of the rate, the coding theorem, white Gaussian noise, the
  bounds by the entropy power and by the power;
* R. G. Gallager, *Information Theory and Reliable Communication*, Wiley, 1968, Section 9.8, and
  T. Berger, *Rate Distortion Theory*, Prentice-Hall, 1971: stationary ergodic sources;
* I. Csiszár, *On an extremum problem of information theory*, Studia Sci. Math. Hungar. 9 (1974),
  57–71: the form of the best systems for general sources.

## Conventions

* A source of one message is a probability measure `μ`. A system of transmission is a Markov kernel
  `κ`: when `x` is sent, the recovered message has the law `κ x`. In Mathlib's notation `μ ⊗ₘ κ` is
  the joint law of the two messages and `κ ∘ₘ μ` the law of the recovered one.
* `mutualInfo μ κ` and `rate μ d D` are in `[0, ∞]` and in nats. The distance `d` has finite
  nonnegative values and need not be symmetric; `distortion μ κ d` is its mean, in `[0, ∞]`.
* A source of sequences is a probability measure `μ` on `ℤ → ℝ`. It is stationary if the shift
  preserves `μ`, and ergodic if moreover the shift is ergodic (`Ergodic shift μ`). `blockLaw μ n` is
  the law of the samples at the times `0, …, n - 1`; the distance of two blocks is the average of
  the distances of the samples.
* `sourceRate μ d D` is the rate for each sample, the greatest lower bound of the rates of the
  blocks divided by their lengths. `tendsto_rate_div` says that it is a limit.
* A code of a block of `N` samples with `M` numbers is a measurable encoder `f` into `Fin M` and a
  decoder `g`.

## Statements

* `rate_convex`: the rate is a convex function of `D`.
* `rate_le_log_of_code`, `sourceRate_le_of_code`: the converse of the coding theorem, for one
  message in any space and for sequences.
* `isMin_iff_exp_form`, `exists_isMin`: the systems that minimize the information plus `s > 0` times
  the mean distance are those whose joint law has a density `B x * exp (-s * d x y)` with respect to
  the product of its marginals, `∫ B x * exp (-s * d x y) dμ x ≤ 1` for every `y`.
* `rate_eq_of_exp_form`, `exp_form_of_rate_eq`: a system of this form attains the rate for its mean
  distance; a system that attains the rate for `D` has this form if the rate is finite for some
  smaller mean distance and strictly smaller for some greater one.
* `tendsto_rate_div`: the rate for each sample of a stationary source is a limit.
* `exists_code`: the coding theorem for a stationary ergodic source.
* `rate_fairDigits_zero`, `rate_whiteNoise`: known values, which test the definitions: `n` fair
  digits without error need `n * log 2`, and white Gaussian noise `n / 2 * log (Q / N)` for `N ≤ Q`.
* `rate_le_of_power`, `le_rate_of_density`: for the mean square error, the bounds of the rate of any
  source by its power and by its entropy.

The definitions are those of `palomar/RateDistortion/Defs.lean`, copied by
`scripts/sync_challenge_defs.py`; the theorems are proved in `palomar/RateDistortion/Solution.lean`.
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

namespace RateDistortionChallenge

open RateDistortion

/-! ### Any source -/

section AnySource

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
  [IsProbabilityMeasure μ] {d : α → β → ℝ≥0}

/-- **The rate is convex** in the mean distance. -/
theorem rate_convex (d : α → β → ℝ≥0) {a b : ℝ≥0∞} (hab : a + b = 1) (D₁ D₂ : ℝ≥0∞) :
    rate μ d (a * D₁ + b * D₂) ≤ a * rate μ d D₁ + b * rate μ d D₂ := by
  sorry

/-- **The converse of the coding theorem**, for one message and in any measurable spaces. If the
message `x` is encoded as one of `M` numbers, `f x`, and recovered as `g (f x)`, with a mean
distance at most `D`, then `log M` is at least the rate for `D`. -/
theorem rate_le_log_of_code (hd : Measurable (Function.uncurry d)) {M : ℕ} {f : α → Fin M}
    (hf : Measurable f) (g : Fin M → β) {D : ℝ≥0∞} (hD : ∫⁻ x, d x (g (f x)) ∂μ ≤ D) :
    rate μ d D ≤ ENNReal.ofReal (Real.log M) := by
  sorry

/-- **The form of the best systems.** A system `κ` minimizes the information plus `s > 0` times the
mean distance if and only if its joint law has a density `B x * exp (-s * d x y)` with respect to
the product of its marginals, with `B > 0` a function of the message alone such that
`∫ B x * exp (-s * d x y) dμ x ≤ 1` for every `y`. -/
theorem isMin_iff_exp_form (hd : Measurable (Function.uncurry d)) {s : ℝ≥0} (hs : 0 < s)
    {κ : Kernel α β} [IsMarkovKernel κ] (hκ : mutualInfo μ κ + s * distortion μ κ d ≠ ⊤) :
    (∀ κ' : Kernel α β, IsMarkovKernel κ' →
        mutualInfo μ κ + s * distortion μ κ d ≤ mutualInfo μ κ' + s * distortion μ κ' d) ↔
      ∃ B : α → ℝ, Measurable B ∧ (∀ x, 0 < B x) ∧
        μ ⊗ₘ κ = (μ.prod (κ ∘ₘ μ)).withDensity
          (fun z ↦ ENNReal.ofReal (B z.1 * Real.exp (-s * d z.1 z.2))) ∧
        ∀ y, ∫⁻ x, ENNReal.ofReal (B x * Real.exp (-s * d x y)) ∂μ ≤ 1 := by
  sorry

/-- **A system of this form is the best at its mean distance**: it attains the rate. Its joint law
may be given with respect to `μ × q` for any probability measure `q`. -/
theorem rate_eq_of_exp_form (hd : Measurable (Function.uncurry d)) {s : ℝ≥0} (hs : 0 < s)
    {κ : Kernel α β} [IsMarkovKernel κ] (hκ : distortion μ κ d ≠ ⊤) {q : Measure β}
    [IsProbabilityMeasure q] {B : α → ℝ} (hB : Measurable B) (hB0 : ∀ x, 0 ≤ B x)
    (hP : μ ⊗ₘ κ = (μ.prod q).withDensity
      fun z ↦ ENNReal.ofReal (B z.1 * Real.exp (-s * d z.1 z.2)))
    (h1 : ∀ y, ∫⁻ x, ENNReal.ofReal (B x * Real.exp (-s * d x y)) ∂μ ≤ 1) :
    rate μ d (distortion μ κ d) = mutualInfo μ κ := by
  sorry

/-- **The systems that attain the rate have this form.** Let `κ` attain the rate for `D`, where the
rate is finite for some smaller mean distance and strictly smaller for some greater one. Then for
some `s > 0` its joint law has the density `B x * exp (-s * d x y)` of `isMin_iff_exp_form`. -/
theorem exp_form_of_rate_eq (hd : Measurable (Function.uncurry d)) {κ : Kernel α β}
    [IsMarkovKernel κ] {D₀ D D₁ : ℝ≥0} (hκ : distortion μ κ d ≤ D)
    (hκD : mutualInfo μ κ = rate μ d D) (h0 : D₀ < D) (h0' : rate μ d D₀ ≠ ⊤) (h1 : D < D₁)
    (h1' : rate μ d D₁ < rate μ d D) :
    ∃ s : ℝ≥0, 0 < s ∧ ∃ B : α → ℝ, Measurable B ∧ (∀ x, 0 < B x) ∧
      μ ⊗ₘ κ = (μ.prod (κ ∘ₘ μ)).withDensity
        (fun z ↦ ENNReal.ofReal (B z.1 * Real.exp (-s * d z.1 z.2))) ∧
      ∀ y, ∫⁻ x, ENNReal.ofReal (B x * Real.exp (-s * d x y)) ∂μ ≤ 1 := by
  sorry

/-- **A best system exists**: for every `s > 0` some system minimizes the information plus `s` times
the mean distance, when the recovered messages form a compact metrizable space and the distance is
continuous in the recovered message. -/
theorem exists_isMin [TopologicalSpace β] [TopologicalSpace.MetrizableSpace β] [BorelSpace β]
    [CompactSpace β] [Nonempty β] (hd : Measurable (Function.uncurry d))
    (hc : ∀ x, Continuous (d x)) {s : ℝ≥0} (hs : 0 < s) :
    ∃ κ : Kernel α β, IsMarkovKernel κ ∧ ∀ κ' : Kernel α β, IsMarkovKernel κ' →
      mutualInfo μ κ + s * distortion μ κ d ≤ mutualInfo μ κ' + s * distortion μ κ' d := by
  sorry

end AnySource

/-! ### Stationary ergodic sources -/

section Sequences

variable {μ : Measure (ℤ → ℝ)} [IsProbabilityMeasure μ] {d : ℝ → ℝ → ℝ≥0}

/-- **The rate for each sample is a limit.** For a stationary source, the rate of the blocks of `n`
samples divided by `n` converges to its greatest lower bound `sourceRate`, if one sample has a
finite rate. -/
theorem tendsto_rate_div (hμ : MeasurePreserving shift μ μ) (hd : Measurable (Function.uncurry d))
    {D : ℝ≥0∞} (h1 : rate (blockLaw μ 1) (blockDist d 1) D ≠ ⊤) :
    Tendsto (fun n : ℕ ↦ rate (blockLaw μ n) (blockDist d n) D / n) atTop
      (𝓝 (sourceRate μ d D)) := by
  sorry

/-- **The source coding theorem with a fidelity criterion.** Let the source be stationary and
ergodic, and the distance continuous, with a number `y₀` at a finite mean distance from a sample.
For `R` above the rate for `D` and `ε > 0`, for all large `N` the blocks of `N` samples can be
encoded as one of at most `exp (N * R)` numbers and recovered with a mean distance at most `D + ε`.
The samples need not be independent, nor their values finite in number or bounded. -/
theorem exists_code (hμ : Ergodic shift μ) (hd : Continuous (Function.uncurry d)) {y₀ : ℝ}
    (hy₀ : ∫⁻ x, d (x 0) y₀ ∂μ ≠ ⊤) {D : ℝ≥0∞} (hD : D ≠ ⊤) {R : ℝ}
    (hR : sourceRate μ d D < ENNReal.ofReal R) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∃ (M : ℕ) (f : (Fin N → ℝ) → Fin M) (g : Fin M → Fin N → ℝ),
      (M : ℝ) ≤ Real.exp (N * R) ∧ Measurable f ∧
        ∫⁻ x, blockDist d N x (g (f x)) ∂(blockLaw μ N) ≤ D + ε := by
  sorry

/-- **Its converse**, for every source of sequences and every length `N`: a code of mean distance at
most `D` uses at least `exp (N * R)` numbers, `R` the rate for `D`. -/
theorem sourceRate_le_of_code (hd : Measurable (Function.uncurry d)) {N : ℕ} (hN : 0 < N) {M : ℕ}
    {f : (Fin N → ℝ) → Fin M} (hf : Measurable f) (g : Fin M → Fin N → ℝ) {D : ℝ≥0∞}
    (hD : ∫⁻ x, blockDist d N x (g (f x)) ∂(blockLaw μ N) ≤ D) :
    N * sourceRate μ d D ≤ ENNReal.ofReal (Real.log M) := by
  sorry

end Sequences

/-! ### Known values and bounds -/

/-- **A known case: exact transmission.** For `n` independent fair binary digits and the frequency
of errors as the distance, the rate for no error is `n * log 2`, the entropy of the message. -/
theorem rate_fairDigits_zero {n : ℕ} (hn : 0 < n) :
    rate (uniformOn (Set.univ : Set (Fin n → Bool)))
      (fun x y : Fin n → Bool ↦ (hammingDist x y / n : ℝ≥0)) 0 =
        ENNReal.ofReal (n * Real.log 2) := by
  sorry

/-- **White Gaussian noise.** For `n` independent normal samples of variance `Q`, the rate for the
mean square error `N` is `n / 2 * log (Q / N)`, and zero if `N ≥ Q`. -/
theorem rate_whiteNoise {n : ℕ} (hn : 0 < n) {Q N : ℝ≥0} (hQ : 0 < Q) (hN : 0 < N) :
    rate (Measure.pi fun _ : Fin n ↦ gaussianReal 0 Q) (blockDist sqDist n) N =
      ENNReal.ofReal (n / 2 * Real.log (Q / N)) := by
  sorry

/-- **White Gaussian noise is the worst source of its power.** For every source of blocks of `n`
samples of mean square at most `Q`, the rate for the mean square error `N` is at most
`n / 2 * log (Q / N)`, and zero if `N ≥ Q`. -/
theorem rate_le_of_power {n : ℕ} (hn : 0 < n) (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    {Q N : ℝ≥0} (hQ : ∫⁻ x, ∑ i, ‖x i‖ₑ ^ 2 ∂μ ≤ n * Q) (hN : 0 < N) :
    rate μ (blockDist sqDist n) N ≤ ENNReal.ofReal (n / 2 * Real.log (Q / N)) := by
  sorry

/-- **Shannon's lower bound.** For a source of blocks of `n` samples with a density of finite
entropy `h = -∫ log (dμ/dx) dμ`, the rate for the mean square error `N` is at least
`h - n / 2 * log (2 π e N)`, the entropy of the message minus that of white Gaussian noise of
variance `N`. -/
theorem le_rate_of_density {n : ℕ} (hn : 0 < n) (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (hμ : μ ≪ volume) (hint : Integrable (llr μ volume) μ) {N : ℝ≥0} (hN : 0 < N) :
    ENNReal.ofReal (-∫ x, llr μ volume x ∂μ -
        n / 2 * Real.log (2 * Real.pi * Real.exp 1 * N)) ≤ rate μ (blockDist sqDist n) N := by
  sorry

end RateDistortionChallenge
