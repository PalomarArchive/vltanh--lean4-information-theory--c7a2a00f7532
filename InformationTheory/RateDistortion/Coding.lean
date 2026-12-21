module

public import InformationTheory.RateDistortion.Basic
public import InformationTheory.ContinuousChannel.Coding

/-! # Coding a source for a fidelity criterion

A source of real samples, `2W` per unit of time, is coded in blocks of `n = ⌊2WT⌋` samples: an
encoder `f` maps each block to one of `M` messages, and a decoder `g` maps each message to a
recovered block. The fidelity of the code is the average of the block evaluation `ρ n (x, g(f x))`;
for a fidelity given by a distance `d` on single samples it is `(1/n) ∑ᵢ d(xᵢ, g(f x)ᵢ)`. A channel of
capacity `C` per unit of time carries one of `exp (CT)` messages in the time `T`.

**Coding theorem.** For a stationary ergodic source with a continuous nonnegative distance `d` and a
reference letter `y₀`, `∫ d(x₀, y₀) < ∞`, of rate `R` per unit of time for the fidelity `v`, and
`0 < C` with `R ≤ C`: codes of every large duration with at most `exp (CT)` messages reach a
fidelity at most `v + δ`, for every `δ > 0` (Shannon 1959; Berger 1971, Chapter 7; Gray and
Davisson 1974). When `R = C` the rate is first lowered below `C` by mixing the system of fidelity
`v` with the reference letter. Through a noisy channel that is information stable up to `C`, and
for a bounded distance, the same holds for the composition of a source code and a channel code,
the channel errors adding at most `ε sup d` to the fidelity.

**Converse.** For any laws of the source blocks and any block evaluations, a code with `M`
messages is a system of transmission whose mutual information is at most `log M`, so its fidelity
`v'` satisfies `R_n(v') ≤ log M`. Through any channel of capacity `C`, the information between the
source block and its reproduction is at most the capacity of the channel block (data processing).
Hence, if the rates at the fidelities near `v` stay near `R` (for every `ε` a `δ` with
`R_n(v') ≥ (R - ε) T` for all `v' ≤ v + δ` and large `T`), and `C < R`, the fidelity of every code
stays above `v + δ`. This lower semicontinuity holds for independent samples when `d` is continuous
and grows without bound in `y` uniformly for bounded `x`: the joint laws of bounded fidelity are
then tight, and the mutual information is lower semicontinuous.

## Main statements

* `InformationTheory.eventually_exists_sourceCode_of_le`: stationary ergodic sources.
* `InformationTheory.exists_pos_lt_integral_sourceCode_of_lt`: the converse for any source.
* `InformationTheory.exists_pos_lt_integral_system_of_lt`: the converse through any channel.
* `InformationTheory.eventually_exists_system_of_le`: the composition with a channel code.
* `InformationTheory.eventually_ofReal_le_rateAtFidelity_of_coercive`: the lower semicontinuity
  for independent samples and a coercive distance.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

namespace InformationTheory

section Ergodic

variable {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
  {X : ℤ → Ω → ℝ} {d : ℝ → ℝ → ℝ} {W v R C : ℝ}

/-- **The coding theorem for a source and a fidelity criterion** (Shannon 1959; Berger 1971,
Chapter 7; Gray and Davisson 1974). For a stationary ergodic sequence of samples with a continuous
nonnegative distance `d` and a reference letter `y₀` of finite average distance, of rate `R` per
unit of time for the fidelity `v`, and a capacity `C ≥ R` with `C > 0`: for every `δ > 0`, for all
large `T`, there is a code of the blocks of `⌊2WT⌋` samples into at most `exp (CT)` messages whose
fidelity is at most `v + δ`. -/
theorem eventually_exists_sourceCode_of_le (hX : ∀ k, Measurable (X k))
    (herg : IsErgodicSequence X prob) (hd : Continuous (Function.uncurry d))
    (hd₀ : ∀ x y, 0 ≤ d x y) (href : ∃ y₀, Integrable (fun ω ↦ d (X 0 ω) y₀) prob) (hW : 0 < W)
    (hR : HasRatePerTime (fun n ↦ prob.map (sampleBlock X n)) (fun _ ↦ blockDistortion d) W v
      R)
    (hC : 0 < C) (hRC : R ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T in atTop, ∃ (M : ℕ) (f : (Fin ⌊2 * W * T⌋₊ → ℝ) → Fin M)
      (g : Fin M → Fin ⌊2 * W * T⌋₊ → ℝ),
      (M : ℝ) ≤ exp (C * T) ∧ Measurable f ∧
      Integrable (fun x ↦ blockDistortion d x (g (f x))) (prob.map (sampleBlock X ⌊2 * W * T⌋₊)) ∧
      ∫ x, blockDistortion d x (g (f x)) ∂(prob.map (sampleBlock X ⌊2 * W * T⌋₊)) ≤ v + δ := by
  sorry

/-- **Transmission of a source over a noisy channel** (Shannon 1948, 1959). For a stationary ergodic
sequence of samples, `2W₁` per unit of time, with a continuous bounded nonnegative distance `d`, of
rate `R` per unit of time for the fidelity `v`, and a family of channels on the blocks of
`⌊2WT⌋` samples of capacity `C > 0` per unit of time with the codewords in `A n`, information stable
up to `C`, with `R ≤ C`: for every `δ > 0`, for all large `T`, there are a measurable encoder `f` of
the source blocks into the codewords and a measurable decoder `g` of the received blocks such that
the fidelity `∫∫ (1/n) ∑ᵢ d(xᵢ, g(y)ᵢ) κ(f x)(dy) dP(x)` is at most `v + δ`. -/
theorem eventually_exists_system_of_le (hX : ∀ k, Measurable (X k))
    (herg : IsErgodicSequence X prob) (hd : Continuous (Function.uncurry d))
    (hd₀ : ∀ x y, 0 ≤ d x y) {D : ℝ} (hdD : ∀ x y, d x y ≤ D) {W₁ : ℝ} (hW₁ : 0 < W₁)
    (hR : HasRatePerTime (fun n ↦ prob.map (sampleBlock X n)) (fun _ ↦ blockDistortion d) W₁ v
      R)
    {κ : (n : ℕ) → Kernel (Fin n → ℝ) (Fin n → ℝ)} [∀ n, IsMarkovKernel (κ n)]
    {A : (n : ℕ) → Set (Fin n → ℝ)} (hW : 0 < W)
    (hcap : HasCapacityPerTime κ (fun n ↦ {μ | IsProbabilityMeasure μ ∧ μ (A n)ᶜ = 0}) W C)
    (hstab : ∀ R' < C, ∃ μ : (n : ℕ) → Measure (Fin n → ℝ), (∀ n, IsProbabilityMeasure (μ n)) ∧
      Tendsto (fun n : ℕ ↦ μ n (A n)ᶜ) atTop (𝓝 0) ∧
      (∀ n, μ n ⊗ₘ κ n ≪ (μ n).prod (κ n ∘ₘ μ n)) ∧
      Tendsto (fun n : ℕ ↦ (μ n ⊗ₘ κ n)
        {z | llr (μ n ⊗ₘ κ n) ((μ n).prod (κ n ∘ₘ μ n)) z ≤ R' / (2 * W) * n}) atTop (𝓝 0))
    (hC : 0 < C) (hRC : R ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T in atTop, ∃ (f : (Fin ⌊2 * W₁ * T⌋₊ → ℝ) → (Fin ⌊2 * W * T⌋₊ → ℝ))
      (g : (Fin ⌊2 * W * T⌋₊ → ℝ) → (Fin ⌊2 * W₁ * T⌋₊ → ℝ)),
      Measurable f ∧ Measurable g ∧ (∀ x, f x ∈ A ⌊2 * W * T⌋₊) ∧
      ∫ x, ∫ y, blockDistortion d x (g y) ∂(κ ⌊2 * W * T⌋₊ (f x))
        ∂(prob.map (sampleBlock X ⌊2 * W₁ * T⌋₊)) ≤ v + δ := by
  sorry

end Ergodic

section Converse

variable {ν : (n : ℕ) → Measure (Fin n → ℝ)} [∀ n, IsProbabilityMeasure (ν n)]
  {ρ : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ} {W v R C : ℝ}

/-- **The converse for a source and a fidelity criterion.** For any laws `ν n` of the source blocks
and any measurable block evaluations `ρ n`, of rate `R` per unit of time for the fidelity `v`, whose
rates at the fidelities near `v` stay near `R`, and `C < R`: there is `δ > 0` such that, for all
large `T`, every code of the blocks of `⌊2WT⌋` samples into at most `exp (CT)` messages has a
fidelity above `v + δ`. -/
theorem exists_pos_lt_integral_sourceCode_of_lt (hρ : ∀ n, Measurable (Function.uncurry (ρ n)))
    (hR : HasRatePerTime ν ρ W v R)
    (hcont : ∀ ε > 0, ∃ δ > 0, ∀ᶠ T in atTop, ∀ v' ≤ v + δ,
      ENNReal.ofReal ((R - ε) * T) ≤ rateAtFidelity (ν ⌊2 * W * T⌋₊) (ρ ⌊2 * W * T⌋₊) v')
    (hRC : C < R) :
    ∃ δ > 0, ∀ᶠ T in atTop, ∀ (M : ℕ) (f : (Fin ⌊2 * W * T⌋₊ → ℝ) → Fin M)
      (g : Fin M → Fin ⌊2 * W * T⌋₊ → ℝ),
      (M : ℝ) ≤ exp (C * T) → Measurable f →
      Integrable (fun x ↦ ρ ⌊2 * W * T⌋₊ x (g (f x))) (ν ⌊2 * W * T⌋₊) →
      v + δ < ∫ x, ρ ⌊2 * W * T⌋₊ x (g (f x)) ∂(ν ⌊2 * W * T⌋₊) := by
  sorry

/-- **The converse through any channel** (data processing). For any laws `ν n` of the source
blocks, `2W₁` samples per unit of time, and measurable block evaluations `ρ n`, of rate `R` per unit
of time for the fidelity `v`, whose rates at the fidelities near `v` stay near `R`, and a family of
channels on the blocks of `⌊2WT⌋` samples of capacity `C < R` per unit of time under the constraints
`S n`: there is `δ > 0` such that, for all large `T`, every system made of an encoder `enc` whose
input law satisfies the constraint, the channel, and a decoder `dec` has a fidelity above
`v + δ`. -/
theorem exists_pos_lt_integral_system_of_lt (hρ : ∀ n, Measurable (Function.uncurry (ρ n)))
    {W₁ : ℝ} (hR : HasRatePerTime ν ρ W₁ v R)
    (hcont : ∀ ε > 0, ∃ δ > 0, ∀ᶠ T in atTop, ∀ v' ≤ v + δ,
      ENNReal.ofReal ((R - ε) * T) ≤ rateAtFidelity (ν ⌊2 * W₁ * T⌋₊) (ρ ⌊2 * W₁ * T⌋₊) v')
    {κ : (n : ℕ) → Kernel (Fin n → ℝ) (Fin n → ℝ)} [∀ n, IsMarkovKernel (κ n)]
    {S : (n : ℕ) → Set (Measure (Fin n → ℝ))} (hC : HasCapacityPerTime κ S W C) (hRC : C < R) :
    ∃ δ > 0, ∀ᶠ T in atTop, ∀ (enc : Kernel (Fin ⌊2 * W₁ * T⌋₊ → ℝ) (Fin ⌊2 * W * T⌋₊ → ℝ))
      (dec : Kernel (Fin ⌊2 * W * T⌋₊ → ℝ) (Fin ⌊2 * W₁ * T⌋₊ → ℝ)),
      IsMarkovKernel enc → IsMarkovKernel dec → enc ∘ₘ ν ⌊2 * W₁ * T⌋₊ ∈ S ⌊2 * W * T⌋₊ →
      Integrable (fun z ↦ ρ ⌊2 * W₁ * T⌋₊ z.1 z.2)
        (ν ⌊2 * W₁ * T⌋₊ ⊗ₘ (dec ∘ₖ (κ ⌊2 * W * T⌋₊ ∘ₖ enc))) →
      v + δ < ∫ z, ρ ⌊2 * W₁ * T⌋₊ z.1 z.2
        ∂(ν ⌊2 * W₁ * T⌋₊ ⊗ₘ (dec ∘ₖ (κ ⌊2 * W * T⌋₊ ∘ₖ enc))) := by
  sorry

end Converse

/-- **The rates near a fidelity, for a coercive distance.** For independent samples of law `μ₀` and
a continuous nonnegative distance `d` that grows without bound in `y` uniformly for bounded `x`, of
rate `R` per unit of time for the fidelity `v`: for every `ε > 0` there is `δ > 0` such that, for
all large `T`, the rates of the blocks at the fidelities `v' ≤ v + δ` are at least `(R - ε) T`.
Proof: the rate of the blocks is `n` times the rate of one sample; the rate of one sample at the
fidelities at most `v'` is nonincreasing in `v'`, equal to the rate at the fidelity `v` itself (a
recovered letter far away has a large distance), and right continuous at `v`, since the joint laws
of bounded fidelity are tight and the mutual information is lower semicontinuous for the weak
convergence. -/
theorem eventually_ofReal_le_rateAtFidelity_of_coercive {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    {d : ℝ → ℝ → ℝ} (hd : Continuous (Function.uncurry d)) (hd₀ : ∀ x y, 0 ≤ d x y)
    (hcoer : ∀ B K : ℝ, ∃ r, ∀ x y, |x| ≤ B → r ≤ |y| → K ≤ d x y) {W v R : ℝ} (hW : 0 < W)
    (hR : HasRatePerTime (fun n ↦ Measure.pi fun _ : Fin n ↦ μ₀) (fun _ ↦ blockDistortion d) W v
      R) :
    ∀ ε > 0, ∃ δ > 0, ∀ᶠ T in atTop, ∀ v' ≤ v + δ,
      ENNReal.ofReal ((R - ε) * T) ≤
        rateAtFidelity (Measure.pi fun _ : Fin ⌊2 * W * T⌋₊ ↦ μ₀) (blockDistortion d) v' := by
  sorry

end InformationTheory
