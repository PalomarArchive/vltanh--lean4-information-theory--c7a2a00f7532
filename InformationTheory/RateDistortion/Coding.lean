module

public import InformationTheory.RateDistortion.Basic

/-! # Coding a source for a fidelity criterion

A source of independent samples with the common law `μ₀`, `2W` samples per unit of time, is coded
in blocks of `n = ⌊2WT⌋` samples: an encoder `f` maps each block to one of `M` messages, and a
decoder `g` maps each message to a recovered block. The fidelity of the code is the average block
distance `∫ (1/n) ∑ᵢ d(xᵢ, g(f x)ᵢ)`. A channel of capacity `C` per unit of time carries one of
`exp (CT)` messages in the time `T`.

If the rate `R` of the source for the fidelity `v` is at most `C` (and `C > 0`), codes of every
large duration with at most `exp (CT)` messages reach a fidelity as near `v` as desired (Shannon
1948, 1959; Berger 1971, for sources with a reference letter `y₀`, `∫ d(x, y₀) dμ₀ < ∞`). If
`R > C`, the fidelity of such codes stays above `v + δ` for some `δ > 0`: a code of `M` messages
has mutual information at most `log M` between the source and the recovered blocks, and the rate
for the fidelities near `v` is near `R` when `d` is continuous, nonnegative, and grows without
bound in `y` uniformly for bounded `x`.

## Main statements

* `InformationTheory.eventually_exists_sourceCode_of_le`
* `InformationTheory.exists_pos_lt_integral_sourceCode_of_lt`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

namespace InformationTheory

variable {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] {d : ℝ → ℝ → ℝ} {W v R C : ℝ}

/-- **The coding theorem for a source and a fidelity criterion.** For a source of independent
samples with a continuous nonnegative distance `d` and a reference letter, of rate `R` per unit of
time for the fidelity `v`, and a capacity `C ≥ R` with `C > 0`: for every `δ > 0`, for all large
`T`, there is a code of the blocks of `⌊2WT⌋` samples into at most `exp (CT)` messages whose
fidelity is at most `v + δ`. -/
theorem eventually_exists_sourceCode_of_le (hd : Continuous (Function.uncurry d))
    (hd₀ : ∀ x y, 0 ≤ d x y) (href : ∃ y₀, Integrable (fun x ↦ d x y₀) μ₀) (hW : 0 < W)
    (hR : HasRatePerTime (fun n ↦ Measure.pi fun _ : Fin n ↦ μ₀) (fun _ ↦ blockDistortion d) W v
      R)
    (hC : 0 < C) (hRC : R ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T in atTop, ∃ (M : ℕ) (f : (Fin ⌊2 * W * T⌋₊ → ℝ) → Fin M)
      (g : Fin M → Fin ⌊2 * W * T⌋₊ → ℝ),
      (M : ℝ) ≤ exp (C * T) ∧ Measurable f ∧
      Integrable (fun x ↦ blockDistortion d x (g (f x))) (Measure.pi fun _ ↦ μ₀) ∧
      ∫ x, blockDistortion d x (g (f x)) ∂(Measure.pi fun _ ↦ μ₀) ≤ v + δ := by
  sorry

/-- **The converse for a source and a fidelity criterion.** For a source of independent samples
with a continuous nonnegative distance `d` that grows without bound in `y` uniformly for bounded
`x`, of rate `R` per unit of time for the fidelity `v`, and `C < R`: there is `δ > 0` such that, for
all large `T`, every code of the blocks of `⌊2WT⌋` samples into at most `exp (CT)` messages has a
fidelity above `v + δ`. -/
theorem exists_pos_lt_integral_sourceCode_of_lt (hd : Continuous (Function.uncurry d))
    (hd₀ : ∀ x y, 0 ≤ d x y)
    (hcoer : ∀ B K : ℝ, ∃ r, ∀ x y, |x| ≤ B → r ≤ |y| → K ≤ d x y) (hW : 0 < W)
    (hR : HasRatePerTime (fun n ↦ Measure.pi fun _ : Fin n ↦ μ₀) (fun _ ↦ blockDistortion d) W v
      R)
    (hRC : C < R) :
    ∃ δ > 0, ∀ᶠ T in atTop, ∀ (M : ℕ) (f : (Fin ⌊2 * W * T⌋₊ → ℝ) → Fin M)
      (g : Fin M → Fin ⌊2 * W * T⌋₊ → ℝ),
      (M : ℝ) ≤ exp (C * T) → Measurable f →
      Integrable (fun x ↦ blockDistortion d x (g (f x))) (Measure.pi fun _ ↦ μ₀) →
      v + δ < ∫ x, blockDistortion d x (g (f x)) ∂(Measure.pi fun _ ↦ μ₀) := by
  sorry

end InformationTheory
