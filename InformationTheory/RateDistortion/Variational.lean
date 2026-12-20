module

public import InformationTheory.RateDistortion.Basic

/-! # The systems of least rate for a given fidelity

The rate for a fidelity `v` is the least mutual information `I(μ ⊗ₘ κ)` over the systems `κ` with
`∫ ρ d(μ ⊗ₘ κ) = v`. With a multiplier `s > 0` for the constraint, a system that minimizes the
Lagrangian `I(μ ⊗ₘ κ) + s ∫ ρ d(μ ⊗ₘ κ)` has the least rate among the systems of its fidelity. A
minimizer `κ` with output law `q = κ ∘ₘ μ` has the form `κ(x, dy) = e^{-s ρ(x, y)} q(dy) / ∫ e^{-s ρ(x, y')} q(dy')` (Berger
1971; Csiszár 1974): a system that does not have this form is improved by replacing
it with the kernel of this form for its own output law. For a source of density `p` on `ℝⁿ`, the
conditional law of `x` given `y` then has the density `B(x) e^{-s ρ(x, y)}`, with
`B(x) = p(x) / ∫ e^{-s ρ(x, y')} q(dy')`, and `∫ B(x) e^{-s ρ(x, y)} dx = 1` for `q`-almost every
`y`. The normalization holds on the support of the output law only.

## Main definitions

* `InformationTheory.rateLagrangian`

## Main statements

* `InformationTheory.exists_posterior_density_of_isMinOn`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real

open scoped ENNReal

namespace InformationTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The Lagrangian `I(μ ⊗ₘ κ) + s ∫ ρ d(μ ⊗ₘ κ)` of the rate for the multiplier `s`, in
`[0, ∞]`. -/
noncomputable def rateLagrangian (μ : Measure α) (ρ : α → β → ℝ) (s : ℝ) (κ : Kernel α β) :
    ℝ≥0∞ :=
  mutualInfoMeasure (μ ⊗ₘ κ) + ENNReal.ofReal s * ∫⁻ z, ENNReal.ofReal (ρ z.1 z.2) ∂(μ ⊗ₘ κ)

/-- **The form of the systems of least rate** (Csiszár 1974). For a source of density `p` on `ℝⁿ`,
a measurable nonnegative distance `ρ`, and a multiplier `s > 0`, let the Markov kernel `κ`, of
output law `q`, minimize the Lagrangian with a finite value. Then there is a measurable `B ≥ 0`
such that the joint law of `(x, y)` has the density `B(x) e^{-s ρ(x, y)}` with respect to
`dx q(dy)`, the conditional density of `x` given `y` being `B(x) e^{-s ρ(x, y)}`, and
`∫ B(x) e^{-s ρ(x, y)} dx = 1` for `q`-almost every `y`. -/
theorem exists_posterior_density_of_isMinOn {n : ℕ} {p : (Fin n → ℝ) → ℝ}
    (hp : IsProbDensity p) {ρ : (Fin n → ℝ) → β → ℝ} (hρ : Measurable (Function.uncurry ρ))
    (hρ₀ : ∀ x y, 0 ≤ ρ x y) {s : ℝ} (hs : 0 < s) {κ : Kernel (Fin n → ℝ) β} [IsMarkovKernel κ]
    (hmin : ∀ κ' : Kernel (Fin n → ℝ) β, IsMarkovKernel κ' →
      rateLagrangian (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) ρ s κ ≤
        rateLagrangian (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) ρ s κ')
    (hfin : rateLagrangian (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) ρ s κ ≠ ⊤) :
    ∃ B : (Fin n → ℝ) → ℝ, Measurable B ∧ (∀ x, 0 ≤ B x) ∧
      (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) ⊗ₘ κ =
        (volume.prod (κ ∘ₘ volume.withDensity fun x ↦ ENNReal.ofReal (p x))).withDensity
          (fun z ↦ ENNReal.ofReal (B z.1 * exp (-s * ρ z.1 z.2))) ∧
      ∀ᵐ y ∂(κ ∘ₘ volume.withDensity fun x ↦ ENNReal.ofReal (p x)),
        ∫ x, B x * exp (-s * ρ x y) = 1 := by
  sorry

end InformationTheory
