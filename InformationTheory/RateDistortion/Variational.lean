module

public import InformationTheory.RateDistortion.Basic

/-! # The systems of least rate for a given fidelity

The rate for a fidelity `v` is the least mutual information `I(μ ⊗ₘ κ)` over the systems `κ` with
`∫ ρ d(μ ⊗ₘ κ) = v`. With a multiplier `s > 0` for the constraint, a system that minimizes the
Lagrangian `I(μ ⊗ₘ κ) + s ∫ ρ d(μ ⊗ₘ κ)` has the least rate among the systems of its fidelity.

**The form of a minimizer** (Berger 1971; Csiszár 1974). Let `κ` minimize the Lagrangian with a
finite value, and let `q = κ ∘ₘ μ` be its output law and `Z(x) = ∫ e^{-s ρ(x, y)} q(dy)`. Then
`κ(x, dy) = e^{-s ρ(x, y)} q(dy) / Z(x)`: for every system `κ'`,
`I(μ ⊗ₘ κ') + s ∫ ρ ≤ D(μ ⊗ₘ κ' ‖ μ × q) + s ∫ ρ = D(μ ⊗ₘ κ' ‖ μ ⊗ₘ κ_q) - ∫ log Z dμ`, with
`κ_q` the kernel of this form for `q`, so a minimizer equals `κ_q`. With `B = 1 / Z`, the joint law
has the density `B(x) e^{-s ρ(x, y)}` with respect to `μ × q`, and the second marginal being `q`,
`∫ B(x) e^{-s ρ(x, y)} μ(dx) = 1` for `q`-almost every `y`. Moving a little of the output law to a
point `y` does not decrease the value `-∫ log Z dμ` of the minimizer, which gives
`∫ B(x) e^{-s ρ(x, y)} μ(dx) ≤ 1` for every `y`. For a source of density `p` on `ℝⁿ`, the
conditional law of `x` given `y` has the density `p(x) B(x) e^{-s ρ(x, y)}`.

**A distance depending on the difference.** If `ρ(x, y) = r(x - y)` on `ℝⁿ`, with `r` continuous and
`k = e^{-s r}` bounded by `K (1 + ‖z‖)^{-(n+1)}` with a Fourier transform without zeros, and if the
output law charges every nonempty open set, then `B` is a constant `α` almost everywhere and the
conditional density of `x` given `y` is `α e^{-s r(x - y)}`. Proof: the bound
`∫ B(x) k(x - y) dx ≤ 1` for every `y` makes `B dx` translation bounded; then
`y ↦ ∫ B(x) k(x - y) dx` is continuous, equal to `1` on a set of full output measure, which is dense,
hence everywhere; so `(B - α) * k̃ = 0` with `α = 1 / ∫ k`, and Wiener's Tauberian theorem (the
translates of `k` span a dense subspace of `L¹`) gives `B = α` almost everywhere.

## Main definitions

* `InformationTheory.rateLagrangian`

## Main statements

* `InformationTheory.exists_gibbs_form_of_isMinOn`: any source law.
* `InformationTheory.exists_posterior_density_of_isMinOn`: a source with a density.
* `InformationTheory.posterior_density_eq_const_of_isMinOn`: a distance depending on the
  difference.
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

/-- **The form of the systems of least rate** (Berger 1971; Csiszár 1974). For a source law `μ`, a
measurable nonnegative distance `ρ` and a multiplier `s > 0`, let the Markov kernel `κ`, of output
law `q = κ ∘ₘ μ`, minimize the Lagrangian with a finite value. Then there is a measurable `B > 0`
(the reciprocal of `∫ e^{-s ρ(x, y)} q(dy)`) such that the joint law has the density
`B(x) e^{-s ρ(x, y)}` with respect to `μ × q`, `B(x) ∫ e^{-s ρ(x, y)} q(dy) = 1` for `μ`-almost every
`x`, `∫ B(x) e^{-s ρ(x, y)} μ(dx) = 1` for `q`-almost every `y`, and at most `1` for every `y`. -/
theorem exists_gibbs_form_of_isMinOn (μ : Measure α) [IsProbabilityMeasure μ] {ρ : α → β → ℝ}
    (hρ : Measurable (Function.uncurry ρ)) (hρ₀ : ∀ x y, 0 ≤ ρ x y) {s : ℝ} (hs : 0 < s)
    {κ : Kernel α β} [IsMarkovKernel κ]
    (hmin : ∀ κ' : Kernel α β, IsMarkovKernel κ' → rateLagrangian μ ρ s κ ≤ rateLagrangian μ ρ s κ')
    (hfin : rateLagrangian μ ρ s κ ≠ ⊤) :
    ∃ B : α → ℝ, Measurable B ∧ (∀ x, 0 < B x) ∧
      μ ⊗ₘ κ = (μ.prod (κ ∘ₘ μ)).withDensity
        (fun z ↦ ENNReal.ofReal (B z.1 * exp (-s * ρ z.1 z.2))) ∧
      (∀ᵐ x ∂μ, B x * ∫ y, exp (-s * ρ x y) ∂(κ ∘ₘ μ) = 1) ∧
      (∀ᵐ y ∂(κ ∘ₘ μ), ∫ x, B x * exp (-s * ρ x y) ∂μ = 1) ∧
      ∀ y, ∫ x, B x * exp (-s * ρ x y) ∂μ ≤ 1 := by
  sorry

/-- **The form of the systems of least rate, for a source with a density.** For a source of density
`p` on `ℝⁿ`, a measurable nonnegative distance `ρ`, and a multiplier `s > 0`, let the Markov kernel
`κ`, of output law `q`, minimize the Lagrangian with a finite value. Then there is a measurable
`B ≥ 0` such that the joint law of `(x, y)` has the density `B(x) e^{-s ρ(x, y)}` with respect to
`dx q(dy)`, the conditional density of `x` given `y` being `B(x) e^{-s ρ(x, y)}`;
`B(x) ∫ e^{-s ρ(x, y)} q(dy) = p(x)` for almost every `x`; and
`∫ B(x) e^{-s ρ(x, y)} dx = 1` for `q`-almost every `y`, and at most `1` for every `y`. It follows
from `exists_gibbs_form_of_isMinOn`, with `p` times the reciprocal of `∫ e^{-s ρ(x, y)} q(dy)`. -/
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
      (∀ᵐ x, B x * ∫ y, exp (-s * ρ x y)
        ∂(κ ∘ₘ volume.withDensity fun x ↦ ENNReal.ofReal (p x)) = p x) ∧
      (∀ᵐ y ∂(κ ∘ₘ volume.withDensity fun x ↦ ENNReal.ofReal (p x)),
        ∫ x, B x * exp (-s * ρ x y) = 1) ∧
      ∀ y, ∫ x, B x * exp (-s * ρ x y) ≤ 1 := by
  sorry

/-- **The systems of least rate for a distance depending on the difference.** For a source of
density `p` on `ℝⁿ` and the distance `ρ(x, y) = r(x - y)`, with `r` continuous and nonnegative and
the kernel `k = e^{-s r}` bounded by `K (1 + ‖z‖)^{-(n+1)}` with a Fourier transform without zeros,
let the Markov kernel `κ` minimize the Lagrangian with a finite value, its output law charging every
nonempty open set. Then there is `α > 0` such that every measurable `B ≥ 0` giving the joint law the
density `B(x) e^{-s r(x - y)}` with respect to `dx q(dy)` is `α` almost everywhere, and the joint
law has the density `α e^{-s r(x - y)}`: the conditional density of `x` given `y` is
`α e^{-s r(x - y)}`. -/
theorem posterior_density_eq_const_of_isMinOn {n : ℕ} {p : (Fin n → ℝ) → ℝ}
    (hp : IsProbDensity p) {r : (Fin n → ℝ) → ℝ} (hr : Continuous r) (hr₀ : ∀ z, 0 ≤ r z)
    {s : ℝ} (hs : 0 < s)
    (hdecay : ∃ K, ∀ z, exp (-s * r z) ≤ K * (1 + ‖z‖) ^ (-((n : ℝ) + 1)))
    (hfourier : ∀ ξ : Fin n → ℝ,
      ∫ z, (exp (-s * r z) : ℂ) * Complex.exp (-(2 * π * Complex.I * ∑ i, (ξ i : ℂ) * z i)) ≠ 0)
    {κ : Kernel (Fin n → ℝ) (Fin n → ℝ)} [IsMarkovKernel κ]
    (hmin : ∀ κ' : Kernel (Fin n → ℝ) (Fin n → ℝ), IsMarkovKernel κ' →
      rateLagrangian (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) (fun x y ↦ r (x - y)) s κ ≤
        rateLagrangian (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) (fun x y ↦ r (x - y)) s
          κ')
    (hfin : rateLagrangian (volume.withDensity fun x ↦ ENNReal.ofReal (p x))
      (fun x y ↦ r (x - y)) s κ ≠ ⊤)
    (hsupp : ∀ U : Set (Fin n → ℝ), IsOpen U → U.Nonempty →
      0 < (κ ∘ₘ volume.withDensity fun x ↦ ENNReal.ofReal (p x)) U) :
    ∃ α > 0,
      (∀ B : (Fin n → ℝ) → ℝ, Measurable B → (∀ x, 0 ≤ B x) →
        (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) ⊗ₘ κ =
          (volume.prod (κ ∘ₘ volume.withDensity fun x ↦ ENNReal.ofReal (p x))).withDensity
            (fun z ↦ ENNReal.ofReal (B z.1 * exp (-s * r (z.1 - z.2)))) →
        ∀ᵐ x, B x = α) ∧
      (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) ⊗ₘ κ =
        (volume.prod (κ ∘ₘ volume.withDensity fun x ↦ ENNReal.ofReal (p x))).withDensity
          (fun z ↦ ENNReal.ofReal (α * exp (-s * r (z.1 - z.2)))) := by
  sorry

end InformationTheory
