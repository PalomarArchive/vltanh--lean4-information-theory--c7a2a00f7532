module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Integral.Prod

/-! # The entropy of a density

For a probability density `p` with respect to a measure `μ` (Lebesgue measure on `ℝⁿ` in the
applications), the entropy is `H(p) = -∫ p log p dμ = ∫ negMulLog (p x) dμ`, in natural units.
For a density `p` of a pair `(x, y)` on `α × β`:

* `densityFst p ν`, `densitySnd p μ`: the densities `p(x) = ∫ p(x, y) dy` and
  `p(y) = ∫ p(x, y) dx` of `x` and of `y`;
* `condDiffEntropy p μ ν = -∫∫ p(x, y) log (p(x, y) / p(x)) dx dy`: the entropy of `y` when `x` is
  known. The entropy of `x` when `y` is known is `condDiffEntropy (p ∘ Prod.swap) ν μ`.

The value of a Bochner integral that does not converge is `0`, so the statements carry the
integrability of `negMulLog ∘ p` wherever the entropy must be finite.

## Main definitions

* `InformationTheory.IsProbDensity`
* `InformationTheory.diffEntropy`
* `InformationTheory.densityFst`, `InformationTheory.densitySnd`
* `InformationTheory.condDiffEntropy`

## Main statements

* `InformationTheory.diffEntropy_le_log_measure`, `InformationTheory.diffEntropy_uniform`: on a
  set of finite measure `v`, the uniform density has the largest entropy, `log v`.
* `InformationTheory.diffEntropy_prod_le_add`, `InformationTheory.diffEntropy_prod_eq_add_iff`:
  subadditivity, with equality exactly for independent coordinates.
* `InformationTheory.diffEntropy_le_diffEntropy_kernel`: a doubly stochastic averaging does not
  decrease the entropy.
* `InformationTheory.diffEntropy_prod_eq_add_condDiffEntropy`,
  `InformationTheory.condDiffEntropy_le_diffEntropy`: the chain rule, and conditioning does not
  increase the entropy.
-/

@[expose] public section

open MeasureTheory Real

namespace InformationTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- `p` is a probability density with respect to `μ`: nonnegative, integrable, of integral `1`. -/
def IsProbDensity (p : α → ℝ) (μ : Measure α := by volume_tac) : Prop :=
  (∀ x, 0 ≤ p x) ∧ Integrable p μ ∧ ∫ x, p x ∂μ = 1

/-- The entropy `-∫ p log p dμ` of a density `p` with respect to `μ`, in natural units. -/
noncomputable def diffEntropy (p : α → ℝ) (μ : Measure α := by volume_tac) : ℝ :=
  ∫ x, negMulLog (p x) ∂μ

/-- The density `x ↦ ∫ p(x, y) dν(y)` of the first coordinate. -/
noncomputable def densityFst (p : α × β → ℝ) (ν : Measure β := by volume_tac) : α → ℝ :=
  fun x ↦ ∫ y, p (x, y) ∂ν

/-- The density `y ↦ ∫ p(x, y) dμ(x)` of the second coordinate. -/
noncomputable def densitySnd (p : α × β → ℝ) (μ : Measure α := by volume_tac) : β → ℝ :=
  fun y ↦ ∫ x, p (x, y) ∂μ

/-- The entropy of the second coordinate when the first is known,
`-∫∫ p(x, y) log (p(x, y) / p(x)) dμ(x) dν(y)`. -/
noncomputable def condDiffEntropy (p : α × β → ℝ) (μ : Measure α := by volume_tac)
    (ν : Measure β := by volume_tac) : ℝ :=
  -∫ z, p z * log (p z / densityFst p ν z.1) ∂(μ.prod ν)

section Uniform

variable {μ : Measure α}

/-- A density that vanishes outside a set `s` of finite measure has entropy at most
`log (μ s)`. -/
theorem diffEntropy_le_log_measure {p : α → ℝ} {s : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ ⊤) (hp : IsProbDensity p μ) (hps : ∀ x ∉ s, p x = 0)
    (hint : Integrable (fun x ↦ negMulLog (p x)) μ) :
    diffEntropy p μ ≤ log (μ s).toReal := by
  sorry

/-- The uniform density `1 / μ s` on a set `s` of finite positive measure has entropy
`log (μ s)`. -/
theorem diffEntropy_uniform {s : Set α} (hs : MeasurableSet s) (h0 : μ s ≠ 0) (hμs : μ s ≠ ⊤) :
    diffEntropy (s.indicator fun _ ↦ ((μ s).toReal)⁻¹) μ = log (μ s).toReal := by
  sorry

end Uniform

section Joint

variable {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]

/-- Subadditivity: `H(x, y) ≤ H(x) + H(y)`. -/
theorem diffEntropy_prod_le_add {p : α × β → ℝ} (hp : IsProbDensity p (μ.prod ν))
    (hint : Integrable (fun z ↦ negMulLog (p z)) (μ.prod ν))
    (hint₁ : Integrable (fun x ↦ negMulLog (densityFst p ν x)) μ)
    (hint₂ : Integrable (fun y ↦ negMulLog (densitySnd p μ y)) ν) :
    diffEntropy p (μ.prod ν) ≤ diffEntropy (densityFst p ν) μ + diffEntropy (densitySnd p μ) ν := by
  sorry

/-- Equality in subadditivity holds exactly when `p(x, y) = p(x) p(y)` almost everywhere. -/
theorem diffEntropy_prod_eq_add_iff {p : α × β → ℝ} (hp : IsProbDensity p (μ.prod ν))
    (hint : Integrable (fun z ↦ negMulLog (p z)) (μ.prod ν))
    (hint₁ : Integrable (fun x ↦ negMulLog (densityFst p ν x)) μ)
    (hint₂ : Integrable (fun y ↦ negMulLog (densitySnd p μ y)) ν) :
    diffEntropy p (μ.prod ν) = diffEntropy (densityFst p ν) μ + diffEntropy (densitySnd p μ) ν ↔
      p =ᵐ[μ.prod ν] fun z ↦ densityFst p ν z.1 * densitySnd p μ z.2 := by
  sorry

/-- The chain rule `H(x, y) = H(x) + H_x(y)`. -/
theorem diffEntropy_prod_eq_add_condDiffEntropy {p : α × β → ℝ} (hp : IsProbDensity p (μ.prod ν))
    (hint : Integrable (fun z ↦ negMulLog (p z)) (μ.prod ν))
    (hint₁ : Integrable (fun x ↦ negMulLog (densityFst p ν x)) μ) :
    diffEntropy p (μ.prod ν) = diffEntropy (densityFst p ν) μ + condDiffEntropy p μ ν := by
  sorry

/-- Conditioning does not increase the entropy: `H_x(y) ≤ H(y)`. -/
theorem condDiffEntropy_le_diffEntropy {p : α × β → ℝ} (hp : IsProbDensity p (μ.prod ν))
    (hint : Integrable (fun z ↦ negMulLog (p z)) (μ.prod ν))
    (hint₁ : Integrable (fun x ↦ negMulLog (densityFst p ν x)) μ)
    (hint₂ : Integrable (fun y ↦ negMulLog (densitySnd p μ y)) ν) :
    condDiffEntropy p μ ν ≤ diffEntropy (densitySnd p μ) ν := by
  sorry

end Joint

section Averaging

variable {μ : Measure α} [SigmaFinite μ]

/-- A doubly stochastic averaging `p'(y) = ∫ a(x, y) p(x) dx`, with `a ≥ 0` and
`∫ a(x, y) dx = ∫ a(x, y) dy = 1`, does not decrease the entropy. -/
theorem diffEntropy_le_diffEntropy_kernel {p : α → ℝ} {a : α → α → ℝ}
    (hp : IsProbDensity p μ) (ha : Measurable (Function.uncurry a)) (ha₀ : ∀ x y, 0 ≤ a x y)
    (ha₁ : ∀ y, ∫ x, a x y ∂μ = 1) (ha₂ : ∀ x, ∫ y, a x y ∂μ = 1)
    (hint : Integrable (fun x ↦ negMulLog (p x)) μ)
    (hint' : Integrable (fun y ↦ negMulLog (∫ x, a x y * p x ∂μ)) μ) :
    diffEntropy p μ ≤ diffEntropy (fun y ↦ ∫ x, a x y * p x ∂μ) μ := by
  sorry

end Averaging

end InformationTheory
