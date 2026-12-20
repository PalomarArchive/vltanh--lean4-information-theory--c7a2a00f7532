module

public import InformationTheory.Differential.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Function.Jacobian

/-! # The entropy of a density under a change of coordinates

If `y = φ(x)` with `φ` injective and differentiable on `ℝⁿ`, the density of `y` is
`q(y) = p(x) J(x/y)`, where `J(x/y) = |det Dφ(x)|⁻¹` is the Jacobian of `x` with respect to `y`,
and `H(q) = H(p) - ∫ p(x) log J(x/y) dx`. For a linear map `y = x A` the entropy increases by
`log |det A|`; a rotation, or any transformation that preserves the volume, leaves it unchanged.
The difference `H(x) - H_y(x)` does not depend on the coordinates chosen for `x`.

## Main statements

* `InformationTheory.diffEntropy_of_hasFDerivAt_injective`
* `InformationTheory.diffEntropy_linear`, `InformationTheory.diffEntropy_orthogonal`,
  `InformationTheory.diffEntropy_comp_measurePreserving`
* `InformationTheory.diffEntropy_sub_condDiffEntropy_of_hasFDerivAt_injective`
-/

@[expose] public section

open MeasureTheory Real

namespace InformationTheory

variable {n m : ℕ}

/-- If `y = φ(x)` with `φ` injective and differentiable, and `q` is the density of `y`
(`q(φ x) |det Dφ(x)| = p(x)`, and `q = 0` off the range of `φ`), then
`H(q) = H(p) - ∫ p(x) log J(x/y) dx` with `J(x/y) = |det Dφ(x)|⁻¹`. -/
theorem diffEntropy_of_hasFDerivAt_injective {p q : (Fin n → ℝ) → ℝ}
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} {φ' : (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))}
    (hφ : ∀ x, HasFDerivAt φ (φ' x) x) (hinj : Function.Injective φ) (hp : IsProbDensity p)
    (hq : ∀ x, q (φ x) * |(φ' x).det| = p x) (hq₀ : ∀ y ∉ Set.range φ, q y = 0)
    (hint : Integrable fun x ↦ negMulLog (p x))
    (hJ : Integrable fun x ↦ p x * log |(φ' x).det|) :
    diffEntropy q = diffEntropy p - ∫ x, p x * log |(φ' x).det|⁻¹ := by
  sorry

/-- For the linear change of coordinates `yⱼ = ∑ᵢ aᵢⱼ xᵢ` (the row vector `x` times `a`), whose
density is `q(y) = p(y a⁻¹) / |det a|`, `H(y) = H(x) + log |det a|`. -/
theorem diffEntropy_linear {p : (Fin n → ℝ) → ℝ} {a : Matrix (Fin n) (Fin n) ℝ} (ha : a.det ≠ 0)
    (hp : IsProbDensity p) (hint : Integrable fun x ↦ negMulLog (p x)) :
    diffEntropy (fun y ↦ p (Matrix.vecMul y a⁻¹) / |a.det|) = diffEntropy p + log |a.det| := by
  sorry

/-- A rotation of coordinates leaves the entropy unchanged. -/
theorem diffEntropy_orthogonal {p : (Fin n → ℝ) → ℝ} {a : Matrix (Fin n) (Fin n) ℝ}
    (ha : a ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    diffEntropy (fun y ↦ p (Matrix.vecMul y a⁻¹)) = diffEntropy p := by
  sorry

/-- A transformation that preserves the measure leaves the entropy unchanged: the density of
`φ(x)` is `p ∘ φ⁻¹`. -/
theorem diffEntropy_comp_measurePreserving {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : α → ℝ} (φ : α ≃ᵐ α) (hφ : MeasurePreserving φ μ μ) :
    diffEntropy (fun y ↦ p (φ.symm y)) μ = diffEntropy p μ := by
  sorry

/-- The difference `H(x) - H_y(x)` is the same in the coordinates `u = φ(x)`, for `φ` injective
and differentiable, when `q(u, y)` is the joint density of `(u, y)`:
`q(φ x, y) |det Dφ(x)| = p(x, y)`, and `q = 0` off the range of `φ`. -/
theorem diffEntropy_sub_condDiffEntropy_of_hasFDerivAt_injective
    {p q : (Fin n → ℝ) × (Fin m → ℝ) → ℝ}
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} {φ' : (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))}
    (hφ : ∀ x, HasFDerivAt φ (φ' x) x) (hinj : Function.Injective φ)
    (hp : IsProbDensity p (volume.prod volume))
    (hq : ∀ x y, q (φ x, y) * |(φ' x).det| = p (x, y))
    (hq₀ : ∀ u y, u ∉ Set.range φ → q (u, y) = 0)
    (hint : Integrable (fun z ↦ negMulLog (p z)) (volume.prod volume))
    (hint₁ : Integrable fun x ↦ negMulLog (densityFst p volume x))
    (hint₂ : Integrable fun y ↦ negMulLog (densitySnd p volume y))
    (hJ : Integrable fun x ↦ densityFst p volume x * log |(φ' x).det|) :
    diffEntropy (densityFst q volume) - condDiffEntropy (fun z ↦ q z.swap) volume volume =
      diffEntropy (densityFst p volume) - condDiffEntropy (fun z ↦ p z.swap) volume volume := by
  sorry

end InformationTheory
