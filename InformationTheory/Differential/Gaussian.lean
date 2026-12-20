module

public import InformationTheory.Differential.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Gaussian and exponential densities: entropy and maximum entropy

* `gaussianDensity a`: the density on `ℝⁿ` of the centred Gaussian law whose quadratic form is
  `a` (the inverse of the covariance matrix),
  `√(det a) / (2π)^{n/2} * exp (-½ ∑ᵢⱼ aᵢⱼ xᵢ xⱼ)`.

The entropies: `log (√(2πe) σ)` for the Gaussian of standard deviation `σ` on `ℝ`,
`log ((2πe)^{n/2} (det a)^{-1/2})` on `ℝⁿ`, `log (e a)` for the exponential density of mean `a`.

The maximum entropy laws: among densities on `ℝ` with second moment `σ²`, the centred Gaussian of
variance `σ²`; among densities on `ℝⁿ` with second moments `Aᵢⱼ`, the centred Gaussian of
covariance `A`; among densities on the half line `x > 0` with mean `a`, the exponential density
of mean `a`. Each is the unique maximiser, up to a null set.

## Main definitions

* `InformationTheory.gaussianDensity`

## Main statements

* `InformationTheory.diffEntropy_gaussianPDFReal`, `InformationTheory.diffEntropy_gaussianDensity`,
  `InformationTheory.diffEntropy_exponentialPDFReal`
* `InformationTheory.diffEntropy_le_diffEntropy_gaussianPDFReal`,
  `InformationTheory.diffEntropy_le_diffEntropy_gaussianDensity`,
  `InformationTheory.diffEntropy_le_log_exp_mul` and their cases of equality
-/

@[expose] public section

open MeasureTheory Real ProbabilityTheory

namespace InformationTheory

section Gaussian

variable {n : ℕ}

/-- The density on `ℝⁿ` of the centred Gaussian law with quadratic form `a`, that is with
covariance matrix `a⁻¹`: `√(det a) / (2π)^{n/2} * exp (-½ ∑ᵢⱼ aᵢⱼ xᵢ xⱼ)`. -/
noncomputable def gaussianDensity (a : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  √a.det / (2 * π) ^ ((n : ℝ) / 2) * exp (-(1 / 2) * ∑ i, ∑ j, a i j * x i * x j)

/-- For a positive definite quadratic form, `gaussianDensity a` is a probability density. -/
theorem isProbDensity_gaussianDensity {a : Matrix (Fin n) (Fin n) ℝ} (ha : a.PosDef) :
    IsProbDensity (gaussianDensity a) := by
  sorry

/-- The second moments of `gaussianDensity a` are the entries of `a⁻¹`. -/
theorem integral_mul_mul_gaussianDensity {a : Matrix (Fin n) (Fin n) ℝ} (ha : a.PosDef)
    (i j : Fin n) : ∫ x, x i * x j * gaussianDensity a x = a⁻¹ i j := by
  sorry

/-- The Gaussian density with quadratic form `N⁻¹ I` is the product of `n` centred Gaussian
densities of variance `N`. -/
theorem gaussianDensity_inv_smul_one {N : ℝ} (hN : 0 < N) :
    gaussianDensity (N⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      fun x ↦ ∏ i, gaussianPDFReal 0 N.toNNReal (x i) := by
  sorry

/-- The entropy of the Gaussian density of mean `m` and standard deviation `σ` is
`log (√(2πe) σ)`. -/
theorem diffEntropy_gaussianPDFReal (m : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    diffEntropy (gaussianPDFReal m (σ ^ 2).toNNReal) = log (√(2 * π * exp 1) * σ) := by
  sorry

/-- The entropy of the Gaussian density on `ℝⁿ` with quadratic form `a` is
`log ((2πe)^{n/2} (det a)^{-1/2})`. -/
theorem diffEntropy_gaussianDensity {a : Matrix (Fin n) (Fin n) ℝ} (ha : a.PosDef) :
    diffEntropy (gaussianDensity a) =
      log ((2 * π * exp 1) ^ ((n : ℝ) / 2) * a.det ^ (-(1 : ℝ) / 2)) := by
  sorry

/-- Among densities on `ℝ` with second moment `∫ x² p = σ²`, the centred Gaussian of variance
`σ²` has the largest entropy. -/
theorem diffEntropy_le_diffEntropy_gaussianPDFReal {p : ℝ → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hp : IsProbDensity p) (hint : Integrable fun x ↦ negMulLog (p x))
    (h₂ : ∫ x, x ^ 2 * p x = σ ^ 2) :
    diffEntropy p ≤ diffEntropy (gaussianPDFReal 0 (σ ^ 2).toNNReal) := by
  sorry

/-- The centred Gaussian is the only density of second moment `σ²` with the largest entropy. -/
theorem diffEntropy_eq_diffEntropy_gaussianPDFReal_iff {p : ℝ → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hp : IsProbDensity p) (hint : Integrable fun x ↦ negMulLog (p x))
    (h₂ : ∫ x, x ^ 2 * p x = σ ^ 2) :
    diffEntropy p = diffEntropy (gaussianPDFReal 0 (σ ^ 2).toNNReal) ↔
      p =ᵐ[volume] gaussianPDFReal 0 (σ ^ 2).toNNReal := by
  sorry

/-- Among densities on `ℝⁿ` with second moments `∫ xᵢ xⱼ p = Aᵢⱼ`, the centred Gaussian of
covariance `A` (quadratic form `A⁻¹`) has the largest entropy. -/
theorem diffEntropy_le_diffEntropy_gaussianDensity {p : (Fin n → ℝ) → ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hp : IsProbDensity p)
    (hint : Integrable fun x ↦ negMulLog (p x))
    (hm : ∀ i j, Integrable fun x ↦ x i * x j * p x) (hA : ∀ i j, ∫ x, x i * x j * p x = A i j) :
    diffEntropy p ≤ diffEntropy (gaussianDensity A⁻¹) := by
  sorry

/-- The centred Gaussian is the only density with second moments `A` and the largest entropy. -/
theorem diffEntropy_eq_diffEntropy_gaussianDensity_iff {p : (Fin n → ℝ) → ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hp : IsProbDensity p)
    (hint : Integrable fun x ↦ negMulLog (p x))
    (hm : ∀ i j, Integrable fun x ↦ x i * x j * p x) (hA : ∀ i j, ∫ x, x i * x j * p x = A i j) :
    diffEntropy p = diffEntropy (gaussianDensity A⁻¹) ↔ p =ᵐ[volume] gaussianDensity A⁻¹ := by
  sorry

end Gaussian

section Exponential

/-- The exponential density of mean `a`, `x ↦ a⁻¹ exp (-x / a)` on `x ≥ 0`, has entropy
`log (e a)`. -/
theorem diffEntropy_exponentialPDFReal {a : ℝ} (ha : 0 < a) :
    diffEntropy (exponentialPDFReal a⁻¹) = log (exp 1 * a) := by
  sorry

/-- Among densities that vanish on `x ≤ 0` and have mean `a`, the entropy is at most
`log (e a)`. -/
theorem diffEntropy_le_log_exp_mul {p : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hp : IsProbDensity p)
    (hp₀ : ∀ x ≤ 0, p x = 0) (hint : Integrable fun x ↦ negMulLog (p x))
    (h₁ : ∫ x, x * p x = a) :
    diffEntropy p ≤ log (exp 1 * a) := by
  sorry

/-- The exponential density is the only density on the half line with mean `a` and entropy
`log (e a)`. -/
theorem diffEntropy_eq_log_exp_mul_iff {p : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hp : IsProbDensity p)
    (hp₀ : ∀ x ≤ 0, p x = 0) (hint : Integrable fun x ↦ negMulLog (p x))
    (h₁ : ∫ x, x * p x = a) :
    diffEntropy p = log (exp 1 * a) ↔ p =ᵐ[volume] exponentialPDFReal a⁻¹ := by
  sorry

end Exponential

end InformationTheory
