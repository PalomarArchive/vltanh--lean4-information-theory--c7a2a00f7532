module

public import InformationTheory.Differential.Gaussian
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Entropy power and the entropy power inequality

The entropy power of an entropy `h` per coordinate is `exp (2h) / (2πe)`: the variance of a
Gaussian density with the same entropy per coordinate. For a density `p` on `ℝⁿ` it is
`entropyPower p = exp (2 H(p) / n) / (2πe)`; its average power is `n⁻¹ ∫ |x|² p`.

The density of the sum of two independent random vectors with densities `p` and `q` is the
convolution `x ↦ ∫ p(y) q(x - y) dy`. The entropy power inequality bounds the entropy power of
the convolution below by the sum of the entropy powers; since the entropy power is at most the
average power, it is bounded above by the sum of the average powers. Gaussian densities with
proportional covariances give equality in the entropy power inequality.

## Main definitions

* `InformationTheory.entropyPowerOf`, `InformationTheory.entropyPower`
* `InformationTheory.averagePower`
* `InformationTheory.convDensity`

## Main statements

* `InformationTheory.map_add_eq_withDensity_convDensity`: the density of a sum of independent
  random vectors.
* `InformationTheory.entropyPower_le_averagePower`
* `InformationTheory.entropyPower_add_entropyPower_le`: the entropy power inequality (stated by
  Shannon 1948, proved by Stam 1959 and Blachman 1965).
* `InformationTheory.entropyPower_convDensity_le`
* `InformationTheory.entropyPower_gaussianDensity`: the entropy power of a Gaussian density is
  `(det Σ)^{1/n}` for its covariance `Σ`.
* `InformationTheory.entropyPower_add_entropyPower_gaussianDensity`,
  `InformationTheory.entropyPower_add_entropyPower_gaussianDensity_eq_iff`: Gaussian densities give
  equality in the entropy power inequality exactly when their covariances are proportional
  (Minkowski's determinant inequality).
-/

@[expose] public section

open MeasureTheory Real ProbabilityTheory

namespace InformationTheory

variable {n : ℕ}

/-- The entropy power of an entropy `h` per coordinate: `exp (2h) / (2πe)`. -/
noncomputable def entropyPowerOf (h : ℝ) : ℝ :=
  exp (2 * h) / (2 * π * exp 1)

/-- The entropy power of a density on `ℝⁿ`: `exp (2 H(p) / n) / (2πe)`. -/
noncomputable def entropyPower (p : (Fin n → ℝ) → ℝ) : ℝ :=
  entropyPowerOf (diffEntropy p / n)

/-- The average power per coordinate of a density on `ℝⁿ`: `n⁻¹ ∫ (∑ᵢ xᵢ²) p(x) dx`. -/
noncomputable def averagePower (p : (Fin n → ℝ) → ℝ) : ℝ :=
  (∫ x, (∑ i, x i ^ 2) * p x) / n

/-- The convolution of two densities on `ℝⁿ`: `x ↦ ∫ p(y) q(x - y) dy`. -/
noncomputable def convDensity (p q : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
  fun x ↦ ∫ y, p y * q (x - y)

/-- The entropy power of the entropy `log √(2πeN)` of a Gaussian of variance `N` is `N`. -/
theorem entropyPowerOf_log_sqrt {N : ℝ} (hN : 0 < N) :
    entropyPowerOf (log √(2 * π * exp 1 * N)) = N := by
  sorry

/-- The sum of two independent random vectors with densities `p` and `q` has the density
`convDensity p q`. -/
theorem map_add_eq_withDensity_convDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → (Fin n → ℝ)} {p q : (Fin n → ℝ) → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hXY : IndepFun X Y P) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hPX : P.map X = volume.withDensity fun x ↦ ENNReal.ofReal (p x))
    (hPY : P.map Y = volume.withDensity fun x ↦ ENNReal.ofReal (q x)) :
    P.map (X + Y) = volume.withDensity fun x ↦ ENNReal.ofReal (convDensity p q x) := by
  sorry

/-- The entropy power of a density on `ℝⁿ` (`n > 0`) is at most its average power. -/
theorem entropyPower_le_averagePower (hn : 0 < n) {p : (Fin n → ℝ) → ℝ} (hp : IsProbDensity p)
    (hint : Integrable fun x ↦ negMulLog (p x))
    (h₂ : Integrable fun x ↦ (∑ i, x i ^ 2) * p x) :
    entropyPower p ≤ averagePower p := by
  sorry

/-- **The entropy power inequality** (stated by Shannon 1948; proved by Stam 1959 and Blachman
1965). For densities `p` and `q` on `ℝⁿ` with finite entropies and second moments, the entropy
power of their convolution is at least the sum of their entropy powers. -/
theorem entropyPower_add_entropyPower_le (hn : 0 < n) {p q : (Fin n → ℝ) → ℝ}
    (hp : IsProbDensity p) (hq : IsProbDensity q)
    (hpint : Integrable fun x ↦ negMulLog (p x)) (hqint : Integrable fun x ↦ negMulLog (q x))
    (hp₂ : Integrable fun x ↦ (∑ i, x i ^ 2) * p x)
    (hq₂ : Integrable fun x ↦ (∑ i, x i ^ 2) * q x) :
    entropyPower p + entropyPower q ≤ entropyPower (convDensity p q) := by
  sorry

/-- The entropy power of the convolution of two densities on `ℝⁿ` with finite entropies and
second moments is at most the sum of their average powers. -/
theorem entropyPower_convDensity_le (hn : 0 < n) {p q : (Fin n → ℝ) → ℝ}
    (hp : IsProbDensity p) (hq : IsProbDensity q)
    (hpint : Integrable fun x ↦ negMulLog (p x)) (hqint : Integrable fun x ↦ negMulLog (q x))
    (hp₂ : Integrable fun x ↦ (∑ i, x i ^ 2) * p x)
    (hq₂ : Integrable fun x ↦ (∑ i, x i ^ 2) * q x) :
    entropyPower (convDensity p q) ≤ averagePower p + averagePower q := by
  sorry

/-- Gaussian densities with proportional quadratic forms `K • B` and `B` (`K > 0`) give equality
in the entropy power inequality. -/
theorem entropyPower_add_entropyPower_gaussianDensity (hn : 0 < n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) {K : ℝ} (hK : 0 < K) :
    entropyPower (gaussianDensity (K • B)) + entropyPower (gaussianDensity B) =
      entropyPower (convDensity (gaussianDensity (K • B)) (gaussianDensity B)) := by
  sorry

/-- The entropy power of the Gaussian density of quadratic form `a` (covariance `a⁻¹`) is
`(det a⁻¹)^{1/n}`. -/
theorem entropyPower_gaussianDensity (hn : 0 < n) {a : Matrix (Fin n) (Fin n) ℝ} (ha : a.PosDef) :
    entropyPower (gaussianDensity a) = a⁻¹.det ^ (1 / n : ℝ) := by
  sorry

/-- Two Gaussian densities give equality in the entropy power inequality exactly when their
quadratic forms are proportional. -/
theorem entropyPower_add_entropyPower_gaussianDensity_eq_iff (hn : 0 < n)
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    entropyPower (gaussianDensity A) + entropyPower (gaussianDensity B) =
        entropyPower (convDensity (gaussianDensity A) (gaussianDensity B)) ↔
      ∃ K : ℝ, 0 < K ∧ A = K • B := by
  sorry

end InformationTheory
