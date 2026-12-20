module

public import InformationTheory.Ensembles.Samples

/-! # The asymptotic equipartition property for densities

For a stationary ergodic sequence of real samples whose blocks of `n` successive samples have
densities `p n` with finite entropies, and whose entropy per sample `H` is finite,
`-log p n (X 0, …, X (n - 1)) / n` tends to `H` almost surely: the Shannon–McMillan–Breiman
theorem for densities (Barron 1985; Algoet and Cover 1988). In probability: for large `n`, apart
from a set of probability less than `δ`, `|-log p n / n - H| < ε`.

Consequently, if `V n q` is the smallest volume of a set of `ℝⁿ` that carries probability `q`
under the law of the block of `n` samples, `log (V n q) / n → H` for every `q ∈ (0, 1)`.

## Main definitions

* `InformationTheory.minVolume`

## Main statements

* `InformationTheory.tendsto_neg_log_blockDensity_div`: the almost sure convergence.
* `InformationTheory.tendsto_measure_abs_neg_log_blockDensity_div_sub`: the convergence in
  probability.
* `InformationTheory.tendsto_log_minVolume_div`: the volume of the sets of high probability.
-/

@[expose] public section

open MeasureTheory Real Filter Topology

namespace InformationTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℤ → Ω → ℝ} {p : (n : ℕ) → (Fin n → ℝ) → ℝ} {H : ℝ}

/-- **The Shannon–McMillan–Breiman theorem for densities** (Barron 1985). For a stationary
ergodic sequence of samples with block densities of finite entropy and entropy `H` per sample,
`-log p n (X 0, …, X (n - 1)) / n → H` almost surely. -/
theorem tendsto_neg_log_blockDensity_div (hX : ∀ k, Measurable (X k))
    (herg : IsErgodicSequence X P) (hp : HasBlockDensities X P p)
    (hint : ∀ n, Integrable fun x ↦ negMulLog (p n x)) (hH : HasDiffEntropyRate p H) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ -log (p n (sampleBlock X n ω)) / n) atTop (𝓝 H) := by
  sorry

/-- The asymptotic equipartition property for densities, in probability: for every `ε > 0` the
probability that `|-log p n (X 0, …, X (n - 1)) / n - H| ≥ ε` tends to `0`. -/
theorem tendsto_measure_abs_neg_log_blockDensity_div_sub (hX : ∀ k, Measurable (X k))
    (herg : IsErgodicSequence X P) (hp : HasBlockDensities X P p)
    (hint : ∀ n, Integrable fun x ↦ negMulLog (p n x)) (hH : HasDiffEntropyRate p H) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P {ω | ε ≤ |-log (p n (sampleBlock X n ω)) / n - H|}) atTop (𝓝 0) := by
  sorry

/-- The smallest volume of a measurable set of `ℝⁿ` of probability at least `q` under `μ`. -/
noncomputable def minVolume {n : ℕ} (μ : Measure (Fin n → ℝ)) (q : ℝ) : ENNReal :=
  ⨅ (A : Set (Fin n → ℝ)) (_ : MeasurableSet A) (_ : ENNReal.ofReal q ≤ μ A), volume A

/-- For `0 < q < 1`, the smallest volume `V n q` of a set of probability `q` for the block of `n`
samples satisfies `log (V n q) / n → H`. -/
theorem tendsto_log_minVolume_div (hX : ∀ k, Measurable (X k))
    (herg : IsErgodicSequence X P) (hp : HasBlockDensities X P p)
    (hint : ∀ n, Integrable fun x ↦ negMulLog (p n x)) (hH : HasDiffEntropyRate p H) {q : ℝ}
    (hq₀ : 0 < q) (hq₁ : q < 1) :
    Tendsto (fun n : ℕ ↦ log (minVolume (P.map (sampleBlock X n)) q).toReal / n) atTop
      (𝓝 H) := by
  sorry

end InformationTheory
