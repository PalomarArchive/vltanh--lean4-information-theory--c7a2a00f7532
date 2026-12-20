module

public import InformationTheory.Ensembles.Samples

/-! # The entropy power inequality for sequences of samples

For two independent stationary sequences of samples with entropy powers `N̄₁`, `N̄₂` and powers
`N₁ = E X₀²`, `N₂ = E Z₀²`, the entropy power `N̄₃` of their sum satisfies
`N̄₁ + N̄₂ ≤ N̄₃ ≤ N₁ + N₂`. The lower bound is the entropy power inequality applied to the blocks
of `n` samples, in the limit; the upper bound is the maximum entropy of a Gaussian sequence of
the same power.

## Main statements

* `InformationTheory.HasDiffEntropyRate.entropyPowerOf_add_le`
-/

@[expose] public section

open MeasureTheory Real ProbabilityTheory

namespace InformationTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The entropy power inequality for independent stationary sequences, with the upper bound by
the sum of the powers: `N̄₁ + N̄₂ ≤ N̄₃ ≤ N₁ + N₂`. -/
theorem HasDiffEntropyRate.entropyPowerOf_add_le {X Z : ℤ → Ω → ℝ}
    {p q r : (n : ℕ) → (Fin n → ℝ) → ℝ} {H₁ H₂ H₃ : ℝ}
    (hH₁ : HasDiffEntropyRate p H₁) (hH₂ : HasDiffEntropyRate q H₂)
    (hH₃ : HasDiffEntropyRate r H₃)
    (hX : ∀ k, Measurable (X k)) (hZ : ∀ k, Measurable (Z k))
    (hind : IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ Z k ω) P)
    (hXstat : IsStationarySequence X P) (hZstat : IsStationarySequence Z P)
    (hX₂ : Integrable (fun ω ↦ X 0 ω ^ 2) P) (hZ₂ : Integrable (fun ω ↦ Z 0 ω ^ 2) P)
    (hp : HasBlockDensities X P p) (hq : HasBlockDensities Z P q)
    (hr : HasBlockDensities (fun k ω ↦ X k ω + Z k ω) P r)
    (hpint : ∀ n, Integrable fun x ↦ negMulLog (p n x))
    (hqint : ∀ n, Integrable fun x ↦ negMulLog (q n x)) :
    entropyPowerOf H₁ + entropyPowerOf H₂ ≤ entropyPowerOf H₃ ∧
      entropyPowerOf H₃ ≤ (∫ ω, X 0 ω ^ 2 ∂P) + ∫ ω, Z 0 ω ^ 2 ∂P := by
  sorry

end InformationTheory
