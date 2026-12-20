module

public import InformationTheory.Differential.Basic
public import InformationTheory.Entropy.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

/-! # The mutual information of a joint probability measure

The mutual information of a joint law `P` of two chance variables `x` and `y` is the
Kullback–Leibler divergence of `P` from the product `P_x × P_y` of its marginals, a value in
`[0, ∞]`. It needs no density: it is defined for every pair of measurable spaces, and for discrete
laws, for laws with densities and for laws of neither kind.

When `P` has a density `p(x, y)` with respect to a product measure `μ × ν`,
`I(P) = ∫∫ p(x, y) log (p(x, y) / (p(x) p(y))) dμ dν`, and when the entropies are finite this is
`H(x) - H_y(x) = H(y) - H_x(y)`. For finite alphabets it is the mutual information of the vector of
probabilities. The mutual information does not change when `x` and `y` are transformed by
measurable bijections with measurable inverses. A continuous variable carries an infinite amount of
information about itself: the law of `(x, x)` for an `x` with no atoms has infinite mutual
information.

## Main definitions

* `InformationTheory.mutualInfoMeasure`

## Main statements

* `InformationTheory.mutualInfoMeasure_withDensity_eq`,
  `InformationTheory.mutualInfoMeasure_withDensity_eq_diffEntropy_sub`: laws with densities.
* `InformationTheory.mutualInfoMeasure_eq_mutualInfo`: finite alphabets.
* `InformationTheory.mutualInfoMeasure_map_prodMap_measurableEquiv`: invariance under measurable
  bijections.
* `InformationTheory.mutualInfoMeasure_map_swap`: symmetry.
* `InformationTheory.mutualInfoMeasure_map_diag_eq_top`
-/

@[expose] public section

open MeasureTheory Real

open scoped ENNReal

namespace InformationTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The mutual information of a joint law `P` of `(x, y)`: the Kullback–Leibler divergence of `P`
from the product of its marginals, `I(P) = D(P ‖ P_x × P_y)`, in natural units. -/
noncomputable def mutualInfoMeasure (P : Measure (α × β)) : ℝ≥0∞ :=
  klDiv P (P.fst.prod P.snd)

section Density

variable {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]

/-- For a joint density `p(x, y)` with respect to `μ × ν`, the mutual information is
`∫∫ p(x, y) log (p(x, y) / (p(x) p(y)))`, the integral being integrable. -/
theorem mutualInfoMeasure_withDensity_eq {p : α × β → ℝ} (hp : IsProbDensity p (μ.prod ν))
    (hint : Integrable (fun z ↦ p z * log (p z / (densityFst p ν z.1 * densitySnd p μ z.2)))
      (μ.prod ν)) :
    mutualInfoMeasure ((μ.prod ν).withDensity fun z ↦ ENNReal.ofReal (p z)) =
      ENNReal.ofReal
        (∫ z, p z * log (p z / (densityFst p ν z.1 * densitySnd p μ z.2)) ∂(μ.prod ν)) := by
  sorry

/-- For a joint density `p(x, y)` with respect to `μ × ν` whose joint and marginal entropies are
finite, the mutual information is `H(x) - H_y(x)`, and also `H(y) - H_x(y)`. The conditional
entropy `H_y(x)` is `condDiffEntropy` of the density with its coordinates exchanged. -/
theorem mutualInfoMeasure_withDensity_eq_diffEntropy_sub {p : α × β → ℝ}
    (hp : IsProbDensity p (μ.prod ν))
    (hint : Integrable (fun z ↦ negMulLog (p z)) (μ.prod ν))
    (hint₁ : Integrable (fun x ↦ negMulLog (densityFst p ν x)) μ)
    (hint₂ : Integrable (fun y ↦ negMulLog (densitySnd p μ y)) ν) :
    mutualInfoMeasure ((μ.prod ν).withDensity fun z ↦ ENNReal.ofReal (p z)) =
        ENNReal.ofReal (diffEntropy (densityFst p ν) μ - condDiffEntropy (fun z ↦ p z.swap) ν μ) ∧
      mutualInfoMeasure ((μ.prod ν).withDensity fun z ↦ ENNReal.ofReal (p z)) =
        ENNReal.ofReal (diffEntropy (densitySnd p μ) ν - condDiffEntropy p μ ν) := by
  sorry

/-- With finite joint and marginal entropies, `H(x) - H_y(x)` is the integral
`∫∫ p(x, y) log (p(x, y) / (p(x) p(y)))`. -/
theorem diffEntropy_sub_condDiffEntropy_eq_integral {p : α × β → ℝ}
    (hp : IsProbDensity p (μ.prod ν))
    (hint : Integrable (fun z ↦ negMulLog (p z)) (μ.prod ν))
    (hint₁ : Integrable (fun x ↦ negMulLog (densityFst p ν x)) μ)
    (hint₂ : Integrable (fun y ↦ negMulLog (densitySnd p μ y)) ν) :
    diffEntropy (densityFst p ν) μ - condDiffEntropy (fun z ↦ p z.swap) ν μ =
      ∫ z, p z * log (p z / (densityFst p ν z.1 * densitySnd p μ z.2)) ∂(μ.prod ν) := by
  sorry

end Density

/-- For finite alphabets, in which every set is measurable, the mutual information of a joint
law is the mutual information `H(x) - H_y(x)` of its vector of probabilities. -/
theorem mutualInfoMeasure_eq_mutualInfo [Fintype α] [Fintype β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] (P : Measure (α × β)) [IsProbabilityMeasure P] :
    mutualInfoMeasure P = ENNReal.ofReal (mutualInfo fun z ↦ P.real {z}) := by
  sorry

variable {α' β' : Type*} [MeasurableSpace α'] [MeasurableSpace β']

/-- The mutual information does not change when `x` and `y` are transformed by measurable
bijections with measurable inverses. -/
theorem mutualInfoMeasure_map_prodMap_measurableEquiv (e : α ≃ᵐ α') (f : β ≃ᵐ β')
    (P : Measure (α × β)) [IsFiniteMeasure P] :
    mutualInfoMeasure (P.map (Prod.map e f)) = mutualInfoMeasure P := by
  sorry

/-- The mutual information is symmetric. -/
theorem mutualInfoMeasure_map_swap (P : Measure (α × β)) [IsFiniteMeasure P] :
    mutualInfoMeasure (P.map Prod.swap) = mutualInfoMeasure P := by
  sorry

/-- A variable with no atoms has infinite mutual information with itself: the law of `(x, x)`
charges the diagonal, which the product of the marginals does not. -/
theorem mutualInfoMeasure_map_diag_eq_top [MeasurableEq α] (μ : Measure α) [IsProbabilityMeasure μ]
    [NoAtoms μ] :
    mutualInfoMeasure (μ.map fun x ↦ (x, x)) = ⊤ := by
  sorry

end InformationTheory
