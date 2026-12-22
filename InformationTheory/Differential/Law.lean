module

public import InformationTheory.Differential.Basic
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio

/-! # The entropy of a law and the entropy of its density

A probability measure `μ`, absolutely continuous with respect to a σ-finite measure `ν`, has the
density `p = dμ/dν`, its Radon–Nikodym derivative. The entropy `-∫ p log p dν` of the density is
`-∫ log (dμ/dν) dμ`, minus the mean of the logarithm of the likelihood ratio (`MeasureTheory.llr`),
which depends on the law alone. This file has the two directions: from a law to its density, and
from a density to the law that it defines.

## Main statements

* `InformationTheory.isProbDensity_toReal_rnDeriv`,
  `InformationTheory.withDensity_ofReal_toReal_rnDeriv`: the density of a law.
* `InformationTheory.diffEntropy_toReal_rnDeriv`,
  `InformationTheory.integrable_negMulLog_toReal_rnDeriv_iff`: its entropy.
* `InformationTheory.IsProbDensity.integral_llr_withDensity`,
  `InformationTheory.IsProbDensity.integrable_llr_withDensity_iff`: the entropy of the law of a
  density.
-/

@[expose] public section

open MeasureTheory Real
open scoped ENNReal

namespace InformationTheory

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}

section Law

variable {μ : Measure α} [IsProbabilityMeasure μ] [SigmaFinite ν]

/-- The Radon–Nikodym derivative of a law is a probability density. -/
theorem isProbDensity_toReal_rnDeriv (h : μ ≪ ν) :
    IsProbDensity (fun x ↦ (μ.rnDeriv ν x).toReal) ν :=
  ⟨fun _ ↦ ENNReal.toReal_nonneg, integrable_toReal_of_lintegral_ne_top
    (Measure.measurable_rnDeriv μ ν).aemeasurable (Measure.lintegral_rnDeriv_lt_top μ ν).ne, by
    rw [Measure.integral_toReal_rnDeriv h, probReal_univ]⟩

/-- A law is given by its density. -/
theorem withDensity_ofReal_toReal_rnDeriv (h : μ ≪ ν) :
    ν.withDensity (fun x ↦ ENNReal.ofReal (μ.rnDeriv ν x).toReal) = μ := by
  conv_rhs => rw [← Measure.withDensity_rnDeriv_eq μ ν h]
  refine withDensity_congr_ae ?_
  filter_upwards [Measure.rnDeriv_lt_top μ ν] with x hx using ENNReal.ofReal_toReal hx.ne

/-- The entropy of the density of a law is minus the mean of its logarithm. -/
theorem diffEntropy_toReal_rnDeriv (h : μ ≪ ν) :
    diffEntropy (fun x ↦ (μ.rnDeriv ν x).toReal) ν = -∫ x, llr μ ν x ∂μ := by
  rw [diffEntropy, ← integral_rnDeriv_mul_log h, ← integral_neg]
  exact integral_congr_ae (.of_forall fun x ↦ neg_mul _ _)

/-- The density of a law has a finite entropy exactly when its logarithm is integrable. -/
theorem integrable_negMulLog_toReal_rnDeriv_iff (h : μ ≪ ν) :
    Integrable (fun x ↦ negMulLog (μ.rnDeriv ν x).toReal) ν ↔ Integrable (llr μ ν) μ := by
  rw [← integrable_rnDeriv_mul_log_iff h, ← integrable_neg_iff]
  exact integrable_congr (.of_forall fun x ↦ (neg_eq_iff_eq_neg.2 (neg_mul _ _)))

end Law

section Density

variable {p : α → ℝ}

theorem IsProbDensity.isProbabilityMeasure_withDensity (hp : IsProbDensity p ν) :
    IsProbabilityMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (p x)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hp.2.1 (.of_forall hp.1), hp.2.2, ENNReal.ofReal_one]

variable [SigmaFinite ν]

/-- The Radon–Nikodym derivative of the law of a density is the density. -/
theorem IsProbDensity.toReal_rnDeriv_withDensity (hp : IsProbDensity p ν) :
    (fun x ↦ ((ν.withDensity fun x ↦ ENNReal.ofReal (p x)).rnDeriv ν x).toReal) =ᵐ[ν] p := by
  filter_upwards [Measure.rnDeriv_withDensity₀ ν hp.2.1.aemeasurable.ennreal_ofReal] with x hx
  rw [hx, ENNReal.toReal_ofReal (hp.1 x)]

/-- The law of a density `p` has the entropy `-∫ p log p` of the density. -/
theorem IsProbDensity.integral_llr_withDensity (hp : IsProbDensity p ν) :
    -∫ x, llr (ν.withDensity fun x ↦ ENNReal.ofReal (p x)) ν x
      ∂(ν.withDensity fun x ↦ ENNReal.ofReal (p x)) = diffEntropy p ν := by
  have := hp.isProbabilityMeasure_withDensity
  rw [← diffEntropy_toReal_rnDeriv (withDensity_absolutelyContinuous _ _)]
  exact integral_congr_ae (hp.toReal_rnDeriv_withDensity.mono fun x hx ↦ by
    simp only at hx ⊢; rw [hx])

/-- The law of a density has a finite entropy exactly when the density has one. -/
theorem IsProbDensity.integrable_llr_withDensity_iff (hp : IsProbDensity p ν) :
    Integrable (llr (ν.withDensity fun x ↦ ENNReal.ofReal (p x)) ν)
      (ν.withDensity fun x ↦ ENNReal.ofReal (p x)) ↔ Integrable (fun x ↦ negMulLog (p x)) ν := by
  have := hp.isProbabilityMeasure_withDensity
  rw [← integrable_negMulLog_toReal_rnDeriv_iff (withDensity_absolutelyContinuous _ _)]
  exact integrable_congr (hp.toReal_rnDeriv_withDensity.mono fun x hx ↦ by
    simp only at hx ⊢; rw [hx])

end Density

end InformationTheory
