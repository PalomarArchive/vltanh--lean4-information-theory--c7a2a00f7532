module

public import InformationTheory.Differential.Basic
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio

/-! # The entropy of a law and the entropy of its density

A probability measure `μ`, absolutely continuous with respect to a σ-finite measure `ν`, has the
density `p = dμ/dν`, its Radon–Nikodym derivative. The entropy `-∫ p log p dν` of the density is
`-∫ log (dμ/dν) dμ`, minus the mean of the logarithm of the likelihood ratio (`MeasureTheory.llr`),
which depends on the law alone. This file has the two directions: from a law to its density, and
from a density to the law that it defines. An isomorphism that preserves the reference measures, a
translation of `ℝⁿ` for example, preserves the entropies of the laws.

## Main statements

* `InformationTheory.isProbDensity_toReal_rnDeriv`,
  `InformationTheory.withDensity_ofReal_toReal_rnDeriv`: the density of a law.
* `InformationTheory.diffEntropy_toReal_rnDeriv`,
  `InformationTheory.integrable_negMulLog_toReal_rnDeriv_iff`: its entropy.
* `InformationTheory.IsProbDensity.integral_llr_withDensity`,
  `InformationTheory.IsProbDensity.integrable_llr_withDensity_iff`: the entropy of the law of a
  density.
* `InformationTheory.integral_llr_map`, `InformationTheory.integrable_llr_map_iff`: the entropy of
  the image of a law by an isomorphism that preserves the reference measures.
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

section Map

variable {β : Type*} [MeasurableSpace β] {ν' : Measure β} {μ : Measure α}

theorem absolutelyContinuous_map_iff (e : α ≃ᵐ β) (he : MeasurePreserving e ν ν') :
    μ.map e ≪ ν' ↔ μ ≪ ν := by
  rw [← he.map_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ h.map e.measurable⟩
  have := h.map e.symm.measurable
  rwa [Measure.map_map e.symm.measurable e.measurable,
    Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id,
    Measure.map_id] at this

variable [SigmaFinite ν] [IsFiniteMeasure μ]

/-- The logarithm of the density of the image of a law by an isomorphism that preserves the
reference measures. -/
theorem llr_map_ae_eq (e : α ≃ᵐ β) (he : MeasurePreserving e ν ν') (h : μ ≪ ν) :
    (fun x ↦ llr (μ.map e) ν' (e x)) =ᵐ[μ] llr μ ν := by
  have := e.measurableEmbedding.rnDeriv_map μ ν
  rw [he.map_eq] at this
  filter_upwards [h.ae_le this] with x hx
  rw [llr, hx, llr]

/-- The image of a law by an isomorphism that preserves the reference measures has a finite entropy
exactly when the law has one. -/
theorem integrable_llr_map_iff (e : α ≃ᵐ β) (he : MeasurePreserving e ν ν') (h : μ ≪ ν) :
    Integrable (llr (μ.map e) ν') (μ.map e) ↔ Integrable (llr μ ν) μ := by
  rw [e.measurableEmbedding.integrable_map_iff]
  exact integrable_congr (llr_map_ae_eq e he h)

/-- An isomorphism that preserves the reference measures preserves the entropy of a law. -/
theorem integral_llr_map (e : α ≃ᵐ β) (he : MeasurePreserving e ν ν') (h : μ ≪ ν) :
    ∫ y, llr (μ.map e) ν' y ∂(μ.map e) = ∫ x, llr μ ν x ∂μ := by
  rw [e.measurableEmbedding.integral_map, integral_congr_ae (llr_map_ae_eq e he h)]

end Map

end InformationTheory
