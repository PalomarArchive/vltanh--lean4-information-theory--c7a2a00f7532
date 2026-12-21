module

public import InformationTheory.Entropy.Properties
public import InformationTheory.MutualInfo.DataProcessing
public import InformationTheory.RateDistortion.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! # A code is a system of transmission of rate at most `log M`

The mutual information between a message and one of `M` numbers is at most `log M`, the largest
entropy of the number. A source code, with the encoder `f` into `M` numbers and the decoder `g`, is
the system of transmission that recovers `g (f x)` when `x` is sent; its mutual information is at
most that between `x` and the number `f x`, by data processing. So the rate of the source for the
evaluation of the code is at most `log M`, from the definition of the rate as a greatest lower
bound (`rateAtFidelity_integral_sourceCode_le`).

## Main statements

* `InformationTheory.mutualInfoMeasure_le_log`
* `InformationTheory.exists_kernel_of_sourceCode`
* `InformationTheory.rateAtFidelity_integral_sourceCode_le`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real

open scoped ENNReal

namespace InformationTheory

/-- The mutual information of a finite distribution is at most the entropy of its second
coordinate. -/
theorem mutualInfo_le_entropy_marginalSnd {ι κ : Type*} [Fintype ι] [Fintype κ] {p : ι × κ → ℝ}
    (hp : ∀ z, 0 ≤ p z) : mutualInfo p ≤ entropy (marginalSnd p) := by
  have h1 := condEntropy_eq_entropy_sub (p := swapDist p) fun z ↦ hp _
  have h2 := condEntropy_eq_entropy_sub hp
  have h3 := condEntropy_nonneg hp
  rw [entropy_swapDist, marginalFst_swapDist] at h1
  rw [mutualInfo]
  linarith

/-- The mutual information between a message and one of `M` numbers is at most `log M`. -/
theorem mutualInfoMeasure_le_log {α : Type*} [MeasurableSpace α] {M : ℕ}
    (P : Measure (α × Fin M)) [IsProbabilityMeasure P] :
    mutualInfoMeasure P ≤ ENNReal.ofReal (log M) := by
  rw [← iSupPartitionMutualInfo_eq]
  refine iSup_le fun k ↦ iSup_le fun l ↦ iSup_le fun f ↦ iSup_le fun g ↦ iSup_le fun hf ↦
    iSup_le fun _ ↦ ENNReal.ofReal_le_ofReal ?_
  have h1 := partitionMutualInfo_comp_le P hf measurable_id id g
  refine h1.trans ?_
  have hp : ∀ z, 0 ≤ cellDist P f id z := fun z ↦ measureReal_nonneg
  have hsum : ∑ z, cellDist P f id z = 1 := by
    have hh := hf.prodMap (measurable_id (α := Fin M))
    have h2 : ∀ z, cellDist P f id z = (P.map (Prod.map f id)).real {z} := fun z ↦ by
      rw [map_measureReal_apply hh (measurableSet_singleton z), cellDist]
      congr 1
      ext; simp [Prod.ext_iff]
    have : IsProbabilityMeasure (P.map (Prod.map f id)) :=
      (Measure.isProbabilityMeasure_map_iff hh.aemeasurable).2 inferInstance
    rw [Finset.sum_congr rfl fun z _ ↦ h2 z, sum_measureReal_singleton]
    simp
  refine (mutualInfo_le_entropy_marginalSnd hp).trans ?_
  have h3 := (entropy_le_log_card (marginalSnd_isProb ⟨hp, hsum⟩)).1
  rwa [Fintype.card_fin] at h3

/-- **A code is a system of rate at most `log M`.** For a source of law `μ`, an encoder `f` into `M`
numbers and a decoder `g`, the system that recovers `g (f x)` when `x` is sent has a mutual
information at most `log M`, and the evaluation of the code. -/
theorem exists_kernel_of_sourceCode {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] {ρ : α → β → ℝ}
    (hρ : Measurable (Function.uncurry ρ)) {M : ℕ} {f : α → Fin M} (hf : Measurable f)
    (g : Fin M → β) (hint : Integrable (fun x ↦ ρ x (g (f x))) μ) :
    ∃ κ : Kernel α β, IsMarkovKernel κ ∧ mutualInfoMeasure (μ ⊗ₘ κ) ≤ ENNReal.ofReal (log M) ∧
      Integrable (fun z ↦ ρ z.1 z.2) (μ ⊗ₘ κ) ∧
      ∫ z, ρ z.1 z.2 ∂(μ ⊗ₘ κ) = ∫ x, ρ x (g (f x)) ∂μ := by
  have hg : Measurable g := measurable_of_finite g
  have hgf : Measurable fun x ↦ g (f x) := hg.comp hf
  have hP : μ ⊗ₘ Kernel.deterministic _ hgf = μ.map fun x ↦ (x, g (f x)) :=
    Measure.compProd_deterministic hgf
  have hm : Measurable fun x ↦ (x, g (f x)) := measurable_id.prodMk hgf
  have hm' : Measurable fun x ↦ (x, f x) := measurable_id.prodMk hf
  have hρm : AEStronglyMeasurable (fun z : α × β ↦ ρ z.1 z.2) (μ.map fun x ↦ (x, g (f x))) :=
    Measurable.aestronglyMeasurable hρ
  refine ⟨Kernel.deterministic _ hgf, inferInstance, ?_, ?_, ?_⟩
  · have : IsProbabilityMeasure (μ.map fun x ↦ (x, f x)) :=
      (Measure.isProbabilityMeasure_map_iff hm'.aemeasurable).2 inferInstance
    have e : μ.map (fun x ↦ (x, g (f x))) = (μ.map fun x ↦ (x, f x)).map (Prod.map id g) := by
      rw [Measure.map_map (measurable_id.prodMap hg) hm']
      rfl
    rw [hP, e]
    exact (mutualInfoMeasure_map_prodMap_le _ measurable_id hg).trans (mutualInfoMeasure_le_log _)
  · rw [hP, integrable_map_measure hρm hm.aemeasurable]
    exact hint
  · rw [hP, integral_map hm.aemeasurable hρm]

/-- For a source of law `μ`, an encoder `f` into `M` numbers and a decoder `g`, the rate of the
source for the evaluation of the code is at most `log M`. -/
theorem rateAtFidelity_integral_sourceCode_le {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) [IsProbabilityMeasure μ] {ρ : α → β → ℝ}
    (hρ : Measurable (Function.uncurry ρ)) {M : ℕ} {f : α → Fin M} (hf : Measurable f)
    (g : Fin M → β) (hint : Integrable (fun x ↦ ρ x (g (f x))) μ) :
    rateAtFidelity μ ρ (∫ x, ρ x (g (f x)) ∂μ) ≤ ENNReal.ofReal (log M) := by
  obtain ⟨κ, hκ, hI, hi, hv⟩ := exists_kernel_of_sourceCode μ hρ hf g hint
  exact iInf_le_of_le κ (iInf_le_of_le hκ (iInf_le_of_le hi (iInf_le_of_le hv hI)))

end InformationTheory
