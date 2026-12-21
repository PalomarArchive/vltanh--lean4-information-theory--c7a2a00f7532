module

public import InformationTheory.RateDistortion.Basic

/-! # The rate decreases when more error is allowed

For the mean square error, `R(N') ≤ R(N)` when `N ≤ N'`, for any source: independent noise of power
`N' - N` added to the recovered message of a system of mean square error `N` gives a system of mean
square error `N'`, and an operation on the recovered message does not increase the mutual
information. So the systems of mean square error at most `N` have a rate at least that of the
systems of mean square error exactly `N`.

For another distance the rate need not be monotone. For the frequency of errors and a source of `n`
independent fair binary digits, the rate for the frequency `1/2` is `0`, by a recovered message
independent of the source, while a frequency `1` determines the source, and the rate is `n log 2`
(`InformationTheory.rateAtFidelity_hammingDist_half`,
`InformationTheory.rateAtFidelity_hammingDist_one`).

## Main statements

* `InformationTheory.mutualInfoMeasure_compProd_comp_left_le`: an operation on the recovered
  message.
* `InformationTheory.rateAtFidelity_meanSqError_anti`
* `InformationTheory.rateAtFidelity_meanSqError_le_mutualInfoMeasure`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter

open scoped ENNReal

namespace InformationTheory

/-- An operation `η` on the recovered message does not increase the mutual information. -/
theorem mutualInfoMeasure_compProd_comp_left_le {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (μ : Measure α) [IsProbabilityMeasure μ]
    (κ : Kernel α β) [IsMarkovKernel κ] (η : Kernel β γ) [IsMarkovKernel η] :
    mutualInfoMeasure (μ ⊗ₘ (η ∘ₖ κ)) ≤ mutualInfoMeasure (μ ⊗ₘ κ) := by
  have h := mutualInfoMeasure_compProd_comp_le μ Kernel.id κ η
  rwa [Kernel.comp_id, Measure.id_comp] at h

variable {n : ℕ}

/-- The joint law of `x` and `y + z`, with `z` white Gaussian noise of power `v` independent of
`(x, y)`. -/
theorem compProd_gaussianSystem_comp (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (κ : Kernel (Fin n → ℝ) (Fin n → ℝ)) [IsMarkovKernel κ] (v : ℝ) :
    μ ⊗ₘ (gaussianSystem n 1 v ∘ₖ κ) =
      ((μ ⊗ₘ κ).prod (whiteNoise n v)).map fun p ↦ (p.1.1, p.1.2 + p.2) := by
  have hg : Measurable fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) ↦
      (p.1.1, p.1.2 + p.2) := by fun_prop
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  have ht' : Measurable fun y ↦ gaussianSystem n 1 v y t := Kernel.measurable_coe _ ht
  rw [Measure.map_apply hg (hs.prod ht), Measure.prod_apply (hg (hs.prod ht)),
    Measure.compProd_apply_prod hs ht]
  have h1 : ∀ z : (Fin n → ℝ) × (Fin n → ℝ), whiteNoise n v (Prod.mk z ⁻¹'
      ((fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) ↦ (p.1.1, p.1.2 + p.2)) ⁻¹' s ×ˢ t)) =
        (s ×ˢ (Set.univ : Set (Fin n → ℝ))).indicator
          (fun z ↦ gaussianSystem n 1 v z.2 t) z := fun z ↦ by
    by_cases hz : z.1 ∈ s
    · rw [Set.indicator_of_mem (by simpa using hz), gaussianSystem_apply,
        Measure.map_apply (measurable_const_add _) ht, one_smul]
      congr 1
      ext w
      simp [hz]
    · rw [Set.indicator_of_notMem (by simpa using hz)]
      convert! measure_empty (μ := whiteNoise n v)
      ext w
      simp [hz]
  have hm : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ gaussianSystem n 1 v z.2 t :=
    ht'.comp measurable_snd
  simp_rw [h1]
  rw [lintegral_indicator (hs.prod MeasurableSet.univ),
    Measure.setLIntegral_compProd hm hs MeasurableSet.univ]
  simp only [Kernel.comp_apply' _ _ _ ht, Measure.restrict_univ]

/-- Independent noise of power `v` added to the recovered message adds `v` to the mean square
error. -/
theorem integral_meanSqError_gaussianSystem_comp (hn : 0 < n) {μ : Measure (Fin n → ℝ)}
    [IsProbabilityMeasure μ] {κ : Kernel (Fin n → ℝ) (Fin n → ℝ)} [IsMarkovKernel κ]
    (hi : Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ meanSqError z.1 z.2) (μ ⊗ₘ κ)) {v : ℝ}
    (hv : 0 ≤ v) :
    Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ meanSqError z.1 z.2)
        (μ ⊗ₘ (gaussianSystem n 1 v ∘ₖ κ)) ∧
      ∫ z : (Fin n → ℝ) × (Fin n → ℝ), meanSqError z.1 z.2 ∂(μ ⊗ₘ (gaussianSystem n 1 v ∘ₖ κ)) =
        ∫ z : (Fin n → ℝ) × (Fin n → ℝ), meanSqError z.1 z.2 ∂(μ ⊗ₘ κ) + v := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  set P := μ ⊗ₘ κ with hP
  -- the law of the error `x - y`
  have hsub : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ z.1 - z.2 := by fun_prop
  set E := P.map fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ z.1 - z.2 with hE
  have hEp : IsProbabilityMeasure E :=
    (Measure.isProbabilityMeasure_map_iff hsub.aemeasurable).2 inferInstance
  have hsqm : AEStronglyMeasurable (fun e : Fin n → ℝ ↦ ∑ i, e i ^ 2) E :=
    (by fun_prop : Continuous fun e : Fin n → ℝ ↦ ∑ i, e i ^ 2).aestronglyMeasurable
  have hmse : (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ n * meanSqError z.1 z.2) =
      (fun e : Fin n → ℝ ↦ ∑ i, e i ^ 2) ∘ fun z ↦ z.1 - z.2 := by
    funext z
    simp only [Function.comp, Pi.sub_apply, meanSqError]
    field_simp
  have hEi : Integrable (fun e : Fin n → ℝ ↦ ∑ i, e i ^ 2) E := by
    rw [hE, integrable_map_measure hsqm hsub.aemeasurable, ← hmse]
    exact hi.const_mul _
  have hEv : ∫ e : Fin n → ℝ, ∑ i, e i ^ 2 ∂E =
      n * ∫ z : (Fin n → ℝ) × (Fin n → ℝ), meanSqError z.1 z.2 ∂P := by
    rw [hE, integral_map hsub.aemeasurable hsqm, ← integral_const_mul, hmse]
    rfl
  obtain ⟨h1, h2⟩ := integral_sum_sq_add_whiteNoise hEi hv 1 (-1)
  have hprod : E.prod (whiteNoise n v) = (P.prod (whiteNoise n v)).map
      (Prod.map (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ z.1 - z.2) id) := by
    rw [← Measure.map_prod_map P (whiteNoise n v) hsub measurable_id, Measure.map_id]
  have hsub' := hsub.prodMap (measurable_id (α := Fin n → ℝ))
  have hm1 : Continuous fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
      ∑ i, (1 * p.1 i + -1 * p.2 i) ^ 2 := by fun_prop
  have hg : Measurable fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) ↦
      (p.1.1, p.1.2 + p.2) := by fun_prop
  have hm2 : Continuous fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ meanSqError z.1 z.2 := by
    unfold meanSqError; fun_prop
  have he : ((fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ meanSqError z.1 z.2) ∘
      fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) ↦ (p.1.1, p.1.2 + p.2)) =
      fun p ↦ (((fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ ∑ i, (1 * p.1 i + -1 * p.2 i) ^ 2) ∘
        Prod.map (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ z.1 - z.2) id) p : ℝ) / (n : ℝ) := by
    funext p
    simp only [Function.comp, meanSqError, Prod.map_fst, Prod.map_snd, id_eq, Pi.sub_apply,
      Pi.add_apply]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hprod] at h1 h2
  rw [integrable_map_measure hm1.aestronglyMeasurable hsub'.aemeasurable] at h1
  rw [integral_map hsub'.aemeasurable hm1.aestronglyMeasurable] at h2
  rw [compProd_gaussianSystem_comp]
  constructor
  · rw [integrable_map_measure hm2.aestronglyMeasurable hg.aemeasurable, he]
    exact h1.div_const _
  · rw [integral_map hg.aemeasurable hm2.aestronglyMeasurable]
    have h3 := congrArg (fun F : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) → ℝ ↦
      ∫ p, F p ∂(P.prod (whiteNoise n v))) he
    refine h3.trans ?_
    rw [integral_div]
    refine (congrArg (· / (n : ℝ)) h2).trans ?_
    rw [hEv]
    field_simp

/-- **More error, less rate.** For the mean square error on `n ≥ 1` samples, the rate of any source
does not increase with the error allowed. -/
theorem rateAtFidelity_meanSqError_anti (hn : 0 < n) (μ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] : Antitone (rateAtFidelity μ (meanSqError (n := n))) := by
  intro N N' hNN'
  refine le_iInf fun κ ↦ le_iInf fun hκ ↦ le_iInf fun hi ↦ le_iInf fun hv ↦ ?_
  obtain ⟨h1, h2⟩ := integral_meanSqError_gaussianSystem_comp hn hi (sub_nonneg.2 hNN')
  refine iInf_le_of_le (gaussianSystem n 1 (N' - N) ∘ₖ κ) <| iInf_le_of_le inferInstance <|
    iInf_le_of_le h1 <| iInf_le_of_le (by rw [h2, hv]; ring) ?_
  exact mutualInfoMeasure_compProd_comp_left_le μ κ _

/-- A system of mean square error at most `N` has a mutual information at least equal to the rate
of the source for the mean square error `N`. -/
theorem rateAtFidelity_meanSqError_le_mutualInfoMeasure (hn : 0 < n) (μ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] (κ : Kernel (Fin n → ℝ) (Fin n → ℝ)) [IsMarkovKernel κ]
    (hi : Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ meanSqError z.1 z.2) (μ ⊗ₘ κ)) {N : ℝ}
    (hN : ∫ z : (Fin n → ℝ) × (Fin n → ℝ), meanSqError z.1 z.2 ∂(μ ⊗ₘ κ) ≤ N) :
    rateAtFidelity μ meanSqError N ≤ mutualInfoMeasure (μ ⊗ₘ κ) :=
  (rateAtFidelity_meanSqError_anti hn μ hN).trans <|
    iInf_le_of_le κ <| iInf_le_of_le inferInstance <| iInf_le_of_le hi <| iInf_le_of_le rfl le_rfl

end InformationTheory
