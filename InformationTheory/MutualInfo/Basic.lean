module

public import InformationTheory.Differential.Basic
public import InformationTheory.Entropy.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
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

/-- The Kullback–Leibler divergence of two laws with densities `p` and `g` with respect to the same
measure is `∫ p log (p / g)`. -/
theorem klDiv_withDensity_ofReal {γ : Type*} [MeasurableSpace γ] {ρ : Measure γ} [SigmaFinite ρ]
    {p g : γ → ℝ} (hp : IsProbDensity p ρ) (hg : IsProbDensity g ρ)
    (h₀ : ∀ᵐ x ∂ρ, g x = 0 → p x = 0)
    (hint : Integrable (fun x ↦ p x * log (p x / g x)) ρ) :
    klDiv (ρ.withDensity fun x ↦ ENNReal.ofReal (p x))
        (ρ.withDensity fun x ↦ ENNReal.ofReal (g x)) =
      ENNReal.ofReal (∫ x, p x * log (p x / g x) ∂ρ) := by
  have hpm : AEMeasurable (fun x ↦ ENNReal.ofReal (p x)) ρ := hp.2.1.aemeasurable.ennreal_ofReal
  have hgm : AEMeasurable (fun x ↦ ENNReal.ofReal (g x)) ρ := hg.2.1.aemeasurable.ennreal_ofReal
  have hrm : AEMeasurable (fun x ↦ ENNReal.ofReal (p x / g x)) ρ :=
    (hp.2.1.aemeasurable.div hg.2.1.aemeasurable).ennreal_ofReal
  set P := ρ.withDensity fun x ↦ ENNReal.ofReal (p x) with hP
  set Q := ρ.withDensity fun x ↦ ENNReal.ofReal (g x) with hQ
  have hPu : P Set.univ = 1 := by
    rw [hP, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hp.2.1 (Filter.Eventually.of_forall hp.1), hp.2.2,
      ENNReal.ofReal_one]
  have hQu : Q Set.univ = 1 := by
    rw [hQ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg.2.1 (Filter.Eventually.of_forall hg.1), hg.2.2,
      ENNReal.ofReal_one]
  have : IsProbabilityMeasure P := ⟨hPu⟩
  have : IsProbabilityMeasure Q := ⟨hQu⟩
  have hPQ : P = Q.withDensity fun x ↦ ENNReal.ofReal (p x / g x) := by
    rw [hQ, ← withDensity_mul₀ hgm hrm, hP]
    refine withDensity_congr_ae (h₀.mono fun x hx ↦ ?_)
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (hg.1 x)]
    by_cases h : g x = 0
    · simp [h, hx h]
    · rw [mul_div_cancel₀ _ h]
  have hac : P ≪ Q := hPQ ▸ withDensity_absolutelyContinuous _ _
  have hrn : llr P Q =ᵐ[P] fun x ↦ log (p x / g x) := by
    refine hac.ae_le ?_
    have h := Measure.rnDeriv_withDensity₀ Q (hrm.mono_ac (withDensity_absolutelyContinuous _ _))
    rw [← hPQ] at h
    filter_upwards [h] with x hx
    rw [llr, hx, ENNReal.toReal_ofReal (div_nonneg (hp.1 x) (hg.1 x))]
  have hi : Integrable (llr P Q) P := by
    rw [integrable_congr hrn, hP, integrable_withDensity_iff_integrable_smul₀' hpm
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simpa only [ENNReal.toReal_ofReal (hp.1 _), smul_eq_mul] using hint
  rw [klDiv_of_ac_of_integrable hac hi, integral_congr_ae hrn, measureReal_def, measureReal_def,
    hPu, hQu, add_sub_cancel_right, hP, integral_withDensity_eq_integral_toReal_smul₀ hpm
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp.1 _), smul_eq_mul]

/-- The first marginal of the law of density `p` has the density `densityFst p`. -/
theorem fst_withDensity_ofReal {p : α × β → ℝ} (hp : IsProbDensity p (μ.prod ν)) :
    ((μ.prod ν).withDensity fun z ↦ ENNReal.ofReal (p z)).fst =
      μ.withDensity fun x ↦ ENNReal.ofReal (densityFst p ν x) := by
  ext s hs
  have hm : AEMeasurable (fun z ↦ ENNReal.ofReal (p z)) ((μ.restrict s).prod ν) := by
    refine hp.2.1.aemeasurable.ennreal_ofReal.mono_measure ?_
    exact Measure.prod_mono Measure.restrict_le_self le_rfl
  have hs' : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set β) := by ext; simp
  rw [Measure.fst_apply hs, withDensity_apply _ (measurable_fst hs), withDensity_apply _ hs, hs',
    ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ hm]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hp.2.1.prod_right_ae] with x hx
  exact (ofReal_integral_eq_lintegral_ofReal hx (Filter.Eventually.of_forall fun y ↦ hp.1 _)).symm

/-- Exchanging the coordinates of the law of density `p` gives the law of density `p ∘ swap`. -/
theorem map_swap_withDensity_ofReal (p : α × β → ℝ) :
    ((μ.prod ν).withDensity fun z ↦ ENNReal.ofReal (p z)).map Prod.swap =
      (ν.prod μ).withDensity fun z ↦ ENNReal.ofReal (p z.swap) := by
  ext s hs
  rw [Measure.map_apply measurable_swap hs, withDensity_apply _ (measurable_swap hs),
    withDensity_apply _ hs]
  exact (Measure.measurePreserving_swap (μ := μ) (ν := ν)).setLIntegral_comp_preimage_emb
    MeasurableEquiv.prodComm.measurableEmbedding (fun z ↦ ENNReal.ofReal (p z.swap)) s

/-- The second marginal of the law of density `p` has the density `densitySnd p`. -/
theorem snd_withDensity_ofReal {p : α × β → ℝ} (hp : IsProbDensity p (μ.prod ν)) :
    ((μ.prod ν).withDensity fun z ↦ ENNReal.ofReal (p z)).snd =
      ν.withDensity fun y ↦ ENNReal.ofReal (densitySnd p μ y) := by
  rw [← Measure.fst_map_swap, map_swap_withDensity_ofReal]
  exact fst_withDensity_ofReal hp.swap

/-- For a joint density `p(x, y)` with respect to `μ × ν`, the mutual information is
`∫∫ p(x, y) log (p(x, y) / (p(x) p(y)))`, the integral being integrable. -/
theorem mutualInfoMeasure_withDensity_eq {p : α × β → ℝ} (hp : IsProbDensity p (μ.prod ν))
    (hint : Integrable (fun z ↦ p z * log (p z / (densityFst p ν z.1 * densitySnd p μ z.2)))
      (μ.prod ν)) :
    mutualInfoMeasure ((μ.prod ν).withDensity fun z ↦ ENNReal.ofReal (p z)) =
      ENNReal.ofReal
        (∫ z, p z * log (p z / (densityFst p ν z.1 * densitySnd p μ z.2)) ∂(μ.prod ν)) := by
  have h₀ : ∀ᵐ z ∂μ.prod ν, densityFst p ν z.1 * densitySnd p μ z.2 = 0 → p z = 0 := by
    filter_upwards [hp.ae_densityFst_eq_zero, hp.ae_densitySnd_eq_zero] with z h1 h2 h
    exact (mul_eq_zero.1 h).elim h1 h2
  have h : (((μ.prod ν).withDensity fun z ↦ ENNReal.ofReal (p z)).fst.prod
      ((μ.prod ν).withDensity fun z ↦ ENNReal.ofReal (p z)).snd) =
      (μ.prod ν).withDensity fun z ↦
        ENNReal.ofReal (densityFst p ν z.1 * densitySnd p μ z.2) := by
    rw [fst_withDensity_ofReal hp, snd_withDensity_ofReal hp, prod_withDensity₀
      hp.densityFst.2.1.aemeasurable.ennreal_ofReal hp.densitySnd.2.1.aemeasurable.ennreal_ofReal]
    simp only [ENNReal.ofReal_mul (hp.densityFst.1 _)]
  rw [mutualInfoMeasure, h]
  exact klDiv_withDensity_ofReal hp hp.densityFst_mul_densitySnd h₀ hint

/-- With finite joint and marginal entropies, `p(x, y) log (p(x, y) / (p(x) p(y)))` is integrable
and its integral is `H(x) + H(y) - H(x, y)`, which is `H(x) - H_y(x)` and `H(y) - H_x(y)`. -/
private theorem integrable_and_integral_mul_log {p : α × β → ℝ}
    (hp : IsProbDensity p (μ.prod ν))
    (hint : Integrable (fun z ↦ negMulLog (p z)) (μ.prod ν))
    (hint₁ : Integrable (fun x ↦ negMulLog (densityFst p ν x)) μ)
    (hint₂ : Integrable (fun y ↦ negMulLog (densitySnd p μ y)) ν) :
    Integrable (fun z ↦ p z * log (p z / (densityFst p ν z.1 * densitySnd p μ z.2)))
        (μ.prod ν) ∧
      diffEntropy (densityFst p ν) μ - condDiffEntropy (fun z ↦ p z.swap) ν μ =
        ∫ z, p z * log (p z / (densityFst p ν z.1 * densitySnd p μ z.2)) ∂(μ.prod ν) ∧
      diffEntropy (densitySnd p μ) ν - condDiffEntropy p μ ν =
        ∫ z, p z * log (p z / (densityFst p ν z.1 * densitySnd p μ z.2)) ∂(μ.prod ν) := by
  have h : (fun z ↦ p z * log (p z / (densityFst p ν z.1 * densitySnd p μ z.2))) =ᵐ[μ.prod ν]
      fun z ↦ -negMulLog (p z) - (p z * log (densityFst p ν z.1) +
        p z * log (densitySnd p μ z.2)) := by
    filter_upwards [hp.ae_mul_log_mul, hp.ae_densityFst_eq_zero, hp.ae_densitySnd_eq_zero]
      with z h1 h2 h3
    rw [← h1]
    by_cases h0 : p z = 0
    · simp [h0]
    · rw [log_div h0 (mul_ne_zero (mt h2 h0) (mt h3 h0)), negMulLog]
      ring
  have hi₁ := hp.integrable_mul_log_densityFst hint₁
  have hi₂ := hp.integrable_mul_log_densitySnd hint₂
  have hI : ∫ z, p z * log (p z / (densityFst p ν z.1 * densitySnd p μ z.2)) ∂(μ.prod ν) =
      diffEntropy (densityFst p ν) μ + diffEntropy (densitySnd p μ) ν -
        diffEntropy p (μ.prod ν) := by
    have h4 := integral_sub hint.neg (hi₁.add hi₂)
    simp only [Pi.neg_apply, Pi.add_apply] at h4
    rw [integral_congr_ae h, h4, integral_add hi₁ hi₂,
      hp.integral_mul_log_densityFst hint₁, hp.integral_mul_log_densitySnd hint₂, integral_neg,
      diffEntropy, diffEntropy, diffEntropy]
    ring
  have h1 := diffEntropy_prod_eq_add_condDiffEntropy hp hint hint₁
  have h2 : diffEntropy (fun z ↦ p z.swap) (ν.prod μ) =
      diffEntropy (densitySnd p μ) ν + condDiffEntropy (fun z ↦ p z.swap) ν μ :=
    diffEntropy_prod_eq_add_condDiffEntropy hp.swap hint.swap hint₂
  have h3 : diffEntropy (fun z ↦ p z.swap) (ν.prod μ) = diffEntropy p (μ.prod ν) :=
    integral_prod_swap fun z ↦ negMulLog (p z)
  refine ⟨(hint.neg.sub (hi₁.add hi₂)).congr h.symm, ?_, ?_⟩ <;> rw [hI] <;> linarith

/-- With finite joint and marginal entropies, `H(x) - H_y(x)` is the integral
`∫∫ p(x, y) log (p(x, y) / (p(x) p(y)))`. -/
theorem diffEntropy_sub_condDiffEntropy_eq_integral {p : α × β → ℝ}
    (hp : IsProbDensity p (μ.prod ν))
    (hint : Integrable (fun z ↦ negMulLog (p z)) (μ.prod ν))
    (hint₁ : Integrable (fun x ↦ negMulLog (densityFst p ν x)) μ)
    (hint₂ : Integrable (fun y ↦ negMulLog (densitySnd p μ y)) ν) :
    diffEntropy (densityFst p ν) μ - condDiffEntropy (fun z ↦ p z.swap) ν μ =
      ∫ z, p z * log (p z / (densityFst p ν z.1 * densitySnd p μ z.2)) ∂(μ.prod ν) := by
  exact (integrable_and_integral_mul_log hp hint hint₁ hint₂).2.1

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
  obtain ⟨h1, h2, h3⟩ := integrable_and_integral_mul_log hp hint hint₁ hint₂
  rw [h2, h3]
  exact ⟨mutualInfoMeasure_withDensity_eq hp h1, mutualInfoMeasure_withDensity_eq hp h1⟩

end Density

/-- For finite alphabets, in which every set is measurable, the mutual information of a joint
law is the mutual information `H(x) - H_y(x)` of its vector of probabilities. -/
theorem mutualInfoMeasure_eq_mutualInfo [Fintype α] [Fintype β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] (P : Measure (α × β)) [IsProbabilityMeasure P] :
    mutualInfoMeasure P = ENNReal.ofReal (mutualInfo fun z ↦ P.real {z}) := by
  have hc : ∀ f : α × β → ℝ,
      ∫ z, f z ∂(Measure.count.prod Measure.count) = ∑ z, f z := fun f ↦ by
    rw [integral_prod _ .of_finite]
    simp only [integral_count, Fintype.sum_prod_type]
  have h1 : ∀ z : α × β, ((Measure.count : Measure α).prod Measure.count) {z} = 1 := fun z ↦ by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, Measure.count_singleton,
      Measure.count_singleton, one_mul]
  have hP : P = ((Measure.count : Measure α).prod Measure.count).withDensity
      fun z ↦ ENNReal.ofReal (P.real {z}) := by
    refine Measure.ext_of_singleton fun z ↦ ?_
    rw [withDensity_apply _ (measurableSet_singleton z), lintegral_singleton, h1, mul_one,
      ofReal_measureReal]
  have hp : IsProbDensity (fun z ↦ P.real {z}) ((Measure.count : Measure α).prod Measure.count) :=
    ⟨fun _ ↦ measureReal_nonneg, .of_finite, by
      rw [hc, sum_measureReal_singleton, Finset.coe_univ, probReal_univ]⟩
  conv_lhs => rw [hP]
  rw [(mutualInfoMeasure_withDensity_eq_diffEntropy_sub hp .of_finite .of_finite .of_finite).1]
  have h2 : densityFst (fun z ↦ P.real {z}) (Measure.count : Measure β) =
      marginalFst fun z ↦ P.real {z} := by
    ext x; simp [densityFst, marginalFst]
  have h3 : densityFst (fun z : β × α ↦ P.real {z.swap}) (Measure.count : Measure α) =
      marginalFst (swapDist fun z ↦ P.real {z}) := by
    ext x; simp [densityFst, marginalFst, swapDist]
  have hc' : ∀ f : β × α → ℝ,
      ∫ z, f z ∂(Measure.count.prod Measure.count) = ∑ z, f z := fun f ↦ by
    rw [integral_prod _ .of_finite]
    simp only [integral_count, Fintype.sum_prod_type]
  rw [mutualInfo, diffEntropy, entropy, h2, integral_count, condDiffEntropy, condEntropy, h3, hc']
  rfl

variable {α' β' : Type*} [MeasurableSpace α'] [MeasurableSpace β']

/-- The Kullback–Leibler divergence does not change under a measurable bijection with a measurable
inverse: neither the bijection nor its inverse increases it. -/
theorem klDiv_map_measurableEquiv (e : α ≃ᵐ β) (μ ν : Measure α) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] : klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

/-- The first marginal of the law of `(f(x), g(y))` is the image by `f` of the law of `x`. -/
theorem fst_map_prodMap (P : Measure (α × β)) {f : α → α'} {g : β → β'} (hf : Measurable f)
    (hg : Measurable g) : (P.map (Prod.map f g)).fst = P.fst.map f := by
  rw [Measure.fst, Measure.fst, Measure.map_map measurable_fst (hf.prodMap hg),
    Measure.map_map hf measurable_fst]
  rfl

/-- The second marginal of the law of `(f(x), g(y))` is the image by `g` of the law of `y`. -/
theorem snd_map_prodMap (P : Measure (α × β)) {f : α → α'} {g : β → β'} (hf : Measurable f)
    (hg : Measurable g) : (P.map (Prod.map f g)).snd = P.snd.map g := by
  rw [Measure.snd, Measure.snd, Measure.map_map measurable_snd (hf.prodMap hg),
    Measure.map_map hg measurable_snd]
  rfl

/-- The mutual information does not change when `x` and `y` are transformed by measurable
bijections with measurable inverses. -/
theorem mutualInfoMeasure_map_prodMap_measurableEquiv (e : α ≃ᵐ α') (f : β ≃ᵐ β')
    (P : Measure (α × β)) [IsFiniteMeasure P] :
    mutualInfoMeasure (P.map (Prod.map e f)) = mutualInfoMeasure P := by
  rw [mutualInfoMeasure, fst_map_prodMap P e.measurable f.measurable,
    snd_map_prodMap P e.measurable f.measurable,
    Measure.map_prod_map _ _ e.measurable f.measurable]
  exact klDiv_map_measurableEquiv (e.prodCongr f) _ _

/-- The mutual information is symmetric. -/
theorem mutualInfoMeasure_map_swap (P : Measure (α × β)) [IsFiniteMeasure P] :
    mutualInfoMeasure (P.map Prod.swap) = mutualInfoMeasure P := by
  rw [mutualInfoMeasure, Measure.fst_map_swap, Measure.snd_map_swap, ← Measure.prod_swap]
  exact klDiv_map_measurableEquiv MeasurableEquiv.prodComm _ _

/-- A variable with no atoms has infinite mutual information with itself: the law of `(x, x)`
charges the diagonal, which the product of the marginals does not. -/
theorem mutualInfoMeasure_map_diag_eq_top [MeasurableEq α] (μ : Measure α) [IsProbabilityMeasure μ]
    [NoAtoms μ] :
    mutualInfoMeasure (μ.map fun x ↦ (x, x)) = ⊤ := by
  have hd : Measurable fun x : α ↦ (x, x) := measurable_id.prodMk measurable_id
  have h1 : (μ.map fun x ↦ (x, x)).fst = μ := by
    rw [Measure.fst, Measure.map_map measurable_fst hd]
    exact Measure.map_id
  have h2 : (μ.map fun x ↦ (x, x)).snd = μ := by
    rw [Measure.snd, Measure.map_map measurable_snd hd]
    exact Measure.map_id
  rw [mutualInfoMeasure, h1, h2]
  refine klDiv_of_not_ac fun h ↦ ?_
  have h3 : (μ.prod μ) (Set.diagonal α) = 0 := by
    rw [Measure.prod_apply measurableSet_diagonal]
    refine (lintegral_congr fun x ↦ ?_).trans lintegral_zero
    have : Prod.mk x ⁻¹' Set.diagonal α = {x} := by ext y; simp [eq_comm]
    rw [this]
    by_contra h0
    exact NoAtoms.not_isAtom {x} (Measure.isAtom_singleton_iff.2 (pos_iff_ne_zero.2 h0))
  have h4 := h h3
  rw [Measure.map_apply hd measurableSet_diagonal] at h4
  have h5 : (fun x : α ↦ (x, x)) ⁻¹' Set.diagonal α = Set.univ := by ext; simp
  rw [h5, measure_univ] at h4
  exact one_ne_zero h4

end InformationTheory
