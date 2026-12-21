module

public import InformationTheory.RateDistortion.Divergence
public import InformationTheory.ContinuousChannel.AdditiveNoise
public import InformationTheory.EntropyPower.GaussianMixture

/-! # Systems that scale a block and add white Gaussian noise

The system `gaussianSystem n c v` sends the block `x` of `n` samples into `y = c x + z`, with `z`
white Gaussian noise of power `v` independent of `x`. For a source `μ` with
`S = ∫ ∑ᵢ xᵢ² dμ < ∞`, the averages of `∑ᵢ (a xᵢ + b zᵢ)²` are `a² S + b² n v`, and

`D(μ ⊗ₘ κ ‖ μ × G) = (n/2) log (w / v) - n/2 + (c² S + n v) / (2w)`

for the law `G` of white Gaussian noise of power `w`. The mutual information is at most this
value.

## Main definitions

* `InformationTheory.gaussianSystem`

## Main statements

* `InformationTheory.moments_whiteNoise_of_nonneg`
* `InformationTheory.integral_meanSqError_gaussianSystem`
* `InformationTheory.klDiv_gaussianSystem`, `InformationTheory.mutualInfoMeasure_gaussianSystem_le`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real

open scoped ENNReal

namespace InformationTheory

variable {n : ℕ}

/-- The samples of white Gaussian noise of power `N ≥ 0` are square integrable, of mean `0` and mean
square `N`. -/
theorem moments_whiteNoise_of_nonneg {N : ℝ} (hN : 0 ≤ N) (i : Fin n) :
    Integrable (fun z : Fin n → ℝ ↦ z i) (whiteNoise n N) ∧
      Integrable (fun z : Fin n → ℝ ↦ z i ^ 2) (whiteNoise n N) ∧
      ∫ z : Fin n → ℝ, z i ∂(whiteNoise n N) = 0 ∧
      ∫ z : Fin n → ℝ, z i ^ 2 ∂(whiteNoise n N) = N := by
  have hp := measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 N.toNNReal) i
  have hm : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal 0 N.toNNReal) :=
    memLp_id_gaussianReal' 2 (by simp)
  have h1 : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 N.toNNReal) := hm.integrable (by simp)
  have h2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 N.toNNReal) := hm.integrable_sq
  have h3 : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 N.toNNReal) = N := by
    have := variance_fun_id_gaussianReal (μ := 0) (v := N.toNNReal)
    rw [variance_of_integral_eq_zero (by fun_prop) (by simp)] at this
    simpa [hN] using this
  refine ⟨hp.integrable_comp_of_integrable h1, hp.integrable_comp_of_integrable h2, ?_, ?_⟩
  · have h := integral_map (μ := whiteNoise n N) hp.measurable.aemeasurable
      (f := fun x : ℝ ↦ x) (by fun_prop)
    rw [whiteNoise, hp.map_eq] at h
    exact h.symm.trans (by simp)
  · have h := integral_map (μ := whiteNoise n N) hp.measurable.aemeasurable
      (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
    rw [whiteNoise, hp.map_eq] at h
    exact h.symm.trans h3

section Moments

variable {μ : Measure (Fin n → ℝ)}

/-- The coordinates of a block with integrable power are square integrable. -/
theorem integrable_sq_apply_of_integrable_sum (h : Integrable (fun x : Fin n → ℝ ↦ ∑ i, x i ^ 2) μ)
    (i : Fin n) : Integrable (fun x : Fin n → ℝ ↦ x i ^ 2) μ :=
  h.mono' ((measurable_pi_apply i).pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by
    rw [norm_of_nonneg (sq_nonneg _)]
    exact Finset.single_le_sum (f := fun i ↦ x i ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

/-- For a source `x` and an independent white Gaussian noise `z` of power `v`, the average of
`∑ᵢ (a xᵢ + b zᵢ)²` is `a² ∫ ∑ᵢ xᵢ² + b² n v`. -/
theorem integral_sum_sq_add_whiteNoise [IsProbabilityMeasure μ]
    (h : Integrable (fun x : Fin n → ℝ ↦ ∑ i, x i ^ 2) μ)
    {v : ℝ} (hv : 0 ≤ v) (a b : ℝ) :
    Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ ∑ i, (a * p.1 i + b * p.2 i) ^ 2)
        (μ.prod (whiteNoise n v)) ∧
      ∫ p : (Fin n → ℝ) × (Fin n → ℝ), ∑ i, (a * p.1 i + b * p.2 i) ^ 2 ∂(μ.prod (whiteNoise n v)) =
        a ^ 2 * ∫ x, ∑ i, x i ^ 2 ∂μ + b ^ 2 * (n * v) := by
  have hx2 := integrable_sq_apply_of_integrable_sum h
  have hx1 : ∀ i, Integrable (fun x : Fin n → ℝ ↦ x i) μ := fun i ↦
    ((memLp_two_iff_integrable_sq (measurable_pi_apply i).aestronglyMeasurable).2
      (hx2 i)).integrable (by simp)
  have hz := moments_whiteNoise_of_nonneg (n := n) hv
  have key : ∀ i, Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (a * p.1 i + b * p.2 i) ^ 2)
      (μ.prod (whiteNoise n v)) ∧
      ∫ p : (Fin n → ℝ) × (Fin n → ℝ), (a * p.1 i + b * p.2 i) ^ 2 ∂(μ.prod (whiteNoise n v)) =
        a ^ 2 * ∫ x, x i ^ 2 ∂μ + b ^ 2 * v := fun i ↦ by
    have i1 : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ a ^ 2 * p.1 i ^ 2)
      (μ.prod (whiteNoise n v)) := ((hx2 i).comp_fst (whiteNoise n v)).const_mul _
    have i2 : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ 2 * a * b * (p.1 i * p.2 i))
      (μ.prod (whiteNoise n v)) := ((hx1 i).mul_prod (hz i).1).const_mul _
    have i3 : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ b ^ 2 * p.2 i ^ 2)
      (μ.prod (whiteNoise n v)) := ((hz i).2.1.comp_snd μ).const_mul _
    have he : (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (a * p.1 i + b * p.2 i) ^ 2) =
        fun p ↦ a ^ 2 * p.1 i ^ 2 + 2 * a * b * (p.1 i * p.2 i) + b ^ 2 * p.2 i ^ 2 := by
      funext p; ring
    have i12 : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
      a ^ 2 * p.1 i ^ 2 + 2 * a * b * (p.1 i * p.2 i)) (μ.prod (whiteNoise n v)) := i1.add i2
    rw [he]
    refine ⟨i12.add i3, ?_⟩
    rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_prod_mul (fun x : Fin n → ℝ ↦ x i) (fun z : Fin n → ℝ ↦ z i),
      (hz i).2.2.1, integral_fun_fst (fun x : Fin n → ℝ ↦ x i ^ 2),
      integral_fun_snd (fun x : Fin n → ℝ ↦ x i ^ 2), (hz i).2.2.2]
    simp
  refine ⟨integrable_finsetSum _ fun i _ ↦ (key i).1, ?_⟩
  rw [integral_finsetSum _ fun i _ ↦ (key i).1, integral_finsetSum _ fun i _ ↦ hx2 i,
    Finset.sum_congr rfl fun i _ ↦ (key i).2, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp
  ring

end Moments

/-- The system `y = c x + z`, with `z` white Gaussian noise of power `v` independent of the block
`x`. -/
noncomputable def gaussianSystem (n : ℕ) (c v : ℝ) : Kernel (Fin n → ℝ) (Fin n → ℝ) :=
  (additiveNoiseKernel (whiteNoise n v)).comap (fun x ↦ c • x) (by fun_prop)

instance (n : ℕ) (c v : ℝ) : IsMarkovKernel (gaussianSystem n c v) := by
  unfold gaussianSystem; infer_instance

theorem gaussianSystem_apply (c v : ℝ) (x : Fin n → ℝ) :
    gaussianSystem n c v x = (whiteNoise n v).map (c • x + ·) := by
  rw [gaussianSystem, Kernel.comap_apply, additiveNoiseKernel_apply]

theorem compProd_gaussianSystem (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] (c v : ℝ) :
    μ ⊗ₘ gaussianSystem n c v = (μ.prod (whiteNoise n v)).map fun p ↦ (p.1, c • p.1 + p.2) := by
  have hg : Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (p.1, c • p.1 + p.2) := by fun_prop
  ext s hs
  rw [Measure.compProd_apply hs, Measure.map_apply hg hs, Measure.prod_apply (hg hs)]
  refine lintegral_congr fun x ↦ ?_
  rw [gaussianSystem_apply, Measure.map_apply (measurable_const_add _)
    (measurable_prodMk_left hs)]
  rfl

/-- Under the system `y = c x + z`, the average of `∑ᵢ (a xᵢ + b yᵢ)²`. -/
theorem integral_sum_sq_gaussianSystem {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ]
    (h : Integrable (fun x : Fin n → ℝ ↦ ∑ i, x i ^ 2) μ) {v : ℝ} (hv : 0 ≤ v) (a b c : ℝ) :
    Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ ∑ i, (a * p.1 i + b * p.2 i) ^ 2)
        (μ ⊗ₘ gaussianSystem n c v) ∧
      ∫ p : (Fin n → ℝ) × (Fin n → ℝ), ∑ i, (a * p.1 i + b * p.2 i) ^ 2
          ∂(μ ⊗ₘ gaussianSystem n c v) =
        (a + b * c) ^ 2 * ∫ x, ∑ i, x i ^ 2 ∂μ + b ^ 2 * (n * v) := by
  have hg : Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (p.1, c • p.1 + p.2) := by fun_prop
  have h1 := integral_sum_sq_add_whiteNoise h hv (a + b * c) b
  have he : (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ ∑ i, ((a + b * c) * p.1 i + b * p.2 i) ^ 2) =
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ ∑ i, (a * p.1 i + b * p.2 i) ^ 2) ∘
        fun p ↦ (p.1, c • p.1 + p.2) := by
    funext p
    simp only [Function.comp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [he] at h1
  rw [compProd_gaussianSystem]
  refine ⟨(integrable_map_measure (by fun_prop) hg.aemeasurable).2 h1.1, ?_⟩
  rw [integral_map hg.aemeasurable (by fun_prop)]
  exact h1.2

/-- **The divergence of a Gaussian system from the product with a white Gaussian output.** -/
theorem klDiv_gaussianSystem {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ]
    (h : Integrable (fun x : Fin n → ℝ ↦ ∑ i, x i ^ 2) μ) (c : ℝ) {v w : ℝ} (hv : 0 < v)
    (hw : 0 < w) :
    klDiv (μ ⊗ₘ gaussianSystem n c v) (μ.prod (whiteNoise n w)) =
      ENNReal.ofReal (n / 2 * log (w / v) - n / 2 +
        (c ^ 2 * ∫ x, ∑ i, x i ^ 2 ∂μ + n * v) / (2 * w)) := by
  set f : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun p ↦
    whiteNoiseDensity v (p.2 - c • p.1) / whiteNoiseDensity w p.2 with hf
  have hfm : Measurable f :=
    ((measurable_whiteNoiseDensity v).comp (by fun_prop)).div
      ((measurable_whiteNoiseDensity w).comp measurable_snd)
  have hf0 : ∀ p, 0 < f p := fun p ↦
    div_pos (whiteNoiseDensity_pos hv _) (whiteNoiseDensity_pos hw _)
  have hP : μ ⊗ₘ gaussianSystem n c v =
      (μ.prod (whiteNoise n w)).withDensity fun p ↦ ENNReal.ofReal (f p) := by
    ext s hs
    rw [Measure.compProd_apply hs, withDensity_apply _ hs, ← lintegral_indicator hs,
      lintegral_prod _ ((hfm.ennreal_ofReal.indicator hs).aemeasurable)]
    refine lintegral_congr fun x ↦ ?_
    have hs' : MeasurableSet (Prod.mk x ⁻¹' s) := measurable_prodMk_left hs
    have hd : ∀ y : Fin n → ℝ, s.indicator (fun p ↦ ENNReal.ofReal (f p)) (x, y) =
        (Prod.mk x ⁻¹' s).indicator (fun y ↦ ENNReal.ofReal (f (x, y))) y := fun y ↦ rfl
    simp_rw [hd]
    have hfx : Measurable fun y ↦ ENNReal.ofReal (f (x, y)) :=
      (hfm.comp measurable_prodMk_left).ennreal_ofReal
    rw [lintegral_indicator hs', whiteNoise_eq_withDensity_whiteNoiseDensity hw,
      setLIntegral_withDensity_eq_setLIntegral_mul _
        (measurable_whiteNoiseDensity w).ennreal_ofReal hfx hs',
      gaussianSystem_apply, Measure.map_apply (measurable_const_add _) hs',
      whiteNoise_eq_withDensity_whiteNoiseDensity hv,
      withDensity_apply _ (measurable_const_add _ hs')]
    have h1 := (measurePreserving_add_left (volume : Measure (Fin n → ℝ))
      (c • x)).setLIntegral_comp_preimage hs'
        (f := fun y ↦ ENNReal.ofReal (whiteNoiseDensity v (y - c • x)))
      ((measurable_whiteNoiseDensity v).comp (by fun_prop)).ennreal_ofReal
    simp only [add_sub_cancel_left] at h1
    rw [h1]
    refine lintegral_congr fun y ↦ ?_
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (whiteNoiseDensity_pos hw y).le,
      mul_div_cancel₀ _ (whiteNoiseDensity_pos hw y).ne']
  set P := μ ⊗ₘ gaussianSystem n c v with hPdef
  set M := μ.prod (whiteNoise n w) with hM
  have hac : P ≪ M := hP ▸ withDensity_absolutelyContinuous _ _
  have hllr : llr P M =ᵐ[P] fun p ↦ n / 2 * log (w / v) -
      (2 * v)⁻¹ * ∑ i, ((-c) * p.1 i + 1 * p.2 i) ^ 2 +
        (2 * w)⁻¹ * ∑ i, (0 * p.1 i + 1 * p.2 i) ^ 2 := by
    have h1 : P.rnDeriv M =ᵐ[M] fun p ↦ ENNReal.ofReal (f p) := by
      conv_lhs => rw [hP]
      exact Measure.rnDeriv_withDensity _ hfm.ennreal_ofReal
    filter_upwards [hac.ae_le h1] with p hp
    have h2 : ∑ i, ((-c) * p.1 i + 1 * p.2 i) ^ 2 = ∑ i, (p.2 - c • p.1) i ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have h3 : ∑ i, (0 * p.1 i + 1 * p.2 i) ^ 2 = ∑ i, p.2 i ^ 2 := by simp
    rw [h2, h3]
    rw [llr, hp, ENNReal.toReal_ofReal (hf0 p).le, hf,
      log_div (whiteNoiseDensity_pos hv _).ne' (whiteNoiseDensity_pos hw _).ne',
      log_whiteNoiseDensity hv, log_whiteNoiseDensity hw, log_div hw.ne' hv.ne',
      log_mul (by positivity) hw.ne', log_mul (by positivity) hv.ne']
    ring
  obtain ⟨i1, e1⟩ := integral_sum_sq_gaussianSystem h hv.le (-c) 1 c
  obtain ⟨i2, e2⟩ := integral_sum_sq_gaussianSystem h hv.le 0 1 c
  have i12 : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ n / 2 * log (w / v) -
      (2 * v)⁻¹ * ∑ i, ((-c) * p.1 i + 1 * p.2 i) ^ 2) P :=
    (integrable_const _).sub (i1.const_mul _)
  have i3 : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ n / 2 * log (w / v) -
      (2 * v)⁻¹ * ∑ i, ((-c) * p.1 i + 1 * p.2 i) ^ 2 +
        (2 * w)⁻¹ * ∑ i, (0 * p.1 i + 1 * p.2 i) ^ 2) P := i12.add (i2.const_mul _)
  rw [klDiv_of_ac_of_integrable hac (i3.congr hllr.symm), integral_congr_ae hllr,
    integral_add i12 (i2.const_mul _),
    integral_sub (integrable_const _) (i1.const_mul _), integral_const, integral_const_mul,
    integral_const_mul, e1, e2]
  congr 1
  simp only [probReal_univ, smul_eq_mul]
  field_simp
  ring

/-- The mutual information of a Gaussian system is at most its divergence from the product with a
white Gaussian output of any power `w > 0`. -/
theorem mutualInfoMeasure_gaussianSystem_le {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ]
    (h : Integrable (fun x : Fin n → ℝ ↦ ∑ i, x i ^ 2) μ) (c : ℝ) {v w : ℝ} (hv : 0 < v)
    (hw : 0 < w) :
    mutualInfoMeasure (μ ⊗ₘ gaussianSystem n c v) ≤
      ENNReal.ofReal (n / 2 * log (w / v) - n / 2 +
        (c ^ 2 * ∫ x, ∑ i, x i ^ 2 ∂μ + n * v) / (2 * w)) := by
  rw [← klDiv_gaussianSystem h c hv hw]
  have := mutualInfoMeasure_le_klDiv_prod (μ ⊗ₘ gaussianSystem n c v) (whiteNoise n w)
  rwa [Measure.fst_compProd] at this

end InformationTheory
