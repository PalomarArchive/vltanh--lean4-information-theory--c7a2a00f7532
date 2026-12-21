module

public import InformationTheory.ContinuousChannel.Basic
public import InformationTheory.Ensembles.Samples
public import InformationTheory.EntropyPower.Basic
public import InformationTheory.EntropyPower.SecondMoment
public import InformationTheory.EntropyPower.GaussianMixture
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Distributions.Gaussian.Basic

/-! # Channels with additive noise

When the noise is independent of the signal and added to it, the rate of transmission for an input
law `μ` is `H(y) - H(n)`, the entropy of the received signal less the entropy of the noise: the
received signal `y = x + n` has the density `r(y) = ∫ q(y - x) dμ(x)` when the noise has the
density `q`. With an input density `p`, the joint density of `(x, y)` is `p(x) q(y - x)` and
`H(x) - H_y(x) = H(y) - H(n)`. The capacity is the least upper bound of `H(y) - H(n)`.

For white Gaussian noise of power `N` and input power at most `P`, the capacity of `n` samples is
`(n/2) log ((P + N) / N)`, attained by white Gaussian signals of power `P`. For any noise of
density `q` on `ℝⁿ`, with average power `N` and entropy power `N̄` per sample, the capacity under
the power `P` lies between `(n/2) log ((P + N̄) / N̄)` (the entropy power inequality, for white
Gaussian signals of power `P`) and `(n/2) log ((P + N) / N̄)` (the maximum entropy of a received
signal of power at most `P + N`). For a noise sequence whose mean squared sample over the first `n`
samples tends to `N` and whose entropy per sample is `H`, the capacity per unit of time, when it
exists, lies between `W log ((P + N₁) / N₁)` and `W log ((P + N) / N₁)`, with
`N₁ = exp (2H) / 2πe`; for a stationary noise it exists (the capacities of blocks are
superadditive). The capacity of a power constraint is the least upper bound of `H(y) - H(n)` with
no further condition when the noise has finite power: the received signals then have finite
entropies.

Signals that approach the capacity of white Gaussian noise make the received signal approximate
white noise: if the rate per sample of input laws of power `P` tends to `(1/2) log ((P + N) / N)`,
the divergence per sample of the received law from white Gaussian noise of power `P + N` tends to
`0` (Shamai and Verdú 1997, for codes). The received signal is exactly white Gaussian only if the
noise is Gaussian: if the sum of two independent random vectors is Gaussian, each of them is
Gaussian (Cramér 1936).

For a stationary Gaussian noise sequence with spectral density `S` on `[-1/2, 1/2]` (covariances
`E Z₀ Zₖ = ∫ S(ν) cos 2πkν dν`), positive almost everywhere with `log S` integrable, the entropy per
sample is `(1/2) log 2πe + (1/2) ∫ log S` (Szegő's limit theorem for Toeplitz determinants, Szegő
1920, Kolmogorov 1941), so that its entropy power is the geometric mean `exp ∫ log S` of the
spectral density. Positivity almost everywhere is part of the hypothesis: the logarithm of `0` is
`0` in this library, so the integrability of `log S` alone does not make `∫ log S` the finite
integral of the theorem.

## Main definitions

* `InformationTheory.spectralCovariance`, `InformationTheory.spectralToeplitz`

## Main statements

* `InformationTheory.mutualInfoMeasure_compProd_additiveNoiseKernel`,
  `InformationTheory.diffEntropy_sub_condDiffEntropy_additive`,
  `InformationTheory.channelCapacity_additiveNoiseKernel_eq_iSup`: the rate `H(y) - H(n)`.
* `InformationTheory.channelCapacity_whiteNoise_powerConstraint`,
  `InformationTheory.channelCapacity_gaussianReal_costConstraint`,
  `InformationTheory.hasCapacityPerTime_whiteNoise`: white Gaussian noise.
* `InformationTheory.channelCapacity_additiveNoiseKernel_eq_iSup_of_subset`: under a power
  constraint, with no condition on the received signals.
* `InformationTheory.tendsto_klDiv_whiteNoise_div`: good signals make the received signal
  approximately white.
* `InformationTheory.isGaussian_of_isGaussian_conv`, `InformationTheory.isGaussian_whiteNoise`:
  Cramér's theorem.
* `InformationTheory.channelCapacity_additiveNoiseKernel_powerConstraint_mem_Icc`,
  `InformationTheory.exists_hasCapacityPerTime_additiveNoise`,
  `InformationTheory.HasCapacityPerTime.mem_Icc_of_additiveNoise`: arbitrary noise.
* `InformationTheory.hasDiffEntropyRate_gaussianDensity_spectralToeplitz`: Gaussian noise with a
  spectral density.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal

namespace InformationTheory

variable {n : ℕ}

section Density

/-- The joint law of the signal and of the received signal has the density `q(y - x)` with respect
to `μ × volume`. -/
theorem compProd_additiveNoiseKernel_withDensity (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    {q : (Fin n → ℝ) → ℝ} (hqm : Measurable q) (hq : IsProbDensity q) :
    μ ⊗ₘ additiveNoiseKernel (volume.withDensity fun x ↦ ENNReal.ofReal (q x)) =
      (μ.prod volume).withDensity fun z ↦ ENNReal.ofReal (q (z.2 - z.1)) := by
  have := hq.isProbabilityMeasure_withDensity
  have hg : Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (p.1, p.1 + p.2) :=
    measurable_fst.prodMk measurable_add
  have hF : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ ENNReal.ofReal (q (z.2 - z.1)) :=
    (hqm.comp (measurable_snd.sub measurable_fst)).ennreal_ofReal
  ext s hs
  rw [compProd_additiveNoiseKernel, Measure.map_apply hg hs, Measure.prod_apply (hg hs),
    withDensity_apply _ hs, ← lintegral_indicator hs, lintegral_prod _ (hF.indicator hs).aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  have hmx : MeasurableSet (Prod.mk x ⁻¹' ((fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
      (p.1, p.1 + p.2)) ⁻¹' s)) := measurable_prodMk_left (hg hs)
  rw [withDensity_apply _ hmx, ← lintegral_indicator hmx,
    ← lintegral_add_left_eq_self (fun y ↦ s.indicator
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ ENNReal.ofReal (q (z.2 - z.1))) (x, y)) x]
  refine lintegral_congr fun z ↦ ?_
  simp only [Set.indicator, Set.mem_preimage]
  split_ifs <;> simp_all

/-- For almost every `y`, `x ↦ q(y - x)` is integrable for `μ`, with `∫⁻ = ofReal ∫`. -/
theorem ae_lintegral_ofReal_sub_eq (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    {q : (Fin n → ℝ) → ℝ} (hqm : Measurable q) (hq : IsProbDensity q) :
    ∀ᵐ y, Integrable (fun x ↦ q (y - x)) μ ∧
      ∫⁻ x, ENNReal.ofReal (q (y - x)) ∂μ = ENNReal.ofReal (∫ x, q (y - x) ∂μ) := by
  have hF : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ ENNReal.ofReal (q (z.1 - z.2)) :=
    (hqm.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
  have htot : ∫⁻ y, ∫⁻ x, ENNReal.ofReal (q (y - x)) ∂μ = 1 := by
    rw [lintegral_lintegral_swap hF.aemeasurable]
    have : ∀ x, ∫⁻ y, ENNReal.ofReal (q (y - x)) = 1 := fun x ↦ by
      rw [lintegral_sub_right_eq_self (fun y ↦ ENNReal.ofReal (q y)) x, hq.lintegral_ofReal]
    simp [this]
  have hfin : ∀ᵐ y, ∫⁻ x, ENNReal.ofReal (q (y - x)) ∂μ < ∞ :=
    ae_lt_top (hF.lintegral_prod_right') (by rw [htot]; exact ENNReal.one_ne_top)
  filter_upwards [hfin] with y hy
  have hmy : Measurable fun x ↦ q (y - x) := hqm.comp (measurable_const.sub measurable_id)
  have hi : Integrable (fun x ↦ q (y - x)) μ := by
    refine ⟨hmy.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x ↦ hq.1 _)]
    exact hy
  exact ⟨hi, (ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun x ↦ hq.1 _)).symm⟩

/-- The received signal has the density `y ↦ ∫ q(y - x) dμ(x)`. -/
theorem additiveNoiseKernel_comp_withDensity (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    {q : (Fin n → ℝ) → ℝ} (hqm : Measurable q) (hq : IsProbDensity q) :
    additiveNoiseKernel (volume.withDensity fun x ↦ ENNReal.ofReal (q x)) ∘ₘ μ =
      volume.withDensity fun y ↦ ENNReal.ofReal (∫ x, q (y - x) ∂μ) := by
  have := hq.isProbabilityMeasure_withDensity
  have hF : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ ENNReal.ofReal (q (z.2 - z.1)) :=
    (hqm.comp (measurable_snd.sub measurable_fst)).ennreal_ofReal
  rw [← Measure.snd_compProd, compProd_additiveNoiseKernel_withDensity μ hqm hq]
  ext s hs
  have hFs := hF.indicator (measurable_snd hs)
  rw [Measure.snd_apply hs, withDensity_apply _ (measurable_snd hs), withDensity_apply _ hs,
    ← lintegral_indicator (measurable_snd hs), lintegral_prod _ hFs.aemeasurable,
    lintegral_lintegral_swap (f := fun x y ↦ (Prod.snd ⁻¹' s).indicator
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ ENNReal.ofReal (q (z.2 - z.1))) (x, y))
      hFs.aemeasurable, ← lintegral_indicator hs]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_lintegral_ofReal_sub_eq μ hqm hq] with y hy
  by_cases hys : y ∈ s
  · simp only [Set.indicator, Set.mem_preimage, hys, ite_true]
    exact hy.2
  · simp [Set.indicator, hys]

/-- Theorem 16 for a measurable noise density. -/
theorem mutualInfoMeasure_compProd_additiveNoiseKernel_of_measurable (μ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] {q : (Fin n → ℝ) → ℝ} (hqm : Measurable q) (hq : IsProbDensity q)
    (hqint : Integrable fun x ↦ negMulLog (q x))
    (hrint : Integrable fun y ↦ negMulLog (∫ x, q (y - x) ∂μ)) :
    mutualInfoMeasure
        (μ ⊗ₘ additiveNoiseKernel (volume.withDensity fun x ↦ ENNReal.ofReal (q x))) =
      ENNReal.ofReal (diffEntropy (fun y ↦ ∫ x, q (y - x) ∂μ) - diffEntropy q) := by
  have := hq.isProbabilityMeasure_withDensity
  set r : (Fin n → ℝ) → ℝ := fun y ↦ ∫ x, q (y - x) ∂μ with hr
  have hqm2 : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ q (z.1 - z.2) :=
    hqm.comp (measurable_fst.sub measurable_snd)
  have hrm : Measurable r := hqm2.stronglyMeasurable.integral_prod_right'.measurable
  have hr0 : ∀ y, 0 ≤ r y := fun y ↦ integral_nonneg fun x ↦ hq.1 _
  have hae := ae_lintegral_ofReal_sub_eq μ hqm hq
  set κ := additiveNoiseKernel (volume.withDensity fun x ↦ ENNReal.ofReal (q x))
  have hP := compProd_additiveNoiseKernel_withDensity μ hqm hq
  have hsnd : (μ ⊗ₘ κ).snd = volume.withDensity fun y ↦ ENNReal.ofReal (r y) := by
    rw [Measure.snd_compProd]; exact additiveNoiseKernel_comp_withDensity μ hqm hq
  have hrprob : IsProbDensity r := by
    have h1 : ∫⁻ y, ENNReal.ofReal (r y) = 1 := by
      have := congrArg (fun m : Measure (Fin n → ℝ) ↦ m Set.univ) hsnd
      simp only [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        at this
      exact this.symm
    have hi : Integrable r := by
      refine ⟨hrm.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hr0), h1]
      exact ENNReal.one_lt_top
    refine ⟨hr0, hi, ?_⟩
    have := ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hr0)
    rw [h1] at this
    exact (ENNReal.ofReal_eq_one.1 this)
  have hprod : (μ ⊗ₘ κ).fst.prod (μ ⊗ₘ κ).snd =
      (μ.prod volume).withDensity fun z ↦ ENNReal.ofReal (r z.2) := by
    rw [Measure.fst_compProd, hsnd, prod_withDensity_right hrm.ennreal_ofReal]
  have hp2 : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ q (z.2 - z.1) :=
    hqm.comp (measurable_snd.sub measurable_fst)
  have hpd : IsProbDensity (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ q (z.2 - z.1))
      (μ.prod volume) := by
    have hi : Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ q (z.2 - z.1)) (μ.prod volume) := by
      refine (integrable_prod_iff hp2.aestronglyMeasurable).2
        ⟨Filter.Eventually.of_forall fun x ↦ hq.2.1.comp_sub_right x, ?_⟩
      simp_rw [integral_sub_right_eq_self (fun y ↦ ‖q y‖)]
      exact integrable_const _
    refine ⟨fun z ↦ hq.1 _, hi, ?_⟩
    rw [integral_prod _ hi]
    simp_rw [integral_sub_right_eq_self (fun y ↦ q y), hq.2.2]
    simp
  have hgd : IsProbDensity (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ r z.2) (μ.prod volume) := by
    have hi : Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ r z.2) (μ.prod volume) := by
      refine (integrable_prod_iff (hrm.comp measurable_snd).aestronglyMeasurable).2
        ⟨Filter.Eventually.of_forall fun x ↦ hrprob.2.1, ?_⟩
      simp
    refine ⟨fun z ↦ hr0 _, hi, ?_⟩
    rw [integral_prod _ hi]
    simp [hrprob.2.2]
  have h₀ : ∀ᵐ z ∂(μ.prod volume), r z.2 = 0 → q (z.2 - z.1) = 0 := by
    have hset : MeasurableSet {z : (Fin n → ℝ) × (Fin n → ℝ) | r z.2 = 0 → q (z.2 - z.1) = 0} := by
      have h1 := measurableSet_eq_fun (hrm.comp measurable_snd)
        (measurable_const : Measurable fun _ : (Fin n → ℝ) × (Fin n → ℝ) ↦ (0 : ℝ))
      have h2 := measurableSet_eq_fun hp2
        (measurable_const : Measurable fun _ : (Fin n → ℝ) × (Fin n → ℝ) ↦ (0 : ℝ))
      convert h1.compl.union h2 using 1
      ext z
      simp [imp_iff_not_or]
    rw [Measure.ae_prod_iff_ae_ae hset, Measure.ae_ae_comm (p := fun x y ↦ r y = 0 → q (y - x) = 0) hset]
    filter_upwards [hae] with y hy
    by_cases hry : r y = 0
    · have := (integral_eq_zero_iff_of_nonneg (fun x ↦ hq.1 _) hy.1).1 hry
      filter_upwards [this] with x hx _
      exact hx
    · exact Filter.Eventually.of_forall fun x h ↦ absurd h hry
  have hlm : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ log (r z.2) :=
    measurable_log.comp (hrm.comp measurable_snd)
  have h1 : Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ q (z.2 - z.1) * log (q (z.2 - z.1)))
      (μ.prod volume) := by
    have hm : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦
        q (z.2 - z.1) * log (q (z.2 - z.1)) := hp2.mul (measurable_log.comp hp2)
    refine (integrable_prod_iff hm.aestronglyMeasurable).2
      ⟨Filter.Eventually.of_forall fun x ↦ ?_, ?_⟩
    · have := hqint.neg.comp_sub_right x
      simpa [negMulLog] using this
    · show Integrable (fun x ↦ ∫ y, ‖q (y - x) * log (q (y - x))‖) μ
      simp_rw [integral_sub_right_eq_self (fun y ↦ ‖q y * log (q y)‖)]
      exact integrable_const _
  have h2 : Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ q (z.2 - z.1) * log (r z.2))
      (μ.prod volume) := by
    have hm : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ q (z.2 - z.1) * log (r z.2) :=
      hp2.mul hlm
    refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [hae] with y hy
      exact hy.1.mul_const _
    · refine hrint.norm.congr (Filter.Eventually.of_forall fun y ↦ ?_)
      show ‖negMulLog (r y)‖ = ∫ x, ‖q (y - x) * log (r y)‖ ∂μ
      simp_rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hq.1 _)]
      rw [integral_mul_const]
      simp only [negMulLog, neg_mul, abs_neg, abs_mul, abs_of_nonneg (hr0 y)]
      rfl
  have heq : (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ q (z.2 - z.1) * log (q (z.2 - z.1) / r z.2))
      =ᵐ[μ.prod volume] fun z ↦ q (z.2 - z.1) * log (q (z.2 - z.1)) -
        q (z.2 - z.1) * log (r z.2) := by
    filter_upwards [h₀] with z hz
    by_cases hqz : q (z.2 - z.1) = 0
    · simp [hqz]
    · have hrz : r z.2 ≠ 0 := fun h ↦ hqz (hz h)
      rw [log_div hqz hrz, mul_sub]
  rw [mutualInfoMeasure, hprod, hP, klDiv_withDensity_ofReal hpd hgd h₀ ((h1.sub h2).congr heq.symm),
    integral_congr_ae heq, integral_sub h1 h2, integral_prod _ h1, integral_prod_symm _ h2]
  simp_rw [integral_sub_right_eq_self (fun y ↦ q y * log (q y)), integral_mul_const]
  congr 1
  rw [integral_const, probReal_univ, one_smul]
  simp only [diffEntropy, negMulLog, neg_mul, integral_neg]
  ring

/-- Modifying the noise density on a null set changes `∫ q(y - x) dμ(x)` only for a null set of
`y`. -/
theorem ae_integral_sub_congr (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    {q q₀ : (Fin n → ℝ) → ℝ} (h : q =ᵐ[volume] q₀) :
    (fun y ↦ ∫ x, q (y - x) ∂μ) =ᵐ[volume] fun y ↦ ∫ x, q₀ (y - x) ∂μ := by
  set N := toMeasurable volume {x | q x ≠ q₀ x}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : volume N = 0 := by rw [measure_toMeasurable]; exact h
  have hset : MeasurableSet {z : (Fin n → ℝ) × (Fin n → ℝ) | z.2 - z.1 ∉ N} :=
    (hN.preimage (measurable_snd.sub measurable_fst)).compl
  have h1 : ∀ᵐ x ∂μ, ∀ᵐ y, y - x ∉ N := Filter.Eventually.of_forall fun x ↦ by
    have : volume ((fun y ↦ y - x) ⁻¹' N) = 0 := by
      have : (fun y ↦ y - x) = (· + -x) := by ext; simp [sub_eq_add_neg]
      rw [this, measure_preimage_add_right]; exact hN0
    exact measure_eq_zero_iff_ae_notMem.1 this
  have h2 := (Measure.ae_ae_comm (μ := μ) (ν := volume) (p := fun x y ↦ y - x ∉ N) hset).1 h1
  filter_upwards [h2] with y hy
  refine integral_congr_ae ?_
  filter_upwards [hy] with x hx
  by_contra hne
  exact hx (subset_toMeasurable _ _ hne)

/-- A function of the difference `y - x`, integrable in `y`, is integrable on `volume × μ`. -/
theorem integrable_comp_sub_prod (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    {f : (Fin n → ℝ) → ℝ} (hfm : Measurable f) (hf : Integrable f) :
    Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ f (z.1 - z.2)) (volume.prod μ) := by
  refine (integrable_prod_iff' (hfm.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable).2
    ⟨Filter.Eventually.of_forall fun x ↦ hf.comp_sub_right x, ?_⟩
  show Integrable (fun x ↦ ∫ y, ‖f (y - x)‖) μ
  simp_rw [integral_sub_right_eq_self (fun y ↦ ‖f y‖)]
  exact integrable_const _

/-- The received signal has a probability density, `y ↦ ∫ q(y - x) dμ(x)`. -/
theorem isProbDensity_integral_sub (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    {q : (Fin n → ℝ) → ℝ} (hqm : Measurable q) (hq : IsProbDensity q) :
    IsProbDensity fun y ↦ ∫ x, q (y - x) ∂μ := by
  have hi := integrable_comp_sub_prod μ hqm hq.2.1
  refine ⟨fun y ↦ integral_nonneg fun x ↦ hq.1 _, hi.integral_prod_left, ?_⟩
  rw [← integral_prod _ hi, integral_prod_symm _ hi]
  simp_rw [integral_sub_right_eq_self (fun y ↦ q y), hq.2.2]
  simp

/-- The received signal has a finite second moment when the input and the noise have. -/
theorem integrable_sum_sq_mul_integral_sub (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (hμ₂ : Integrable (fun x ↦ ∑ i, x i ^ 2) μ) {q : (Fin n → ℝ) → ℝ} (hqm : Measurable q)
    (hq : IsProbDensity q) (hq₂ : Integrable fun x ↦ (∑ i, x i ^ 2) * q x) :
    Integrable fun y ↦ (∑ i, y i ^ 2) * ∫ x, q (y - x) ∂μ := by
  have hm : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ (∑ i, z.1 i ^ 2) * q (z.1 - z.2) :=
    (Finset.measurable_sum _ fun i _ ↦ ((measurable_pi_apply i).comp measurable_fst).pow_const 2).mul
      (hqm.comp (measurable_fst.sub measurable_snd))
  have hbound : ∀ x y : Fin n → ℝ, (∑ i, y i ^ 2) * q (y - x) ≤
      2 * ((∑ i, (y - x) i ^ 2) * q (y - x)) + 2 * (∑ i, x i ^ 2) * q (y - x) := by
    intro x y
    have h1 : ∑ i, y i ^ 2 ≤ 2 * ∑ i, (y - x) i ^ 2 + 2 * ∑ i, x i ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [Pi.sub_apply]
      nlinarith [sq_nonneg (y i - 2 * x i)]
    nlinarith [hq.1 (y - x)]
  have hi : Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ (∑ i, z.1 i ^ 2) * q (z.1 - z.2))
      (volume.prod μ) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨Filter.Eventually.of_forall
      fun x ↦ ?_, ?_⟩
    · refine Integrable.mono' (((hq₂.comp_sub_right x).const_mul 2).add
        ((hq.2.1.comp_sub_right x).const_mul (2 * ∑ i, x i ^ 2)))
        (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
        (hq.1 _))]
      have := hbound x y
      simp only [Pi.add_apply]
      linarith
    · have hint : ∀ x, ∫ y, ‖(∑ i, y i ^ 2) * q (y - x)‖ ≤
          2 * (∫ y, (∑ i, y i ^ 2) * q y) + 2 * ∑ i, x i ^ 2 := fun x ↦ by
        have hA := (hq₂.comp_sub_right x).const_mul 2
        have hB := (hq.2.1.comp_sub_right x).const_mul (2 * ∑ i, x i ^ 2)
        calc ∫ y, ‖(∑ i, y i ^ 2) * q (y - x)‖
            ≤ ∫ y, (2 * ((∑ i, (y - x) i ^ 2) * q (y - x)) + 2 * (∑ i, x i ^ 2) * q (y - x)) := by
              refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y ↦ norm_nonneg _)
                (hA.add hB) (Filter.Eventually.of_forall fun y ↦ ?_)
              show ‖(∑ i, y i ^ 2) * q (y - x)‖ ≤ _
              rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ ↦
                sq_nonneg _) (hq.1 _))]
              exact hbound x y
          _ = 2 * (∫ y, (∑ i, y i ^ 2) * q y) + 2 * ∑ i, x i ^ 2 := by
              have e1 : ∫ y, (∑ i, (y - x) i ^ 2) * q (y - x) = ∫ y, (∑ i, y i ^ 2) * q y :=
                integral_sub_right_eq_self (fun y ↦ (∑ i, y i ^ 2) * q y) x
              have e2 : ∫ y, q (y - x) = ∫ y, q y := integral_sub_right_eq_self (fun y ↦ q y) x
              rw [integral_add hA hB, integral_const_mul, integral_const_mul, e1, e2, hq.2.2,
                mul_one]
      have hsm : AEStronglyMeasurable (fun x ↦ ∫ y, ‖(∑ i, y i ^ 2) * q (y - x)‖) μ :=
        (hm.norm.stronglyMeasurable.integral_prod_left' (μ := volume)).aestronglyMeasurable
      refine Integrable.mono' ((integrable_const (2 * (∫ y, (∑ i, y i ^ 2) * q y))).add
        (hμ₂.const_mul 2)) hsm (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun y ↦ norm_nonneg _)]
      show ∫ y, ‖(∑ i, y i ^ 2) * q (y - x)‖ ≤ _
      exact hint x
  have := hi.integral_prod_left
  refine this.congr (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only
  rw [integral_const_mul]

/-- The received signal has a finite entropy when the noise has a finite entropy and a finite
power and the input has a finite power. -/
theorem integrable_negMulLog_integral_sub (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (hμ₂ : Integrable (fun x ↦ ∑ i, x i ^ 2) μ) {q : (Fin n → ℝ) → ℝ} (hqm : Measurable q)
    (hq : IsProbDensity q) (hqint : Integrable fun x ↦ negMulLog (q x))
    (hq₂ : Integrable fun x ↦ (∑ i, x i ^ 2) * q x) :
    Integrable fun y ↦ negMulLog (∫ x, q (y - x) ∂μ) := by
  have hr := isProbDensity_integral_sub μ hqm hq
  refine integrable_negMulLog_of_integrable_max hr.1 hr.2.1.1
    (integrable_sum_sq_mul_integral_sub μ hμ₂ hqm hq hq₂) ?_
  let ψ : ℝ → ℝ := fun t ↦ max (-negMulLog t) 0
  have hψc : Continuous ψ := continuous_negMulLog.neg.max continuous_const
  have hψ : ConvexOn ℝ (Set.Ici 0) ψ :=
    concaveOn_negMulLog.neg.sup (convexOn_const 0 (convex_Ici 0))
  have hψq : Integrable fun x ↦ ψ (q x) := hqint.neg.pos_part
  have hψm : Measurable fun x ↦ ψ (q x) := hψc.measurable.comp hqm
  have h1 := integrable_comp_sub_prod μ hqm hq.2.1
  have h2 := integrable_comp_sub_prod μ hψm hψq
  refine Integrable.mono' h2.integral_prod_left (hψc.comp_aestronglyMeasurable hr.2.1.1) ?_
  filter_upwards [h1.prod_right_ae, h2.prod_right_ae] with y hy1 hy2
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact hψ.map_integral_le hψc.continuousOn isClosed_Ici
    (Filter.Eventually.of_forall fun x ↦ hq.1 _) hy1 hy2

/-- The received signal has a finite entropy under a power constraint, for any noise density of
finite entropy and finite power. -/
theorem integrable_negMulLog_integral_sub_of_mem (μ : Measure (Fin n → ℝ)) {P : ℝ}
    (hμ : μ ∈ powerConstraint n P) {q : (Fin n → ℝ) → ℝ} (hq : IsProbDensity q)
    (hqint : Integrable fun x ↦ negMulLog (q x))
    (hq₂ : Integrable fun x ↦ (∑ i, x i ^ 2) * q x) :
    Integrable fun y ↦ negMulLog (∫ x, q (y - x) ∂μ) := by
  have := hμ.1
  obtain ⟨q₀, hq₀m, hq₀, hqq₀⟩ := hq.exists_measurable
  have hneg : (fun x ↦ negMulLog (q x)) =ᵐ[volume] fun x ↦ negMulLog (q₀ x) :=
    hqq₀.mono fun x hx ↦ by simp only [hx]
  have h2 : (fun x ↦ (∑ i, x i ^ 2) * q x) =ᵐ[volume] fun x ↦ (∑ i, x i ^ 2) * q₀ x :=
    hqq₀.mono fun x hx ↦ by simp only [hx]
  refine (integrable_negMulLog_integral_sub μ hμ.2.1 hq₀m hq₀ (hqint.congr hneg)
    (hq₂.congr h2)).congr ?_
  filter_upwards [ae_integral_sub_congr μ hqq₀] with y hy
  simp only [hy]

/-- The law of the received signal is the convolution of the input law and the noise law. -/
theorem additiveNoiseKernel_comp_eq_conv_aux (μ ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : additiveNoiseKernel ν ∘ₘ μ = μ ∗ ν := by
  rw [← Measure.snd_compProd, compProd_additiveNoiseKernel, Measure.snd,
    Measure.map_map measurable_snd (measurable_fst.prodMk measurable_add)]
  rfl

/-- The convolution of two products of laws on the real line is the product of the
convolutions. -/
theorem pi_conv_pi (μ ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] :
    (Measure.pi μ) ∗ (Measure.pi ν) = Measure.pi fun i ↦ μ i ∗ ν i := by
  rw [Measure.conv, ← (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) μ ν).map_eq,
    Measure.map_map measurable_add (MeasurableEquiv.measurable _)]
  have : ((fun x : (Fin n → ℝ) × (Fin n → ℝ) ↦ x.1 + x.2) ∘
      MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)) =
      fun w i ↦ (fun p : ℝ × ℝ ↦ p.1 + p.2) (w i) := by
    ext w i; rfl
  rw [this, Measure.pi_map_pi (fun i ↦ measurable_add.aemeasurable)]
  rfl

/-- White Gaussian noises add: powers `P` and `N` give the power `P + N`. -/
theorem whiteNoise_conv_whiteNoise {P N : ℝ} (hP : 0 ≤ P) (hN : 0 ≤ N) :
    whiteNoise n P ∗ whiteNoise n N = whiteNoise n (P + N) := by
  rw [whiteNoise, whiteNoise, whiteNoise, pi_conv_pi]
  congr 1
  funext i
  rw [gaussianReal_conv_gaussianReal, add_zero, Real.toNNReal_add hP hN]

/-- White Gaussian noise of power `N > 0` has the density `∏ᵢ φ_N(xᵢ)`. -/
theorem whiteNoise_eq_withDensity {N : ℝ} (hN : 0 < N) :
    whiteNoise n N = volume.withDensity fun x ↦
      ENNReal.ofReal (∏ i, gaussianPDFReal 0 N.toNNReal (x i)) := by
  rw [whiteNoise, ← pi_withDensity_ofReal n (fun x ↦ gaussianPDFReal_nonneg _ _ x)
    (integrable_gaussianPDFReal _ _)]
  congr 1
  funext i
  rw [gaussianReal_of_var_ne_zero _ (toNNReal_pos.2 hN).ne']
  rfl

/-- The second moment of white Gaussian noise of power `N ≥ 0`: `∫ ∑ᵢ xᵢ² = n N`. -/
theorem integrable_and_integral_sum_sq_whiteNoise {N : ℝ} (hN : 0 ≤ N) :
    Integrable (fun x : Fin n → ℝ ↦ ∑ i, x i ^ 2) (whiteNoise n N) ∧
      ∫ x, ∑ i, x i ^ 2 ∂(whiteNoise n N) = n * N := by
  have hsq : Integrable (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 N.toNNReal) :=
    (memLp_id_gaussianReal (μ := 0) (v := N.toNNReal) 2).integrable_sq
  have hmp : ∀ i : Fin n, MeasurePreserving (fun x : Fin n → ℝ ↦ x i)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 N.toNNReal) (gaussianReal 0 N.toNNReal) :=
    fun i ↦ measurePreserving_eval _ i
  have h1 : ∀ i : Fin n, Integrable (fun x : Fin n → ℝ ↦ x i ^ 2)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 N.toNNReal) := fun i ↦
    (hmp i).integrable_comp_of_integrable hsq
  have hv : ∫ t, t ^ 2 ∂(gaussianReal 0 N.toNNReal) = N := by
    have h0 : ∫ t, id t ∂(gaussianReal 0 N.toNNReal) = 0 := integral_id_gaussianReal
    have := variance_of_integral_eq_zero (μ := gaussianReal 0 N.toNNReal)
      measurable_id.aemeasurable h0
    rw [variance_id_gaussianReal] at this
    rw [show (fun t : ℝ ↦ t ^ 2) = fun t ↦ id t ^ 2 from rfl, ← this, Real.coe_toNNReal _ hN]
  have h2 : ∀ i : Fin n, ∫ x, x i ^ 2 ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 N.toNNReal) = N :=
    fun i ↦ by
    refine Eq.trans ?_ hv
    conv_rhs => rw [← (hmp i).map_eq]
    rw [integral_map (measurable_pi_apply i).aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun t : ℝ ↦ t ^ 2) _)]
  unfold whiteNoise
  refine ⟨integrable_finsetSum _ fun i _ ↦ h1 i, ?_⟩
  rw [integral_finsetSum _ fun i _ ↦ h1 i]
  simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The second moment about the mean `b` of the noise, for the sum of independent vectors:
`∫ |y - b|² d(μ ∗ ν) = ∫ |x|² dμ + ∫ |z - b|² dν`. -/
theorem integral_sum_sub_sq_conv (μ ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ₂ : Integrable (fun x ↦ ∑ i, x i ^ 2) μ)
    (hν₂ : Integrable (fun x ↦ ∑ i, x i ^ 2) ν) (b : Fin n → ℝ)
    (hb : ∀ i, ∫ z, z i ∂ν = b i) :
    ∫ y, ∑ i, (y i - b i) ^ 2 ∂(μ ∗ ν) =
      ∫ x, ∑ i, x i ^ 2 ∂μ + ∫ z, ∑ i, (z i - b i) ^ 2 ∂ν := by
  have hc : ∀ (ρ : Measure (Fin n → ℝ)) [IsProbabilityMeasure ρ],
      Integrable (fun x ↦ ∑ i, x i ^ 2) ρ → ∀ (c : Fin n → ℝ) i,
        Integrable (fun x ↦ x i) ρ ∧ Integrable (fun x ↦ (x i - c i) ^ 2) ρ := by
    intro ρ _ h c i
    have hsq : Integrable (fun x : Fin n → ℝ ↦ x i ^ 2) ρ := by
      refine Integrable.mono' h ((measurable_pi_apply i).pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact Finset.single_le_sum (f := fun i ↦ x i ^ 2) (fun j _ ↦ sq_nonneg _)
        (Finset.mem_univ i)
    have h1 : Integrable (fun x : Fin n → ℝ ↦ x i) ρ := by
      refine Integrable.mono' (hsq.add (integrable_const 1))
        (measurable_pi_apply i).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs]
      simp only [Pi.add_apply]
      nlinarith [abs_nonneg (x i), sq_abs (x i), sq_nonneg (|x i| - 1)]
    refine ⟨h1, ?_⟩
    have : (fun x : Fin n → ℝ ↦ (x i - c i) ^ 2) =
        fun x ↦ x i ^ 2 - 2 * c i * x i + c i ^ 2 := by funext x; ring
    rw [this]
    exact (hsq.sub (h1.const_mul _)).add (integrable_const _)
  have hm : Measurable fun y : Fin n → ℝ ↦ ∑ i, (y i - b i) ^ 2 :=
    Finset.measurable_sum _ fun i _ ↦ ((measurable_pi_apply i).sub measurable_const).pow_const 2
  rw [Measure.conv, integral_map measurable_add.aemeasurable hm.aestronglyMeasurable]
  have hexp : ∀ p : (Fin n → ℝ) × (Fin n → ℝ), ∑ i, ((p.1 + p.2) i - b i) ^ 2 =
      ∑ i, p.1 i ^ 2 + ∑ i, 2 * (p.1 i * (p.2 i - b i)) + ∑ i, (p.2 i - b i) ^ 2 := by
    intro p
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.add_apply]
    ring
  simp_rw [hexp]
  have hνi : ∀ i, Integrable (fun z : Fin n → ℝ ↦ z i - b i) ν := fun i ↦
    (hc ν hν₂ b i).1.sub (integrable_const _)
  have i2' : ∀ i, Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ 2 * (p.1 i * (p.2 i - b i)))
      (μ.prod ν) := fun i ↦ ((hc μ hμ₂ 0 i).1.mul_prod (hνi i)).const_mul 2
  have i1 : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ ∑ i, p.1 i ^ 2) (μ.prod ν) :=
    hμ₂.comp_fst ν
  have i2 : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ ∑ i, 2 * (p.1 i * (p.2 i - b i)))
      (μ.prod ν) := integrable_finsetSum _ fun i _ ↦ i2' i
  have i3 : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ ∑ i, (p.2 i - b i) ^ 2)
      (μ.prod ν) :=
    (integrable_finsetSum _ fun i _ ↦ (hc ν hν₂ b i).2).comp_snd μ
  have h0 : ∀ i, ∫ p : (Fin n → ℝ) × (Fin n → ℝ), 2 * (p.1 i * (p.2 i - b i)) ∂(μ.prod ν) = 0 := by
    intro i
    rw [integral_const_mul, integral_prod_mul (fun x : Fin n → ℝ ↦ x i)
      (fun z : Fin n → ℝ ↦ z i - b i), integral_sub (hc ν hν₂ b i).1 (integrable_const _), hb i]
    simp
  have e1 := integral_add (i1.add i2) i3
  have e2 := integral_add i1 i2
  simp only [Pi.add_apply] at e1 e2
  rw [e1, e2, integral_fun_fst (fun x : Fin n → ℝ ↦ ∑ i, x i ^ 2),
    integral_fun_snd (fun z : Fin n → ℝ ↦ ∑ i, (z i - b i) ^ 2),
    integral_finsetSum _ fun i _ ↦ i2' i]
  simp [h0]

/-- White Gaussian noise is centred. -/
theorem integral_coord_whiteNoise (N : ℝ) (i : Fin n) : ∫ x, x i ∂(whiteNoise n N) = 0 := by
  have hmp : MeasurePreserving (fun x : Fin n → ℝ ↦ x i)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 N.toNNReal) (gaussianReal 0 N.toNNReal) :=
    measurePreserving_eval _ i
  unfold whiteNoise
  refine Eq.trans ?_ (integral_id_gaussianReal (μ := 0) (v := N.toNNReal))
  conv_rhs => rw [← hmp.map_eq]
  rw [integral_map (measurable_pi_apply i).aemeasurable
    (aestronglyMeasurable_id : AEStronglyMeasurable (fun t : ℝ ↦ t) _)]

/-- White Gaussian noise of power `N > 0` has the density `whiteNoiseDensity N`. -/
theorem whiteNoise_eq_withDensity_whiteNoiseDensity {N : ℝ} (hN : 0 < N) :
    whiteNoise n N = volume.withDensity fun x ↦ ENNReal.ofReal (whiteNoiseDensity N x) :=
  whiteNoise_eq_withDensity hN

/-- Through white Gaussian noise of power `N`, an input law of power at most `P` gives a received
signal of second moment at most `n (P + N)`. -/
theorem integral_sum_sq_mul_integral_sub_whiteNoise_le {N P : ℝ} (hN : 0 < N)
    (μ : Measure (Fin n → ℝ)) (hμ : μ ∈ powerConstraint n P) :
    ∫ y, (∑ i, (y i - (0 : Fin n → ℝ) i) ^ 2) *
      ∫ x, whiteNoiseDensity N (y - x) ∂μ ≤ n * (P + N) := by
  have := hμ.1
  have hq := isProbDensity_whiteNoiseDensity (n := n) hN
  have hqm := measurable_whiteNoiseDensity (n := n) N
  have hr := isProbDensity_integral_sub μ hqm hq
  have hlaw : volume.withDensity (fun y ↦ ENNReal.ofReal (∫ x, whiteNoiseDensity N (y - x) ∂μ)) =
      μ ∗ whiteNoise n N := by
    rw [← additiveNoiseKernel_comp_withDensity μ hqm hq,
      ← whiteNoise_eq_withDensity_whiteNoiseDensity hN, additiveNoiseKernel_comp_eq_conv_aux]
  have hcomm : (fun y ↦ (∑ i, (y i - (0 : Fin n → ℝ) i) ^ 2) *
      ∫ x, whiteNoiseDensity N (y - x) ∂μ) = fun y ↦ (∫ x, whiteNoiseDensity N (y - x) ∂μ) *
      ∑ i, (y i - (0 : Fin n → ℝ) i) ^ 2 := by funext y; ring
  rw [hcomm, ← integral_withDensity_ofReal hr.2.1.1.aemeasurable hr.1, hlaw,
    integral_sum_sub_sq_conv μ (whiteNoise n N) hμ.2.1
      (integrable_and_integral_sum_sq_whiteNoise hN.le).1 0
      (fun i ↦ integral_coord_whiteNoise N i)]
  simp only [Pi.zero_apply, sub_zero]
  rw [(integrable_and_integral_sum_sq_whiteNoise hN.le).2]
  have := hμ.2.2
  linarith

end Density

section Rate

/-- For an input law `μ` and a noise of density `q` added independently, with finite entropies of
the noise and of the received signal (of density `y ↦ ∫ q(y - x) dμ(x)`), the rate of
transmission is `H(y) - H(n)`. -/
theorem mutualInfoMeasure_compProd_additiveNoiseKernel (μ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] {q : (Fin n → ℝ) → ℝ} (hq : IsProbDensity q)
    (hqint : Integrable fun x ↦ negMulLog (q x))
    (hrint : Integrable fun y ↦ negMulLog (∫ x, q (y - x) ∂μ)) :
    mutualInfoMeasure
        (μ ⊗ₘ additiveNoiseKernel (volume.withDensity fun x ↦ ENNReal.ofReal (q x))) =
      ENNReal.ofReal (diffEntropy (fun y ↦ ∫ x, q (y - x) ∂μ) - diffEntropy q) := by
  obtain ⟨q₀, hq₀m, hq₀, hqq₀⟩ := hq.exists_measurable
  have hw : (volume.withDensity fun x ↦ ENNReal.ofReal (q x)) =
      volume.withDensity fun x ↦ ENNReal.ofReal (q₀ x) :=
    withDensity_congr_ae (hqq₀.mono fun x hx ↦ by simp only [hx])
  have hr := ae_integral_sub_congr μ hqq₀
  have hneg : (fun x ↦ negMulLog (q x)) =ᵐ[volume] fun x ↦ negMulLog (q₀ x) :=
    hqq₀.mono fun x hx ↦ by simp only [hx]
  have hnegr : (fun y ↦ negMulLog (∫ x, q (y - x) ∂μ)) =ᵐ[volume]
      fun y ↦ negMulLog (∫ x, q₀ (y - x) ∂μ) := hr.mono fun y hy ↦ by simp only [hy]
  rw [hw, mutualInfoMeasure_compProd_additiveNoiseKernel_of_measurable μ hq₀m hq₀
    (hqint.congr hneg) (hrint.congr hnegr)]
  simp only [diffEntropy]
  rw [integral_congr_ae hneg, integral_congr_ae hnegr]


/-- For an input density `p` and a noise density `q` added independently, the joint density of
`(x, y)` is `p(x) q(y - x)`, and `H(x) - H_y(x) = H(y) - H(n)`, the received signal having the
density `convDensity p q`. -/
theorem diffEntropy_sub_condDiffEntropy_additive {p q : (Fin n → ℝ) → ℝ} (hp : IsProbDensity p)
    (hq : IsProbDensity q) (hpint : Integrable fun x ↦ negMulLog (p x))
    (hqint : Integrable fun x ↦ negMulLog (q x))
    (hrint : Integrable fun y ↦ negMulLog (convDensity p q y)) :
    diffEntropy p -
        condDiffEntropy (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ p z.2 * q (z.1 - z.2)) volume
          volume =
      diffEntropy (convDensity p q) - diffEntropy q := by
  sorry

/-- The capacity of the additive noise channel with noise density `q` is the least upper bound of
`H(y) - H(n)` over the input laws of the constraint, when the received signals have finite
entropies. -/
theorem channelCapacity_additiveNoiseKernel_eq_iSup {q : (Fin n → ℝ) → ℝ} (hq : IsProbDensity q)
    (hqint : Integrable fun x ↦ negMulLog (q x)) {S : Set (Measure (Fin n → ℝ))}
    (hS : ∀ μ ∈ S, IsProbabilityMeasure μ ∧
      Integrable fun y ↦ negMulLog (∫ x, q (y - x) ∂μ)) :
    channelCapacity (additiveNoiseKernel (volume.withDensity fun x ↦ ENNReal.ofReal (q x))) S =
      ⨆ μ ∈ S, ENNReal.ofReal (diffEntropy (fun y ↦ ∫ x, q (y - x) ∂μ) - diffEntropy q) := by
  unfold channelCapacity
  refine iSup_congr fun μ ↦ iSup_congr fun hμ ↦ ?_
  have := (hS μ hμ).1
  exact mutualInfoMeasure_compProd_additiveNoiseKernel μ hq hqint (hS μ hμ).2

/-- For a noise of density `q` with finite entropy and finite power, and input laws of power at
most `P`, the received signals have finite entropies, and the capacity is the least upper bound of
`H(y) - H(n)` over the input laws of the constraint. -/
theorem channelCapacity_additiveNoiseKernel_eq_iSup_of_subset {q : (Fin n → ℝ) → ℝ}
    (hq : IsProbDensity q) (hqint : Integrable fun x ↦ negMulLog (q x))
    (hq₂ : Integrable fun x ↦ (∑ i, x i ^ 2) * q x) {P : ℝ} {S : Set (Measure (Fin n → ℝ))}
    (hS : S ⊆ powerConstraint n P) :
    channelCapacity (additiveNoiseKernel (volume.withDensity fun x ↦ ENNReal.ofReal (q x))) S =
      ⨆ μ ∈ S, ENNReal.ofReal (diffEntropy (fun y ↦ ∫ x, q (y - x) ∂μ) - diffEntropy q) :=
  channelCapacity_additiveNoiseKernel_eq_iSup hq hqint fun μ hμ ↦
    ⟨(hS hμ).1, integrable_negMulLog_integral_sub_of_mem μ (hS hμ) hq hqint hq₂⟩

/-- The law of the received signal through the additive noise channel is the convolution of the
input law and the noise law. -/
theorem additiveNoiseKernel_comp_eq_conv (μ ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : additiveNoiseKernel ν ∘ₘ μ = μ ∗ ν :=
  additiveNoiseKernel_comp_eq_conv_aux μ ν

end Rate

section White

/-- White Gaussian signals of power `P` are admissible under the power `P` and, through white
Gaussian noise of power `N`, give the rate `(n/2) log ((P + N) / N)`. -/
theorem mutualInfoMeasure_whiteNoise_compProd {P N : ℝ} (hP : 0 ≤ P) (hN : 0 < N) :
    whiteNoise n P ∈ powerConstraint n P ∧
      mutualInfoMeasure (whiteNoise n P ⊗ₘ additiveNoiseKernel (whiteNoise n N)) =
        ENNReal.ofReal (n / 2 * log ((P + N) / N)) := by
  have hmem : whiteNoise n P ∈ powerConstraint n P :=
    ⟨inferInstance, (integrable_and_integral_sum_sq_whiteNoise hP).1,
      (integrable_and_integral_sum_sq_whiteNoise hP).2.le⟩
  refine ⟨hmem, ?_⟩
  have hPN : 0 < P + N := by linarith
  have hq := isProbDensity_whiteNoiseDensity (n := n) hN
  have hqm := measurable_whiteNoiseDensity (n := n) N
  obtain ⟨hqint, hqH⟩ := diffEntropy_whiteNoiseDensity (n := n) hN
  have hq₂ := (secondMoment_whiteNoiseDensity (n := n) hN).1
  rw [whiteNoise_eq_withDensity_whiteNoiseDensity hN,
    mutualInfoMeasure_compProd_additiveNoiseKernel _ hq hqint
      (integrable_negMulLog_integral_sub_of_mem _ hmem hq hqint hq₂)]
  have hr := isProbDensity_integral_sub (whiteNoise n P) hqm hq
  have hreq : (fun y ↦ ∫ x, whiteNoiseDensity N (y - x) ∂(whiteNoise n P)) =ᵐ[volume]
      whiteNoiseDensity (P + N) := by
    have h1 := additiveNoiseKernel_comp_withDensity (whiteNoise n P) hqm hq
    rw [← whiteNoise_eq_withDensity_whiteNoiseDensity hN, additiveNoiseKernel_comp_eq_conv,
      whiteNoise_conv_whiteNoise hP hN.le, whiteNoise_eq_withDensity_whiteNoiseDensity hPN] at h1
    have h2 := (withDensity_eq_iff_of_sigmaFinite
      (measurable_whiteNoiseDensity (P + N)).ennreal_ofReal.aemeasurable
      hr.2.1.1.aemeasurable.ennreal_ofReal).1 h1
    filter_upwards [h2] with y hy
    exact ((ENNReal.ofReal_eq_ofReal_iff ((isProbDensity_whiteNoiseDensity hPN).1 y)
      (hr.1 y)).1 hy).symm
  have hH : diffEntropy (fun y ↦ ∫ x, whiteNoiseDensity N (y - x) ∂(whiteNoise n P)) =
      diffEntropy (whiteNoiseDensity (n := n) (P + N)) :=
    integral_congr_ae (hreq.mono fun y hy ↦ by simp only [hy])
  rw [hH, (diffEntropy_whiteNoiseDensity hPN).2, hqH]
  congr 1
  rw [log_div hPN.ne' hN.ne', log_mul (by positivity) hPN.ne', log_mul (by positivity) hN.ne']
  ring


/-- The capacity of `n` samples of white Gaussian noise of power `N` under the average power `P`
is `(n/2) log ((P + N) / N)`. -/
theorem channelCapacity_whiteNoise_powerConstraint {P N : ℝ} (hP : 0 ≤ P) (hN : 0 < N) :
    channelCapacity (additiveNoiseKernel (whiteNoise n N)) (powerConstraint n P) =
      ENNReal.ofReal (n / 2 * log ((P + N) / N)) := by
  have hPN : 0 < P + N := by linarith
  have hq := isProbDensity_whiteNoiseDensity (n := n) hN
  have hqm := measurable_whiteNoiseDensity (n := n) N
  obtain ⟨hqint, hqH⟩ := diffEntropy_whiteNoiseDensity (n := n) hN
  have hq₂ := (secondMoment_whiteNoiseDensity (n := n) hN).1
  apply le_antisymm
  · refine iSup₂_le fun μ hμ ↦ ?_
    have := hμ.1
    have hrint := integrable_negMulLog_integral_sub_of_mem μ hμ hq hqint hq₂
    rw [whiteNoise_eq_withDensity_whiteNoiseDensity hN,
      mutualInfoMeasure_compProd_additiveNoiseKernel μ hq hqint hrint]
    refine ENNReal.ofReal_le_ofReal ?_
    have hr := isProbDensity_integral_sub μ hqm hq
    have hr₂ := integrable_sum_sq_mul_integral_sub μ hμ.2.1 hqm hq hq₂
    have hb := diffEntropy_le_of_secondMoment hr hrint hr₂ 0 hPN
    have hs := integral_sum_sq_mul_integral_sub_whiteNoise_le hN μ hμ
    have h2 : (2 * (P + N))⁻¹ * ∫ y, (∑ i, (y i - (0 : Fin n → ℝ) i) ^ 2) *
        ∫ x, whiteNoiseDensity N (y - x) ∂μ ≤ n / 2 := by
      calc _ ≤ (2 * (P + N))⁻¹ * (n * (P + N)) :=
            mul_le_mul_of_nonneg_left hs (by positivity)
        _ = n / 2 := by field_simp
    rw [hqH, log_div hPN.ne' hN.ne']
    rw [log_mul (by positivity) hPN.ne'] at hb
    rw [log_mul (by positivity) hN.ne'] 
    nlinarith
  · have h := mutualInfoMeasure_whiteNoise_compProd (n := n) hP hN
    rw [← h.2]
    exact le_biSup (fun μ ↦ mutualInfoMeasure (μ ⊗ₘ additiveNoiseKernel (whiteNoise n N))) h.1


/-- The joint law of one sample through Gaussian noise read on `ℝ¹`. -/
theorem compProd_whiteNoise_one_map (μ : Measure ℝ) [IsProbabilityMeasure μ] (N : ℝ) :
    ((μ.map (MeasurableEquiv.funUnique (Fin 1) ℝ).symm) ⊗ₘ
        additiveNoiseKernel (whiteNoise 1 N)).map
      (Prod.map (MeasurableEquiv.funUnique (Fin 1) ℝ) (MeasurableEquiv.funUnique (Fin 1) ℝ)) =
      μ ⊗ₘ additiveNoiseKernel (gaussianReal 0 N.toNNReal) := by
  set e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hw : whiteNoise 1 N = (gaussianReal 0 N.toNNReal).map e.symm :=
    (MeasurePreserving.symm _ (measurePreserving_funUnique (gaussianReal 0 N.toNNReal)
      (Fin 1))).map_eq.symm
  rw [compProd_additiveNoiseKernel, compProd_additiveNoiseKernel, hw,
    Measure.map_prod_map _ _ e.symm.measurable e.symm.measurable,
    Measure.map_map (measurable_fst.prodMk measurable_add) (e.symm.measurable.prodMap
      e.symm.measurable),
    Measure.map_map (e.measurable.prodMap e.measurable)
      ((measurable_fst.prodMk measurable_add).comp (e.symm.measurable.prodMap
        e.symm.measurable))]
  congr 1

/-- The capacity of one sample of Gaussian noise of variance `N` under the power `P` is
`(1/2) log ((P + N) / N)`. -/
theorem channelCapacity_gaussianReal_costConstraint {P N : ℝ} (hP : 0 ≤ P) (hN : 0 < N) :
    channelCapacity (additiveNoiseKernel (gaussianReal 0 N.toNNReal))
        (costConstraint (fun x ↦ x ^ 2) P) =
      ENNReal.ofReal (1 / 2 * log ((P + N) / N)) := by
  set e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have h1 := channelCapacity_whiteNoise_powerConstraint (n := 1) hP hN
  simp only [Nat.cast_one] at h1
  rw [← h1]
  have hsq : (fun x : Fin 1 → ℝ ↦ ∑ i, x i ^ 2) = (fun t : ℝ ↦ t ^ 2) ∘ e := by
    funext x
    simp [e, MeasurableEquiv.funUnique, MeasurableEquiv.piUnique]
  apply le_antisymm
  · refine iSup₂_le fun μ hμ ↦ ?_
    have := hμ.1
    rw [← compProd_whiteNoise_one_map μ N, mutualInfoMeasure_map_prodMap_measurableEquiv]
    refine le_biSup (fun ν ↦ mutualInfoMeasure (ν ⊗ₘ additiveNoiseKernel (whiteNoise 1 N))) ?_
    have hce : (fun t : ℝ ↦ t ^ 2) ∘ e ∘ e.symm = fun t ↦ t ^ 2 := by
      funext t; simp
    refine ⟨inferInstance, ?_, ?_⟩
    · rw [hsq, integrable_map_equiv]
      rw [show ((fun t : ℝ ↦ t ^ 2) ∘ e) ∘ e.symm = fun t ↦ t ^ 2 from hce]
      exact hμ.2.1
    · rw [hsq, integral_map_equiv]
      simp only [Function.comp_apply, Nat.cast_one, one_mul]
      exact hμ.2.2
  · refine iSup₂_le fun ν hν ↦ ?_
    have := hν.1
    have hμ : ν.map e ∈ costConstraint (fun x : ℝ ↦ x ^ 2) P := by
      refine ⟨inferInstance, ?_, ?_⟩
      · rw [integrable_map_equiv, ← hsq]
        exact hν.2.1
      · rw [integral_map_equiv]
        have := hν.2.2
        rw [hsq] at this
        simp only [Nat.cast_one, one_mul] at this
        exact this
    have hν' : ν = (ν.map e).map e.symm := by
      rw [Measure.map_map e.symm.measurable e.measurable]; simp
    rw [hν', ← mutualInfoMeasure_map_prodMap_measurableEquiv e e, compProd_whiteNoise_one_map]
    exact le_biSup (fun μ ↦ mutualInfoMeasure (μ ⊗ₘ additiveNoiseKernel
      (gaussianReal 0 N.toNNReal))) hμ


/-- With `2W` samples per unit of time, white Gaussian noise of power `N` and the average power
`P` give the capacity `W log ((P + N) / N)` per unit of time. -/
theorem hasCapacityPerTime_whiteNoise {P N W : ℝ} (hP : 0 ≤ P) (hN : 0 < N) (hW : 0 < W) :
    HasCapacityPerTime (fun n ↦ additiveNoiseKernel (whiteNoise n N))
      (fun n ↦ powerConstraint n P) W (W * log ((P + N) / N)) := by
  have hL : 0 ≤ 1 / 2 * log ((P + N) / N) :=
    mul_nonneg (by norm_num) (log_nonneg ((one_le_div hN).2 (by linarith)))
  have h := HasCapacityPerSample.hasCapacityPerTime (κ := fun n ↦ additiveNoiseKernel
    (whiteNoise n N)) (S := fun n ↦ powerConstraint n P) ⟨hL, ?_⟩ hW
  · rwa [show 2 * W * (1 / 2 * log ((P + N) / N)) = W * log ((P + N) / N) by ring] at h
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hn)
  rw [channelCapacity_whiteNoise_powerConstraint hP hN,
    show (n : ℝ) / 2 * log ((P + N) / N) = n * (1 / 2 * log ((P + N) / N)) by ring,
    ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast, mul_comm (n : ℝ≥0∞),
    ENNReal.mul_div_cancel_right hn0 (ENNReal.natCast_ne_top _)]

/-- **Good signals make the received signal approximately white** (Shamai and Verdú 1997, for
codes). If input laws `μ n` of power at most `P` give through white Gaussian noise of power `N` a
rate per sample tending to `(1/2) log ((P + N) / N)`, the divergence per sample of the received law
from white Gaussian noise of power `P + N` tends to `0`. Proof: the divergence is at most
`(n/2) log ((P + N) / N) - I(x; y)`, since the received signal has a power at most `P + N`. -/
theorem tendsto_klDiv_whiteNoise_div {P N : ℝ} (hP : 0 ≤ P) (hN : 0 < N)
    {μ : (n : ℕ) → Measure (Fin n → ℝ)} (hμ : ∀ n, μ n ∈ powerConstraint n P)
    (hrate : Tendsto (fun n : ℕ ↦
      mutualInfoMeasure (μ n ⊗ₘ additiveNoiseKernel (whiteNoise n N)) / n) atTop
        (𝓝 (ENNReal.ofReal (1 / 2 * log ((P + N) / N))))) :
    Tendsto (fun n : ℕ ↦
      klDiv (additiveNoiseKernel (whiteNoise n N) ∘ₘ μ n) (whiteNoise n (P + N)) / n) atTop
        (𝓝 0) := by
  sorry

/-- White Gaussian noise is a Gaussian measure. -/
theorem isGaussian_whiteNoise (n : ℕ) (N : ℝ) : IsGaussian (whiteNoise n N) := by
  sorry

/-- **Cramér's theorem** (Cramér 1936), for random vectors: if the sum of two independent random
vectors is Gaussian, each of them is Gaussian. Proof: by Cramér's theorem on the real line (the
characteristic functions are entire of order at most `2`, Hadamard's factorization) applied to
every linear form. -/
theorem isGaussian_of_isGaussian_conv (μ ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : IsGaussian (μ ∗ ν)) : IsGaussian ν := by
  sorry

end White

section Arbitrary

/-- For a noise of density `q` on `ℝⁿ` with finite entropy and finite power, the capacity under
the average power `P` lies between `(n/2) log ((P + N̄) / N̄)` and `(n/2) log ((P + N) / N̄)`, with
`N` the average power and `N̄` the entropy power of the noise per sample. -/
theorem channelCapacity_additiveNoiseKernel_powerConstraint_mem_Icc (hn : 0 < n)
    {q : (Fin n → ℝ) → ℝ} (hq : IsProbDensity q) (hqint : Integrable fun x ↦ negMulLog (q x))
    (hq₂ : Integrable fun x ↦ (∑ i, x i ^ 2) * q x) {P : ℝ} (hP : 0 ≤ P) :
    channelCapacity (additiveNoiseKernel (volume.withDensity fun x ↦ ENNReal.ofReal (q x)))
        (powerConstraint n P) ∈
      Set.Icc (ENNReal.ofReal (n / 2 * log ((P + entropyPower q) / entropyPower q)))
        (ENNReal.ofReal (n / 2 * log ((P + averagePower q) / entropyPower q))) := by
  sorry

variable {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
  {Z : ℤ → Ω → ℝ} {q : (n : ℕ) → (Fin n → ℝ) → ℝ} {H : ℝ}

/-- For a stationary noise sequence of finite power and finite entropy per sample, the capacity
per unit of time under the average power `P` exists. -/
theorem exists_hasCapacityPerTime_additiveNoise (hZ : ∀ k, Measurable (Z k))
    (hstat : IsStationarySequence Z prob) (hq : HasBlockDensities Z prob q)
    (hqint : ∀ n, Integrable fun x ↦ negMulLog (q n x)) (hH : HasDiffEntropyRate q H)
    (h₂ : Integrable (fun ω ↦ Z 0 ω ^ 2) prob) {P W : ℝ} (hP : 0 ≤ P) (hW : 0 < W) :
    ∃ C, HasCapacityPerTime (fun n ↦ additiveNoiseKernel (prob.map (sampleBlock Z n)))
      (fun n ↦ powerConstraint n P) W C := by
  sorry

/-- For a noise sequence whose mean squared sample over the first `n` samples tends to `N`, with
block densities of finite entropy and entropy `H` per sample, and entropy power
`N₁ = exp (2H) / 2πe`, the capacity per unit of time `C` under the average power `P` satisfies
`W log ((P + N₁) / N₁) ≤ C ≤ W log ((P + N) / N₁)`. Proof: the bounds for each block, by the entropy
power inequality and by the maximum entropy for a given power, pass to the limit. -/
theorem HasCapacityPerTime.mem_Icc_of_additiveNoise (hZ : ∀ k, Measurable (Z k))
    (hq : HasBlockDensities Z prob q) (hqint : ∀ n, Integrable fun x ↦ negMulLog (q n x))
    (hH : HasDiffEntropyRate q H) (h₂ : ∀ k, Integrable (fun ω ↦ Z k ω ^ 2) prob) {N : ℝ}
    (hN : Tendsto (fun n : ℕ ↦ (∑ i : Fin n, ∫ ω, Z (i : ℕ) ω ^ 2 ∂prob) / n) atTop (𝓝 N))
    {P W C : ℝ} (hP : 0 ≤ P) (hW : 0 < W)
    (hC : HasCapacityPerTime (fun n ↦ additiveNoiseKernel (prob.map (sampleBlock Z n)))
      (fun n ↦ powerConstraint n P) W C) :
    C ∈ Set.Icc (W * log ((P + entropyPowerOf H) / entropyPowerOf H))
      (W * log ((P + N) / entropyPowerOf H)) := by
  sorry

end Arbitrary

section Spectral

/-- The covariance `∫_{-1/2}^{1/2} S(ν) cos 2πkν dν` at lag `k` of a stationary sequence with
spectral density `S`. -/
noncomputable def spectralCovariance (S : ℝ → ℝ) (k : ℤ) : ℝ :=
  ∫ ν in (-1 / 2 : ℝ)..(1 / 2), S ν * cos (2 * π * k * ν)

/-- The covariance matrix `(R(i - j))ᵢⱼ` of `n` successive samples of a stationary sequence with
spectral density `S`. -/
noncomputable def spectralToeplitz (S : ℝ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ spectralCovariance S ((i : ℤ) - j)

/-- For an integrable spectral density, nonnegative and positive almost everywhere, the
covariance matrices are positive definite. -/
theorem posDef_spectralToeplitz {S : ℝ → ℝ} (hS₀ : ∀ ν, 0 ≤ S ν)
    (hSpos : ∀ᵐ ν ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))), 0 < S ν)
    (hS : IntervalIntegrable S volume (-1 / 2) (1 / 2)) (n : ℕ) :
    (spectralToeplitz S n).PosDef := by
  sorry

/-- **The entropy of a Gaussian sequence with a spectral density** (Szegő 1920; Kolmogorov 1941).
The centred Gaussian densities with the covariance matrices of a spectral density `S`, nonnegative,
positive almost everywhere and integrable, with `log S` integrable, have the entropy
`(1/2) log 2πe + (1/2) ∫_{-1/2}^{1/2} log S` per sample. -/
theorem hasDiffEntropyRate_gaussianDensity_spectralToeplitz {S : ℝ → ℝ} (hS₀ : ∀ ν, 0 ≤ S ν)
    (hSpos : ∀ᵐ ν ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))), 0 < S ν)
    (hS : IntervalIntegrable S volume (-1 / 2) (1 / 2))
    (hlog : IntervalIntegrable (fun ν ↦ log (S ν)) volume (-1 / 2) (1 / 2)) :
    HasDiffEntropyRate (fun n ↦ gaussianDensity (spectralToeplitz S n)⁻¹)
      (1 / 2 * log (2 * π * exp 1) + 1 / 2 * ∫ ν in (-1 / 2 : ℝ)..(1 / 2), log (S ν)) := by
  sorry

/-- The entropy power of the entropy `(1/2) log 2πe + (1/2) ∫ log S` per sample is the geometric
mean `exp ∫_{-1/2}^{1/2} log S` of the spectral density. -/
theorem entropyPowerOf_spectral (S : ℝ → ℝ) :
    entropyPowerOf (1 / 2 * log (2 * π * exp 1) + 1 / 2 * ∫ ν in (-1 / 2 : ℝ)..(1 / 2),
      log (S ν)) = exp (∫ ν in (-1 / 2 : ℝ)..(1 / 2), log (S ν)) := by
  set I := ∫ ν in (-1 / 2 : ℝ)..(1 / 2), log (S ν)
  unfold entropyPowerOf
  rw [show 2 * (1 / 2 * log (2 * π * exp 1) + 1 / 2 * I) = log (2 * π * exp 1) + I by ring,
    exp_add, exp_log (by positivity)]
  field_simp

end Spectral

end InformationTheory
