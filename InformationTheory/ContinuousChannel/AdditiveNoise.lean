module

public import InformationTheory.ContinuousChannel.Basic
public import InformationTheory.Differential.Cramer
public import InformationTheory.Ensembles.Samples
public import InformationTheory.Ensembles.Szego
public import InformationTheory.EntropyPower.Basic
public import InformationTheory.EntropyPower.SecondMoment
public import InformationTheory.EntropyPower.GaussianMixture
public import InformationTheory.MutualInfo.IndependentInputs
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Composition.Lemmas
public import Mathlib.Analysis.Subadditive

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

Raising the power of the transmitter from `P₁` to `P₂` raises `N₁ exp (C / W)` by at least
`P₂ - P₁`: white Gaussian noise of power `P₂ - P₁` added to any signal raises the entropy power of
the received signal by at least `P₂ - P₁` (the entropy power inequality). A white Gaussian input of
power `P` gives `P exp (2j) ≤ N₁ exp (C / W)`, with `j` the information per sample between the noise
and the noise plus independent white Gaussian noise of power `P`. A known offset of the noise does
not change the capacity.

Signals that approach the capacity of white Gaussian noise make the received signal approximate
white noise: if the rate per sample of input laws of power `P` tends to `(1/2) log ((P + N) / N)`,
the divergence per sample of the received law from white Gaussian noise of power `P + N` tends to
`0` (Shamai and Verdú 1997, for codes). The received signal is exactly white Gaussian only if the
noise is Gaussian: if the sum of two independent random vectors is Gaussian, each of them is
Gaussian (Cramér 1936).

For a stationary Gaussian noise sequence with an even spectral density `S` on `[-1/2, 1/2]`
(covariances `E Z₀ Zₖ = ∫ S(ν) cos 2πkν dν`), positive almost everywhere with `log S` integrable,
the entropy per sample is `(1/2) log 2πe + (1/2) ∫ log S` (Szegő's limit theorem for Toeplitz
determinants, Szegő 1920, Kolmogorov 1941), so that its entropy power is the geometric mean
`exp ∫ log S` of the spectral density. The covariances see only the even part of `S`, and `∫ log S`
sees all of it: the spectral density of a real noise is even. Positivity almost everywhere is part of the hypothesis: the logarithm of `0` is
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
* `InformationTheory.exists_eq_gaussianReal_of_conv_eq_gaussianReal`,
  `InformationTheory.isGaussian_of_isGaussian_conv`, `InformationTheory.isGaussian_whiteNoise`:
  Cramér's theorem.
* `InformationTheory.channelCapacity_additiveNoiseKernel_powerConstraint_mem_Icc`,
  `InformationTheory.exists_hasCapacityPerTime_additiveNoise`,
  `InformationTheory.HasCapacityPerTime.mem_Icc_of_additiveNoise`: arbitrary noise.
* `InformationTheory.channelCapacity_additiveNoiseKernel_add_le`,
  `InformationTheory.channelCapacity_add_le_of_isStationarySequence`: the capacities of blocks are
  superadditive.
* `InformationTheory.HasCapacityPerTime.entropyPowerOf_mul_exp_add_le_of_additiveNoise`,
  `InformationTheory.HasCapacityPerTime.mul_exp_liminf_le_of_additiveNoise`: the growth of the
  capacity with the power.
* `InformationTheory.channelCapacity_additiveNoiseKernel_map_add`: a known offset of the noise.
* `InformationTheory.posDef_spectralToeplitz`,
  `InformationTheory.hasDiffEntropyRate_gaussianDensity_spectralToeplitz`: Gaussian noise with a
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

private theorem additive_core (μ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] {q : (Fin n → ℝ) → ℝ} (hqm : Measurable q) (hq : IsProbDensity q)
    (hqint : Integrable fun x ↦ negMulLog (q x))
    (hrint : Integrable fun y ↦ negMulLog (∫ x, q (y - x) ∂μ)) :
    mutualInfoMeasure
        (μ ⊗ₘ additiveNoiseKernel (volume.withDensity fun x ↦ ENNReal.ofReal (q x))) =
      ENNReal.ofReal (diffEntropy (fun y ↦ ∫ x, q (y - x) ∂μ) - diffEntropy q) ∧
      diffEntropy q ≤ diffEntropy (fun y ↦ ∫ x, q (y - x) ∂μ) := by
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
  have hA : ∫ z, q (z.2 - z.1) * log (q (z.2 - z.1)) ∂(μ.prod volume) = -diffEntropy q := by
    rw [integral_prod _ h1]
    simp_rw [integral_sub_right_eq_self (fun y ↦ q y * log (q y))]
    rw [integral_const, probReal_univ, one_smul]
    simp only [diffEntropy, negMulLog, neg_mul, integral_neg, neg_neg]
  have hB : ∫ z, q (z.2 - z.1) * log (r z.2) ∂(μ.prod volume) = -diffEntropy r := by
    rw [integral_prod_symm _ h2]
    simp_rw [integral_mul_const]
    simp only [diffEntropy, negMulLog, neg_mul, integral_neg, neg_neg]
    rfl
  refine ⟨?_, ?_⟩
  · rw [mutualInfoMeasure, hprod, hP,
      klDiv_withDensity_ofReal hpd hgd h₀ ((h1.sub h2).congr heq.symm),
      integral_congr_ae heq, integral_sub h1 h2, hA, hB]
    congr 1
    ring
  · have h1' : Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ negMulLog (q (z.2 - z.1)))
        (μ.prod volume) := h1.neg.congr (Filter.Eventually.of_forall fun z ↦ by
          simp [negMulLog])
    have hG := diffEntropy_le_neg_integral_mul_log hpd hgd h₀ h1' h2
    have hH : diffEntropy (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ q (z.2 - z.1)) (μ.prod volume) =
        diffEntropy q := by
      simp only [diffEntropy, negMulLog, neg_mul, integral_neg]
      rw [hA]
      simp only [diffEntropy, negMulLog, neg_mul, integral_neg, neg_neg]
    rw [hB, neg_neg, hH] at hG
    exact hG

/-- Theorem 16 for a measurable noise density. -/
theorem mutualInfoMeasure_compProd_additiveNoiseKernel_of_measurable (μ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] {q : (Fin n → ℝ) → ℝ} (hqm : Measurable q) (hq : IsProbDensity q)
    (hqint : Integrable fun x ↦ negMulLog (q x))
    (hrint : Integrable fun y ↦ negMulLog (∫ x, q (y - x) ∂μ)) :
    mutualInfoMeasure
        (μ ⊗ₘ additiveNoiseKernel (volume.withDensity fun x ↦ ENNReal.ofReal (q x))) =
      ENNReal.ofReal (diffEntropy (fun y ↦ ∫ x, q (y - x) ∂μ) - diffEntropy q) :=
  (additive_core μ hqm hq hqint hrint).1

/-- Adding a signal independent of the noise does not decrease the entropy: for a measurable noise
density `q`, `H(n) ≤ H(y)`. -/
theorem diffEntropy_le_diffEntropy_integral_sub_of_measurable (μ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] {q : (Fin n → ℝ) → ℝ} (hqm : Measurable q) (hq : IsProbDensity q)
    (hqint : Integrable fun x ↦ negMulLog (q x))
    (hrint : Integrable fun y ↦ negMulLog (∫ x, q (y - x) ∂μ)) :
    diffEntropy q ≤ diffEntropy (fun y ↦ ∫ x, q (y - x) ∂μ) :=
  (additive_core μ hqm hq hqint hrint).2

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

/-- Adding a signal independent of the noise does not decrease the entropy: `H(n) ≤ H(y)`, for a
noise of density `q` and a received signal of density `y ↦ ∫ q(y - x) dμ(x)`, both of finite
entropy. -/
theorem diffEntropy_le_diffEntropy_integral_sub (μ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] {q : (Fin n → ℝ) → ℝ} (hq : IsProbDensity q)
    (hqint : Integrable fun x ↦ negMulLog (q x))
    (hrint : Integrable fun y ↦ negMulLog (∫ x, q (y - x) ∂μ)) :
    diffEntropy q ≤ diffEntropy (fun y ↦ ∫ x, q (y - x) ∂μ) := by
  obtain ⟨q₀, hq₀m, hq₀, hqq₀⟩ := hq.exists_measurable
  have hr := ae_integral_sub_congr μ hqq₀
  have hneg : (fun x ↦ negMulLog (q x)) =ᵐ[volume] fun x ↦ negMulLog (q₀ x) :=
    hqq₀.mono fun x hx ↦ by simp only [hx]
  have hnegr : (fun y ↦ negMulLog (∫ x, q (y - x) ∂μ)) =ᵐ[volume]
      fun y ↦ negMulLog (∫ x, q₀ (y - x) ∂μ) := hr.mono fun y hy ↦ by simp only [hy]
  have h := diffEntropy_le_diffEntropy_integral_sub_of_measurable μ hq₀m hq₀ (hqint.congr hneg)
    (hrint.congr hnegr)
  simp only [diffEntropy] at h ⊢
  rwa [integral_congr_ae hneg, integral_congr_ae hnegr]

/-- Theorem 16 in real numbers: the rate of transmission is `H(y) - H(n)`, a nonnegative number. -/
theorem toReal_mutualInfoMeasure_compProd_additiveNoiseKernel (μ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] {q : (Fin n → ℝ) → ℝ} (hq : IsProbDensity q)
    (hqint : Integrable fun x ↦ negMulLog (q x))
    (hrint : Integrable fun y ↦ negMulLog (∫ x, q (y - x) ∂μ)) :
    (mutualInfoMeasure
        (μ ⊗ₘ additiveNoiseKernel (volume.withDensity fun x ↦ ENNReal.ofReal (q x)))).toReal =
      diffEntropy (fun y ↦ ∫ x, q (y - x) ∂μ) - diffEntropy q := by
  rw [mutualInfoMeasure_compProd_additiveNoiseKernel μ hq hqint hrint, ENNReal.toReal_ofReal
    (sub_nonneg.2 (diffEntropy_le_diffEntropy_integral_sub μ hq hqint hrint))]


private theorem condDiffEntropy_additive_of_measurable {p q : (Fin n → ℝ) → ℝ}
    (hpm : Measurable p) (hqm : Measurable q) (hp : IsProbDensity p)
    (hq : IsProbDensity q) (hpint : Integrable fun x ↦ negMulLog (p x))
    (hqint : Integrable fun x ↦ negMulLog (q x))
    (hrint : Integrable fun y ↦ negMulLog (convDensity p q y)) :
    condDiffEntropy (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ p z.2 * q (z.1 - z.2)) volume volume =
      diffEntropy p + diffEntropy q - diffEntropy (convDensity p q) := by
  set f : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun z ↦ p z.2 * q (z.1 - z.2)
  set r := convDensity p q
  have hfm : Measurable f := (hpm.comp measurable_snd).mul (hqm.comp (measurable_fst.sub measurable_snd))
  have hrm : Measurable r := hfm.stronglyMeasurable.integral_prod_right'.measurable
  have hr0 : ∀ y, 0 ≤ r y := fun y ↦ integral_nonneg fun x ↦ mul_nonneg (hp.1 _) (hq.1 _)
  have hdf : densityFst f volume = r := rfl
  -- integrability of `f` and of its sections
  have hf : Integrable f (volume.prod volume) := by
    refine (integrable_prod_iff' hfm.aestronglyMeasurable).2
      ⟨Eventually.of_forall fun x ↦ ?_, ?_⟩
    · show Integrable (fun y ↦ p x * q (y - x)) volume
      exact (hq.2.1.comp_sub_right x).const_mul (p x)
    have e : (fun x ↦ ∫ y, ‖f (y, x)‖) = p := by
      funext x
      have e1 : (fun y ↦ ‖f (y, x)‖) = fun y ↦ p x * q (y - x) := by
        funext y
        simp only [f, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hp.1 _), abs_of_nonneg (hq.1 _)]
      have e2 : ∫ y, q (y - x) = 1 := (integral_sub_right_eq_self (fun y ↦ q y) x).trans hq.2.2
      rw [e1, integral_const_mul, e2, mul_one]
    rw [e]; exact hp.2.1
  have hsec := hf.prod_right_ae
  have h1 : Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ f z * log (p z.2))
      (volume.prod volume) := by
    have hm : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ f z * log (p z.2) :=
      hfm.mul (measurable_log.comp (hpm.comp measurable_snd))
    refine (integrable_prod_iff' hm.aestronglyMeasurable).2
      ⟨Eventually.of_forall fun x ↦ ?_, ?_⟩
    · have := ((hq.2.1.comp_sub_right x).const_mul (p x * log (p x)))
      exact this.congr (Eventually.of_forall fun y ↦ by simp only [f]; ring)
    · have : (fun x ↦ ∫ y, ‖f (y, x) * log (p (y, x).2)‖) = fun x ↦ ‖negMulLog (p x)‖ := by
        funext x
        simp only [f, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hp.1 _),
          abs_of_nonneg (hq.1 _)]
        rw [show (fun y ↦ p x * q (y - x) * |log (p x)|) = fun y ↦ (p x * |log (p x)|) *
          q (y - x) by funext y; ring, integral_const_mul,
          integral_sub_right_eq_self (fun y ↦ q y), hq.2.2, mul_one, negMulLog, neg_mul, abs_neg,
          abs_mul, abs_of_nonneg (hp.1 _)]
      rw [this]; exact hpint.norm
  have h2 : Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ f z * log (q (z.1 - z.2)))
      (volume.prod volume) := by
    have hm : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ f z * log (q (z.1 - z.2)) :=
      hfm.mul (measurable_log.comp (hqm.comp (measurable_fst.sub measurable_snd)))
    refine (integrable_prod_iff' hm.aestronglyMeasurable).2
      ⟨Eventually.of_forall fun x ↦ ?_, ?_⟩
    · have := (hqint.neg.comp_sub_right x).const_mul (p x)
      exact this.congr (Eventually.of_forall fun y ↦ by
        simp only [f, negMulLog, Pi.neg_apply, neg_mul, neg_neg]; ring)
    · have : (fun x ↦ ∫ y, ‖f (y, x) * log (q ((y, x).1 - (y, x).2))‖) =
          fun x ↦ p x * ∫ y, ‖negMulLog (q y)‖ := by
        funext x
        rw [← integral_sub_right_eq_self (fun y ↦ ‖negMulLog (q y)‖) x, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        simp only [f, negMulLog, norm_mul, norm_neg, Real.norm_eq_abs, abs_of_nonneg (hp.1 _),
          abs_of_nonneg (hq.1 _)]
        ring
      rw [this]; exact hp.2.1.mul_const _
  have h3 : Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ f z * log (r z.1))
      (volume.prod volume) := by
    have hm : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ f z * log (r z.1) :=
      hfm.mul (measurable_log.comp (hrm.comp measurable_fst))
    refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [hsec] with y hy
      exact hy.mul_const _
    · refine hrint.norm.congr (Eventually.of_forall fun y ↦ ?_)
      show ‖negMulLog (r y)‖ = ∫ x, ‖p x * q (y - x) * log (r y)‖
      have e : (fun x ↦ ‖p x * q (y - x) * log (r y)‖) = fun x ↦ p x * q (y - x) * |log (r y)| := by
        funext x
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (hp.1 _) (hq.1 _))]
      rw [e, integral_mul_const]
      show ‖negMulLog (r y)‖ = r y * |log (r y)|
      rw [negMulLog, Real.norm_eq_abs, neg_mul, abs_neg, abs_mul, abs_of_nonneg (hr0 y)]
  -- `r(y) = 0` forces `f(y, x) = 0` for almost every `x`
  have h₀ : ∀ᵐ z ∂(volume.prod volume), r z.1 = 0 → f z = 0 := by
    have hset : MeasurableSet {z : (Fin n → ℝ) × (Fin n → ℝ) | r z.1 = 0 → f z = 0} := by
      have e1 := measurableSet_eq_fun (hrm.comp measurable_fst)
        (measurable_const : Measurable fun _ : (Fin n → ℝ) × (Fin n → ℝ) ↦ (0 : ℝ))
      have e2 := measurableSet_eq_fun hfm
        (measurable_const : Measurable fun _ : (Fin n → ℝ) × (Fin n → ℝ) ↦ (0 : ℝ))
      convert e1.compl.union e2 using 1
      ext z
      simp [imp_iff_not_or]
    rw [Measure.ae_prod_iff_ae_ae hset]
    filter_upwards [hsec] with y hy
    by_cases hry : r y = 0
    · have := (integral_eq_zero_iff_of_nonneg (fun x ↦ mul_nonneg (hp.1 _) (hq.1 _)) hy).1 hry
      filter_upwards [this] with x hx _
      exact hx
    · exact Eventually.of_forall fun x h ↦ absurd h hry
  have heq : (fun z ↦ f z * log (f z / densityFst f volume z.1)) =ᵐ[volume.prod volume]
      fun z ↦ f z * log (p z.2) + f z * log (q (z.1 - z.2)) - f z * log (r z.1) := by
    filter_upwards [h₀] with z hz
    rw [hdf]
    by_cases hfz : f z = 0
    · simp [hfz]
    · have hrz : r z.1 ≠ 0 := fun h ↦ hfz (hz h)
      have hpz : p z.2 ≠ 0 := fun h ↦ hfz (by simp [f, h])
      have hqz : q (z.1 - z.2) ≠ 0 := fun h ↦ hfz (by simp [f, h])
      simp only [f] at hfz ⊢
      rw [log_div (mul_ne_zero hpz hqz) hrz, log_mul hpz hqz]
      ring
  have hA : ∫ z, f z * log (p z.2) ∂(volume.prod volume) = -diffEntropy p := by
    rw [integral_prod_symm _ h1]
    have : ∀ x, ∫ y, f (y, x) * log (p (y, x).2) = p x * log (p x) := fun x ↦ by
      simp only [f]
      rw [show (fun y ↦ p x * q (y - x) * log (p x)) = fun y ↦ (p x * log (p x)) * q (y - x) by
        funext y; ring, integral_const_mul, integral_sub_right_eq_self (fun y ↦ q y), hq.2.2,
        mul_one]
    simp_rw [this]
    simp only [diffEntropy, negMulLog, neg_mul, integral_neg, neg_neg]
  have hB : ∫ z, f z * log (q (z.1 - z.2)) ∂(volume.prod volume) = -diffEntropy q := by
    rw [integral_prod_symm _ h2]
    have : ∀ x, ∫ y, f (y, x) * log (q ((y, x).1 - (y, x).2)) = p x * (-diffEntropy q) := fun x ↦ by
      simp only [f, diffEntropy, negMulLog, neg_mul, integral_neg, neg_neg]
      rw [← integral_sub_right_eq_self (fun y ↦ q y * log (q y)) x, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
    simp_rw [this]
    rw [integral_mul_const, hp.2.2, one_mul]
  have hC : ∫ z, f z * log (r z.1) ∂(volume.prod volume) = -diffEntropy r := by
    rw [integral_prod _ h3]
    simp_rw [integral_mul_const]
    simp only [diffEntropy, negMulLog, neg_mul, integral_neg, neg_neg]
    rfl
  have h12 : Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦
      f z * log (p z.2) + f z * log (q (z.1 - z.2))) (volume.prod volume) := h1.add h2
  rw [condDiffEntropy, integral_congr_ae heq, integral_sub h12 h3, integral_add h1 h2,
    hA, hB, hC]
  ring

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
  obtain ⟨p₀, hp₀m, hp₀, hpp₀⟩ := hp.exists_measurable
  obtain ⟨q₀, hq₀m, hq₀, hqq₀⟩ := hq.exists_measurable
  have hconv : convDensity p q = convDensity p₀ q₀ := by
    funext y
    have h1 := (Measure.measurePreserving_sub_left volume y).quasiMeasurePreserving.ae_eq_comp hqq₀
    refine integral_congr_ae ?_
    filter_upwards [hpp₀, h1] with x hx hx'
    simp only [Function.comp_apply] at hx'
    rw [hx, hx']
  have hH : ∀ {g g₀ : (Fin n → ℝ) → ℝ}, g =ᵐ[volume] g₀ → diffEntropy g = diffEntropy g₀ :=
    fun h ↦ integral_congr_ae (h.mono fun x hx ↦ by simp only [hx])
  have hf : (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ p z.2 * q (z.1 - z.2)) =ᵐ[volume.prod volume]
      fun z ↦ p₀ z.2 * q₀ (z.1 - z.2) := by
    have h1 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Fin n → ℝ)))
      (ν := (volume : Measure (Fin n → ℝ)))).ae_eq_comp hpp₀
    have h2 := (quasiMeasurePreserving_sub_of_right_invariant
      (volume : Measure (Fin n → ℝ)) (volume : Measure (Fin n → ℝ))).ae_eq_comp hqq₀
    filter_upwards [h1, h2] with z hz hz'
    simp only [Function.comp_apply] at hz hz'
    rw [hz, hz']
  have hcond : condDiffEntropy (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ p z.2 * q (z.1 - z.2))
      volume volume =
      condDiffEntropy (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ p₀ z.2 * q₀ (z.1 - z.2)) volume
        volume := by
    have hd : densityFst (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ p z.2 * q (z.1 - z.2)) volume =
        densityFst (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ p₀ z.2 * q₀ (z.1 - z.2)) volume :=
      hconv
    rw [condDiffEntropy, condDiffEntropy, hd]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hf] with z hz
    rw [hz]
  have hneg : (fun x ↦ negMulLog (p x)) =ᵐ[volume] fun x ↦ negMulLog (p₀ x) :=
    hpp₀.mono fun x hx ↦ by simp only [hx]
  have hnegq : (fun x ↦ negMulLog (q x)) =ᵐ[volume] fun x ↦ negMulLog (q₀ x) :=
    hqq₀.mono fun x hx ↦ by simp only [hx]
  have h := condDiffEntropy_additive_of_measurable hp₀m hq₀m hp₀ hq₀ (hpint.congr hneg)
    (hqint.congr hnegq) (by rw [← hconv]; exact hrint)
  rw [hcond, h, hconv, hH hpp₀, hH hqq₀]
  ring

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

/-- A known offset of the noise costs nothing: translating the noise by `c` does not change the
rate of transmission. -/
theorem mutualInfoMeasure_compProd_additiveNoiseKernel_map_add (μ ν : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (c : Fin n → ℝ) :
    mutualInfoMeasure (μ ⊗ₘ additiveNoiseKernel (ν.map (· + c))) =
      mutualInfoMeasure (μ ⊗ₘ additiveNoiseKernel ν) := by
  have : IsProbabilityMeasure (ν.map (· + c)) := inferInstance
  have hκ : additiveNoiseKernel (ν.map (· + c)) = (additiveNoiseKernel ν).map (· + c) := by
    ext x : 1
    rw [Kernel.map_apply _ (measurable_add_const c), additiveNoiseKernel_apply,
      additiveNoiseKernel_apply, Measure.map_map (measurable_const_add x) (measurable_add_const c),
      Measure.map_map (measurable_add_const c) (measurable_const_add x)]
    congr 1
    funext z
    simp [Function.comp, add_assoc]
  rw [hκ, Measure.compProd_map (measurable_add_const c)]
  exact mutualInfoMeasure_map_prodMap_measurableEquiv (MeasurableEquiv.refl _)
    (MeasurableEquiv.addRight c) _

/-- Translating the noise by a known `c` does not change the capacity. -/
theorem channelCapacity_additiveNoiseKernel_map_add (ν : Measure (Fin n → ℝ))
    [IsProbabilityMeasure ν] (c : Fin n → ℝ) {S : Set (Measure (Fin n → ℝ))}
    (hS : ∀ μ ∈ S, IsProbabilityMeasure μ) :
    channelCapacity (additiveNoiseKernel (ν.map (· + c))) S =
      channelCapacity (additiveNoiseKernel ν) S := by
  unfold channelCapacity
  refine iSup_congr fun μ ↦ iSup_congr fun hμ ↦ ?_
  have := hS μ hμ
  exact mutualInfoMeasure_compProd_additiveNoiseKernel_map_add μ ν c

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

/-- For an input law of power at most `P` through white Gaussian noise of power `N`, the divergence
of the received law from white Gaussian noise of power `P + N` and the rate add up to at most
`(n/2) log ((P + N) / N)`. -/
theorem klDiv_add_mutualInfoMeasure_whiteNoise_le {P N : ℝ} (hP : 0 ≤ P) (hN : 0 < N)
    {μ : Measure (Fin n → ℝ)} (hμ : μ ∈ powerConstraint n P) :
    klDiv (additiveNoiseKernel (whiteNoise n N) ∘ₘ μ) (whiteNoise n (P + N)) +
      mutualInfoMeasure (μ ⊗ₘ additiveNoiseKernel (whiteNoise n N)) ≤
        ENNReal.ofReal (n / 2 * log ((P + N) / N)) := by
  have := hμ.1
  have hPN : 0 < P + N := by linarith
  have hq := isProbDensity_whiteNoiseDensity (n := n) hN
  have hqm := measurable_whiteNoiseDensity (n := n) N
  obtain ⟨hqint, hqH⟩ := diffEntropy_whiteNoiseDensity (n := n) hN
  have hq₂ := (secondMoment_whiteNoiseDensity (n := n) hN).1
  have hg := isProbDensity_whiteNoiseDensity (n := n) hPN
  set r : (Fin n → ℝ) → ℝ := fun y ↦ ∫ x, whiteNoiseDensity N (y - x) ∂μ
  set g : (Fin n → ℝ) → ℝ := whiteNoiseDensity (P + N)
  have hr := isProbDensity_integral_sub μ hqm hq
  have hrint := integrable_negMulLog_integral_sub_of_mem μ hμ hq hqint hq₂
  have hr₂ := integrable_sum_sq_mul_integral_sub μ hμ.2.1 hqm hq hq₂
  have hS := integral_sum_sq_mul_integral_sub_whiteNoise_le hN μ hμ
  simp only [Pi.zero_apply, sub_zero] at hS
  -- `log g`
  have hlogg : ∀ y, log (g y) = -(n * (1 / 2 * log (2 * π * (P + N))) +
      (∑ i, y i ^ 2) / (2 * (P + N))) := fun y ↦ by
    have h := neg_log_prod_gaussianPDFReal Finset.univ hPN y
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_div] at h
    simp only [g, whiteNoiseDensity]
    linarith
  have hgpos : ∀ y, 0 < g y := whiteNoiseDensity_pos hPN
  have hrlogg : Integrable fun y ↦ r y * log (g y) := by
    simp_rw [hlogg]
    have : (fun y ↦ r y * -(n * (1 / 2 * log (2 * π * (P + N))) +
        (∑ i, y i ^ 2) / (2 * (P + N)))) = fun y ↦ -((n * (1 / 2 * log (2 * π * (P + N)))) * r y +
          (2 * (P + N))⁻¹ * ((∑ i, y i ^ 2) * r y)) := by
      funext y; ring
    rw [this]
    exact ((hr.2.1.const_mul _).add (hr₂.const_mul _)).neg
  have hsplit : (fun y ↦ r y * log (r y / g y)) = fun y ↦ -negMulLog (r y) - r y * log (g y) := by
    funext y
    by_cases h0 : r y = 0
    · simp [h0]
    · rw [log_div h0 (hgpos y).ne', negMulLog]
      ring
  have hint : Integrable fun y ↦ r y * log (r y / g y) := by
    rw [hsplit]; exact hrint.neg.sub hrlogg
  have hKL : klDiv (additiveNoiseKernel (whiteNoise n N) ∘ₘ μ) (whiteNoise n (P + N)) =
      ENNReal.ofReal (∫ y, r y * log (r y / g y)) := by
    rw [whiteNoise_eq_withDensity_whiteNoiseDensity hN, additiveNoiseKernel_comp_withDensity μ hqm hq,
      whiteNoise_eq_withDensity_whiteNoiseDensity hPN]
    exact klDiv_withDensity_ofReal hr hg (Eventually.of_forall fun y h ↦ absurd h (hgpos y).ne')
      hint
  have hI : mutualInfoMeasure (μ ⊗ₘ additiveNoiseKernel (whiteNoise n N)) =
      ENNReal.ofReal (diffEntropy r - diffEntropy (whiteNoiseDensity (n := n) N)) := by
    rw [whiteNoise_eq_withDensity_whiteNoiseDensity hN]
    exact mutualInfoMeasure_compProd_additiveNoiseKernel μ hq hqint hrint
  have hb := diffEntropy_le_diffEntropy_integral_sub μ hq hqint hrint
  have hGibbs := diffEntropy_le_neg_integral_mul_log hr hg
    (Eventually.of_forall fun y h ↦ absurd h (hgpos y).ne') hrint hrlogg
  have ha : ∫ y, r y * log (r y / g y) = -diffEntropy r - ∫ y, r y * log (g y) := by
    rw [hsplit]
    have h1 : Integrable (fun y ↦ -negMulLog (r y)) := hrint.neg
    rw [integral_sub h1 hrlogg, integral_neg]
    rfl
  have hlg : ∫ y, r y * log (g y) = -(n * (1 / 2 * log (2 * π * (P + N))) +
      (2 * (P + N))⁻¹ * ∫ y, (∑ i, y i ^ 2) * r y) := by
    simp_rw [hlogg]
    have : (fun y ↦ r y * -(n * (1 / 2 * log (2 * π * (P + N))) +
        (∑ i, y i ^ 2) / (2 * (P + N)))) = fun y ↦ -((n * (1 / 2 * log (2 * π * (P + N)))) * r y +
          (2 * (P + N))⁻¹ * ((∑ i, y i ^ 2) * r y)) := by
      funext y; ring
    rw [this, integral_neg, integral_add (hr.2.1.const_mul _) (hr₂.const_mul _),
      integral_const_mul, integral_const_mul, hr.2.2, mul_one]
  rw [hKL, hI, ← ENNReal.ofReal_add (by linarith) (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [ha, hlg, hqH]
  have hS' : (2 * (P + N))⁻¹ * ∫ y, (∑ i, y i ^ 2) * r y ≤ n / 2 := by
    calc (2 * (P + N))⁻¹ * ∫ y, (∑ i, y i ^ 2) * r y ≤ (2 * (P + N))⁻¹ * (n * (P + N)) :=
          mul_le_mul_of_nonneg_left hS (by positivity)
      _ = n / 2 := by field_simp
  have hlog : log ((P + N) / N) = log (2 * π * (P + N)) - log (2 * π * N) := by
    rw [← log_div (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [hlog]
  linarith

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
  set c := ENNReal.ofReal (1 / 2 * log ((P + N) / N))
  have hle : ∀ n : ℕ, 1 ≤ n →
      klDiv (additiveNoiseKernel (whiteNoise n N) ∘ₘ μ n) (whiteNoise n (P + N)) / n ≤
        c - mutualInfoMeasure (μ n ⊗ₘ additiveNoiseKernel (whiteNoise n N)) / n := fun n hn ↦ by
    have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hn)
    have h := klDiv_add_mutualInfoMeasure_whiteNoise_le hP hN (hμ n)
    have hI : mutualInfoMeasure (μ n ⊗ₘ additiveNoiseKernel (whiteNoise n N)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans h)
    have h1 := ENNReal.le_sub_of_add_le_right hI h
    have h2 : ENNReal.ofReal (n / 2 * log ((P + N) / N)) = c * n := by
      rw [show (n : ℝ) / 2 * log ((P + N) / N) = (1 / 2 * log ((P + N) / N)) * n by ring,
        ENNReal.ofReal_mul' (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [h2] at h1
    calc _ ≤ (c * n - mutualInfoMeasure (μ n ⊗ₘ additiveNoiseKernel (whiteNoise n N))) / n :=
          ENNReal.div_le_div_right h1 _
      _ = _ := by
        rw [ENNReal.sub_div (fun _ _ ↦ hn0), ENNReal.mul_div_cancel_right hn0
          (ENNReal.natCast_ne_top _)]
  have hlim : Tendsto (fun n : ℕ ↦
      c - mutualInfoMeasure (μ n ⊗ₘ additiveNoiseKernel (whiteNoise n N)) / n) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := c)) hrate (Or.inl ENNReal.ofReal_ne_top)
    rwa [tsub_self] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le) ((eventually_ge_atTop 1).mono hle)

/-- White Gaussian noise is a Gaussian measure. -/
theorem isGaussian_whiteNoise (n : ℕ) (N : ℝ) : IsGaussian (whiteNoise n N) := by
  set v := N.toNNReal
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ) :=
    (√(v : ℝ)) • (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
  have h : whiteNoise n N = (stdGaussian (EuclideanSpace ℝ (Fin n))).map L := by
    rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    have hf : (L ∘ WithLp.toLp 2) = fun x i ↦ √(v : ℝ) * x i := by
      funext x i
      simp [L]
    rw [hf, Measure.pi_map_pi (μ := fun _ : Fin n ↦ gaussianReal 0 1)
      (f := fun _ x ↦ √(v : ℝ) * x) (fun _ ↦ (measurable_const_mul _).aemeasurable)]
    have hg : (gaussianReal 0 1).map (fun x ↦ √(v : ℝ) * x) = gaussianReal 0 v := by
      rw [gaussianReal_map_const_mul, mul_zero]
      congr 1
      ext
      simp
    rw [hg]
    rfl
  rw [h]
  infer_instance

/-- **Cramér's theorem** (Cramér 1936), for random vectors: if the sum of two independent random
vectors is Gaussian, each of them is Gaussian. Proof: by Cramér's theorem on the real line applied
to every linear form. -/
theorem isGaussian_of_isGaussian_conv (μ ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : IsGaussian (μ ∗ ν)) : IsGaussian ν := by
  refine isGaussian_of_map_eq_gaussianReal fun L ↦ ?_
  have hL := h.map_eq_gaussianReal L
  rw [Measure.map_conv_continuousLinearMap] at hL
  exact exists_eq_gaussianReal_of_conv_eq_gaussianReal _ _ hL

end White

section Arbitrary

/-- The entropy of a density on `ℝⁿ` (`n ≥ 1`) in terms of its entropy power:
`H(p) = (n/2) log (2πe N̄)`. -/
theorem diffEntropy_eq_log_entropyPower (hn : 0 < n) (p : (Fin n → ℝ) → ℝ) :
    diffEntropy p = n / 2 * log (2 * π * exp 1 * entropyPower p) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [entropyPower, entropyPowerOf, mul_div_cancel₀ _ (by positivity), log_exp]
  field_simp

/-- The entropy power of white Gaussian noise of power `N` is `N`. -/
theorem entropyPower_whiteNoiseDensity (hn : 0 < n) {N : ℝ} (hN : 0 < N) :
    entropyPower (whiteNoiseDensity (n := n) N) = N := by
  rw [entropyPower_eq_mul_exp hn hN, sub_self, mul_zero, exp_zero, mul_one]

/-- The law of density `q` has an integrable second moment when `q` has one, and the coordinate
means of `q`. -/
private theorem moments_withDensity {q : (Fin n → ℝ) → ℝ} (hq : IsProbDensity q)
    (hq₂ : Integrable fun x ↦ (∑ i, x i ^ 2) * q x) :
    Integrable (fun x ↦ ∑ i, x i ^ 2) (volume.withDensity fun x ↦ ENNReal.ofReal (q x)) ∧
      ∀ i, ∫ z, z i ∂(volume.withDensity fun x ↦ ENNReal.ofReal (q x)) = ∫ z, z i * q z := by
  have hm := hq.2.1.1.aemeasurable
  refine ⟨(integrable_withDensity_ofReal_iff hm hq.1).2 (hq₂.congr
    (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)), fun i ↦ ?_⟩
  rw [integral_withDensity_ofReal hm hq.1]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)

/-- The second moment about the mean is at most the second moment. -/
theorem integral_sum_sub_mean_sq_le (ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure ν]
    (hν₂ : Integrable (fun x ↦ ∑ i, x i ^ 2) ν) :
    ∫ z, ∑ i, (z i - ∫ w, w i ∂ν) ^ 2 ∂ν ≤ ∫ z, ∑ i, z i ^ 2 ∂ν := by
  have hsq : ∀ i, Integrable (fun x : Fin n → ℝ ↦ x i ^ 2) ν := fun i ↦ by
    refine Integrable.mono' hν₂ ((measurable_pi_apply i).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact Finset.single_le_sum (f := fun i ↦ x i ^ 2) (fun j _ ↦ sq_nonneg _)
      (Finset.mem_univ i)
  have h1 : ∀ i, Integrable (fun x : Fin n → ℝ ↦ x i) ν := fun i ↦ by
    refine Integrable.mono' ((hsq i).add (integrable_const 1))
      (measurable_pi_apply i).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    simp only [Pi.add_apply]
    nlinarith [abs_nonneg (x i), sq_abs (x i), sq_nonneg (|x i| - 1)]
  set b : Fin n → ℝ := fun i ↦ ∫ w, w i ∂ν
  have hexp : (fun z : Fin n → ℝ ↦ ∑ i, (z i - b i) ^ 2) =
      fun z ↦ ∑ i, z i ^ 2 - ∑ i, (2 * b i * z i - b i ^ 2) := by
    funext z
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hi2 : Integrable (fun z : Fin n → ℝ ↦ ∑ i, (2 * b i * z i - b i ^ 2)) ν :=
    integrable_finsetSum _ fun i _ ↦ ((h1 i).const_mul _).sub (integrable_const _)
  have hsum : ∫ z, ∑ i, (2 * b i * z i - b i ^ 2) ∂ν = ∑ i, b i ^ 2 := by
    have hfi : ∀ i ∈ Finset.univ,
        Integrable (fun z : Fin n → ℝ ↦ 2 * b i * z i - b i ^ 2) ν :=
      fun i _ ↦ ((h1 i).const_mul _).sub (integrable_const _)
    rw [integral_finsetSum _ hfi]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_sub ((h1 i).const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul]
    simp only [b]
    ring
  rw [hexp, integral_sub hν₂ hi2, hsum]
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (b i)]

/-- For a measurable noise density `q` of finite entropy and finite power, an input law of power
at most `P` gives at most `(n/2) log ((P + N) / N̄)`, with `N` the average power and `N̄` the entropy
power of the noise per sample: the received signal has the power at most `P + N` about the mean
of the noise, hence at most the entropy of white Gaussian noise of that power. -/
theorem mutualInfoMeasure_additive_le_of_measurable (hn : 0 < n) {q : (Fin n → ℝ) → ℝ}
    (hqm : Measurable q) (hq : IsProbDensity q) (hqint : Integrable fun x ↦ negMulLog (q x))
    (hq₂ : Integrable fun x ↦ (∑ i, x i ^ 2) * q x) {P : ℝ} (hP : 0 ≤ P)
    (μ : Measure (Fin n → ℝ)) (hμ : μ ∈ powerConstraint n P) :
    mutualInfoMeasure
        (μ ⊗ₘ additiveNoiseKernel (volume.withDensity fun x ↦ ENNReal.ofReal (q x))) ≤
      ENNReal.ofReal (n / 2 * log ((P + averagePower q) / entropyPower q)) := by
  have := hμ.1
  have := hq.isProbabilityMeasure_withDensity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hrint := integrable_negMulLog_integral_sub μ hμ.2.1 hqm hq hqint hq₂
  rw [mutualInfoMeasure_compProd_additiveNoiseKernel μ hq hqint hrint]
  refine ENNReal.ofReal_le_ofReal ?_
  set ν := volume.withDensity fun x ↦ ENNReal.ofReal (q x)
  obtain ⟨hν₂, hνb⟩ := moments_withDensity hq hq₂
  have hEP := entropyPower_le_averagePower hn hq hqint hq₂
  have hEP0 : 0 < entropyPower q := entropyPowerOf_pos _
  set s := P + averagePower q
  have hs : 0 < s := by linarith
  have hr := isProbDensity_integral_sub μ hqm hq
  have hr₂ := integrable_sum_sq_mul_integral_sub μ hμ.2.1 hqm hq hq₂
  set b : Fin n → ℝ := fun i ↦ ∫ w, w i ∂ν
  have hb := diffEntropy_le_of_secondMoment hr hrint hr₂ b hs
  have hlaw : volume.withDensity (fun y ↦ ENNReal.ofReal (∫ x, q (y - x) ∂μ)) = μ ∗ ν := by
    rw [← additiveNoiseKernel_comp_withDensity μ hqm hq, additiveNoiseKernel_comp_eq_conv]
  have hsec : ∫ y, (∑ i, (y i - b i) ^ 2) * ∫ x, q (y - x) ∂μ ≤ n * s := by
    have hcomm : (fun y ↦ (∑ i, (y i - b i) ^ 2) * ∫ x, q (y - x) ∂μ) =
        fun y ↦ (∫ x, q (y - x) ∂μ) * ∑ i, (y i - b i) ^ 2 := by funext y; ring
    rw [hcomm, ← integral_withDensity_ofReal hr.2.1.1.aemeasurable hr.1, hlaw,
      integral_sum_sub_sq_conv μ ν hμ.2.1 hν₂ b (fun i ↦ rfl)]
    have h1 := integral_sum_sub_mean_sq_le ν hν₂
    have h2 : ∫ z, ∑ i, z i ^ 2 ∂ν = n * averagePower q := by
      rw [integral_withDensity_ofReal hq.2.1.1.aemeasurable hq.1, averagePower]
      rw [mul_div_cancel₀ _ hn'.ne']
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
    have h3 := hμ.2.2
    simp only [s]
    nlinarith
  have hbound : diffEntropy (fun y ↦ ∫ x, q (y - x) ∂μ) ≤ n / 2 * log (2 * π * exp 1 * s) := by
    have : (2 * s)⁻¹ * ∫ y, (∑ i, (y i - b i) ^ 2) * ∫ x, q (y - x) ∂μ ≤ n / 2 := by
      calc _ ≤ (2 * s)⁻¹ * (n * s) := mul_le_mul_of_nonneg_left hsec (by positivity)
        _ = n / 2 := by field_simp
    rw [show 2 * π * exp 1 * s = 2 * π * s * exp 1 by ring, log_mul (by positivity)
      (exp_pos 1).ne', log_exp]
    linarith
  rw [diffEntropy_eq_log_entropyPower hn q, log_div hs.ne' hEP0.ne']
  rw [log_mul (by positivity) hs.ne'] at hbound
  rw [log_mul (by positivity) hEP0.ne']
  nlinarith

/-- A white Gaussian input of power `P`
gives through a noise of density `q` with finite entropy and finite power at least
`(n/2) log ((P + N̄) / N̄)`, with `N̄` the entropy power of the noise per sample, by the entropy power
inequality. -/
theorem le_mutualInfoMeasure_whiteNoise_additive (hn : 0 < n)
    {q : (Fin n → ℝ) → ℝ} (hq : IsProbDensity q) (hqint : Integrable fun x ↦ negMulLog (q x))
    (hq₂ : Integrable fun x ↦ (∑ i, x i ^ 2) * q x) {P : ℝ} (hP : 0 < P) :
    ENNReal.ofReal (n / 2 * log ((P + entropyPower q) / entropyPower q)) ≤
      mutualInfoMeasure (whiteNoise n P ⊗ₘ
        additiveNoiseKernel (volume.withDensity fun x ↦ ENNReal.ofReal (q x))) := by
  have hmem := (mutualInfoMeasure_whiteNoise_compProd (n := n) hP.le zero_lt_one).1
  have hp := isProbDensity_whiteNoiseDensity (n := n) hP
  have hpm := measurable_whiteNoiseDensity (n := n) P
  have hpint := (diffEntropy_whiteNoiseDensity (n := n) hP).1
  have hp₂ := (secondMoment_whiteNoiseDensity (n := n) hP).1
  have hrint := integrable_negMulLog_integral_sub_of_mem _ hmem hq hqint hq₂
  rw [mutualInfoMeasure_compProd_additiveNoiseKernel _ hq hqint hrint]
  have hconv : (fun y ↦ ∫ x, q (y - x) ∂(whiteNoise n P)) = convDensity (whiteNoiseDensity P) q := by
    funext y
    rw [whiteNoise_eq_withDensity_whiteNoiseDensity hP,
      integral_withDensity_ofReal hpm.aemeasurable hp.1]
    rfl
  rw [hconv]
  refine ENNReal.ofReal_le_ofReal ?_
  have hEPI := entropyPower_add_entropyPower_le hn hp hq hpint hqint hp₂ hq₂
  rw [entropyPower_whiteNoiseDensity hn hP] at hEPI
  have hEP0 : 0 < entropyPower q := entropyPowerOf_pos _
  have hEPr : 0 < entropyPower (convDensity (whiteNoiseDensity P) q) := entropyPowerOf_pos _
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [diffEntropy_eq_log_entropyPower hn (convDensity _ q), diffEntropy_eq_log_entropyPower hn q,
    ← mul_sub, ← log_div (mul_pos (by positivity) hEPr).ne'
      (mul_pos (by positivity) hEP0).ne']
  refine mul_le_mul_of_nonneg_left (log_le_log (by positivity) ?_) (by positivity)
  rw [show 2 * π * exp 1 * entropyPower (convDensity (whiteNoiseDensity P) q) /
      (2 * π * exp 1 * entropyPower q) =
      entropyPower (convDensity (whiteNoiseDensity P) q) / entropyPower q by
    field_simp]
  exact div_le_div_of_nonneg_right hEPI hEP0.le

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
  obtain ⟨q₀, hq₀m, hq₀, hqq₀⟩ := hq.exists_measurable
  have hw : (volume.withDensity fun x ↦ ENNReal.ofReal (q x)) =
      volume.withDensity fun x ↦ ENNReal.ofReal (q₀ x) :=
    withDensity_congr_ae (hqq₀.mono fun x hx ↦ by simp only [hx])
  have hneg : (fun x ↦ negMulLog (q x)) =ᵐ[volume] fun x ↦ negMulLog (q₀ x) :=
    hqq₀.mono fun x hx ↦ by simp only [hx]
  have hsq : (fun x ↦ (∑ i, x i ^ 2) * q x) =ᵐ[volume] fun x ↦ (∑ i, x i ^ 2) * q₀ x :=
    hqq₀.mono fun x hx ↦ by simp only [hx]
  have hEP : entropyPower q = entropyPower q₀ := by
    simp only [entropyPower, diffEntropy]; rw [integral_congr_ae hneg]
  have hAP : averagePower q = averagePower q₀ := by
    simp only [averagePower]; rw [integral_congr_ae hsq]
  have hqint₀ := hqint.congr hneg
  have hq₂₀ := hq₂.congr hsq
  rw [hw, hEP, hAP]
  refine ⟨?_, iSup₂_le fun μ hμ ↦
    mutualInfoMeasure_additive_le_of_measurable hn hq₀m hq₀ hqint₀ hq₂₀ hP μ hμ⟩
  rcases hP.eq_or_lt with rfl | hP
  · simp
  · exact (le_mutualInfoMeasure_whiteNoise_additive hn hq₀ hqint₀ hq₂₀
      hP).trans (le_biSup (fun ν ↦ mutualInfoMeasure (ν ⊗ₘ _))
        (mutualInfoMeasure_whiteNoise_compProd (n := n) hP.le zero_lt_one).1)

/-- The squared norm is integrable for the convolution of two laws for which it is integrable. -/
theorem integrable_sum_sq_conv (μ ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ₂ : Integrable (fun x ↦ ∑ i, x i ^ 2) μ)
    (hν₂ : Integrable (fun x ↦ ∑ i, x i ^ 2) ν) :
    Integrable (fun x ↦ ∑ i, x i ^ 2) (μ ∗ ν) := by
  have hm : Measurable fun y : Fin n → ℝ ↦ ∑ i, y i ^ 2 := by fun_prop
  rw [Measure.conv, integrable_map_measure hm.aestronglyMeasurable measurable_add.aemeasurable]
  refine Integrable.mono' (((hμ₂.comp_fst ν).add (hν₂.comp_snd μ)).const_mul 2)
    (hm.comp measurable_add).aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
  simp only [Function.comp_apply, Pi.add_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _), Finset.sum_add_distrib.symm,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (p.1 i - p.2 i)]

/-- Adding white Gaussian noise of power `D` to an input law of power at most `P` gives an input
law of power at most `P + D`. -/
theorem conv_whiteNoise_mem_powerConstraint {P D : ℝ} {μ : Measure (Fin n → ℝ)}
    (hμ : μ ∈ powerConstraint n P) (hD : 0 ≤ D) :
    μ ∗ whiteNoise n D ∈ powerConstraint n (P + D) := by
  have := hμ.1
  obtain ⟨hw₂, hwi⟩ := integrable_and_integral_sum_sq_whiteNoise (n := n) hD
  refine ⟨inferInstance, integrable_sum_sq_conv μ _ hμ.2.1 hw₂, ?_⟩
  have h := integral_sum_sub_sq_conv μ (whiteNoise n D) hμ.2.1 hw₂ 0
    (fun i ↦ integral_coord_whiteNoise D i)
  simp only [Pi.zero_apply, sub_zero] at h
  rw [h, hwi, mul_add]
  linarith [hμ.2.2]

/-- Two nonnegative densities of the same law agree almost everywhere. -/
private theorem ae_eq_of_withDensity_ofReal_eq {f g : (Fin n → ℝ) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ x, 0 ≤ g x) (hfm : AEMeasurable f) (hgm : AEMeasurable g)
    (h : volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) =
      volume.withDensity fun x ↦ ENNReal.ofReal (g x)) : f =ᵐ[volume] g := by
  have h2 := (withDensity_eq_iff_of_sigmaFinite hfm.ennreal_ofReal hgm.ennreal_ofReal).1 h
  filter_upwards [h2] with x hx
  exact (ENNReal.ofReal_eq_ofReal_iff (hf x) (hg x)).1 hx

/-- `N̄(q) exp ((2/n) (H(r) - H(q))) = N̄(r)`. -/
theorem entropyPower_mul_exp_sub (q r : (Fin n → ℝ) → ℝ) :
    entropyPower q * exp (2 / n * (diffEntropy r - diffEntropy q)) = entropyPower r := by
  simp only [entropyPower, entropyPowerOf]
  rw [div_mul_eq_mul_div, ← exp_add]
  congr 2
  ring

/-- Adding white Gaussian noise of power `D` to the input raises the entropy power of the received
signal by at least `D` (the entropy power inequality). -/
theorem add_entropyPower_le_conv_whiteNoise (hn : 0 < n) {q : (Fin n → ℝ) → ℝ} (hqm : Measurable q)
    (hq : IsProbDensity q) (hqint : Integrable fun x ↦ negMulLog (q x))
    (hq₂ : Integrable fun x ↦ (∑ i, x i ^ 2) * q x) {P D : ℝ} (hD : 0 < D)
    {μ : Measure (Fin n → ℝ)} (hμ : μ ∈ powerConstraint n P) :
    entropyPower (fun y ↦ ∫ x, q (y - x) ∂μ) + D ≤
      entropyPower (fun y ↦ ∫ x, q (y - x) ∂(μ ∗ whiteNoise n D)) := by
  have := hμ.1
  have := hq.isProbabilityMeasure_withDensity
  set ν := volume.withDensity fun x ↦ ENNReal.ofReal (q x)
  set r : (Fin n → ℝ) → ℝ := fun y ↦ ∫ x, q (y - x) ∂μ
  set r' : (Fin n → ℝ) → ℝ := fun y ↦ ∫ x, q (y - x) ∂(μ ∗ whiteNoise n D)
  have hr := isProbDensity_integral_sub μ hqm hq
  have hrm : Measurable r :=
    (hqm.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  have hrint := integrable_negMulLog_integral_sub μ hμ.2.1 hqm hq hqint hq₂
  have hr₂ := integrable_sum_sq_mul_integral_sub μ hμ.2.1 hqm hq hq₂
  have hp := isProbDensity_whiteNoiseDensity (n := n) hD
  have hpm := measurable_whiteNoiseDensity (n := n) D
  have hpint := (diffEntropy_whiteNoiseDensity (n := n) hD).1
  have hp₂ := (secondMoment_whiteNoiseDensity (n := n) hD).1
  have hEPI := entropyPower_add_entropyPower_le hn hp hr hpint hrint hp₂ hr₂
  rw [entropyPower_whiteNoiseDensity hn hD] at hEPI
  -- the received signal through `μ ∗ white noise` has the density `convDensity (white) r`
  have hr' := isProbDensity_integral_sub (μ ∗ whiteNoise n D) hqm hq
  have hc := isProbDensity_integral_sub (whiteNoise n D) hrm hr
  have hlaw1 : volume.withDensity (fun y ↦ ENNReal.ofReal (r' y)) =
      whiteNoise n D ∗ (μ ∗ ν) := by
    rw [← additiveNoiseKernel_comp_withDensity (μ ∗ whiteNoise n D) hqm hq,
      additiveNoiseKernel_comp_eq_conv, Measure.conv_comm μ, Measure.conv_assoc]
  have := hr.isProbabilityMeasure_withDensity
  have hlaw2 : volume.withDensity (fun y ↦ ENNReal.ofReal (∫ x, r (y - x) ∂(whiteNoise n D))) =
      whiteNoise n D ∗ (μ ∗ ν) := by
    rw [← additiveNoiseKernel_comp_withDensity (whiteNoise n D) hrm hr,
      additiveNoiseKernel_comp_eq_conv, ← additiveNoiseKernel_comp_eq_conv μ ν,
      additiveNoiseKernel_comp_withDensity μ hqm hq]
  have hae := ae_eq_of_withDensity_ofReal_eq hr'.1 hc.1 hr'.2.1.1.aemeasurable
    hc.2.1.1.aemeasurable (hlaw1.trans hlaw2.symm)
  have hconv : (fun y ↦ ∫ x, r (y - x) ∂(whiteNoise n D)) = convDensity (whiteNoiseDensity D) r := by
    funext y
    rw [whiteNoise_eq_withDensity_whiteNoiseDensity hD,
      integral_withDensity_ofReal hpm.aemeasurable hp.1]
    rfl
  rw [hconv] at hae
  have hH : diffEntropy r' = diffEntropy (convDensity (whiteNoiseDensity D) r) :=
    integral_congr_ae (hae.mono fun y hy ↦ congrArg negMulLog hy)
  have hE : entropyPower r' = entropyPower (convDensity (whiteNoiseDensity D) r) := by
    simp only [entropyPower, hH]
  rw [hE]
  linarith

/-- Raising the power of the transmitter from `P₁` to `P₂` raises `N̄ exp ((2/n) C)` by at least
`P₂ - P₁`, with `C` the capacity of the block and `N̄` the entropy power of the noise: white
Gaussian noise of power `P₂ - P₁` added to any signal of power at most `P₁` raises the entropy
power of the received signal by at least `P₂ - P₁`. -/
theorem entropyPower_mul_exp_channelCapacity_add_le_of_measurable (hn : 0 < n)
    {q : (Fin n → ℝ) → ℝ} (hqm : Measurable q) (hq : IsProbDensity q)
    (hqint : Integrable fun x ↦ negMulLog (q x))
    (hq₂ : Integrable fun x ↦ (∑ i, x i ^ 2) * q x) {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP : P₁ ≤ P₂) :
    entropyPower q * exp (2 / n * (channelCapacity (additiveNoiseKernel
        (volume.withDensity fun x ↦ ENNReal.ofReal (q x))) (powerConstraint n P₁)).toReal) +
        (P₂ - P₁) ≤
      entropyPower q * exp (2 / n * (channelCapacity (additiveNoiseKernel
        (volume.withDensity fun x ↦ ENNReal.ofReal (q x))) (powerConstraint n P₂)).toReal) := by
  set κ := additiveNoiseKernel (volume.withDensity fun x ↦ ENNReal.ofReal (q x))
  rcases hP.eq_or_lt with rfl | hlt
  · simp
  set D := P₂ - P₁
  have hD : 0 < D := sub_pos.2 hlt
  have hEq : 0 < entropyPower q := entropyPowerOf_pos _
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set K := entropyPower q * exp (2 / n * (channelCapacity κ (powerConstraint n P₂)).toReal)
  have hC₂ : channelCapacity κ (powerConstraint n P₂) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (channelCapacity_additiveNoiseKernel_powerConstraint_mem_Icc hn hq hqint hq₂
        (hP₁.trans hP)).2
  -- the received entropy power
  have hrate : ∀ P, ∀ μ ∈ powerConstraint n P, entropyPower q *
      exp (2 / n * (mutualInfoMeasure (μ ⊗ₘ κ)).toReal) =
        entropyPower fun y ↦ ∫ x, q (y - x) ∂μ := fun P μ hμ ↦ by
    have := hμ.1
    rw [toReal_mutualInfoMeasure_compProd_additiveNoiseKernel μ hq hqint
      (integrable_negMulLog_integral_sub_of_mem μ hμ hq hqint hq₂), entropyPower_mul_exp_sub]
  have hkey : ∀ μ ∈ powerConstraint n P₁, (entropyPower fun y ↦ ∫ x, q (y - x) ∂μ) + D ≤ K :=
    fun μ hμ ↦ by
      have := hμ.1
      have hmem : μ ∗ whiteNoise n D ∈ powerConstraint n P₂ := by
        have h := conv_whiteNoise_mem_powerConstraint hμ hD.le
        rwa [show P₁ + D = P₂ by ring] at h
      have hle : (mutualInfoMeasure ((μ ∗ whiteNoise n D) ⊗ₘ κ)).toReal ≤
          (channelCapacity κ (powerConstraint n P₂)).toReal :=
        ENNReal.toReal_mono hC₂ (le_biSup (fun ν ↦ mutualInfoMeasure (ν ⊗ₘ κ)) hmem)
      have h1 := add_entropyPower_le_conv_whiteNoise hn hqm hq hqint hq₂ hD hμ
      rw [← hrate P₂ _ hmem] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_mul_of_nonneg_left hle
        (by positivity))) hEq.le)
  have hmemW := (mutualInfoMeasure_whiteNoise_compProd (n := n) hP₁ zero_lt_one).1
  have hpos : 0 < K - D := by
    have h := hkey _ hmemW
    have : 0 < entropyPower fun y ↦ ∫ x, q (y - x) ∂(whiteNoise n P₁) := entropyPowerOf_pos _
    linarith
  set G := n / 2 * log ((K - D) / entropyPower q)
  have hbound : ∀ μ ∈ powerConstraint n P₁, (mutualInfoMeasure (μ ⊗ₘ κ)).toReal ≤ G :=
    fun μ hμ ↦ by
      set t := (mutualInfoMeasure (μ ⊗ₘ κ)).toReal
      have h : entropyPower q * exp (2 / n * t) ≤ K - D := by
        rw [hrate P₁ μ hμ]; linarith [hkey μ hμ]
      have h' : exp (2 / n * t) ≤ (K - D) / entropyPower q := by
        rw [le_div_iff₀ hEq]; linarith
      have h'' := (le_log_iff_exp_le (by positivity)).2 h'
      calc t = n / 2 * (2 / n * t) := by field_simp
        _ ≤ G := mul_le_mul_of_nonneg_left h'' (by positivity)
  have hG0 : 0 ≤ G := ENNReal.toReal_nonneg.trans (hbound _ hmemW)
  have hC1 : channelCapacity κ (powerConstraint n P₁) ≤ ENNReal.ofReal G := iSup₂_le fun μ hμ ↦ by
    have hne : mutualInfoMeasure (μ ⊗ₘ κ) ≠ ⊤ := by
      have := hμ.1
      rw [mutualInfoMeasure_compProd_additiveNoiseKernel μ hq hqint
        (integrable_negMulLog_integral_sub_of_mem μ hμ hq hqint hq₂)]
      exact ENNReal.ofReal_ne_top
    exact (ENNReal.le_ofReal_iff_toReal_le hne hG0).2 (hbound μ hμ)
  have hC1' := ENNReal.toReal_le_of_le_ofReal hG0 hC1
  calc entropyPower q * exp (2 / n * (channelCapacity κ (powerConstraint n P₁)).toReal) + D
      ≤ entropyPower q * exp (2 / n * G) + D := by gcongr
    _ = K := by
      rw [show 2 / n * G = log ((K - D) / entropyPower q) by
        simp only [G]; field_simp, exp_log (by positivity)]
      field_simp
      ring

/-- Raising the power of the transmitter from `P₁` to `P₂` raises `N̄ exp ((2/n) C)` by at least
`P₂ - P₁`, with `C` the capacity of the block of `n` samples and `N̄` the entropy power of the
noise, for a noise of density `q` with finite entropy and finite power. -/
theorem entropyPower_mul_exp_channelCapacity_add_le (hn : 0 < n)
    {q : (Fin n → ℝ) → ℝ} (hq : IsProbDensity q) (hqint : Integrable fun x ↦ negMulLog (q x))
    (hq₂ : Integrable fun x ↦ (∑ i, x i ^ 2) * q x) {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP : P₁ ≤ P₂) :
    entropyPower q * exp (2 / n * (channelCapacity (additiveNoiseKernel
        (volume.withDensity fun x ↦ ENNReal.ofReal (q x))) (powerConstraint n P₁)).toReal) +
        (P₂ - P₁) ≤
      entropyPower q * exp (2 / n * (channelCapacity (additiveNoiseKernel
        (volume.withDensity fun x ↦ ENNReal.ofReal (q x))) (powerConstraint n P₂)).toReal) := by
  obtain ⟨q₀, hq₀m, hq₀, hqq₀⟩ := hq.exists_measurable
  have hw : (volume.withDensity fun x ↦ ENNReal.ofReal (q x)) =
      volume.withDensity fun x ↦ ENNReal.ofReal (q₀ x) :=
    withDensity_congr_ae (hqq₀.mono fun x hx ↦ by simp only [hx])
  have hneg : (fun x ↦ negMulLog (q x)) =ᵐ[volume] fun x ↦ negMulLog (q₀ x) :=
    hqq₀.mono fun x hx ↦ by simp only [hx]
  have hsq : (fun x ↦ (∑ i, x i ^ 2) * q x) =ᵐ[volume] fun x ↦ (∑ i, x i ^ 2) * q₀ x :=
    hqq₀.mono fun x hx ↦ by simp only [hx]
  have hEP : entropyPower q = entropyPower q₀ := by
    simp only [entropyPower, diffEntropy]; rw [integral_congr_ae hneg]
  rw [hw, hEP]
  exact entropyPower_mul_exp_channelCapacity_add_le_of_measurable hn hq₀m hq₀
    (hqint.congr hneg) (hq₂.congr hsq) hP₁ hP

/-- The information between a noise of density `q` and the noise plus independent white Gaussian
noise of power `P` is at most `C + H(q) - (n/2) log 2πeP`, with `C` the capacity of the block
under the power `P`: it is `H(y) - (n/2) log 2πeP` for the received signal `y` of the white
Gaussian input of power `P`, whose rate `H(y) - H(q)` is at most `C`. -/
theorem toReal_mutualInfoMeasure_withDensity_whiteNoise_le (hn : 0 < n)
    {q : (Fin n → ℝ) → ℝ} (hq : IsProbDensity q) (hqint : Integrable fun x ↦ negMulLog (q x))
    (hq₂ : Integrable fun x ↦ (∑ i, x i ^ 2) * q x) {P : ℝ} (hP : 0 < P) :
    (mutualInfoMeasure ((volume.withDensity fun x ↦ ENNReal.ofReal (q x)) ⊗ₘ
        additiveNoiseKernel (whiteNoise n P))).toReal ≤
      (channelCapacity (additiveNoiseKernel (volume.withDensity fun x ↦ ENNReal.ofReal (q x)))
        (powerConstraint n P)).toReal + diffEntropy q - n / 2 * log (2 * π * exp 1 * P) := by
  have := hq.isProbabilityMeasure_withDensity
  set ν := volume.withDensity fun x ↦ ENNReal.ofReal (q x)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp := isProbDensity_whiteNoiseDensity (n := n) hP
  have hpm := measurable_whiteNoiseDensity (n := n) P
  obtain ⟨hpint, hpH⟩ := diffEntropy_whiteNoiseDensity (n := n) hP
  have hp₂ := (secondMoment_whiteNoiseDensity (n := n) hP).1
  have hmemW := (mutualInfoMeasure_whiteNoise_compProd (n := n) hP.le zero_lt_one).1
  -- the noise law is an input law of finite power
  have hν₂ : Integrable (fun x : Fin n → ℝ ↦ ∑ i, x i ^ 2) ν :=
    (integrable_withDensity_ofReal_iff hq.2.1.1.aemeasurable hq.1).2
      (hq₂.congr (Eventually.of_forall fun x ↦ mul_comm _ _))
  have hνmem : ν ∈ powerConstraint n ((∫ x, ∑ i, x i ^ 2 ∂ν) / n) :=
    ⟨inferInstance, hν₂, by rw [mul_div_cancel₀ _ hn'.ne']⟩
  have hs := integrable_negMulLog_integral_sub_of_mem ν hνmem hp hpint hp₂
  have hr := integrable_negMulLog_integral_sub_of_mem _ hmemW hq hqint hq₂
  -- the two received densities agree
  have hsr : (fun y ↦ ∫ x, whiteNoiseDensity P (y - x) ∂ν) =
      fun y ↦ ∫ x, q (y - x) ∂(whiteNoise n P) := by
    funext y
    rw [integral_withDensity_ofReal hq.2.1.1.aemeasurable hq.1,
      whiteNoise_eq_withDensity_whiteNoiseDensity hP,
      integral_withDensity_ofReal hpm.aemeasurable hp.1]
    rw [← integral_sub_left_eq_self (fun z ↦ q z * whiteNoiseDensity P (y - z)) volume y]
    simp only [sub_sub_cancel]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
  have hC : channelCapacity (additiveNoiseKernel ν) (powerConstraint n P) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (channelCapacity_additiveNoiseKernel_powerConstraint_mem_Icc hn hq hqint hq₂ hP.le).2
  have hle : (mutualInfoMeasure (whiteNoise n P ⊗ₘ additiveNoiseKernel ν)).toReal ≤
      (channelCapacity (additiveNoiseKernel ν) (powerConstraint n P)).toReal :=
    ENNReal.toReal_mono hC (le_biSup (fun μ ↦ mutualInfoMeasure (μ ⊗ₘ additiveNoiseKernel ν))
      hmemW)
  rw [toReal_mutualInfoMeasure_compProd_additiveNoiseKernel _ hq hqint hr] at hle
  rw [whiteNoise_eq_withDensity_whiteNoiseDensity hP,
    toReal_mutualInfoMeasure_compProd_additiveNoiseKernel ν hp hpint hs, hsr, hpH]
  have hlog : log (2 * π * exp 1 * P) = log (2 * π * P) + 1 := by
    rw [show 2 * π * exp 1 * P = 2 * π * P * exp 1 by ring, log_mul (by positivity)
      (exp_pos 1).ne', log_exp]
  rw [hlog]
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
  {Z : ℤ → Ω → ℝ} {q : (n : ℕ) → (Fin n → ℝ) → ℝ} {H : ℝ}

/-- The block densities of a sequence of samples are probability densities. -/
theorem HasBlockDensities.isProbDensity (hZ : ∀ k, Measurable (Z k))
    (hq : HasBlockDensities Z prob q) (n : ℕ) : IsProbDensity (q n) := by
  obtain ⟨hf, hfm, h⟩ := hq n
  have h1 : ∫⁻ x, ENNReal.ofReal (q n x) = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← h,
      Measure.map_apply (measurable_sampleBlock hZ n) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]
  have h0 : 0 ≤ᵐ[volume] q n := Eventually.of_forall hf
  refine ⟨hf, ⟨hfm.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal h0, h1]; exact ENNReal.one_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae h0 hfm.aestronglyMeasurable, h1, ENNReal.toReal_one]

omit [IsProbabilityMeasure prob] in
/-- The second moment of the block density of `n` samples is the sum of the mean squared samples. -/
theorem HasBlockDensities.integrable_and_integral_sum_sq (hZ : ∀ k, Measurable (Z k))
    (hq : HasBlockDensities Z prob q) (h₂ : ∀ k, Integrable (fun ω ↦ Z k ω ^ 2) prob) (n : ℕ) :
    Integrable (fun x ↦ (∑ i, x i ^ 2) * q n x) ∧
      ∫ x, (∑ i, x i ^ 2) * q n x = ∑ i : Fin n, ∫ ω, Z (i : ℕ) ω ^ 2 ∂prob := by
  obtain ⟨h0, hm, hlaw⟩ := hq n
  have hB := measurable_sampleBlock hZ n
  have hF : Measurable fun x : Fin n → ℝ ↦ ∑ i, x i ^ 2 := by fun_prop
  have h1 : Integrable (fun x : Fin n → ℝ ↦ ∑ i, x i ^ 2) (prob.map (sampleBlock Z n)) := by
    rw [integrable_map_measure hF.aestronglyMeasurable hB.aemeasurable]
    exact integrable_finsetSum _ fun i _ ↦ h₂ _
  have h2 : ∫ x, ∑ i, x i ^ 2 ∂(prob.map (sampleBlock Z n)) =
      ∑ i : Fin n, ∫ ω, Z (i : ℕ) ω ^ 2 ∂prob := by
    rw [integral_map hB.aemeasurable hF.aestronglyMeasurable]
    simp only [sampleBlock]
    exact integral_finsetSum _ fun (i : Fin n) _ ↦ h₂ _
  rw [hlaw] at h1 h2
  rw [integrable_withDensity_ofReal_iff hm h0] at h1
  rw [integral_withDensity_ofReal hm h0] at h2
  exact ⟨h1.congr (Eventually.of_forall fun x ↦ mul_comm _ _),
    (integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)).trans h2⟩

/-- `ofReal (n / 2 * L) / n = ofReal (L / 2)` for `n ≥ 1`. -/
private theorem ofReal_div_two_mul_div {n : ℕ} (hn : 1 ≤ n) (L : ℝ) :
    ENNReal.ofReal (n / 2 * L) / n = ENNReal.ofReal (1 / 2 * L) := by
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hn)
  rw [show (n : ℝ) / 2 * L = n * (1 / 2 * L) by ring, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast, mul_comm, ENNReal.mul_div_cancel_right hn0 (ENNReal.natCast_ne_top _)]

/-- An additive map `f` applied to the signal and to the received signal of the channel with
additive noise of law `ν` gives the channel with additive noise `f n`, for the input `f x`. -/
theorem map_prodMap_compProd_additiveNoiseKernel {X X' : Type*} [MeasurableSpace X]
    [MeasurableSpace X'] [Add X] [Add X'] [MeasurableAdd₂ X] [MeasurableAdd₂ X'] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : X → X'} (hf : Measurable f)
    (hadd : ∀ x y, f (x + y) = f x + f y) :
    (μ ⊗ₘ additiveNoiseKernel ν).map (Prod.map f f) =
      μ.map f ⊗ₘ additiveNoiseKernel (ν.map f) := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) hf.aemeasurable).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := ν) hf.aemeasurable).2 inferInstance
  have hg : Measurable fun p : X × X ↦ (p.1, p.1 + p.2) := measurable_fst.prodMk measurable_add
  have hg' : Measurable fun p : X' × X' ↦ (p.1, p.1 + p.2) := measurable_fst.prodMk measurable_add
  rw [compProd_additiveNoiseKernel, compProd_additiveNoiseKernel, Measure.map_prod_map _ _ hf hf,
    Measure.map_map (hf.prodMap hf) hg, Measure.map_map hg' (hf.prodMap hf)]
  congr 1
  ext p : 1
  simp [hadd]

/-- **Superadditivity of the capacities of blocks** for an additive noise of any law `ν` on the
blocks of `m + k` samples: the capacities under the average power `P` for the noise of the first
`m` samples and for the noise of the last `k` samples add up to at most the capacity for `ν`. Proof:
independent inputs `x₁`, `x₂` of the two blocks form an input of the block of `m + k` samples within
the power, and `I(x₁; y₁) + I(x₂; y₂) ≤ I((x₁, x₂); (y₁, y₂))` for independent inputs. -/
theorem channelCapacity_additiveNoiseKernel_add_le {m k : ℕ} (ν : Measure (Fin (m + k) → ℝ))
    [IsProbabilityMeasure ν] {P : ℝ} (hP : 0 ≤ P) :
    channelCapacity (additiveNoiseKernel (ν.map fun x i ↦ x (Fin.castAdd k i)))
          (powerConstraint m P) +
        channelCapacity (additiveNoiseKernel (ν.map fun x j ↦ x (Fin.natAdd m j)))
          (powerConstraint k P) ≤
      channelCapacity (additiveNoiseKernel ν) (powerConstraint (m + k) P) := by
  have hne : ∀ n, (powerConstraint n P).Nonempty := fun n ↦
    ⟨Measure.dirac 0, inferInstance, integrable_dirac (by simp), by
      rw [integral_dirac]; simp only [Pi.zero_apply]; simp; positivity⟩
  refine ENNReal.biSup_add_biSup_le (hne m) (hne k) fun μ₁ hμ₁ μ₂ hμ₂ ↦ ?_
  obtain ⟨hp₁, hi₁, hc₁⟩ := hμ₁
  obtain ⟨hp₂, hi₂, hc₂⟩ := hμ₂
  set π₁ : (Fin (m + k) → ℝ) → Fin m → ℝ := fun x i ↦ x (Fin.castAdd k i) with hπ₁
  set π₂ : (Fin (m + k) → ℝ) → Fin k → ℝ := fun x j ↦ x (Fin.natAdd m j) with hπ₂
  have h1 : Measurable π₁ := by fun_prop
  have h2 : Measurable π₂ := by fun_prop
  set a : (Fin m → ℝ) × (Fin k → ℝ) → Fin (m + k) → ℝ := fun x ↦ Fin.append x.1 x.2 with ha
  have ham : Measurable a := by
    refine Measurable.of_eval fun i ↦ ?_
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i
    · simp only [ha, Fin.append_left]; fun_prop
    · simp only [ha, Fin.append_right]; fun_prop
  have hπa : (fun x ↦ (π₁ x, π₂ x)) ∘ a = id := by
    ext x i <;> simp [hπ₁, hπ₂, ha]
  -- the product input
  set μ := (μ₁.prod μ₂).map a with hμ
  have hμp : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff ham.aemeasurable).2 inferInstance
  have hμπ : μ.map (fun x ↦ (π₁ x, π₂ x)) = μ₁.prod μ₂ := by
    rw [hμ, Measure.map_map (h1.prodMk h2) ham, hπa, Measure.map_id]
  have hμπ₁ : μ.map π₁ = μ₁ := by
    have h := congrArg Measure.fst hμπ
    rwa [Measure.fst_prod, Measure.fst, Measure.map_map measurable_fst (h1.prodMk h2)] at h
  have hμπ₂ : μ.map π₂ = μ₂ := by
    have h := congrArg Measure.snd hμπ
    rwa [Measure.snd_prod, Measure.snd, Measure.map_map measurable_snd (h1.prodMk h2)] at h
  -- its power
  have hsum : ∀ x, ∑ i, a x i ^ 2 = ∑ i, x.1 i ^ 2 + ∑ j, x.2 j ^ 2 := fun x ↦ by
    simp [ha, Fin.sum_univ_add]
  have hF : Measurable fun x : Fin (m + k) → ℝ ↦ ∑ i, x i ^ 2 := by fun_prop
  have hi₁' := hi₁.comp_fst μ₂
  have hi₂' := hi₂.comp_snd μ₁
  have hmem : μ ∈ powerConstraint (m + k) P := by
    refine ⟨hμp, ?_, ?_⟩
    · rw [hμ, integrable_map_measure hF.aestronglyMeasurable ham.aemeasurable]
      exact (hi₁'.add hi₂').congr (Eventually.of_forall fun x ↦ (hsum x).symm)
    · rw [hμ, integral_map ham.aemeasurable hF.aestronglyMeasurable]
      simp only [hsum]
      rw [integral_add hi₁' hi₂', integral_fun_fst (fun x : Fin m → ℝ ↦ ∑ i, x i ^ 2),
        integral_fun_snd (fun x : Fin k → ℝ ↦ ∑ i, x i ^ 2)]
      simp only [probReal_univ, one_smul]
      push_cast
      linarith
  refine le_trans ?_ (le_biSup (fun μ ↦ mutualInfoMeasure (μ ⊗ₘ additiveNoiseKernel ν)) hmem)
  -- the joint law, with the two blocks separated
  set J := μ ⊗ₘ additiveNoiseKernel ν
  have hs := (h1.prodMk h2).prodMap (h1.prodMk h2)
  have hJ : IsProbabilityMeasure (J.map (Prod.map (fun x ↦ (π₁ x, π₂ x)) fun x ↦ (π₁ x, π₂ x))) :=
    (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).2 inferInstance
  have hfst : (J.map (Prod.map (fun x ↦ (π₁ x, π₂ x)) fun x ↦ (π₁ x, π₂ x))).fst =
      μ₁.prod μ₂ := by
    rw [fst_map_prodMap _ (h1.prodMk h2) (h1.prodMk h2), Measure.fst_compProd, hμπ]
  have key := mutualInfoMeasure_add_le_of_fst_eq_prod _ hfst
  rw [Measure.map_map (by fun_prop) hs, Measure.map_map (by fun_prop) hs] at key
  have e1 := map_prodMap_compProd_additiveNoiseKernel μ ν h1 fun _ _ ↦ rfl
  have e2 := map_prodMap_compProd_additiveNoiseKernel μ ν h2 fun _ _ ↦ rfl
  rw [hμπ₁] at e1
  rw [hμπ₂] at e2
  rw [← e1, ← e2]
  exact key.trans (mutualInfoMeasure_map_prodMap_le J (h1.prodMk h2) (h1.prodMk h2))

set_option linter.unusedVariables false in
/-- **Superadditivity of the capacities of blocks** for a stationary noise:
`C_m + C_k ≤ C_{m + k}`. Proof: independent inputs `x₁`, `x₂` of the two blocks form an input of the
block of `m + k` samples within the power, and `I(x₁; y₁) + I(x₂; y₂) ≤ I((x₁, x₂); (y₁, y₂))` for
independent inputs; the second block of the noise has the law of the first `k` samples
(stationarity). -/
theorem channelCapacity_add_le_of_isStationarySequence (hZ : ∀ k, Measurable (Z k))
    (hstat : IsStationarySequence Z prob) (hq : HasBlockDensities Z prob q)
    (hqint : ∀ n, Integrable fun x ↦ negMulLog (q n x))
    (h₂ : Integrable (fun ω ↦ Z 0 ω ^ 2) prob) {P : ℝ} (hP : 0 ≤ P) (m k : ℕ) :
    channelCapacity (additiveNoiseKernel (prob.map (sampleBlock Z m))) (powerConstraint m P) +
        channelCapacity (additiveNoiseKernel (prob.map (sampleBlock Z k))) (powerConstraint k P) ≤
      channelCapacity (additiveNoiseKernel (prob.map (sampleBlock Z (m + k))))
        (powerConstraint (m + k) P) := by
  have hB := measurable_sampleBlock hZ (m + k)
  have := (Measure.isProbabilityMeasure_map_iff (μ := prob) hB.aemeasurable).2 inferInstance
  have h := channelCapacity_additiveNoiseKernel_add_le (prob.map (sampleBlock Z (m + k))) hP
  rw [Measure.map_map (by fun_prop) hB, Measure.map_map (by fun_prop) hB] at h
  have h1 : (fun (x : Fin (m + k) → ℝ) i ↦ x (Fin.castAdd k i)) ∘ sampleBlock Z (m + k) =
      sampleBlock Z m := rfl
  have h2 : prob.map ((fun (x : Fin (m + k) → ℝ) j ↦ x (Fin.natAdd m j)) ∘
      sampleBlock Z (m + k)) = prob.map (sampleBlock Z k) := by
    have h3 := (hstat.identDistrib hZ m).comp
      (u := fun (x : ℤ → ℝ) (j : Fin k) ↦ x ((j : ℕ) : ℤ))
      (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
    refine Eq.trans ?_ h3.map_eq
    congr 1
    ext ω j
    simp [sampleBlock, add_comm]
  rwa [h1, h2] at h

/-- For a stationary noise sequence of finite power and finite entropy per sample, the capacity
per unit of time under the average power `P` exists. Proof: the capacities of blocks are
superadditive and at most `(n/2) log ((P + N) / N̄)`, so that `C_n / n` converges (Fekete's lemma). -/
theorem exists_hasCapacityPerTime_additiveNoise (hZ : ∀ k, Measurable (Z k))
    (hstat : IsStationarySequence Z prob) (hq : HasBlockDensities Z prob q)
    (hqint : ∀ n, Integrable fun x ↦ negMulLog (q n x)) (hH : HasDiffEntropyRate q H)
    (h₂ : Integrable (fun ω ↦ Z 0 ω ^ 2) prob) {P W : ℝ} (hP : 0 ≤ P) (hW : 0 < W) :
    ∃ C, HasCapacityPerTime (fun n ↦ additiveNoiseKernel (prob.map (sampleBlock Z n)))
      (fun n ↦ powerConstraint n P) W C := by
  set Cn : ℕ → ℝ≥0∞ := fun n ↦
    channelCapacity (additiveNoiseKernel (prob.map (sampleBlock Z n))) (powerConstraint n P)
  have h₂' : ∀ k, Integrable (fun ω ↦ Z k ω ^ 2) prob := fun k ↦ by
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · exact ((hstat.identDistrib_apply hZ m).comp (measurable_id.pow_const 2)).integrable_iff.2 h₂
    · have h := (hstat.identDistrib hZ m).comp (measurable_pi_apply (-(m : ℤ)))
      simp only [Function.comp_def, neg_add_cancel] at h
      exact (h.symm.comp (measurable_id.pow_const 2)).integrable_iff.2 h₂
  have hqd := HasBlockDensities.isProbDensity hZ hq
  have hsec := HasBlockDensities.integrable_and_integral_sum_sq hZ hq h₂'
  -- the capacity of the empty block is `0`
  have hC0 : Cn 0 = 0 := by
    refine le_antisymm (iSup₂_le fun μ hμ ↦ ?_) zero_le
    have := hμ.1
    have hJ : IsProbabilityMeasure (μ ⊗ₘ additiveNoiseKernel (prob.map (sampleBlock Z 0))) :=
      inferInstance
    have hP' : ∀ (Q : Measure ((Fin 0 → ℝ) × (Fin 0 → ℝ))) [IsProbabilityMeasure Q]
        (Q' : Measure ((Fin 0 → ℝ) × (Fin 0 → ℝ))) [IsProbabilityMeasure Q'], Q = Q' := by
      intro Q _ Q' _
      ext s hs
      rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · simp
      · have : s = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim x y ▸ hx
        simp [this]
    rw [mutualInfoMeasure, ← hP' (μ ⊗ₘ additiveNoiseKernel (prob.map (sampleBlock Z 0)))
      ((μ ⊗ₘ additiveNoiseKernel (prob.map (sampleBlock Z 0))).fst.prod
        (μ ⊗ₘ additiveNoiseKernel (prob.map (sampleBlock Z 0))).snd), klDiv_self]
  have hfin : ∀ n, Cn n ≠ ⊤ := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hC0]; exact ENNReal.zero_ne_top
    · simp only [Cn]
      rw [(hq n).2.2]
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (channelCapacity_additiveNoiseKernel_powerConstraint_mem_Icc hn (hqd n) (hqint n)
          (hsec n).1 hP).2
  set u : ℕ → ℝ := fun n ↦ -(Cn n).toReal
  have hsub : Subadditive u := fun m k ↦ by
    have h := channelCapacity_add_le_of_isStationarySequence hZ hstat hq hqint h₂ hP m k
    have h' := ENNReal.toReal_mono (hfin (m + k)) h
    rw [ENNReal.toReal_add (hfin m) (hfin k)] at h'
    simp only [u]
    linarith
  -- `C_n / n` is bounded above
  obtain ⟨L, hL⟩ := hH.bddBelow_range
  set N0 := ∫ ω, Z 0 ω ^ 2 ∂prob
  set B := max 0 (1 / 2 * log ((P + N0) / entropyPowerOf L))
  have hEL : 0 < entropyPowerOf L := entropyPowerOf_pos L
  have hAP : ∀ n : ℕ, 0 < n → averagePower (q n) = N0 := fun n hn ↦ by
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [averagePower, (hsec n).2]
    have : ∀ i : Fin n, ∫ ω, Z (i : ℕ) ω ^ 2 ∂prob = N0 := fun i ↦
      ((hstat.identDistrib_apply hZ i).comp (measurable_id.pow_const 2)).integral_eq
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hbdd : BddBelow (Set.range fun n ↦ u n / n) := by
    refine ⟨-B, ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [u, CharP.cast_eq_zero, div_zero]
      linarith [le_max_left 0 (1 / 2 * log ((P + N0) / entropyPowerOf L))]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hEP : entropyPowerOf L ≤ entropyPower (q n) := entropyPowerOf_mono (hL ⟨n, rfl⟩)
    have hEPn : 0 < entropyPower (q n) := entropyPowerOf_pos _
    have hle := entropyPower_le_averagePower hn (hqd n) (hqint n) (hsec n).1
    rw [hAP n hn] at hle
    have hT := (channelCapacity_additiveNoiseKernel_powerConstraint_mem_Icc hn (hqd n) (hqint n)
      (hsec n).1 hP).2
    rw [← (hq n).2.2, hAP n hn] at hT
    have h1 : 1 ≤ (P + N0) / entropyPower (q n) := by rw [le_div_iff₀ hEPn]; linarith
    have hT' := ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg (by positivity) (log_nonneg h1)) hT
    have h2 : log ((P + N0) / entropyPower (q n)) ≤ log ((P + N0) / entropyPowerOf L) :=
      log_le_log (by positivity) (div_le_div_of_nonneg_left (by linarith) hEL hEP)
    have h3 : (Cn n).toReal / n ≤ B := by
      rw [div_le_iff₀ hn']
      calc (Cn n).toReal ≤ n / 2 * log ((P + N0) / entropyPower (q n)) := hT'
        _ ≤ n / 2 * log ((P + N0) / entropyPowerOf L) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (1 / 2 * log ((P + N0) / entropyPowerOf L)) * n := by ring
        _ ≤ B * n := mul_le_mul_of_nonneg_right (le_max_right _ _) hn'.le
    simp only [u, neg_div]
    linarith
  have hlim := hsub.tendsto_lim hbdd
  set c := -hsub.lim
  have hlim' : Tendsto (fun n : ℕ ↦ (Cn n).toReal / n) atTop (𝓝 c) := by
    have := hlim.neg
    simp only [u, neg_div, neg_neg] at this
    exact this
  have hc0 : 0 ≤ c :=
    ge_of_tendsto' hlim' fun n ↦ div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  refine ⟨2 * W * c, HasCapacityPerSample.hasCapacityPerTime ⟨hc0, ?_⟩ hW⟩
  refine (ENNReal.tendsto_ofReal hlim').congr' ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hn), ENNReal.ofReal_toReal (hfin n),
    ENNReal.ofReal_natCast]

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
  have hqd := HasBlockDensities.isProbDensity hZ hq
  have hsec := HasBlockDensities.integrable_and_integral_sum_sq hZ hq h₂
  set E := entropyPowerOf H
  have hE : 0 < E := entropyPowerOf_pos H
  have hEP : Tendsto (fun n ↦ entropyPower (q n)) atTop (𝓝 E) :=
    ((show Continuous entropyPowerOf by unfold entropyPowerOf; fun_prop).tendsto H).comp hH
  have hAP : Tendsto (fun n ↦ averagePower (q n)) atTop (𝓝 N) :=
    hN.congr fun n ↦ by rw [averagePower, (hsec n).2]
  have hNE : E ≤ N := le_of_tendsto_of_tendsto hEP hAP ((eventually_ge_atTop 1).mono
    fun n hn ↦ entropyPower_le_averagePower hn (hqd n) (hqint n) (hsec n).1)
  -- Theorem 18 for the blocks
  have hT18 : ∀ n, 0 < n → channelCapacity (additiveNoiseKernel (prob.map (sampleBlock Z n)))
      (powerConstraint n P) ∈ Set.Icc
        (ENNReal.ofReal (n / 2 * log ((P + entropyPower (q n)) / entropyPower (q n))))
        (ENNReal.ofReal (n / 2 * log ((P + averagePower (q n)) / entropyPower (q n)))) :=
    fun n hn ↦ by
      rw [(hq n).2.2]
      exact channelCapacity_additiveNoiseKernel_powerConstraint_mem_Icc hn (hqd n) (hqint n)
        (hsec n).1 hP
  have hfl : Tendsto (fun T : ℝ ↦ ⌊2 * W * T⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop (by positivity))
  have hev : ∀ᶠ T : ℝ in atTop, 1 ≤ ⌊2 * W * T⌋₊ := hfl.eventually_ge_atTop 1
  have hlim : ∀ {f : ℕ → ℝ} {L : ℝ}, Tendsto f atTop (𝓝 L) → 0 < L →
      Tendsto (fun n : ℕ ↦ ENNReal.ofReal (n / 2 * log (f n)) / n) atTop
        (𝓝 (ENNReal.ofReal (1 / 2 * log L))) := fun {f L} hf hL ↦ by
    refine Tendsto.congr' ((eventually_ge_atTop 1).mono fun n hn ↦
      (ofReal_div_two_mul_div hn _).symm) ?_
    exact ENNReal.tendsto_ofReal ((hf.log hL.ne').const_mul _)
  refine ⟨?_, ?_⟩
  · have hL : 1 ≤ (P + E) / E := by rw [le_div_iff₀ hE]; linarith
    have ha := tendsto_div_time_of_tendsto_div
      (mul_nonneg (by norm_num) (log_nonneg hL))
      (hlim ((hEP.const_add P).div hEP hE.ne') (by positivity)) hW
    have hle := le_of_tendsto_of_tendsto ha hC.2 (hev.mono fun T hT ↦
      ENNReal.div_le_div_right (hT18 _ hT).1 _)
    rw [ENNReal.ofReal_le_ofReal_iff hC.1] at hle
    linarith
  · have hL : 1 ≤ (P + N) / E := by rw [le_div_iff₀ hE]; linarith
    have hb := tendsto_div_time_of_tendsto_div
      (mul_nonneg (by norm_num) (log_nonneg hL))
      (hlim ((hAP.const_add P).div hEP hE.ne') (by linarith)) hW
    have hle := le_of_tendsto_of_tendsto hC.2 hb (hev.mono fun T hT ↦
      ENNReal.div_le_div_right (hT18 _ hT).2 _)
    rw [ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (by positivity) (mul_nonneg (by norm_num) (log_nonneg hL)))] at hle
    linarith

/-- The entropy power of a noise sequence is at most its average power: `N₁ ≤ N`. -/
theorem HasDiffEntropyRate.entropyPowerOf_le_of_tendsto (hZ : ∀ k, Measurable (Z k))
    (hq : HasBlockDensities Z prob q) (hqint : ∀ n, Integrable fun x ↦ negMulLog (q n x))
    (hH : HasDiffEntropyRate q H) (h₂ : ∀ k, Integrable (fun ω ↦ Z k ω ^ 2) prob) {N : ℝ}
    (hN : Tendsto (fun n : ℕ ↦ (∑ i : Fin n, ∫ ω, Z (i : ℕ) ω ^ 2 ∂prob) / n) atTop (𝓝 N)) :
    entropyPowerOf H ≤ N := by
  have hqd := HasBlockDensities.isProbDensity hZ hq
  have hsec := HasBlockDensities.integrable_and_integral_sum_sq hZ hq h₂
  have hEP : Tendsto (fun n ↦ entropyPower (q n)) atTop (𝓝 (entropyPowerOf H)) :=
    ((show Continuous entropyPowerOf by unfold entropyPowerOf; fun_prop).tendsto H).comp hH
  have hAP : Tendsto (fun n ↦ averagePower (q n)) atTop (𝓝 N) :=
    hN.congr fun n ↦ by rw [averagePower, (hsec n).2]
  exact le_of_tendsto_of_tendsto hEP hAP ((eventually_ge_atTop 1).mono
    fun n hn ↦ entropyPower_le_averagePower hn (hqd n) (hqint n) (hsec n).1)

/-- Raising the power of the transmitter from `P₁` to `P₂` raises `N₁ exp (C / W)` by at least
`P₂ - P₁`, with `C` the capacity per unit of time and `N₁` the entropy power of the noise. -/
theorem HasCapacityPerTime.entropyPowerOf_mul_exp_add_le_of_additiveNoise
    (hZ : ∀ k, Measurable (Z k)) (hq : HasBlockDensities Z prob q)
    (hqint : ∀ n, Integrable fun x ↦ negMulLog (q n x)) (hH : HasDiffEntropyRate q H)
    (h₂ : ∀ k, Integrable (fun ω ↦ Z k ω ^ 2) prob) {P₁ P₂ W C₁ C₂ : ℝ} (hP₁ : 0 ≤ P₁)
    (hP : P₁ ≤ P₂) (hW : 0 < W)
    (hC₁ : HasCapacityPerTime (fun n ↦ additiveNoiseKernel (prob.map (sampleBlock Z n)))
      (fun n ↦ powerConstraint n P₁) W C₁)
    (hC₂ : HasCapacityPerTime (fun n ↦ additiveNoiseKernel (prob.map (sampleBlock Z n)))
      (fun n ↦ powerConstraint n P₂) W C₂) :
    entropyPowerOf H * exp (C₁ / W) + (P₂ - P₁) ≤ entropyPowerOf H * exp (C₂ / W) := by
  have hqd := HasBlockDensities.isProbDensity hZ hq
  have hsec := HasBlockDensities.integrable_and_integral_sum_sq hZ hq h₂
  have hEP : Tendsto (fun n ↦ entropyPower (q n)) atTop (𝓝 (entropyPowerOf H)) :=
    ((show Continuous entropyPowerOf by unfold entropyPowerOf; fun_prop).tendsto H).comp hH
  have hfl : Tendsto (fun T : ℝ ↦ ⌊2 * W * T⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop (by positivity))
  have hEP' := hEP.comp hfl
  have h1 := (hEP'.mul ((Real.continuous_exp.tendsto _).comp
    (hC₁.tendsto_toReal_div hW))).add_const (P₂ - P₁)
  have h2 := hEP'.mul ((Real.continuous_exp.tendsto _).comp (hC₂.tendsto_toReal_div hW))
  refine le_of_tendsto_of_tendsto h1 h2 ((hfl.eventually_ge_atTop 1).mono fun T hT ↦ ?_)
  simp only [Function.comp_apply]
  rw [(hq _).2.2]
  exact entropyPower_mul_exp_channelCapacity_add_le hT (hqd _) (hqint _) (hsec _).1 hP₁ hP

/-- For a white Gaussian input of power `P > 0`, `P exp (2 j) ≤ N₁ exp (C / W)`, with `j` the lower
limit of the information per sample between the noise and the noise plus independent white Gaussian
noise of power `P`, `C` the capacity per unit of time and `N₁` the entropy power of the noise: the
received signal of the white Gaussian input has the entropy `(n/2) log 2πeP + I` per block, and the
rate `H(y) - H(n)` of that input is at most the capacity. -/
theorem HasCapacityPerTime.mul_exp_liminf_le_of_additiveNoise (hZ : ∀ k, Measurable (Z k))
    (hq : HasBlockDensities Z prob q) (hqint : ∀ n, Integrable fun x ↦ negMulLog (q n x))
    (hH : HasDiffEntropyRate q H) (h₂ : ∀ k, Integrable (fun ω ↦ Z k ω ^ 2) prob)
    {P W C : ℝ} (hP : 0 < P) (hW : 0 < W)
    (hC : HasCapacityPerTime (fun n ↦ additiveNoiseKernel (prob.map (sampleBlock Z n)))
      (fun n ↦ powerConstraint n P) W C) :
    P * exp (2 * liminf (fun n : ℕ ↦ (mutualInfoMeasure (prob.map (sampleBlock Z n) ⊗ₘ
      additiveNoiseKernel (whiteNoise n P))).toReal / n) atTop) ≤
        entropyPowerOf H * exp (C / W) := by
  have hqd := HasBlockDensities.isProbDensity hZ hq
  have hsec := HasBlockDensities.integrable_and_integral_sum_sq hZ hq h₂
  set a : ℕ → ℝ := fun n ↦ (mutualInfoMeasure (prob.map (sampleBlock Z n) ⊗ₘ
    additiveNoiseKernel (whiteNoise n P))).toReal / n
  set β := 1 / 2 * (C / W) - 1 / 2 * log (2 * π * exp 1 * P) + H
  have hfl : Tendsto (fun T : ℝ ↦ ⌊2 * W * T⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop (by positivity))
  set b : ℝ → ℝ := fun T ↦ 1 / 2 * (2 / (⌊2 * W * T⌋₊ : ℝ) *
    (channelCapacity (additiveNoiseKernel (prob.map (sampleBlock Z ⌊2 * W * T⌋₊)))
      (powerConstraint ⌊2 * W * T⌋₊ P)).toReal) - 1 / 2 * log (2 * π * exp 1 * P) +
      diffEntropy (q ⌊2 * W * T⌋₊) / ⌊2 * W * T⌋₊
  have hb : Tendsto b atTop (𝓝 β) :=
    (((hC.tendsto_toReal_div hW).const_mul (1 / 2)).sub_const _).add (hH.comp hfl)
  have hab : ∀ T, 1 ≤ ⌊2 * W * T⌋₊ → a ⌊2 * W * T⌋₊ ≤ b T := fun T hT ↦ by
    set m := ⌊2 * W * T⌋₊
    have hm : (0 : ℝ) < m := by exact_mod_cast hT
    have h := toReal_mutualInfoMeasure_withDensity_whiteNoise_le hT (hqd m) (hqint m) (hsec m).1 hP
    rw [← (hq m).2.2] at h
    simp only [a, b]
    rw [div_le_iff₀ hm]
    have e : (1 / 2 * (2 / (m : ℝ) * (channelCapacity (additiveNoiseKernel
        (prob.map (sampleBlock Z m))) (powerConstraint m P)).toReal) -
        1 / 2 * log (2 * π * exp 1 * P) + diffEntropy (q m) / m) * m =
        (channelCapacity (additiveNoiseKernel (prob.map (sampleBlock Z m)))
          (powerConstraint m P)).toReal + diffEntropy (q m) - m / 2 * log (2 * π * exp 1 * P) := by
      field_simp
      ring
    rw [e]
    exact h
  have hbdd : IsBoundedUnder (· ≥ ·) atTop a :=
    ⟨0, eventually_map.2 (Eventually.of_forall fun n ↦
      div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))⟩
  have hL : liminf a atTop ≤ β := by
    refine le_of_forall_pos_le_add fun ε hε ↦ liminf_le_of_frequently_le ?_ hbdd
    refine frequently_atTop.2 fun N₀ ↦ ?_
    obtain ⟨T, hT1, hT2⟩ := ((hfl.eventually_ge_atTop (max N₀ 1)).and
      ((tendsto_order.1 hb).2 _ (lt_add_of_pos_right β hε))).exists
    exact ⟨⌊2 * W * T⌋₊, (le_max_left _ _).trans hT1,
      (hab T ((le_max_right _ _).trans hT1)).trans hT2.le⟩
  calc P * exp (2 * liminf a atTop) ≤ P * exp (2 * β) := by gcongr
    _ = entropyPowerOf H * exp (C / W) := by
      simp only [β, entropyPowerOf]
      rw [show 2 * (1 / 2 * (C / W) - 1 / 2 * log (2 * π * exp 1 * P) + H) =
        C / W + 2 * H - log (2 * π * exp 1 * P) by ring, exp_sub, exp_log (by positivity),
        exp_add]
      field_simp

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

/-- The real numbers `ν` with `e^{2πiν} = z` form a countable set. -/
private theorem countable_setOf_cexp_eq (z : ℂ) :
    {ν : ℝ | Complex.exp (2 * π * ν * Complex.I) = z}.Countable := by
  rcases Set.eq_empty_or_nonempty {ν : ℝ | Complex.exp (2 * π * ν * Complex.I) = z} with h | ⟨ν₀, hν₀⟩
  · rw [h]; exact Set.countable_empty
  refine (Set.countable_range fun m : ℤ ↦ ν₀ + m).mono fun ν hν ↦ ?_
  simp only [Set.mem_ofPred_eq] at hν hν₀
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hν.trans hν₀.symm)
  refine ⟨m, ?_⟩
  have := congrArg Complex.im hm
  simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.intCast_re,
    Complex.intCast_im, Complex.mul_re] at this
  have hπ : (0 : ℝ) < π := pi_pos
  simp only [mul_zero, zero_mul, sub_zero, add_zero, mul_one] at this
  nlinarith [this]

/-- A nonzero trigonometric polynomial `∑ₖ xₖ e^{2πikν}` vanishes on a countable set. -/
private theorem countable_trig_zero {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) :
    {ν : ℝ | ∑ k : Fin n, x k * cos (2 * π * k * ν) = 0 ∧
      ∑ k : Fin n, x k * sin (2 * π * k * ν) = 0}.Countable := by
  set p : Polynomial ℂ := ∑ k : Fin n, Polynomial.C (x k : ℂ) * Polynomial.X ^ (k : ℕ)
  have hcoeff : ∀ k : Fin n, p.coeff k = x k := fun k ↦ by
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single k (fun j _ hj ↦ by
      rw [ite_eq_right_iff]; intro h; exact absurd (Fin.ext h.symm) hj) (by simp)]
    simp
  have hp0 : p ≠ 0 := fun h ↦ hx (funext fun k ↦ by
    have := hcoeff k
    rw [h, Polynomial.coeff_zero] at this
    exact_mod_cast this.symm)
  refine ((p.roots.toFinset.countable_toSet).biUnion fun z _ ↦ countable_setOf_cexp_eq z).mono
    fun ν hν ↦ ?_
  simp only [Set.mem_ofPred_eq] at hν
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset,
    exists_prop]
  refine ⟨_, (Polynomial.mem_roots hp0).2 ?_, rfl⟩
  simp only [Polynomial.IsRoot, p, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have he : ∀ k : Fin n, Complex.exp (2 * π * ν * Complex.I) ^ (k : ℕ) =
      (cos (2 * π * k * ν) : ℂ) + (sin (2 * π * k * ν) : ℂ) * Complex.I := fun k ↦ by
    rw [← Complex.exp_natCast_mul, show ((k : ℕ) : ℂ) * (2 * π * ν * Complex.I) =
      ((2 * π * k * ν : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp_rw [he, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
  have h1 : ∑ k : Fin n, (x k : ℂ) * (cos (2 * π * k * ν) : ℂ) = 0 := by
    exact_mod_cast hν.1
  have h2 : ∑ k : Fin n, (x k : ℂ) * (sin (2 * π * k * ν) : ℂ) = 0 := by
    exact_mod_cast hν.2
  rw [h1, h2]
  simp

/-- For an integrable spectral density, nonnegative and positive almost everywhere, the
covariance matrices are positive definite. -/
theorem posDef_spectralToeplitz {S : ℝ → ℝ} (hS₀ : ∀ ν, 0 ≤ S ν)
    (hSpos : ∀ᵐ ν ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))), 0 < S ν)
    (hS : IntervalIntegrable S volume (-1 / 2) (1 / 2)) (n : ℕ) :
    (spectralToeplitz S n).PosDef := by
  have hint : ∀ k : ℤ, IntervalIntegrable (fun ν ↦ S ν * cos (2 * π * k * ν)) volume
      (-1 / 2) (1 / 2) := fun k ↦ hS.mul_continuousOn (by fun_prop : Continuous _).continuousOn
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.IsHermitian.ext fun i j ↦ ?_, fun x hx ↦ ?_⟩
  · rw [star_trivial]
    simp only [spectralToeplitz, spectralCovariance]
    refine intervalIntegral.integral_congr fun ν _ ↦ ?_
    rw [← cos_neg]
    congr 2
    push_cast
    ring
  set A : ℝ → ℝ := fun ν ↦ ∑ k : Fin n, x k * cos (2 * π * k * ν)
  set B : ℝ → ℝ := fun ν ↦ ∑ k : Fin n, x k * sin (2 * π * k * ν)
  have hQ : ∀ ν, ∑ i : Fin n, ∑ j : Fin n, x i * x j * (S ν * cos (2 * π * ((i : ℤ) - j : ℤ) * ν)) =
      S ν * (A ν ^ 2 + B ν ^ 2) := fun ν ↦ by
    have h1 : A ν ^ 2 + B ν ^ 2 = ∑ i : Fin n, ∑ j : Fin n,
        x i * x j * cos (2 * π * ((i : ℤ) - j : ℤ) * ν) := by
      simp only [A, B, sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast
      rw [show 2 * π * ((i : ℝ) - j) * ν = 2 * π * i * ν - 2 * π * j * ν by ring, cos_sub]
      ring
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hdot : dotProduct (star x) ((spectralToeplitz S n).mulVec x) =
      ∫ ν in (-1 / 2 : ℝ)..(1 / 2), S ν * (A ν ^ 2 + B ν ^ 2) := by
    have hij : ∀ i j : Fin n, IntervalIntegrable (fun ν ↦ x i * x j *
        (S ν * cos (2 * π * ((i : ℤ) - j : ℤ) * ν))) volume (-1 / 2) (1 / 2) :=
      fun i j ↦ (hint _).const_mul _
    have hi : ∀ i : Fin n, IntervalIntegrable (fun ν ↦ ∑ j : Fin n, x i * x j *
        (S ν * cos (2 * π * ((i : ℤ) - j : ℤ) * ν))) volume (-1 / 2) (1 / 2) := fun i ↦ by
      have h := IntervalIntegrable.sum (Finset.univ : Finset (Fin n))
        (f := fun j ν ↦ x i * x j * (S ν * cos (2 * π * ((i : ℤ) - j : ℤ) * ν)))
        fun j _ ↦ hij i j
      rwa [Finset.sum_fn] at h
    simp_rw [← hQ]
    rw [intervalIntegral.integral_finsetSum fun i _ ↦ hi i]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun j _ ↦ hij i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, spectralToeplitz, spectralCovariance]
    ring
  rw [hdot]
  have hf0 : ∀ ν, 0 ≤ S ν * (A ν ^ 2 + B ν ^ 2) := fun ν ↦
    mul_nonneg (hS₀ ν) (by positivity)
  have hfi : IntervalIntegrable (fun ν ↦ S ν * (A ν ^ 2 + B ν ^ 2)) volume (-1 / 2) (1 / 2) :=
    hS.mul_continuousOn (by fun_prop : Continuous fun ν ↦ A ν ^ 2 + B ν ^ 2).continuousOn
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' (ae_of_all _ hf0) hfi]
  refine ⟨by norm_num, ?_⟩
  -- the support has full measure in `(-1/2, 1/2]`
  have hbad : volume {ν | ν ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2) ∧ ¬ 0 < S ν} = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioc] at hSpos
    rw [ae_iff] at hSpos
    refine measure_mono_null (fun ν hν ↦ ?_) hSpos
    simp only [Set.mem_ofPred_eq, not_imp] at hν ⊢
    exact hν
  have hZ := (countable_trig_zero hx).measure_zero volume
  refine pos_iff_ne_zero.2 fun h0 ↦ ?_
  have hsub : Set.Ioc (-1 / 2 : ℝ) (1 / 2) ⊆
      (Function.support (fun ν ↦ S ν * (A ν ^ 2 + B ν ^ 2)) ∩ Set.Ioc (-1 / 2) (1 / 2)) ∪
        {ν | ν ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2) ∧ ¬ 0 < S ν} ∪
        {ν : ℝ | A ν = 0 ∧ B ν = 0} := by
    intro ν hν
    by_cases hS' : 0 < S ν
    · by_cases hAB : A ν = 0 ∧ B ν = 0
      · exact Or.inr hAB
      · refine Or.inl (Or.inl ⟨?_, hν⟩)
        have : 0 < A ν ^ 2 + B ν ^ 2 := by
          rcases not_and_or.1 hAB with h | h
          · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; positivity
          · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; positivity
        exact (mul_pos hS' this).ne'
    · exact Or.inl (Or.inr ⟨hν, hS'⟩)
  have := measure_mono_null hsub (measure_union_null (measure_union_null h0 hbad) hZ)
  simp at this
  norm_num at this

/-- **The entropy of a Gaussian sequence with a spectral density** (Szegő 1920; Kolmogorov 1941).
The centred Gaussian densities with the covariance matrices of a spectral density `S`, even (the
power spectrum of a real sequence), nonnegative, positive almost everywhere and integrable, with
`log S` integrable, have the entropy `(1/2) log 2πe + (1/2) ∫_{-1/2}^{1/2} log S` per sample. The
covariances `∫ S(ν) cos 2πkν dν` see only the even part of `S`, and `∫ log S` sees all of it, hence
the evenness. -/
theorem hasDiffEntropyRate_gaussianDensity_spectralToeplitz {S : ℝ → ℝ} (hS₀ : ∀ ν, 0 ≤ S ν)
    (hSpos : ∀ᵐ ν ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))), 0 < S ν)
    (hSeven : ∀ ν, S (-ν) = S ν) (hS : IntervalIntegrable S volume (-1 / 2) (1 / 2))
    (hlog : IntervalIntegrable (fun ν ↦ log (S ν)) volume (-1 / 2) (1 / 2)) :
    HasDiffEntropyRate (fun n ↦ gaussianDensity (spectralToeplitz S n)⁻¹)
      (1 / 2 * log (2 * π * exp 1) + 1 / 2 * ∫ ν in (-1 / 2 : ℝ)..(1 / 2), log (S ν)) :=
  hasDiffEntropyRate_gaussianDensity_toeplitz hS₀ hSpos hSeven hS hlog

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
