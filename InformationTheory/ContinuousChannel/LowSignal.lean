module

public import InformationTheory.ContinuousChannel.AdditiveNoise
public import InformationTheory.Differential.ChangeOfVariables
public import InformationTheory.EntropyPower.SmallSignal
public import InformationTheory.RateDistortion.IndependentSamples
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! # Strong white Gaussian noise added to a random vector

Let `Z` be a random vector of `ℝⁿ` with law `ν` and finite power, and `x` independent white
Gaussian noise of power `P`. As `P → ∞` the sum `Z + x` is approximately white noise, in the sense
of its entropy power: it is `P + n⁻¹ ∑ᵢ Var(Zᵢ) + o(1)`. The information between `Z` and `Z + x` is
`(n/2) log (N̄ / P)`, with `N̄` the entropy power of `Z + x`, so that `P I(Z; Z + x)` tends to
`(1/2) ∑ᵢ Var(Zᵢ)`: the information at low signal-to-noise ratio is half the ratio (Guo, Shamai and
Verdú 2005). Both follow by the scaling `Z + √P G = √P (G + Z / √P)` from the entropy power of white
noise plus a small signal.

For a sequence of samples, the information per sample is a limit over blocks of increasing length
for a fixed `P`, and `P` tends to infinity afterwards. Two kinds of sequences are treated.

* Independent samples of one law: the information of a block of `n` samples is `n` times that of one
  sample.
* Gaussian samples with a spectral density `S`: adding the noise adds the constant `P` to the
  spectral density, so the information per sample tends to `(1/2) ∫ log (1 + S / P)` (Szegő's limit
  theorem), and `P log (1 + S / P) ≤ S` tends to `S` as `P → ∞`.

## Main statements

* `InformationTheory.entropyPower_integral_whiteNoiseDensity`: the scaling.
* `InformationTheory.tendsto_entropyPower_integral_whiteNoiseDensity_sub`: the entropy power of
  `Z + x` exceeds `P` by the variance per coordinate of `Z`, in the limit `P → ∞`.
* `InformationTheory.toReal_mutualInfoMeasure_whiteNoise_eq_log_entropyPower`,
  `InformationTheory.tendsto_mul_toReal_mutualInfoMeasure_whiteNoise`: the information.
* `InformationTheory.mutualInfoMeasure_pi_whiteNoise`,
  `InformationTheory.tendsto_mul_liminf_mutualInfoMeasure_of_iIndepFun`: independent samples.
* `InformationTheory.spectralToeplitz_add_const`,
  `InformationTheory.integral_whiteNoiseDensity_gaussianDensity`,
  `InformationTheory.tendsto_mutualInfoMeasure_whiteNoise_div_of_spectralToeplitz`,
  `InformationTheory.tendsto_mul_liminf_mutualInfoMeasure_of_spectralToeplitz`: Gaussian samples
  with a spectral density.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

namespace InformationTheory

variable {n : ℕ}

section Vector

/-- The density of white Gaussian noise of power `P` in terms of that of power `1`. -/
theorem whiteNoiseDensity_eq_smul {P : ℝ} (hP : 0 < P) (y : Fin n → ℝ) :
    whiteNoiseDensity P y = whiteNoiseDensity 1 ((√P)⁻¹ • y) / √P ^ n := by
  have h1 : ∀ t : ℝ, gaussianPDFReal 0 P.toNNReal t =
      gaussianPDFReal 0 (1 : ℝ).toNNReal ((√P)⁻¹ * t) / √P := fun t ↦ by
    have hs : √P ≠ 0 := (sqrt_pos.2 hP).ne'
    simp only [gaussianPDFReal, Real.coe_toNNReal _ hP.le, Real.coe_toNNReal _ zero_le_one]
    rw [sqrt_mul (by positivity) P, mul_one, mul_one, sub_zero, sub_zero, mul_pow, inv_pow,
      sq_sqrt hP.le, mul_inv]
    have : -(P⁻¹ * t ^ 2) / 2 = -t ^ 2 / (2 * P) := by field_simp
    rw [this]
    field_simp
  simp only [whiteNoiseDensity, Pi.smul_apply, smul_eq_mul]
  rw [Finset.prod_congr rfl fun i _ ↦ h1 (y i), Finset.prod_div_distrib]
  simp

variable (ν : Measure (Fin n → ℝ))

/-- The density of `Z + √P G` in terms of that of `G + Z / √P`. -/
theorem integral_whiteNoiseDensity_eq_smul {P : ℝ} (hP : 0 < P) (y : Fin n → ℝ) :
    ∫ s, whiteNoiseDensity P (y - s) ∂ν =
      (∫ s, ∏ i, gaussianPDFReal 0 (1 : ℝ).toNNReal (((√P)⁻¹ • y) i - √P⁻¹ * s i) ∂ν) / √P ^ n := by
  simp_rw [whiteNoiseDensity_eq_smul hP (y - _)]
  rw [integral_div]
  simp only [whiteNoiseDensity, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sqrt_inv, mul_sub]

variable [IsProbabilityMeasure ν]

/-- White Gaussian noise of power `P` added to `Z` has `P` times the entropy power of white Gaussian
noise of power `1` added to `Z / √P`. -/
theorem entropyPower_integral_whiteNoiseDensity (hn : 0 < n)
    (h₂ : ∀ i, Integrable (fun s ↦ s i ^ 2) ν) {P : ℝ} (hP : 0 < P) :
    entropyPower (fun y ↦ ∫ s, whiteNoiseDensity P (y - s) ∂ν) =
      P * entropyPower (fun x ↦ ∫ s, ∏ i, gaussianPDFReal 0 (1 : ℝ).toNNReal
        (x i - √P⁻¹ * s i) ∂ν) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hs : 0 < √P := sqrt_pos.2 hP
  set g : (Fin n → ℝ) → ℝ := fun x ↦ ∫ s, ∏ i, gaussianPDFReal 0 (1 : ℝ).toNNReal
    (x i - √P⁻¹ * s i) ∂ν with hg
  have hgm : g = mixtureDensity (whiteNoiseDensity 1) (fun s ↦ √P⁻¹ • s) ν := rfl
  have hσ : Measurable fun s : Fin n → ℝ ↦ √P⁻¹ • s := measurable_const_smul _
  have hgp : IsProbDensity g := by
    rw [hgm]; exact isProbDensity_mixtureDensity hσ one_pos
  have hgint : Integrable fun x ↦ negMulLog (g x) := by
    rw [hgm]
    refine integrable_negMulLog_mixtureDensity hσ one_pos fun i ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
    exact (h₂ i).const_mul _
  set a : Matrix (Fin n) (Fin n) ℝ := √P • 1 with ha
  have hdet : a.det = √P ^ n := by simp [ha]
  have hainv : a⁻¹ = (√P)⁻¹ • 1 := by
    refine Matrix.inv_eq_right_inv ?_
    rw [ha, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hs.ne',
      one_smul]
  have hlin := diffEntropy_linear (a := a) (by rw [hdet]; positivity) hgp hgint
  have hf : (fun y ↦ ∫ s, whiteNoiseDensity P (y - s) ∂ν) =
      fun y ↦ g (Matrix.vecMul y a⁻¹) / |a.det| := by
    funext y
    rw [integral_whiteNoiseDensity_eq_smul ν hP, hdet, abs_of_pos (by positivity), hainv,
      Matrix.vecMul_smul, Matrix.vecMul_one]
  rw [hf, entropyPower, hlin, hdet, abs_of_pos (by positivity), log_pow, entropyPower,
    entropyPowerOf, entropyPowerOf, add_div, mul_add, exp_add, mul_div_cancel_left₀ _ hn',
    log_sqrt hP.le, mul_div_cancel₀ _ two_ne_zero, exp_log hP]
  ring

/-- White Gaussian noise of power `P` added to a random vector `Z` of finite power has the entropy
power `P + n⁻¹ ∑ᵢ Var(Zᵢ) + o(1)` as `P → ∞`: the sum is approximately white noise. -/
theorem tendsto_entropyPower_integral_whiteNoiseDensity_sub (hn : 0 < n)
    (h₂ : ∀ i, Integrable (fun s ↦ s i ^ 2) ν) :
    Tendsto (fun P : ℝ ↦ entropyPower (fun y ↦ ∫ s, whiteNoiseDensity P (y - s) ∂ν) - P) atTop
      (𝓝 ((∑ i, variance (fun s ↦ s i) ν) / n)) := by
  have h := (tendsto_entropyPower_gaussian_add_sub_div hn one_pos ν
    (integrable_finsetSum _ fun i _ ↦ h₂ i)).comp tendsto_inv_atTop_nhdsGT_zero
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with P hP
  rw [entropyPower_integral_whiteNoiseDensity ν hn h₂ hP]
  simp only [Function.comp_apply, div_inv_eq_mul]
  ring

/-- The information between `Z` and `Z + x`, for `x` white Gaussian noise of power `P`, is
`(n/2) log (N̄ / P)`, with `N̄` the entropy power of `Z + x`. -/
theorem toReal_mutualInfoMeasure_whiteNoise_eq_log_entropyPower (hn : 0 < n)
    (h₂ : ∀ i, Integrable (fun s ↦ s i ^ 2) ν) {P : ℝ} (hP : 0 < P) :
    (mutualInfoMeasure (ν ⊗ₘ additiveNoiseKernel (whiteNoise n P))).toReal =
      n / 2 * log (entropyPower (fun y ↦ ∫ s, whiteNoiseDensity P (y - s) ∂ν) / P) := by
  have hr : Integrable fun y ↦ negMulLog (∫ s, whiteNoiseDensity P (y - s) ∂ν) :=
    integrable_negMulLog_mixtureDensity (σ := fun s ↦ s) (ρ := ν) measurable_id hP h₂
  have hE : 0 < entropyPower (fun y ↦ ∫ s, whiteNoiseDensity P (y - s) ∂ν) := entropyPowerOf_pos _
  rw [whiteNoise_eq_withDensity_whiteNoiseDensity hP,
    toReal_mutualInfoMeasure_compProd_additiveNoiseKernel ν (isProbDensity_whiteNoiseDensity hP)
      (diffEntropy_whiteNoiseDensity hP).1 hr, diffEntropy_eq_log_entropyPower hn,
    diffEntropy_eq_log_entropyPower hn (whiteNoiseDensity P), entropyPower_whiteNoiseDensity hn hP,
    log_mul (by positivity) hE.ne', log_mul (by positivity) hP.ne', log_div hE.ne' hP.ne']
  ring

/-- **The information at low signal-to-noise ratio.** For a random vector `Z` of finite power and
independent white Gaussian noise `x` of power `P`, `P I(Z; Z + x) → (1/2) ∑ᵢ Var(Zᵢ)` as
`P → ∞`. -/
theorem tendsto_mul_toReal_mutualInfoMeasure_whiteNoise (hn : 0 < n)
    (h₂ : ∀ i, Integrable (fun s ↦ s i ^ 2) ν) :
    Tendsto (fun P : ℝ ↦
      P * (mutualInfoMeasure (ν ⊗ₘ additiveNoiseKernel (whiteNoise n P))).toReal) atTop
      (𝓝 ((∑ i, variance (fun s ↦ s i) ν) / 2)) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set E : ℝ → ℝ := fun P ↦ entropyPower (fun y ↦ ∫ s, whiteNoiseDensity P (y - s) ∂ν)
  have hE := tendsto_entropyPower_integral_whiteNoiseDensity_sub ν hn h₂
  have hd : Tendsto (fun P ↦ P * ((E P - P) / P)) atTop
      (𝓝 ((∑ i, variance (fun s ↦ s i) ν) / n)) := by
    refine hE.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with P hP
    rw [mul_div_cancel₀ _ hP.ne']
  have h := (tendsto_mul_log_one_add_of_tendsto hd).const_mul (n / 2 : ℝ)
  rw [show (n / 2 : ℝ) * ((∑ i, variance (fun s ↦ s i) ν) / n) =
    (∑ i, variance (fun s ↦ s i) ν) / 2 by field_simp] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with P hP
  rw [toReal_mutualInfoMeasure_whiteNoise_eq_log_entropyPower ν hn h₂ hP,
    show 1 + (E P - P) / P = E P / P by field_simp; ring]
  ring

end Vector

section Independent

variable {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
  {Z : ℤ → Ω → ℝ}

/-- For independent samples of one law `μ`, the information between a block of `n` samples and the
block plus white Gaussian noise is `n` times that of one sample. -/
theorem mutualInfoMeasure_pi_whiteNoise (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) (P : ℝ) :
    mutualInfoMeasure (Measure.pi (fun _ : Fin n ↦ μ) ⊗ₘ additiveNoiseKernel (whiteNoise n P)) =
      n * mutualInfoMeasure (Measure.pi (fun _ : Fin 1 ↦ μ) ⊗ₘ
        additiveNoiseKernel (whiteNoise 1 P)) := by
  rw [mutualInfoMeasure_pi_compProd μ _ _
      (isMemorylessKernel_additiveNoiseKernel_whiteNoise n P),
    mutualInfoMeasure_pi_compProd μ _ _ (isMemorylessKernel_additiveNoiseKernel_whiteNoise 1 P)]
  simp

/-- The law of a block of independent samples of one law is the product law. -/
theorem map_sampleBlock_eq_pi_of_iIndepFun (hZ : ∀ k, Measurable (Z k))
    (hind : iIndepFun Z prob) (hident : ∀ k, IdentDistrib (Z k) (Z 0) prob prob) (n : ℕ) :
    prob.map (sampleBlock Z n) = Measure.pi fun _ : Fin n ↦ prob.map (Z 0) := by
  have hinj : Function.Injective fun i : Fin n ↦ ((i : ℕ) : ℤ) := fun i j h ↦ by
    simpa [Fin.ext_iff] using h
  have h := (iIndepFun_iff_map_fun_eq_pi_map fun i : Fin n ↦
    (hZ ((i : ℕ) : ℤ)).aemeasurable).1 (hind.precomp hinj)
  simp_rw [(hident _).map_eq] at h
  exact h

/-- For independent samples of one law of finite variance, the information per sample `j(P)` between
the samples and the samples plus independent white Gaussian noise of power `P` satisfies
`P j(P) → Var(Z₀) / 2` as `P → ∞`. -/
theorem tendsto_mul_liminf_mutualInfoMeasure_of_iIndepFun (hZ : ∀ k, Measurable (Z k))
    (hind : iIndepFun Z prob) (hident : ∀ k, IdentDistrib (Z k) (Z 0) prob prob)
    (h₂ : Integrable (fun ω ↦ Z 0 ω ^ 2) prob) :
    Tendsto (fun P : ℝ ↦ P * liminf (fun n : ℕ ↦ (mutualInfoMeasure
      (prob.map (sampleBlock Z n) ⊗ₘ additiveNoiseKernel (whiteNoise n P))).toReal / n) atTop)
      atTop (𝓝 (variance (Z 0) prob / 2)) := by
  set μ := prob.map (Z 0) with hμ
  have hμp : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hZ 0).aemeasurable).2 inferInstance
  have hsq : Integrable (fun t : ℝ ↦ t ^ 2) μ :=
    (integrable_map_measure (by fun_prop) (hZ 0).aemeasurable).2 h₂
  have hmp : ∀ i : Fin 1, MeasurePreserving (fun x : Fin 1 → ℝ ↦ x i)
      (Measure.pi fun _ : Fin 1 ↦ μ) μ := fun i ↦ measurePreserving_eval _ i
  have h := tendsto_mul_toReal_mutualInfoMeasure_whiteNoise (Measure.pi fun _ : Fin 1 ↦ μ) one_pos
    fun i ↦ (hmp i).integrable_comp_of_integrable hsq
  have hvar : ∑ i : Fin 1, variance (fun x : Fin 1 → ℝ ↦ x i) (Measure.pi fun _ : Fin 1 ↦ μ) =
      variance (Z 0) prob := by
    rw [Fin.sum_univ_one]
    have h1 := variance_map (X := id) (μ := prob) (Y := Z 0) aemeasurable_id (hZ 0).aemeasurable
    have h2 := variance_map (X := id) (μ := Measure.pi fun _ : Fin 1 ↦ μ)
      (Y := fun x : Fin 1 → ℝ ↦ x 0) aemeasurable_id (hmp 0).measurable.aemeasurable
    rw [(hmp 0).map_eq] at h2
    exact h2.symm.trans h1
  rw [hvar] at h
  refine h.congr fun P ↦ ?_
  congr 1
  refine (Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)).symm
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [map_sampleBlock_eq_pi_of_iIndepFun hZ hind hident, mutualInfoMeasure_pi_whiteNoise μ n P,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_div_cancel_left₀ _ hn']

end Independent

section Spectral

/-- `∫ cos 2πkν dν` over a period is `1` for `k = 0` and `0` for the other integers. -/
private theorem integral_cos_two_pi_mul (k : ℤ) :
    ∫ ν in (-1 / 2 : ℝ)..(1 / 2), cos (2 * π * k * ν) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk
    simp
    norm_num
  · have hc : (2 * π * k : ℝ) ≠ 0 := by
      have : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      positivity
    rw [intervalIntegral.integral_comp_mul_left (fun x ↦ cos x) hc, integral_cos,
      show 2 * π * k * (1 / 2) = k * π by ring, show 2 * π * k * (-1 / 2) = -(k * π) by ring,
      sin_neg, sin_int_mul_pi]
    simp

/-- Adding the constant `P` to a spectral density adds `P` to the variances and changes no other
covariance: independent white noise of power `P` is added to the samples. -/
theorem spectralToeplitz_add_const {S : ℝ → ℝ}
    (hS : IntervalIntegrable S volume (-1 / 2) (1 / 2)) (P : ℝ) (n : ℕ) :
    spectralToeplitz (fun ν ↦ S ν + P) n = spectralToeplitz S n + P • 1 := by
  ext i j
  have hc : Continuous fun ν : ℝ ↦ cos (2 * π * ((i : ℤ) - j : ℤ) * ν) := by fun_prop
  simp only [spectralToeplitz, spectralCovariance, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, add_mul]
  rw [intervalIntegral.integral_add (hS.mul_continuousOn hc.continuousOn)
    ((hc.const_mul P).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    integral_cos_two_pi_mul]
  congr 2
  simp [Matrix.one_apply, sub_eq_zero, Fin.ext_iff]

/-- White Gaussian noise of power `P` added to a centred Gaussian vector of covariance `A` gives the
centred Gaussian vector of covariance `A + P I`. -/
theorem integral_whiteNoiseDensity_gaussianDensity {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {P : ℝ} (hP : 0 < P) :
    (fun y ↦ ∫ x, whiteNoiseDensity P (y - x)
      ∂(volume.withDensity fun x ↦ ENNReal.ofReal (gaussianDensity A⁻¹ x))) =
      gaussianDensity (A + P • 1)⁻¹ := by
  have hg := isProbDensity_gaussianDensity hA.inv
  have hPI : (P⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := Matrix.PosDef.one.smul (inv_pos.2 hP)
  have hinv : (P⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = P • 1 := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hP.ne',
      one_smul]
  have h := convDensity_gaussianDensity hA.inv hPI
  rw [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hA.det_pos.ne'), hinv,
    gaussianDensity_inv_smul_one hP] at h
  rw [← h]
  funext y
  rw [integral_withDensity_ofReal hg.2.1.1.aemeasurable hg.1]
  rfl

variable {S : ℝ → ℝ}

/-- `log (1 + S / P)` is integrable when the spectral density `S` is and `P > 0`. -/
private theorem intervalIntegrable_log_one_add_div (hS₀ : ∀ ν, 0 ≤ S ν)
    (hS : IntervalIntegrable S volume (-1 / 2) (1 / 2)) {P : ℝ} (hP : 0 < P) :
    IntervalIntegrable (fun ν ↦ log (1 + S ν / P)) volume (-1 / 2) (1 / 2) := by
  refine (hS.div_const P).mono_fun ?_ (ae_of_all _ fun ν ↦ ?_)
  · have hm := hS.aestronglyMeasurable_restrict_uIoc.aemeasurable
    exact (measurable_log.comp_aemeasurable ((hm.div_const P).const_add 1)).aestronglyMeasurable
  · have h0 : 0 ≤ S ν / P := div_nonneg (hS₀ ν) hP.le
    simp only
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (log_nonneg (by linarith)),
      abs_of_nonneg h0]
    linarith [log_le_sub_one_of_pos (show 0 < 1 + S ν / P by linarith)]

/-- For Gaussian samples with a spectral density `S`, the information per sample between the samples
and the samples plus independent white Gaussian noise of power `P` tends to
`(1/2) ∫ log (1 + S / P)`: the entropy per sample of the sum, whose spectral density is `S + P`,
less that of the noise (Szegő's limit theorem). -/
theorem tendsto_mutualInfoMeasure_whiteNoise_div_of_spectralToeplitz (hS₀ : ∀ ν, 0 ≤ S ν)
    (hSpos : ∀ᵐ ν ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))), 0 < S ν)
    (hSeven : ∀ ν, S (-ν) = S ν) (hS : IntervalIntegrable S volume (-1 / 2) (1 / 2))
    {P : ℝ} (hP : 0 < P) :
    Tendsto (fun n : ℕ ↦ (mutualInfoMeasure
      ((volume.withDensity fun x ↦ ENNReal.ofReal (gaussianDensity (spectralToeplitz S n)⁻¹ x)) ⊗ₘ
        additiveNoiseKernel (whiteNoise n P))).toReal / n) atTop
      (𝓝 (1 / 2 * ∫ ν in (-1 / 2 : ℝ)..(1 / 2), log (1 + S ν / P))) := by
  have hlogeq : ∀ ν, log (S ν + P) = log P + log (1 + S ν / P) := fun ν ↦ by
    have h0 : 0 ≤ S ν / P := div_nonneg (hS₀ ν) hP.le
    rw [← log_mul hP.ne' (by linarith)]
    congr 1
    field_simp
    ring
  have hli := intervalIntegrable_log_one_add_div hS₀ hS hP
  have hrate := hasDiffEntropyRate_gaussianDensity_spectralToeplitz (S := fun ν ↦ S ν + P)
    (fun ν ↦ add_nonneg (hS₀ ν) hP.le) (ae_of_all _ fun ν ↦ add_pos_of_nonneg_of_pos (hS₀ ν) hP)
    (fun ν ↦ by simp only [hSeven]) (hS.add intervalIntegrable_const)
    (by simp_rw [hlogeq]; exact intervalIntegrable_const.add hli)
  have hw := hasDiffEntropyRate_prod_gaussianPDFReal hP
  have h := hrate.sub hw
  have hval : 1 / 2 * log (2 * π * exp 1) + 1 / 2 * (∫ ν in (-1 / 2 : ℝ)..(1 / 2), log (S ν + P)) -
      log √(2 * π * exp 1 * P) = 1 / 2 * ∫ ν in (-1 / 2 : ℝ)..(1 / 2), log (1 + S ν / P) := by
    simp_rw [hlogeq]
    rw [intervalIntegral.integral_add intervalIntegrable_const hli, intervalIntegral.integral_const,
      log_sqrt (by positivity), log_mul (by positivity) hP.ne', smul_eq_mul]
    ring
  rw [hval] at h
  refine h.congr fun n ↦ ?_
  have hA := posDef_spectralToeplitz hS₀ hSpos hS n
  have hp := (isProbDensity_gaussianDensity hA.inv).isProbabilityMeasure_withDensity
  have hAP : (spectralToeplitz S n + P • 1).PosDef := hA.add (Matrix.PosDef.one.smul hP)
  have hint : Integrable fun y ↦ negMulLog (∫ x, whiteNoiseDensity P (y - x) ∂(volume.withDensity
      fun x ↦ ENNReal.ofReal (gaussianDensity (spectralToeplitz S n)⁻¹ x))) := by
    simp_rw [congrFun (integral_whiteNoiseDensity_gaussianDensity hA hP)]
    exact integrable_negMulLog_gaussianDensity hAP.inv
  rw [whiteNoise_eq_withDensity_whiteNoiseDensity hP,
    toReal_mutualInfoMeasure_compProd_additiveNoiseKernel _ (isProbDensity_whiteNoiseDensity hP)
      (diffEntropy_whiteNoiseDensity hP).1 hint, integral_whiteNoiseDensity_gaussianDensity hA hP,
    ← spectralToeplitz_add_const hS, sub_div]
  rfl

/-- `P ∫ log (1 + S / P) → ∫ S` as `P → ∞`, by dominated convergence: `P log (1 + S / P)` lies
between `0` and `S` and tends to `S`. -/
theorem tendsto_mul_integral_log_one_add_div (hS₀ : ∀ ν, 0 ≤ S ν)
    (hS : IntervalIntegrable S volume (-1 / 2) (1 / 2)) :
    Tendsto (fun P : ℝ ↦ P * ∫ ν in (-1 / 2 : ℝ)..(1 / 2), log (1 + S ν / P)) atTop
      (𝓝 (∫ ν in (-1 / 2 : ℝ)..(1 / 2), S ν)) := by
  simp_rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence S ?_ ?_ hS
    (ae_of_all _ fun ν _ ↦ tendsto_mul_log_one_add_div_atTop (S ν))
  · filter_upwards [eventually_gt_atTop 0] with P hP
    have hi := (intervalIntegrable_log_one_add_div hS₀ hS hP).const_mul P
    exact hi.aestronglyMeasurable_restrict_uIoc
  · filter_upwards [eventually_gt_atTop 0] with P hP
    refine ae_of_all _ fun ν _ ↦ ?_
    have h0 : 0 ≤ S ν / P := div_nonneg (hS₀ ν) hP.le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hP.le (log_nonneg (by linarith)))]
    calc P * log (1 + S ν / P) ≤ P * (S ν / P) := by
          gcongr
          linarith [log_le_sub_one_of_pos (show 0 < 1 + S ν / P by linarith)]
      _ = S ν := mul_div_cancel₀ _ hP.ne'

/-- For Gaussian samples with a spectral density `S`, the information per sample `j(P)` between the
samples and the samples plus independent white Gaussian noise of power `P` satisfies
`P j(P) → (1/2) ∫ S` as `P → ∞`. -/
theorem tendsto_mul_liminf_mutualInfoMeasure_of_spectralToeplitz (hS₀ : ∀ ν, 0 ≤ S ν)
    (hSpos : ∀ᵐ ν ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))), 0 < S ν)
    (hSeven : ∀ ν, S (-ν) = S ν) (hS : IntervalIntegrable S volume (-1 / 2) (1 / 2)) :
    Tendsto (fun P : ℝ ↦ P * liminf (fun n : ℕ ↦ (mutualInfoMeasure
      ((volume.withDensity fun x ↦ ENNReal.ofReal (gaussianDensity (spectralToeplitz S n)⁻¹ x)) ⊗ₘ
        additiveNoiseKernel (whiteNoise n P))).toReal / n) atTop) atTop
      (𝓝 ((∫ ν in (-1 / 2 : ℝ)..(1 / 2), S ν) / 2)) := by
  refine ((tendsto_mul_integral_log_one_add_div hS₀ hS).div_const 2).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with P hP
  have h := tendsto_mutualInfoMeasure_whiteNoise_div_of_spectralToeplitz hS₀ hSpos hSeven hS hP
  rw [h.liminf_eq]
  ring

end Spectral

end InformationTheory
