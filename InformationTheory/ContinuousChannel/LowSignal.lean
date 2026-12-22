module

public import InformationTheory.ContinuousChannel.AdditiveNoise
public import InformationTheory.Differential.ChangeOfVariables
public import InformationTheory.EntropyPower.SmallSignal
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.MeasureTheory.Integral.Pi

/-! # Strong white Gaussian noise added to a random vector

Let `Z` be a random vector of `ℝⁿ` with law `ν` and finite power, and `x` independent white
Gaussian noise of power `P`. As `P → ∞` the sum `Z + x` is approximately white noise, in the sense
of its entropy power: it is `P + n⁻¹ ∑ᵢ Var(Zᵢ) + o(1)`. By the scaling
`Z + √P G = √P (G + Z / √P)` this is the entropy power of white noise plus a small signal.

For a sequence of samples, the entropy power per sample is a limit over blocks of increasing length
for a fixed `P`, and `P` tends to infinity afterwards. For two kinds of sequences the entropy power
of the sum, less `P`, still tends to the variance of the samples.

* Independent samples of one law: the entropy of a block of `n` samples is `n` times that of one
  sample, so the entropy power of a block is that of one sample.
* Gaussian samples with a spectral density `S`: adding the noise adds the constant `P` to the
  spectral density, so the entropy power per sample tends to `exp ∫ log (S + P)` (Szegő's limit
  theorem), and `exp ∫ log (S + P) - P` tends to `∫ S`.

The density of the sum is written `y ↦ ∫ φ_P(y - s) dν(s)`, with `φ_P` the density of the white
noise, or `y ↦ ∫ q(y - x) dγ_P(x)`, with `γ_P` the law of the white noise, when `Z` has a density
`q`; the two are equal (`integral_sub_whiteNoise_eq`).

## Main statements

* `InformationTheory.entropyPower_integral_whiteNoiseDensity`: the scaling.
* `InformationTheory.tendsto_entropyPower_integral_whiteNoiseDensity_sub`: the entropy power of
  `Z + x` exceeds `P` by the variance per coordinate of `Z`, in the limit `P → ∞`.
* `InformationTheory.entropyPower_integral_whiteNoiseDensity_pi`,
  `InformationTheory.tendsto_liminf_entropyPower_sub_of_iIndepFun`: independent samples.
* `InformationTheory.spectralToeplitz_add_const`,
  `InformationTheory.integral_whiteNoiseDensity_gaussianDensity`,
  `InformationTheory.tendsto_entropyPower_whiteNoise_of_spectralToeplitz`,
  `InformationTheory.tendsto_liminf_entropyPower_sub_of_spectralToeplitz`: Gaussian samples with a
  spectral density.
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

omit [IsProbabilityMeasure ν] in
/-- The density of the sum of a vector of density `q` and white Gaussian noise of power `P`, written
as a mean over the noise or as a mean over the vector. -/
theorem integral_sub_whiteNoise_eq {q : (Fin n → ℝ) → ℝ} (hqm : AEMeasurable q)
    (hq : ∀ x, 0 ≤ q x) {P : ℝ} (hP : 0 < P) :
    (fun y ↦ ∫ x, q (y - x) ∂(whiteNoise n P)) = fun y ↦ ∫ s, whiteNoiseDensity P (y - s)
      ∂(volume.withDensity fun x ↦ ENNReal.ofReal (q x)) := by
  funext y
  rw [integral_withDensity_ofReal hqm hq, whiteNoise_eq_withDensity_whiteNoiseDensity hP,
    integral_withDensity_ofReal (measurable_whiteNoiseDensity P).aemeasurable
      (isProbDensity_whiteNoiseDensity hP).1,
    ← integral_sub_left_eq_self (fun z ↦ whiteNoiseDensity P z * q (y - z)) volume y]
  simp only [sub_sub_cancel]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)

end Vector

section Independent

variable {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
  {Z : ℤ → Ω → ℝ}

/-- For independent samples of one law `μ`, the samples plus white Gaussian noise are independent
samples of one density, so that the entropy power of a block of `n` samples is that of one
sample. -/
theorem entropyPower_integral_whiteNoiseDensity_pi (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h₂ : Integrable (fun t ↦ t ^ 2) μ) {P : ℝ} (hP : 0 < P) (hn : 0 < n) :
    entropyPower (fun y ↦ ∫ s, whiteNoiseDensity P (y - s) ∂(Measure.pi fun _ : Fin n ↦ μ)) =
      entropyPower fun y ↦ ∫ s, whiteNoiseDensity P (y - s) ∂(Measure.pi fun _ : Fin 1 ↦ μ) := by
  set f : ℝ → ℝ := fun t ↦ ∫ s, gaussianPDFReal 0 P.toNNReal (t - s) ∂μ with hf
  -- the density of a block is the product of the densities of the samples
  have hprod : ∀ m : ℕ, (fun y : Fin m → ℝ ↦ ∫ s, whiteNoiseDensity P (y - s)
      ∂(Measure.pi fun _ : Fin m ↦ μ)) = fun y ↦ ∏ i, f (y i) := fun m ↦ by
    funext y
    exact integral_fintype_prod_eq_prod (μ := fun _ : Fin m ↦ μ)
      (fun i s ↦ gaussianPDFReal 0 P.toNNReal (y i - s))
  -- the density of one sample, on the line
  have he := volume_preserving_funUnique (Fin 1) ℝ
  have hemb := (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
  have h1 : (fun y : Fin 1 → ℝ ↦ ∏ i, f (y i)) = f ∘ MeasurableEquiv.funUnique (Fin 1) ℝ := by
    funext y
    simp
  have hmp : MeasurePreserving (fun x : Fin 1 → ℝ ↦ x 0) (Measure.pi fun _ : Fin 1 ↦ μ) μ :=
    measurePreserving_eval _ 0
  have hd := isProbDensity_mixtureDensity (σ := fun s : Fin 1 → ℝ ↦ s)
    (ρ := Measure.pi fun _ : Fin 1 ↦ μ) measurable_id hP
  have hdint := integrable_negMulLog_mixtureDensity (σ := fun s : Fin 1 → ℝ ↦ s)
    (ρ := Measure.pi fun _ : Fin 1 ↦ μ) measurable_id hP fun i ↦ by
      rw [Subsingleton.elim i 0]
      exact hmp.integrable_comp_of_integrable h₂
  have hmix : mixtureDensity (whiteNoiseDensity P) (fun s : Fin 1 → ℝ ↦ s)
      (Measure.pi fun _ : Fin 1 ↦ μ) = f ∘ MeasurableEquiv.funUnique (Fin 1) ℝ :=
    (hprod 1).trans h1
  rw [hmix] at hd hdint
  have hfd : IsProbDensity f :=
    ⟨fun t ↦ integral_nonneg fun s ↦ gaussianPDFReal_nonneg _ _ _,
      (he.integrable_comp_emb hemb).1 hd.2.1, by rw [← he.integral_comp hemb f]; exact hd.2.2⟩
  have hfint : Integrable fun t ↦ negMulLog (f t) :=
    (he.integrable_comp_emb hemb (g := fun t ↦ negMulLog (f t))).1 hdint
  have hE : ∀ m : ℕ, 0 < m → entropyPower (fun y : Fin m → ℝ ↦ ∏ i, f (y i)) =
      entropyPowerOf (diffEntropy f) := fun m hm ↦ by
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [entropyPower, diffEntropy_prod m hfd hfint, mul_div_cancel_left₀ _ hm']
  rw [hprod n, hprod 1, hE n hn, hE 1 one_pos]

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

/-- For independent samples of one law of finite variance, with block densities `q n`, plus
independent white Gaussian noise of power `P`, the entropy power per sample less `P` tends to
`Var(Z₀)` as `P → ∞`. -/
theorem tendsto_liminf_entropyPower_sub_of_iIndepFun {q : (n : ℕ) → (Fin n → ℝ) → ℝ}
    (hZ : ∀ k, Measurable (Z k)) (hind : iIndepFun Z prob)
    (hident : ∀ k, IdentDistrib (Z k) (Z 0) prob prob)
    (h₂ : Integrable (fun ω ↦ Z 0 ω ^ 2) prob) (hq : HasBlockDensities Z prob q) :
    Tendsto (fun P : ℝ ↦ liminf (fun n : ℕ ↦ entropyPower fun y ↦
      ∫ x, q n (y - x) ∂(whiteNoise n P)) atTop - P) atTop (𝓝 (variance (Z 0) prob)) := by
  set μ := prob.map (Z 0) with hμ
  have hμp : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hZ 0).aemeasurable).2 inferInstance
  have hsq : Integrable (fun t : ℝ ↦ t ^ 2) μ :=
    (integrable_map_measure (by fun_prop) (hZ 0).aemeasurable).2 h₂
  have hmp : ∀ i : Fin 1, MeasurePreserving (fun x : Fin 1 → ℝ ↦ x i)
      (Measure.pi fun _ : Fin 1 ↦ μ) μ := fun i ↦ measurePreserving_eval _ i
  have h := tendsto_entropyPower_integral_whiteNoiseDensity_sub (Measure.pi fun _ : Fin 1 ↦ μ)
    one_pos fun i ↦ (hmp i).integrable_comp_of_integrable hsq
  have hvar : (∑ i : Fin 1, variance (fun x : Fin 1 → ℝ ↦ x i) (Measure.pi fun _ : Fin 1 ↦ μ)) /
      (1 : ℕ) = variance (Z 0) prob := by
    rw [Fin.sum_univ_one, Nat.cast_one, div_one]
    have h1 := variance_map (X := id) (μ := prob) (Y := Z 0) aemeasurable_id (hZ 0).aemeasurable
    have h2 := variance_map (X := id) (μ := Measure.pi fun _ : Fin 1 ↦ μ)
      (Y := fun x : Fin 1 → ℝ ↦ x 0) aemeasurable_id (hmp 0).measurable.aemeasurable
    rw [(hmp 0).map_eq] at h2
    exact h2.symm.trans h1
  rw [hvar] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with P hP
  congr 1
  refine (Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)).symm
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [integral_sub_whiteNoise_eq (hq n).2.1 (hq n).1 hP, ← (hq n).2.2,
    map_sampleBlock_eq_pi_of_iIndepFun hZ hind hident,
    entropyPower_integral_whiteNoiseDensity_pi μ hsq hP hn]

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

/-- For Gaussian samples with a spectral density `S` plus independent white Gaussian noise of power
`P`, whose spectral density is `S + P`, the entropy power per sample tends to `exp ∫ log (S + P)`
(Szegő's limit theorem), written `P exp ∫ log (1 + S / P)`. -/
theorem tendsto_entropyPower_whiteNoise_of_spectralToeplitz (hS₀ : ∀ ν, 0 ≤ S ν)
    (hSpos : ∀ᵐ ν ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))), 0 < S ν)
    (hSeven : ∀ ν, S (-ν) = S ν) (hS : IntervalIntegrable S volume (-1 / 2) (1 / 2))
    {P : ℝ} (hP : 0 < P) :
    Tendsto (fun n : ℕ ↦ entropyPower fun y ↦
      ∫ x, gaussianDensity (spectralToeplitz S n)⁻¹ (y - x) ∂(whiteNoise n P)) atTop
      (𝓝 (P * exp (∫ ν in (-1 / 2 : ℝ)..(1 / 2), log (1 + S ν / P)))) := by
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
  have h := ((show Continuous entropyPowerOf by unfold entropyPowerOf; fun_prop).tendsto _).comp
    hrate
  have hval : ∫ ν in (-1 / 2 : ℝ)..(1 / 2), log (S ν + P) =
      log P + ∫ ν in (-1 / 2 : ℝ)..(1 / 2), log (1 + S ν / P) := by
    simp_rw [hlogeq]
    rw [intervalIntegral.integral_add intervalIntegrable_const hli, intervalIntegral.integral_const,
      smul_eq_mul]
    ring
  rw [entropyPowerOf_spectral, hval, exp_add, exp_log hP] at h
  refine h.congr fun n ↦ ?_
  have hA := posDef_spectralToeplitz hS₀ hSpos hS n
  have hg := isProbDensity_gaussianDensity hA.inv
  rw [integral_sub_whiteNoise_eq hg.2.1.1.aemeasurable hg.1 hP,
    integral_whiteNoiseDensity_gaussianDensity hA hP, ← spectralToeplitz_add_const hS]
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

/-- For Gaussian samples with a spectral density `S` plus independent white Gaussian noise of power
`P`, the entropy power per sample less `P` tends to `∫ S`, the power of the samples, as `P → ∞`. -/
theorem tendsto_liminf_entropyPower_sub_of_spectralToeplitz (hS₀ : ∀ ν, 0 ≤ S ν)
    (hSpos : ∀ᵐ ν ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))), 0 < S ν)
    (hSeven : ∀ ν, S (-ν) = S ν) (hS : IntervalIntegrable S volume (-1 / 2) (1 / 2)) :
    Tendsto (fun P : ℝ ↦ liminf (fun n : ℕ ↦ entropyPower fun y ↦
      ∫ x, gaussianDensity (spectralToeplitz S n)⁻¹ (y - x) ∂(whiteNoise n P)) atTop - P) atTop
      (𝓝 (∫ ν in (-1 / 2 : ℝ)..(1 / 2), S ν)) := by
  set u : ℝ → ℝ := fun P ↦ ∫ ν in (-1 / 2 : ℝ)..(1 / 2), log (1 + S ν / P)
  have hPu := tendsto_mul_integral_log_one_add_div hS₀ hS
  have hu : Tendsto u atTop (𝓝 0) := by
    have h := hPu.mul tendsto_inv_atTop_zero
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with P hP
    simp only [u]
    field_simp
  -- `u ≤ exp u - 1 ≤ u exp u`
  have hup : Tendsto (fun P ↦ P * u P * exp (u P)) atTop
      (𝓝 (∫ ν in (-1 / 2 : ℝ)..(1 / 2), S ν)) := by
    have h := hPu.mul ((Real.continuous_exp.tendsto 0).comp hu)
    rwa [exp_zero, mul_one] at h
  have hE : ∀ᶠ P : ℝ in atTop, liminf (fun n : ℕ ↦ entropyPower fun y ↦
      ∫ x, gaussianDensity (spectralToeplitz S n)⁻¹ (y - x) ∂(whiteNoise n P)) atTop - P =
        P * (exp (u P) - 1) := by
    filter_upwards [eventually_gt_atTop 0] with P hP
    rw [(tendsto_entropyPower_whiteNoise_of_spectralToeplitz hS₀ hSpos hSeven hS hP).liminf_eq]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hPu hup ?_ ?_
  · filter_upwards [hE, eventually_gt_atTop 0] with P h hP
    have h0 : u P ≤ exp (u P) - 1 := by linarith [add_one_le_exp (u P)]
    rw [h]
    exact mul_le_mul_of_nonneg_left h0 hP.le
  · filter_upwards [hE, eventually_gt_atTop 0] with P h hP
    rw [h, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hP.le
    have h1 := add_one_le_exp (-u P)
    have h2 := mul_le_mul_of_nonneg_right h1 (exp_pos (u P)).le
    rw [← exp_add, neg_add_cancel, exp_zero] at h2
    linarith

end Spectral

end InformationTheory
