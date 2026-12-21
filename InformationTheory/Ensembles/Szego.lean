module

public import InformationTheory.Ensembles.FilterDensity
public import InformationTheory.Ensembles.PositiveForm
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! # The entropy of a Gaussian sequence with a spectral density

Let `S` be a spectral density on `(-1/2, 1/2]`: symmetric, nonnegative, integrable. The centred
Gaussian densities whose covariance matrices are `(∫ S(ν) cos 2π(i-j)ν dν)`, `i, j < n`, have the
entropy `(1/2) log 2πe + (1/2) ∫ log S` per sample when `S` is positive almost everywhere and
`log S` is integrable (`hasDiffEntropyRate_gaussianDensity_toeplitz`). As the entropy of the
Gaussian density of covariance `A` is `(1/2) log ((2πe)ⁿ det A)`, this is Szegő's theorem on the
determinants of Toeplitz matrices, `(1/n) log det A_n → ∫ log S`.

The densities are those of the samples of white noise of power `1` through the filter of frequency
response `√S` (`hasBlockDensities_gaussianDensity_whiteNoise`), and the entropy per sample of the
output of a filter is that of the input plus the mean of the logarithm of the gain
(`HasDiffEntropyRate.of_isFilterOutput`).

The symmetry of `S` cannot be left out: the covariances depend only on `(S(ν) + S(-ν)) / 2`.

## Main statements

* `InformationTheory.withDensity_gaussianDensity_eq_map`: a centred Gaussian law as the image of
  independent standard Gaussian samples.
* `InformationTheory.map_eq_gaussianReal_of_hasSymbol`: the variables in the closed span of white
  noise are Gaussian.
* `InformationTheory.posDef_toeplitz_frequencyResponse`
* `InformationTheory.hasBlockDensities_gaussianDensity_whiteNoise`
* `InformationTheory.hasDiffEntropyRate_gaussianDensity_toeplitz`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Matrix
open scoped ENNReal NNReal

namespace InformationTheory

section Law

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem integral_sq_eq_toReal_eLpNorm_sq {y : Ω → ℝ} (hy : MemLp y 2 P) :
    ∫ ω, y ω ^ 2 ∂P = (eLpNorm y 2 P).toReal ^ 2 := by
  have h0 : 0 ≤ ∫ ω, y ω ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
  rw [hy.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, rpow_ofNat, Real.norm_eq_abs, sq_abs]
  rw [ENNReal.toReal_ofReal (by positivity), ← rpow_natCast, ← rpow_mul h0]
  norm_num

/-- A limit in `L²` of centred Gaussian variables is centred Gaussian. -/
theorem map_eq_gaussianReal_of_tendsto_eLpNorm [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    {y : Ω → ℝ} (hY : ∀ M, HasGaussianLaw (Y M) P) (h0 : ∀ M, ∫ ω, Y M ω ∂P = 0)
    (hlim : Tendsto (fun M ↦ eLpNorm (Y M - y) 2 P) atTop (𝓝 0)) :
    P.map y = gaussianReal 0 (∫ ω, y ω ^ 2 ∂P).toNNReal := by
  have hYL : ∀ M, MemLp (Y M) 2 P := fun M ↦ (hY M).memLp_two
  obtain ⟨hyL, hn⟩ := tendsto_eLpNorm_of_tendsto_sub hlim hYL
  have hmap : ∀ M, P.map (Y M) = gaussianReal 0 (∫ ω, Y M ω ^ 2 ∂P).toNNReal := fun M ↦ by
    rw [(hY M).map_eq_gaussianReal, h0 M,
      variance_of_integral_eq_zero (hY M).aemeasurable (h0 M)]
  have hv : Tendsto (fun M ↦ ∫ ω, Y M ω ^ 2 ∂P) atTop (𝓝 (∫ ω, y ω ^ 2 ∂P)) := by
    simp_rw [integral_sq_eq_toReal_eLpNorm_sq (hYL _), integral_sq_eq_toReal_eLpNorm_sq hyL]
    exact ((ENNReal.tendsto_toReal hyL.eLpNorm_ne_top).comp hn).pow 2
  have : IsProbabilityMeasure (P.map y) := inferInstanceAs (IsProbabilityMeasure (P.map _))
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have h1 := ((tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hlim).tendstoInDistribution
    fun M ↦ (hY M).aemeasurable).tendsto_charFun t
  have hc : Continuous fun v : ℝ ↦ charFun (gaussianReal 0 v.toNNReal) t := by
    simp_rw [charFun_gaussianReal]
    fun_prop
  have h2 := (hc.tendsto _).comp hv
  exact tendsto_nhds_unique h1 (h2.congr fun M ↦ by rw [Function.comp_apply, hmap M])

/-- Finite measures on `ℝⁿ` are equal when their images by the linear forms `x ↦ t ⬝ x` are. -/
theorem ext_of_map_dotProduct {n : ℕ} {μ ν : Measure (Fin n → ℝ)} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν]
    (h : ∀ t : Fin n → ℝ, μ.map (fun x ↦ t ⬝ᵥ x) = ν.map fun x ↦ t ⬝ᵥ x) : μ = ν := by
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  have hL : (L : (Fin n → ℝ) → ℝ) = fun x ↦ (fun i ↦ L (Pi.single i 1)) ⬝ᵥ x := by
    ext x
    conv_lhs => rw [← Finset.univ_sum_single x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have : (Pi.single i (x i) : Fin n → ℝ) = x i • Pi.single i 1 := by
      rw [← Pi.single_smul]; simp
    rw [this, map_smul, smul_eq_mul, mul_comm]
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one, hL, h]

/-- A linear form of independent standard Gaussian variables. -/
theorem map_dotProduct_pi_gaussianReal {n : ℕ} (u : Fin n → ℝ) :
    (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map (fun x ↦ u ⬝ᵥ x) =
      gaussianReal 0 (u ⬝ᵥ u).toNNReal := by
  set μ := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  have hlaw : ∀ i, HasLaw (fun x : Fin n → ℝ ↦ x i) (gaussianReal 0 1) μ := fun i ↦
    (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).hasLaw
  have hind : iIndepFun (fun i (x : Fin n → ℝ) ↦ u i * x i) μ :=
    iIndepFun_pi (X := fun i (y : ℝ) ↦ u i * y) fun i ↦ by fun_prop
  have hg : ∀ i, HasGaussianLaw (fun x : Fin n → ℝ ↦ u i * x i) μ := fun i ↦
    (hlaw i).hasGaussianLaw.fun_smul (u i)
  have hsum : HasGaussianLaw (fun x : Fin n → ℝ ↦ u ⬝ᵥ x) μ := hind.hasGaussianLaw_fun_sum hg
  have hmean : μ[fun x : Fin n → ℝ ↦ u ⬝ᵥ x] = 0 := by
    simp only [dotProduct]
    rw [integral_finsetSum _ fun i _ ↦ (hg i).integrable]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_const_mul, (hlaw i).integral_eq, integral_id_gaussianReal, mul_zero]
  have hvar : Var[fun x : Fin n → ℝ ↦ u ⬝ᵥ x; μ] = u ⬝ᵥ u := by
    have h1 : (fun x : Fin n → ℝ ↦ u ⬝ᵥ x) = ∑ i, fun x : Fin n → ℝ ↦ u i * x i := by
      ext x; simp [dotProduct]
    rw [h1, IndepFun.variance_sum (fun i _ ↦ (hg i).memLp_two)
      fun i _ j _ hij ↦ hind.indepFun hij]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [variance_const_mul, (hlaw i).variance_eq, variance_id_gaussianReal]
    simp [sq]
  rw [hsum.map_eq_gaussianReal, hmean, hvar]

/-- A centred Gaussian law of covariance `A` is the image by a matrix `C`, `C Cᵀ = A`, of the law of
independent standard Gaussian samples. -/
theorem withDensity_gaussianDensity_eq_map {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    ∃ C : Matrix (Fin n) (Fin n) ℝ, A = C * Cᵀ ∧
      volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianDensity A⁻¹ x)) =
        (Measure.pi fun _ ↦ gaussianReal 0 1).map C.mulVec := by
  open scoped MatrixOrder in
  obtain ⟨D, hD⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hA.posSemidef.nonneg
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hD
  obtain ⟨C, hAC⟩ : ∃ C : Matrix (Fin n) (Fin n) ℝ, A = C * Cᵀ :=
    ⟨Dᵀ, by rw [transpose_transpose]; exact hD⟩
  have hdA : A.det = C.det ^ 2 := by rw [hAC, det_mul, det_transpose, sq]
  have hC : C.det ≠ 0 := fun h ↦ hA.det_pos.ne' (by rw [hdA, h]; norm_num)
  refine ⟨C, hAC, ?_⟩
  -- the densities at `C y` and at `y`
  have hquad : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ),
      ∑ i, ∑ j, B i j * x i * x j = x ⬝ᵥ B *ᵥ x := fun B x ↦ by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hdens : ∀ y : Fin n → ℝ, |C.det| * gaussianDensity A⁻¹ (C *ᵥ y) =
      ∏ i, gaussianPDFReal 0 1 (y i) := fun y ↦ by
    have h1 := congrFun (gaussianDensity_inv_smul_one (n := n) one_pos) y
    rw [inv_one, one_smul, Real.toNNReal_one] at h1
    have h2 : (C *ᵥ y) ⬝ᵥ A⁻¹ *ᵥ (C *ᵥ y) = y ⬝ᵥ (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ y := by
      have hu : IsUnit C.det := isUnit_iff_ne_zero.2 hC
      have h3 : Cᵀ * (A⁻¹ * C) = 1 := by
        rw [hAC, Matrix.mul_inv_rev, Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one,
          mul_nonsing_inv _ (by rwa [det_transpose])]
      rw [mulVec_mulVec, ← h3, ← mulVec_mulVec _ Cᵀ, dotProduct_mulVec y Cᵀ, vecMul_transpose]
    rw [← h1, gaussianDensity, gaussianDensity, hquad, hquad, h2, det_nonsing_inv, hdA, det_one,
      Ring.inverse_eq_inv', sqrt_inv, sqrt_sq_eq_abs, sqrt_one]
    have : |C.det| ≠ 0 := abs_ne_zero.2 hC
    field_simp
  have hpi : (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) =
      volume.withDensity fun y ↦ ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (y i)) := by
    rw [← pi_withDensity_ofReal n (gaussianPDFReal_nonneg 0 1) (integrable_gaussianPDFReal 0 1)]
    congr 1
    ext1 i
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero]
    rfl
  have hCm : Measurable C.mulVec := (show Continuous C.mulVec by fun_prop).measurable
  have hgm : Measurable fun x ↦ ENNReal.ofReal (gaussianDensity A⁻¹ x) := by
    unfold gaussianDensity; fun_prop
  ext s hs
  rw [Measure.map_apply hCm hs, hpi, withDensity_apply _ hs, withDensity_apply _ (hCm hs),
    ← lintegral_indicator hs, ← lintegral_indicator (hCm hs),
    ← lintegral_comp_mulVec hC (hgm.indicator hs), ← lintegral_const_mul]
  swap
  · exact (hgm.indicator hs).comp hCm
  refine lintegral_congr fun y ↦ ?_
  by_cases h : C *ᵥ y ∈ s
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show y ∈ C.mulVec ⁻¹' s from h),
      ← ENNReal.ofReal_mul (abs_nonneg _), hdens]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show y ∉ C.mulVec ⁻¹' s from h),
      mul_zero]

/-- The linear forms of a centred Gaussian vector of covariance `A`. -/
theorem map_dotProduct_withDensity_gaussianDensity {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (t : Fin n → ℝ) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (gaussianDensity A⁻¹ x)).map (fun x ↦ t ⬝ᵥ x) =
      gaussianReal 0 (t ⬝ᵥ A *ᵥ t).toNNReal := by
  obtain ⟨C, rfl, hC⟩ := withDensity_gaussianDensity_eq_map hA
  rw [hC, Measure.map_map (by fun_prop) (by fun_prop)]
  have h1 : (fun x ↦ t ⬝ᵥ x) ∘ C.mulVec = fun x ↦ (Cᵀ *ᵥ t) ⬝ᵥ x := by
    ext x
    rw [Function.comp_apply, dotProduct_mulVec, mulVec_transpose]
  rw [h1, map_dotProduct_pi_gaussianReal, ← mulVec_mulVec, dotProduct_mulVec t C, mulVec_transpose]

end Law

section WhiteNoise

variable {N : ℝ} {ν : Measure UnitAddCircle} {y : (ℤ → ℝ) → ℝ} {G : UnitAddCircle → ℂ}

/-- The finite combinations of white noise are centred Gaussian. -/
theorem hasGaussianLaw_shiftSum_whiteNoise (N : ℝ) (c : ℤ →₀ ℝ) :
    HasGaussianLaw (shiftSum pathShift (fun ω : ℤ → ℝ ↦ ω 0) c) (gaussianSequence N) ∧
      ∫ ω, shiftSum pathShift (fun ω : ℤ → ℝ ↦ ω 0) c ω ∂(gaussianSequence N) = 0 := by
  have hg : ∀ j : ℤ, HasGaussianLaw (fun ω : ℤ → ℝ ↦ c j * coordSequence j ω)
      (gaussianSequence N) := fun j ↦ (hasLaw_coordSequence N j).hasGaussianLaw.fun_smul (c j)
  have hsum : shiftSum pathShift (fun ω : ℤ → ℝ ↦ ω 0) c =
      fun ω ↦ ∑ j : c.support, c j * coordSequence j ω := by
    ext ω
    rw [Finset.sum_coe_sort c.support fun j ↦ c j * coordSequence j ω]
    simp [shiftSum, Finsupp.sum, pathShift, coordSequence]
  have hind : iIndepFun (fun (j : c.support) (ω : ℤ → ℝ) ↦ c j * coordSequence j ω)
      (gaussianSequence N) :=
    ((iIndepFun_coordSequence N).precomp Subtype.val_injective).comp
      (fun (j : c.support) (x : ℝ) ↦ c j * x) fun j ↦ by fun_prop
  rw [hsum]
  refine ⟨hind.hasGaussianLaw_fun_sum fun j ↦ hg j, ?_⟩
  beta_reduce
  rw [integral_finsetSum _ fun (j : c.support) _ ↦ (hg j).integrable]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [integral_const_mul, (hasLaw_coordSequence N j).integral_eq, integral_id_gaussianReal,
    mul_zero]

/-- The variables in the closed span of white noise are centred Gaussian. -/
theorem map_eq_gaussianReal_of_hasSymbol
    (hy : HasSymbol pathShift (fun ω : ℤ → ℝ ↦ ω 0) (gaussianSequence N) ν y G) :
    (gaussianSequence N).map y = gaussianReal 0 (∫ ω, y ω ^ 2 ∂(gaussianSequence N)).toNNReal := by
  obtain ⟨-, -, c, hc, -⟩ := hy
  exact map_eq_gaussianReal_of_tendsto_eLpNorm
    (fun M ↦ (hasGaussianLaw_shiftSum_whiteNoise N (c M)).1)
    (fun M ↦ (hasGaussianLaw_shiftSum_whiteNoise N (c M)).2) hc

/-- The coefficients of a combination of `n` successive samples. -/
noncomputable def blockCoeff {n : ℕ} (t : Fin n → ℝ) : ℤ →₀ ℝ :=
  ∑ i : Fin n, Finsupp.single ((i : ℕ) : ℤ) (t i)

theorem sum_blockCoeff {n : ℕ} (t : Fin n → ℝ) {E : Type*} [AddCommMonoid E] {f : ℤ → ℝ → E}
    (h0 : ∀ j, f j 0 = 0) (hadd : ∀ j a b, f j (a + b) = f j a + f j b) :
    (blockCoeff t).sum f = ∑ i : Fin n, f ((i : ℕ) : ℤ) (t i) := by
  rw [blockCoeff, ← Finsupp.sum_finsetSum_index h0 hadd]
  exact Finset.sum_congr rfl fun i _ ↦ Finsupp.sum_single_index (h0 _)

theorem norm_sq_trigPoly_blockCoeff {n : ℕ} (t : Fin n → ℝ) (θ : UnitAddCircle) :
    ‖trigPoly (blockCoeff t) θ‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n,
      t i * t j * (fourier (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) θ : ℂ).re := by
  rw [norm_sq_trigPoly]
  change (blockCoeff t).sum (fun i a ↦ (blockCoeff t).sum fun j b ↦
    a * b * (fourier (i - j) θ : ℂ).re) = _
  have h : ∀ (i : ℤ) (a : ℝ), ((blockCoeff t).sum fun j b ↦ a * b * (fourier (i - j) θ : ℂ).re) =
      ∑ j : Fin n, a * t j * (fourier (i - ((j : ℕ) : ℤ)) θ : ℂ).re := fun i a ↦
    sum_blockCoeff t (fun j ↦ by ring) fun j b c ↦ by ring
  simp_rw [h]
  exact sum_blockCoeff t (fun j ↦ by simp) fun j b c ↦ by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem re_fourier_coe (m : ℤ) (ν : ℝ) :
    (fourier m (ν : UnitAddCircle) : ℂ).re = cos (2 * π * m * ν) := by
  rw [fourier_coe_apply, show 2 * π * Complex.I * m * ν / ((1 : ℝ) : ℂ) =
    ((2 * π * m * ν : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]

variable {R : ℝ → ℂ}

/-- The variance of a combination of `n` successive samples of the output, for white noise of power
`1`, of the filter of frequency response `R`: the quadratic form of the matrix
`(∫ |R(ν)|² cos 2π(i-j)ν dν)`. -/
theorem integral_sq_sum_whiteNoise_output
    (hR : MemLp R 2 (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))))
    (hy : HasSymbol pathShift (fun ω : ℤ → ℝ ↦ ω 0) (gaussianSequence 1)
      (ENNReal.ofReal 1 • circleMeasure) y (AddCircle.liftIoc (1 : ℝ) (-1 / 2) R))
    {n : ℕ} (t : Fin n → ℝ) :
    ∫ ω, shiftSum pathShift y (blockCoeff t) ω ^ 2 ∂(gaussianSequence 1) =
      t ⬝ᵥ (Matrix.of fun i j : Fin n ↦ ∫ ν in (-1 / 2 : ℝ)..(1 / 2),
        ‖R ν‖ ^ 2 * cos (2 * π * ((i : ℤ) - j : ℤ) * ν)) *ᵥ t := by
  set vol₀ := volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2)) with hvol
  have hσ := isShiftAction_pathShift (isStationarySequence_coordSequence 1)
  have hx := memLp_coord (P := gaussianSequence 1) measurable_coordSequence
    (integrable_sq_coordSequence 1)
  rw [sampleLaw_coordSequence] at hσ hx
  have hν := isSpectralMeasure_gaussianSequence zero_le_one
  rw [ENNReal.ofReal_one, one_smul] at hν hy
  obtain ⟨h1, h2, h3⟩ := (hy.shiftSum hσ hx (blockCoeff t)).eLpNorm_eq hν hσ hx
  have hi : Integrable (fun ν ↦ ‖R ν‖ ^ 2) vol₀ := hR.integrable_norm_pow two_ne_zero
  have hij : ∀ i j : Fin n, Integrable (fun ν ↦ t i * t j *
      (‖R ν‖ ^ 2 * cos (2 * π * ((i : ℤ) - j : ℤ) * ν))) vol₀ := fun i j ↦
    (hi.mul_bdd (c := 1) (by fun_prop : Continuous _).aestronglyMeasurable
      (ae_of_all _ fun ν ↦ by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)).const_mul _
  -- the integral over the circle, then over `(-1/2, 1/2]`
  have e1 : ∫ ω, shiftSum pathShift y (blockCoeff t) ω ^ 2 ∂(gaussianSequence 1) =
      ∫ θ, ‖trigPoly (blockCoeff t) θ * AddCircle.liftIoc (1 : ℝ) (-1 / 2) R θ‖ ^ 2
        ∂circleMeasure := by
    rw [integral_sq_eq_toReal_eLpNorm_sq h1, h3, ← eLpNorm_norm _ h2.aestronglyMeasurable,
      ← integral_sq_eq_toReal_eLpNorm_sq h2.norm]
  have hmp := measurePreserving_coe_circle
  have e2 : ∫ θ, ‖trigPoly (blockCoeff t) θ * AddCircle.liftIoc (1 : ℝ) (-1 / 2) R θ‖ ^ 2
        ∂circleMeasure = ∫ ν, ∑ i : Fin n, ∑ j : Fin n, t i * t j *
          (‖R ν‖ ^ 2 * cos (2 * π * ((i : ℤ) - j : ℤ) * ν)) ∂vol₀ := by
    rw [← hmp.map_eq, integral_map hmp.aemeasurable (by
      rw [hmp.map_eq]; exact h2.aestronglyMeasurable.norm.pow 2)]
    refine integral_congr_ae ?_
    filter_upwards [ae_liftIoc_coe R] with ν h
    rw [h, norm_mul, mul_pow, norm_sq_trigPoly_blockCoeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [re_fourier_coe]
    ring
  rw [e1, e2, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hij i j]
  simp only [dotProduct, mulVec, Finset.mul_sum, of_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hij i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, intervalIntegral.integral_of_le (by norm_num)]
  ring

/-- The covariance matrices `(∫ S(ν) cos 2π(i-j)ν dν)` of the squared modulus `S = |R|²` of a
frequency response that is not zero almost everywhere are positive definite. -/
theorem posDef_toeplitz_frequencyResponse
    (hR : MemLp R 2 (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))))
    (hRconj : ∀ ν, R (-ν) = (starRingEnd ℂ) (R ν))
    (hR₀ : ¬ ∀ᵐ ν ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))), R ν = 0) (n : ℕ) :
    (Matrix.of fun i j : Fin n ↦ ∫ ν in (-1 / 2 : ℝ)..(1 / 2),
      ‖R ν‖ ^ 2 * cos (2 * π * ((i : ℤ) - j : ℤ) * ν)).PosDef := by
  obtain ⟨y, -, hy, -⟩ := exists_hasSymbol_whiteNoise zero_le_one hR hRconj
  set A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j : Fin n ↦ ∫ ν in (-1 / 2 : ℝ)..(1 / 2),
    ‖R ν‖ ^ 2 * cos (2 * π * ((i : ℤ) - j : ℤ) * ν) with hA
  have hi : Integrable (fun ν ↦ ‖R ν‖ ^ 2) (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))) :=
    hR.integrable_norm_pow two_ne_zero
  have hpsd : A.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg (IsHermitian.ext fun i j ↦ ?_) fun t ↦ ?_
    · rw [star_trivial]
      refine intervalIntegral.integral_congr fun ν _ ↦ ?_
      rw [← cos_neg]
      congr 2
      push_cast
      ring
    · rw [star_trivial, ← integral_sq_sum_whiteNoise_output hR hy t]
      exact integral_nonneg fun ω ↦ sq_nonneg _
  refine hpsd.posDef_iff_det_ne_zero.2 ?_
  have h := det_toeplitz_impulseResponse_ne_zero (fun ν ↦ sq_nonneg ‖R ν‖) hi
    (fun h ↦ hR₀ (h.mono fun ν h ↦ by simpa using h)) n
  convert h using 2
  ext i j
  rw [of_apply, impulseResponse, hA]
  have he : ∀ ν : ℝ, 2 * π * Complex.I * (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) : ℤ) * ν =
      ((2 * π * (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) : ℤ) * ν : ℝ) : ℂ) * Complex.I := fun ν ↦ by
    push_cast; ring
  have hc : IntervalIntegrable (fun ν : ℝ ↦ ((‖R ν‖ ^ 2 : ℝ) : ℂ) *
      Complex.exp (2 * π * Complex.I * (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) : ℤ) * ν)) volume
      (-1 / 2) (1 / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    refine (Integrable.ofReal hi).mul_bdd (c := 1)
      (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun ν ↦ ?_)
    rw [he, Complex.norm_exp_ofReal_mul_I]
  have h1 := Complex.reCLM.intervalIntegral_comp_comm hc
  simp only [Complex.reCLM_apply, Complex.re_ofReal_mul] at h1
  rw [← h1, of_apply]
  refine intervalIntegral.integral_congr fun ν _ ↦ ?_
  rw [he, Complex.exp_ofReal_mul_I_re]

/-- **White noise through a filter.** The samples of the output, for white noise of power `1`, of
the filter of frequency response `R` have the centred Gaussian densities with the covariance
matrices `(∫ |R(ν)|² cos 2π(i-j)ν dν)`. -/
theorem hasBlockDensities_gaussianDensity_whiteNoise
    (hR : MemLp R 2 (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))))
    (hRconj : ∀ ν, R (-ν) = (starRingEnd ℂ) (R ν))
    (hR₀ : ¬ ∀ᵐ ν ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))), R ν = 0)
    (hym : Measurable y)
    (hy : HasSymbol pathShift (fun ω : ℤ → ℝ ↦ ω 0) (gaussianSequence 1)
      (ENNReal.ofReal 1 • circleMeasure) y (AddCircle.liftIoc (1 : ℝ) (-1 / 2) R)) :
    HasBlockDensities (fun k ω ↦ y (pathShift k ω)) (gaussianSequence 1) fun n ↦
      gaussianDensity (Matrix.of fun i j : Fin n ↦ ∫ ν in (-1 / 2 : ℝ)..(1 / 2),
        ‖R ν‖ ^ 2 * cos (2 * π * ((i : ℤ) - j : ℤ) * ν))⁻¹ := by
  intro n
  have hA := posDef_toeplitz_frequencyResponse hR hRconj hR₀ n
  set A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j : Fin n ↦ ∫ ν in (-1 / 2 : ℝ)..(1 / 2),
    ‖R ν‖ ^ 2 * cos (2 * π * ((i : ℤ) - j : ℤ) * ν) with hAdef
  have hσ := isShiftAction_pathShift (isStationarySequence_coordSequence 1)
  have hx := memLp_coord (P := gaussianSequence 1) measurable_coordSequence
    (integrable_sq_coordSequence 1)
  rw [sampleLaw_coordSequence] at hσ hx
  have hfin : IsFiniteMeasure (ENNReal.ofReal 1 • circleMeasure) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hZm : ∀ k, Measurable fun ω : ℤ → ℝ ↦ y (pathShift k ω) := fun k ↦
    hym.comp (measurable_pathShift k)
  have hZ := measurable_sampleBlock hZm n
  refine ⟨fun x ↦ by unfold gaussianDensity; positivity,
    Continuous.aemeasurable (by unfold gaussianDensity; fun_prop), ?_⟩
  have h1 : IsFiniteMeasure
      (volume.withDensity fun x ↦ ENNReal.ofReal (gaussianDensity A⁻¹ x)) := by
    obtain ⟨C, -, hC⟩ := withDensity_gaussianDensity_eq_map hA
    rw [hC]
    infer_instance
  refine ext_of_map_dotProduct (ν := volume.withDensity fun x ↦
    ENNReal.ofReal (gaussianDensity A⁻¹ x)) fun t ↦ ?_
  rw [map_dotProduct_withDensity_gaussianDensity hA, Measure.map_map (by fun_prop) hZ,
    ← integral_sq_sum_whiteNoise_output hR hy t,
    ← map_eq_gaussianReal_of_hasSymbol (hy.shiftSum hσ hx (blockCoeff t))]
  congr 1
  ext ω
  rw [shiftSum, sum_blockCoeff t (fun j ↦ by simp) fun j a b ↦ by ring]
  rfl

end WhiteNoise

/-- **The entropy of a Gaussian sequence with a spectral density** (Szegő 1920; Kolmogorov 1941).
The centred Gaussian densities with the covariance matrices `(∫ S(ν) cos 2π(i-j)ν dν)` of a
symmetric spectral density `S`, nonnegative, positive almost everywhere and integrable, with `log S`
integrable, have the entropy `(1/2) log 2πe + (1/2) ∫_{-1/2}^{1/2} log S` per sample: they are the
densities of white noise of power `1` through the filter of frequency response `√S`. -/
theorem hasDiffEntropyRate_gaussianDensity_toeplitz {S : ℝ → ℝ} (hS₀ : ∀ ν, 0 ≤ S ν)
    (hSpos : ∀ᵐ ν ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))), 0 < S ν)
    (hSeven : ∀ ν, S (-ν) = S ν) (hS : IntervalIntegrable S volume (-1 / 2) (1 / 2))
    (hlog : IntervalIntegrable (fun ν ↦ log (S ν)) volume (-1 / 2) (1 / 2)) :
    HasDiffEntropyRate (fun n ↦ gaussianDensity (Matrix.of fun i j : Fin n ↦
        ∫ ν in (-1 / 2 : ℝ)..(1 / 2), S ν * cos (2 * π * ((i : ℤ) - j : ℤ) * ν))⁻¹)
      (1 / 2 * log (2 * π * exp 1) + 1 / 2 * ∫ ν in (-1 / 2 : ℝ)..(1 / 2), log (S ν)) := by
  set R : ℝ → ℂ := fun ν ↦ ((√(S ν) : ℝ) : ℂ) with hRdef
  have hRn : ∀ ν, ‖R ν‖ = √(S ν) := fun ν ↦ by
    rw [hRdef, Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg _)]
  have hRS : ∀ ν, ‖R ν‖ ^ 2 = S ν := fun ν ↦ by rw [hRn, sq_sqrt (hS₀ ν)]
  have hSi : Integrable S (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1 hS
  have hR : MemLp R 2 (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))) := by
    have hm : AEStronglyMeasurable R (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))) :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable
        (continuous_sqrt.comp_aestronglyMeasurable hSi.aestronglyMeasurable)
    rw [← memLp_norm_iff hm, memLp_two_iff_integrable_sq hm.norm]
    simp_rw [hRS]
    exact hSi
  have hRconj : ∀ ν, R (-ν) = (starRingEnd ℂ) (R ν) := fun ν ↦ by
    simp only [hRdef, hSeven, Complex.conj_ofReal]
  have hR₀ : ∀ᵐ ν ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))), R ν ≠ 0 := by
    filter_upwards [hSpos] with ν hν
    exact Complex.ofReal_ne_zero.2 (sqrt_pos.2 hν).ne'
  have hR₁ : ¬ ∀ᵐ ν ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))), R ν = 0 := fun h ↦ by
    have h1 : ∀ᵐ _ν ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))), False := by
      filter_upwards [h, hR₀] with ν a b using b a
    rw [ae_iff] at h1
    norm_num at h1
  have hlogR : (fun ν ↦ log ‖R ν‖) = fun ν ↦ 1 / 2 * log (S ν) := funext fun ν ↦ by
    rw [hRn, log_sqrt (hS₀ ν)]; ring
  obtain ⟨y, hym, hy, hZ⟩ := exists_hasSymbol_whiteNoise zero_le_one hR hRconj
  have hq := hasBlockDensities_gaussianDensity_whiteNoise hR hRconj hR₁ hym hy
  have hA := posDef_toeplitz_frequencyResponse hR hRconj hR₁
  have h := HasDiffEntropyRate.of_isFilterOutput
    (hasDiffEntropyRate_prod_gaussianPDFReal one_pos) measurable_coordSequence
    (isStationarySequence_coordSequence 1) (integrable_sq_coordSequence 1)
    (hasBlockDensities_of_iIndepFun_gaussian one_pos measurable_coordSequence
      (iIndepFun_coordSequence 1) (hasLaw_coordSequence 1))
    (fun n ↦ integrable_negMulLog_fintype_prod n (integrable_gaussianPDFReal _ _)
      (integrable_negMulLog_gaussianPDFReal one_pos)) hR hRconj
    (by rw [hlogR]; exact hlog.const_mul _) hR₀ hZ hq
    fun n ↦ integrable_negMulLog_gaussianDensity (hA n).inv
  simp only [hRS, hlogR, intervalIntegral.integral_const_mul] at h
  rw [mul_one, log_sqrt (by positivity)] at h
  convert h using 1
  ring

end InformationTheory
