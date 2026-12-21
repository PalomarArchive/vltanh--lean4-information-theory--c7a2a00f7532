module

public import InformationTheory.ContinuousChannel.CodingGaussian
public import InformationTheory.Differential.Gaussian
public import InformationTheory.RateDistortion.Divergence
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Water-filling for a Gaussian noise of given covariance

A Gaussian noise on `ℝⁿ` of positive definite covariance `A` is, in the orthonormal coordinates of
the eigenvectors of `A`, a noise with independent Gaussian samples whose variances `aᵢ` are the
eigenvalues. For the input power `P'` per sample the variances `kᵢ = max (θ - aᵢ) 0`, with the level
`θ` such that `∑ᵢ kᵢ = n P'`, give the rate `L = (1/2) ∑ᵢ log ((aᵢ + kᵢ) / aᵢ)`. The divergence from
the received law of these inputs bounds the rate of every input of power at most `P` by
`L + n (P - P') / 2P'`. The information density under the water-filling input is a sum of `n`
independent terms of bounded variance, and since `θ ≤ P' + tr A / n` the power of the input signal
is at most `n P` with probability tending to `1` when `P' < P`.

## Main statements

* `InformationTheory.exists_rotation_gaussianDensity`: the principal axes.
* `InformationTheory.exists_waterLevel`
* `InformationTheory.mutualInfoMeasure_parallel_le`: the upper bound for parallel channels.
* `InformationTheory.exists_testSet_gaussian`: the input law and the test sets for a block.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal NNReal Matrix

namespace InformationTheory

variable {n : ℕ}

section Axes

/-- The product of centred Gaussian laws has the product density. -/
theorem pi_gaussianReal_eq_withDensity {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    Measure.pi (fun i ↦ gaussianReal 0 (a i).toNNReal) =
      volume.withDensity fun z : Fin n → ℝ ↦
        ENNReal.ofReal (∏ i, gaussianPDFReal 0 (a i).toNNReal (z i)) := by
  have hv : ∀ i, (a i).toNNReal ≠ 0 := fun i ↦ (Real.toNNReal_pos.2 (ha i)).ne'
  refine Measure.pi_eq fun s hs ↦ ?_
  have hint : Integrable fun x : Fin n → ℝ ↦
      ∏ i, (s i).indicator (gaussianPDFReal 0 (a i).toNNReal) (x i) :=
    Integrable.fintype_prod fun i ↦ (integrable_gaussianPDFReal 0 _).indicator (hs i)
  have hind : ∀ x : Fin n → ℝ, (Set.univ.pi s).indicator
      (fun x ↦ ENNReal.ofReal (∏ i, gaussianPDFReal 0 (a i).toNNReal (x i))) x =
      ENNReal.ofReal (∏ i, (s i).indicator (gaussianPDFReal 0 (a i).toNNReal) (x i)) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      congr 1
      exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hx i trivial) _).symm
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _),
        ENNReal.ofReal_zero]
  have hnn : ∀ i x, 0 ≤ (s i).indicator (gaussianPDFReal 0 (a i).toNNReal) x := fun i x ↦
    Set.indicator_nonneg (fun y _ ↦ gaussianPDFReal_nonneg _ _ y) _
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [hind]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦
      Finset.prod_nonneg fun i _ ↦ hnn i _),
    integral_fintype_prod_volume_eq_prod, ENNReal.ofReal_prod_of_nonneg fun i _ ↦
      integral_nonneg fun y ↦ hnn i y]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [integral_indicator (hs i), gaussianReal_apply_eq_integral _ (hv i)]

private theorem measurePreserving_mulVec {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1) :
    MeasurePreserving U.mulVec (volume : Measure (Fin n → ℝ)) volume := by
  have hdet : U.det * U.det = 1 := by
    have h := congrArg Matrix.det hU
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  have h0 : U.det ≠ 0 := by rintro h; simp [h] at hdet
  refine ⟨(show Continuous U.mulVec by fun_prop).measurable, ?_⟩
  have h1 := Real.map_matrix_volume_pi_eq_smul_volume_pi h0
  have h2 : |(U.det)⁻¹| = 1 := by
    rcases mul_self_eq_one_iff.1 hdet with h | h <;> simp [h]
  rw [h2, ENNReal.ofReal_one, one_smul] at h1
  exact h1

private theorem quadForm_eq (B : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    ∑ i, ∑ j, B i j * x i * x j = x ⬝ᵥ B *ᵥ x := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **The principal axes of a Gaussian law**: a centred Gaussian law of positive definite covariance
`A` is the image by an orthogonal matrix of a law with independent centred Gaussian samples, of
total variance `tr A`. -/
theorem exists_rotation_gaussianDensity {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    ∃ (U : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ (∀ i, 0 < a i) ∧
      ∑ i, a i = A.trace ∧
      volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianDensity A⁻¹ x)) =
        (Measure.pi fun i ↦ gaussianReal 0 (a i).toNNReal).map U.mulVec := by
  set a := hA.1.eigenvalues with ha
  set U : Matrix (Fin n) (Fin n) ℝ := (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) with hU
  have hpos : ∀ i, 0 < a i := hA.eigenvalues_pos
  have hU1 : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hA.1.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose] using this
  have hU2 : U * Uᵀ = 1 := by
    have := Unitary.coe_mul_star_self hA.1.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose] using this
  have hspec : A = U * Matrix.diagonal a * Uᵀ := by
    have h := hA.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using h
  have hinv : A⁻¹ = U * Matrix.diagonal (fun i ↦ (a i)⁻¹) * Uᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    calc A * (U * Matrix.diagonal (fun i ↦ (a i)⁻¹) * Uᵀ)
        = U * Matrix.diagonal a * (Uᵀ * U) * Matrix.diagonal (fun i ↦ (a i)⁻¹) * Uᵀ := by
          conv_lhs => rw [hspec]
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal a * Matrix.diagonal fun i ↦ (a i)⁻¹) * Uᵀ := by
          rw [hU1, Matrix.mul_one, Matrix.mul_assoc U]
      _ = 1 := by
          rw [Matrix.diagonal_mul_diagonal]
          have : (fun i ↦ a i * (a i)⁻¹) = fun _ ↦ 1 :=
            funext fun i ↦ mul_inv_cancel₀ (hpos i).ne'
          rw [this, Matrix.diagonal_one, Matrix.mul_one, hU2]
  have hdet : A⁻¹.det = ∏ i, (a i)⁻¹ := by
    have h1 : U.det * Uᵀ.det = 1 := by rw [← Matrix.det_mul, hU2, Matrix.det_one]
    rw [hinv, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_right_comm, h1, one_mul]
  have hdens : ∀ z : Fin n → ℝ, gaussianDensity A⁻¹ (U *ᵥ z) =
      ∏ i, gaussianPDFReal 0 (a i).toNNReal (z i) := by
    intro z
    have hq : ∑ i, ∑ j, A⁻¹ i j * (U *ᵥ z) i * (U *ᵥ z) j = ∑ i, z i ^ 2 / a i := by
      rw [quadForm_eq, hinv]
      have h1 : (U * Matrix.diagonal (fun i ↦ (a i)⁻¹) * Uᵀ) *ᵥ (U *ᵥ z) =
          U *ᵥ (Matrix.diagonal (fun i ↦ (a i)⁻¹) *ᵥ z) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hU1, Matrix.mul_one]
      rw [h1, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hU1, Matrix.vecMul_one]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hc : √(∏ i, (a i)⁻¹) / (2 * π) ^ ((n : ℝ) / 2) = ∏ i, (√(2 * π * a i))⁻¹ := by
      have h2 : ((2 * π) ^ ((n : ℝ) / 2) : ℝ) = ∏ _i : Fin n, √(2 * π) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, sqrt_eq_rpow, ← rpow_natCast,
          ← rpow_mul (by positivity)]
        congr 1
        ring
      have h3 : √(∏ i, (a i)⁻¹) = ∏ i, √(a i)⁻¹ := by
        rw [sqrt_eq_iff_mul_self_eq (Finset.prod_nonneg fun i _ ↦ (inv_pos.2 (hpos i)).le)
          (Finset.prod_nonneg fun i _ ↦ sqrt_nonneg _), ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ (mul_self_sqrt (inv_pos.2 (hpos i)).le).symm
      rw [h2, h3, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [sqrt_mul (show (0 : ℝ) ≤ 2 * π by positivity) (a i), sqrt_inv, mul_inv,
        div_eq_mul_inv, mul_comm]
    rw [gaussianDensity, hq, hdet, hc, Finset.mul_sum, exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [gaussianPDFReal, Real.coe_toNNReal _ (hpos i).le]
    congr 2
    have := (hpos i).ne'
    field_simp
    ring
  refine ⟨U, a, hU1, hU2, hpos, ?_, ?_⟩
  · have h := hA.1.trace_eq_sum_eigenvalues
    simpa using h.symm
  · have hmp := measurePreserving_mulVec hU1
    have hgm : Measurable fun x ↦ ENNReal.ofReal (gaussianDensity A⁻¹ x) := by
      unfold gaussianDensity; fun_prop
    ext s hs
    rw [Measure.map_apply hmp.measurable hs, pi_gaussianReal_eq_withDensity hpos,
      withDensity_apply _ hs, withDensity_apply _ (hmp.measurable hs),
      ← hmp.setLIntegral_comp_preimage hs hgm]
    simp only [hdens]

/-- An orthogonal matrix preserves the sum of the squares. -/
theorem sum_sq_mulVec {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1) (x : Fin n → ℝ) :
    ∑ i, (U *ᵥ x) i ^ 2 = ∑ i, x i ^ 2 := by
  have h : ∀ y : Fin n → ℝ, ∑ i, y i ^ 2 = y ⬝ᵥ y := fun y ↦ by simp [dotProduct, sq]
  rw [h, h, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hU, Matrix.vecMul_one]

end Axes

section WaterFilling

/-- The water level: for positive `aᵢ` and a power `P > 0` there is a level `θ`, between `P` and
`P + (∑ᵢ aᵢ) / n`, with `∑ᵢ max (θ - aᵢ) 0 = n P`. -/
theorem exists_waterLevel (hn : 0 < n) {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {P : ℝ} (hP : 0 < P) :
    ∃ θ, P ≤ θ ∧ θ ≤ P + (∑ i, a i) / n ∧ ∑ i, max (θ - a i) 0 = n * P := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set S := ∑ i, a i with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ (ha i).le
  have hcont : Continuous fun θ : ℝ ↦ ∑ i, max (θ - a i) 0 := by fun_prop
  have h0 : ∑ i, max ((0 : ℝ) - a i) 0 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ max_eq_right (by linarith [ha i])
  have h1 : (n : ℝ) * P ≤ ∑ i, max (P + S - a i) 0 := by
    calc (n : ℝ) * P = ∑ _i : Fin n, P := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ by
        refine le_max_of_le_left ?_
        have := Finset.single_le_sum (f := a) (fun j _ ↦ (ha j).le) (Finset.mem_univ i)
        linarith
  obtain ⟨θ, hθ, hval⟩ := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ P + S)
    hcont.continuousOn (show (n : ℝ) * P ∈ Set.Icc _ _ from ⟨by simp only [h0]; positivity, h1⟩)
  have hval' : ∑ i, max (θ - a i) 0 = n * P := hval
  refine ⟨θ, ?_, ?_, hval'⟩
  · have h2 : (n : ℝ) * P ≤ n * θ := by
      calc (n : ℝ) * P = ∑ i, max (θ - a i) 0 := hval'.symm
        _ ≤ ∑ _i : Fin n, θ := Finset.sum_le_sum fun i _ ↦
            max_le (by linarith [ha i]) hθ.1
        _ = n * θ := by simp
    exact le_of_mul_le_mul_left h2 hn'
  · have h2 : (n : ℝ) * θ - S ≤ n * P := by
      calc (n : ℝ) * θ - S = ∑ i, (θ - a i) := by simp [Finset.sum_sub_distrib, hS]
        _ ≤ ∑ i, max (θ - a i) 0 := Finset.sum_le_sum fun i _ ↦ le_max_left _ _
        _ = n * P := hval'
    rw [← sub_le_iff_le_add', le_div_iff₀ hn']
    linarith

/-- For parallel Gaussian channels of noise variances `a i`, the rate of an input law of finite
power is at most the mean of the logarithm of the likelihood ratio with respect to independent
Gaussian samples of any variances `b i ≥ a i`. -/
theorem mutualInfoMeasure_parallel_le {a b : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hab : ∀ i, a i ≤ b i)
    (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] (hμ : ∀ i, Integrable (fun x ↦ x i ^ 2) μ) :
    mutualInfoMeasure
        (μ ⊗ₘ additiveNoiseKernel (Measure.pi fun i ↦ gaussianReal 0 (a i).toNNReal)) ≤
      ENNReal.ofReal (∑ i, (1 / 2 * log (b i / a i) +
        1 / 2 * ((∫ x, x i ^ 2 ∂μ + a i) / b i - 1))) := by
  have hb : ∀ i, 0 < b i := fun i ↦ (ha i).trans_le (hab i)
  set ν := Measure.pi fun i ↦ gaussianReal 0 (a i).toNNReal with hν
  set q := Measure.pi fun i ↦ gaussianReal 0 (b i).toNNReal with hq
  set P := μ ⊗ₘ additiveNoiseKernel ν with hP
  set F : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun z ↦
    ∑ i, gaussianInfo (a i) (b i) (z.1 i) (z.2 i) with hF
  have hFm : Measurable F := by simp only [hF, gaussianInfo]; fun_prop
  have hdens : P = (μ.prod q).withDensity fun z ↦ ENNReal.ofReal (exp (F z)) := by
    ext s hs
    rw [hP, Measure.compProd_apply hs, withDensity_apply _ hs, ← lintegral_indicator hs,
      lintegral_prod _ ((hFm.exp.ennreal_ofReal.indicator hs).aemeasurable)]
    refine lintegral_congr fun x ↦ ?_
    rw [additiveNoiseKernel_pi_eq_withDensity ha hb x, withDensity_apply _
      (measurable_prodMk_left hs), ← lintegral_indicator (measurable_prodMk_left hs)]
    rfl
  have hac : P ≪ μ.prod q := hdens ▸ withDensity_absolutelyContinuous _ _
  have hllr : llr P (μ.prod q) =ᵐ[P] F := by
    have h1 : P.rnDeriv (μ.prod q) =ᵐ[μ.prod q] fun z ↦ ENNReal.ofReal (exp (F z)) := by
      conv_lhs => rw [hdens]
      exact Measure.rnDeriv_withDensity _ hFm.exp.ennreal_ofReal
    filter_upwards [hac.ae_le h1] with z hz
    rw [llr, hz, ENNReal.toReal_ofReal (exp_pos _).le, log_exp]
  have hterm : ∀ i, Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦
      gaussianInfo (a i) (b i) (z.1 i) (z.2 i)) P := by
    intro i
    have hg : Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (p.1, p.1 + p.2) := by fun_prop
    have hm : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦
        gaussianInfo (a i) (b i) (z.1 i) (z.2 i) := by unfold gaussianInfo; fun_prop
    rw [hP, compProd_additiveNoiseKernel, integrable_map_measure hm.aestronglyMeasurable
      hg.aemeasurable]
    have m1 : MemLp (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.1 i) 2 (μ.prod ν) :=
      ((memLp_two_iff_integrable_sq (measurable_pi_apply i).aestronglyMeasurable).2
        (hμ i)).comp_fst ν
    have m2 : MemLp (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.2 i) 2 (μ.prod ν) :=
      ((memLp_id_gaussianReal (μ := 0) (v := (a i).toNNReal) 2).comp_measurePreserving
        (measurePreserving_eval (fun i ↦ gaussianReal 0 (a i).toNNReal) i)).comp_snd μ
    have h3 := (((m1.add m2).integrable_sq.div_const (b i)).sub
      (m2.integrable_sq.div_const (a i))).const_mul (1 / 2)
    refine ((integrable_const (1 / 2 * log (b i / a i))).add h3).congr
      (Eventually.of_forall fun p ↦ ?_)
    simp [gaussianInfo]
  have hFi : Integrable F P := integrable_finsetSum _ fun i _ ↦ hterm i
  have hval : ∫ z, F z ∂P = ∑ i, (1 / 2 * log (b i / a i) +
      1 / 2 * ((∫ x, x i ^ 2 ∂μ + a i) / b i - 1)) := by
    simp only [hF]
    rw [integral_finsetSum _ fun i _ ↦ hterm i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hP, Measure.integral_compProd (hterm i)]
    have h1 : ∀ x : Fin n → ℝ, ∫ y, gaussianInfo (a i) (b i) (x i) (y i) ∂additiveNoiseKernel ν x =
        1 / 2 * log (b i / a i) + 1 / 2 * ((x i ^ 2 + a i) / b i - 1) := by
      intro x
      rw [hν, additiveNoiseKernel_pi_gaussianReal_apply]
      simp only [additiveNoiseKernel_gaussianReal_apply]
      rw [← (gaussianInfo_given (ha i) (hab i) (x i)).2.1]
      exact integral_comp_eval (μ := fun i ↦ gaussianReal (x i) (a i).toNNReal) (i := i)
        (f := gaussianInfo (a i) (b i) (x i)) (gaussianInfo_given (ha i) (hab i)
          (x i)).1.aestronglyMeasurable
    simp only [h1]
    have i1 : Integrable (fun x : Fin n → ℝ ↦ (x i ^ 2 + a i) / b i) μ :=
      ((hμ i).add (integrable_const _)).div_const _
    have i2 : Integrable (fun x : Fin n → ℝ ↦ (x i ^ 2 + a i) / b i - 1) μ :=
      i1.sub (integrable_const _)
    rw [integral_add (integrable_const _) (i2.const_mul _), integral_const,
      probReal_univ, one_smul,
      integral_const_mul, integral_sub i1 (integrable_const _), integral_div,
      integral_add (hμ i) (integrable_const _)]
    simp
  have hq' : IsProbabilityMeasure q := by rw [hq]; infer_instance
  have h := mutualInfoMeasure_le_klDiv_prod P q
  rw [hP, Measure.fst_compProd, ← hP, klDiv_of_ac_of_integrable hac (hFi.congr hllr.symm),
    integral_congr_ae hllr, hval] at h
  simpa using h

end WaterFilling

section Block

/-- **Water-filling for one block.** For a Gaussian noise of positive definite covariance `A` on
`n > 0` samples and powers `0 < P' < P`, there are an input law, a rate `L` and test sets such that:
the capacity under the power `P` is at most `L + n (P - P') / 2P'`; the input signal has a power
above `P` with probability `O(1 / n)`; and the test sets at the level `γ` have sections of
probability at most `exp (-γ)` under the received law, and a joint probability at least `1 - K n / t²`
if `γ ≤ L - t`. -/
theorem exists_testSet_gaussian (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {ν : Measure (Fin n → ℝ)}
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (gaussianDensity A⁻¹ x))
    {P P' : ℝ} (hP' : 0 < P') (hP : P' < P) :
    ∃ (μ : Measure (Fin n → ℝ)) (L : ℝ), IsProbabilityMeasure μ ∧
      channelCapacity (additiveNoiseKernel ν) (powerConstraint n P) ≤
        ENNReal.ofReal (L + n * ((P - P') / (2 * P'))) ∧
      μ {x | ∑ i, x i ^ 2 ≤ n * P}ᶜ ≤ ENNReal.ofReal
        (n * ((P' + A.trace / n) * P' * gaussianFourthMoment) / (n * (P - P')) ^ 2) ∧
      ∀ γ : ℝ, ∃ B : Set ((Fin n → ℝ) × (Fin n → ℝ)), MeasurableSet B ∧
        (∀ x, (additiveNoiseKernel ν ∘ₘ μ) (Prod.mk x ⁻¹' B) ≤ ENNReal.ofReal (exp (-γ))) ∧
        ∀ t > 0, γ ≤ L - t → (μ ⊗ₘ additiveNoiseKernel ν) Bᶜ ≤
          ENNReal.ofReal (n * gaussianFourthMoment / t ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨U, a, hU1, hU2, ha, htr, hmap⟩ := exists_rotation_gaussianDensity hA
  rw [← hν] at hmap
  obtain ⟨θ, hθP, hθ, hsum⟩ := exists_waterLevel hn ha hP'
  have hθ0 : 0 < θ := hP'.trans_le hθP
  set k : Fin n → ℝ := fun i ↦ max (θ - a i) 0 with hk
  have hk0 : ∀ i, 0 ≤ k i := fun i ↦ le_max_right _ _
  set ν' := Measure.pi fun i ↦ gaussianReal 0 (a i).toNNReal with hν'
  set μ' := Measure.pi fun i ↦ gaussianReal 0 (k i).toNNReal with hμ'
  set L := 1 / 2 * ∑ i, log ((a i + k i) / a i) with hL
  have hprob : IsProbabilityMeasure μ' := by rw [hμ']; infer_instance
  have hprob' : IsProbabilityMeasure ν' := by rw [hν']; infer_instance
  have hUm : Measurable U.mulVec := (show Continuous U.mulVec by fun_prop).measurable
  have hUtm : Measurable Uᵀ.mulVec := (show Continuous Uᵀ.mulVec by fun_prop).measurable
  have hinv : ∀ x, Uᵀ *ᵥ (U *ᵥ x) = x := fun x ↦ by
    rw [Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec]
  have hinv' : ∀ x, U *ᵥ (Uᵀ *ᵥ x) = x := fun x ↦ by
    rw [Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec]
  have hprobν : IsProbabilityMeasure ν := hmap ▸ inferInstance
  -- the joint law in the coordinates of the principal axes
  have hjoint : ∀ (ρ : Measure (Fin n → ℝ)) [IsProbabilityMeasure ρ],
      ρ.map U.mulVec ⊗ₘ additiveNoiseKernel ν =
        (ρ ⊗ₘ additiveNoiseKernel ν').map (Prod.map U.mulVec U.mulVec) := by
    intro ρ _
    rw [compProd_additiveNoiseKernel, compProd_additiveNoiseKernel, hmap,
      Measure.map_prod_map _ _ hUm hUm, Measure.map_map (by fun_prop) (hUm.prodMap hUm),
      Measure.map_map (hUm.prodMap hUm) (by fun_prop)]
    congr 1
    funext p
    simp [Matrix.mulVec_add]
  refine ⟨μ'.map U.mulVec, L, inferInstance, ?_, ?_, ?_⟩
  · refine iSup₂_le fun ρ hρ ↦ ?_
    obtain ⟨hρp, hρi, hρP⟩ := hρ
    set ρ' := ρ.map Uᵀ.mulVec with hρ'
    have hρ'p : IsProbabilityMeasure ρ' := by rw [hρ']; infer_instance
    have hback : ρ = ρ'.map U.mulVec := by
      rw [hρ', Measure.map_map hUm hUtm]
      have : U.mulVec ∘ Uᵀ.mulVec = id := funext hinv'
      rw [this, Measure.map_id]
    have hUt : Uᵀᵀ * Uᵀ = 1 := by rw [Matrix.transpose_transpose]; exact hU2
    have hi : ∀ i, Integrable (fun x ↦ x i ^ 2) ρ' := by
      intro i
      rw [hρ', integrable_map_measure ((measurable_pi_apply i).pow_const 2).aestronglyMeasurable
        hUtm.aemeasurable]
      refine hρi.mono' (((measurable_pi_apply i).comp hUtm).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      change ‖(Uᵀ *ᵥ x) i ^ 2‖ ≤ ∑ i, x i ^ 2
      rw [norm_of_nonneg (sq_nonneg _), ← sum_sq_mulVec hUt x]
      exact Finset.single_le_sum (f := fun i ↦ (Uᵀ *ᵥ x) i ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i)
    have hpow : ∑ i, ∫ x, x i ^ 2 ∂ρ' ≤ n * P := by
      rw [← integral_finsetSum _ fun i _ ↦ hi i, hρ', integral_map hUtm.aemeasurable
        (show Measurable fun x : Fin n → ℝ ↦ ∑ i, x i ^ 2 by fun_prop).aestronglyMeasurable]
      simp only [sum_sq_mulVec hUt]
      exact hρP
    have h1 : mutualInfoMeasure (ρ ⊗ₘ additiveNoiseKernel ν) ≤
        mutualInfoMeasure (ρ' ⊗ₘ additiveNoiseKernel ν') := by
      conv_lhs => rw [hback]
      rw [hjoint ρ']
      exact mutualInfoMeasure_map_prodMap_le _ hUm hUm
    refine h1.trans ((mutualInfoMeasure_parallel_le (b := fun i ↦ a i + k i) ha
      (fun i ↦ by linarith [hk0 i]) ρ' hi).trans (ENNReal.ofReal_le_ofReal ?_))
    have hbθ : ∀ i, θ ≤ a i + k i := fun i ↦ by
      have := le_max_left (θ - a i) 0
      simp only [hk]; linarith
    have hkθ : ∀ i, k i / (a i + k i) = k i / θ := by
      intro i
      rcases le_total (θ - a i) 0 with h | h
      · simp [hk, max_eq_right h]
      · have : a i + k i = θ := by simp only [hk, max_eq_left h]; ring
        rw [this]
    have hterm : ∀ i, (∫ x, x i ^ 2 ∂ρ' + a i) / (a i + k i) - 1 ≤
        (∫ x, x i ^ 2 ∂ρ') / θ - k i / θ := by
      intro i
      have hb : 0 < a i + k i := hθ0.trans_le (hbθ i)
      have h2 : (∫ x, x i ^ 2 ∂ρ') / (a i + k i) ≤ (∫ x, x i ^ 2 ∂ρ') / θ :=
        div_le_div_of_nonneg_left (integral_nonneg fun x ↦ sq_nonneg _) hθ0 (hbθ i)
      have h3 : a i / (a i + k i) - 1 = -(k i / (a i + k i)) := by field_simp; ring
      rw [add_div, add_sub_assoc, h3, hkθ]
      linarith
    calc ∑ i, (1 / 2 * log ((a i + k i) / a i) +
          1 / 2 * ((∫ x, x i ^ 2 ∂ρ' + a i) / (a i + k i) - 1))
        ≤ ∑ i, (1 / 2 * log ((a i + k i) / a i) +
          1 / 2 * ((∫ x, x i ^ 2 ∂ρ') / θ - k i / θ)) :=
          Finset.sum_le_sum fun i _ ↦ by linarith [hterm i]
      _ = L + 1 / 2 * ((∑ i, ∫ x, x i ^ 2 ∂ρ') / θ - (∑ i, k i) / θ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_div]
      _ ≤ L + 1 / 2 * ((n * P) / θ - (n * P') / θ) := by
          rw [show ∑ i, k i = n * P' from hsum]
          gcongr
      _ = L + n * ((P - P') / (2 * θ)) := by field_simp
      _ ≤ _ := by
          have : 0 ≤ P - P' := by linarith
          gcongr
  · have hset : MeasurableSet {x : Fin n → ℝ | ∑ i, x i ^ 2 ≤ n * P} :=
      measurableSet_le (by fun_prop) measurable_const
    rw [Measure.map_apply hUm hset.compl]
    have h1 := pi_add_le_sum_le (fun i ↦ gaussianReal 0 (k i).toNNReal)
      (L := fun _ z ↦ z ^ 2) (fun i ↦ memLp_two_sq_gaussianReal 0 _)
      (V := n * ((P' + A.trace / n) * P' * gaussianFourthMoment)) (t := n * (P - P'))
      (m := n * P') ?_ (mul_pos hn' (sub_pos.2 hP)) ?_
    · refine (measure_mono fun x hx ↦ ?_).trans h1
      have hx' : ¬ ∑ i, (U *ᵥ x) i ^ 2 ≤ n * P := hx
      rw [sum_sq_mulVec hU1, not_le] at hx'
      change n * P' + n * (P - P') ≤ ∑ i, x i ^ 2
      linarith
    · calc _ ≤ ∑ i, θ * k i * gaussianFourthMoment := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            refine (variance_le_expectation_sq (by fun_prop)).trans ?_
            have h2 : ∫ z, ((fun z : ℝ ↦ z ^ 2) ^ 2) z ∂gaussianReal 0 (k i).toNNReal =
                k i ^ 2 * gaussianFourthMoment := by
              rw [← integral_pow_four_gaussianReal (hk0 i)]
              exact integral_congr_ae (Eventually.of_forall fun z ↦ by
                simp only [Pi.pow_apply]; ring)
            rw [h2, sq]
            have h3 : k i ≤ θ := max_le (by linarith [ha i]) hθ0.le
            have := gaussianFourthMoment_nonneg
            have := hk0 i
            gcongr
        _ = θ * (n * P') * gaussianFourthMoment := by
            rw [← Finset.sum_mul, ← Finset.mul_sum, show ∑ i, k i = n * P' from hsum]
        _ ≤ (P' + A.trace / n) * (n * P') * gaussianFourthMoment := by
            have := gaussianFourthMoment_nonneg
            rw [← htr]
            gcongr
        _ = _ := by ring
    · simp only [integral_sq_gaussianReal (hk0 _)]
      exact hsum.le
  · intro γ
    set B' : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
      {z | γ ≤ ∑ i, gaussianInfo (a i) (a i + k i) (z.1 i) (z.2 i)} with hB'
    have hB'm : MeasurableSet B' := by
      simp only [hB', gaussianInfo]
      exact measurableSet_le (by fun_prop) (by fun_prop)
    have hBm : MeasurableSet (Prod.map Uᵀ.mulVec Uᵀ.mulVec ⁻¹' B') := (hUtm.prodMap hUtm) hB'm
    have hcoord : Prod.map Uᵀ.mulVec Uᵀ.mulVec ∘ Prod.map U.mulVec U.mulVec =
        (id : (Fin n → ℝ) × (Fin n → ℝ) → _) := by
      funext z
      exact Prod.ext (hinv z.1) (hinv z.2)
    refine ⟨Prod.map Uᵀ.mulVec Uᵀ.mulVec ⁻¹' B', hBm, fun x ↦ ?_, fun t ht hγ ↦ ?_⟩
    · have hout : additiveNoiseKernel ν ∘ₘ μ'.map U.mulVec =
          (additiveNoiseKernel ν' ∘ₘ μ').map U.mulVec := by
        rw [← Measure.snd_compProd, ← Measure.snd_compProd, hjoint μ']
        exact snd_map_prodMap _ hUm hUm
      rw [hout, Measure.map_apply hUm (measurable_prodMk_left hBm),
        additiveNoiseKernel_pi_gaussianReal_comp ha hk0]
      refine le_trans (measure_mono fun y hy ↦ ?_) (pi_gaussian_section_le ha
        (fun i ↦ by linarith [ha i, hk0 i]) (Uᵀ *ᵥ x) γ)
      have hy' : γ ≤ ∑ i, gaussianInfo (a i) (a i + k i) ((Uᵀ *ᵥ x) i) ((Uᵀ *ᵥ (U *ᵥ y)) i) := hy
      rwa [hinv] at hy'
    · rw [hjoint μ', Measure.map_apply (hUm.prodMap hUm) hBm.compl]
      refine le_trans (measure_mono fun z hz ↦ ?_) (pi_gaussian_joint_le ha hk0 ht)
      have hz' : ¬ γ ≤ ∑ i, gaussianInfo (a i) (a i + k i) ((Uᵀ *ᵥ (U *ᵥ z.1)) i)
        ((Uᵀ *ᵥ (U *ᵥ z.2)) i) := hz
      rw [hinv, hinv, not_le] at hz'
      exact hz'.le.trans hγ

end Block

end InformationTheory
