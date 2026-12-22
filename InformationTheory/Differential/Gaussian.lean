module

public import InformationTheory.Differential.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Gaussian and exponential densities: entropy and maximum entropy

* `gaussianDensity a`: the density on `ℝⁿ` of the centred Gaussian law whose quadratic form is
  `a` (the inverse of the covariance matrix),
  `√(det a) / (2π)^{n/2} * exp (-½ ∑ᵢⱼ aᵢⱼ xᵢ xⱼ)`.

The entropies: `log (√(2πe) σ)` for the Gaussian of standard deviation `σ` on `ℝ`,
`log ((2πe)^{n/2} (det a)^{-1/2})` on `ℝⁿ`, `log (e a)` for the exponential density of mean `a`.

The maximum entropy laws: among densities on `ℝ` with second moment `σ²`, the centred Gaussian of
variance `σ²`; among densities on `ℝⁿ` with second moments `Aᵢⱼ`, the centred Gaussian of
covariance `A`; among densities on the half line `x > 0` with mean `a`, the exponential density
of mean `a`. Each is the unique maximiser, up to a null set.

## Main definitions

* `InformationTheory.gaussianDensity`

## Main statements

* `InformationTheory.diffEntropy_gaussianPDFReal`, `InformationTheory.diffEntropy_gaussianDensity`,
  `InformationTheory.diffEntropy_exponentialPDFReal`
* `InformationTheory.diffEntropy_le_diffEntropy_gaussianPDFReal`,
  `InformationTheory.diffEntropy_le_diffEntropy_gaussianDensity`,
  `InformationTheory.diffEntropy_le_log_exp_mul` and their cases of equality
* `InformationTheory.eq_gaussianPDFReal_of_stationary`,
  `InformationTheory.eq_gaussianDensity_of_stationary`,
  `InformationTheory.eq_exponential_of_stationary`: the solutions of the conditions that the
  calculus of variations gives for a stationary entropy under the constraints
* `InformationTheory.integrable_exp_neg_sum_mul_mul_iff`: the exponential of minus a quadratic form
  is integrable over `ℝⁿ` exactly when the form is positive definite
-/

@[expose] public section

open MeasureTheory Real ProbabilityTheory

open scoped NNReal

namespace InformationTheory

section Gaussian

variable {n : ℕ}

/-- The density on `ℝⁿ` of the centred Gaussian law with quadratic form `a`, that is with
covariance matrix `a⁻¹`: `√(det a) / (2π)^{n/2} * exp (-½ ∑ᵢⱼ aᵢⱼ xᵢ xⱼ)`. -/
noncomputable def gaussianDensity (a : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  √a.det / (2 * π) ^ ((n : ℝ) / 2) * exp (-(1 / 2) * ∑ i, ∑ j, a i j * x i * x j)

/-- The Gaussian density with quadratic form `N⁻¹ I` is the product of `n` centred Gaussian
densities of variance `N`. -/
theorem gaussianDensity_inv_smul_one {N : ℝ} (hN : 0 < N) :
    gaussianDensity (N⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      fun x ↦ ∏ i, gaussianPDFReal 0 N.toNNReal (x i) := by
  ext x
  have h2 : ((2 * π) ^ ((n : ℝ) / 2) : ℝ) = √(2 * π) ^ n := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul (by positivity)]
    congr 1
    ring
  simp only [gaussianPDFReal, Real.coe_toNNReal N hN.le, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← exp_sum, gaussianDensity,
    Matrix.det_smul, Matrix.det_one, mul_one, h2]
  congr 1
  · have h3 : √((N⁻¹ : ℝ) ^ n) = √N⁻¹ ^ n := by
      rw [sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_natCast, ← rpow_natCast, ← rpow_mul (by positivity),
        ← rpow_mul (by positivity), mul_comm]
    rw [h3, sqrt_mul (by positivity : 0 ≤ 2 * π), sqrt_inv, mul_inv, mul_pow, inv_pow √(2 * π),
      div_eq_mul_inv, mul_comm]
  · congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Matrix.one_apply_ne hj.symm])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, sub_zero]
    field_simp

private theorem integral_sq_mul_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x, (x - m) ^ 2 * gaussianPDFReal m v x = v := by
  have h := variance_fun_id_gaussianReal (μ := m) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal,
    integral_gaussianReal_eq_integral_smul hv] at h
  rw [← h]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [mul_comm])

private theorem integrable_sq_mul_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable fun x ↦ (x - m) ^ 2 * gaussianPDFReal m v x :=
  .of_integral_ne_zero (by rw [integral_sq_mul_gaussianPDFReal m hv]; exact_mod_cast hv)

private theorem integral_id_mul_gaussianPDFReal :
    ∫ x, x * gaussianPDFReal 0 1 x = 0 := by
  have h := integral_id_gaussianReal (μ := 0) (v := 1)
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at h
  refine Eq.trans ?_ h
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)

private theorem integrable_id_mul_gaussianPDFReal :
    Integrable fun x ↦ x * gaussianPDFReal 0 1 x := by
  refine ((integrable_gaussianPDFReal 0 1).add
    (integrable_sq_mul_gaussianPDFReal 0 one_ne_zero)).mono'
    (measurable_id.mul (measurable_gaussianPDFReal 0 1)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have h := gaussianPDFReal_nonneg 0 1 x
  rw [norm_mul, Real.norm_of_nonneg h, Real.norm_eq_abs]
  simp only [Pi.add_apply, sub_zero]
  have h1 : |x| ≤ 1 + x ^ 2 := by nlinarith [sq_abs x, sq_nonneg (|x| - 1), abs_nonneg x]
  nlinarith

/-- The standard Gaussian density `∏ᵢ φ(yᵢ)` on `ℝⁿ`. -/
private noncomputable def stdDensity (y : Fin n → ℝ) : ℝ :=
  ∏ i, gaussianPDFReal 0 1 (y i)

private theorem isProbDensity_stdDensity : IsProbDensity (stdDensity (n := n)) := by
  refine ⟨fun y ↦ Finset.prod_nonneg fun i _ ↦ gaussianPDFReal_nonneg _ _ _,
    Integrable.fintype_prod fun _ ↦ integrable_gaussianPDFReal 0 1, ?_⟩
  exact (integral_fintype_prod_volume_eq_prod fun (_ : Fin n) x ↦ gaussianPDFReal 0 1 x).trans
    (by simp [integral_gaussianPDFReal_eq_one 0 one_ne_zero])

private theorem mul_mul_stdDensity (k l : Fin n) (y : Fin n → ℝ) :
    y k * y l * stdDensity y =
      ∏ i, ((if i = k then y i else 1) * (if i = l then y i else 1)) *
        gaussianPDFReal 0 1 (y i) := by
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Fintype.prod_ite_eq',
    Fintype.prod_ite_eq', stdDensity]

private theorem integrable_mul_mul_stdDensity (k l : Fin n) :
    Integrable fun y : Fin n → ℝ ↦ y k * y l * stdDensity y := by
  simp only [mul_mul_stdDensity]
  refine Integrable.fintype_prod (f := fun i x ↦ ((if i = k then x else 1) *
    (if i = l then x else 1)) * gaussianPDFReal 0 1 x) fun i ↦ ?_
  by_cases h1 : i = k <;> by_cases h2 : i = l
  · simpa [h1, h2, ← sq, h1.symm.trans h2] using
      integrable_sq_mul_gaussianPDFReal 0 (v := 1) one_ne_zero
  · simpa only [h1, h2, ite_true, ite_false, mul_one, ite_eq_right (h1 ▸ h2)] using
      integrable_id_mul_gaussianPDFReal
  · simpa only [h1, h2, ite_true, ite_false, one_mul, ite_eq_right (h2 ▸ h1)] using
      integrable_id_mul_gaussianPDFReal
  · simpa only [h1, h2, ite_false, one_mul] using integrable_gaussianPDFReal 0 1

private theorem integral_mul_mul_stdDensity (k l : Fin n) :
    ∫ y : Fin n → ℝ, y k * y l * stdDensity y = (1 : Matrix (Fin n) (Fin n) ℝ) k l := by
  simp only [mul_mul_stdDensity]
  rw [integral_fintype_prod_volume_eq_prod fun i x ↦ ((if i = k then x else 1) *
    (if i = l then x else 1)) * gaussianPDFReal 0 1 x]
  by_cases h : k = l
  · subst h
    rw [Matrix.one_apply_eq]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    by_cases h1 : i = k
    · simpa [h1, ← sq] using integral_sq_mul_gaussianPDFReal 0 (v := 1) one_ne_zero
    · simpa [h1] using integral_gaussianPDFReal_eq_one 0 one_ne_zero
  · rw [Matrix.one_apply_ne h]
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    simpa [h] using integral_id_mul_gaussianPDFReal

/-- A positive definite matrix is `Bᵀ B` for an invertible `B`. -/
private theorem exists_transpose_mul_self {a : Matrix (Fin n) (Fin n) ℝ} (ha : a.PosDef) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, a = B.transpose * B ∧ B.det ≠ 0 := by
  open scoped MatrixOrder in
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 ha.posSemidef.nonneg
  have hB' : a = B.transpose * B := by
    rw [hB, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  refine ⟨B, hB', fun h ↦ ha.det_pos.ne' ?_⟩
  rw [hB', Matrix.det_mul, h, mul_zero]

private theorem sum_sum_transpose_mul_self (B : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    ∑ i, ∑ j, (B.transpose * B) i j * x i * x j = ∑ k, (B.mulVec x k) ^ 2 := by
  have h : ∀ k, (B.mulVec x k) ^ 2 = ∑ i, ∑ j, B k i * B k j * x i * x j := fun k ↦ by
    rw [sq, Matrix.mulVec, dotProduct, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [h, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun k i ↦ ∑ j, B k i * B k j * x i * x j)]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm

/-- In the coordinates `y = B x`, the Gaussian density of quadratic form `Bᵀ B` is the standard
one. -/
private theorem gaussianDensity_transpose_mul_self (B : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    gaussianDensity (B.transpose * B) x = |B.det| * stdDensity (B.mulVec x) := by
  have h1 : stdDensity (B.mulVec x) = gaussianDensity 1 (B.mulVec x) := by
    have h := gaussianDensity_inv_smul_one (n := n) one_pos
    rw [inv_one, one_smul, Real.toNNReal_one] at h
    rw [h, stdDensity]
  have h2 := sum_sum_transpose_mul_self (1 : Matrix (Fin n) (Fin n) ℝ) (B.mulVec x)
  rw [Matrix.transpose_one, one_mul, Matrix.one_mulVec] at h2
  rw [h1, gaussianDensity, gaussianDensity, sum_sum_transpose_mul_self, h2, Matrix.det_mul,
    Matrix.det_transpose, sqrt_mul_self_eq_abs, Matrix.det_one, sqrt_one]
  ring

private theorem map_mulVec_volume {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0) :
    Measure.map B.mulVec volume = ENNReal.ofReal |B.det⁻¹| • volume := by
  rw [← Real.map_matrix_volume_pi_eq_smul_volume_pi hB]
  rfl

private theorem measurableEmbedding_mulVec {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0) :
    MeasurableEmbedding B.mulVec := by
  have hu : IsUnit B.det := isUnit_iff_ne_zero.2 hB
  refine Continuous.measurableEmbedding (by fun_prop) ?_
  exact Function.LeftInverse.injective (g := B⁻¹.mulVec) fun x ↦ by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]

private theorem integral_abs_det_mul_comp_mulVec {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0)
    (f : (Fin n → ℝ) → ℝ) : ∫ x, |B.det| * f (B.mulVec x) = ∫ y, f y := by
  rw [integral_const_mul, ← (measurableEmbedding_mulVec hB).integral_map, map_mulVec_volume hB,
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, ← mul_assoc,
    ← abs_mul, mul_inv_cancel₀ hB, abs_one, one_mul]

private theorem integrable_abs_det_mul_comp_mulVec {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.det ≠ 0) {f : (Fin n → ℝ) → ℝ} (hf : Integrable f) :
    Integrable fun x ↦ |B.det| * f (B.mulVec x) := by
  refine Integrable.const_mul ?_ _
  refine ((measurableEmbedding_mulVec hB).integrable_map_iff (g := f)).1 ?_
  rw [map_mulVec_volume hB]
  exact hf.smul_measure ENNReal.ofReal_ne_top

private theorem integrable_integral_mul_mul_gaussianDensity {a : Matrix (Fin n) (Fin n) ℝ}
    (ha : a.PosDef) (i j : Fin n) :
    Integrable (fun x ↦ x i * x j * gaussianDensity a x) ∧
      ∫ x, x i * x j * gaussianDensity a x = a⁻¹ i j := by
  obtain ⟨B, rfl, hB⟩ := exists_transpose_mul_self ha
  have hu : IsUnit B.det := isUnit_iff_ne_zero.2 hB
  let f : (Fin n → ℝ) → ℝ := fun y ↦
    ∑ k, ∑ l, B⁻¹ i k * B⁻¹ j l * (y k * y l * stdDensity y)
  have hf : Integrable f := integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦
    (integrable_mul_mul_stdDensity k l).const_mul _
  have h : (fun x : Fin n → ℝ ↦ x i * x j * gaussianDensity (B.transpose * B) x) =
      fun x ↦ |B.det| * f (B.mulVec x) := by
    ext x
    have h1 : ∀ i, x i = ∑ k, B⁻¹ i k * B.mulVec x k := fun i ↦ by
      have h2 : B⁻¹.mulVec (B.mulVec x) = x := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
      exact (congrFun h2 i).symm
    rw [gaussianDensity_transpose_mul_self]
    conv_lhs => rw [h1 i, h1 j, Finset.sum_mul_sum]
    simp only [f, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [h]
  refine ⟨integrable_abs_det_mul_comp_mulVec hB hf, ?_⟩
  rw [integral_abs_det_mul_comp_mulVec hB, integral_finsetSum _ fun k _ ↦
    integrable_finsetSum _ fun l _ ↦ (integrable_mul_mul_stdDensity k l).const_mul _]
  simp only [integral_finsetSum _ fun l _ ↦ (integrable_mul_mul_stdDensity _ l).const_mul _,
    integral_const_mul, integral_mul_mul_stdDensity, Matrix.mul_inv_rev, Matrix.mul_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Matrix.transpose_nonsing_inv, Matrix.transpose_apply]

/-- For a positive definite quadratic form, `gaussianDensity a` is a probability density. -/
theorem isProbDensity_gaussianDensity {a : Matrix (Fin n) (Fin n) ℝ} (ha : a.PosDef) :
    IsProbDensity (gaussianDensity a) := by
  obtain ⟨B, rfl, hB⟩ := exists_transpose_mul_self ha
  have h : gaussianDensity (B.transpose * B) = fun x ↦ |B.det| * stdDensity (B.mulVec x) :=
    funext (gaussianDensity_transpose_mul_self B)
  have hs := isProbDensity_stdDensity (n := n)
  rw [h]
  exact ⟨fun x ↦ mul_nonneg (abs_nonneg _) (hs.1 _),
    integrable_abs_det_mul_comp_mulVec hB hs.2.1,
    (integral_abs_det_mul_comp_mulVec hB _).trans hs.2.2⟩

/-- The second moments of `gaussianDensity a` are the entries of `a⁻¹`. -/
theorem integral_mul_mul_gaussianDensity {a : Matrix (Fin n) (Fin n) ℝ} (ha : a.PosDef)
    (i j : Fin n) : ∫ x, x i * x j * gaussianDensity a x = a⁻¹ i j := by
  exact (integrable_integral_mul_mul_gaussianDensity ha i j).2

/-- If `∏ᵢ exp (-lᵢ yᵢ²)` is integrable over `ℝⁿ`, every `lᵢ` is positive: by Fubini's theorem the
function is integrable in the coordinate `yᵢ` for almost all values of the others. -/
private theorem pos_of_integrable_prod_exp_neg_mul_sq {n : ℕ} {l : Fin n → ℝ}
    (h : Integrable fun y : Fin n → ℝ ↦ ∏ i, exp (-l i * y i ^ 2)) (i : Fin n) : 0 < l i := by
  cases n with
  | zero => exact i.elim0
  | succ k =>
    have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i).symm
    have h1 := (he.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 h
    obtain ⟨z, hz⟩ := h1.prod_left_ae.exists
    rw [← integrable_exp_neg_mul_sq_iff]
    have hc : ∏ j, exp (-l (i.succAbove j) * z j ^ 2) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j _ ↦ (exp_pos _).ne'
    refine (hz.mul_const (∏ j, exp (-l (i.succAbove j) * z j ^ 2))⁻¹).congr
      (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv_apply, Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove]
    rw [mul_inv_cancel_right₀ hc]

private theorem sum_sum_eq_dotProduct_mulVec (a : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    ∑ i, ∑ j, a i j * x i * x j = x ⬝ᵥ a.mulVec x := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- For a symmetric matrix `a`, the function `exp (-∑ᵢⱼ aᵢⱼ xᵢ xⱼ)` is integrable over `ℝⁿ` exactly
when `a` is positive definite. If it is integrable, a rotation to the principal axes of `a` makes it
the product of the functions `exp (-λᵢ yᵢ²)`, with `λᵢ` the eigenvalues, and by Fubini's theorem
each of them is integrable over `ℝ`, so that `λᵢ > 0`. -/
theorem integrable_exp_neg_sum_mul_mul_iff {a : Matrix (Fin n) (Fin n) ℝ} (ha : a.IsHermitian) :
    Integrable (fun x : Fin n → ℝ ↦ exp (-∑ i, ∑ j, a i j * x i * x j)) ↔ a.PosDef := by
  refine ⟨fun h ↦ ha.posDef_iff_eigenvalues_pos.2 fun i ↦ ?_, fun h ↦ ?_⟩
  · let U : Matrix (Fin n) (Fin n) ℝ := ha.eigenvectorUnitary
    have hU : U.transpose * U = 1 := by
      have := Unitary.coe_star_mul_self ha.eigenvectorUnitary
      rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
    have hdet : U.det ≠ 0 := fun h0 ↦ by
      have := congrArg Matrix.det hU
      rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
      exact zero_ne_one this
    have hdiag : U.transpose * a * U = Matrix.diagonal ha.eigenvalues := by
      have := ha.conjStarAlgAut_star_eigenvectorUnitary
      rw [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] at this
      exact this
    have hform : ∀ y : Fin n → ℝ, ∑ i, ∑ j, a i j * U.mulVec y i * U.mulVec y j =
        ∑ i, ha.eigenvalues i * y i ^ 2 := fun y ↦ by
      rw [sum_sum_eq_dotProduct_mulVec, Matrix.mulVec_mulVec, ← Matrix.vecMul_transpose,
        ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hdiag, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mulVec_diagonal]; ring
    refine pos_of_integrable_prod_exp_neg_mul_sq (l := ha.eigenvalues) ?_ i
    refine ((integrable_abs_det_mul_comp_mulVec hdet h).const_mul |U.det|⁻¹).congr
      (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [hform, ← exp_sum]
    rw [inv_mul_cancel_left₀ (abs_ne_zero.2 hdet), ← Finset.sum_neg_distrib]
    simp only [neg_mul]
  · have h2 : ((2 : ℝ) • a).PosDef := h.smul two_pos
    have hc : √((2 : ℝ) • a).det / (2 * π) ^ ((n : ℝ) / 2) ≠ 0 := by
      have := h2.det_pos
      positivity
    refine ((isProbDensity_gaussianDensity h2).2.1.const_mul
      (√((2 : ℝ) • a).det / (2 * π) ^ ((n : ℝ) / 2))⁻¹).congr
      (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [gaussianDensity]
    rw [inv_mul_cancel_left₀ hc]
    simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    congr 1
    ring

private theorem isProbDensity_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    IsProbDensity (gaussianPDFReal m v) :=
  ⟨gaussianPDFReal_nonneg m v, integrable_gaussianPDFReal m v,
    integral_gaussianPDFReal_eq_one m hv⟩

/-- The logarithm of the Gaussian density is a combination of `1` and `(x - m)²`, so that its mean
depends on `p` only through the constraints. -/
private theorem integral_mul_log_gaussianPDFReal (m : ℝ) {σ : ℝ} (hσ : 0 < σ) {p : ℝ → ℝ}
    (hp : IsProbDensity p) (hi : Integrable fun x ↦ (x - m) ^ 2 * p x)
    (h₂ : ∫ x, (x - m) ^ 2 * p x = σ ^ 2) :
    Integrable (fun x ↦ p x * log (gaussianPDFReal m (σ ^ 2).toNNReal x)) ∧
      ∫ x, p x * log (gaussianPDFReal m (σ ^ 2).toNNReal x) =
        -log (√(2 * π * exp 1) * σ) := by
  have h : (fun x ↦ p x * log (gaussianPDFReal m (σ ^ 2).toNNReal x)) =
      fun x ↦ p x * -log (√(2 * π * σ ^ 2)) - (x - m) ^ 2 * p x * (2 * σ ^ 2)⁻¹ := by
    ext x
    rw [gaussianPDFReal, Real.coe_toNNReal _ (sq_nonneg σ), log_mul (by positivity)
      (exp_pos _).ne', log_exp, log_inv]
    ring
  rw [h]
  refine ⟨(hp.2.1.mul_const _).sub (hi.mul_const _), ?_⟩
  rw [integral_sub (hp.2.1.mul_const _) (hi.mul_const _), integral_mul_const, integral_mul_const,
    hp.2.2, h₂, sqrt_mul (by positivity) (σ ^ 2), sqrt_sq hσ.le, sqrt_mul (by positivity) (exp 1),
    log_mul (by positivity) hσ.ne', log_mul (by positivity) hσ.ne',
    log_mul (by positivity) (by positivity), log_sqrt (exp_pos 1).le, log_exp]
  field_simp
  ring

/-- The entropy of the Gaussian density of mean `m` and standard deviation `σ` is
`log (√(2πe) σ)`. -/
theorem diffEntropy_gaussianPDFReal (m : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    diffEntropy (gaussianPDFReal m (σ ^ 2).toNNReal) = log (√(2 * π * exp 1) * σ) := by
  have hv : (σ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (by positivity)).ne'
  have h := integral_mul_log_gaussianPDFReal m hσ (isProbDensity_gaussianPDFReal m hv)
    (integrable_sq_mul_gaussianPDFReal m hv)
    ((integral_sq_mul_gaussianPDFReal m hv).trans (Real.coe_toNNReal _ (sq_nonneg σ)))
  rw [diffEntropy, ← neg_neg (log _), ← h.2, ← integral_neg]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [negMulLog])

private theorem gaussianDensity_pos {a : Matrix (Fin n) (Fin n) ℝ} (ha : a.PosDef)
    (x : Fin n → ℝ) : 0 < gaussianDensity a x := by
  have := ha.det_pos
  unfold gaussianDensity
  positivity

/-- The logarithm of the Gaussian density is a combination of `1` and of the products `xᵢ xⱼ`, so
that its mean depends on `p` only through the second moments. -/
private theorem integral_mul_log_gaussianDensity {a : Matrix (Fin n) (Fin n) ℝ} (ha : a.PosDef)
    {p : (Fin n → ℝ) → ℝ} (hp : IsProbDensity p)
    (hm : ∀ i j, Integrable fun x ↦ x i * x j * p x)
    (hA : ∀ i j, ∫ x, x i * x j * p x = a⁻¹ i j) :
    Integrable (fun x ↦ p x * log (gaussianDensity a x)) ∧
      ∫ x, p x * log (gaussianDensity a x) =
        -log ((2 * π * exp 1) ^ ((n : ℝ) / 2) * a.det ^ (-(1 : ℝ) / 2)) := by
  have hd := ha.det_pos
  have h : (fun x ↦ p x * log (gaussianDensity a x)) =
      fun x ↦ p x * log (√a.det / (2 * π) ^ ((n : ℝ) / 2)) +
        ∑ i, ∑ j, -(1 / 2) * a i j * (x i * x j * p x) := by
    ext x
    rw [gaussianDensity, log_mul (by positivity) (exp_pos _).ne', log_exp, mul_add]
    congr 1
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hs : Integrable fun x : Fin n → ℝ ↦ ∑ i, ∑ j, -(1 / 2) * a i j * (x i * x j * p x) :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hm i j).const_mul _
  have ht : ∑ i, ∑ j, a i j * a⁻¹ i j = n := by
    have hsymm : a⁻¹.transpose = a⁻¹ := by
      have := ha.inv.isHermitian.eq
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
    have h1 : (a * a⁻¹).trace = n := by
      rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hd.ne'), Matrix.trace_one,
        Fintype.card_fin]
    rw [← h1, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Matrix.transpose_apply a⁻¹ i j, hsymm]
  rw [h]
  refine ⟨(hp.2.1.mul_const _).add hs, ?_⟩
  rw [integral_add (hp.2.1.mul_const _) hs, integral_mul_const, hp.2.2, integral_finsetSum _
    fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hm i j).const_mul _]
  simp only [integral_finsetSum _ fun j _ ↦ (hm _ j).const_mul _, integral_const_mul, hA]
  have h2 : ∑ i, ∑ j, -(1 / 2) * a i j * a⁻¹ i j = -(1 / 2) * n := by
    rw [← ht, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h2, log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_rpow (by positivity), log_rpow (by positivity), log_rpow hd, log_sqrt hd.le,
    log_mul (by positivity) (exp_pos 1).ne', log_exp]
  ring

/-- The matrix of the second moments of a density is positive definite: a density does not
concentrate on a hyperplane. -/
private theorem posDef_of_integral_mul_mul {p : (Fin n → ℝ) → ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hp : IsProbDensity p)
    (hm : ∀ i j, Integrable fun x ↦ x i * x j * p x) (hA : ∀ i j, ∫ x, x i * x j * p x = A i j) :
    A.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    rw [Matrix.conjTranspose_apply, star_trivial, ← hA, ← hA]
    simp only [mul_comm]
  · intro v hv
    have hq : (fun x : Fin n → ℝ ↦ (v ⬝ᵥ x) ^ 2 * p x) =
        fun x ↦ ∑ i, ∑ j, v i * v j * (x i * x j * p x) := by
      ext x
      rw [sq, dotProduct, Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hqi : Integrable fun x : Fin n → ℝ ↦ (v ⬝ᵥ x) ^ 2 * p x := by
      rw [hq]
      exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        (hm i j).const_mul _
    have hI : star v ⬝ᵥ A.mulVec v = ∫ x : Fin n → ℝ, (v ⬝ᵥ x) ^ 2 * p x := by
      rw [hq, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        (hm i j).const_mul _]
      simp only [integral_finsetSum _ fun j _ ↦ (hm _ j).const_mul _, integral_const_mul, hA,
        star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h0 : ∀ x : Fin n → ℝ, 0 ≤ (v ⬝ᵥ x) ^ 2 * p x :=
      fun x ↦ mul_nonneg (sq_nonneg _) (hp.1 x)
    rw [hI]
    refine (integral_nonneg h0).lt_of_ne fun h ↦ ?_
    have h1 := (integral_eq_zero_iff_of_nonneg h0 hqi).1 h.symm
    let L : (Fin n → ℝ) →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ v
    have h2 : volume (LinearMap.ker L : Set (Fin n → ℝ)) = 0 := by
      refine Measure.addHaar_submodule volume _ fun h ↦ hv ?_
      have h3 : v ∈ LinearMap.ker L := h ▸ Submodule.mem_top
      exact dotProduct_self_eq_zero.1 h3
    have h3 : p =ᵐ[volume] 0 := by
      filter_upwards [h1, measure_eq_zero_iff_ae_notMem.1 h2] with x hx hx'
      refine (mul_eq_zero.1 hx).resolve_left fun h ↦ hx' ?_
      exact pow_eq_zero_iff two_ne_zero |>.1 h
    have h4 := hp.2.2
    rw [integral_congr_ae h3] at h4
    simp at h4

/-- The entropy of the Gaussian density on `ℝⁿ` with quadratic form `a` is
`log ((2πe)^{n/2} (det a)^{-1/2})`. -/
theorem diffEntropy_gaussianDensity {a : Matrix (Fin n) (Fin n) ℝ} (ha : a.PosDef) :
    diffEntropy (gaussianDensity a) =
      log ((2 * π * exp 1) ^ ((n : ℝ) / 2) * a.det ^ (-(1 : ℝ) / 2)) := by
  have h := integral_mul_log_gaussianDensity ha (isProbDensity_gaussianDensity ha)
    (fun i j ↦ (integrable_integral_mul_mul_gaussianDensity ha i j).1)
    (integral_mul_mul_gaussianDensity ha)
  rw [diffEntropy, ← neg_neg (log _), ← h.2, ← integral_neg]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [negMulLog])

/-- Among densities on `ℝ` with second moment `∫ x² p = σ²`, the centred Gaussian of variance
`σ²` has the largest entropy. -/
theorem diffEntropy_le_diffEntropy_gaussianPDFReal {p : ℝ → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hp : IsProbDensity p) (hint : Integrable fun x ↦ negMulLog (p x))
    (h₂ : ∫ x, x ^ 2 * p x = σ ^ 2) :
    diffEntropy p ≤ diffEntropy (gaussianPDFReal 0 (σ ^ 2).toNNReal) := by
  have hi : Integrable fun x ↦ (x - 0) ^ 2 * p x :=
    .of_integral_ne_zero (by simp only [sub_zero, h₂]; positivity)
  have hv : (σ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (by positivity)).ne'
  have h := integral_mul_log_gaussianPDFReal 0 hσ hp hi (by simpa only [sub_zero] using h₂)
  rw [diffEntropy_gaussianPDFReal 0 hσ, ← neg_neg (log _), ← h.2]
  exact diffEntropy_le_neg_integral_mul_log hp (isProbDensity_gaussianPDFReal 0 hv)
    (Filter.Eventually.of_forall fun x hx ↦ absurd hx (gaussianPDFReal_pos 0 _ x hv).ne') hint h.1

/-- The centred Gaussian is the only density of second moment `σ²` with the largest entropy. -/
theorem diffEntropy_eq_diffEntropy_gaussianPDFReal_iff {p : ℝ → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hp : IsProbDensity p) (hint : Integrable fun x ↦ negMulLog (p x))
    (h₂ : ∫ x, x ^ 2 * p x = σ ^ 2) :
    diffEntropy p = diffEntropy (gaussianPDFReal 0 (σ ^ 2).toNNReal) ↔
      p =ᵐ[volume] gaussianPDFReal 0 (σ ^ 2).toNNReal := by
  have hi : Integrable fun x ↦ (x - 0) ^ 2 * p x :=
    .of_integral_ne_zero (by simp only [sub_zero, h₂]; positivity)
  have hv : (σ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (by positivity)).ne'
  have h := integral_mul_log_gaussianPDFReal 0 hσ hp hi (by simpa only [sub_zero] using h₂)
  rw [diffEntropy_gaussianPDFReal 0 hσ, ← neg_neg (log _), ← h.2]
  exact diffEntropy_eq_neg_integral_mul_log_iff hp (isProbDensity_gaussianPDFReal 0 hv)
    (Filter.Eventually.of_forall fun x hx ↦ absurd hx (gaussianPDFReal_pos 0 _ x hv).ne') hint h.1

/-- The condition `-1 - log p(x) + λ x² + μ = 0` of the calculus of variations, for the entropy with
the total mass and the second moment `σ²` fixed, has the centred Gaussian density of variance `σ²`
as its only solution among the densities that satisfy the constraints: `p(x) = e^{μ - 1} e^{λ x²}`,
the integrability of `p` makes `λ` negative, and the two constraints determine `μ` and `λ`. -/
theorem eq_gaussianPDFReal_of_stationary {p : ℝ → ℝ} {σ l m : ℝ} (hp : IsProbDensity p)
    (hpos : ∀ x, 0 < p x) (h₂ : ∫ x, x ^ 2 * p x = σ ^ 2)
    (h : ∀ x, -1 - log (p x) + l * x ^ 2 + m = 0) :
    p = gaussianPDFReal 0 (σ ^ 2).toNNReal := by
  have hform : ∀ x, p x = exp (m - 1) * exp (-(-l) * x ^ 2) := fun x ↦ by
    rw [← exp_add, ← exp_log (hpos x)]
    congr 1
    linarith [h x]
  -- the integrability of `p` makes `λ` negative
  have hl : 0 < -l := by
    rw [← integrable_exp_neg_mul_sq_iff]
    refine (hp.2.1.const_mul (exp (m - 1))⁻¹).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [hform x]
    rw [inv_mul_cancel_left₀ (exp_pos _).ne']
  set v : ℝ≥0 := ⟨(2 * -l)⁻¹, by positivity⟩ with hvdef
  have hvl : (v : ℝ) = (2 * -l)⁻¹ := rfl
  have hv : v ≠ 0 := by
    rw [← NNReal.coe_ne_zero, hvl]
    positivity
  have hgauss : ∀ x, p x = exp (m - 1) * √(2 * π * v) * gaussianPDFReal 0 v x := fun x ↦ by
    have hs : √(2 * π * v) ≠ 0 := by
      have : (0 : ℝ) < v := by rw [hvl]; positivity
      positivity
    rw [hform x, gaussianPDFReal, mul_assoc, mul_inv_cancel_left₀ hs]
    congr 2
    rw [hvl, sub_zero]
    field_simp
  -- the total mass determines `μ`, and the second moment `λ`
  have hC : exp (m - 1) * √(2 * π * v) = 1 := by
    have h1 := hp.2.2
    simp_rw [hgauss] at h1
    rwa [integral_const_mul, integral_gaussianPDFReal_eq_one 0 hv, mul_one] at h1
  have hpg : p = gaussianPDFReal 0 v := funext fun x ↦ by rw [hgauss x, hC, one_mul]
  have hσ : (v : ℝ) = σ ^ 2 := by
    have h1 := integral_sq_mul_gaussianPDFReal 0 hv
    simp only [sub_zero] at h1
    rw [← h1, ← h₂, hpg]
  rw [hpg, ← hσ, Real.toNNReal_coe]

/-- Among densities on `ℝⁿ` with second moments `∫ xᵢ xⱼ p = Aᵢⱼ`, the centred Gaussian of
covariance `A` (quadratic form `A⁻¹`) has the largest entropy. -/
theorem diffEntropy_le_diffEntropy_gaussianDensity {p : (Fin n → ℝ) → ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hp : IsProbDensity p)
    (hint : Integrable fun x ↦ negMulLog (p x))
    (hm : ∀ i j, Integrable fun x ↦ x i * x j * p x) (hA : ∀ i j, ∫ x, x i * x j * p x = A i j) :
    diffEntropy p ≤ diffEntropy (gaussianDensity A⁻¹) := by
  have hPA := posDef_of_integral_mul_mul hp hm hA
  have hinv : A⁻¹⁻¹ = A := Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hPA.det_pos.ne')
  have h := integral_mul_log_gaussianDensity hPA.inv hp hm (by rwa [hinv])
  rw [diffEntropy_gaussianDensity hPA.inv, ← neg_neg (log _), ← h.2]
  exact diffEntropy_le_neg_integral_mul_log hp (isProbDensity_gaussianDensity hPA.inv)
    (Filter.Eventually.of_forall fun x hx ↦ absurd hx (gaussianDensity_pos hPA.inv x).ne') hint h.1

/-- The centred Gaussian is the only density with second moments `A` and the largest entropy. -/
theorem diffEntropy_eq_diffEntropy_gaussianDensity_iff {p : (Fin n → ℝ) → ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hp : IsProbDensity p)
    (hint : Integrable fun x ↦ negMulLog (p x))
    (hm : ∀ i j, Integrable fun x ↦ x i * x j * p x) (hA : ∀ i j, ∫ x, x i * x j * p x = A i j) :
    diffEntropy p = diffEntropy (gaussianDensity A⁻¹) ↔ p =ᵐ[volume] gaussianDensity A⁻¹ := by
  have hPA := posDef_of_integral_mul_mul hp hm hA
  have hinv : A⁻¹⁻¹ = A := Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hPA.det_pos.ne')
  have h := integral_mul_log_gaussianDensity hPA.inv hp hm (by rwa [hinv])
  rw [diffEntropy_gaussianDensity hPA.inv, ← neg_neg (log _), ← h.2]
  exact diffEntropy_eq_neg_integral_mul_log_iff hp (isProbDensity_gaussianDensity hPA.inv)
    (Filter.Eventually.of_forall fun x hx ↦ absurd hx (gaussianDensity_pos hPA.inv x).ne') hint h.1

/-- The condition `-1 - log p(x) + ∑ᵢⱼ λᵢⱼ xᵢ xⱼ + μ = 0` of the calculus of variations, for the
entropy with the total mass and the second moments `Aᵢⱼ` fixed, has the centred Gaussian density of
covariance `A` as its only solution among the densities that satisfy the constraints:
`p(x) = e^{μ - 1} exp (∑ᵢⱼ λᵢⱼ xᵢ xⱼ)`, where only the symmetric part of `λ` counts; the
integrability of `p` makes it negative definite, so that `p` is a multiple of the Gaussian density
of quadratic form `a = -2 λ`; the total mass gives `e^{μ - 1} = √(det a) / (2π)^{n/2}`, and the
second moments `A = a⁻¹`. -/
theorem eq_gaussianDensity_of_stationary {p : (Fin n → ℝ) → ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {l : Matrix (Fin n) (Fin n) ℝ} {m : ℝ} (hp : IsProbDensity p) (hpos : ∀ x, 0 < p x)
    (hA : ∀ i j, ∫ x, x i * x j * p x = A i j)
    (h : ∀ x, -1 - log (p x) + ∑ i, ∑ j, l i j * (x i * x j) + m = 0) :
    (∀ i j, (l i j + l j i) / 2 = -(1 / 2) * A⁻¹ i j) ∧
      exp (m - 1) = √A⁻¹.det / (2 * π) ^ ((n : ℝ) / 2) ∧ p = gaussianDensity A⁻¹ := by
  let a : Matrix (Fin n) (Fin n) ℝ := -(l + l.transpose)
  have ha : ∀ i j, a i j = -(l i j + l j i) := fun i j ↦ rfl
  have hquad : ∀ x : Fin n → ℝ,
      ∑ i, ∑ j, l i j * (x i * x j) = -(1 / 2) * ∑ i, ∑ j, a i j * x i * x j := fun x ↦ by
    have h1 : ∑ i, ∑ j, l j i * (x i * x j) = ∑ i, ∑ j, l i j * (x i * x j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : ∑ i, ∑ j, a i j * x i * x j =
        -(∑ i, ∑ j, l i j * (x i * x j) + ∑ i, ∑ j, l j i * (x i * x j)) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ha]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h2, h1]
    ring
  have hform : ∀ x, p x = exp (m - 1) * exp (-(1 / 2) * ∑ i, ∑ j, a i j * x i * x j) := fun x ↦ by
    rw [← exp_add, ← exp_log (hpos x), ← hquad]
    congr 1
    linarith [h x]
  -- the integrability of `p` makes the quadratic form positive definite
  have haH : a.IsHermitian := Matrix.IsHermitian.ext fun i j ↦ by
    rw [star_trivial, ha, ha, add_comm]
  have hPD : a.PosDef := by
    have h1 : ((1 / 2 : ℝ) • a).PosDef := by
      rw [← integrable_exp_neg_sum_mul_mul_iff (haH.smul (IsSelfAdjoint.all _))]
      refine (hp.2.1.const_mul (exp (m - 1))⁻¹).congr (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [hform x, inv_mul_cancel_left₀ (exp_pos (m - 1)).ne', Matrix.smul_apply,
        smul_eq_mul, mul_assoc, ← Finset.mul_sum, neg_mul]
    have h2 := h1.smul (two_pos (α := ℝ))
    rwa [smul_smul, mul_one_div_cancel two_ne_zero, one_smul] at h2
  -- the total mass determines `μ`
  have hc : 0 < √a.det / (2 * π) ^ ((n : ℝ) / 2) := by
    have := hPD.det_pos
    positivity
  have hg : ∀ x, p x =
      exp (m - 1) / (√a.det / (2 * π) ^ ((n : ℝ) / 2)) * gaussianDensity a x := fun x ↦ by
    rw [hform x, gaussianDensity, ← mul_assoc, div_mul_cancel₀ _ hc.ne']
  have hm : exp (m - 1) = √a.det / (2 * π) ^ ((n : ℝ) / 2) := by
    have h1 := hp.2.2
    simp_rw [hg] at h1
    rwa [integral_const_mul, (isProbDensity_gaussianDensity hPD).2.2, mul_one,
      div_eq_one_iff_eq hc.ne'] at h1
  have hpg : p = gaussianDensity a := funext fun x ↦ by rw [hg x, hm, div_self hc.ne', one_mul]
  -- the second moments determine `λ`
  have hAa : A = a⁻¹ := by
    ext i j
    rw [← hA, hpg, integral_mul_mul_gaussianDensity hPD]
  have hinv : A⁻¹ = a := by
    rw [hAa, Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hPD.det_pos.ne')]
  rw [hinv]
  exact ⟨fun i j ↦ by rw [ha]; ring, hm, hpg⟩

end Gaussian

section Exponential

private theorem exponentialPDFReal_of_nonneg {a x : ℝ} (hx : 0 ≤ x) :
    exponentialPDFReal a⁻¹ x = a⁻¹ * exp (-(a⁻¹ * x)) := by
  simp [exponentialPDFReal, gammaPDFReal, hx]

private theorem integral_mul_exponentialPDFReal (a : ℝ) (f : ℝ → ℝ) :
    ∫ x, f x * exponentialPDFReal a⁻¹ x =
      a⁻¹ * ∫ x in Set.Ioi 0, f x * exp (-(a⁻¹ * x)) := by
  rw [← integral_const_mul, ← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : 0 ≤ x
  · simp only [Set.indicator_of_mem (Set.mem_Ici.2 hx), exponentialPDFReal_of_nonneg hx]
    ring
  · simp [exponentialPDFReal, gammaPDFReal, hx]

private theorem isProbDensity_exponentialPDFReal {a : ℝ} (ha : 0 < a) :
    IsProbDensity (exponentialPDFReal a⁻¹) := by
  have h : ∫ x, exponentialPDFReal a⁻¹ x = 1 := by
    have h1 := integral_mul_exponentialPDFReal a fun _ ↦ 1
    have h2 := integral_rpow_mul_exp_neg_mul_Ioi one_pos (inv_pos.2 ha)
    simp only [sub_self, rpow_zero, one_mul, rpow_one, Gamma_one, mul_one] at h1 h2
    rw [h1, h2]
    field_simp
  exact ⟨exponentialPDFReal_nonneg (inv_pos.2 ha), .of_integral_ne_zero (by simp [h]), h⟩

private theorem integral_id_mul_exponentialPDFReal {a : ℝ} (ha : 0 < a) :
    ∫ x, x * exponentialPDFReal a⁻¹ x = a := by
  have h1 := integral_mul_exponentialPDFReal a fun x ↦ x
  have h2 := integral_rpow_mul_exp_neg_mul_Ioi two_pos (inv_pos.2 ha)
  norm_num at h2
  rw [h1, h2]
  field_simp

/-- On the half line, the logarithm of the exponential density is a combination of `1` and `x`, so
that its mean depends on `p` only through the constraints. -/
private theorem integral_mul_log_exponentialPDFReal {p : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hp : IsProbDensity p) (hp₀ : ∀ x < 0, p x = 0) (h₁ : ∫ x, x * p x = a) :
    Integrable (fun x ↦ p x * log (exponentialPDFReal a⁻¹ x)) ∧
      ∫ x, p x * log (exponentialPDFReal a⁻¹ x) = -log (exp 1 * a) := by
  have hi : Integrable fun x ↦ x * p x := .of_integral_ne_zero (by rw [h₁]; exact ha.ne')
  have h : (fun x ↦ p x * log (exponentialPDFReal a⁻¹ x)) =
      fun x ↦ p x * -log a - x * p x * a⁻¹ := by
    ext x
    rcases lt_or_ge x 0 with hx | hx
    · simp [hp₀ x hx]
    · rw [exponentialPDFReal_of_nonneg hx, log_mul (inv_pos.2 ha).ne' (exp_pos _).ne', log_exp,
        log_inv]
      ring
  rw [h]
  refine ⟨(hp.2.1.mul_const _).sub (hi.mul_const _), ?_⟩
  rw [integral_sub (hp.2.1.mul_const _) (hi.mul_const _), integral_mul_const, integral_mul_const,
    hp.2.2, h₁, log_mul (exp_pos 1).ne' ha.ne', log_exp, mul_inv_cancel₀ ha.ne']
  ring

/-- The exponential density of mean `a`, `x ↦ a⁻¹ exp (-x / a)` on `x ≥ 0`, has entropy
`log (e a)`. -/
theorem diffEntropy_exponentialPDFReal {a : ℝ} (ha : 0 < a) :
    diffEntropy (exponentialPDFReal a⁻¹) = log (exp 1 * a) := by
  have h := integral_mul_log_exponentialPDFReal ha (isProbDensity_exponentialPDFReal ha)
    (fun x hx ↦ by simp [exponentialPDFReal, gammaPDFReal, hx.not_ge])
    (integral_id_mul_exponentialPDFReal ha)
  rw [diffEntropy, ← neg_neg (log _), ← h.2, ← integral_neg]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [negMulLog])

/-- Among densities that vanish on `x ≤ 0` and have mean `a`, the entropy is at most
`log (e a)`. -/
theorem diffEntropy_le_log_exp_mul {p : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hp : IsProbDensity p)
    (hp₀ : ∀ x ≤ 0, p x = 0) (hint : Integrable fun x ↦ negMulLog (p x))
    (h₁ : ∫ x, x * p x = a) :
    diffEntropy p ≤ log (exp 1 * a) := by
  have h := integral_mul_log_exponentialPDFReal ha hp (fun x hx ↦ hp₀ x hx.le) h₁
  rw [← neg_neg (log _), ← h.2]
  refine diffEntropy_le_neg_integral_mul_log hp (isProbDensity_exponentialPDFReal ha)
    (Filter.Eventually.of_forall fun x hx ↦ hp₀ x ?_) hint h.1
  by_contra hx'
  exact (exponentialPDFReal_pos (inv_pos.2 ha) (not_le.1 hx')).ne' hx

/-- The exponential density is the only density on the half line with mean `a` and entropy
`log (e a)`. -/
theorem diffEntropy_eq_log_exp_mul_iff {p : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hp : IsProbDensity p)
    (hp₀ : ∀ x ≤ 0, p x = 0) (hint : Integrable fun x ↦ negMulLog (p x))
    (h₁ : ∫ x, x * p x = a) :
    diffEntropy p = log (exp 1 * a) ↔ p =ᵐ[volume] exponentialPDFReal a⁻¹ := by
  have h := integral_mul_log_exponentialPDFReal ha hp (fun x hx ↦ hp₀ x hx.le) h₁
  rw [← neg_neg (log _), ← h.2]
  refine diffEntropy_eq_neg_integral_mul_log_iff hp (isProbDensity_exponentialPDFReal ha)
    (Filter.Eventually.of_forall fun x hx ↦ hp₀ x ?_) hint h.1
  by_contra hx'
  exact (exponentialPDFReal_pos (inv_pos.2 ha) (not_le.1 hx')).ne' hx

/-- The condition `-1 - log p(x) + λ x + μ = 0` on the half line `x > 0` of the calculus of
variations, for the entropy with the total mass and the mean `a` fixed, has the exponential density
`(1/a) e^{-x/a}` as its only solution among the densities that satisfy the constraints:
`p(x) = e^{μ - 1} e^{λ x}`, the integrability of `p` makes `λ` negative, and the two constraints
determine `μ` and `λ`. -/
theorem eq_exponential_of_stationary {p : ℝ → ℝ} {a l m : ℝ} (hp : IsProbDensity p)
    (hp₀ : ∀ x ≤ 0, p x = 0) (hpos : ∀ x, 0 < x → 0 < p x) (h₁ : ∫ x, x * p x = a)
    (h : ∀ x, 0 < x → -1 - log (p x) + l * x + m = 0) :
    ∀ x, 0 < x → p x = 1 / a * exp (-(x / a)) := by
  have hform : ∀ x, 0 < x → p x = exp (m - 1) * exp (l * x) := fun x hx ↦ by
    rw [← exp_add, ← exp_log (hpos x hx)]
    congr 1
    linarith [h x hx]
  -- the integrability of `p` makes `λ` negative
  have hl : l < 0 := by
    by_contra hl
    have h1 : IntegrableOn (fun _ : ℝ ↦ exp (m - 1)) (Set.Ioi 0) := by
      refine hp.2.1.integrableOn.mono' aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_of_nonneg (exp_pos _).le, hform x hx]
      exact le_mul_of_one_le_right (exp_pos _).le
        (one_le_exp (mul_nonneg (not_lt.1 hl) (le_of_lt hx)))
    rw [integrableOn_const_iff (by finiteness)] at h1
    simp [(exp_pos (m - 1)).ne'] at h1
  set b : ℝ := (-l)⁻¹ with hb
  have hb0 : 0 < b := inv_pos.2 (by linarith)
  have hlb : l = -b⁻¹ := by rw [hb, inv_inv, neg_neg]
  have hexp : p =ᵐ[volume] fun x ↦ exp (m - 1) * b * exponentialPDFReal b⁻¹ x := by
    have h0 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [h0] with x hx
    rcases hx.lt_or_gt with hx | hx
    · rw [hp₀ x hx.le, exponentialPDFReal, gammaPDFReal, ite_eq_right hx.not_ge, mul_zero]
    · rw [hform x hx, exponentialPDFReal_of_nonneg hx.le, hlb]
      field_simp
  -- the total mass determines `μ`, and the mean `λ`
  have hC : exp (m - 1) * b = 1 := by
    have h1 := hp.2.2
    rwa [integral_congr_ae hexp, integral_const_mul, (isProbDensity_exponentialPDFReal hb0).2.2,
      mul_one] at h1
  have hab : b = a := by
    have h1 : ∫ x, x * p x = ∫ x, x * exponentialPDFReal b⁻¹ x := by
      refine integral_congr_ae (hexp.mono fun x hx ↦ ?_)
      simp only [hx, hC, one_mul]
    rw [← integral_id_mul_exponentialPDFReal hb0, ← h1, h₁]
  intro x hx
  rw [hform x hx, hlb, ← hab]
  have h2 : exp (m - 1) = 1 / b := by rw [eq_div_iff hb0.ne', hC]
  rw [h2]
  congr 2
  field_simp

end Exponential

end InformationTheory
