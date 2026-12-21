module

public import InformationTheory.Differential.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Function.Jacobian

/-! # The entropy of a density under a change of coordinates

If `y = φ(x)` with `φ` injective and differentiable on `ℝⁿ`, the density of `y` is
`q(y) = p(x) J(x/y)`, where `J(x/y) = |det Dφ(x)|⁻¹` is the Jacobian of `x` with respect to `y`,
and `H(q) = H(p) - ∫ p(x) log J(x/y) dx`. For a linear map `y = x A` the entropy increases by
`log |det A|`; a rotation, or any transformation that preserves the volume, leaves it unchanged.
The difference `H(x) - H_y(x)` does not depend on the coordinates chosen for `x`.

## Main statements

* `InformationTheory.diffEntropy_of_hasFDerivAt_injective`
* `InformationTheory.diffEntropy_linear`, `InformationTheory.diffEntropy_orthogonal`,
  `InformationTheory.diffEntropy_comp_measurePreserving`
* `InformationTheory.diffEntropy_sub_condDiffEntropy_of_hasFDerivAt_injective`
-/

@[expose] public section

open MeasureTheory Real

namespace InformationTheory

variable {n m : ℕ}

/-- The change of variables `y = φ(x)`, for `φ` injective and differentiable on the whole space, in
the integral of a function that vanishes off the range of `φ`. -/
private theorem integral_eq_integral_abs_det_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {φ : E → E} {φ' : E → (E →L[ℝ] E)} (hφ : ∀ x, HasFDerivAt φ (φ' x) x)
    (hinj : Function.Injective φ) {f : E → ℝ} (hf : ∀ y ∉ Set.range φ, f y = 0) :
    ∫ y, f y ∂μ = ∫ x, |(φ' x).det| * f (φ x) ∂μ := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul μ MeasurableSet.univ
    (fun x _ ↦ (hφ x).hasFDerivWithinAt) hinj.injOn f
  rw [Set.image_univ, setIntegral_eq_integral_of_forall_compl_eq_zero hf, setIntegral_univ] at h
  simpa only [smul_eq_mul] using h

set_option linter.unusedVariables false in
/-- If `y = φ(x)` with `φ` injective and differentiable, and `q` is the density of `y`
(`q(φ x) |det Dφ(x)| = p(x)`, and `q = 0` off the range of `φ`), then
`H(q) = H(p) - ∫ p(x) log J(x/y) dx` with `J(x/y) = |det Dφ(x)|⁻¹`. -/
theorem diffEntropy_of_hasFDerivAt_injective {p q : (Fin n → ℝ) → ℝ}
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} {φ' : (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))}
    (hφ : ∀ x, HasFDerivAt φ (φ' x) x) (hinj : Function.Injective φ) (hp : IsProbDensity p)
    (hq : ∀ x, q (φ x) * |(φ' x).det| = p x) (hq₀ : ∀ y ∉ Set.range φ, q y = 0)
    (hint : Integrable fun x ↦ negMulLog (p x))
    (hJ : Integrable fun x ↦ p x * log |(φ' x).det|) :
    diffEntropy q = diffEntropy p - ∫ x, p x * log |(φ' x).det|⁻¹ := by
  have key : ∀ x, |(φ' x).det| * negMulLog (q (φ x)) =
      negMulLog (p x) - p x * log |(φ' x).det|⁻¹ := fun x ↦ by
    by_cases hd : |(φ' x).det| = 0
    · have h0 : p x = 0 := by rw [← hq x, hd, mul_zero]
      simp [hd, h0]
    · by_cases h0 : q (φ x) = 0
      · have h1 : p x = 0 := by rw [← hq x, h0, zero_mul]
        simp [h0, h1]
      · rw [← hq x, negMulLog, negMulLog, log_mul h0 hd, log_inv]
        ring
  have hJ' : Integrable fun x ↦ p x * log |(φ' x).det|⁻¹ :=
    hJ.neg.congr (Filter.Eventually.of_forall fun x ↦ by simp [log_inv])
  rw [diffEntropy, integral_eq_integral_abs_det_mul volume hφ hinj
    fun y hy ↦ by rw [hq₀ y hy, negMulLog_zero]]
  simp only [key]
  exact integral_sub hint hJ'

/-- For the linear change of coordinates `yⱼ = ∑ᵢ aᵢⱼ xᵢ` (the row vector `x` times `a`), whose
density is `q(y) = p(y a⁻¹) / |det a|`, `H(y) = H(x) + log |det a|`. -/
theorem diffEntropy_linear {p : (Fin n → ℝ) → ℝ} {a : Matrix (Fin n) (Fin n) ℝ} (ha : a.det ≠ 0)
    (hp : IsProbDensity p) (hint : Integrable fun x ↦ negMulLog (p x)) :
    diffEntropy (fun y ↦ p (Matrix.vecMul y a⁻¹) / |a.det|) = diffEntropy p + log |a.det| := by
  have hu : IsUnit a.det := isUnit_iff_ne_zero.2 ha
  let φ' : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap a.vecMulLinear
  have hdet : φ'.det = a.det := by
    change LinearMap.det a.vecMulLinear = a.det
    rw [← Matrix.det_transpose, ← LinearMap.det_toLin']
    congr 1
    ext x j
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.single_apply]
  have h1 : ∀ x, Matrix.vecMul (Matrix.vecMul x a) a⁻¹ = x := fun x ↦ by
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hu, Matrix.vecMul_one]
  have h2 : ∀ y, Matrix.vecMul (Matrix.vecMul y a⁻¹) a = y := fun y ↦ by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hu, Matrix.vecMul_one]
  have hφ : ∀ x, HasFDerivAt (fun x : Fin n → ℝ ↦ Matrix.vecMul x a) φ' x :=
    fun x ↦ φ'.hasFDerivAt
  rw [diffEntropy_of_hasFDerivAt_injective hφ
    (Function.LeftInverse.injective (g := fun y ↦ Matrix.vecMul y a⁻¹) h1) hp
    (fun x ↦ by rw [h1, hdet, div_mul_cancel₀ _ (abs_ne_zero.2 ha)])
    (fun y hy ↦ absurd ⟨Matrix.vecMul y a⁻¹, h2 y⟩ hy) hint
    (hp.2.1.mul_const _), hdet, integral_mul_const, hp.2.2, log_inv]
  ring

/-- A rotation of coordinates leaves the entropy unchanged. -/
theorem diffEntropy_orthogonal {p : (Fin n → ℝ) → ℝ} {a : Matrix (Fin n) (Fin n) ℝ}
    (ha : a ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    diffEntropy (fun y ↦ p (Matrix.vecMul y a⁻¹)) = diffEntropy p := by
  have hu : IsUnit a.det := (Matrix.isUnit_iff_isUnit_det a).1
    (Unitary.isUnit_coe (U := ⟨a, ha⟩))
  let φ' : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap a.vecMulLinear
  have hdet : φ'.det = a.det := by
    change LinearMap.det a.vecMulLinear = a.det
    rw [← Matrix.det_transpose, ← LinearMap.det_toLin']
    congr 1
    ext x j
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.single_apply]
  have habs : |a.det| = 1 := by
    have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 ha)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    nlinarith [abs_mul_abs_self a.det, abs_nonneg a.det]
  have h1 : ∀ x, Matrix.vecMul (Matrix.vecMul x a) a⁻¹ = x := fun x ↦ by
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hu, Matrix.vecMul_one]
  have h2 : ∀ y, Matrix.vecMul (Matrix.vecMul y a⁻¹) a = y := fun y ↦ by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hu, Matrix.vecMul_one]
  have hφ : ∀ x, HasFDerivAt (fun x : Fin n → ℝ ↦ Matrix.vecMul x a) φ' x :=
    fun x ↦ φ'.hasFDerivAt
  rw [diffEntropy, integral_eq_integral_abs_det_mul volume hφ
    (Function.LeftInverse.injective (g := fun y ↦ Matrix.vecMul y a⁻¹) h1)
    fun y hy ↦ absurd ⟨Matrix.vecMul y a⁻¹, h2 y⟩ hy]
  simp only [hdet, habs, one_mul, h1]
  rfl

/-- A transformation that preserves the measure leaves the entropy unchanged: the density of
`φ(x)` is `p ∘ φ⁻¹`. -/
theorem diffEntropy_comp_measurePreserving {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : α → ℝ} (φ : α ≃ᵐ α) (hφ : MeasurePreserving φ μ μ) :
    diffEntropy (fun y ↦ p (φ.symm y)) μ = diffEntropy p μ := by
  exact hφ.symm.integral_comp' fun x ↦ negMulLog (p x)

/-- The difference `H(x) - H_y(x)` is the same in the coordinates `u = φ(x)`, for `φ` injective
and differentiable, when `q(u, y)` is the joint density of `(u, y)`:
`q(φ x, y) |det Dφ(x)| = p(x, y)`, and `q = 0` off the range of `φ`. -/
theorem diffEntropy_sub_condDiffEntropy_of_hasFDerivAt_injective
    {p q : (Fin n → ℝ) × (Fin m → ℝ) → ℝ}
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} {φ' : (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))}
    (hφ : ∀ x, HasFDerivAt φ (φ' x) x) (hinj : Function.Injective φ)
    (hp : IsProbDensity p (volume.prod volume))
    (hq : ∀ x y, q (φ x, y) * |(φ' x).det| = p (x, y))
    (hq₀ : ∀ u y, u ∉ Set.range φ → q (u, y) = 0)
    (hint : Integrable (fun z ↦ negMulLog (p z)) (volume.prod volume))
    (hint₁ : Integrable fun x ↦ negMulLog (densityFst p volume x))
    (hint₂ : Integrable fun y ↦ negMulLog (densitySnd p volume y))
    (hJ : Integrable fun x ↦ densityFst p volume x * log |(φ' x).det|) :
    diffEntropy (densityFst q volume) - condDiffEntropy (fun z ↦ q z.swap) volume volume =
      diffEntropy (densityFst p volume) - condDiffEntropy (fun z ↦ p z.swap) volume volume := by
  have hΨ : ∀ z : (Fin n → ℝ) × (Fin m → ℝ),
      HasFDerivAt (Prod.map φ id) ((φ' z.1).prodMap (.id ℝ (Fin m → ℝ))) z :=
    fun z ↦ (hφ z.1).prodMap z (hasFDerivAt_id z.2)
  have hΨi : Function.Injective (Prod.map φ (id : (Fin m → ℝ) → Fin m → ℝ)) :=
    hinj.prodMap Function.injective_id
  have hΨd : ∀ z : (Fin n → ℝ) × (Fin m → ℝ),
      ((φ' z.1).prodMap (.id ℝ (Fin m → ℝ))).det = (φ' z.1).det := fun z ↦ by
    have h := LinearMap.det_prodMap (φ' z.1 : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
      (LinearMap.id : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    rw [LinearMap.det_id, mul_one] at h
    exact h
  -- the marginal densities in the new coordinates
  have hq1 : ∀ x, densityFst q volume (φ x) * |(φ' x).det| = densityFst p volume x := fun x ↦ by
    simp only [densityFst, ← integral_mul_const, hq]
  have hq1₀ : ∀ u ∉ Set.range φ, densityFst q volume u = 0 := fun u hu ↦ by
    simp [densityFst, hq₀ u _ hu]
  have hq2 : densitySnd q volume = densitySnd p volume := by
    ext y
    rw [densitySnd, integral_eq_integral_abs_det_mul volume hφ hinj fun u hu ↦ hq₀ u y hu]
    simp only [mul_comm |_| (q _), hq, densitySnd]
  have hJ' : Integrable fun x ↦ densityFst p volume x * log |(φ' x).det|⁻¹ :=
    hJ.neg.congr (Filter.Eventually.of_forall fun x ↦ by simp [log_inv])
  -- the first term changes by `-∫ p(x) log J(x/y) dx`
  have h1 := diffEntropy_of_hasFDerivAt_injective hφ hinj hp.densityFst hq1 hq1₀ hint₁ hJ
  -- and so does the second
  have hdm : AEStronglyMeasurable (fun x ↦ log |(φ' x).det|⁻¹) := by
    have h2 : φ' = fderiv ℝ φ := funext fun x ↦ (hφ x).fderiv.symm
    have h3 : Measurable fun x ↦ (φ' x).det :=
      ContinuousLinearMap.continuous_det.measurable.comp (h2 ▸ measurable_fderiv ℝ φ)
    exact (measurable_log.comp (measurable_norm.comp h3).inv).aestronglyMeasurable
  have hsw : ∀ r : (Fin n → ℝ) × (Fin m → ℝ) → ℝ,
      condDiffEntropy (fun z ↦ r z.swap) volume volume =
        -∫ z, r z * log (r z / densitySnd r volume z.2) ∂volume.prod volume := fun r ↦
    congrArg Neg.neg (integral_prod_swap (μ := volume) (ν := volume)
      fun z ↦ r z * log (r z / densitySnd r volume z.2))
  have hi : Integrable (fun z ↦ p z * log (p z / densitySnd p volume z.2))
      (volume.prod volume) := by
    have h2 : Integrable (fun z ↦ p z * log (p z)) (volume.prod volume) :=
      hint.neg.congr (Filter.Eventually.of_forall fun x ↦ by simp [negMulLog])
    refine (h2.sub (hp.integrable_mul_log_densitySnd hint₂)).congr ?_
    filter_upwards [hp.ae_densitySnd_eq_zero] with z h1
    by_cases h0 : p z = 0
    · simp [h0]
    · simp only [Pi.sub_apply]
      rw [log_div h0 (mt h1 h0), mul_sub]
  have h2 : condDiffEntropy (fun z ↦ q z.swap) volume volume =
      condDiffEntropy (fun z ↦ p z.swap) volume volume -
        ∫ x, densityFst p volume x * log |(φ' x).det|⁻¹ := by
    have h3 := integral_eq_integral_abs_det_mul (volume.prod volume) hΨ hΨi
      (f := fun z ↦ q z * log (q z / densitySnd q volume z.2)) fun z hz ↦ by
        rw [hq₀ z.1 z.2 fun ⟨x, hx⟩ ↦ hz ⟨(x, z.2), by simp [hx]⟩, zero_mul]
    have h4 : (fun z : (Fin n → ℝ) × (Fin m → ℝ) ↦
        |((φ' z.1).prodMap (.id ℝ (Fin m → ℝ))).det| * (q (Prod.map φ id z) *
          log (q (Prod.map φ id z) / densitySnd q volume (Prod.map φ id z).2)))
        =ᵐ[volume.prod volume]
        fun z ↦ p z * log (p z / densitySnd p volume z.2) + p z * log |(φ' z.1).det|⁻¹ := by
      filter_upwards [hp.ae_densitySnd_eq_zero] with z h0
      obtain ⟨x, y⟩ := z
      have h5 := hq x y
      simp only [Prod.map_apply, id_eq, hΨd (x, y), hq2] at h0 ⊢
      by_cases hp0 : p (x, y) = 0
      · rw [hp0] at h5 ⊢
        rcases mul_eq_zero.1 h5 with h | h <;> simp [h]
      · have hd : |(φ' x).det| ≠ 0 := fun h ↦ hp0 (by rw [← h5, h, mul_zero])
        have hq0 : q (φ x, y) ≠ 0 := fun h ↦ hp0 (by rw [← h5, h, zero_mul])
        rw [log_div hp0 (mt h0 hp0), log_div hq0 (mt h0 hp0), ← h5, log_mul hq0 hd, log_inv]
        ring
    rw [hsw q, hsw p, h3, integral_congr_ae h4,
      integral_add hi (hp.integrable_mul_fst hdm hJ'), hp.integral_mul_fst hdm hJ']
    ring
  rw [h1, h2]
  ring

end InformationTheory
