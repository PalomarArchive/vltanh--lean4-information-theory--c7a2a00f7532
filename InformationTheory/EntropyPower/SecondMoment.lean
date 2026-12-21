module

public import InformationTheory.Differential.Gaussian

/-! # Entropy and second moments

For a density `p` on `ℝⁿ` with finite second moments the positive part of `-p log p` is integrable,
so that the entropy of `p` is finite as soon as the positive part of `p log p` is integrable. The
entropy is at most `(n/2) log (2πN) + (2N)⁻¹ ∫ |x - m|² p` for every centre `m` and every `N > 0`:
this is Gibbs's inequality against the density of white Gaussian noise of variance `N`.

## Main statements

* `InformationTheory.integrable_withDensity_ofReal_iff`,
  `InformationTheory.integral_withDensity_ofReal`: integrals against the law of a density.
* `InformationTheory.isProbDensity_prod_gaussianPDFReal`,
  `InformationTheory.log_prod_gaussianPDFReal`: white Gaussian noise of variance `N` about `m`.
* `InformationTheory.integrable_max_negMulLog`,
  `InformationTheory.integrable_negMulLog_of_integrable_max`
* `InformationTheory.diffEntropy_le_of_secondMoment`
-/

@[expose] public section

open MeasureTheory Real ProbabilityTheory

namespace InformationTheory

variable {n : ℕ}

section Law

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : α → ℝ}

/-- Integrability against the law of density `p`. -/
theorem integrable_withDensity_ofReal_iff (hp : AEMeasurable p μ) (h0 : ∀ x, 0 ≤ p x)
    {f : α → ℝ} : Integrable f (μ.withDensity fun x ↦ ENNReal.ofReal (p x)) ↔
      Integrable (fun x ↦ p x * f x) μ := by
  rw [integrable_withDensity_iff_integrable_smul₀' hp.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (h0 _)]

/-- The integral against the law of density `p`. -/
theorem integral_withDensity_ofReal (hp : AEMeasurable p μ) (h0 : ∀ x, 0 ≤ p x) (f : α → ℝ) :
    ∫ x, f x ∂(μ.withDensity fun x ↦ ENNReal.ofReal (p x)) = ∫ x, p x * f x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hp.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (h0 _)]

theorem IsProbDensity.lintegral_ofReal (hp : IsProbDensity p μ) :
    ∫⁻ x, ENNReal.ofReal (p x) ∂μ = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal hp.2.1 (Filter.Eventually.of_forall hp.1), hp.2.2,
    ENNReal.ofReal_one]

theorem IsProbDensity.isProbabilityMeasure_withDensity (hp : IsProbDensity p μ) :
    IsProbabilityMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (p x)) :=
  ⟨by simp [hp.lintegral_ofReal]⟩

/-- The density is positive almost everywhere for its own law. -/
theorem ae_withDensity_ofReal_pos (hp : AEMeasurable p μ) :
    ∀ᵐ x ∂(μ.withDensity fun x ↦ ENNReal.ofReal (p x)), 0 < p x := by
  rw [ae_withDensity_iff' hp.ennreal_ofReal]
  exact Filter.Eventually.of_forall fun x h ↦ by
    by_contra hc
    exact h (ENNReal.ofReal_eq_zero.2 (not_lt.1 hc))

/-- A probability density has a measurable version. -/
theorem IsProbDensity.exists_measurable (hp : IsProbDensity p μ) :
    ∃ p₀ : α → ℝ, Measurable p₀ ∧ IsProbDensity p₀ μ ∧ p =ᵐ[μ] p₀ := by
  have hm := hp.2.1.1.aemeasurable
  have h : p =ᵐ[μ] fun x ↦ max (hm.mk p x) 0 := by
    filter_upwards [hm.ae_eq_mk] with x hx
    rw [← hx, max_eq_left (hp.1 x)]
  exact ⟨_, hm.measurable_mk.max measurable_const, ⟨fun x ↦ le_max_right _ _, hp.2.1.congr h,
    (integral_congr_ae h).symm.trans hp.2.2⟩, h⟩

end Law

theorem negMulLog_le_exp_neg_add_mul {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    negMulLog t ≤ exp (-s) + t * s := by
  have h := negMulLog_add_mul_log_le ht (exp_pos (-s)).le fun h ↦ absurd h (exp_pos _).ne'
  rw [log_exp] at h
  linarith

theorem integrable_exp_neg_sum_sq : Integrable fun x : Fin n → ℝ ↦ exp (-∑ i, x i ^ 2) := by
  have h : (fun x : Fin n → ℝ ↦ exp (-∑ i, x i ^ 2)) = fun x ↦ ∏ i, exp (-1 * x i ^ 2) := by
    funext x
    rw [← exp_sum, ← Finset.mul_sum, neg_one_mul]
  rw [h]
  exact Integrable.fintype_prod (f := fun _ t ↦ exp (-1 * t ^ 2))
    fun _ ↦ integrable_exp_neg_mul_sq one_pos

/-- For a density with finite second moments the positive part of `-p log p` is integrable. -/
theorem integrable_max_negMulLog {p : (Fin n → ℝ) → ℝ} (h0 : ∀ x, 0 ≤ p x)
    (hm : AEStronglyMeasurable p volume) (h₂ : Integrable fun x ↦ (∑ i, x i ^ 2) * p x) :
    Integrable fun x ↦ max (negMulLog (p x)) 0 := by
  refine Integrable.mono' (integrable_exp_neg_sum_sq.add h₂)
    ((continuous_negMulLog.comp_aestronglyMeasurable hm).sup aestronglyMeasurable_const) ?_
  refine Filter.Eventually.of_forall fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  have h1 : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  refine max_le ?_ (add_nonneg (exp_pos _).le (mul_nonneg h1 (h0 x)))
  have := negMulLog_le_exp_neg_add_mul (h0 x) (∑ i, x i ^ 2)
  simp only [Pi.add_apply]
  linarith [mul_comm (p x) (∑ i, x i ^ 2)]

/-- A density with finite second moments has a finite entropy if the positive part of `p log p` is
integrable. -/
theorem integrable_negMulLog_of_integrable_max {p : (Fin n → ℝ) → ℝ} (h0 : ∀ x, 0 ≤ p x)
    (hm : AEStronglyMeasurable p volume) (h₂ : Integrable fun x ↦ (∑ i, x i ^ 2) * p x)
    (h : Integrable fun x ↦ max (-negMulLog (p x)) 0) :
    Integrable fun x ↦ negMulLog (p x) := by
  refine ((integrable_max_negMulLog h0 hm h₂).sub h).congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.sub_apply]
  rcases le_total (negMulLog (p x)) 0 with h1 | h1
  · rw [max_eq_right h1, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h1, max_eq_right (by linarith)]; ring

/-- White Gaussian noise of variance `N` about `m` is a probability density. -/
theorem isProbDensity_prod_gaussianPDFReal {N : ℝ} (hN : 0 < N) (m : Fin n → ℝ) :
    IsProbDensity fun x : Fin n → ℝ ↦ ∏ i, gaussianPDFReal (m i) N.toNNReal (x i) := by
  have hv : N.toNNReal ≠ 0 := (toNNReal_pos.2 hN).ne'
  refine ⟨fun x ↦ Finset.prod_nonneg fun _ _ ↦ gaussianPDFReal_nonneg _ _ _,
    Integrable.fintype_prod fun _ ↦ integrable_gaussianPDFReal _ _, ?_⟩
  rw [integral_fintype_prod_volume_eq_prod fun i ↦ gaussianPDFReal (m i) N.toNNReal]
  simp [integral_gaussianPDFReal_eq_one _ hv]

theorem prod_gaussianPDFReal_pos {N : ℝ} (hN : 0 < N) (m x : Fin n → ℝ) :
    0 < ∏ i, gaussianPDFReal (m i) N.toNNReal (x i) :=
  Finset.prod_pos fun _ _ ↦ gaussianPDFReal_pos _ _ _ (toNNReal_pos.2 hN).ne'

theorem log_prod_gaussianPDFReal {N : ℝ} (hN : 0 < N) (m x : Fin n → ℝ) :
    log (∏ i, gaussianPDFReal (m i) N.toNNReal (x i)) =
      -(n / 2 * log (2 * π * N)) - (2 * N)⁻¹ * ∑ i, (x i - m i) ^ 2 := by
  have hv : N.toNNReal ≠ 0 := (toNNReal_pos.2 hN).ne'
  rw [log_prod fun i _ ↦ (gaussianPDFReal_pos _ _ _ hv).ne']
  have h : ∀ i, log (gaussianPDFReal (m i) N.toNNReal (x i)) =
      -(1 / 2 * log (2 * π * N)) - (2 * N)⁻¹ * (x i - m i) ^ 2 := fun i ↦ by
    rw [gaussianPDFReal, coe_toNNReal _ hN.le, log_mul (by positivity) (exp_pos _).ne', log_exp,
      log_inv, log_sqrt (by positivity)]
    ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp
  ring

theorem integrable_coord_mul {p : (Fin n → ℝ) → ℝ} (hp : IsProbDensity p)
    (h₂ : Integrable fun x ↦ (∑ i, x i ^ 2) * p x) (i : Fin n) :
    Integrable fun x ↦ x i * p x := by
  refine Integrable.mono' (hp.2.1.add h₂)
    ((measurable_pi_apply i).aestronglyMeasurable.mul hp.2.1.1) ?_
  refine Filter.Eventually.of_forall fun x ↦ ?_
  have h1 : x i ^ 2 ≤ ∑ i, x i ^ 2 :=
    Finset.single_le_sum (f := fun i ↦ x i ^ 2) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have h2 : |x i| ≤ 1 + ∑ i, x i ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x i - 1), sq_nonneg (x i + 1)]
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hp.1 x)]
  simp only [Pi.add_apply]
  nlinarith [mul_le_mul_of_nonneg_right h2 (hp.1 x)]

theorem integrable_sum_sub_sq_mul {p : (Fin n → ℝ) → ℝ} (hp : IsProbDensity p)
    (h₂ : Integrable fun x ↦ (∑ i, x i ^ 2) * p x) (m : Fin n → ℝ) :
    Integrable fun x ↦ (∑ i, (x i - m i) ^ 2) * p x := by
  have h1 : Integrable fun x ↦ ∑ i, 2 * m i * (x i * p x) :=
    integrable_finsetSum _ fun i _ ↦ (integrable_coord_mul hp h₂ i).const_mul _
  refine ((h₂.sub h1).add (hp.2.1.const_mul (∑ i, m i ^ 2))).congr
    (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_mul, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The entropy of a density on `ℝⁿ` is at most `(n/2) log (2πN) + (2N)⁻¹ ∫ |x - m|² p`, for every
`N > 0` and every centre `m`. -/
theorem diffEntropy_le_of_secondMoment {p : (Fin n → ℝ) → ℝ} (hp : IsProbDensity p)
    (hint : Integrable fun x ↦ negMulLog (p x)) (h₂ : Integrable fun x ↦ (∑ i, x i ^ 2) * p x)
    (m : Fin n → ℝ) {N : ℝ} (hN : 0 < N) :
    diffEntropy p ≤ n / 2 * log (2 * π * N) +
      (2 * N)⁻¹ * ∫ x, (∑ i, (x i - m i) ^ 2) * p x := by
  have h3 := integrable_sum_sub_sq_mul hp h₂ m
  have hlog : (fun x ↦ p x * log (∏ i, gaussianPDFReal (m i) N.toNNReal (x i))) =
      fun x ↦ -(n / 2 * log (2 * π * N)) * p x -
        (2 * N)⁻¹ * ((∑ i, (x i - m i) ^ 2) * p x) := by
    funext x
    rw [log_prod_gaussianPDFReal hN]
    ring
  have hi1 := hp.2.1.const_mul (-(n / 2 * log (2 * π * N)))
  have hi2 := h3.const_mul (2 * N)⁻¹
  have h := diffEntropy_le_neg_integral_mul_log hp (isProbDensity_prod_gaussianPDFReal hN m)
    (Filter.Eventually.of_forall fun x h ↦ absurd h (prod_gaussianPDFReal_pos hN m x).ne') hint
    (by rw [hlog]; exact hi1.sub hi2)
  rw [hlog, integral_sub hi1 hi2, integral_const_mul, integral_const_mul, hp.2.2] at h
  linarith

end InformationTheory
