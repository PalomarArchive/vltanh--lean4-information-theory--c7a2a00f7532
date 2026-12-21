module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Integral.Prod

/-! # The entropy of a density

For a probability density `p` with respect to a measure `μ` (Lebesgue measure on `ℝⁿ` in the
applications), the entropy is `H(p) = -∫ p log p dμ = ∫ negMulLog (p x) dμ`, in natural units.
For a density `p` of a pair `(x, y)` on `α × β`:

* `densityFst p ν`, `densitySnd p μ`: the densities `p(x) = ∫ p(x, y) dy` and
  `p(y) = ∫ p(x, y) dx` of `x` and of `y`;
* `condDiffEntropy p μ ν = -∫∫ p(x, y) log (p(x, y) / p(x)) dx dy`: the entropy of `y` when `x` is
  known. The entropy of `x` when `y` is known is `condDiffEntropy (p ∘ Prod.swap) ν μ`.

The value of a Bochner integral that does not converge is `0`, so the statements carry the
integrability of `negMulLog ∘ p` wherever the entropy must be finite.

## Main definitions

* `InformationTheory.IsProbDensity`
* `InformationTheory.diffEntropy`
* `InformationTheory.densityFst`, `InformationTheory.densitySnd`
* `InformationTheory.condDiffEntropy`

## Main statements

* `InformationTheory.diffEntropy_le_neg_integral_mul_log`,
  `InformationTheory.diffEntropy_eq_neg_integral_mul_log_iff`: Gibbs's inequality
  `-∫ p log p ≤ -∫ p log g`, with equality exactly for `p = g`.
* `InformationTheory.diffEntropy_le_log_measure`, `InformationTheory.diffEntropy_uniform`: on a
  set of finite measure `v`, the uniform density has the largest entropy, `log v`.
* `InformationTheory.diffEntropy_prod_le_add`, `InformationTheory.diffEntropy_prod_eq_add_iff`:
  subadditivity, with equality exactly for independent coordinates.
* `InformationTheory.diffEntropy_le_diffEntropy_kernel`: a doubly stochastic averaging does not
  decrease the entropy.
* `InformationTheory.diffEntropy_prod_eq_add_condDiffEntropy`,
  `InformationTheory.condDiffEntropy_le_diffEntropy`: the chain rule, and conditioning does not
  increase the entropy.
-/

@[expose] public section

open MeasureTheory Real

namespace InformationTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- `p` is a probability density with respect to `μ`: nonnegative, integrable, of integral `1`. -/
def IsProbDensity (p : α → ℝ) (μ : Measure α := by volume_tac) : Prop :=
  (∀ x, 0 ≤ p x) ∧ Integrable p μ ∧ ∫ x, p x ∂μ = 1

/-- The entropy `-∫ p log p dμ` of a density `p` with respect to `μ`, in natural units. -/
noncomputable def diffEntropy (p : α → ℝ) (μ : Measure α := by volume_tac) : ℝ :=
  ∫ x, negMulLog (p x) ∂μ

/-- The density `x ↦ ∫ p(x, y) dν(y)` of the first coordinate. -/
noncomputable def densityFst (p : α × β → ℝ) (ν : Measure β := by volume_tac) : α → ℝ :=
  fun x ↦ ∫ y, p (x, y) ∂ν

/-- The density `y ↦ ∫ p(x, y) dμ(x)` of the second coordinate. -/
noncomputable def densitySnd (p : α × β → ℝ) (μ : Measure α := by volume_tac) : β → ℝ :=
  fun y ↦ ∫ x, p (x, y) ∂μ

/-- The entropy of the second coordinate when the first is known,
`-∫∫ p(x, y) log (p(x, y) / p(x)) dμ(x) dν(y)`. -/
noncomputable def condDiffEntropy (p : α × β → ℝ) (μ : Measure α := by volume_tac)
    (ν : Measure β := by volume_tac) : ℝ :=
  -∫ z, p z * log (p z / densityFst p ν z.1) ∂(μ.prod ν)

section Gibbs

/-- The tangent line inequality for `t log t` at `t = b`: `-a log a + a log b ≤ b - a`. -/
theorem negMulLog_add_mul_log_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b = 0 → a = 0) :
    negMulLog a + a * log b ≤ b - a := by
  rcases ha.eq_or_lt with rfl | ha
  · simpa using hb
  have hb' : 0 < b := hb.lt_of_ne fun h' ↦ ha.ne' (h h'.symm)
  have h1 := log_le_sub_one_of_pos (div_pos hb' ha)
  rw [log_div hb'.ne' ha.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 ha.le
  have h3 : a * (b / a - 1) = b - a := by field_simp
  rw [negMulLog]
  linarith

/-- The tangent line inequality for `t log t` at `t = b` is an equality only for `a = b`. -/
theorem eq_of_negMulLog_add_mul_log_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b = 0 → a = 0)
    (heq : negMulLog a + a * log b = b - a) : a = b := by
  rcases ha.eq_or_lt with rfl | ha
  · simpa using heq
  have hb' : 0 < b := hb.lt_of_ne fun h' ↦ ha.ne' (h h'.symm)
  by_contra hne
  have h1 := log_lt_sub_one_of_pos (div_pos hb' ha)
    fun h ↦ hne ((div_eq_one_iff_eq ha.ne').1 h).symm
  rw [log_div hb'.ne' ha.ne'] at h1
  have h2 := mul_lt_mul_of_pos_left h1 ha
  have h3 : a * (b / a - 1) = b - a := by field_simp
  rw [negMulLog] at heq
  linarith

variable {μ : Measure α} {p g : α → ℝ}

/-- **Gibbs's inequality** for densities: `-∫ p log p ≤ -∫ p log g`. -/
theorem diffEntropy_le_neg_integral_mul_log (hp : IsProbDensity p μ) (hg : IsProbDensity g μ)
    (h₀ : ∀ᵐ x ∂μ, g x = 0 → p x = 0) (hint : Integrable (fun x ↦ negMulLog (p x)) μ)
    (hint' : Integrable (fun x ↦ p x * log (g x)) μ) :
    diffEntropy p μ ≤ -∫ x, p x * log (g x) ∂μ := by
  have h := integral_mono_ae (hint.add hint') (hg.2.1.sub hp.2.1)
    (h₀.mono fun x hx ↦ negMulLog_add_mul_log_le (hp.1 x) (hg.1 x) hx)
  simp only [Pi.add_apply, Pi.sub_apply] at h
  rw [integral_add hint hint', integral_sub hg.2.1 hp.2.1, hg.2.2, hp.2.2] at h
  rw [diffEntropy]
  linarith

/-- The case of equality in Gibbs's inequality: `-∫ p log p = -∫ p log g` exactly when `p = g`
almost everywhere. -/
theorem diffEntropy_eq_neg_integral_mul_log_iff (hp : IsProbDensity p μ) (hg : IsProbDensity g μ)
    (h₀ : ∀ᵐ x ∂μ, g x = 0 → p x = 0) (hint : Integrable (fun x ↦ negMulLog (p x)) μ)
    (hint' : Integrable (fun x ↦ p x * log (g x)) μ) :
    diffEntropy p μ = -∫ x, p x * log (g x) ∂μ ↔ p =ᵐ[μ] g := by
  constructor
  · intro h
    have h1 : ∫ x, (g x - p x) - (negMulLog (p x) + p x * log (g x)) ∂μ = 0 := by
      have h2 := integral_sub (hg.2.1.sub hp.2.1) (hint.add hint')
      simp only [Pi.add_apply, Pi.sub_apply] at h2
      rw [h2, integral_sub hg.2.1 hp.2.1, integral_add hint hint', hg.2.2, hp.2.2]
      rw [diffEntropy] at h
      linarith
    have h2 := (integral_eq_zero_iff_of_nonneg_ae (h₀.mono fun x hx ↦
      sub_nonneg.2 (negMulLog_add_mul_log_le (hp.1 x) (hg.1 x) hx))
      ((hg.2.1.sub hp.2.1).sub (hint.add hint'))).1 h1
    filter_upwards [h2, h₀] with x hx h0
    exact eq_of_negMulLog_add_mul_log_eq (hp.1 x) (hg.1 x) h0 (sub_eq_zero.1 hx).symm
  · intro h
    rw [diffEntropy, ← integral_neg]
    refine integral_congr_ae (h.mono fun x hx ↦ ?_)
    simp only [negMulLog, hx]
    ring

end Gibbs

section Uniform

variable {μ : Measure α}

/-- A density that vanishes outside a set `s` of finite measure has entropy at most
`log (μ s)`. -/
theorem diffEntropy_le_log_measure {p : α → ℝ} {s : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ ⊤) (hp : IsProbDensity p μ) (hps : ∀ x ∉ s, p x = 0)
    (hint : Integrable (fun x ↦ negMulLog (p x)) μ) :
    diffEntropy p μ ≤ log (μ s).toReal := by
  have h0 : μ s ≠ 0 := by
    intro h0
    have h1 : p =ᵐ[μ] 0 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx using hps x hx
    have := hp.2.2
    rw [integral_congr_ae h1] at this
    simp at this
  have hpos : 0 < (μ s).toReal := ENNReal.toReal_pos h0 hμs
  have hg : IsProbDensity (s.indicator fun _ ↦ ((μ s).toReal)⁻¹) μ := by
    refine ⟨fun x ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) x,
      (integrable_indicator_iff hs).2 (integrableOn_const hμs), ?_⟩
    rw [integral_indicator hs, setIntegral_const, smul_eq_mul, measureReal_def,
      mul_inv_cancel₀ hpos.ne']
  have heq : (fun x ↦ p x * log (s.indicator (fun _ ↦ ((μ s).toReal)⁻¹) x)) =
      fun x ↦ p x * -log (μ s).toReal := by
    ext x
    by_cases hx : x ∈ s
    · simp [hx, log_inv]
    · simp [hps x hx]
  have h := diffEntropy_le_neg_integral_mul_log hp hg
    (Filter.Eventually.of_forall fun x hx ↦ by
      by_cases hxs : x ∈ s
      · simp [hxs, hpos.ne'] at hx
      · exact hps x hxs) hint (by rw [heq]; exact hp.2.1.mul_const _)
  rw [heq, integral_mul_const, hp.2.2] at h
  linarith

/-- The uniform density `1 / μ s` on a set `s` of finite positive measure has entropy
`log (μ s)`. -/
theorem diffEntropy_uniform {s : Set α} (hs : MeasurableSet s) (h0 : μ s ≠ 0) (hμs : μ s ≠ ⊤) :
    diffEntropy (s.indicator fun _ ↦ ((μ s).toReal)⁻¹) μ = log (μ s).toReal := by
  have hpos : 0 < (μ s).toReal := ENNReal.toReal_pos h0 hμs
  have heq : (fun x ↦ negMulLog (s.indicator (fun _ ↦ ((μ s).toReal)⁻¹) x)) =
      s.indicator fun _ ↦ negMulLog ((μ s).toReal)⁻¹ := by
    ext x
    by_cases hx : x ∈ s <;> simp [hx]
  rw [diffEntropy, heq, integral_indicator hs, setIntegral_const, smul_eq_mul, measureReal_def,
    negMulLog, log_inv]
  field_simp

end Uniform

section Joint

variable {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]

/-- The first marginal of a probability density is a probability density. -/
theorem IsProbDensity.densityFst {p : α × β → ℝ} (hp : IsProbDensity p (μ.prod ν)) :
    IsProbDensity (densityFst p ν) μ :=
  ⟨fun _ ↦ integral_nonneg fun _ ↦ hp.1 _, hp.2.1.integral_prod_left,
    (integral_prod _ hp.2.1).symm.trans hp.2.2⟩

/-- The second marginal of a probability density is a probability density. -/
theorem IsProbDensity.densitySnd {p : α × β → ℝ} (hp : IsProbDensity p (μ.prod ν)) :
    IsProbDensity (densitySnd p μ) ν :=
  ⟨fun _ ↦ integral_nonneg fun _ ↦ hp.1 _, hp.2.1.integral_prod_right,
    (integral_prod_symm _ hp.2.1).symm.trans hp.2.2⟩

/-- Exchanging the coordinates of a probability density gives a probability density. -/
theorem IsProbDensity.swap {p : α × β → ℝ} (hp : IsProbDensity p (μ.prod ν)) :
    IsProbDensity (fun z ↦ p z.swap) (ν.prod μ) :=
  ⟨fun _ ↦ hp.1 _, hp.2.1.swap, (integral_prod_swap p).trans hp.2.2⟩

/-- A density vanishes almost everywhere where its first marginal does. -/
theorem IsProbDensity.ae_densityFst_eq_zero {p : α × β → ℝ} (hp : IsProbDensity p (μ.prod ν)) :
    ∀ᵐ z ∂μ.prod ν, InformationTheory.densityFst p ν z.1 = 0 → p z = 0 := by
  have hm : AEStronglyMeasurable (fun z : α × β ↦ InformationTheory.densityFst p ν z.1)
      (μ.prod ν) := hp.densityFst.2.1.aestronglyMeasurable.comp_fst
  obtain ⟨p', hp'm, hp'⟩ := hp.2.1.aestronglyMeasurable
  obtain ⟨m', hm'm, hm'⟩ := hm
  have hs : MeasurableSet {z | m' z = 0 → p' z = 0} := by
    have : {z | m' z = 0 → p' z = 0} = {z | m' z = 0}ᶜ ∪ {z | p' z = 0} := by
      ext z; simp [imp_iff_not_or]
    rw [this]
    exact (hm'm.measurable (measurableSet_singleton 0)).compl.union
      (hp'm.measurable (measurableSet_singleton 0))
  have key : ∀ᵐ z ∂μ.prod ν, m' z = 0 → p' z = 0 := by
    rw [Measure.ae_prod_iff_ae_ae hs]
    filter_upwards [hp.2.1.prod_right_ae, Measure.ae_ae_of_ae_prod hp',
      Measure.ae_ae_of_ae_prod hm'] with x hx h1 h2
    by_cases h0 : InformationTheory.densityFst p ν x = 0
    · have h3 := (integral_eq_zero_iff_of_nonneg (fun y ↦ hp.1 (x, y)) hx).1 h0
      filter_upwards [h1, h3] with y hy1 hy3 _
      rw [← hy1]; exact hy3
    · filter_upwards [h2] with y hy h
      exact absurd (hy.trans h) h0
  filter_upwards [key, hp', hm'] with z h1 h2 h3 h4
  rw [h2]; exact h1 (h3 ▸ h4)

/-- `p(x, y) f(x)` is integrable when `p(x) f(x)` is. -/
theorem IsProbDensity.integrable_mul_fst {p : α × β → ℝ} (hp : IsProbDensity p (μ.prod ν))
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (h : Integrable (fun x ↦ InformationTheory.densityFst p ν x * f x) μ) :
    Integrable (fun z ↦ p z * f z.1) (μ.prod ν) := by
  have hm : AEStronglyMeasurable (fun z ↦ p z * f z.1) (μ.prod ν) :=
    hp.2.1.aestronglyMeasurable.mul hf.comp_fst
  rw [integrable_prod_iff hm]
  refine ⟨hp.2.1.prod_right_ae.mono fun x hx ↦ hx.mul_const (f x), ?_⟩
  refine h.norm.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [norm_mul, integral_mul_const, Real.norm_of_nonneg (hp.1 _),
    Real.norm_of_nonneg (hp.densityFst.1 x)]
  rfl

/-- `∫∫ p(x, y) f(x) = ∫ p(x) f(x)`. -/
theorem IsProbDensity.integral_mul_fst {p : α × β → ℝ} (hp : IsProbDensity p (μ.prod ν))
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (h : Integrable (fun x ↦ InformationTheory.densityFst p ν x * f x) μ) :
    ∫ z, p z * f z.1 ∂μ.prod ν = ∫ x, InformationTheory.densityFst p ν x * f x ∂μ := by
  rw [integral_prod _ (hp.integrable_mul_fst hf h)]
  simp only [integral_mul_const]
  rfl

omit [SigmaFinite μ] [SigmaFinite ν] in
private theorem aestronglyMeasurable_log {p : α → ℝ} (h : Integrable p μ) :
    AEStronglyMeasurable (fun x ↦ log (p x)) μ :=
  (measurable_log.comp_aemeasurable h.aemeasurable).aestronglyMeasurable

omit [SigmaFinite μ] [SigmaFinite ν] in
private theorem integrable_mul_log {p : α → ℝ} (h : Integrable (fun x ↦ negMulLog (p x)) μ) :
    Integrable (fun x ↦ p x * log (p x)) μ :=
  h.neg.congr (Filter.Eventually.of_forall fun x ↦ by simp [negMulLog])

omit [SigmaFinite μ] [SigmaFinite ν] in
private theorem integral_mul_log (p : α → ℝ) (μ : Measure α) :
    ∫ x, p x * log (p x) ∂μ = -diffEntropy p μ := by
  simp [diffEntropy, negMulLog, integral_neg]

/-- `p(x, y) log p(x)` is integrable when `p(x) log p(x)` is. -/
theorem IsProbDensity.integrable_mul_log_densityFst {p : α × β → ℝ}
    (hp : IsProbDensity p (μ.prod ν))
    (hint₁ : Integrable (fun x ↦ negMulLog (InformationTheory.densityFst p ν x)) μ) :
    Integrable (fun z ↦ p z * log (InformationTheory.densityFst p ν z.1)) (μ.prod ν) :=
  hp.integrable_mul_fst (aestronglyMeasurable_log hp.densityFst.2.1) (integrable_mul_log hint₁)

/-- `∫∫ p(x, y) log p(x) = -H(x)`. -/
theorem IsProbDensity.integral_mul_log_densityFst {p : α × β → ℝ}
    (hp : IsProbDensity p (μ.prod ν))
    (hint₁ : Integrable (fun x ↦ negMulLog (InformationTheory.densityFst p ν x)) μ) :
    ∫ z, p z * log (InformationTheory.densityFst p ν z.1) ∂μ.prod ν =
      -diffEntropy (InformationTheory.densityFst p ν) μ :=
  (hp.integral_mul_fst (aestronglyMeasurable_log hp.densityFst.2.1)
    (integrable_mul_log hint₁)).trans (integral_mul_log _ _)

/-- `p(x, y) log p(y)` is integrable when `p(y) log p(y)` is. -/
theorem IsProbDensity.integrable_mul_log_densitySnd {p : α × β → ℝ}
    (hp : IsProbDensity p (μ.prod ν))
    (hint₂ : Integrable (fun y ↦ negMulLog (InformationTheory.densitySnd p μ y)) ν) :
    Integrable (fun z ↦ p z * log (InformationTheory.densitySnd p μ z.2)) (μ.prod ν) :=
  (hp.swap.integrable_mul_log_densityFst hint₂).swap

/-- `∫∫ p(x, y) log p(y) = -H(y)`. -/
theorem IsProbDensity.integral_mul_log_densitySnd {p : α × β → ℝ}
    (hp : IsProbDensity p (μ.prod ν))
    (hint₂ : Integrable (fun y ↦ negMulLog (InformationTheory.densitySnd p μ y)) ν) :
    ∫ z, p z * log (InformationTheory.densitySnd p μ z.2) ∂μ.prod ν =
      -diffEntropy (InformationTheory.densitySnd p μ) ν :=
  (integral_prod_swap (μ := μ) (ν := ν)
    fun z : α × β ↦ p z * log (InformationTheory.densitySnd p μ z.2)).symm.trans
    (hp.swap.integral_mul_log_densityFst hint₂)

/-- A density vanishes almost everywhere where its second marginal does. -/
theorem IsProbDensity.ae_densitySnd_eq_zero {p : α × β → ℝ} (hp : IsProbDensity p (μ.prod ν)) :
    ∀ᵐ z ∂μ.prod ν, InformationTheory.densitySnd p μ z.2 = 0 → p z = 0 :=
  Measure.measurePreserving_swap.quasiMeasurePreserving.ae hp.swap.ae_densityFst_eq_zero

/-- The product of the marginals of a probability density is a probability density. -/
theorem IsProbDensity.densityFst_mul_densitySnd {p : α × β → ℝ}
    (hp : IsProbDensity p (μ.prod ν)) :
    IsProbDensity (fun z ↦ InformationTheory.densityFst p ν z.1 *
      InformationTheory.densitySnd p μ z.2) (μ.prod ν) :=
  ⟨fun _ ↦ mul_nonneg (hp.densityFst.1 _) (hp.densitySnd.1 _),
    hp.densityFst.2.1.mul_prod hp.densitySnd.2.1, by
      rw [integral_prod_mul, hp.densityFst.2.2, hp.densitySnd.2.2, one_mul]⟩

/-- Almost everywhere, `p(x, y) log (p(x) p(y)) = p(x, y) log p(x) + p(x, y) log p(y)`. -/
theorem IsProbDensity.ae_mul_log_mul {p : α × β → ℝ} (hp : IsProbDensity p (μ.prod ν)) :
    (fun z ↦ p z * log (InformationTheory.densityFst p ν z.1 *
        InformationTheory.densitySnd p μ z.2)) =ᵐ[μ.prod ν]
      fun z ↦ p z * log (InformationTheory.densityFst p ν z.1) +
        p z * log (InformationTheory.densitySnd p μ z.2) := by
  filter_upwards [hp.ae_densityFst_eq_zero, hp.ae_densitySnd_eq_zero] with z h1 h2
  by_cases h0 : p z = 0
  · simp [h0]
  · rw [log_mul (mt h1 h0) (mt h2 h0), mul_add]

/-- Subadditivity: `H(x, y) ≤ H(x) + H(y)`. -/
theorem diffEntropy_prod_le_add {p : α × β → ℝ} (hp : IsProbDensity p (μ.prod ν))
    (hint : Integrable (fun z ↦ negMulLog (p z)) (μ.prod ν))
    (hint₁ : Integrable (fun x ↦ negMulLog (densityFst p ν x)) μ)
    (hint₂ : Integrable (fun y ↦ negMulLog (densitySnd p μ y)) ν) :
    diffEntropy p (μ.prod ν) ≤ diffEntropy (densityFst p ν) μ + diffEntropy (densitySnd p μ) ν := by
  have hi := (hp.integrable_mul_log_densityFst hint₁).add (hp.integrable_mul_log_densitySnd hint₂)
  have hI : diffEntropy (densityFst p ν) μ + diffEntropy (densitySnd p μ) ν =
      -∫ z, p z * log (densityFst p ν z.1 * densitySnd p μ z.2) ∂μ.prod ν := by
    rw [integral_congr_ae hp.ae_mul_log_mul,
      integral_add (hp.integrable_mul_log_densityFst hint₁)
        (hp.integrable_mul_log_densitySnd hint₂),
      hp.integral_mul_log_densityFst hint₁, hp.integral_mul_log_densitySnd hint₂]
    ring
  have h₀ : ∀ᵐ z ∂μ.prod ν, densityFst p ν z.1 * densitySnd p μ z.2 = 0 → p z = 0 := by
    filter_upwards [hp.ae_densityFst_eq_zero, hp.ae_densitySnd_eq_zero] with z h1 h2 h
    exact (mul_eq_zero.1 h).elim h1 h2
  rw [hI]
  exact diffEntropy_le_neg_integral_mul_log hp hp.densityFst_mul_densitySnd h₀ hint
    (hi.congr hp.ae_mul_log_mul.symm)

/-- Equality in subadditivity holds exactly when `p(x, y) = p(x) p(y)` almost everywhere. -/
theorem diffEntropy_prod_eq_add_iff {p : α × β → ℝ} (hp : IsProbDensity p (μ.prod ν))
    (hint : Integrable (fun z ↦ negMulLog (p z)) (μ.prod ν))
    (hint₁ : Integrable (fun x ↦ negMulLog (densityFst p ν x)) μ)
    (hint₂ : Integrable (fun y ↦ negMulLog (densitySnd p μ y)) ν) :
    diffEntropy p (μ.prod ν) = diffEntropy (densityFst p ν) μ + diffEntropy (densitySnd p μ) ν ↔
      p =ᵐ[μ.prod ν] fun z ↦ densityFst p ν z.1 * densitySnd p μ z.2 := by
  have hi := (hp.integrable_mul_log_densityFst hint₁).add (hp.integrable_mul_log_densitySnd hint₂)
  have hI : diffEntropy (densityFst p ν) μ + diffEntropy (densitySnd p μ) ν =
      -∫ z, p z * log (densityFst p ν z.1 * densitySnd p μ z.2) ∂μ.prod ν := by
    rw [integral_congr_ae hp.ae_mul_log_mul,
      integral_add (hp.integrable_mul_log_densityFst hint₁)
        (hp.integrable_mul_log_densitySnd hint₂),
      hp.integral_mul_log_densityFst hint₁, hp.integral_mul_log_densitySnd hint₂]
    ring
  have h₀ : ∀ᵐ z ∂μ.prod ν, densityFst p ν z.1 * densitySnd p μ z.2 = 0 → p z = 0 := by
    filter_upwards [hp.ae_densityFst_eq_zero, hp.ae_densitySnd_eq_zero] with z h1 h2 h
    exact (mul_eq_zero.1 h).elim h1 h2
  rw [hI]
  exact diffEntropy_eq_neg_integral_mul_log_iff hp hp.densityFst_mul_densitySnd h₀ hint
    (hi.congr hp.ae_mul_log_mul.symm)

/-- Almost everywhere,
`p(x, y) log (p(x, y) / p(x)) = p(x, y) log p(x, y) - p(x, y) log p(x)`. -/
theorem IsProbDensity.ae_mul_log_div {p : α × β → ℝ} (hp : IsProbDensity p (μ.prod ν)) :
    (fun z ↦ p z * log (p z / InformationTheory.densityFst p ν z.1)) =ᵐ[μ.prod ν]
      fun z ↦ p z * log (p z) - p z * log (InformationTheory.densityFst p ν z.1) := by
  filter_upwards [hp.ae_densityFst_eq_zero] with z h1
  by_cases h0 : p z = 0
  · simp [h0]
  · rw [log_div h0 (mt h1 h0), mul_sub]

/-- The chain rule `H(x, y) = H(x) + H_x(y)`. -/
theorem diffEntropy_prod_eq_add_condDiffEntropy {p : α × β → ℝ} (hp : IsProbDensity p (μ.prod ν))
    (hint : Integrable (fun z ↦ negMulLog (p z)) (μ.prod ν))
    (hint₁ : Integrable (fun x ↦ negMulLog (densityFst p ν x)) μ) :
    diffEntropy p (μ.prod ν) = diffEntropy (densityFst p ν) μ + condDiffEntropy p μ ν := by
  rw [condDiffEntropy, integral_congr_ae hp.ae_mul_log_div,
    integral_sub (integrable_mul_log hint) (hp.integrable_mul_log_densityFst hint₁),
    integral_mul_log, hp.integral_mul_log_densityFst hint₁]
  ring

/-- Conditioning does not increase the entropy: `H_x(y) ≤ H(y)`. -/
theorem condDiffEntropy_le_diffEntropy {p : α × β → ℝ} (hp : IsProbDensity p (μ.prod ν))
    (hint : Integrable (fun z ↦ negMulLog (p z)) (μ.prod ν))
    (hint₁ : Integrable (fun x ↦ negMulLog (densityFst p ν x)) μ)
    (hint₂ : Integrable (fun y ↦ negMulLog (densitySnd p μ y)) ν) :
    condDiffEntropy p μ ν ≤ diffEntropy (densitySnd p μ) ν := by
  have h1 := diffEntropy_prod_eq_add_condDiffEntropy hp hint hint₁
  have h2 := diffEntropy_prod_le_add hp hint hint₁ hint₂
  linarith

end Joint

section Averaging

variable {μ : Measure α} [SigmaFinite μ]

/-- A doubly stochastic averaging `p'(y) = ∫ a(x, y) p(x) dx`, with `a ≥ 0` and
`∫ a(x, y) dx = ∫ a(x, y) dy = 1`, does not decrease the entropy. -/
theorem diffEntropy_le_diffEntropy_kernel {p : α → ℝ} {a : α → α → ℝ}
    (hp : IsProbDensity p μ) (ha : Measurable (Function.uncurry a)) (ha₀ : ∀ x y, 0 ≤ a x y)
    (ha₁ : ∀ y, ∫ x, a x y ∂μ = 1) (ha₂ : ∀ x, ∫ y, a x y ∂μ = 1)
    (hint : Integrable (fun x ↦ negMulLog (p x)) μ)
    (hint' : Integrable (fun y ↦ negMulLog (∫ x, a x y * p x ∂μ)) μ) :
    diffEntropy p μ ≤ diffEntropy (fun y ↦ ∫ x, a x y * p x ∂μ) μ := by
  have hai : ∀ x, Integrable (a x) μ := fun x ↦ by
    by_contra h
    simpa [integral_undef h] using ha₂ x
  have hai' : ∀ y, Integrable (fun x ↦ a x y) μ := fun y ↦ by
    by_contra h
    simpa [integral_undef h] using ha₁ y
  -- `a(x, y) f(x)` is integrable, of integral `∫ f`, for every integrable `f`
  have hF : ∀ f : α → ℝ, Integrable f μ →
      Integrable (fun z : α × α ↦ a z.1 z.2 * f z.1) (μ.prod μ) := fun f hf ↦ by
    have hm : AEStronglyMeasurable (fun z : α × α ↦ a z.1 z.2 * f z.1) (μ.prod μ) :=
      ha.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_fst
    rw [integrable_prod_iff hm]
    refine ⟨Filter.Eventually.of_forall fun x ↦ (hai x).mul_const (f x), ?_⟩
    refine hf.norm.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [norm_mul, integral_mul_const, Real.norm_of_nonneg (ha₀ _ _), ha₂, one_mul]
  have h1 : diffEntropy p μ = ∫ y, ∫ x, a x y * negMulLog (p x) ∂μ ∂μ := by
    rw [← integral_prod_symm (fun z : α × α ↦ a z.1 z.2 * negMulLog (p z.1)) (hF _ hint),
      integral_prod _ (hF _ hint)]
    simp only [integral_mul_const, ha₂, one_mul]
    rfl
  rw [h1, diffEntropy]
  refine integral_mono_ae (hF _ hint).integral_prod_right hint' ?_
  filter_upwards [(hF _ hint).prod_left_ae, (hF _ hp.2.1).prod_left_ae] with y h2 h3
  -- the tangent line at `m = ∫ a(x, y) p(x) dx`
  have hap : ∀ x, 0 ≤ a x y * p x := fun x ↦ mul_nonneg (ha₀ x y) (hp.1 x)
  set m := ∫ x, a x y * p x ∂μ with hm
  have hm0 : 0 ≤ m := integral_nonneg hap
  rcases hm0.eq_or_lt with h0 | h0
  · have h4 := (integral_eq_zero_iff_of_nonneg hap h3).1 h0.symm
    have h5 : ∫ x, a x y * negMulLog (p x) ∂μ = 0 := by
      refine integral_eq_zero_of_ae (h4.mono fun x hx ↦ ?_)
      rcases mul_eq_zero.1 hx with h | h <;> simp [h]
    simp only [h5, ← h0, negMulLog_zero, le_refl]
  · have h4 : Integrable (fun x ↦ a x y * m - a x y * p x * (1 + log m)) μ :=
      ((hai' y).mul_const _).sub (h3.mul_const _)
    refine (integral_mono h2 h4 fun x ↦ ?_).trans_eq ?_
    · have := mul_le_mul_of_nonneg_left
        (negMulLog_add_mul_log_le (hp.1 x) h0.le fun h ↦ absurd h h0.ne') (ha₀ x y)
      simp only
      linarith
    · rw [integral_sub ((hai' y).mul_const _) (h3.mul_const _), integral_mul_const,
        integral_mul_const, ha₁, ← hm, negMulLog]
      ring

end Averaging

end InformationTheory
