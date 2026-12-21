module

public import InformationTheory.Differential.Basic

/-! # Random variables with a density

For a random variable `Y` whose law has the density `p` with respect to `ν`, the expectation of
`f(Y)` is `∫ p f dν`, the density is positive at `Y` almost surely, and the entropy of `p` is the
expectation of `-log p(Y)`. For a nonnegative `g`, the expectation of the ratio `g(Y) / p(Y)` is at
most `∫ g dν`; so, for `∫ g dν ≤ 1`, the expectation of `-log p(Y)` is at most that of `-log g(Y)`
(Gibbs's inequality), and on every event at most that of `-log g(Y)` plus `1`.

## Main definitions

* `InformationTheory.IsDensityOf`

## Main statements

* `InformationTheory.IsDensityOf.diffEntropy_eq`: the entropy as an expectation.
* `InformationTheory.IsDensityOf.lintegral_div_le`: the expectation of a ratio of densities.
* `InformationTheory.IsDensityOf.diffEntropy_le`: Gibbs's inequality.
* `InformationTheory.IsDensityOf.setIntegral_neg_log_le`: the inequality on an event.
-/

@[expose] public section

open MeasureTheory Real

namespace InformationTheory

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
  {ν : Measure E} {Y : Ω → E} {p g : E → ℝ}

/-- The random variable `Y` has the density `p` with respect to `ν`: `p` is nonnegative and
measurable up to a null set, and the law of `Y` is `p` times `ν`. -/
structure IsDensityOf (p : E → ℝ) (Y : Ω → E) (P : Measure Ω) (ν : Measure E) : Prop where
  nonneg : ∀ x, 0 ≤ p x
  aemeasurable : AEMeasurable p ν
  map_eq : P.map Y = ν.withDensity fun x ↦ ENNReal.ofReal (p x)

namespace IsDensityOf

/-- A density may be changed on a null set. -/
theorem congr (h : IsDensityOf p Y P ν) (hg : ∀ x, 0 ≤ g x) (hpg : p =ᵐ[ν] g) :
    IsDensityOf g Y P ν :=
  ⟨hg, h.aemeasurable.congr hpg, h.map_eq.trans (withDensity_congr_ae (hpg.mono fun x hx ↦ by
    simp only [hx]))⟩

/-- Every density agrees almost everywhere with a measurable nonnegative function. -/
theorem exists_measurable (h : IsDensityOf p Y P ν) :
    ∃ g : E → ℝ, Measurable g ∧ (∀ x, 0 ≤ g x) ∧ p =ᵐ[ν] g := by
  refine ⟨fun x ↦ max (h.aemeasurable.mk p x) 0, h.aemeasurable.measurable_mk.max measurable_const,
    fun x ↦ le_max_right _ _, ?_⟩
  filter_upwards [h.aemeasurable.ae_eq_mk] with x hx
  rw [← hx, max_eq_left (h.nonneg x)]

theorem ae_comp (h : IsDensityOf p Y P ν) (hY : Measurable Y) {q : E → Prop}
    (hq : ∀ᵐ x ∂ν, 0 < p x → q x) : ∀ᵐ ω ∂P, q (Y ω) := by
  have h1 : ∀ᵐ x ∂P.map Y, q x := by
    rw [h.map_eq, ae_withDensity_iff' h.aemeasurable.ennreal_ofReal]
    filter_upwards [hq] with x hx hx0
    exact hx (by simpa using hx0)
  exact ae_of_ae_map hY.aemeasurable h1

/-- Almost surely, `p(Y) > 0`. -/
theorem ae_pos (h : IsDensityOf p Y P ν) (hY : Measurable Y) : ∀ᵐ ω ∂P, 0 < p (Y ω) :=
  h.ae_comp hY (Filter.Eventually.of_forall fun _ hx ↦ hx)

theorem absolutelyContinuous (h : IsDensityOf p Y P ν) : P.map Y ≪ ν := by
  rw [h.map_eq]
  exact withDensity_absolutelyContinuous _ _

theorem aemeasurable_comp (h : IsDensityOf p Y P ν) (hY : Measurable Y) {f : E → ℝ}
    (hf : AEMeasurable f ν) : AEMeasurable (fun ω ↦ f (Y ω)) P :=
  (hf.mono_ac h.absolutelyContinuous).comp_measurable hY

theorem lintegral_comp (h : IsDensityOf p Y P ν) (hY : Measurable Y) {f : E → ENNReal}
    (hf : AEMeasurable f ν) :
    ∫⁻ ω, f (Y ω) ∂P = ∫⁻ x, ENNReal.ofReal (p x) * f x ∂ν := by
  rw [← lintegral_map' (hf.mono_ac h.absolutelyContinuous) hY.aemeasurable, h.map_eq,
    lintegral_withDensity_eq_lintegral_mul₀ h.aemeasurable.ennreal_ofReal hf]
  rfl

/-- `E f(Y) = ∫ p f dν`. -/
theorem integral_comp (h : IsDensityOf p Y P ν) (hY : Measurable Y) {f : E → ℝ}
    (hf : AEMeasurable f ν) : ∫ ω, f (Y ω) ∂P = ∫ x, p x * f x ∂ν := by
  rw [← integral_map hY.aemeasurable (hf.mono_ac h.absolutelyContinuous).aestronglyMeasurable,
    h.map_eq, integral_withDensity_eq_integral_toReal_smul₀ h.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h.nonneg _), smul_eq_mul]

/-- `f(Y)` is integrable exactly when `p f` is. -/
theorem integrable_comp_iff (h : IsDensityOf p Y P ν) (hY : Measurable Y) {f : E → ℝ}
    (hf : AEMeasurable f ν) :
    Integrable (fun ω ↦ f (Y ω)) P ↔ Integrable (fun x ↦ p x * f x) ν := by
  have h1 := integrable_map_measure (hf.mono_ac h.absolutelyContinuous).aestronglyMeasurable
    hY.aemeasurable
  rw [show (fun ω ↦ f (Y ω)) = f ∘ Y from rfl, ← h1, h.map_eq,
    integrable_withDensity_iff_integrable_smul₀' h.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h.nonneg _), smul_eq_mul]

theorem isProbDensity [IsProbabilityMeasure P] (h : IsDensityOf p Y P ν) (hY : Measurable Y) :
    IsProbDensity p ν := by
  have h1 := (h.integrable_comp_iff hY (f := fun _ ↦ 1) aemeasurable_const).1 (integrable_const 1)
  have h2 := h.integral_comp hY (f := fun _ ↦ 1) aemeasurable_const
  simp only [mul_one] at h1 h2
  exact ⟨h.nonneg, h1, by rw [← h2]; simp⟩

theorem integrable_neg_log (h : IsDensityOf p Y P ν) (hY : Measurable Y)
    (hint : Integrable (fun x ↦ negMulLog (p x)) ν) : Integrable (fun ω ↦ -log (p (Y ω))) P := by
  refine (h.integrable_comp_iff hY (f := fun x ↦ -log (p x))
    (measurable_log.comp_aemeasurable h.aemeasurable).neg).2 (hint.congr ?_)
  exact Filter.Eventually.of_forall fun x ↦ by simp [negMulLog]

/-- The entropy of the density of `Y` is the expectation of `-log p(Y)`. -/
theorem diffEntropy_eq (h : IsDensityOf p Y P ν) (hY : Measurable Y) :
    diffEntropy p ν = ∫ ω, -log (p (Y ω)) ∂P := by
  rw [h.integral_comp hY (f := fun x ↦ -log (p x))
    (measurable_log.comp_aemeasurable h.aemeasurable).neg, diffEntropy]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [negMulLog])

/-- The expectation of the ratio `g(Y) / p(Y)` is at most `∫ g dν`. -/
theorem lintegral_div_le (h : IsDensityOf p Y P ν) (hY : Measurable Y) (hg : AEMeasurable g ν) :
    ∫⁻ ω, ENNReal.ofReal (g (Y ω) / p (Y ω)) ∂P ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂ν := by
  rw [h.lintegral_comp hY (f := fun x ↦ ENNReal.ofReal (g x / p x))
    (hg.div h.aemeasurable).ennreal_ofReal]
  refine lintegral_mono fun x ↦ ?_
  rw [← ENNReal.ofReal_mul (h.nonneg x)]
  rcases (h.nonneg x).eq_or_lt with h0 | h0
  · simp [← h0]
  · rw [mul_div_cancel₀ _ h0.ne']

theorem integrable_div (h : IsDensityOf p Y P ν) (hY : Measurable Y) (hg : AEMeasurable g ν)
    (hg₀ : ∀ x, 0 ≤ g x) (hg₁ : ∫⁻ x, ENNReal.ofReal (g x) ∂ν ≤ 1) :
    Integrable (fun ω ↦ g (Y ω) / p (Y ω)) P ∧ ∫ ω, g (Y ω) / p (Y ω) ∂P ≤ 1 := by
  have h0 : ∀ ω, 0 ≤ g (Y ω) / p (Y ω) := fun ω ↦ div_nonneg (hg₀ _) (h.nonneg _)
  have hle := (h.lintegral_div_le hY hg).trans hg₁
  have hm : AEMeasurable (fun ω ↦ g (Y ω) / p (Y ω)) P :=
    h.aemeasurable_comp hY (f := fun x ↦ g x / p x) (hg.div h.aemeasurable)
  refine ⟨⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)).2
    (hle.trans_lt ENNReal.one_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)

/-- `-log p(Y) ≤ -log g(Y) + g(Y) / p(Y)` almost surely where `g(Y) > 0`. -/
theorem ae_neg_log_le (h : IsDensityOf p Y P ν) (hY : Measurable Y)
    (hpos : ∀ᵐ ω ∂P, 0 < g (Y ω)) :
    ∀ᵐ ω ∂P, -log (p (Y ω)) ≤ -log (g (Y ω)) + g (Y ω) / p (Y ω) := by
  filter_upwards [hpos, h.ae_pos hY] with ω h1 h2
  have := log_le_sub_one_of_pos (div_pos h1 h2)
  rw [log_div h1.ne' h2.ne'] at this
  linarith

/-- For `∫ g dν ≤ 1` and an integrable `b` with `-log g(Y) ≤ b`, on every event the integral of
`-log p(Y)` is at most that of `b` plus `1`. -/
theorem setIntegral_neg_log_le_of_le (h : IsDensityOf p Y P ν) (hY : Measurable Y)
    (hg : AEMeasurable g ν) (hg₀ : ∀ x, 0 ≤ g x) (hg₁ : ∫⁻ x, ENNReal.ofReal (g x) ∂ν ≤ 1)
    (hpos : ∀ᵐ ω ∂P, 0 < g (Y ω)) (hint : Integrable (fun x ↦ negMulLog (p x)) ν)
    {b : Ω → ℝ} (hb : Integrable b P) (hgb : ∀ᵐ ω ∂P, -log (g (Y ω)) ≤ b ω) (A : Set Ω) :
    ∫ ω in A, -log (p (Y ω)) ∂P ≤ ∫ ω in A, b ω ∂P + 1 := by
  have hi := h.integrable_neg_log hY hint
  obtain ⟨hr, hr1⟩ := h.integrable_div hY hg hg₀ hg₁
  have h1 : ∫ ω in A, -log (p (Y ω)) ∂P ≤ ∫ ω in A, (b ω + g (Y ω) / p (Y ω)) ∂P := by
    refine integral_mono_ae hi.integrableOn (hb.add hr).integrableOn (ae_restrict_of_ae ?_)
    filter_upwards [h.ae_neg_log_le hY hpos, hgb] with ω h1 h2
    linarith
  have h2 : ∫ ω in A, g (Y ω) / p (Y ω) ∂P ≤ ∫ ω, g (Y ω) / p (Y ω) ∂P :=
    setIntegral_le_integral hr (ae_of_all _ fun ω ↦ div_nonneg (hg₀ _) (h.nonneg _))
  rw [integral_add hb.integrableOn hr.integrableOn] at h1
  linarith

/-- For `∫ g dν ≤ 1`, on every event the integral of `-log p(Y)` is at most that of `-log g(Y)`
plus `1`. -/
theorem setIntegral_neg_log_le (h : IsDensityOf p Y P ν) (hY : Measurable Y)
    (hg : AEMeasurable g ν) (hg₀ : ∀ x, 0 ≤ g x) (hg₁ : ∫⁻ x, ENNReal.ofReal (g x) ∂ν ≤ 1)
    (hpos : ∀ᵐ ω ∂P, 0 < g (Y ω)) (hint : Integrable (fun x ↦ negMulLog (p x)) ν)
    (hgint : Integrable (fun ω ↦ -log (g (Y ω))) P) (A : Set Ω) :
    ∫ ω in A, -log (p (Y ω)) ∂P ≤ ∫ ω in A, -log (g (Y ω)) ∂P + 1 := by
  exact h.setIntegral_neg_log_le_of_le hY hg hg₀ hg₁ hpos hint hgint (ae_of_all _ fun _ ↦ le_rfl) A

/-- Gibbs's inequality: for `∫ g dν ≤ 1`, the entropy of the density of `Y` is at most the
expectation of `-log g(Y)`. -/
theorem diffEntropy_le [IsProbabilityMeasure P] (h : IsDensityOf p Y P ν) (hY : Measurable Y)
    (hg : AEMeasurable g ν) (hg₀ : ∀ x, 0 ≤ g x) (hg₁ : ∫⁻ x, ENNReal.ofReal (g x) ∂ν ≤ 1)
    (hpos : ∀ᵐ ω ∂P, 0 < g (Y ω)) (hint : Integrable (fun x ↦ negMulLog (p x)) ν)
    (hgint : Integrable (fun ω ↦ -log (g (Y ω))) P) :
    diffEntropy p ν ≤ ∫ ω, -log (g (Y ω)) ∂P := by
  have hi := h.integrable_neg_log hY hint
  obtain ⟨hr, hr1⟩ := h.integrable_div hY hg hg₀ hg₁
  have h1 : ∫ ω, -log (p (Y ω)) - -log (g (Y ω)) ∂P ≤ ∫ ω, (g (Y ω) / p (Y ω) - 1) ∂P := by
    refine integral_mono_ae (hi.sub hgint) (hr.sub (integrable_const 1)) ?_
    filter_upwards [hpos, h.ae_pos hY] with ω h1 h2
    have := log_le_sub_one_of_pos (div_pos h1 h2)
    rw [log_div h1.ne' h2.ne'] at this
    linarith
  rw [integral_sub hi hgint, integral_sub hr (integrable_const 1)] at h1
  rw [h.diffEntropy_eq hY]
  simp at h1
  linarith

end IsDensityOf

end InformationTheory
