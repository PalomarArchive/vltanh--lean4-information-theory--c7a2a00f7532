module

public import InformationTheory.ContinuousChannel.Basic
public import InformationTheory.RateDistortion.Divergence
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! # Equal mixtures of two laws and of two channels

The Kullback–Leibler divergence is jointly convex, and the divergence of an equal mixture of two
laws from a given law is less than the mean of their divergences by at most `log 2`, the entropy of
the choice between the two. So for a noise whose law is chosen once between `ν₁` and `ν₂` with equal
probabilities, the rate of transmission of an input law lies between the mean of the rates for `ν₁`
and `ν₂`, less `log 2`, and that mean.

## Main statements

* `InformationTheory.klDiv_half_add_half_le`
* `InformationTheory.half_klDiv_add_half_klDiv_le`
* `InformationTheory.mutualInfoMeasure_mixture_le`,
  `InformationTheory.half_mutualInfoMeasure_add_half_le`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real

open scoped ENNReal

namespace InformationTheory

variable {α : Type*} [MeasurableSpace α]

instance isProbabilityMeasure_half_add_half (P₁ P₂ : Measure α) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] :
    IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • P₁ + (2 : ℝ≥0∞)⁻¹ • P₂) :=
  ⟨by simp [ENNReal.inv_two_add_inv_two]⟩

theorem absolutelyContinuous_half_add_half_left (P₁ P₂ : Measure α) :
    P₁ ≪ (2 : ℝ≥0∞)⁻¹ • P₁ + (2 : ℝ≥0∞)⁻¹ • P₂ := by
  refine Measure.AbsolutelyContinuous.mk fun s _ h ↦ ?_
  simpa using (add_eq_zero.1 h).1

theorem absolutelyContinuous_half_add_half_right (P₁ P₂ : Measure α) :
    P₂ ≪ (2 : ℝ≥0∞)⁻¹ • P₁ + (2 : ℝ≥0∞)⁻¹ • P₂ := by
  refine Measure.AbsolutelyContinuous.mk fun s _ h ↦ ?_
  simpa using (add_eq_zero.1 h).2

private theorem rnDeriv_half_add_half (P₁ P₂ Q : Measure α) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] [IsProbabilityMeasure Q] :
    ((2 : ℝ≥0∞)⁻¹ • P₁ + (2 : ℝ≥0∞)⁻¹ • P₂).rnDeriv Q =ᵐ[Q]
      fun x ↦ 2⁻¹ * P₁.rnDeriv Q x + 2⁻¹ * P₂.rnDeriv Q x := by
  have h2 : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp
  have : IsFiniteMeasure ((2 : ℝ≥0∞)⁻¹ • P₁) := P₁.smul_finite h2
  have : IsFiniteMeasure ((2 : ℝ≥0∞)⁻¹ • P₂) := P₂.smul_finite h2
  filter_upwards [Measure.rnDeriv_add' ((2 : ℝ≥0∞)⁻¹ • P₁) ((2 : ℝ≥0∞)⁻¹ • P₂) Q,
    Measure.rnDeriv_smul_left_of_ne_top' P₁ Q h2, Measure.rnDeriv_smul_left_of_ne_top' P₂ Q h2]
    with x h h1 h3
  rw [h, Pi.add_apply, h1, h3]
  rfl

/-- The Kullback–Leibler divergence is jointly convex, for equal weights. -/
theorem klDiv_half_add_half_le (P₁ P₂ Q₁ Q₂ : Measure α) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂] :
    klDiv ((2 : ℝ≥0∞)⁻¹ • P₁ + (2 : ℝ≥0∞)⁻¹ • P₂) ((2 : ℝ≥0∞)⁻¹ • Q₁ + (2 : ℝ≥0∞)⁻¹ • Q₂) ≤
      2⁻¹ * klDiv P₁ Q₁ + 2⁻¹ * klDiv P₂ Q₂ := by
  by_cases h1 : P₁ ≪ Q₁
  swap; · simp [klDiv_of_not_ac h1]
  by_cases h2 : P₂ ≪ Q₂
  swap; · simp [klDiv_of_not_ac h2]
  set Q := (2 : ℝ≥0∞)⁻¹ • Q₁ + (2 : ℝ≥0∞)⁻¹ • Q₂ with hQ
  have hQ1 : Q₁ ≪ Q := absolutelyContinuous_half_add_half_left _ _
  have hQ2 : Q₂ ≪ Q := absolutelyContinuous_half_add_half_right _ _
  have hP : (2 : ℝ≥0∞)⁻¹ • P₁ + (2 : ℝ≥0∞)⁻¹ • P₂ ≪ Q :=
    Measure.AbsolutelyContinuous.add_left ((h1.trans hQ1).smul_left _) ((h2.trans hQ2).smul_left _)
  have hF : ∀ P Q' : Measure α, Measurable fun x ↦
      ENNReal.ofReal (klFun (P.rnDeriv Q' x).toReal) := fun P Q' ↦ by fun_prop
  rw [klDiv_eq_lintegral_klFun_of_ac hP, klDiv_eq_lintegral_klFun_of_ac h1,
    klDiv_eq_lintegral_klFun_of_ac h2, ← lintegral_rnDeriv_mul hQ1 (hF _ _).aemeasurable,
    ← lintegral_rnDeriv_mul hQ2 (hF _ _).aemeasurable, ← lintegral_const_mul _ (by fun_prop),
    ← lintegral_const_mul _ (by fun_prop), ← lintegral_add_left (by fun_prop)]
  refine lintegral_mono_ae ?_
  filter_upwards [rnDeriv_half_add_half P₁ P₂ Q, rnDeriv_half_add_half Q₁ Q₂ Q,
    Measure.rnDeriv_self Q, Measure.rnDeriv_mul_rnDeriv (κ := Q) h1,
    Measure.rnDeriv_mul_rnDeriv (κ := Q) h2, Measure.rnDeriv_lt_top Q₁ Q,
    Measure.rnDeriv_lt_top Q₂ Q, Measure.rnDeriv_lt_top P₁ Q, Measure.rnDeriv_lt_top P₂ Q]
    with x a1 a2 a3 a4 a5 a6 a7 a8 a9
  simp only [Pi.mul_apply] at a4 a5
  have h2r : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hex : ∀ {t : ℝ≥0∞}, t < ⊤ → ∃ p : ℝ, 0 ≤ p ∧ t = ENNReal.ofReal p := fun ht ↦
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal ht.ne).symm⟩
  have hprod : ∀ {r t : ℝ≥0∞} {σ : ℝ}, 0 ≤ σ → r * ENNReal.ofReal σ = t → t < ⊤ →
      t = ENNReal.ofReal (r.toReal * σ) := by
    intro r t σ hσ h ht
    rcases hσ.eq_or_lt with rfl | hσ
    · simpa using h.symm
    · have hr : r ≠ ⊤ := by
        rintro rfl
        rw [ENNReal.top_mul (ENNReal.ofReal_pos.2 hσ).ne'] at h
        exact ht.ne h.symm
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hr, h]
  obtain ⟨σ₁, hσ₁, e1⟩ := hex a6
  obtain ⟨σ₂, hσ₂, e2⟩ := hex a7
  rw [e1] at a4
  rw [e2] at a5
  have b1 := hprod hσ₁ a4 a8
  have b2 := hprod hσ₂ a5 a9
  set p₁ := (P₁.rnDeriv Q₁ x).toReal
  set p₂ := (P₂.rnDeriv Q₂ x).toReal
  have hp₁ : 0 ≤ p₁ := ENNReal.toReal_nonneg
  have hp₂ : 0 ≤ p₂ := ENNReal.toReal_nonneg
  have hs : 2⁻¹ * σ₁ + 2⁻¹ * σ₂ = 1 := by
    have h := a2.symm.trans a3
    rw [e1, e2, h2r, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)] at h
    exact ENNReal.ofReal_eq_one.1 h
  have hconv := convexOn_klFun.2 (Set.mem_Ici.2 hp₁) (Set.mem_Ici.2 hp₂)
    (by positivity : 0 ≤ 2⁻¹ * σ₁) (by positivity : 0 ≤ 2⁻¹ * σ₂) hs
  simp only [smul_eq_mul] at hconv
  have hk₁ := klFun_nonneg hp₁
  have hk₂ := klFun_nonneg hp₂
  rw [a1, b1, b2, e1, e2, h2r, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.toReal_ofReal (by positivity), ← ENNReal.ofReal_mul hσ₁, ← ENNReal.ofReal_mul hσ₂,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc klFun (2⁻¹ * (p₁ * σ₁) + 2⁻¹ * (p₂ * σ₂))
      = klFun (2⁻¹ * σ₁ * p₁ + 2⁻¹ * σ₂ * p₂) := by ring_nf
    _ ≤ _ := hconv
    _ = _ := by ring

/-- The mean of the divergences of two laws from `Q` exceeds the divergence of their equal mixture
from `Q` by at most `log 2`. -/
theorem half_klDiv_add_half_klDiv_le (P₁ P₂ Q : Measure α) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] [IsProbabilityMeasure Q] :
    2⁻¹ * klDiv P₁ Q + 2⁻¹ * klDiv P₂ Q ≤
      klDiv ((2 : ℝ≥0∞)⁻¹ • P₁ + (2 : ℝ≥0∞)⁻¹ • P₂) Q + ENNReal.ofReal (log 2) := by
  by_cases hP : (2 : ℝ≥0∞)⁻¹ • P₁ + (2 : ℝ≥0∞)⁻¹ • P₂ ≪ Q
  swap; · simp [klDiv_of_not_ac hP]
  have h1 : P₁ ≪ Q := (absolutelyContinuous_half_add_half_left P₁ P₂).trans hP
  have h2 : P₂ ≪ Q := (absolutelyContinuous_half_add_half_right P₁ P₂).trans hP
  set P := (2 : ℝ≥0∞)⁻¹ • P₁ + (2 : ℝ≥0∞)⁻¹ • P₂ with hPdef
  have h3 : ENNReal.ofReal (log 2) = ∫⁻ x, P.rnDeriv Q x * ENNReal.ofReal (log 2) ∂Q := by
    rw [lintegral_rnDeriv_mul hP aemeasurable_const]; simp
  rw [h3, klDiv_eq_lintegral_klFun_of_ac hP, klDiv_eq_lintegral_klFun_of_ac h1,
    klDiv_eq_lintegral_klFun_of_ac h2, ← lintegral_const_mul _ (by fun_prop),
    ← lintegral_const_mul _ (by fun_prop), ← lintegral_add_left (by fun_prop),
    ← lintegral_add_left (by fun_prop)]
  refine lintegral_mono_ae ?_
  filter_upwards [rnDeriv_half_add_half P₁ P₂ Q, Measure.rnDeriv_lt_top P₁ Q,
    Measure.rnDeriv_lt_top P₂ Q] with x a1 a2 a3
  have hlog : (0 : ℝ) ≤ log 2 := log_nonneg one_le_two
  have h2r : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [a1]
  obtain ⟨p, hp0, hp⟩ : ∃ p : ℝ, 0 ≤ p ∧ P₁.rnDeriv Q x = ENNReal.ofReal p :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal a2.ne).symm⟩
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ P₂.rnDeriv Q x = ENNReal.ofReal r :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal a3.ne).symm⟩
  have hs : 0 ≤ 2⁻¹ * p + 2⁻¹ * r := by positivity
  have hmix : (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal p + 2⁻¹ * ENNReal.ofReal r =
      ENNReal.ofReal (2⁻¹ * p + 2⁻¹ * r) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_mul (by norm_num), h2r]
  rw [hp, hr, hmix, ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal hr0,
    ENNReal.toReal_ofReal hs, h2r, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul hs,
    ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (klFun_nonneg hp0))
      (mul_nonneg (by norm_num) (klFun_nonneg hr0)),
    ← ENNReal.ofReal_add (klFun_nonneg hs) (mul_nonneg hs hlog)]
  refine ENNReal.ofReal_le_ofReal ?_
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a * log a ≤ a * (log 2 + log (2⁻¹ * a + 2⁻¹ * b)) := by
    intro a b ha hb
    rcases ha.eq_or_lt with rfl | ha
    · simp
    · refine mul_le_mul_of_nonneg_left ?_ ha.le
      rw [← log_mul two_ne_zero (by positivity)]
      exact log_le_log ha (by linarith)
  have k1 := key p r hp0 hr0
  have k2 := key r p hr0 hp0
  rw [add_comm (2⁻¹ * r)] at k2
  simp only [klFun_apply]
  linarith

section Noise

variable {X : Type*} [MeasurableSpace X] [Add X] [MeasurableAdd₂ X]

/-- The law of the received signal when the law of the noise is an equal mixture. -/
theorem additiveNoiseKernel_half_add_half_apply (ν₁ ν₂ : Measure X) [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] (x : X) :
    additiveNoiseKernel ((2 : ℝ≥0∞)⁻¹ • ν₁ + (2 : ℝ≥0∞)⁻¹ • ν₂) x =
      (2 : ℝ≥0∞)⁻¹ • additiveNoiseKernel ν₁ x + (2 : ℝ≥0∞)⁻¹ • additiveNoiseKernel ν₂ x := by
  rw [additiveNoiseKernel_apply, additiveNoiseKernel_apply, additiveNoiseKernel_apply,
    Measure.map_add _ _ (measurable_const_add x), Measure.map_smul, Measure.map_smul]
  all_goals exact (measurable_const_add x).aemeasurable

private theorem compProd_half_add_half (μ ν₁ ν₂ : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    μ ⊗ₘ additiveNoiseKernel ((2 : ℝ≥0∞)⁻¹ • ν₁ + (2 : ℝ≥0∞)⁻¹ • ν₂) =
      (2 : ℝ≥0∞)⁻¹ • (μ ⊗ₘ additiveNoiseKernel ν₁) +
        (2 : ℝ≥0∞)⁻¹ • (μ ⊗ₘ additiveNoiseKernel ν₂) := by
  ext s hs
  rw [Measure.compProd_apply hs, add_apply, smul_apply, smul_apply, Measure.compProd_apply hs,
    Measure.compProd_apply hs, smul_eq_mul, smul_eq_mul,
    ← lintegral_const_mul _ (Kernel.measurable_kernel_prodMk_left hs),
    ← lintegral_const_mul _ (Kernel.measurable_kernel_prodMk_left hs),
    ← lintegral_add_left ((Kernel.measurable_kernel_prodMk_left hs).const_mul _)]
  refine lintegral_congr fun x ↦ ?_
  rw [additiveNoiseKernel_half_add_half_apply]
  rfl

private theorem snd_half_add_half {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P₁ P₂ : Measure (α × β)) :
    ((2 : ℝ≥0∞)⁻¹ • P₁ + (2 : ℝ≥0∞)⁻¹ • P₂).snd =
      (2 : ℝ≥0∞)⁻¹ • P₁.snd + (2 : ℝ≥0∞)⁻¹ • P₂.snd := by
  rw [Measure.snd, Measure.map_add _ _ measurable_snd, Measure.map_smul, Measure.map_smul]
  · rfl
  all_goals exact measurable_snd.aemeasurable

/-- When the law of the noise is an equal mixture, the rate of transmission is at most the mean of
the rates for the two laws. -/
theorem mutualInfoMeasure_mixture_le (μ ν₁ ν₂ : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    mutualInfoMeasure (μ ⊗ₘ additiveNoiseKernel ((2 : ℝ≥0∞)⁻¹ • ν₁ + (2 : ℝ≥0∞)⁻¹ • ν₂)) ≤
      2⁻¹ * mutualInfoMeasure (μ ⊗ₘ additiveNoiseKernel ν₁) +
        2⁻¹ * mutualInfoMeasure (μ ⊗ₘ additiveNoiseKernel ν₂) := by
  simp only [mutualInfoMeasure, Measure.fst_compProd]
  rw [compProd_half_add_half, snd_half_add_half, Measure.prod_add, Measure.prod_smul_right,
    Measure.prod_smul_right]
  exact klDiv_half_add_half_le _ _ _ _

/-- When the law of the noise is an equal mixture, the mean of the rates of transmission for the two
laws exceeds the rate by at most `log 2`. -/
theorem half_mutualInfoMeasure_add_half_le (μ ν₁ ν₂ : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    2⁻¹ * mutualInfoMeasure (μ ⊗ₘ additiveNoiseKernel ν₁) +
        2⁻¹ * mutualInfoMeasure (μ ⊗ₘ additiveNoiseKernel ν₂) ≤
      mutualInfoMeasure (μ ⊗ₘ additiveNoiseKernel ((2 : ℝ≥0∞)⁻¹ • ν₁ + (2 : ℝ≥0∞)⁻¹ • ν₂)) +
        ENNReal.ofReal (log 2) := by
  set q := (μ ⊗ₘ additiveNoiseKernel ((2 : ℝ≥0∞)⁻¹ • ν₁ + (2 : ℝ≥0∞)⁻¹ • ν₂)).snd with hq
  have h1 := mutualInfoMeasure_le_klDiv_prod (μ ⊗ₘ additiveNoiseKernel ν₁) q
  have h2 := mutualInfoMeasure_le_klDiv_prod (μ ⊗ₘ additiveNoiseKernel ν₂) q
  rw [Measure.fst_compProd] at h1 h2
  have h3 := half_klDiv_add_half_klDiv_le (μ ⊗ₘ additiveNoiseKernel ν₁)
    (μ ⊗ₘ additiveNoiseKernel ν₂) (μ.prod q)
  rw [← compProd_half_add_half] at h3
  rw [mutualInfoMeasure.eq_def (μ ⊗ₘ additiveNoiseKernel (_ + _)), Measure.fst_compProd, ← hq]
  refine le_trans ?_ h3
  gcongr

end Noise

end InformationTheory
