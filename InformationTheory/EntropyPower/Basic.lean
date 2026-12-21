module

public import InformationTheory.EntropyPower.Minkowski
public import InformationTheory.EntropyPower.Superadditivity
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convolution
public import Mathlib.Probability.Independence.Basic

/-! # Entropy power and the entropy power inequality

The entropy power of an entropy `h` per coordinate is `exp (2h) / (2πe)`: the variance of a
Gaussian density with the same entropy per coordinate. For a density `p` on `ℝⁿ` it is
`entropyPower p = exp (2 H(p) / n) / (2πe)`; its average power is `n⁻¹ ∫ |x|² p`.

The density of the sum of two independent random vectors with densities `p` and `q` is the
convolution `x ↦ ∫ p(y) q(x - y) dy`. The entropy power inequality bounds the entropy power of
the convolution below by the sum of the entropy powers; since the entropy power is at most the
average power, it is bounded above by the sum of the average powers. Gaussian densities with
proportional covariances give equality in the entropy power inequality.

## Main definitions

* `InformationTheory.entropyPowerOf`, `InformationTheory.entropyPower`
* `InformationTheory.averagePower`
* `InformationTheory.convDensity`

## Main statements

* `InformationTheory.map_add_eq_withDensity_convDensity`: the density of a sum of independent
  random vectors.
* `InformationTheory.entropyPower_le_averagePower`
* `InformationTheory.entropyPower_add_entropyPower_le`: the entropy power inequality (stated by
  Shannon 1948, first proved by Stam 1959 and Blachman 1965; here by Rioul's transport argument).
* `InformationTheory.entropyPower_convDensity_le`
* `InformationTheory.convDensity_gaussianDensity`: the convolution of two Gaussian densities is
  Gaussian, and the covariances add.
* `InformationTheory.entropyPower_le_det_rpow`: the bound by the Gaussian density with the same
  second moments.
* `InformationTheory.entropyPower_gaussianDensity`: the entropy power of a Gaussian density is
  `(det Σ)^{1/n}` for its covariance `Σ`.
* `InformationTheory.entropyPower_add_entropyPower_gaussianDensity`,
  `InformationTheory.entropyPower_add_entropyPower_gaussianDensity_eq_iff`: Gaussian densities give
  equality in the entropy power inequality exactly when their covariances are proportional
  (Minkowski's determinant inequality).
-/

@[expose] public section

open MeasureTheory Real ProbabilityTheory

open scoped ENNReal

namespace InformationTheory

variable {n : ℕ}

/-- The entropy power of an entropy `h` per coordinate: `exp (2h) / (2πe)`. -/
noncomputable def entropyPowerOf (h : ℝ) : ℝ :=
  exp (2 * h) / (2 * π * exp 1)

/-- The entropy power of a density on `ℝⁿ`: `exp (2 H(p) / n) / (2πe)`. -/
noncomputable def entropyPower (p : (Fin n → ℝ) → ℝ) : ℝ :=
  entropyPowerOf (diffEntropy p / n)

/-- The average power per coordinate of a density on `ℝⁿ`: `n⁻¹ ∫ (∑ᵢ xᵢ²) p(x) dx`. -/
noncomputable def averagePower (p : (Fin n → ℝ) → ℝ) : ℝ :=
  (∫ x, (∑ i, x i ^ 2) * p x) / n

/-- The convolution of two densities on `ℝⁿ`: `x ↦ ∫ p(y) q(x - y) dy`. -/
noncomputable def convDensity (p q : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
  fun x ↦ ∫ y, p y * q (x - y)

/-- The entropy power of the entropy `log √(2πeN)` of a Gaussian of variance `N` is `N`. -/
theorem entropyPowerOf_log_sqrt {N : ℝ} (hN : 0 < N) :
    entropyPowerOf (log √(2 * π * exp 1 * N)) = N := by
  have h : 0 < 2 * π * exp 1 := by positivity
  rw [entropyPowerOf, log_sqrt (by positivity), mul_div_cancel₀ _ two_ne_zero,
    exp_log (by positivity), mul_div_cancel_left₀ _ h.ne']

theorem entropyPowerOf_pos (h : ℝ) : 0 < entropyPowerOf h := by
  unfold entropyPowerOf; positivity

theorem entropyPowerOf_mono : Monotone entropyPowerOf := fun h h' hh ↦ by
  unfold entropyPowerOf; gcongr

/-- `h ≤ ½ log (2πN) + V / (2N)` for all `N > V` gives entropy power at most `V`. -/
private theorem entropyPowerOf_le_of_forall {h V : ℝ} (hV : 0 ≤ V)
    (H : ∀ N, V < N → h ≤ 1 / 2 * log (2 * π * N) + (2 * N)⁻¹ * V) : entropyPowerOf h ≤ V := by
  refine le_of_forall_gt_imp_ge_of_dense fun N hN ↦ ?_
  have hN0 : 0 < N := hV.trans_lt hN
  refine (entropyPowerOf_mono ?_).trans (entropyPowerOf_log_sqrt hN0).le
  refine (H N hN).trans ?_
  rw [log_sqrt (by positivity), show 2 * π * exp 1 * N = 2 * π * N * exp 1 by ring,
    log_mul (by positivity) (exp_pos 1).ne', log_exp]
  have h1 : (2 * N)⁻¹ * V ≤ 1 / 2 := by
    rw [inv_mul_le_iff₀ (by positivity)]; linarith
  linarith

/-- The entropy power of a density on `ℝⁿ` is at most the average square distance to any centre:
white Gaussian noise has the largest entropy for its power. -/
theorem entropyPower_le_of_center (hn : 0 < n) {p : (Fin n → ℝ) → ℝ} (hp : IsProbDensity p)
    (hint : Integrable fun x ↦ negMulLog (p x)) (h₂ : Integrable fun x ↦ (∑ i, x i ^ 2) * p x)
    (m : Fin n → ℝ) :
    entropyPower p ≤ (∫ x, (∑ i, (x i - m i) ^ 2) * p x) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine entropyPowerOf_le_of_forall (div_nonneg (integral_nonneg fun x ↦
    mul_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (hp.1 x)) hn'.le) fun N hN ↦ ?_
  have hN0 : 0 < N := lt_of_le_of_lt (div_nonneg (integral_nonneg fun x ↦
    mul_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (hp.1 x)) hn'.le) hN
  have h := diffEntropy_le_of_secondMoment hp hint h₂ m hN0
  rw [div_le_iff₀ hn']
  refine h.trans (le_of_eq ?_)
  field_simp

theorem convDensity_eq_convolution (p q : (Fin n → ℝ) → ℝ) :
    convDensity p q = MeasureTheory.convolution p q (ContinuousLinearMap.lsmul ℝ ℝ) volume := rfl

private theorem ae_integrable_convDensity {p q : (Fin n → ℝ) → ℝ} (hp : Integrable p)
    (hq : Integrable q) : ∀ᵐ x, Integrable fun y ↦ p y * q (x - y) :=
  Integrable.ae_convolution_exists (ContinuousLinearMap.lsmul ℝ ℝ) hp hq

/-- The convolution of the laws of densities `p` and `q` has the density `convDensity p q`. -/
theorem conv_withDensity_ofReal {p q : (Fin n → ℝ) → ℝ} (hp : Integrable p) (hq : Integrable q)
    (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) ∗
        (volume.withDensity fun x ↦ ENNReal.ofReal (q x)) =
      volume.withDensity fun x ↦ ENNReal.ofReal (convDensity p q x) := by
  rw [conv_withDensity_eq_mlconvolution₀ hp.1.aemeasurable.ennreal_ofReal
    hq.1.aemeasurable.ennreal_ofReal]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_integrable_convDensity hp hq] with x hx
  rw [lconvolution_def, convDensity, ofReal_integral_eq_lintegral_ofReal hx
    (Filter.Eventually.of_forall fun y ↦ mul_nonneg (hp0 _) (hq0 _))]
  refine lintegral_congr fun y ↦ ?_
  rw [ENNReal.ofReal_mul (hp0 _), neg_add_eq_sub]

theorem isProbDensity_convDensity {p q : (Fin n → ℝ) → ℝ} (hp : IsProbDensity p)
    (hq : IsProbDensity q) : IsProbDensity (convDensity p q) := by
  refine ⟨fun x ↦ integral_nonneg fun y ↦ mul_nonneg (hp.1 _) (hq.1 _), ?_, ?_⟩
  · rw [convDensity_eq_convolution]
    exact hp.2.1.integrable_convolution _ hq.2.1
  · rw [convDensity_eq_convolution, integral_convolution _ hp.2.1 hq.2.1, hp.2.2, hq.2.2]
    simp

theorem measurable_convDensity {p q : (Fin n → ℝ) → ℝ} (hp : Measurable p) (hq : Measurable q) :
    Measurable (convDensity p q) := by
  have h : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ p z.2 * q (z.1 - z.2) :=
    (hp.comp measurable_snd).mul (hq.comp (measurable_fst.sub measurable_snd))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem convDensity_congr_ae {p q p' q' : (Fin n → ℝ) → ℝ} (hp : p =ᵐ[volume] p')
    (hq : q =ᵐ[volume] q') : convDensity p q = convDensity p' q' := by
  funext x
  refine integral_congr_ae ?_
  have h := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hq
  filter_upwards [hp, h] with y h1 h2
  rw [h1, h2]

/-- Integrals of a function of the sum of two independent vectors of densities `p` and `q`. -/
theorem integrable_and_integral_mul_convDensity {p q : (Fin n → ℝ) → ℝ} (hp : IsProbDensity p)
    (hq : IsProbDensity q) {f : (Fin n → ℝ) → ℝ} (hf : Measurable f)
    (hi : Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ f (z.1 + z.2))
      ((volume.withDensity fun x ↦ ENNReal.ofReal (p x)).prod
        (volume.withDensity fun x ↦ ENNReal.ofReal (q x)))) :
    Integrable (fun x ↦ convDensity p q x * f x) ∧
      ∫ x, convDensity p q x * f x = ∫ z : (Fin n → ℝ) × (Fin n → ℝ), f (z.1 + z.2)
        ∂((volume.withDensity fun x ↦ ENNReal.ofReal (p x)).prod
          (volume.withDensity fun x ↦ ENNReal.ofReal (q x))) := by
  have hr := isProbDensity_convDensity hp hq
  have hadd : MeasurePreserving (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ z.1 + z.2)
      ((volume.withDensity fun x ↦ ENNReal.ofReal (p x)).prod
        (volume.withDensity fun x ↦ ENNReal.ofReal (q x)))
      (volume.withDensity fun x ↦ ENNReal.ofReal (convDensity p q x)) :=
    ⟨by fun_prop, conv_withDensity_ofReal hp.2.1 hq.2.1 hp.1 hq.1⟩
  rw [← integrable_withDensity_ofReal_iff hr.2.1.1.aemeasurable hr.1,
    ← integral_withDensity_ofReal hr.2.1.1.aemeasurable hr.1]
  refine ⟨(hadd.integrable_comp hf.aestronglyMeasurable).1 hi, ?_⟩
  rw [← hadd.map_eq, integral_map hadd.measurable.aemeasurable hf.aestronglyMeasurable]

/-- The second moment of the sum about the mean `m` of the second vector is at most the sum of the
second moments. -/
private theorem secondMoment_convDensity {p q : (Fin n → ℝ) → ℝ} (hp : IsProbDensity p)
    (hq : IsProbDensity q) (hp₂ : Integrable fun x ↦ (∑ i, x i ^ 2) * p x)
    (hq₂ : Integrable fun x ↦ (∑ i, x i ^ 2) * q x) :
    Integrable (fun x ↦ (∑ i, x i ^ 2) * convDensity p q x) ∧
      ∫ x, (∑ i, (x i - ∫ y, y i * q y) ^ 2) * convDensity p q x ≤
        (∫ x, (∑ i, x i ^ 2) * p x) + ∫ x, (∑ i, x i ^ 2) * q x := by
  set P := volume.withDensity fun x ↦ ENNReal.ofReal (p x) with hP
  set Q := volume.withDensity fun x ↦ ENNReal.ofReal (q x) with hQ
  have hPprob : IsProbabilityMeasure P := hp.isProbabilityMeasure_withDensity
  have hQprob : IsProbabilityMeasure Q := hq.isProbabilityMeasure_withDensity
  have key : ∀ {f : (Fin n → ℝ) → ℝ}, IsProbDensity f →
      Integrable (fun x ↦ (∑ i, x i ^ 2) * f x) →
      (∀ i, Integrable (fun x : Fin n → ℝ ↦ x i)
        (volume.withDensity fun x ↦ ENNReal.ofReal (f x))) ∧
      (∀ i, Integrable (fun x : Fin n → ℝ ↦ x i ^ 2)
        (volume.withDensity fun x ↦ ENNReal.ofReal (f x))) ∧
      (∑ i, ∫ x, x i ^ 2 ∂(volume.withDensity fun x ↦ ENNReal.ofReal (f x))) =
        ∫ x, (∑ i, x i ^ 2) * f x := by
    intro f hf hf₂
    have hm := hf.2.1.1.aemeasurable
    have h1 : Integrable (fun x : Fin n → ℝ ↦ ∑ i, x i ^ 2)
        (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
      rw [integrable_withDensity_ofReal_iff hm hf.1]
      exact hf₂.congr (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
    have h2 : ∀ i, Integrable (fun x : Fin n → ℝ ↦ x i ^ 2)
        (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) := fun i ↦
      h1.mono' ((continuous_apply i).pow 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact Finset.single_le_sum (f := fun i ↦ x i ^ 2) (fun j _ ↦ sq_nonneg _)
          (Finset.mem_univ i))
    refine ⟨fun i ↦ ?_, h2, ?_⟩
    · rw [integrable_withDensity_ofReal_iff hm hf.1]
      exact (integrable_coord_mul hf hf₂ i).congr
        (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
    · rw [← integral_finsetSum _ fun i _ ↦ h2 i, integral_withDensity_ofReal hm hf.1]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
  obtain ⟨hp1, hp2, hp3⟩ := key hp hp₂
  obtain ⟨hq1, hq2, hq3⟩ := key hq hq₂
  have hcoord : ∀ (i : Fin n) (c : ℝ),
      Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ (z.1 i + z.2 i - c) ^ 2) (P.prod Q) ∧
      ∫ z : (Fin n → ℝ) × (Fin n → ℝ), (z.1 i + z.2 i - c) ^ 2 ∂(P.prod Q) =
        ∫ x, x i ^ 2 ∂P + ∫ y, y i ^ 2 ∂Q + 2 * ((∫ x, x i ∂P) * ∫ y, y i ∂Q) -
          2 * c * ∫ x, x i ∂P - 2 * c * ∫ y, y i ∂Q + c ^ 2 := by
    intro i c
    have a1 := (hp2 i).comp_fst Q
    have a2 := (hq2 i).comp_snd P
    have a3 := ((hp1 i).mul_prod (hq1 i)).const_mul 2
    have a4 := ((hp1 i).comp_fst Q).const_mul (2 * c)
    have a5 := ((hq1 i).comp_snd P).const_mul (2 * c)
    have a6 : Integrable (fun _ : (Fin n → ℝ) × (Fin n → ℝ) ↦ c ^ 2) (P.prod Q) :=
      integrable_const _
    have he : (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ (z.1 i + z.2 i - c) ^ 2) = fun z ↦
        z.1 i ^ 2 + z.2 i ^ 2 + 2 * (z.1 i * z.2 i) - 2 * c * z.1 i - 2 * c * z.2 i + c ^ 2 := by
      funext z; ring
    rw [he]
    have b1 := a1.add a2
    have b2 := b1.add a3
    have b3 := b2.sub a4
    have b4 := b3.sub a5
    refine ⟨b4.add a6, ?_⟩
    have e1 := integral_add b4 a6
    have e2 := integral_sub b3 a5
    have e3 := integral_sub b2 a4
    have e4 := integral_add b1 a3
    have e5 := integral_add a1 a2
    simp only [Pi.add_apply, Pi.sub_apply] at e1 e2 e3 e4 e5
    rw [e1, e2, e3, e4, e5, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_prod_mul (fun x : Fin n → ℝ ↦ x i) (fun x : Fin n → ℝ ↦ x i),
      integral_fun_fst (fun x : Fin n → ℝ ↦ x i ^ 2),
      integral_fun_snd (fun x : Fin n → ℝ ↦ x i ^ 2),
      integral_fun_fst (fun x : Fin n → ℝ ↦ x i), integral_fun_snd (fun x : Fin n → ℝ ↦ x i)]
    simp only [probReal_univ, integral_const, smul_eq_mul, one_mul]
    rfl
  have hall : ∀ m : Fin n → ℝ, Integrable (fun x ↦ convDensity p q x * ∑ i, (x i - m i) ^ 2) ∧
      ∫ x, convDensity p q x * ∑ i, (x i - m i) ^ 2 =
        ∑ i, ∫ z : (Fin n → ℝ) × (Fin n → ℝ), (z.1 i + z.2 i - m i) ^ 2 ∂(P.prod Q) := by
    intro m
    have h := integrable_and_integral_mul_convDensity hp hq
      (f := fun x ↦ ∑ i, (x i - m i) ^ 2) (by fun_prop)
      (integrable_finsetSum _ fun i _ ↦ (hcoord i (m i)).1)
    refine ⟨h.1, h.2.trans ?_⟩
    exact integral_finsetSum _ fun i _ ↦ (hcoord i (m i)).1
  constructor
  · have h := (hall 0).1
    simp only [Pi.zero_apply, sub_zero] at h
    exact h.congr (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
  · have hm : ∀ i, ∫ y, y i * q y = ∫ y, y i ∂Q := fun i ↦ by
      rw [hQ, integral_withDensity_ofReal hq.2.1.1.aemeasurable hq.1]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
    have h := (hall fun i ↦ ∫ y, y i * q y).2
    rw [integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _), h, ← hp3, ← hq3,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [(hcoord i _).2, hm i]
    nlinarith [sq_nonneg (∫ y, y i ∂Q)]

/-- The entropy of the sum of two independent vectors is finite if one of them has a finite
entropy and both have finite second moments. -/
theorem integrable_negMulLog_convDensity {p q : (Fin n → ℝ) → ℝ} (hp : IsProbDensity p)
    (hq : IsProbDensity q) (hqint : Integrable fun x ↦ negMulLog (q x))
    (hp₂ : Integrable fun x ↦ (∑ i, x i ^ 2) * p x)
    (hq₂ : Integrable fun x ↦ (∑ i, x i ^ 2) * q x) :
    Integrable fun x ↦ negMulLog (convDensity p q x) := by
  have hr := isProbDensity_convDensity hp hq
  refine integrable_negMulLog_of_integrable_max hr.1 hr.2.1.1
    (secondMoment_convDensity hp hq hp₂ hq₂).1 ?_
  let ψ : ℝ → ℝ := fun t ↦ max (-negMulLog t) 0
  have hψc : Continuous ψ := continuous_negMulLog.neg.max continuous_const
  have hψ : ConvexOn ℝ (Set.Ici 0) ψ :=
    concaveOn_negMulLog.neg.sup (convexOn_const 0 (convex_Ici 0))
  have hψq : Integrable fun x ↦ ψ (q x) := hqint.neg.pos_part
  have hPprob := hp.isProbabilityMeasure_withDensity
  have hpm := hp.2.1.1.aemeasurable
  have hdom : Integrable (convDensity p fun x ↦ ψ (q x)) := by
    rw [convDensity_eq_convolution]
    exact hp.2.1.integrable_convolution _ hψq
  refine Integrable.mono' hdom (hψc.comp_aestronglyMeasurable hr.2.1.1) ?_
  filter_upwards [ae_integrable_convDensity hp.2.1 hq.2.1,
    ae_integrable_convDensity hp.2.1 hψq] with x h1 h2
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  have h3 := hψ.map_integral_le (μ := volume.withDensity fun x ↦ ENNReal.ofReal (p x))
    (f := fun y ↦ q (x - y)) hψc.continuousOn isClosed_Ici
    (Filter.Eventually.of_forall fun y ↦ hq.1 _)
    ((integrable_withDensity_ofReal_iff hpm hp.1).2 h1)
    ((integrable_withDensity_ofReal_iff hpm hp.1).2 h2)
  rw [integral_withDensity_ofReal hpm hp.1, integral_withDensity_ofReal hpm hp.1] at h3
  exact h3

/-- The sum of two independent random vectors with densities `p` and `q` has the density
`convDensity p q`. -/
theorem map_add_eq_withDensity_convDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → (Fin n → ℝ)} {p q : (Fin n → ℝ) → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hXY : IndepFun X Y P) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hpm : AEMeasurable p volume) (hqm : AEMeasurable q volume)
    (hPX : P.map X = volume.withDensity fun x ↦ ENNReal.ofReal (p x))
    (hPY : P.map Y = volume.withDensity fun x ↦ ENNReal.ofReal (q x)) :
    P.map (X + Y) = volume.withDensity fun x ↦ ENNReal.ofReal (convDensity p q x) := by
  have hX' : SigmaFinite (P.map X) := by rw [hPX]; infer_instance
  have hY' : SigmaFinite (P.map Y) := by rw [hPY]; infer_instance
  rw [hXY.map_add_eq_map_conv_map' hX hY hX' hY', hPX, hPY]
  by_cases hP : P Set.univ = ∞
  · -- a σ-finite law cannot be independent of anything under an infinite measure, unless it is `0`
    exfalso
    have h1 : ∀ k, P.map X (spanningSets (P.map X) k) = 0 := fun k ↦ by
      have hms := measurableSet_spanningSets (P.map X) k
      have h2 := hXY.measure_inter_preimage_eq_mul _ _ hms (MeasurableSet.univ (α := Fin n → ℝ))
      rw [Set.preimage_univ, Set.inter_univ, hP, ← Measure.map_apply hX hms] at h2
      by_contra h0
      rw [ENNReal.mul_top h0] at h2
      exact (measure_spanningSets_lt_top (P.map X) k).ne h2
    have h3 : P.map X Set.univ = 0 := by
      rw [← iUnion_spanningSets (P.map X)]; exact measure_iUnion_null h1
    rw [Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ, hP] at h3
    exact ENNReal.top_ne_zero h3
  have hfin : ∀ {Z : Ω → (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}, Measurable Z → (∀ x, 0 ≤ f x) →
      AEMeasurable f volume → P.map Z = (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) →
      Integrable f := by
    intro Z f hZ hf hfm h
    refine ⟨hfm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf), ← setLIntegral_univ,
      ← withDensity_apply _ MeasurableSet.univ, ← h, Measure.map_apply hZ MeasurableSet.univ,
      Set.preimage_univ]
    exact lt_top_iff_ne_top.2 hP
  exact conv_withDensity_ofReal (hfin hX hp hpm hPX) (hfin hY hq hqm hPY) hp hq

/-- The entropy power of a density on `ℝⁿ` (`n > 0`) is at most its average power. -/
theorem entropyPower_le_averagePower (hn : 0 < n) {p : (Fin n → ℝ) → ℝ} (hp : IsProbDensity p)
    (hint : Integrable fun x ↦ negMulLog (p x))
    (h₂ : Integrable fun x ↦ (∑ i, x i ^ 2) * p x) :
    entropyPower p ≤ averagePower p := by
  simpa [averagePower] using entropyPower_le_of_center hn hp hint h₂ 0

/-- The inequality for entropy powers from its linear form, for the best weight. -/
private theorem entropyPowerOf_add_le_of_forall {h₁ h₂ h₃ : ℝ}
    (H : ∀ a b, 0 < a → 0 < b → a + b = 1 → a * h₁ + b * h₂ - log (transportConst a b) ≤ h₃) :
    entropyPowerOf h₁ + entropyPowerOf h₂ ≤ entropyPowerOf h₃ := by
  have hA := entropyPowerOf_pos h₁
  have hB := entropyPowerOf_pos h₂
  set A := entropyPowerOf h₁ with hAdef
  set B := entropyPowerOf h₂ with hBdef
  have hAB : 0 < A + B := add_pos hA hB
  have hc : 0 < 2 * π * exp 1 := by positivity
  have hlog : ∀ h, h = 1 / 2 * (log (2 * π * exp 1) + log (entropyPowerOf h)) := fun h ↦ by
    rw [entropyPowerOf, log_div (exp_pos _).ne' hc.ne', log_exp]; ring
  have ha : 0 < A / (A + B) := div_pos hA hAB
  have hb : 0 < B / (A + B) := div_pos hB hAB
  have hab : A / (A + B) + B / (A + B) = 1 := by field_simp
  have h := H _ _ ha hb hab
  have hC : log (transportConst (A / (A + B)) (B / (A + B))) =
      A / (A + B) * (1 / 2 * (log A - log (A + B))) +
        B / (A + B) * (1 / 2 * (log B - log (A + B))) := by
    rw [transportConst, log_mul (rpow_pos_of_pos (sqrt_pos.2 ha) _).ne'
      (rpow_pos_of_pos (sqrt_pos.2 hb) _).ne', log_rpow (sqrt_pos.2 ha), log_rpow (sqrt_pos.2 hb),
      log_sqrt ha.le, log_sqrt hb.le, log_div hA.ne' hAB.ne', log_div hB.ne' hAB.ne']
    ring
  rw [hC, hlog h₁, hlog h₂, ← hAdef, ← hBdef] at h
  have h1 : 1 / 2 * (log (2 * π * exp 1) + log (A + B)) ≤ h₃ := by
    refine le_trans (le_of_eq ?_) h
    have hb' : B / (A + B) = 1 - A / (A + B) := by linarith
    rw [hb']; ring
  rw [hlog h₃] at h1
  exact (log_le_log_iff hAB (entropyPowerOf_pos _)).1 (by linarith)

/-- **The entropy power inequality** (stated by Shannon 1948; first proved by Stam 1959 and Blachman
1965; the proof is Rioul's transport argument, 2017). For densities `p` and `q` on `ℝⁿ`
with finite entropies and second moments, the entropy power of their convolution is at least the sum
of their entropy powers. -/
theorem entropyPower_add_entropyPower_le (hn : 0 < n) {p q : (Fin n → ℝ) → ℝ}
    (hp : IsProbDensity p) (hq : IsProbDensity q)
    (hpint : Integrable fun x ↦ negMulLog (p x)) (hqint : Integrable fun x ↦ negMulLog (q x))
    (hp₂ : Integrable fun x ↦ (∑ i, x i ^ 2) * p x)
    (hq₂ : Integrable fun x ↦ (∑ i, x i ^ 2) * q x) :
    entropyPower p + entropyPower q ≤ entropyPower (convDensity p q) := by
  obtain ⟨p₀, hpm, hp₀, hpe⟩ := hp.exists_measurable
  obtain ⟨q₀, hqm, hq₀, hqe⟩ := hq.exists_measurable
  have hcong : ∀ {f g : (Fin n → ℝ) → ℝ}, f =ᵐ[volume] g → diffEntropy f = diffEntropy g :=
    fun h ↦ integral_congr_ae (h.mono fun x hx ↦ by simp only [hx])
  have hpint₀ : Integrable fun x ↦ negMulLog (p₀ x) :=
    hpint.congr (hpe.mono fun x hx ↦ by simp only [hx])
  have hqint₀ : Integrable fun x ↦ negMulLog (q₀ x) :=
    hqint.congr (hqe.mono fun x hx ↦ by simp only [hx])
  have hp₂' : Integrable fun x ↦ (∑ i, x i ^ 2) * p₀ x :=
    hp₂.congr (hpe.mono fun x hx ↦ by simp only [hx])
  have hq₂' : Integrable fun x ↦ (∑ i, x i ^ 2) * q₀ x :=
    hq₂.congr (hqe.mono fun x hx ↦ by simp only [hx])
  rw [convDensity_congr_ae hpe hqe, entropyPower, entropyPower, entropyPower, hcong hpe, hcong hqe]
  refine entropyPowerOf_add_le_of_forall fun a b ha hb hab ↦ ?_
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := le_diffEntropy_of_conv_eq hp₀ hq₀ (isProbDensity_convDensity hp₀ hq₀) hpm hqm
    (measurable_convDensity hpm hqm)
    (conv_withDensity_ofReal hp₀.2.1 hq₀.2.1 hp₀.1 hq₀.1) hpint₀ hqint₀
    (integrable_negMulLog_convDensity hp₀ hq₀ hqint₀ hp₂' hq₂') ha hb hab
  rw [le_div_iff₀ hn']
  refine le_trans (le_of_eq ?_) h
  field_simp

/-- The entropy power of the convolution of two densities on `ℝⁿ` with finite entropies and
second moments is at most the sum of their average powers. -/
theorem entropyPower_convDensity_le (hn : 0 < n) {p q : (Fin n → ℝ) → ℝ}
    (hp : IsProbDensity p) (hq : IsProbDensity q)
    (hpint : Integrable fun x ↦ negMulLog (p x)) (hqint : Integrable fun x ↦ negMulLog (q x))
    (hp₂ : Integrable fun x ↦ (∑ i, x i ^ 2) * p x)
    (hq₂ : Integrable fun x ↦ (∑ i, x i ^ 2) * q x) :
    entropyPower (convDensity p q) ≤ averagePower p + averagePower q := by
  obtain ⟨h1, h2⟩ := secondMoment_convDensity hp hq hp₂ hq₂
  refine (entropyPower_le_of_center hn (isProbDensity_convDensity hp hq)
    (integrable_negMulLog_convDensity hp hq hqint hp₂ hq₂) h1 fun i ↦ ∫ y, y i * q y).trans ?_
  rw [averagePower, averagePower, ← add_div]
  gcongr

private theorem gaussianDensity_eq_dotProduct (a : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    gaussianDensity a x =
      √a.det / (2 * π) ^ ((n : ℝ) / 2) * exp (-(1 / 2) * (x ⬝ᵥ a.mulVec x)) := by
  unfold gaussianDensity
  congr 3
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Completing the square in the product of two Gaussian densities at `y` and `x - y`. -/
private theorem gaussianDensity_mul_gaussianDensity_sub {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (x y : Fin n → ℝ) :
    gaussianDensity A y * gaussianDensity B (x - y) = gaussianDensity (A⁻¹ + B⁻¹)⁻¹ x *
      gaussianDensity (A + B) (y - ((A + B)⁻¹ * B).mulVec x) := by
  have hAd := hA.det_pos
  have hBd := hB.det_pos
  have hM := hA.add hB
  have hMd := hM.det_pos
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.2 hAd.ne'
  have hBu : IsUnit B.det := isUnit_iff_ne_zero.2 hBd.ne'
  have hMu : IsUnit (A + B).det := isUnit_iff_ne_zero.2 hMd.ne'
  have hBt : B.transpose = B := by
    have := hB.1; rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hMt : (A + B).transpose = A + B := by
    have := hM.1; rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hC : (A⁻¹ + B⁻¹)⁻¹ = B * (A + B)⁻¹ * A := by
    refine Matrix.inv_eq_right_inv ?_
    calc (A⁻¹ + B⁻¹) * (B * (A + B)⁻¹ * A)
        = (A⁻¹ * B + B⁻¹ * B) * ((A + B)⁻¹ * A) := by
          rw [← add_mul]; simp only [Matrix.mul_assoc]
      _ = (A⁻¹ * B + A⁻¹ * A) * ((A + B)⁻¹ * A) := by
          rw [Matrix.nonsing_inv_mul _ hBu, Matrix.nonsing_inv_mul _ hAu]
      _ = A⁻¹ * ((A + B) * (A + B)⁻¹) * A := by
          rw [← Matrix.mul_add, add_comm B A]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv _ hMu, mul_one, Matrix.nonsing_inv_mul _ hAu]
  have hC' : (A⁻¹ + B⁻¹)⁻¹ = B - B * ((A + B)⁻¹ * B) := by
    have h1 : (A + B)⁻¹ * A = 1 - (A + B)⁻¹ * B := by
      rw [eq_sub_iff_add_eq, ← Matrix.mul_add, Matrix.nonsing_inv_mul _ hMu]
    rw [hC, Matrix.mul_assoc, h1, Matrix.mul_sub, mul_one]
  have hdet : √A.det * √B.det = √(A⁻¹ + B⁻¹)⁻¹.det * √(A + B).det := by
    rw [← sqrt_mul hAd.le, hC, ← sqrt_mul' _ hMd.le, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    congr 1
    field_simp
  -- the quadratic forms
  set c := ((A + B)⁻¹ * B).mulVec x with hc
  have hMc : (A + B).mulVec c = B.mulVec x := by
    rw [hc, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hMu, one_mul]
  have hsymm : ∀ (X : Matrix (Fin n) (Fin n) ℝ), X.transpose = X → ∀ u v : Fin n → ℝ,
      u ⬝ᵥ X.mulVec v = v ⬝ᵥ X.mulVec u := fun X hX u v ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hX, dotProduct_comm]
  have hq : y ⬝ᵥ A.mulVec y + (x - y) ⬝ᵥ B.mulVec (x - y) =
      x ⬝ᵥ ((A⁻¹ + B⁻¹)⁻¹).mulVec x + (y - c) ⬝ᵥ (A + B).mulVec (y - c) := by
    have h1 : x ⬝ᵥ ((A⁻¹ + B⁻¹)⁻¹).mulVec x = x ⬝ᵥ B.mulVec x - x ⬝ᵥ B.mulVec c := by
      rw [hC', Matrix.sub_mulVec, dotProduct_sub, hc, Matrix.mulVec_mulVec]
    have h2 : (y - c) ⬝ᵥ (A + B).mulVec (y - c) =
        y ⬝ᵥ (A + B).mulVec y - 2 * (y ⬝ᵥ B.mulVec x) + c ⬝ᵥ B.mulVec x := by
      rw [Matrix.mulVec_sub, hMc, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        hsymm _ hMt c y, hMc]
      ring
    rw [h1, h2, hsymm B hBt c x, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      hsymm B hBt x y, Matrix.add_mulVec, dotProduct_add]
    ring
  simp only [gaussianDensity_eq_dotProduct]
  calc _ = (√A.det * √B.det) / ((2 * π) ^ ((n : ℝ) / 2) * (2 * π) ^ ((n : ℝ) / 2)) *
        exp (-(1 / 2) * (y ⬝ᵥ A.mulVec y + (x - y) ⬝ᵥ B.mulVec (x - y))) := by
        rw [mul_add, exp_add]; ring
    _ = _ := by rw [hdet, hq, mul_add, exp_add]; ring

/-- The convolution of two Gaussian densities is Gaussian, and the covariances add. -/
theorem convDensity_gaussianDensity {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hB : B.PosDef) : convDensity (gaussianDensity A) (gaussianDensity B) =
      gaussianDensity (A⁻¹ + B⁻¹)⁻¹ := by
  funext x
  unfold convDensity
  simp_rw [gaussianDensity_mul_gaussianDensity_sub hA hB x]
  rw [integral_const_mul, integral_sub_right_eq_self (gaussianDensity (A + B)),
    (isProbDensity_gaussianDensity (hA.add hB)).2.2, mul_one]

theorem gaussianDensity_le {a : Matrix (Fin n) (Fin n) ℝ} (ha : a.PosDef) (x : Fin n → ℝ) :
    gaussianDensity a x ≤ √a.det / (2 * π) ^ ((n : ℝ) / 2) := by
  rw [gaussianDensity_eq_dotProduct]
  refine mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2 ?_)
  have h := ha.posSemidef.dotProduct_mulVec_nonneg x
  rw [star_trivial] at h
  linarith

/-- Gaussian densities have finite second moments. -/
theorem integrable_sum_sq_mul_gaussianDensity {a : Matrix (Fin n) (Fin n) ℝ} (ha : a.PosDef) :
    Integrable fun x ↦ (∑ i, x i ^ 2) * gaussianDensity a x := by
  simp_rw [Finset.sum_mul]
  refine integrable_finsetSum _ fun i _ ↦ ?_
  by_contra hc
  have h := integral_mul_mul_gaussianDensity ha i i
  rw [integral_undef (by simpa only [sq] using hc)] at h
  exact (ha.inv.diag_pos (i := i)).ne h

/-- Gaussian densities have a finite entropy. -/
theorem integrable_negMulLog_gaussianDensity {a : Matrix (Fin n) (Fin n) ℝ} (ha : a.PosDef) :
    Integrable fun x ↦ negMulLog (gaussianDensity a x) := by
  have hg := isProbDensity_gaussianDensity ha
  refine integrable_negMulLog_of_integrable_max hg.1 hg.2.1.1
    (integrable_sum_sq_mul_gaussianDensity ha) ?_
  refine Integrable.mono' (hg.2.1.mul_const |log (√a.det / (2 * π) ^ ((n : ℝ) / 2))|)
    ((continuous_negMulLog.comp_aestronglyMeasurable hg.2.1.1).neg.sup
      aestronglyMeasurable_const) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  refine max_le ?_ (mul_nonneg (hg.1 x) (abs_nonneg _))
  simp only [negMulLog, neg_mul, neg_neg]
  rcases (hg.1 x).eq_or_lt with h0 | h0
  · simp [← h0]
  · exact mul_le_mul_of_nonneg_left ((log_le_log h0 (gaussianDensity_le ha x)).trans
      (le_abs_self _)) h0.le

/-- The entropy power of the Gaussian density of quadratic form `a` (covariance `a⁻¹`) is
`(det a⁻¹)^{1/n}`. -/
theorem entropyPower_gaussianDensity (hn : 0 < n) {a : Matrix (Fin n) (Fin n) ℝ} (ha : a.PosDef) :
    entropyPower (gaussianDensity a) = a⁻¹.det ^ (1 / n : ℝ) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc : 0 < 2 * π * exp 1 := by positivity
  have hd := ha.det_pos
  rw [entropyPower, diffEntropy_gaussianDensity ha, log_mul (by positivity) (by positivity),
    log_rpow hc, log_rpow hd, entropyPowerOf, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
    rpow_def_of_pos (inv_pos.2 hd), log_inv]
  have h : 2 * ((n / 2 * log (2 * π * exp 1) + -1 / 2 * log a.det) / n) =
      log (2 * π * exp 1) + -log a.det * (1 / n) := by
    field_simp
  rw [h, exp_add, exp_log hc, mul_div_cancel_left₀ _ hc.ne']

/-- The entropy power of a density on `ℝⁿ` is at most `(det M)^{1/n}`, the entropy power of the
Gaussian density with the same matrix `M` of second moments about a point `c`. -/
theorem entropyPower_le_det_rpow (hn : 0 < n) {p : (Fin n → ℝ) → ℝ} (hp : IsProbDensity p)
    (hint : Integrable fun x ↦ negMulLog (p x)) {c : Fin n → ℝ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hi : ∀ i j, Integrable fun x ↦ (x i - c i) * (x j - c j) * p x)
    (hm : ∀ i j, ∫ x, (x i - c i) * (x j - c j) * p x = M i j) :
    entropyPower p ≤ M.det ^ (1 / n : ℝ) := by
  have hp' : IsProbDensity fun y ↦ p (y + c) :=
    ⟨fun y ↦ hp.1 _, hp.2.1.comp_add_right c, by rw [integral_add_right_eq_self p, hp.2.2]⟩
  have hint' : Integrable fun y ↦ negMulLog (p (y + c)) := hint.comp_add_right c
  have hent : diffEntropy (fun y ↦ p (y + c)) = diffEntropy p :=
    integral_add_right_eq_self (fun x ↦ negMulLog (p x)) c
  have hi' : ∀ i j, Integrable fun y : Fin n → ℝ ↦ y i * y j * p (y + c) := fun i j ↦ by
    simpa using (hi i j).comp_add_right c
  have hm' : ∀ i j, ∫ y : Fin n → ℝ, y i * y j * p (y + c) = M i j := fun i j ↦ by
    have h := integral_add_right_eq_self (μ := volume)
      (fun x : Fin n → ℝ ↦ (x i - c i) * (x j - c j) * p x) c
    simp only [Pi.add_apply, add_sub_cancel_right] at h
    rw [h, hm]
  have h := diffEntropy_le_diffEntropy_gaussianDensity hp' hint' hi' hm'
  rw [hent] at h
  have h1 := entropyPower_gaussianDensity hn hM.inv
  rw [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hM.det_pos.ne')] at h1
  rw [← h1]
  exact entropyPowerOf_mono (div_le_div_of_nonneg_right h (Nat.cast_nonneg n))

/-- Two Gaussian densities give equality in the entropy power inequality exactly when their
quadratic forms are proportional: the equality case of Minkowski's determinant inequality for their
covariances. -/
theorem entropyPower_add_entropyPower_gaussianDensity_eq_iff (hn : 0 < n)
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    entropyPower (gaussianDensity A) + entropyPower (gaussianDensity B) =
        entropyPower (convDensity (gaussianDensity A) (gaussianDensity B)) ↔
      ∃ K : ℝ, 0 < K ∧ A = K • B := by
  have hS := hA.inv.add hB.inv
  rw [convDensity_gaussianDensity hA hB, entropyPower_gaussianDensity hn hA,
    entropyPower_gaussianDensity hn hB, entropyPower_gaussianDensity hn hS.inv,
    Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hS.det_pos.ne'),
    det_rpow_add_det_rpow_eq_iff hn hA.inv hB.inv]
  have key : ∀ {X Y : Matrix (Fin n) (Fin n) ℝ} {K : ℝ}, Y.PosDef → 0 < K → X = K • Y →
      X⁻¹ = K⁻¹ • Y⁻¹ := by
    intro X Y K hY hK h
    refine Matrix.inv_eq_right_inv ?_
    rw [h, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hK.ne', one_smul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hY.det_pos.ne')]
  constructor
  · rintro ⟨K, hK, h⟩
    refine ⟨K⁻¹, inv_pos.2 hK, ?_⟩
    have := key hB.inv hK h
    rwa [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hA.det_pos.ne'),
      Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hB.det_pos.ne')] at this
  · rintro ⟨K, hK, h⟩
    exact ⟨K⁻¹, inv_pos.2 hK, key hB hK h⟩

/-- Gaussian densities with proportional quadratic forms `K • B` and `B` (`K > 0`) give equality
in the entropy power inequality. -/
theorem entropyPower_add_entropyPower_gaussianDensity (hn : 0 < n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) {K : ℝ} (hK : 0 < K) :
    entropyPower (gaussianDensity (K • B)) + entropyPower (gaussianDensity B) =
      entropyPower (convDensity (gaussianDensity (K • B)) (gaussianDensity B)) :=
  (entropyPower_add_entropyPower_gaussianDensity_eq_iff hn (hB.smul hK) hB).2 ⟨K, hK, rfl⟩

end InformationTheory
