module

public import InformationTheory.ContinuousChannel.Basic
public import InformationTheory.ContinuousChannel.CodingProduct
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # The information density of Gaussian channels

For a sample `x` sent through a Gaussian noise of variance `a`, the logarithm of the likelihood
ratio of the received sample `y` with respect to a centred Gaussian law of variance `b` is
`(1/2) log (b / a) + (1/2) (y² / b - (y - x)² / a)` (`gaussianInfo`). If `x` is Gaussian of
variance `k` and `b = a + k`, this is the information density of the pair, of mean
`(1/2) log (b / a)`; its variance is at most the fourth moment of the standard Gaussian law. For
independent samples with noises of variances `a i` and inputs of variances `k i`, the information
density of the block is a sum of independent terms, of variance `O(n)`.

## Main statements

* `InformationTheory.gaussianReal_eq_withDensity_gaussianInfo`
* `InformationTheory.pi_gaussian_section_le`, `InformationTheory.pi_gaussian_joint_le`: the test
  sets for parallel Gaussian channels.
* `InformationTheory.whiteNoise_gaussianInfo_ge_le`: for a given signal of power at most `P`, the
  likelihood ratio does not exceed the capacity of the block by a multiple of `n`, but with
  probability `O(1 / n)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal NNReal

namespace InformationTheory

/-- The logarithm of the density at `y` of the Gaussian law of mean `x` and variance `a` with
respect to the centred Gaussian law of variance `b`. -/
noncomputable def gaussianInfo (a b x y : ℝ) : ℝ :=
  1 / 2 * log (b / a) + 1 / 2 * (y ^ 2 / b - (y - x) ^ 2 / a)

theorem measurable_gaussianInfo (a b : ℝ) :
    Measurable fun z : ℝ × ℝ ↦ gaussianInfo a b z.1 z.2 := by
  unfold gaussianInfo; fun_prop

theorem gaussianReal_eq_withDensity_gaussianInfo {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    gaussianReal x a.toNNReal =
      (gaussianReal 0 b.toNNReal).withDensity
        fun y ↦ ENNReal.ofReal (exp (gaussianInfo a b x y)) := by
  have ha' : a.toNNReal ≠ 0 := (Real.toNNReal_pos.2 ha).ne'
  have hb' : b.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hb).ne'
  have hm : Measurable fun y ↦ ENNReal.ofReal (exp (gaussianInfo a b x y)) := by
    unfold gaussianInfo; fun_prop
  rw [gaussianReal_of_var_ne_zero _ ha', gaussianReal_of_var_ne_zero _ hb',
    ← withDensity_mul _ (measurable_gaussianPDF _ _) hm]
  congr 1
  funext y
  rw [Pi.mul_apply, gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  rw [gaussianPDFReal, gaussianPDFReal, Real.coe_toNNReal _ ha.le, Real.coe_toNNReal _ hb.le,
    gaussianInfo, exp_add]
  have h1 : exp (1 / 2 * log (b / a)) = √b / √a := by
    rw [← sqrt_div hb.le, sqrt_eq_rpow, rpow_def_of_pos (by positivity)]
    ring_nf
  have h2 : exp (-(y - x) ^ 2 / (2 * a)) = exp (-(y - 0) ^ 2 / (2 * b)) *
      exp (1 / 2 * (y ^ 2 / b - (y - x) ^ 2 / a)) := by
    rw [← exp_add]
    congr 1
    field_simp
    ring
  rw [h1, h2, sqrt_mul (by positivity) a, sqrt_mul (by positivity) b]
  have hsa : √a ≠ 0 := (sqrt_pos.2 ha).ne'
  have hsb : √b ≠ 0 := (sqrt_pos.2 hb).ne'
  field_simp

section Moments

/-- The fourth moment of the standard Gaussian law. -/
noncomputable def gaussianFourthMoment : ℝ := ∫ z, z ^ 4 ∂gaussianReal 0 1

theorem gaussianFourthMoment_nonneg : 0 ≤ gaussianFourthMoment :=
  integral_nonneg fun z ↦ by positivity

theorem integrable_pow_gaussianReal (μ : ℝ) (v : ℝ≥0) (n : ℕ) :
    Integrable (fun z ↦ z ^ n) (gaussianReal μ v) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h := (memLp_id_gaussianReal (μ := μ) (v := v) n).integrable_norm_pow hn.ne'
    refine h.mono (by fun_prop) (Eventually.of_forall fun z ↦ ?_)
    simp

theorem memLp_two_sq_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    MemLp (fun z ↦ z ^ 2) 2 (gaussianReal μ v) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  simpa only [← pow_mul] using integrable_pow_gaussianReal μ v 4

theorem integral_sq_gaussianReal {a : ℝ} (ha : 0 ≤ a) :
    ∫ z, z ^ 2 ∂gaussianReal 0 a.toNNReal = a := by
  have h := variance_eq_sub (memLp_id_gaussianReal (μ := 0) (v := a.toNNReal) 2)
  rw [variance_id_gaussianReal] at h
  simp only [Pi.pow_apply, id_eq, integral_id_gaussianReal] at h
  rw [Real.coe_toNNReal _ ha] at h
  linarith

theorem integral_pow_four_gaussianReal {a : ℝ} (ha : 0 ≤ a) :
    ∫ z, z ^ 4 ∂gaussianReal 0 a.toNNReal = a ^ 2 * gaussianFourthMoment := by
  have h : gaussianReal 0 a.toNNReal = (gaussianReal 0 1).map (√a * ·) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp [ha]
  rw [h, integral_map (by fun_prop) (by fun_prop), gaussianFourthMoment, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  change (√a * z) ^ 4 = a ^ 2 * z ^ 4
  rw [mul_pow, show (√a) ^ 4 = ((√a) ^ 2) ^ 2 by ring, sq_sqrt ha]

end Moments

section OneSample

variable {a k : ℝ}

/-- The Gaussian channel for one sample: the received sample is Gaussian about the sample sent. -/
theorem additiveNoiseKernel_gaussianReal_apply (a : ℝ≥0) (x : ℝ) :
    additiveNoiseKernel (gaussianReal 0 a) x = gaussianReal x a := by
  rw [additiveNoiseKernel_apply, gaussianReal_map_const_add, zero_add]

/-- The received sample for a Gaussian input is Gaussian. -/
theorem additiveNoiseKernel_gaussianReal_comp (ha : 0 ≤ a) (hk : 0 ≤ k) :
    additiveNoiseKernel (gaussianReal 0 a.toNNReal) ∘ₘ gaussianReal 0 k.toNNReal =
      gaussianReal 0 (a + k).toNNReal := by
  rw [← Measure.snd_compProd, compProd_additiveNoiseKernel, Measure.snd,
    Measure.map_map measurable_snd (by fun_prop)]
  change ((gaussianReal 0 k.toNNReal).prod (gaussianReal 0 a.toNNReal)).map
    (fun p ↦ p.1 + p.2) = _
  have h := gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := k.toNNReal)
    (v₂ := a.toNNReal)
  rw [Measure.conv] at h
  rw [h, zero_add, ← Real.toNNReal_add hk ha, add_comm k]

/-- The information density of a Gaussian channel with a Gaussian input. -/
theorem gaussianInfo_joint (ha : 0 < a) (hk : 0 ≤ k) :
    MemLp (fun z : ℝ × ℝ ↦ gaussianInfo a (a + k) z.1 z.2) 2
        (gaussianReal 0 k.toNNReal ⊗ₘ additiveNoiseKernel (gaussianReal 0 a.toNNReal)) ∧
      ∫ z, gaussianInfo a (a + k) z.1 z.2
          ∂(gaussianReal 0 k.toNNReal ⊗ₘ additiveNoiseKernel (gaussianReal 0 a.toNNReal)) =
        1 / 2 * log ((a + k) / a) ∧
      Var[fun z : ℝ × ℝ ↦ gaussianInfo a (a + k) z.1 z.2;
          gaussianReal 0 k.toNNReal ⊗ₘ additiveNoiseKernel (gaussianReal 0 a.toNNReal)] ≤
        gaussianFourthMoment := by
  have hb : 0 < a + k := by linarith
  set P := gaussianReal 0 k.toNNReal ⊗ₘ additiveNoiseKernel (gaussianReal 0 a.toNNReal) with hP
  have hsnd : MeasurePreserving Prod.snd P (gaussianReal 0 (a + k).toNNReal) :=
    ⟨measurable_snd, by
      rw [← additiveNoiseKernel_gaussianReal_comp ha.le hk, ← Measure.snd_compProd]; rfl⟩
  have hsub : MeasurePreserving (fun z : ℝ × ℝ ↦ z.2 - z.1) P (gaussianReal 0 a.toNNReal) := by
    refine ⟨by fun_prop, ?_⟩
    rw [hP, compProd_additiveNoiseKernel, Measure.map_map (by fun_prop) (by fun_prop)]
    have : (fun z : ℝ × ℝ ↦ z.2 - z.1) ∘ (fun p ↦ (p.1, p.1 + p.2)) = Prod.snd := by
      funext p; simp
    rw [this]
    exact Measure.snd_prod
  have m1 : MemLp (fun z : ℝ × ℝ ↦ z.2 ^ 2) 2 P :=
    (memLp_two_sq_gaussianReal 0 _).comp_measurePreserving hsnd
  have m2 : MemLp (fun z : ℝ × ℝ ↦ (z.2 - z.1) ^ 2) 2 P :=
    (memLp_two_sq_gaussianReal 0 _).comp_measurePreserving hsub
  have e1 : ∫ z, z.2 ^ 2 ∂P = a + k := by
    rw [← integral_sq_gaussianReal hb.le, ← hsnd.map_eq,
      integral_map measurable_snd.aemeasurable (by fun_prop)]
  have e2 : ∫ z, (z.2 - z.1) ^ 2 ∂P = a := by
    conv_rhs => rw [← integral_sq_gaussianReal ha.le]
    rw [← hsub.map_eq, integral_map (by fun_prop) (by fun_prop)]
  have e3 : ∫ z, z.2 ^ 4 ∂P = (a + k) ^ 2 * gaussianFourthMoment := by
    rw [← integral_pow_four_gaussianReal hb.le, ← hsnd.map_eq,
      integral_map measurable_snd.aemeasurable (by fun_prop)]
  have e4 : ∫ z, (z.2 - z.1) ^ 4 ∂P = a ^ 2 * gaussianFourthMoment := by
    rw [← integral_pow_four_gaussianReal ha.le, ← hsub.map_eq,
      integral_map (by fun_prop) (by fun_prop)]
  have i3 : Integrable (fun z : ℝ × ℝ ↦ z.2 ^ 4) P :=
    hsnd.integrable_comp_of_integrable (integrable_pow_gaussianReal 0 _ 4)
  have i4 : Integrable (fun z : ℝ × ℝ ↦ (z.2 - z.1) ^ 4) P :=
    hsub.integrable_comp_of_integrable (integrable_pow_gaussianReal 0 _ 4)
  have mq : MemLp (fun z : ℝ × ℝ ↦ 1 / 2 * (z.2 ^ 2 / (a + k) - (z.2 - z.1) ^ 2 / a)) 2 P := by
    have := ((m1.const_mul (a + k)⁻¹).sub (m2.const_mul a⁻¹)).const_mul (1 / 2)
    refine this.congr_norm (by fun_prop) (Eventually.of_forall fun z ↦ ?_)
    simp only [Pi.sub_apply, div_eq_inv_mul]
  have hmem : MemLp (fun z : ℝ × ℝ ↦ gaussianInfo a (a + k) z.1 z.2) 2 P :=
    (memLp_const (1 / 2 * log ((a + k) / a))).add mq
  refine ⟨hmem, ?_, ?_⟩
  · unfold gaussianInfo
    rw [integral_add (integrable_const _) (mq.integrable one_le_two), integral_const,
      probReal_univ, one_smul, integral_const_mul,
      integral_sub ((m1.integrable one_le_two).div_const _)
        ((m2.integrable one_le_two).div_const _),
      integral_div, integral_div, e1, e2, div_self hb.ne', div_self ha.ne']
    simp
  · have h1 : Var[fun z : ℝ × ℝ ↦ gaussianInfo a (a + k) z.1 z.2; P] =
        Var[fun z : ℝ × ℝ ↦ 1 / 2 * (z.2 ^ 2 / (a + k) - (z.2 - z.1) ^ 2 / a); P] :=
      variance_const_add mq.aestronglyMeasurable _
    rw [h1]
    refine (variance_le_expectation_sq mq.aestronglyMeasurable).trans ?_
    have h2 : ∫ z, (1 / (2 * (a + k) ^ 2) * z.2 ^ 4 + 1 / (2 * a ^ 2) * (z.2 - z.1) ^ 4) ∂P =
        gaussianFourthMoment := by
      rw [integral_add (i3.const_mul _) (i4.const_mul _), integral_const_mul, integral_const_mul,
        e3, e4]
      field_simp
      ring
    rw [← h2]
    refine integral_mono mq.integrable_sq ((i3.const_mul _).add (i4.const_mul _)) fun z ↦ ?_
    simp only [Pi.pow_apply]
    have h3 : 1 / (2 * (a + k) ^ 2) * z.2 ^ 4 = 1 / 2 * (z.2 ^ 2 / (a + k)) ^ 2 := by
      field_simp
    have h4 : 1 / (2 * a ^ 2) * (z.2 - z.1) ^ 4 = 1 / 2 * ((z.2 - z.1) ^ 2 / a) ^ 2 := by
      field_simp
    rw [h3, h4]
    nlinarith [sq_nonneg (z.2 ^ 2 / (a + k) + (z.2 - z.1) ^ 2 / a)]

/-- The logarithm of the likelihood ratio of a Gaussian channel, for a given input `x`. -/
theorem gaussianInfo_given {b : ℝ} (ha : 0 < a) (hab : a ≤ b) (x : ℝ) :
    MemLp (gaussianInfo a b x) 2 (gaussianReal x a.toNNReal) ∧
      ∫ y, gaussianInfo a b x y ∂gaussianReal x a.toNNReal =
        1 / 2 * log (b / a) + 1 / 2 * ((x ^ 2 + a) / b - 1) ∧
      Var[gaussianInfo a b x; gaussianReal x a.toNNReal] ≤
        2 * x ^ 2 / b + gaussianFourthMoment := by
  have hb : 0 < b := ha.trans_le hab
  set P := gaussianReal 0 a.toNNReal with hP
  have hmp : MeasurePreserving (x + ·) P (gaussianReal x a.toNNReal) :=
    ⟨by fun_prop, by rw [hP, gaussianReal_map_const_add, zero_add]⟩
  have hm : Measurable (gaussianInfo a b x) := by unfold gaussianInfo; fun_prop
  set c := 1 / 2 * log (b / a) + 1 / 2 * (x ^ 2 / b) with hc
  set g : ℝ → ℝ := fun z ↦ x / b * z + 1 / 2 * (1 / b - 1 / a) * z ^ 2 with hg
  have hcomp : ∀ z, gaussianInfo a b x (x + z) = c + g z := by
    intro z
    simp only [gaussianInfo, hc, hg]
    ring
  have m1 : MemLp (fun z : ℝ ↦ z) 2 P := memLp_id_gaussianReal 2
  have m2 : MemLp (fun z : ℝ ↦ z ^ 2) 2 P := memLp_two_sq_gaussianReal 0 _
  have mg : MemLp g 2 P := (m1.const_mul _).add (m2.const_mul _)
  have hmem : MemLp (gaussianInfo a b x) 2 (gaussianReal x a.toNNReal) := by
    rw [← hmp.map_eq, memLp_map_measure_iff hm.aestronglyMeasurable (by fun_prop)]
    have : gaussianInfo a b x ∘ (x + ·) = fun z ↦ c + g z := funext hcomp
    rw [this]
    exact (memLp_const c).add mg
  have e1 : ∫ z, z ∂P = 0 := integral_id_gaussianReal
  have e2 : ∫ z, z ^ 2 ∂P = a := integral_sq_gaussianReal ha.le
  have e4 : ∫ z, z ^ 4 ∂P = a ^ 2 * gaussianFourthMoment := integral_pow_four_gaussianReal ha.le
  refine ⟨hmem, ?_, ?_⟩
  · rw [← hmp.map_eq, integral_map (by fun_prop) hm.aestronglyMeasurable]
    simp only [hcomp]
    rw [integral_add (integrable_const _) (mg.integrable one_le_two), integral_add
      ((m1.integrable one_le_two).const_mul _) ((m2.integrable one_le_two).const_mul _),
      integral_const_mul, integral_const_mul, e1, e2, hc]
    simp only [integral_const, probReal_univ, smul_eq_mul]
    field_simp
    ring
  · rw [← hmp.map_eq, variance_map hm.aemeasurable (by fun_prop)]
    have : gaussianInfo a b x ∘ (x + ·) = fun z ↦ c + g z := funext hcomp
    rw [this, variance_const_add mg.aestronglyMeasurable]
    refine (variance_le_expectation_sq mg.aestronglyMeasurable).trans ?_
    have i2 := m2.integrable one_le_two
    have i4 : Integrable (fun z : ℝ ↦ z ^ 4) P := integrable_pow_gaussianReal 0 _ 4
    calc ∫ z, (g ^ 2) z ∂P
        ≤ ∫ z, (2 * (x / b) ^ 2 * z ^ 2 + 1 / 2 * (1 / b - 1 / a) ^ 2 * z ^ 4) ∂P := by
          refine integral_mono mg.integrable_sq ((i2.const_mul _).add (i4.const_mul _)) fun z ↦ ?_
          simp only [Pi.pow_apply, hg]
          nlinarith [sq_nonneg (x / b * z - 1 / 2 * (1 / b - 1 / a) * z ^ 2)]
      _ = 2 * x ^ 2 / b * (a / b) + 1 / 2 * (1 - a / b) ^ 2 * gaussianFourthMoment := by
          rw [integral_add (i2.const_mul _) (i4.const_mul _), integral_const_mul,
            integral_const_mul, e2, e4]
          field_simp
          ring
      _ ≤ 2 * x ^ 2 / b * 1 + 1 * gaussianFourthMoment := by
          have h1 : a / b ≤ 1 := (div_le_one hb).2 hab
          have h0 : 0 < a / b := by positivity
          have h2 : 1 / 2 * (1 - a / b) ^ 2 ≤ 1 := by nlinarith
          have := gaussianFourthMoment_nonneg
          gcongr
      _ = _ := by ring

end OneSample

section Block

variable {n : ℕ} {a k : Fin n → ℝ}

/-- The channel adding independent Gaussian noises acts on the samples independently. -/
theorem additiveNoiseKernel_pi_gaussianReal_apply (a : Fin n → ℝ) (x : Fin n → ℝ) :
    additiveNoiseKernel (Measure.pi fun i ↦ gaussianReal 0 (a i).toNNReal) x =
      Measure.pi fun i ↦ additiveNoiseKernel (gaussianReal 0 (a i).toNNReal) (x i) := by
  rw [additiveNoiseKernel_apply]
  have : (x + ·) = fun (y : Fin n → ℝ) i ↦ (x i + ·) (y i) := rfl
  rw [this, Measure.pi_map_pi fun i ↦ (measurable_const_add (x i)).aemeasurable]
  simp_rw [additiveNoiseKernel_apply]

/-- The received signal for independent Gaussian inputs has independent Gaussian samples. -/
theorem additiveNoiseKernel_pi_gaussianReal_comp (ha : ∀ i, 0 < a i) (hk : ∀ i, 0 ≤ k i) :
    additiveNoiseKernel (Measure.pi fun i ↦ gaussianReal 0 (a i).toNNReal) ∘ₘ
        Measure.pi (fun i ↦ gaussianReal 0 (k i).toNNReal) =
      Measure.pi fun i ↦ gaussianReal 0 (a i + k i).toNNReal := by
  rw [comp_pi_eq _ (fun i ↦ additiveNoiseKernel (gaussianReal 0 (a i).toNNReal))
    (additiveNoiseKernel_pi_gaussianReal_apply a)]
  congr 1
  funext i
  exact additiveNoiseKernel_gaussianReal_comp (ha i).le (hk i)

/-- For every signal `x`, the received signals whose likelihood ratio at `x` is at least `exp γ`
have probability at most `exp (-γ)` under the reference law. -/
theorem pi_gaussian_section_le {b : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (x : Fin n → ℝ) (γ : ℝ) :
    Measure.pi (fun i ↦ gaussianReal 0 (b i).toNNReal)
        {y | γ ≤ ∑ i, gaussianInfo (a i) (b i) (x i) (y i)} ≤ ENNReal.ofReal (exp (-γ)) := by
  have h := pi_prod_ge_le (fun i ↦ gaussianReal 0 (b i).toNNReal)
    (ρ := fun i y ↦ ENNReal.ofReal (exp (gaussianInfo (a i) (b i) (x i) y)))
    (fun i ↦ (measurable_exp.comp ((measurable_gaussianInfo _ _).comp
      measurable_prodMk_left)).ennreal_ofReal)
    (fun i ↦ by
      have h1 := congrArg (fun μ : Measure ℝ ↦ μ Set.univ)
        (gaussianReal_eq_withDensity_gaussianInfo (ha i) (hb i) (x i))
      simp only [measure_univ, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ] at h1
      exact h1.symm.le) γ
  refine (measure_mono fun y hy ↦ ?_).trans h
  have hy' : γ ≤ ∑ i, gaussianInfo (a i) (b i) (x i) (y i) := hy
  change ENNReal.ofReal (exp γ) ≤ ∏ i, ENNReal.ofReal (exp (gaussianInfo (a i) (b i) (x i) (y i)))
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (exp_pos _).le, ← exp_sum]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 hy')

/-- For parallel Gaussian channels of noise variances `a i` with independent Gaussian inputs of
variances `k i`, the information density of the block is at most
`(1/2) ∑ᵢ log ((aᵢ + kᵢ) / aᵢ) - t` with probability at most `K n / t²`. -/
theorem pi_gaussian_joint_le (ha : ∀ i, 0 < a i) (hk : ∀ i, 0 ≤ k i) {t : ℝ} (ht : 0 < t) :
    (Measure.pi (fun i ↦ gaussianReal 0 (k i).toNNReal) ⊗ₘ
        additiveNoiseKernel (Measure.pi fun i ↦ gaussianReal 0 (a i).toNNReal))
      {z | ∑ i, gaussianInfo (a i) (a i + k i) (z.1 i) (z.2 i) ≤
        1 / 2 * ∑ i, log ((a i + k i) / a i) - t} ≤
      ENNReal.ofReal (n * gaussianFourthMoment / t ^ 2) := by
  have hm : MeasurableSet {z : (Fin n → ℝ) × (Fin n → ℝ) |
      ∑ i, gaussianInfo (a i) (a i + k i) (z.1 i) (z.2 i) ≤
        1 / 2 * ∑ i, log ((a i + k i) / a i) - t} := by
    unfold gaussianInfo
    exact measurableSet_le (by fun_prop) (by fun_prop)
  rw [map_pi_compProd_eq _ (fun i ↦ additiveNoiseKernel (gaussianReal 0 (a i).toNNReal))
    (additiveNoiseKernel_pi_gaussianReal_apply a), Measure.map_apply (by fun_prop) hm]
  have hV : ∑ i, Var[fun z : ℝ × ℝ ↦ gaussianInfo (a i) (a i + k i) z.1 z.2;
      gaussianReal 0 (k i).toNNReal ⊗ₘ additiveNoiseKernel (gaussianReal 0 (a i).toNNReal)] ≤
      n * gaussianFourthMoment := by
    calc _ ≤ ∑ _i : Fin n, gaussianFourthMoment :=
          Finset.sum_le_sum fun i _ ↦ (gaussianInfo_joint (ha i) (hk i)).2.2
      _ = _ := by simp
  have hmean : 1 / 2 * ∑ i, log ((a i + k i) / a i) ≤
      ∑ i, ∫ z, gaussianInfo (a i) (a i + k i) z.1 z.2 ∂(gaussianReal 0 (k i).toNNReal ⊗ₘ
        additiveNoiseKernel (gaussianReal 0 (a i).toNNReal)) := by
    rw [Finset.mul_sum]
    exact (Finset.sum_congr rfl fun i _ ↦ (gaussianInfo_joint (ha i) (hk i)).2.1.symm).le
  exact pi_sum_le_sub_le _ (fun i ↦ (gaussianInfo_joint (ha i) (hk i)).1) hV ht hmean

/-- The same bound above the mean. -/
theorem pi_gaussian_joint_ge_le (ha : ∀ i, 0 < a i) (hk : ∀ i, 0 ≤ k i) {t : ℝ} (ht : 0 < t) :
    (Measure.pi (fun i ↦ gaussianReal 0 (k i).toNNReal) ⊗ₘ
        additiveNoiseKernel (Measure.pi fun i ↦ gaussianReal 0 (a i).toNNReal))
      {z | 1 / 2 * ∑ i, log ((a i + k i) / a i) + t ≤
        ∑ i, gaussianInfo (a i) (a i + k i) (z.1 i) (z.2 i)} ≤
      ENNReal.ofReal (n * gaussianFourthMoment / t ^ 2) := by
  have hm : MeasurableSet {z : (Fin n → ℝ) × (Fin n → ℝ) |
      1 / 2 * ∑ i, log ((a i + k i) / a i) + t ≤
        ∑ i, gaussianInfo (a i) (a i + k i) (z.1 i) (z.2 i)} := by
    unfold gaussianInfo
    exact measurableSet_le (by fun_prop) (by fun_prop)
  rw [map_pi_compProd_eq _ (fun i ↦ additiveNoiseKernel (gaussianReal 0 (a i).toNNReal))
    (additiveNoiseKernel_pi_gaussianReal_apply a), Measure.map_apply (by fun_prop) hm]
  have hV : ∑ i, Var[fun z : ℝ × ℝ ↦ gaussianInfo (a i) (a i + k i) z.1 z.2;
      gaussianReal 0 (k i).toNNReal ⊗ₘ additiveNoiseKernel (gaussianReal 0 (a i).toNNReal)] ≤
      n * gaussianFourthMoment := by
    calc _ ≤ ∑ _i : Fin n, gaussianFourthMoment :=
          Finset.sum_le_sum fun i _ ↦ (gaussianInfo_joint (ha i) (hk i)).2.2
      _ = _ := by simp
  have hmean : ∑ i, ∫ z, gaussianInfo (a i) (a i + k i) z.1 z.2 ∂(gaussianReal 0 (k i).toNNReal ⊗ₘ
      additiveNoiseKernel (gaussianReal 0 (a i).toNNReal)) ≤
      1 / 2 * ∑ i, log ((a i + k i) / a i) := by
    rw [Finset.mul_sum]
    exact (Finset.sum_congr rfl fun i _ ↦ (gaussianInfo_joint (ha i) (hk i)).2.1).le
  exact pi_add_le_sum_le _ (fun i ↦ (gaussianInfo_joint (ha i) (hk i)).1) hV ht hmean

/-- For a signal `x` of power at most `P` sent through white Gaussian noise of power `N`, the
logarithm of the likelihood ratio with respect to white Gaussian noise of power `P + N` is at least
`(n/2) log ((P + N) / N) + t` with probability at most `(2 + K) n / t²`. -/
theorem whiteNoise_gaussianInfo_ge_le {P N : ℝ} (hP : 0 ≤ P) (hN : 0 < N) {x : Fin n → ℝ}
    (hx : ∑ i, x i ^ 2 ≤ n * P) {t : ℝ} (ht : 0 < t) :
    additiveNoiseKernel (whiteNoise n N) x
        {y | n / 2 * log ((P + N) / N) + t ≤ ∑ i, gaussianInfo N (P + N) (x i) (y i)} ≤
      ENNReal.ofReal (n * (2 + gaussianFourthMoment) / t ^ 2) := by
  have hb : 0 < P + N := by linarith
  have hNb : N ≤ P + N := by linarith
  have hsum : (∑ i, x i ^ 2) / (P + N) ≤ n := by
    rw [div_le_iff₀ hb]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  rw [isMemorylessKernel_additiveNoiseKernel_whiteNoise n N x]
  simp only [additiveNoiseKernel_gaussianReal_apply]
  refine pi_add_le_sum_le _ (L := fun i ↦ gaussianInfo N (P + N) (x i))
    (fun i ↦ (gaussianInfo_given hN hNb (x i)).1) ?_ ht ?_
  · calc _ ≤ ∑ i : Fin n, (2 * x i ^ 2 / (P + N) + gaussianFourthMoment) :=
          Finset.sum_le_sum fun i _ ↦ (gaussianInfo_given hN hNb (x i)).2.2
      _ = 2 * ((∑ i, x i ^ 2) / (P + N)) + n * gaussianFourthMoment := by
          rw [Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
          simp [mul_div_assoc]
      _ ≤ _ := by linarith
  · calc _ = ∑ i : Fin n, (1 / 2 * log ((P + N) / N) + 1 / 2 * ((x i ^ 2 + N) / (P + N) - 1)) :=
          Finset.sum_congr rfl fun i _ ↦ (gaussianInfo_given hN hNb (x i)).2.1
      _ = n / 2 * log ((P + N) / N) +
          1 / 2 * ((∑ i, x i ^ 2 + n * N) / (P + N) - n) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
            ← Finset.sum_div, Finset.sum_add_distrib]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ _ := by
          have : (∑ i, x i ^ 2 + n * N) / (P + N) ≤ n := by
            rw [div_le_iff₀ hb]
            linarith
          linarith

/-- The law of the signal received when `x` is sent through parallel Gaussian channels has the
density `exp (∑ᵢ gaussianInfo (a i) (b i) (x i) (y i))` with respect to the reference law. -/
theorem additiveNoiseKernel_pi_eq_withDensity {b : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) (x : Fin n → ℝ) :
    additiveNoiseKernel (Measure.pi fun i ↦ gaussianReal 0 (a i).toNNReal) x =
      (Measure.pi fun i ↦ gaussianReal 0 (b i).toNNReal).withDensity fun y ↦
        ENNReal.ofReal (exp (∑ i, gaussianInfo (a i) (b i) (x i) (y i))) := by
  rw [additiveNoiseKernel_pi_gaussianReal_apply]
  simp only [additiveNoiseKernel_gaussianReal_apply]
  have h1 : ∀ i, SigmaFinite ((gaussianReal 0 (b i).toNNReal).withDensity
      fun y ↦ ENNReal.ofReal (exp (gaussianInfo (a i) (b i) (x i) y))) := fun i ↦ by
    rw [← gaussianReal_eq_withDensity_gaussianInfo (ha i) (hb i)]; infer_instance
  rw [show (fun i ↦ gaussianReal (x i) (a i).toNNReal) = fun i ↦
      (gaussianReal 0 (b i).toNNReal).withDensity
        fun y ↦ ENNReal.ofReal (exp (gaussianInfo (a i) (b i) (x i) y)) from
    funext fun i ↦ gaussianReal_eq_withDensity_gaussianInfo (ha i) (hb i) (x i),
    pi_withDensity_eq _ fun i ↦ by unfold gaussianInfo; fun_prop]
  congr 1
  funext y
  rw [exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (exp_pos _).le]

/-- **A strong converse bound** for parallel Gaussian channels: for codewords `c m` with disjoint
decoding sets `D m`, the sum of the probabilities of correct decoding is at most the sum of the
probabilities that the likelihood ratio at the codeword sent is at least `exp γ`, plus `exp γ`. -/
theorem sum_correct_le {b : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {M : ℕ}
    (c : Fin M → Fin n → ℝ) {D : Fin M → Set (Fin n → ℝ)} (hD : ∀ m, MeasurableSet (D m))
    (hdisj : Pairwise (Function.onFun Disjoint D)) (γ : ℝ) :
    ∑ m, additiveNoiseKernel (Measure.pi fun i ↦ gaussianReal 0 (a i).toNNReal) (c m) (D m) ≤
      ∑ m, additiveNoiseKernel (Measure.pi fun i ↦ gaussianReal 0 (a i).toNNReal) (c m)
        {y | γ ≤ ∑ i, gaussianInfo (a i) (b i) (c m i) (y i)} + ENNReal.ofReal (exp γ) := by
  set q := Measure.pi fun i ↦ gaussianReal 0 (b i).toNNReal with hq
  have hm : ∀ x : Fin n → ℝ, Measurable fun y : Fin n → ℝ ↦
      ∑ i, gaussianInfo (a i) (b i) (x i) (y i) := fun x ↦ by unfold gaussianInfo; fun_prop
  have hdens := additiveNoiseKernel_pi_eq_withDensity ha hb
  have h1 : ∀ m, additiveNoiseKernel (Measure.pi fun i ↦ gaussianReal 0 (a i).toNNReal) (c m)
      (D m) ≤ additiveNoiseKernel (Measure.pi fun i ↦ gaussianReal 0 (a i).toNNReal) (c m)
        {y | γ ≤ ∑ i, gaussianInfo (a i) (b i) (c m i) (y i)} +
        ENNReal.ofReal (exp γ) * q (D m) := by
    intro m
    set S := {y : Fin n → ℝ | γ ≤ ∑ i, gaussianInfo (a i) (b i) (c m i) (y i)} with hS
    have hSm : MeasurableSet S := measurableSet_le measurable_const (hm _)
    have h2 : additiveNoiseKernel (Measure.pi fun i ↦ gaussianReal 0 (a i).toNNReal) (c m)
        (D m \ S) ≤ ENNReal.ofReal (exp γ) * q (D m) := by
      rw [hdens, withDensity_apply _ ((hD m).diff hSm)]
      calc _ ≤ ∫⁻ _ in D m \ S, ENNReal.ofReal (exp γ) ∂q := by
            refine setLIntegral_mono' ((hD m).diff hSm) fun y hy ↦ ?_
            exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 (not_le.1 hy.2).le)
        _ = ENNReal.ofReal (exp γ) * q (D m \ S) := setLIntegral_const _ _
        _ ≤ _ := by gcongr; exact Set.sdiff_subset
    calc _ ≤ additiveNoiseKernel (Measure.pi fun i ↦ gaussianReal 0 (a i).toNNReal) (c m)
          (S ∪ D m \ S) := measure_mono fun y hy ↦ by
            by_cases h : y ∈ S
            · exact Or.inl h
            · exact Or.inr ⟨hy, h⟩
      _ ≤ _ := (measure_union_le _ _).trans (by gcongr)
  refine (Finset.sum_le_sum fun m _ ↦ h1 m).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  gcongr
  calc ENNReal.ofReal (exp γ) * ∑ m, q (D m) = ENNReal.ofReal (exp γ) * q (⋃ m, D m) := by
        rw [measure_iUnion hdisj hD, tsum_fintype]
    _ ≤ ENNReal.ofReal (exp γ) * 1 := by gcongr; exact prob_le_one
    _ = _ := mul_one _

end Block

end InformationTheory
