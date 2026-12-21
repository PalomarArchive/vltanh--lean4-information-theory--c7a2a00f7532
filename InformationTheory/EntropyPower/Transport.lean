module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Monotone transport from the Gaussian measure, and the sum of two transports

For a probability density `p` on `ℝ`, with distribution function `F`, and the standard Gaussian
measure `γ`, with distribution function `Φ`, there is an increasing map `T` with `F ∘ T = Φ`. It
carries `γ` to the law `p dx`, and `p (T u) T' u = φ u` for almost every `u`, with `φ` the Gaussian
density. No regularity of `p` is needed: a monotone function is differentiable almost everywhere.

The main result is the inequality in one dimension from which the entropy power inequality follows
by Jensen's inequality and tensorization. For `a + b = 1` and two densities `p`, `q` with transports
`T`, `U`, the variables `u`, `v` are rotated to `w = √a u + √b v`, `z = √a v - √b u`; for fixed `z`
the sum `T u + U v` is an increasing function of `w`, whose derivative `√a T' + √b U'` is at least
a constant times the weighted geometric mean of the two derivatives. This is the argument of
O. Rioul, "Yet another proof of the entropy power inequality" (IEEE Trans. Inform. Theory 63, 2017),
in an integrated form.

## Main statements

* `InformationTheory.exists_gaussianTransport`: the transport map and its inverse.
* `InformationTheory.lintegral_lintegral_add_toGaussian_le`: the inequality for two densities.
* `InformationTheory.lintegral_comp_mul_deriv_le_of_monotone`: `∫ r(Θ(w)) Θ'(w) dw ≤ ∫ r` for a
  monotone `Θ`.
-/

@[expose] public section

open MeasureTheory Real ProbabilityTheory Filter Topology Set

open scoped ENNReal

namespace InformationTheory

/-- The distribution function of a probability measure with density `p` has derivative `p` almost
everywhere. -/
theorem ae_hasDerivAt_cdf_withDensity {p : ℝ → ℝ≥0∞} (hp : Measurable p)
    [IsProbabilityMeasure (volume.withDensity p)] :
    ∀ᵐ x, HasDerivAt (cdf (volume.withDensity p)) (p x).toReal x := by
  have h := (cdf (volume.withDensity p)).ae_hasDerivAt
  rw [measure_cdf] at h
  filter_upwards [h, Measure.rnDeriv_withDensity volume hp] with x hx h'
  rwa [h'] at hx

/-- The distribution function of a probability measure without atoms is continuous. -/
theorem continuous_cdf_of_nullSingletonClass (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : Continuous (cdf μ) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [(cdf μ).mono.continuousAt_iff_leftLim_eq_rightLim, (cdf μ).rightLim_eq]
  have h : μ {x} = 0 := measure_singleton x
  rw [← measure_cdf μ, StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero] at h
  exact le_antisymm ((cdf μ).mono.leftLim_le le_rfl) (by linarith)

theorem strictMono_cdf_gaussianReal : StrictMono (cdf (gaussianReal 0 1)) := by
  intro x y hxy
  have h : gaussianReal 0 1 (Ioc x y) ≠ 0 := by
    intro h0
    have := gaussianReal_absolutelyContinuous' 0 (one_ne_zero (α := NNReal)) h0
    simp at this
    linarith
  rw [← measure_cdf (gaussianReal 0 1), StieltjesFunction.measure_Ioc] at h
  by_contra hc
  exact h (ENNReal.ofReal_eq_zero.2 (by linarith))

theorem cdf_gaussianReal_pos (x : ℝ) : 0 < cdf (gaussianReal 0 1) x :=
  (cdf_nonneg _ (x - 1)).trans_lt (strictMono_cdf_gaussianReal (by linarith))

theorem cdf_gaussianReal_lt_one (x : ℝ) : cdf (gaussianReal 0 1) x < 1 :=
  (strictMono_cdf_gaussianReal (by linarith : x < x + 1)).trans_le (cdf_le_one _ _)

theorem continuous_cdf_gaussianReal : Continuous (cdf (gaussianReal 0 1)) :=
  have := nullSingletonClass_gaussianReal (μ := 0) (one_ne_zero (α := NNReal))
  continuous_cdf_of_nullSingletonClass _

private theorem exists_eq_of_continuous_cdf {F : ℝ → ℝ} (hF : Continuous F)
    (h0 : Tendsto F atBot (𝓝 0)) (h1 : Tendsto F atTop (𝓝 1)) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ t, F t = c := by
  obtain ⟨s, hs⟩ := (h0.eventually (gt_mem_nhds hc0)).exists
  obtain ⟨t, ht⟩ := (h1.eventually (lt_mem_nhds hc1)).exists
  exact mem_range_of_exists_le_of_exists_ge hF ⟨s, hs.le⟩ ⟨t, ht.le⟩

/-- The Gaussian distribution function has a measurable left inverse. -/
theorem exists_measurable_leftInverse_cdf_gaussianReal :
    ∃ ψ : ℝ → ℝ, Measurable ψ ∧ ∀ x, ψ (cdf (gaussianReal 0 1) x) = x := by
  have h : MeasurableEmbedding (cdf (gaussianReal 0 1)) :=
    continuous_cdf_gaussianReal.measurableEmbedding strictMono_cdf_gaussianReal.injective
  obtain ⟨ψ, hψ, h'⟩ := h.exists_measurable_extend measurable_id fun _ ↦ ⟨0⟩
  exact ⟨ψ, hψ, fun x ↦ congrFun h' x⟩

/-- The quantile function of the standard Gaussian measure: a measurable left inverse of its
distribution function. -/
noncomputable def gaussianQuantile : ℝ → ℝ :=
  exists_measurable_leftInverse_cdf_gaussianReal.choose

theorem measurable_gaussianQuantile : Measurable gaussianQuantile :=
  exists_measurable_leftInverse_cdf_gaussianReal.choose_spec.1

theorem gaussianQuantile_cdf (x : ℝ) : gaussianQuantile (cdf (gaussianReal 0 1) x) = x :=
  exists_measurable_leftInverse_cdf_gaussianReal.choose_spec.2 x

/-- The map that carries the density `p` on `ℝ` to the standard Gaussian measure:
`Φ⁻¹(∫_{t ≤ x} p(t) dt)`. -/
noncomputable def toGaussian (p : ℝ → ℝ≥0∞) (x : ℝ) : ℝ :=
  gaussianQuantile (∫⁻ t in Iic x, p t).toReal

/-- The increasing transport `T` from the standard Gaussian measure to a probability density `p`
on `ℝ`: `toGaussian p` is its left inverse, it carries the Gaussian measure to `p dx`, and
`p (T u) T' u` is the Gaussian density at almost every `u`. -/
theorem exists_gaussianTransport {p : ℝ → ℝ≥0∞} (hp : Measurable p) (hp1 : ∫⁻ x, p x = 1) :
    ∃ T : ℝ → ℝ, StrictMono T ∧ (∀ u, toGaussian p (T u) = u) ∧
      (gaussianReal 0 1).map T = volume.withDensity p ∧
      ∀ᵐ u, HasDerivAt T (deriv T u) u ∧ p (T u) ≠ ∞ ∧
        p (T u) * ENNReal.ofReal (deriv T u) = gaussianPDF 0 1 u := by
  have hP : IsProbabilityMeasure (volume.withDensity p) := ⟨by simp [hp1]⟩
  set P := volume.withDensity p with hPdef
  have hFc : Continuous (cdf P) := continuous_cdf_of_nullSingletonClass P
  choose T hT using fun u ↦ exists_eq_of_continuous_cdf hFc (tendsto_cdf_atBot P)
    (tendsto_cdf_atTop P) (cdf_gaussianReal_pos u) (cdf_gaussianReal_lt_one u)
  have hTm : StrictMono T := by
    intro u v huv
    by_contra hc
    have h1 := (cdf P).mono (not_lt.1 hc)
    rw [hT, hT] at h1
    exact absurd (strictMono_cdf_gaussianReal huv) (not_lt.2 h1)
  have hTmeas : Measurable T := hTm.monotone.measurable
  have hmap : (gaussianReal 0 1).map T = P := by
    have : IsProbabilityMeasure ((gaussianReal 0 1).map T) :=
      (Measure.isProbabilityMeasure_map_iff hTmeas.aemeasurable).2 inferInstance
    refine Measure.eq_of_cdf _ _ ?_
    ext t
    rw [cdf_eq_real, map_measureReal_apply hTmeas measurableSet_Iic]
    rcases (cdf_nonneg P t).eq_or_lt with h0 | h0
    · have : T ⁻¹' Iic t = ∅ := by
        ext u
        simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
        by_contra hc
        have h1 := (cdf P).mono (not_lt.1 hc)
        rw [hT] at h1
        have := cdf_gaussianReal_pos u
        linarith
      rw [this, measureReal_empty]; exact h0
    rcases (cdf_le_one P t).eq_or_lt with h1 | h1
    · have : T ⁻¹' Iic t = univ := by
        ext u
        simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
        by_contra hc
        have h2 := (cdf P).mono (not_le.1 hc).le
        rw [hT] at h2
        have := cdf_gaussianReal_lt_one u
        linarith
      rw [this, probReal_univ]; exact h1.symm
    · obtain ⟨w, hw⟩ := exists_eq_of_continuous_cdf continuous_cdf_gaussianReal
        (tendsto_cdf_atBot _) (tendsto_cdf_atTop _) h0 h1
      have hsub : Iio w ⊆ T ⁻¹' Iic t := by
        intro u hu
        simp only [mem_preimage, mem_Iic]
        by_contra hc
        have h2 := (cdf P).mono (not_le.1 hc).le
        rw [hT] at h2
        have h3 := strictMono_cdf_gaussianReal hu
        rw [hw] at h3
        exact absurd h3 (not_lt.2 h2)
      have hsub' : T ⁻¹' Iic t ⊆ Iic w := by
        intro u hu
        have h2 := (cdf P).mono hu
        rw [hT] at h2
        exact strictMono_cdf_gaussianReal.le_iff_le.1 (by rw [hw]; exact h2)
      have h2 : (gaussianReal 0 1).real (Iic w) = cdf P t := by rw [← cdf_eq_real]; exact hw
      have := nullSingletonClass_gaussianReal (μ := 0) (one_ne_zero (α := NNReal))
      refine le_antisymm (h2 ▸ measureReal_mono hsub') ?_
      rw [← h2, ← measureReal_congr Iio_ae_eq_Iic]
      exact measureReal_mono hsub
  refine ⟨T, hTm, ?_, hmap, ?_⟩
  · intro u
    have h := gaussianQuantile_cdf u
    rw [← hT u, cdf_eq_real, hPdef, Measure.real,
      withDensity_apply _ measurableSet_Iic] at h
    exact h
  · have h1 : ∀ᵐ u, HasDerivAt (cdf P) (p (T u)).toReal (T u) ∧ p (T u) ≠ ∞ := by
      have h2 : ∀ᵐ x ∂P, HasDerivAt (cdf P) (p x).toReal x ∧ p x ≠ ∞ := by
        refine (withDensity_absolutelyContinuous volume p).ae_le ?_
        filter_upwards [ae_hasDerivAt_cdf_withDensity hp, ae_lt_top hp (by simp [hp1])] with x hx h'
        exact ⟨hx, h'.ne⟩
      have h3 : ∀ᵐ u ∂gaussianReal 0 1,
          HasDerivAt (cdf P) (p (T u)).toReal (T u) ∧ p (T u) ≠ ∞ := by
        refine ae_of_ae_map hTmeas.aemeasurable (p := fun x ↦ HasDerivAt (cdf P) (p x).toReal x ∧
          p x ≠ ∞) ?_
        rw [hmap]
        exact h2
      exact (gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le h3
    have h3 : ∀ᵐ u, HasDerivAt (cdf (gaussianReal 0 1)) (gaussianPDF 0 1 u).toReal u := by
      have hγ : gaussianReal 0 1 = volume.withDensity (gaussianPDF 0 1) :=
        gaussianReal_of_var_ne_zero _ one_ne_zero
      have : IsProbabilityMeasure (volume.withDensity (gaussianPDF 0 1)) := hγ ▸ inferInstance
      have := ae_hasDerivAt_cdf_withDensity (measurable_gaussianPDF 0 1)
      rwa [← hγ] at this
    filter_upwards [h1, h3, hTm.monotone.ae_differentiableAt] with u ⟨hu, hut⟩ hu' hd
    refine ⟨hd.hasDerivAt, hut, ?_⟩
    have h4 : HasDerivAt (cdf (gaussianReal 0 1)) ((p (T u)).toReal * deriv T u) u := by
      have := hu.comp u hd.hasDerivAt
      have he : (cdf P ∘ T) = cdf (gaussianReal 0 1) := funext hT
      rwa [he] at this
    have h5 := h4.unique hu'
    rw [← ENNReal.ofReal_toReal hut, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, h5,
      ENNReal.ofReal_toReal (by simp [gaussianPDF])]

/-- The change of variables by a monotone function `Θ` of the line, with no other regularity:
`∫ r(Θ(w)) Θ'(w) dw ≤ ∫ r`. -/
theorem lintegral_comp_mul_deriv_le_of_monotone {Θ Θ' : ℝ → ℝ} (hΘ : Monotone Θ)
    (h : ∀ᵐ w, HasDerivAt Θ (Θ' w) w) (r : ℝ → ℝ≥0∞) :
    ∫⁻ w, ENNReal.ofReal (Θ' w) * r (Θ w) ≤ ∫⁻ x, r x := by
  obtain ⟨s, hs, hsm, hs0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have h1 : ∀ w ∈ sᶜ, HasDerivAt Θ (Θ' w) w := fun w hw ↦ by
    by_contra hc; exact hw (hs hc)
  calc ∫⁻ w, ENNReal.ofReal (Θ' w) * r (Θ w)
      = ∫⁻ w in sᶜ, ENNReal.ofReal (Θ' w) * r (Θ w) := by
        have h2 : ∀ᵐ w, w ∈ sᶜ := compl_mem_ae_iff.2 hs0
        rw [Measure.restrict_eq_self_of_ae_mem h2]
    _ = ∫⁻ x in Θ '' sᶜ, r x :=
        (lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn hsm.compl
          (fun w hw ↦ (h1 w hw).hasDerivWithinAt) (hΘ.monotoneOn _) r).symm
    _ ≤ ∫⁻ x, r x := setLIntegral_le_lintegral _ _

/-- Partial integrals of a measurable family of densities on the line, carried to the Gaussian
measure, are measurable jointly in the point and in the parameter. -/
theorem measurable_toGaussian {θ : Type*} [MeasurableSpace θ] {p : ℝ × θ → ℝ≥0∞}
    (hp : Measurable p) : Measurable fun z : ℝ × θ ↦ toGaussian (fun t ↦ p (t, z.2)) z.1 := by
  refine measurable_gaussianQuantile.comp (Measurable.ennreal_toReal ?_)
  have h : ∀ z : ℝ × θ, ∫⁻ t in Iic z.1, p (t, z.2) =
      ∫⁻ t, {w : (ℝ × θ) × ℝ | w.2 ≤ w.1.1}.indicator (fun w ↦ p (w.2, w.1.2)) (z, t) := by
    intro z
    rw [← lintegral_indicator measurableSet_Iic]
    rfl
  simp_rw [h]
  refine Measurable.lintegral_prod_right' (Measurable.indicator (by fun_prop) ?_)
  exact measurableSet_le (by fun_prop) (by fun_prop)

/-- The rotation `(w, z) ↦ (√a w - √b z, √b w + √a z)` of the plane, for `a + b = 1`, preserves
Lebesgue measure. -/
theorem measurePreserving_rotation {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    MeasurePreserving (fun x : ℝ × ℝ ↦ (√a * x.1 - √b * x.2, √b * x.1 + √a * x.2)) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![√a, -√b; √b, √a]
  let L := Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) M
  have hL : (L : ℝ × ℝ → ℝ × ℝ) =
      fun x : ℝ × ℝ ↦ (√a * x.1 - √b * x.2, √b * x.1 + √a * x.2) := by
    funext x
    simp only [L, M, Matrix.toLin_finTwoProd_apply]
    ring_nf
  have hdet : LinearMap.det L = 1 := by
    rw [LinearMap.det_toLin, Matrix.det_fin_two_of]
    nlinarith [mul_self_sqrt ha, mul_self_sqrt hb]
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure _ _
  rw [← hL]
  refine ⟨L.continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ (by rw [hdet]; exact one_ne_zero), hdet]
  simp

/-- The exponent `((√a u + √b v)² - a u² - b v²) / 2` of the inequality for two transports. -/
noncomputable def transportExponent (a b u v : ℝ) : ℝ :=
  ((√a * u + √b * v) ^ 2 - a * u ^ 2 - b * v ^ 2) / 2

private theorem exp_transportExponent_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (u v : ℝ) :
    exp (transportExponent a b u v) * (gaussianPDFReal 0 1 u ^ b * gaussianPDFReal 0 1 v ^ a) =
      gaussianPDFReal 0 1 (√a * v - √b * u) := by
  have hc : 0 < (√(2 * π * ((1 : NNReal) : ℝ)))⁻¹ := by positivity
  simp only [gaussianPDFReal]
  set c := (√(2 * π * ((1 : NNReal) : ℝ)))⁻¹
  rw [mul_rpow hc.le (exp_pos _).le, mul_rpow hc.le (exp_pos _).le, ← exp_mul, ← exp_mul]
  have h1 : c ^ b * c ^ a = c := by rw [← rpow_add hc, add_comm, hab, rpow_one]
  calc _ = (c ^ b * c ^ a) * (exp (transportExponent a b u v) *
        exp (-(u - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ)) * b) *
        exp (-(v - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ)) * a)) := by ring
    _ = _ := by
      rw [h1, ← exp_add, ← exp_add]
      congr 2
      have h2 := mul_self_sqrt ha
      have h3 := mul_self_sqrt hb
      obtain rfl : b = 1 - a := by linarith
      simp only [transportExponent, NNReal.coe_one]
      linear_combination (u ^ 2 / 2 + v ^ 2 / 2) * h2 + (u ^ 2 / 2 + v ^ 2 / 2) * h3

private theorem rpow_eq_rpow_neg_mul {x : ℝ≥0∞} (hx : x ≠ ∞) {a b : ℝ} (hb : 0 < b)
    (hab : a + b = 1) : x ^ b = x ^ (-a) * x := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp [ENNReal.zero_rpow_of_pos hb]
  · conv_rhs => rw [← ENNReal.rpow_one x, ← ENNReal.rpow_mul, ← ENNReal.rpow_add _ _ h0 hx]
    congr 1; linarith

private theorem rpow_mul_rpow_le {a b s t : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hs : 0 ≤ s) (ht : 0 ≤ t) : s ^ a * t ^ b ≤ √a ^ a * √b ^ b * (√a * s + √b * t) := by
  have ha' := sqrt_pos.2 ha
  have hb' := sqrt_pos.2 hb
  have h := geom_mean_le_arith_mean2_weighted ha.le hb.le (div_nonneg hs ha'.le)
    (div_nonneg ht hb'.le) hab
  rw [div_rpow hs ha'.le, div_rpow ht hb'.le] at h
  have h1 : a * (s / √a) + b * (t / √b) = √a * s + √b * t := by
    have h2 := mul_self_sqrt ha.le
    have h3 := mul_self_sqrt hb.le
    field_simp
    linear_combination (- s * √b) * h2 - t * √a * h3
  rw [h1] at h
  have h4 : 0 < √a ^ a := rpow_pos_of_pos ha' _
  have h5 : 0 < √b ^ b := rpow_pos_of_pos hb' _
  calc s ^ a * t ^ b = √a ^ a * √b ^ b * (s ^ a / √a ^ a * (t ^ b / √b ^ b)) := by field_simp
    _ ≤ _ := by gcongr

/-- The constant `a^{a/2} b^{b/2}` of the inequality for two transports. -/
noncomputable def transportConst (a b : ℝ) : ℝ := √a ^ a * √b ^ b

theorem measurable_toGaussian_left {p : ℝ → ℝ≥0∞} (hp : Measurable p) :
    Measurable (toGaussian p) :=
  (measurable_toGaussian (θ := Unit) (p := fun z ↦ p z.1) (hp.comp measurable_fst)).comp
    (measurable_id.prodMk (measurable_const (a := ())))

/-- `toGaussian p` carries the law `p dx` to the standard Gaussian measure. -/
theorem map_toGaussian {p : ℝ → ℝ≥0∞} (hp : Measurable p) (hp1 : ∫⁻ x, p x = 1) :
    (volume.withDensity p).map (toGaussian p) = gaussianReal 0 1 := by
  obtain ⟨T, hTm, hTi, hTmap, -⟩ := exists_gaussianTransport hp hp1
  rw [← hTmap, Measure.map_map (measurable_toGaussian_left hp) hTm.monotone.measurable]
  have : toGaussian p ∘ T = id := funext hTi
  rw [this, Measure.map_id]

/-- The change to Gaussian variables in a double integral against two densities. -/
private theorem lintegral_lintegral_map_transport {p q : ℝ → ℝ≥0∞} (hp : Measurable p)
    (hq : Measurable q) {T U : ℝ → ℝ} (hTmeas : Measurable T) (hUmeas : Measurable U)
    (hTmap : (gaussianReal 0 1).map T = volume.withDensity p)
    (hUmap : (gaussianReal 0 1).map U = volume.withDensity q) {G : ℝ → ℝ → ℝ≥0∞}
    (hG : Measurable fun z : ℝ × ℝ ↦ G z.1 z.2) :
    ∫⁻ x, p x * ∫⁻ y, q y * G x y =
      ∫⁻ u, ∫⁻ v, gaussianPDF 0 1 u * (gaussianPDF 0 1 v * G (T u) (U v)) := by
  have hGx : ∀ x, Measurable (G x) := fun x ↦ hG.comp measurable_prodMk_left
  have hγ : gaussianReal 0 1 = volume.withDensity (gaussianPDF 0 1) :=
    gaussianReal_of_var_ne_zero _ one_ne_zero
  have hφ := measurable_gaussianPDF 0 1
  calc _ = ∫⁻ x, ∫⁻ y, G x y ∂(volume.withDensity q) ∂(volume.withDensity p) := by
          rw [lintegral_withDensity_eq_lintegral_mul _ hp
            (Measurable.lintegral_prod_right' (f := fun z : ℝ × ℝ ↦ G z.1 z.2) hG)]
          refine lintegral_congr fun x ↦ ?_
          rw [Pi.mul_apply, lintegral_withDensity_eq_lintegral_mul _ hq (hGx x)]
          rfl
    _ = ∫⁻ u, ∫⁻ v, G (T u) (U v) ∂(gaussianReal 0 1) ∂(gaussianReal 0 1) := by
          rw [← hTmap, ← hUmap, lintegral_map
            (Measurable.lintegral_prod_right' (f := fun z : ℝ × ℝ ↦ G z.1 z.2) hG) hTmeas]
          refine lintegral_congr fun u ↦ ?_
          rw [lintegral_map (hGx _) hUmeas]
    _ = _ := by
          have h1 : Measurable fun z : ℝ × ℝ ↦ G (T z.1) (U z.2) :=
            hG.comp ((hTmeas.comp measurable_fst).prodMk (hUmeas.comp measurable_snd))
          rw [hγ, lintegral_withDensity_eq_lintegral_mul _ hφ
            (Measurable.lintegral_prod_right' (f := fun z : ℝ × ℝ ↦ G (T z.1) (U z.2)) h1)]
          refine lintegral_congr fun u ↦ ?_
          have h2 : Measurable fun v ↦ G (T u) (U v) := (hGx _).comp hUmeas
          have h3 : Measurable fun v ↦ gaussianPDF 0 1 v * G (T u) (U v) := hφ.mul h2
          rw [lintegral_const_mul _ h3, Pi.mul_apply]
          exact congrArg _ (lintegral_withDensity_eq_lintegral_mul _ hφ h2)

/-- The integrand of the inequality for two densities, relative to the two densities. -/
private noncomputable def transportIntegrand (a b : ℝ) (p q r : ℝ → ℝ≥0∞) (x y : ℝ) : ℝ≥0∞ :=
  r (x + y) * ENNReal.ofReal (exp (transportExponent a b (toGaussian p x) (toGaussian q y))) *
    (p x ^ (-a) * q y ^ (-b))

theorem measurable_transportExponent (a b : ℝ) :
    Measurable fun z : ℝ × ℝ ↦ transportExponent a b z.1 z.2 := by
  unfold transportExponent; fun_prop

private theorem measurable_transportIntegrand (a b : ℝ) {p q r : ℝ → ℝ≥0∞} (hp : Measurable p)
    (hq : Measurable q) (hr : Measurable r) :
    Measurable fun z : ℝ × ℝ ↦ transportIntegrand a b p q r z.1 z.2 := by
  have h1 : Measurable fun z : ℝ × ℝ ↦
      transportExponent a b (toGaussian p z.1) (toGaussian q z.2) :=
    Measurable.comp (g := fun z : ℝ × ℝ ↦ transportExponent a b z.1 z.2)
      (f := fun z : ℝ × ℝ ↦ (toGaussian p z.1, toGaussian q z.2))
      (measurable_transportExponent a b) (((measurable_toGaussian_left hp).comp
        measurable_fst).prodMk ((measurable_toGaussian_left hq).comp measurable_snd))
  have h2 : Measurable fun z : ℝ × ℝ ↦ r (z.1 + z.2) := hr.comp (by fun_prop)
  have h3 : Measurable fun z : ℝ × ℝ ↦ p z.1 ^ (-a) := (hp.comp measurable_fst).pow_const _
  have h4 : Measurable fun z : ℝ × ℝ ↦ q z.2 ^ (-b) := (hq.comp measurable_snd).pow_const _
  exact (h2.mul (measurable_exp.comp h1).ennreal_ofReal).mul (h3.mul h4)

/-- **The inequality for two densities on the line** (Rioul 2017, in an integrated form). For
`a + b = 1`, `a, b > 0`, probability densities `p`, `q` on `ℝ` and `r ≥ 0`,
`∬ r(x + y) e(x, y) p(x)^b q(y)^a dx dy ≤ a^{a/2} b^{b/2} ∫ r`, where `e` is the exponential of
`transportExponent a b` at the Gaussian variables of `x` and `y`. -/
theorem lintegral_lintegral_add_toGaussian_le {p q : ℝ → ℝ≥0∞} (hp : Measurable p)
    (hq : Measurable q) (hp1 : ∫⁻ x, p x = 1) (hq1 : ∫⁻ x, q x = 1) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hab : a + b = 1) {r : ℝ → ℝ≥0∞} (hr : Measurable r) :
    ∫⁻ x, ∫⁻ y, r (x + y) *
        ENNReal.ofReal (exp (transportExponent a b (toGaussian p x) (toGaussian q y))) *
          (p x ^ b * q y ^ a) ≤ ENNReal.ofReal (transportConst a b) * ∫⁻ x, r x := by
  obtain ⟨T, hTm, hTi, hTmap, hT⟩ := exists_gaussianTransport hp hp1
  obtain ⟨U, hUm, hUi, hUmap, hU⟩ := exists_gaussianTransport hq hq1
  have hTmeas : Measurable T := hTm.monotone.measurable
  have hUmeas : Measurable U := hUm.monotone.measurable
  let G : ℝ → ℝ → ℝ≥0∞ := transportIntegrand a b p q r
  have hG : Measurable fun z : ℝ × ℝ ↦ G z.1 z.2 := measurable_transportIntegrand a b hp hq hr
  have hφ := measurable_gaussianPDF 0 1
  -- the change of variables to the Gaussian variables
  have step1 : ∫⁻ x, ∫⁻ y, r (x + y) *
        ENNReal.ofReal (exp (transportExponent a b (toGaussian p x) (toGaussian q y))) *
          (p x ^ b * q y ^ a) =
      ∫⁻ u, ∫⁻ v, gaussianPDF 0 1 u * (gaussianPDF 0 1 v * G (T u) (U v)) := by
    rw [← lintegral_lintegral_map_transport hp hq hTmeas hUmeas hTmap hUmap hG]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_lt_top hp (by simp [hp1])] with x hx
    have h1 : Measurable fun y ↦ G x y := hG.comp measurable_prodMk_left
    have h2 : Measurable fun y ↦ q y * G x y := hq.mul h1
    rw [← lintegral_const_mul _ h2]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_lt_top hq (by simp [hq1])] with y hy
    rw [rpow_eq_rpow_neg_mul hx.ne hb hab, rpow_eq_rpow_neg_mul hy.ne ha (by linarith : b + a = 1)]
    simp only [G, transportIntegrand]
    ring
  let K : ℝ × ℝ → ℝ≥0∞ := fun z ↦ gaussianPDF 0 1 (√a * z.2 - √b * z.1) *
    (ENNReal.ofReal (√a * deriv T z.1 + √b * deriv U z.2) * r (T z.1 + U z.2))
  have hK : Measurable K := by
    have := measurable_deriv T
    have := measurable_deriv U
    refine (hφ.comp (by fun_prop)).mul (Measurable.mul ?_ (hr.comp (by fun_prop)))
    exact ENNReal.measurable_ofReal.comp (by fun_prop)
  -- the pointwise inequality between the geometric and the arithmetic mean
  have step2 : ∀ᵐ u, ∀ᵐ v, gaussianPDF 0 1 u * (gaussianPDF 0 1 v * G (T u) (U v)) ≤
      ENNReal.ofReal (transportConst a b) * K (u, v) := by
    filter_upwards [hT] with u ⟨_, hu1, hu2⟩
    filter_upwards [hU] with v ⟨_, hv1, hv2⟩
    have key : ∀ {x y : ℝ≥0∞} {s c d : ℝ}, x ≠ ∞ → 0 < c → 0 < d → c + d = 1 →
        x * ENNReal.ofReal s = y → y ≠ 0 → y ≠ ∞ →
        y * x ^ (-c) = ENNReal.ofReal s ^ c * y ^ d := by
      intro x y s c d hx hc hd hcd h h0 h1
      have hx0 : x ≠ 0 := by rintro rfl; simp at h; exact h0 h.symm
      have h2 : y = y ^ c * y ^ d := by
        rw [← ENNReal.rpow_add _ _ h0 h1, hcd, ENNReal.rpow_one]
      have h3 : y ^ c = x ^ c * ENNReal.ofReal s ^ c := by
        rw [← h, ENNReal.mul_rpow_of_nonneg _ _ hc.le]
      have h4 : x ^ c * x ^ (-c) = 1 := by
        rw [← ENNReal.rpow_add _ _ hx0 hx, add_neg_cancel, ENNReal.rpow_zero]
      calc y * x ^ (-c) = (y ^ c * y ^ d) * x ^ (-c) := by rw [← h2]
        _ = (x ^ c * x ^ (-c)) * (ENNReal.ofReal s ^ c * y ^ d) := by rw [h3]; ring
        _ = _ := by rw [h4, one_mul]
    have hpos : ∀ w, gaussianPDF 0 1 w ≠ 0 := fun w ↦ (gaussianPDF_pos 0 one_ne_zero w).ne'
    have htop : ∀ w, gaussianPDF 0 1 w ≠ ∞ := fun w ↦ by simp [gaussianPDF]
    have e1 := key hu1 ha hb hab hu2 (hpos u) (htop u)
    have e2 := key hv1 hb ha (by linarith) hv2 (hpos v) (htop v)
    have hTd : 0 ≤ deriv T u := hTm.monotone.deriv_nonneg
    have hUd : 0 ≤ deriv U v := hUm.monotone.deriv_nonneg
    have hg : ∀ w, 0 < gaussianPDFReal 0 1 w := fun w ↦ gaussianPDFReal_pos _ _ _ one_ne_zero
    have e3 : ENNReal.ofReal (exp (transportExponent a b u v)) *
        (gaussianPDF 0 1 u ^ b * gaussianPDF 0 1 v ^ a) =
        gaussianPDF 0 1 (√a * v - √b * u) := by
      simp only [gaussianPDF]
      rw [ENNReal.ofReal_rpow_of_pos (hg u), ENNReal.ofReal_rpow_of_pos (hg v),
        ← ENNReal.ofReal_mul (rpow_nonneg (hg u).le _), ← ENNReal.ofReal_mul (exp_pos _).le,
        exp_transportExponent_mul ha.le hb.le hab]
    have e4 : ENNReal.ofReal (deriv T u) ^ a * ENNReal.ofReal (deriv U v) ^ b ≤
        ENNReal.ofReal (transportConst a b) *
          ENNReal.ofReal (√a * deriv T u + √b * deriv U v) := by
      rw [ENNReal.ofReal_rpow_of_nonneg hTd ha.le, ENNReal.ofReal_rpow_of_nonneg hUd hb.le,
        ← ENNReal.ofReal_mul (rpow_nonneg hTd _), ← ENNReal.ofReal_mul (by
          unfold transportConst; positivity)]
      exact ENNReal.ofReal_le_ofReal (rpow_mul_rpow_le ha hb hab hTd hUd)
    calc gaussianPDF 0 1 u * (gaussianPDF 0 1 v * G (T u) (U v))
        = r (T u + U v) * ENNReal.ofReal (exp (transportExponent a b u v)) *
          ((gaussianPDF 0 1 u * p (T u) ^ (-a)) * (gaussianPDF 0 1 v * q (U v) ^ (-b))) := by
          simp only [G, transportIntegrand, hTi, hUi]; ring
      _ = r (T u + U v) * (ENNReal.ofReal (exp (transportExponent a b u v)) *
          (gaussianPDF 0 1 u ^ b * gaussianPDF 0 1 v ^ a)) *
          (ENNReal.ofReal (deriv T u) ^ a * ENNReal.ofReal (deriv U v) ^ b) := by
          rw [e1, e2]; ring
      _ ≤ r (T u + U v) * gaussianPDF 0 1 (√a * v - √b * u) *
          (ENNReal.ofReal (transportConst a b) *
          ENNReal.ofReal (√a * deriv T u + √b * deriv U v)) := by rw [e3]; gcongr
      _ = _ := by simp only [K]; ring
  -- the rotation
  have step3 : ∫⁻ u, ∫⁻ v, K (u, v) ≤ ∫⁻ x, r x := by
    have hR := measurePreserving_rotation ha.le hb.le hab
    have ha' := sqrt_pos.2 ha
    have hb' := sqrt_pos.2 hb
    have hd : ∀ᵐ x : ℝ × ℝ, HasDerivAt T (deriv T x.1) x.1 ∧ HasDerivAt U (deriv U x.2) x.2 := by
      have h1 : ∀ᵐ x : ℝ × ℝ, HasDerivAt T (deriv T x.1) x.1 :=
        Measure.quasiMeasurePreserving_fst.ae (hT.mono fun u hu ↦ hu.1)
      have h2 : ∀ᵐ x : ℝ × ℝ, HasDerivAt U (deriv U x.2) x.2 :=
        Measure.quasiMeasurePreserving_snd.ae (hU.mono fun u hu ↦ hu.1)
      exact h1.and h2
    have hd' := hR.quasiMeasurePreserving.ae hd
    have hd'' : ∀ᵐ z : ℝ, ∀ᵐ w : ℝ, HasDerivAt T (deriv T (√a * w - √b * z)) (√a * w - √b * z) ∧
        HasDerivAt U (deriv U (√b * w + √a * z)) (√b * w + √a * z) := by
      have h1 : ∀ᵐ x : ℝ × ℝ, HasDerivAt T (deriv T (√a * x.2 - √b * x.1)) (√a * x.2 - √b * x.1) ∧
          HasDerivAt U (deriv U (√b * x.2 + √a * x.1)) (√b * x.2 + √a * x.1) :=
        Measure.measurePreserving_swap.quasiMeasurePreserving.ae hd'
      exact Measure.ae_ae_of_ae_prod h1
    rw [← lintegral_prod _ hK.aemeasurable, ← Measure.volume_eq_prod,
      ← hR.lintegral_comp hK, Measure.volume_eq_prod,
      lintegral_prod_symm (fun x : ℝ × ℝ ↦ K (√a * x.1 - √b * x.2, √b * x.1 + √a * x.2))
        (hK.comp hR.measurable).aemeasurable]
    calc _ ≤ ∫⁻ z, gaussianPDF 0 1 z * ∫⁻ x, r x := by
          refine lintegral_mono_ae ?_
          filter_upwards [hd''] with z hz
          have h1 : ∀ w, √a * (√b * w + √a * z) - √b * (√a * w - √b * z) = z := fun w ↦ by
            linear_combination z * mul_self_sqrt ha.le + z * mul_self_sqrt hb.le + z * hab
          simp only [K, h1]
          rw [lintegral_const_mul' _ _ (by simp [gaussianPDF])]
          refine mul_le_mul' le_rfl ?_
          refine lintegral_comp_mul_deriv_le_of_monotone
            (Θ := fun w ↦ T (√a * w - √b * z) + U (√b * w + √a * z))
            (Θ' := fun w ↦ √a * deriv T (√a * w - √b * z) + √b * deriv U (√b * w + √a * z))
            ?_ ?_ r
          · intro w w' hw
            have h2 := hTm.monotone (by gcongr : √a * w - √b * z ≤ √a * w' - √b * z)
            have h3 := hUm.monotone (by gcongr : √b * w + √a * z ≤ √b * w' + √a * z)
            exact add_le_add h2 h3
          · filter_upwards [hz] with w ⟨h2, h3⟩
            have h4 : HasDerivAt (fun w ↦ √a * w - √b * z) √a w := by
              simpa using ((hasDerivAt_id w).const_mul √a).sub_const (√b * z)
            have h5 : HasDerivAt (fun w ↦ √b * w + √a * z) √b w := by
              simpa using ((hasDerivAt_id w).const_mul √b).add_const (√a * z)
            have h6 := (h2.comp w h4).add (h3.comp w h5)
            exact h6.congr_deriv (by ring)
      _ = ∫⁻ x, r x := by
          rw [lintegral_mul_const _ hφ, lintegral_gaussianPDF_eq_one 0 one_ne_zero, one_mul]
  calc _ = _ := step1
    _ ≤ ∫⁻ u, ∫⁻ v, ENNReal.ofReal (transportConst a b) * K (u, v) :=
        lintegral_mono_ae (step2.mono fun u hu ↦ lintegral_mono_ae hu)
    _ = ENNReal.ofReal (transportConst a b) * ∫⁻ u, ∫⁻ v, K (u, v) := by
        rw [← lintegral_const_mul _ (Measurable.lintegral_prod_right' hK)]
        exact lintegral_congr fun u ↦ lintegral_const_mul _ (hK.comp measurable_prodMk_left)
    _ ≤ _ := by gcongr

end InformationTheory
