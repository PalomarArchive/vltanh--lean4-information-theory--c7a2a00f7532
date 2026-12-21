module

public import InformationTheory.ContinuousChannel.PeakPowerPulse
public import InformationTheory.ContinuousChannel.PeakPowerUpper
public import InformationTheory.Ensembles.Filter
public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import Mathlib.Probability.Independence.InfinitePi

/-! # A lower bound for the capacity under a peak power limitation

In white Gaussian noise of power `N`, the capacity per unit of time under the peak power `S` is at
least `W log ((2 / πe³) (S / N))` (`le_capacityPerTimeLiminf_peakConstraint`).

The signals are made of independent samples uniform on `[-a, a]`, of entropy `log 2a` per sample,
passed through the filter of triangular characteristic. The output is peak limited to `a`. By the
theorem on the entropy of a filtered sequence, the entropy per sample of the output is
`log 2a + ∫_{-1/2}^{1/2} log (1 - 2|ν|) dν = log 2a - 1` (`hasDiffEntropyRate_filterSeq_triangle`),
and the entropy of the received signal is at least that of the output. The rate per sample is then
at least `log 2a - 1 - (1/2) log 2πeN`.

The signals have finitely many samples: only `m = n - 2G` input samples are not `0`, and the
amplitude is `a = √(θ S)` with `θ < 1`, which tends to `1` at the end. The output samples of the
infinite sequence on a block of `m` samples are those of the finite one plus the contribution of
the input samples outside the block, whose energy is at most `4a²`; removing it changes the entropy
of the received signal by at most `2a² / N`, whatever `m`
(`integral_neg_log_mixtureDensity_add_le`).

## Main statements

* `InformationTheory.uniformDensity`, `InformationTheory.hasDiffEntropyRate_filterSeq_triangle`,
  `InformationTheory.exists_hasDiffEntropyRate_filterSeq_triangle`
* `InformationTheory.det_trianglePulse_ne_zero`
* `InformationTheory.integral_neg_log_mixtureDensity_add_le`
* `InformationTheory.le_capacityPerTimeLiminf_peakConstraint`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal

namespace InformationTheory

section Uniform

/-- The density `1 / 2a` of the uniform distribution on `[-a, a]`. -/
noncomputable def uniformDensity (a : ℝ) : ℝ → ℝ :=
  (Set.Icc (-a) a).indicator fun _ ↦ 1 / (2 * a)

variable {a : ℝ}

theorem uniformDensity_nonneg (ha : 0 < a) (x : ℝ) : 0 ≤ uniformDensity a x :=
  Set.indicator_nonneg (fun _ _ ↦ by positivity) x

theorem uniformDensity_le (ha : 0 < a) (x : ℝ) : uniformDensity a x ≤ 1 / (2 * a) :=
  Set.indicator_le_self' (fun _ _ ↦ by positivity) x

theorem measurable_uniformDensity (a : ℝ) : Measurable (uniformDensity a) :=
  measurable_const.indicator measurableSet_Icc

theorem isProbDensity_uniformDensity (ha : 0 < a) : IsProbDensity (uniformDensity a) := by
  refine ⟨uniformDensity_nonneg ha, (integrable_indicator_iff measurableSet_Icc).2
    (integrableOn_const (by simp)), ?_⟩
  rw [uniformDensity, integral_indicator measurableSet_Icc]
  simp only [integral_const, smul_eq_mul, measureReal_restrict_apply_univ, volume_real_Icc]
  rw [max_eq_left (by linarith)]
  field_simp; ring

/-- The entropy of the uniform distribution on `[-a, a]` is `log 2a`. -/
theorem diffEntropy_uniformDensity (ha : 0 < a) :
    Integrable (fun x ↦ negMulLog (uniformDensity a x)) ∧
      diffEntropy (uniformDensity a) = log (2 * a) := by
  have h : (fun x ↦ negMulLog (uniformDensity a x)) =
      (Set.Icc (-a) a).indicator fun _ ↦ negMulLog (1 / (2 * a)) := by
    funext x
    by_cases hx : x ∈ Set.Icc (-a) a
    · simp only [uniformDensity, Set.indicator_of_mem hx]
    · simp only [uniformDensity, Set.indicator_of_notMem hx, negMulLog_zero]
  refine ⟨?_, ?_⟩
  · rw [h]; exact (integrable_indicator_iff measurableSet_Icc).2 (by simp)
  · rw [diffEntropy, h, integral_indicator measurableSet_Icc]
    simp only [integral_const, smul_eq_mul, measureReal_restrict_apply_univ, volume_real_Icc]
    rw [max_eq_left (by linarith), negMulLog, one_div, log_inv]
    field_simp; ring

private theorem integrable_negMulLog_prod_uniformDensity (ha : 0 < a) (n : ℕ) :
    Integrable fun x : Fin n → ℝ ↦ negMulLog (∏ i, uniformDensity a (x i)) := by
  have hd := isProbDensity_uniformDensity ha
  have hi : Integrable fun x : Fin n → ℝ ↦ ∏ i, uniformDensity a (x i) :=
    Integrable.fintype_prod fun _ ↦ hd.2.1
  refine (hi.mul_const (-log ((1 / (2 * a)) ^ n))).congr (ae_of_all _ fun x ↦ ?_)
  simp only [negMulLog, neg_mul, mul_neg]
  by_cases h : ∀ i, x i ∈ Set.Icc (-a) a
  · have : ∏ i, uniformDensity a (x i) = (1 / (2 * a)) ^ n := by
      rw [Finset.prod_congr rfl fun i _ ↦ show uniformDensity a (x i) = 1 / (2 * a) by
        rw [uniformDensity, Set.indicator_of_mem (h i)]]
      simp
    rw [this]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have : ∏ i, uniformDensity a (x i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by
      rw [uniformDensity, Set.indicator_of_notMem hi])
    rw [this]; simp

/-- The uniform distribution on `[-a, a]`. -/
private noncomputable def uniformLaw (a : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (uniformDensity a x)

private theorem isProbabilityMeasure_uniformLaw (ha : 0 < a) :
    IsProbabilityMeasure (uniformLaw a) :=
  (isProbDensity_uniformDensity ha).isProbabilityMeasure_withDensity

private theorem ae_uniformLaw (a : ℝ) : ∀ᵐ x ∂(uniformLaw a), x ∈ Set.Icc (-a) a := by
  have h := ae_withDensity_ofReal_pos (μ := volume) (measurable_uniformDensity a).aemeasurable
  filter_upwards [h] with x hx
  by_contra hc
  rw [uniformDensity, Set.indicator_of_notMem hc] at hx
  exact lt_irrefl _ hx

end Uniform

section Rate

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W a : ℝ}

/-- Independent samples with a common law form a stationary sequence. -/
theorem isStationarySequence_of_iIndepFun {X : ℤ → Ω → ℝ} {ν : Measure ℝ}
    (hX : ∀ k, Measurable (X k)) (hind : iIndepFun X P) (hlaw : ∀ k, P.map (X k) = ν) :
    IsStationarySequence X P := by
  have hm : Measurable fun ω k ↦ X k ω := Measurable.of_eval hX
  have h1 := (iIndepFun_iff_map_fun_eq_infinitePi_map hX).1 hind
  have h2 : iIndepFun (fun (k : ℤ) ω ↦ X (k + 1) ω) P :=
    hind.precomp (g := fun i : ℤ ↦ i + 1) (add_left_injective 1)
  have h3 := (iIndepFun_iff_map_fun_eq_infinitePi_map fun k ↦ hX (k + 1)).1 h2
  refine ⟨measurable_sampleShift, ?_⟩
  rw [sampleLaw, Measure.map_map measurable_sampleShift hm, h1]
  change P.map (fun ω k ↦ X (k + 1) ω) = _
  rw [h3]
  simp_rw [hlaw]

/-- The coefficients of the triangular filter are the samples of its pulse. -/
theorem filterCoeff_triangleGain (hW : 0 < W) (j : ℤ) :
    filterCoeff W (fun f ↦ (triangleGain W f : ℂ)) j = (trianglePulse j : ℂ) := by
  have h := bandLimitedOfSpectrum_triangle hW (j / (2 * W))
  have e : filterCoeff W (fun f ↦ (triangleGain W f : ℂ)) j =
      bandLimitedOfSpectrum W (fun f ↦ (triangleGain W f / (2 * W) : ℂ)) (j / (2 * W) : ℝ) := by
    rw [filterCoeff, bandLimitedOfSpectrum, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ν _ ↦ ?_
    push_cast; ring
  rw [e, h, trianglePulse]
  congr 4; field_simp

private theorem summable_trianglePulse : Summable trianglePulse := by
  have h := (hasSum_trianglePulse 0).summable
  simp only [zero_sub, trianglePulse_neg] at h
  exact h

private theorem integral_log_one_sub :
    IntervalIntegrable (fun ν : ℝ ↦ log (1 - 2 * |ν|)) volume (-1 / 2) (1 / 2) ∧
      ∫ ν in (-1 / 2 : ℝ)..(1 / 2), log (1 - 2 * |ν|) = -1 := by
  have h1 : IntervalIntegrable (fun ν : ℝ ↦ log (1 - 2 * ν)) volume 0 (1 / 2) := by
    have h := ((intervalIntegral.intervalIntegrable_log' (a := 1) (b := 0)).comp_sub_left
      1).comp_mul_left (c := 2)
    simpa using h
  have h2 : ∫ ν in (0 : ℝ)..(1 / 2), log (1 - 2 * ν) = -1 / 2 := by
    rw [intervalIntegral.integral_comp_sub_mul (fun x ↦ log x) two_ne_zero, integral_log]
    norm_num
  have hR : IntervalIntegrable (fun ν : ℝ ↦ log (1 - 2 * |ν|)) volume 0 (1 / 2) :=
    h1.congr fun ν hν ↦ by
      rw [Set.uIoc_of_le (by norm_num)] at hν
      simp only [abs_of_pos hν.1]
  have hL : IntervalIntegrable (fun ν : ℝ ↦ log (1 - 2 * |ν|)) volume (-1 / 2) 0 := by
    have h := hR.comp_sub_left 0
    simp only [zero_sub, abs_neg, neg_zero] at h
    rw [neg_div]; exact h.symm
  have e1 : ∫ ν in (0 : ℝ)..(1 / 2), log (1 - 2 * |ν|) = -1 / 2 := by
    rw [← h2]
    refine intervalIntegral.integral_congr fun ν hν ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hν
    simp only [abs_of_nonneg hν.1]
  have e2 : ∫ ν in (-1 / 2 : ℝ)..0, log (1 - 2 * |ν|) = -1 / 2 := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := 1 / 2)
      fun ν : ℝ ↦ log (1 - 2 * |ν|)
    simp only [abs_neg, neg_zero] at h
    rw [neg_div, ← h, e1, neg_div]
  exact ⟨hL.trans hR, by
    rw [← intervalIntegral.integral_add_adjacent_intervals hL hR, e1, e2]; norm_num⟩

/-- **The entropy of the output of the triangular filter.** Independent samples uniform on `[-a, a]`
have the entropy `log 2a` per sample; the output of the filter, with block densities of finite
entropy, has the entropy `log 2a - 1` per sample. -/
theorem hasDiffEntropyRate_filterSeq_triangle (hW : 0 < W) (ha : 0 < a) {X : ℤ → Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) (hind : iIndepFun X P)
    (hlaw : ∀ k, HasLaw (X k) (volume.withDensity fun x ↦ ENNReal.ofReal (uniformDensity a x)) P)
    {q : (n : ℕ) → (Fin n → ℝ) → ℝ}
    (hq : HasBlockDensities
      (filterSeq (fun j ↦ (filterCoeff W (fun f ↦ (triangleGain W f : ℂ)) j).re) X) P q)
    (hqint : ∀ n, Integrable fun x ↦ negMulLog (q n x)) :
    HasDiffEntropyRate q (log (2 * a) - 1) := by
  have hd := isProbDensity_uniformDensity ha
  obtain ⟨hdi, hde⟩ := diffEntropy_uniformDensity ha
  have hH := hasDiffEntropyRate_prod hd hdi
  rw [hde] at hH
  have hp := hasBlockDensities_of_iIndepFun hd.1 (measurable_uniformDensity a).aemeasurable hX hind
    hlaw
  have hc : Continuous fun f : ℝ ↦ (triangleGain W f : ℂ) :=
    Complex.continuous_ofReal.comp (by unfold triangleGain; fun_prop)
  have hY : MemLp (fun f : ℝ ↦ (triangleGain W f : ℂ)) 2
      (volume.restrict (Set.Ioc (-W) W)) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -W) (b := W)).exists_bound_of_continuousOn
      hc.continuousOn
    refine MemLp.of_bound hc.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hC x (Set.Ioc_subset_Icc_self hx)
  have hre : (fun j ↦ (filterCoeff W (fun f ↦ (triangleGain W f : ℂ)) j).re) = trianglePulse := by
    funext j; rw [filterCoeff_triangleGain hW, Complex.ofReal_re]
  have hsum : Summable fun j ↦ (filterCoeff W (fun f ↦ (triangleGain W f : ℂ)) j).re := by
    rw [hre]; exact summable_trianglePulse
  have hfr := freqResponse_filterCoeff hW hY (fun f ↦ by
    rw [Complex.conj_ofReal]; simp [triangleGain]) hsum
  obtain ⟨hli, hlv⟩ := integral_log_one_sub
  have hae : ∀ᵐ ν ∂(volume.restrict (Set.uIoc (-1 / 2 : ℝ) (1 / 2))), log (1 - 2 * |ν|) =
      log ‖freqResponse (fun j ↦ (filterCoeff W (fun f ↦ (triangleGain W f : ℂ)) j).re) ν‖ := by
    rw [Set.uIoc_of_le (by norm_num)]
    filter_upwards [hfr, ae_restrict_mem measurableSet_Ioc] with ν h1 h2
    have h3 : |ν| ≤ 1 / 2 := abs_le.2 ⟨by linarith [h2.1], h2.2⟩
    have h4 : |2 * W * ν| / W = 2 * |ν| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * W)]; field_simp
    rw [h1, triangleGain, h4, max_eq_left (by linarith), Complex.norm_real,
      norm_of_nonneg (by linarith)]
  have hne : ∀ᵐ ν ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))),
      freqResponse (fun j ↦ (filterCoeff W (fun f ↦ (triangleGain W f : ℂ)) j).re) ν ≠ 0 := by
    filter_upwards [hfr, ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (Measure.ae_ne volume (1 / 2 : ℝ))] with ν h1 h2 h3
    have h4 : |ν| < 1 / 2 := abs_lt.2 ⟨by linarith [h2.1], h2.2.lt_of_ne h3⟩
    have h5 : |2 * W * ν| / W = 2 * |ν| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * W)]; field_simp
    rw [h1, triangleGain, h5, max_eq_left (by linarith)]
    exact_mod_cast (by linarith : 0 < 1 - 2 * |ν|).ne'
  have hmain := HasDiffEntropyRate.filterSeq hH hX
    (isStationarySequence_of_iIndepFun hX hind fun k ↦ (hlaw k).map_eq)
    (by
      have h1 : ∀ᵐ ω ∂P, X 0 ω ∈ Set.Icc (-a) a := by
        have h := ae_uniformLaw a
        rw [uniformLaw, ← (hlaw 0).map_eq] at h
        exact ae_of_ae_map (hX 0).aemeasurable h
      refine Integrable.of_bound ((hX 0).pow_const 2).aestronglyMeasurable (a ^ 2)
        (h1.mono fun ω hω ↦ ?_)
      rw [norm_of_nonneg (sq_nonneg _)]
      exact sq_le_sq' hω.1 hω.2)
    hp (integrable_negMulLog_prod_uniformDensity ha) hsum (hli.congr_ae hae) hne hq hqint
  rwa [← intervalIntegral.integral_congr_ae_restrict hae, hlv, ← sub_eq_add_neg] at hmain

end Rate

section Density

variable {m : ℕ}

/-- A probability density bounded by `C`, with a finite second moment, has a finite entropy. -/
theorem integrable_negMulLog_of_le {p : (Fin m → ℝ) → ℝ} (hp : IsProbDensity p)
    (h₂ : Integrable fun x ↦ (∑ i, x i ^ 2) * p x) {C : ℝ} (hC : ∀ᵐ x, p x ≤ C) :
    Integrable fun x ↦ negMulLog (p x) := by
  refine integrable_negMulLog_of_integrable_max hp.1 hp.2.1.1 h₂ ?_
  refine Integrable.mono' (hp.2.1.mul_const |log C|)
    ((continuous_negMulLog.comp_aestronglyMeasurable hp.2.1.1).neg.sup
      aestronglyMeasurable_const) ?_
  filter_upwards [hC] with x hx
  rw [norm_of_nonneg (le_max_right _ _)]
  refine max_le ?_ (mul_nonneg (hp.1 x) (abs_nonneg _))
  rw [negMulLog, neg_mul, neg_neg]
  rcases (hp.1 x).eq_or_lt with h | h
  · rw [← h]; simp
  · exact mul_le_mul_of_nonneg_left ((log_le_log h hx).trans (le_abs_self _)) h.le

/-- The matrix of the triangular filter on `m` successive samples is invertible: each row is
strictly dominated by its diagonal element `1/2`, since all the elements of an infinite row sum to
`1`. -/
theorem det_trianglePulse_ne_zero (m : ℕ) :
    (Matrix.of fun i j : Fin m ↦ trianglePulse ((i : ℕ) - (j : ℕ))).det ≠ 0 := by
  classical
  refine det_ne_zero_of_sum_row_lt_diag fun i ↦ ?_
  have h0 : trianglePulse 0 = 1 / 2 := by simp [trianglePulse]
  simp only [Matrix.of_apply, sub_self, h0, norm_eq_abs, abs_of_nonneg (trianglePulse_nonneg _)]
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  -- a place outside the block, at an odd distance
  set k : ℤ := (i : ℕ) - (2 * m + 1) with hk
  have hpos : 0 < trianglePulse ((i : ℕ) - k) := by
    have e : ((i : ℕ) : ℤ) - k = 2 * m + 1 := by rw [hk]; ring
    rw [e, trianglePulse, sinc_of_ne_zero (by positivity)]
    have h2 : sin (π * ((2 * m + 1 : ℤ) : ℝ) / 2) ≠ 0 := by
      have e2 : π * ((2 * m + 1 : ℤ) : ℝ) / 2 = m * π + π / 2 := by push_cast; ring
      rw [e2, sin_add_pi_div_two, cos_nat_mul_pi]
      exact pow_ne_zero _ (by norm_num)
    positivity
  set s : Finset ℤ := (Finset.univ : Finset (Fin m)).image (fun j : Fin m ↦ ((j : ℕ) : ℤ)) with hs
  have hks : k ∉ s := fun h ↦ by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.1 h
    have := i.2
    omega
  have h1 := sum_le_hasSum (insert k s) (fun _ _ ↦ trianglePulse_nonneg _)
    (hasSum_trianglePulse (i : ℕ))
  rw [Finset.sum_insert hks, hs, Finset.sum_image fun a _ b _ h ↦ Fin.ext (by exact_mod_cast h),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self, h0] at h1
  linarith

end Density

section Translation

variable {A : Type*} [MeasurableSpace A] {β : Measure A} [IsProbabilityMeasure β] {t : ℕ} {N : ℝ}

/-- The expectation of `-log m` at a translate by `r` of a vector of density `m`, the density of
white noise plus an independent signal, exceeds the entropy of `m` by at most `|r|² / 2N`. -/
theorem integral_neg_log_mixtureDensity_add_le (hN : 0 < N) {v : A → Fin t → ℝ}
    (hv : Measurable v) {K : ℝ} (hK : ∀ a i, |v a i| ≤ K) (r : Fin t → ℝ) :
    ∫ p, -log (mixtureDensity (whiteNoiseDensity N) v β (r + (v p.1 + p.2)))
        ∂(β.prod (whiteNoise t N)) ≤
      diffEntropy (mixtureDensity (whiteNoiseDensity N) v β) + (∑ i, r i ^ 2) / (2 * N) := by
  set φ := whiteNoiseDensity (n := t) N with hφdef
  set m := mixtureDensity φ v β with hm
  have hφ : Measurable φ := measurable_whiteNoiseDensity N
  have hφ0 : ∀ u, 0 < φ u := whiteNoiseDensity_pos hN
  have hd : IsProbDensity m := isProbDensity_mixtureDensity hv hN
  have hpos : ∀ u, 0 < m u := mixtureDensity_pos hv hN
  have hmm : Measurable m := measurable_mixtureDensity hv N
  have hms : Measurable fun p : A × (Fin t → ℝ) ↦ v p.1 + p.2 :=
    (hv.comp measurable_fst).add measurable_snd
  have hF : Measurable fun u ↦ -log (m (r + u)) := (hmm.comp (measurable_const_add r)).log.neg
  have hlaw := map_add_whiteNoise_eq_withDensity (β := β) hN hv
  rw [← hφdef, ← hm] at hlaw
  have h1 : ∫ p, -log (m (r + (v p.1 + p.2))) ∂(β.prod (whiteNoise t N)) =
      ∫ u, m u * -log (m (r + u)) := by
    rw [← integral_withDensity_ofReal hmm.aemeasurable hd.1, ← hlaw,
      integral_map hms.aemeasurable hF.aestronglyMeasurable]
  -- the exponent gained by the translation
  set L : (Fin t → ℝ) → ℝ := fun z ↦ (2 * N)⁻¹ * ∑ i, (2 * r i * z i + r i ^ 2) with hL
  have hLm : Measurable L := by fun_prop
  have hshift : ∀ z, φ (r + z) = φ z * exp (-L z) := fun z ↦ by
    rw [← exp_log (hφ0 (r + z)), ← exp_log (hφ0 z), ← exp_add, hφdef, log_whiteNoiseDensity hN,
      log_whiteNoiseDensity hN]
    congr 1
    have : ∑ i, (r + z) i ^ 2 = ∑ i, z i ^ 2 + ∑ i, (2 * r i * z i + r i ^ 2) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.add_apply]; ring
    rw [this, hL]; ring
  set f : (Fin t → ℝ) → ℝ := fun z ↦ φ z * L z with hf
  have hfm : Measurable f := hφ.mul hLm
  have hfe : f = fun z ↦ (2 * N)⁻¹ * ∑ i, (2 * r i * (z i * φ z) + r i ^ 2 * φ z) := by
    funext z
    simp only [hf, hL]
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hφi := (isProbDensity_whiteNoiseDensity (n := t) hN)
  have hfi' : ∀ i, Integrable fun z : Fin t → ℝ ↦ 2 * r i * (z i * φ z) + r i ^ 2 * φ z := fun i ↦
    ((moments_whiteNoiseDensity hN i).2.2.1.const_mul _).add (hφi.2.1.const_mul _)
  have hfi : Integrable f := by
    rw [hfe]; exact (integrable_finsetSum _ fun i _ ↦ hfi' i).const_mul _
  have hfI : ∫ z, f z = (∑ i, r i ^ 2) / (2 * N) := by
    rw [hfe, integral_const_mul, integral_finsetSum _ fun i _ ↦ hfi' i]
    have : ∀ i, ∫ z : Fin t → ℝ, 2 * r i * (z i * φ z) + r i ^ 2 * φ z = r i ^ 2 := fun i ↦ by
      obtain ⟨_, _, m3, m4⟩ := moments_whiteNoiseDensity (n := t) hN i
      rw [integral_add (m3.const_mul _) (hφi.2.1.const_mul _), integral_const_mul,
        integral_const_mul, m4, hφi.2.2]
      ring
    simp_rw [this]
    rw [inv_mul_eq_div]
  obtain ⟨hgi, hgI⟩ := integrable_and_integral_mixtureDensity (ρ := β) hv hfm hfi
  -- Jensen's inequality at each point
  have hLb : ∀ u, ∃ C, ∀ a, |L (u - v a)| ≤ C := fun u ↦ by
    refine ⟨(2 * N)⁻¹ * ∑ i, (2 * |r i| * (|u i| + K) + r i ^ 2), fun a ↦ ?_⟩
    rw [hL, abs_mul, abs_of_pos (by positivity : 0 < (2 * N)⁻¹)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ (abs_add_le _ _).trans ?_)) (by positivity)
    rw [abs_mul, abs_mul, abs_two, abs_of_nonneg (sq_nonneg (r i))]
    have : |(u - v a) i| ≤ |u i| + K := (abs_sub _ _).trans (by
      linarith [hK a i])
    gcongr
  have hbd : ∀ {g : (Fin t → ℝ) → ℝ} (_ : Measurable g) (u : Fin t → ℝ) (C : ℝ),
      (∀ a, |g (u - v a)| ≤ C) → Integrable (fun a ↦ g (u - v a)) β := fun hg u C hC ↦
    Integrable.of_bound (hg.comp (measurable_const.sub hv)).aestronglyMeasurable C (ae_of_all _ hC)
  have hφle : ∀ u, φ u ≤ exp (-(t / 2 * log (2 * π * N))) := whiteNoiseDensity_le hN
  have hφint : ∀ u, Integrable (fun a ↦ φ (u - v a)) β := fun u ↦ hbd hφ u _ fun a ↦ by
    rw [abs_of_pos (hφ0 _)]; exact hφle _
  have hfint : ∀ u, Integrable (fun a ↦ f (u - v a)) β := fun u ↦ by
    obtain ⟨C, hC⟩ := hLb u
    refine hbd hfm u (exp (-(t / 2 * log (2 * π * N))) * C) fun a ↦ ?_
    rw [hf, abs_mul, abs_of_pos (hφ0 _)]
    exact mul_le_mul (hφle _) (hC a) (abs_nonneg _) (exp_pos _).le
  have hjen : ∀ u, m u * -log (m (r + u)) ≤ negMulLog (m u) + mixtureDensity f v β u := fun u ↦ by
    set c := mixtureDensity f v β u / m u with hc
    have hge : exp (-c) * m u ≤ m (r + u) := by
      have h2 : ∀ a, exp (-c) * ((1 + c) * φ (u - v a) - f (u - v a)) ≤ φ (r + u - v a) :=
          fun a ↦ by
        rw [add_sub_assoc, hshift]
        have h3 := add_one_le_exp (c - L (u - v a))
        have h4 : exp (-L (u - v a)) = exp (-c) * exp (c - L (u - v a)) := by
          rw [← exp_add]; congr 1; ring
        rw [h4]
        have h5 : (1 + c) * φ (u - v a) - f (u - v a) ≤ φ (u - v a) * exp (c - L (u - v a)) := by
          have := mul_le_mul_of_nonneg_left h3 (hφ0 (u - v a)).le
          simp only [hf]; linarith
        calc _ ≤ exp (-c) * (φ (u - v a) * exp (c - L (u - v a))) :=
              mul_le_mul_of_nonneg_left h5 (exp_pos _).le
          _ = _ := by ring
      have h6 := integral_mono ((((hφint u).const_mul (1 + c)).sub (hfint u)).const_mul (exp (-c)))
        (hφint (r + u)) h2
      simp only [Pi.sub_apply] at h6
      rw [integral_const_mul, integral_sub ((hφint u).const_mul _) (hfint u),
        integral_const_mul] at h6
      change exp (-c) * ((1 + c) * m u - mixtureDensity f v β u) ≤ m (r + u) at h6
      have h7 : mixtureDensity f v β u = c * m u := by rw [hc, div_mul_cancel₀ _ (hpos u).ne']
      rw [h7] at h6
      calc _ = exp (-c) * ((1 + c) * m u - c * m u) := by ring
        _ ≤ _ := h6
    have h8 := log_le_log (mul_pos (exp_pos _) (hpos u)) hge
    rw [log_mul (exp_pos _).ne' (hpos u).ne', log_exp] at h8
    have h9 : m u * -log (m (r + u)) ≤ m u * (c - log (m u)) :=
      mul_le_mul_of_nonneg_left (by linarith) (hpos u).le
    refine h9.trans (le_of_eq ?_)
    rw [mul_sub, hc, mul_div_cancel₀ _ (hpos u).ne', negMulLog]; ring
  have hent := integrable_negMulLog_mixtureDensity (ρ := β) hv hN fun i ↦ Integrable.of_bound
      (((measurable_pi_apply i).comp hv).pow_const 2).aestronglyMeasurable (K ^ 2)
      (ae_of_all _ fun a ↦ by
        rw [norm_of_nonneg (sq_nonneg _)]
        exact sq_le_sq' (neg_le_of_abs_le (hK a i)) (le_of_abs_le (hK a i)))
  rw [h1]
  have hsumI : ∫ u, (negMulLog (m u) + mixtureDensity f v β u) =
      diffEntropy m + (∑ i, r i ^ 2) / (2 * N) := by
    rw [integral_add hent hgi, hgI, hfI]; rfl
  rw [← hsumI]
  refine integral_mono ?_ (hent.add hgi) hjen
  · have hint : Integrable (fun p : A × (Fin t → ℝ) ↦ -log (m (r + (v p.1 + p.2))))
        (β.prod (whiteNoise t N)) := integrable_log_mixtureDensity_add hN hv hK r
    rw [← integrable_withDensity_ofReal_iff hmm.aemeasurable hd.1, ← hlaw,
      integrable_map_measure hF.aestronglyMeasurable hms.aemeasurable]
    exact hint

end Translation

section Ensemble

variable {a : ℝ} {m : ℕ}

/-- The value of `[-a, a]` nearest to `x`. -/
private noncomputable def clamp (a x : ℝ) : ℝ := max (-a) (min a x)

private theorem measurable_clamp (a : ℝ) : Measurable (clamp a) := by unfold clamp; fun_prop

private theorem abs_clamp_le (ha : 0 < a) (x : ℝ) : |clamp a x| ≤ a :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem clamp_of_mem {x : ℝ} (hx : x ∈ Set.Icc (-a) a) : clamp a x = x := by
  rw [clamp, min_eq_right hx.2, max_eq_right hx.1]

/-- The law of the sequence of independent samples uniform on `[-a, a]`. -/
private noncomputable def uniformSequence (a : ℝ) : Measure (ℤ → ℝ) :=
  Measure.infinitePi fun _ ↦ uniformLaw a

/-- The samples: the coordinates, brought back to `[-a, a]` on a null set. -/
private noncomputable def uniformSample (a : ℝ) (k : ℤ) (ω : ℤ → ℝ) : ℝ := clamp a (ω k)

private theorem measurable_uniformSample (a : ℝ) (k : ℤ) : Measurable (uniformSample a k) :=
  (measurable_clamp a).comp (measurable_pi_apply k)

private theorem iIndepFun_coord (ha : 0 < a) :
    iIndepFun (fun (k : ℤ) (ω : ℤ → ℝ) ↦ ω k) (uniformSequence a) := by
  have := isProbabilityMeasure_uniformLaw ha
  exact iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id

private theorem iIndepFun_uniformSample (ha : 0 < a) :
    iIndepFun (uniformSample a) (uniformSequence a) :=
  (iIndepFun_coord ha).comp (fun _ ↦ clamp a) fun _ ↦ measurable_clamp a

private theorem hasLaw_uniformSample (ha : 0 < a) (k : ℤ) :
    HasLaw (uniformSample a k)
      (volume.withDensity fun x ↦ ENNReal.ofReal (uniformDensity a x)) (uniformSequence a) := by
  have := isProbabilityMeasure_uniformLaw ha
  refine ⟨(measurable_uniformSample a k).aemeasurable, ?_⟩
  have h1 : (uniformSequence a).map (fun ω ↦ ω k) = uniformLaw a :=
    Measure.infinitePi_map_eval _ _
  have h2 : (uniformSequence a).map (uniformSample a k) = (uniformLaw a).map (clamp a) := by
    rw [← h1, Measure.map_map (measurable_clamp a) (measurable_pi_apply k)]; rfl
  rw [h2, Measure.map_congr ((ae_uniformLaw a).mono fun x hx ↦ clamp_of_mem hx),
    Measure.map_id']
  rfl

/-- The output samples of the block `[0, m)` due to the input samples of the block. -/
private noncomputable def innerOut (a : ℝ) (m : ℕ) (ω : ℤ → ℝ) (i : Fin m) : ℝ :=
  ∑ k ∈ Finset.Ico (0 : ℤ) m, uniformSample a k ω * trianglePulse ((i : ℕ) - k)

/-- The output samples of the block `[0, m)` due to the other input samples. -/
private noncomputable def outerOut (a : ℝ) (m : ℕ) (ω : ℤ → ℝ) (i : Fin m) : ℝ :=
  ∑' k : ((Finset.Ico (0 : ℤ) m : Finset ℤ) : Set ℤ)ᶜ.Elem,
    uniformSample a k ω * trianglePulse ((i : ℕ) - k)

private theorem summable_sample_mul (ha : 0 < a) (ω : ℤ → ℝ) (j : ℤ) :
    Summable fun k : ℤ ↦ uniformSample a k ω * trianglePulse (j - k) := by
  refine Summable.of_norm_bounded ((hasSum_trianglePulse j).summable.mul_left a) fun k ↦ ?_
  rw [norm_mul, norm_of_nonneg (trianglePulse_nonneg _)]
  exact mul_le_mul_of_nonneg_right (abs_clamp_le ha _) (trianglePulse_nonneg _)

private theorem sampleBlock_filterSeq (ha : 0 < a) (ω : ℤ → ℝ) :
    sampleBlock (filterSeq trianglePulse (uniformSample a)) m ω =
      innerOut a m ω + outerOut a m ω := by
  funext i
  have h1 := (summable_sample_mul ha ω (i : ℕ)).sum_add_tsum_compl (s := Finset.Ico (0 : ℤ) m)
  simp only [sampleBlock, Pi.add_apply]
  rw [innerOut, outerOut, h1, filterSeq, ← (Equiv.subLeft ((i : ℕ) : ℤ)).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  ring

private theorem measurable_innerOut (a : ℝ) (m : ℕ) : Measurable (innerOut a m) :=
  Measurable.of_eval fun _ ↦ Finset.measurable_fun_sum _ fun k _ ↦
    (measurable_uniformSample a k).mul_const _

private theorem abs_innerOut_le (ha : 0 < a) (ω : ℤ → ℝ) (i : Fin m) : |innerOut a m ω i| ≤ a := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ k ∈ Finset.Ico (0 : ℤ) m, a * trianglePulse ((i : ℕ) - k) :=
        Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul, abs_of_nonneg (trianglePulse_nonneg _)]
          exact mul_le_mul_of_nonneg_right (abs_clamp_le ha _) (trianglePulse_nonneg _)
    _ ≤ a := by
        rw [← Finset.mul_sum]
        exact mul_le_of_le_one_right ha.le
          (sum_le_hasSum _ (fun _ _ ↦ trianglePulse_nonneg _) (hasSum_trianglePulse (i : ℕ)))

private theorem abs_outerOut_le (ha : 0 < a) (ω : ℤ → ℝ) (i : Fin m) :
    |outerOut a m ω i| ≤ a * edgeBound m i := by
  have hs : Summable fun k : ((Finset.Ico (0 : ℤ) m : Finset ℤ) : Set ℤ)ᶜ.Elem ↦
      uniformSample a k ω * trianglePulse ((i : ℕ) - k) :=
    (summable_sample_mul ha ω (i : ℕ)).subtype _
  refine le_of_tendsto hs.hasSum.abs (Eventually.of_forall fun F ↦ ?_)
  have h := abs_sum_trianglePulse_outside_le (t := m) (x := fun k ↦ uniformSample a k ω) (b := 0)
    (K := F.map (Function.Embedding.subtype _)) (fun k ↦ abs_clamp_le ha _) (fun k hk ↦ by
      obtain ⟨⟨k', hk'⟩, _, rfl⟩ := Finset.mem_map.1 hk
      have h1 : ¬(k' ∈ Finset.Ico (0 : ℤ) m) := fun h ↦ hk' (Finset.mem_coe.2 h)
      rw [Finset.mem_Ico] at h1
      change k' < 0 ∨ 0 + (m : ℤ) ≤ k'
      omega) i
  rw [Finset.sum_map] at h
  simpa using h

private theorem sum_sq_outerOut_le (ha : 0 < a) (ω : ℤ → ℝ) :
    ∑ i, outerOut a m ω i ^ 2 ≤ 4 * a ^ 2 := by
  have h1 : ∀ i, outerOut a m ω i ^ 2 ≤ a ^ 2 * edgeBound m i ^ 2 := fun i ↦ by
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_outerOut_le ha ω i) 2
  refine (Finset.sum_le_sum fun i _ ↦ h1 i).trans ?_
  rw [← Finset.mul_sum]
  nlinarith [sum_sq_edgeBound_le m, sq_nonneg a]

/-- The contributions of the samples of the block and of the others are independent. -/
private theorem indepFun_innerOut_outerOut (ha : 0 < a) :
    Measurable (outerOut a m) ∧ IndepFun (innerOut a m) (outerOut a m) (uniformSequence a) := by
  set I : Set ℤ := ((Finset.Ico (0 : ℤ) m : Finset ℤ) : Set ℤ) with hI
  set F : (I → ℝ) → Fin m → ℝ := fun y i ↦
    ∑ k : I, clamp a (y k) * trianglePulse ((i : ℕ) - (k : ℤ)) with hF
  set G : ((Iᶜ : Set ℤ) → ℝ) → Fin m → ℝ := fun y i ↦
    ∑' k : (Iᶜ : Set ℤ), clamp a (y k) * trianglePulse ((i : ℕ) - (k : ℤ)) with hG
  have hFm : Measurable F := Measurable.of_eval fun i ↦ Finset.measurable_fun_sum _ fun k _ ↦
    ((measurable_clamp a).comp (measurable_pi_apply k)).mul_const _
  have hGm : Measurable G := Measurable.of_eval fun i ↦ by
    refine measurable_of_tendsto_metrizable' (u := (atTop : Filter (Finset (Iᶜ : Set ℤ))))
      (f := fun s (y : (Iᶜ : Set ℤ) → ℝ) ↦
        ∑ k ∈ s, clamp a (y k) * trianglePulse ((i : ℕ) - (k : ℤ))) (fun s ↦ ?_) ?_
    · exact Finset.measurable_fun_sum _ fun k _ ↦
        ((measurable_clamp a).comp (measurable_pi_apply k)).mul_const _
    · refine tendsto_pi_nhds.2 fun y ↦ ?_
      have hs : Summable fun k : (Iᶜ : Set ℤ) ↦
          clamp a (y k) * trianglePulse ((i : ℕ) - (k : ℤ)) := by
        refine Summable.of_norm_bounded
          (((hasSum_trianglePulse (i : ℕ)).summable.subtype (fun k ↦ k ∈ Iᶜ)).mul_left a) fun k ↦ ?_
        rw [norm_mul, norm_of_nonneg (trianglePulse_nonneg _)]
        exact mul_le_mul_of_nonneg_right (abs_clamp_le ha _) (trianglePulse_nonneg _)
      exact hs.hasSum
  have h := (iIndepFun_coord ha).indepFun_set I Iᶜ disjoint_compl_right
    fun k ↦ measurable_pi_apply k
  have h' := h.comp hFm hGm
  have e1 : (F ∘ fun (ω : ℤ → ℝ) (i : I) ↦ ω i) = innerOut a m := by
    funext ω i
    simp only [Function.comp_apply, hF, innerOut, uniformSample]
    exact Finset.sum_coe_sort (Finset.Ico (0 : ℤ) m)
      fun k ↦ clamp a (ω k) * trianglePulse ((i : ℕ) - k)
  have e2 : (G ∘ fun (ω : ℤ → ℝ) (i : (Iᶜ : Set ℤ)) ↦ ω i) = outerOut a m := rfl
  rw [e1, e2] at h'
  refine ⟨?_, h'⟩
  rw [← e2]
  exact hGm.comp (Measurable.of_eval fun k ↦ measurable_pi_apply _)

private theorem sum_Ico_eq_sum_fin (m : ℕ) (f : ℤ → ℝ) :
    ∑ k ∈ Finset.Ico (0 : ℤ) m, f k = ∑ j : Fin m, f ((j : ℕ) : ℤ) := by
  symm
  refine Finset.sum_bij (fun j _ ↦ ((j : ℕ) : ℤ)) (fun j _ ↦ ?_) (fun i _ j _ h ↦ ?_)
    (fun k hk ↦ ?_) fun _ _ ↦ rfl
  · rw [Finset.mem_Ico]; have := j.2; omega
  · exact Fin.ext (by exact_mod_cast h)
  · rw [Finset.mem_Ico] at hk
    exact ⟨⟨k.toNat, by omega⟩, Finset.mem_univ _, by simp only; omega⟩

private theorem isProbabilityMeasure_uniformSequence (ha : 0 < a) :
    IsProbabilityMeasure (uniformSequence a) := by
  have := isProbabilityMeasure_uniformLaw ha
  unfold uniformSequence; infer_instance

/-- The law of the output samples of a block is at most a multiple of the Lebesgue measure. -/
private theorem exists_map_filterSeq_le (ha : 0 < a) (m : ℕ) :
    ∃ C : NNReal, (uniformSequence a).map
      (sampleBlock (filterSeq trianglePulse (uniformSample a)) m) ≤
        (C : ℝ≥0∞) • (volume : Measure (Fin m → ℝ)) := by
  have := isProbabilityMeasure_uniformSequence ha
  have hd := isProbDensity_uniformDensity ha
  set T : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i j : Fin m ↦ trianglePulse ((i : ℕ) - (j : ℕ)) with hT
  have hdet : T.det ≠ 0 := det_trianglePulse_ne_zero m
  set c : NNReal := ((1 / (2 * a)) ^ m).toNNReal * |T.det⁻¹|.toNNReal with hc
  have hX : (uniformSequence a).map (sampleBlock (uniformSample a) m) ≤
      ENNReal.ofReal ((1 / (2 * a)) ^ m) • (volume : Measure (Fin m → ℝ)) := by
    rw [(hasBlockDensities_of_iIndepFun hd.1 (measurable_uniformDensity a).aemeasurable
      (measurable_uniformSample a) (iIndepFun_uniformSample ha) (hasLaw_uniformSample ha) m).2.2,
      ← withDensity_const]
    refine withDensity_mono (ae_of_all _ fun x ↦ ENNReal.ofReal_le_ofReal ?_)
    refine (Finset.prod_le_prod₀ (fun i _ ↦ hd.1 _) fun i _ ↦ uniformDensity_le ha (x i)).trans
      (le_of_eq ?_)
    simp
  have hTm : Measurable (Matrix.toLin' T) := by
    exact (LinearMap.continuous_of_finiteDimensional _).measurable
  have hin : innerOut a m = Matrix.toLin' T ∘ sampleBlock (uniformSample a) m := by
    funext ω i
    rw [innerOut, sum_Ico_eq_sum_fin]
    simp only [Function.comp_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, hT,
      Matrix.of_apply, sampleBlock]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hV : (uniformSequence a).map (innerOut a m) ≤ (c : ℝ≥0∞) • volume := by
    rw [hin, ← Measure.map_map hTm (measurable_sampleBlock (measurable_uniformSample a) m)]
    refine (Measure.map_mono hX hTm).trans (le_of_eq ?_)
    rw [Measure.map_smul, Real.map_matrix_volume_pi_eq_smul_volume_pi hdet, smul_smul, hc]
    · rfl
    · exact hTm.aemeasurable
  obtain ⟨hOm, hind⟩ := indepFun_innerOut_outerOut (m := m) ha
  have hIm := measurable_innerOut a m
  refine ⟨c, Measure.le_iff.2 fun s hs ↦ ?_⟩
  have e : sampleBlock (filterSeq trianglePulse (uniformSample a)) m =
      (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ p.1 + p.2) ∘
        fun ω ↦ (outerOut a m ω, innerOut a m ω) := by
    funext ω
    rw [sampleBlock_filterSeq ha, add_comm]; rfl
  have hadd : Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ p.1 + p.2 := measurable_add
  have hO : IsProbabilityMeasure ((uniformSequence a).map (outerOut a m)) :=
    (Measure.isProbabilityMeasure_map_iff hOm.aemeasurable).2 inferInstance
  rw [e, ← Measure.map_map hadd (hOm.prodMk hIm),
    hind.symm.map_prod_eq_prod_map_map hOm.aemeasurable hIm.aemeasurable,
    Measure.map_apply hadd hs, Measure.prod_apply (hadd hs)]
  calc _ ≤ ∫⁻ _, c * volume s ∂((uniformSequence a).map (outerOut a m)) := by
        refine lintegral_mono fun x ↦ ?_
        refine (hV _).trans (le_of_eq ?_)
        rw [smul_apply, smul_eq_mul]
        congr 1
        exact measure_preimage_add volume x s
    _ = _ := by simp

/-- The output of the triangular filter has block densities with finite second moments and finite
entropies. -/
private theorem exists_hasBlockDensities_filterSeq (ha : 0 < a) :
    ∃ q : (n : ℕ) → (Fin n → ℝ) → ℝ,
      HasBlockDensities (filterSeq trianglePulse (uniformSample a)) (uniformSequence a) q ∧
      (∀ n, IsProbDensity (q n)) ∧
      (∀ n, Integrable fun x ↦ (∑ i, x i ^ 2) * q n x) ∧
      ∀ n, Integrable fun x ↦ negMulLog (q n x) := by
  have := isProbabilityMeasure_uniformSequence ha
  choose C hC using exists_map_filterSeq_le ha
  set Y := fun n ↦ sampleBlock (filterSeq trianglePulse (uniformSample a)) n with hY
  have hYm : ∀ n, Measurable (Y n) := fun n ↦ by
    have : Y n = fun ω ↦ innerOut a n ω + outerOut a n ω := funext fun ω ↦
      sampleBlock_filterSeq ha ω
    rw [this]
    exact (measurable_innerOut a n).add (indepFun_innerOut_outerOut ha).1
  set μ := fun n ↦ (uniformSequence a).map (Y n) with hμ
  have hμp : ∀ n, IsProbabilityMeasure (μ n) := fun n ↦
    (Measure.isProbabilityMeasure_map_iff (hYm n).aemeasurable).2 inferInstance
  have hac : ∀ n, μ n ≪ volume := fun n ↦ (Measure.absolutelyContinuous_of_le (hC n)).trans
    Measure.smul_absolutelyContinuous
  set q : (n : ℕ) → (Fin n → ℝ) → ℝ := fun n x ↦ ((μ n).rnDeriv volume x).toReal with hq
  have hqm : ∀ n, Measurable (q n) := fun n ↦ (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hq0 : ∀ n x, 0 ≤ q n x := fun n x ↦ ENNReal.toReal_nonneg
  have hlaw : ∀ n, μ n = volume.withDensity fun x ↦ ENNReal.ofReal (q n x) := fun n ↦ by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq _ _ (hac n)]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.rnDeriv_ne_top (μ n) volume] with x hx
    rw [hq, ENNReal.ofReal_toReal hx]
  have hdens : ∀ n, IsDensityOf (q n) (Y n) (uniformSequence a) volume := fun n ↦
    ⟨hq0 n, (hqm n).aemeasurable, hlaw n⟩
  have hprob : ∀ n, IsProbDensity (q n) := fun n ↦ (hdens n).isProbDensity (hYm n)
  have hYb : ∀ n ω i, |Y n ω i| ≤ a := fun n ω i ↦ by
    have hs := summable_sample_mul ha ω (i : ℕ)
    have e : Y n ω i = ∑' k : ℤ, uniformSample a k ω * trianglePulse ((i : ℕ) - k) := by
      have h1 := hs.sum_add_tsum_compl (s := Finset.Ico (0 : ℤ) n)
      rw [← h1]
      exact congrFun (sampleBlock_filterSeq ha ω) i
    rw [e, ← norm_eq_abs]
    have h2 := (hasSum_trianglePulse (i : ℕ)).mul_left a
    rw [mul_one] at h2
    refine tsum_of_norm_bounded h2 fun k ↦ ?_
    rw [norm_mul, norm_of_nonneg (trianglePulse_nonneg _)]
    exact mul_le_mul_of_nonneg_right (abs_clamp_le ha _) (trianglePulse_nonneg _)
  have h₂ : ∀ n, Integrable fun x ↦ (∑ i, x i ^ 2) * q n x := fun n ↦ by
    have h := integrable_withDensity_ofReal_iff (μ := volume) (hqm n).aemeasurable (hq0 n)
      (f := fun x : Fin n → ℝ ↦ ∑ i, x i ^ 2)
    simp_rw [mul_comm _ (q n _)]
    rw [← h, ← hlaw n, integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop))
      (hYm n).aemeasurable]
    refine Integrable.of_bound ((Continuous.measurable (by fun_prop)).comp
      (hYm n)).aestronglyMeasurable (∑ _ : Fin n, a ^ 2) (ae_of_all _ fun ω ↦ ?_)
    simp only [Function.comp_apply]
    rw [norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
    exact Finset.sum_le_sum fun i _ ↦
      sq_le_sq' (neg_le_of_abs_le (hYb n ω i)) (le_of_abs_le (hYb n ω i))
  refine ⟨q, fun n ↦ ⟨hq0 n, (hqm n).aemeasurable, hlaw n⟩, hprob, h₂, fun n ↦ ?_⟩
  refine integrable_negMulLog_of_le (hprob n) (h₂ n) (C := C n) ?_
  have h1 : (μ n).rnDeriv volume ≤ᵐ[volume] fun _ ↦ (C n : ℝ≥0∞) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
      fun s _ _ ↦ (Measure.setLIntegral_rnDeriv_le s).trans ((hC n s).trans (le_of_eq ?_))
    simp
  filter_upwards [h1] with x hx
  exact ENNReal.toReal_le_of_le_ofReal (C n).2 (by simpa using hx)

/-- **The output of the triangular filter for uniform samples.** Independent samples uniform on
`[-a, a]` have the entropy `log 2a` per sample. The output of the filter has block densities of
finite entropy, and the entropy `log 2a - 1` per sample.

The density of a block of output samples is bounded: the block is the image of the input samples of
the block by an invertible matrix (`det_trianglePulse_ne_zero`), plus an independent contribution of
the other samples. The entropy per sample is that of `hasDiffEntropyRate_filterSeq_triangle`. -/
theorem exists_hasDiffEntropyRate_filterSeq_triangle {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ} (hW : 0 < W) (ha : 0 < a) {X : ℤ → Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) (hind : iIndepFun X P)
    (hlaw : ∀ k, HasLaw (X k) (volume.withDensity fun x ↦ ENNReal.ofReal (uniformDensity a x)) P) :
    ∃ q : (n : ℕ) → (Fin n → ℝ) → ℝ,
      HasBlockDensities
        (filterSeq (fun j ↦ (filterCoeff W (fun f ↦ (triangleGain W f : ℂ)) j).re) X) P q ∧
      (∀ n, Integrable fun x ↦ negMulLog (q n x)) ∧ HasDiffEntropyRate q (log (2 * a) - 1) := by
  obtain ⟨q, hq, -, -, hqi⟩ := exists_hasBlockDensities_filterSeq ha
  have hre : (fun j ↦ (filterCoeff W (fun f ↦ (triangleGain W f : ℂ)) j).re) = trianglePulse := by
    funext j; rw [filterCoeff_triangleGain hW, Complex.ofReal_re]
  have hXm : Measurable fun ω k ↦ X k ω := Measurable.of_eval hX
  -- the law of the sequence of samples
  have hseq : P.map (fun ω k ↦ X k ω) = uniformSequence a := by
    rw [(iIndepFun_iff_map_fun_eq_infinitePi_map hX).1 hind, uniformSequence]
    simp_rw [fun k ↦ (hlaw k).map_eq]
    rfl
  have hmem : ∀ᵐ ω ∂P, ∀ k, X k ω ∈ Set.Icc (-a) a := ae_all_iff.2 fun k ↦ by
    have h := ae_uniformLaw a
    rw [uniformLaw, ← (hlaw k).map_eq] at h
    exact ae_of_ae_map (hX k).aemeasurable h
  have hq' : HasBlockDensities
      (filterSeq (fun j ↦ (filterCoeff W (fun f ↦ (triangleGain W f : ℂ)) j).re) X) P q := by
    rw [hre]
    refine fun n ↦ ⟨(hq n).1, (hq n).2.1, ?_⟩
    have hYm : Measurable (sampleBlock (filterSeq trianglePulse (uniformSample a)) n) := by
      rw [show sampleBlock (filterSeq trianglePulse (uniformSample a)) n =
        fun ω ↦ innerOut a n ω + outerOut a n ω from funext fun ω ↦ sampleBlock_filterSeq ha ω]
      exact (measurable_innerOut a n).add (indepFun_innerOut_outerOut ha).1
    rw [← (hq n).2.2, ← hseq, Measure.map_map hYm hXm]
    refine Measure.map_congr (hmem.mono fun ω hω ↦ ?_)
    funext i
    simp only [Function.comp_apply, sampleBlock, filterSeq, uniformSample, clamp_of_mem (hω _)]
  exact ⟨q, hq', hqi, hasDiffEntropyRate_filterSeq_triangle hW ha hX hind hlaw hq' hqi⟩

/-- The entropy of the received signal for the samples of a block alone: at least the entropy of the
output samples of the infinite sequence, less `2a² / N`. -/
private theorem diffEntropy_output_le (ha : 0 < a) {N : ℝ} (hN : 0 < N) (hm : 0 < m)
    {q : (Fin m → ℝ) → ℝ} (hq : IsProbDensity q)
    (hlaw : (uniformSequence a).map
      (sampleBlock (filterSeq trianglePulse (uniformSample a)) m) =
        volume.withDensity fun x ↦ ENNReal.ofReal (q x))
    (h₂ : Integrable fun x ↦ (∑ i, x i ^ 2) * q x) (hint : Integrable fun x ↦ negMulLog (q x)) :
    diffEntropy q ≤ diffEntropy (mixtureDensity (whiteNoiseDensity N) (innerOut a m)
      (uniformSequence a)) + 4 * a ^ 2 / (2 * N) := by
  have hP := isProbabilityMeasure_uniformSequence ha
  set P := uniformSequence a with hPdef
  set ν := whiteNoise m N with hν
  set φ := whiteNoiseDensity (n := m) N with hφ
  set M := mixtureDensity φ (innerOut a m) P with hM
  have hφd : IsProbDensity φ := isProbDensity_whiteNoiseDensity hN
  obtain ⟨hOm, hind⟩ := indepFun_innerOut_outerOut (m := m) ha
  have hIm := measurable_innerOut a m
  have hMm : Measurable M := measurable_mixtureDensity hIm N
  have hMpos : ∀ u, 0 < M u := mixtureDensity_pos hIm hN
  -- the density of the output plus the noise
  set r := convDensity q φ with hr
  have hrd : IsProbDensity r := isProbDensity_convDensity hq hφd
  have hri : Integrable fun x ↦ negMulLog (r x) := integrable_negMulLog_convDensity hq hφd
    (diffEntropy_whiteNoiseDensity hN).1 h₂ (secondMoment_whiteNoiseDensity hN).1
  -- adding the noise does not decrease the entropy
  have h1 : diffEntropy q ≤ diffEntropy r := by
    have h := entropyPower_add_entropyPower_le hm hq hφd hint (diffEntropy_whiteNoiseDensity hN).1
      h₂ (secondMoment_whiteNoiseDensity hN).1
    have h' : entropyPower q ≤ entropyPower r :=
      (le_add_of_nonneg_right (entropyPowerOf_pos _).le).trans h
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    unfold entropyPower entropyPowerOf at h'
    rw [div_le_div_iff_of_pos_right (by positivity), exp_le_exp] at h'
    have h3 : diffEntropy q / m ≤ diffEntropy r / m := by linarith
    exact (div_le_div_iff_of_pos_right hm').1 h3
  -- the law of the output plus the noise
  set Y := sampleBlock (filterSeq trianglePulse (uniformSample a)) m with hY
  have hYe : ∀ ω, Y ω = outerOut a m ω + innerOut a m ω := fun ω ↦ by
    rw [hY, sampleBlock_filterSeq ha, add_comm]
  have hYm : Measurable Y := by
    rw [show Y = fun ω ↦ outerOut a m ω + innerOut a m ω from funext hYe]; exact hOm.add hIm
  have hrlaw : (P.prod ν).map (fun p ↦ Y p.1 + p.2) =
      volume.withDensity fun x ↦ ENNReal.ofReal (r x) := by
    have hYP : (P.prod ν).map (fun p ↦ Y p.1) =
        volume.withDensity fun x ↦ ENNReal.ofReal (q x) := by
      rw [← hlaw, show (fun p : (ℤ → ℝ) × (Fin m → ℝ) ↦ Y p.1) = Y ∘ Prod.fst from rfl,
        ← Measure.map_map hYm measurable_fst]
      congr 1
      exact Measure.map_fst_prod.trans (by simp)
    have hZP : (P.prod ν).map (fun p ↦ p.2) = volume.withDensity fun x ↦ ENNReal.ofReal (φ x) := by
      rw [hφ, ← whiteNoise_eq_withDensity_whiteNoiseDensity (n := m) hN]
      exact Measure.map_snd_prod.trans (by rw [measure_univ, one_smul])
    exact map_add_eq_withDensity_convDensity (hYm.comp measurable_fst) measurable_snd
      (indepFun_prod hYm measurable_id) hq.1 hφd.1 hq.2.1.1.aemeasurable hφd.2.1.1.aemeasurable
      hYP hZP
  -- Gibbs' inequality
  have hYs : Measurable fun p : (ℤ → ℝ) × (Fin m → ℝ) ↦ Y p.1 + p.2 :=
    (hYm.comp measurable_fst).add measurable_snd
  have hlogm : Measurable fun u ↦ log (M u) := hMm.log
  have hbound : ∀ u, |log (M u)| ≤ _ := abs_log_mixtureDensity_le (β := P) hN hIm
    (fun ω i ↦ abs_innerOut_le ha ω i)
  have hOb : ∀ ω (i : Fin m), |outerOut a m ω i| ≤ √(4 * a ^ 2) := fun ω i ↦ abs_le_sqrt
    ((Finset.single_le_sum (f := fun i ↦ outerOut a m ω i ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i)).trans (sum_sq_outerOut_le ha ω))
  have hi1 : Integrable (fun p : (ℤ → ℝ) × (Fin m → ℝ) ↦ log (M (Y p.1 + p.2))) (P.prod ν) := by
    refine integrable_comp_add_noise (e := id) hN hYm (K := √(4 * a ^ 2) + a) (fun ω i ↦ ?_)
      hlogm hbound
    rw [hYe]
    exact (abs_add_le _ _).trans (add_le_add (hOb ω i) (abs_innerOut_le ha ω i))
  have hrm := hrd.2.1.1.aemeasurable
  have hi2 : Integrable fun u ↦ r u * log (M u) := by
    rw [← integrable_withDensity_ofReal_iff hrm hrd.1, ← hrlaw,
      integrable_map_measure hlogm.aestronglyMeasurable hYs.aemeasurable]
    exact hi1
  have h2 := diffEntropy_le_neg_integral_mul_log hrd (isProbDensity_mixtureDensity (ρ := P) hIm hN)
    (ae_of_all _ fun u h ↦ absurd h (hMpos u).ne') hri hi2
  rw [← hφ, ← hM, ← integral_withDensity_ofReal hrm hrd.1, ← hrlaw,
    integral_map hYs.aemeasurable hlogm.aestronglyMeasurable, ← integral_neg] at h2
  -- the outer contribution is independent of the inner one
  have hpair := hind.symm.map_prod_eq_prod_map_map hOm.aemeasurable hIm.aemeasurable
  set F : (Fin m → ℝ) × (Fin m → ℝ) → ℝ := fun p ↦ ∫ z, -log (M (p.1 + (p.2 + z))) ∂ν with hF
  have hjoint : Measurable fun x : ((Fin m → ℝ) × (Fin m → ℝ)) × (Fin m → ℝ) ↦
      -log (M (x.1.1 + (x.1.2 + x.2))) :=
    (hlogm.comp ((measurable_fst.comp measurable_fst).add
      ((measurable_snd.comp measurable_fst).add measurable_snd))).neg
  have hFm : Measurable F := hjoint.stronglyMeasurable.integral_prod_right.measurable
  have h3 : ∫ p, -log (M (Y p.1 + p.2)) ∂(P.prod ν) =
      ∫ ω, F (outerOut a m ω, innerOut a m ω) ∂P := by
    have hi1' : Integrable (fun p : (ℤ → ℝ) × (Fin m → ℝ) ↦ -log (M (Y p.1 + p.2)))
      (P.prod ν) := hi1.neg
    rw [integral_prod _ hi1']
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [hF, hYe, add_assoc]
  have hFi : Integrable (fun ω ↦ F (outerOut a m ω, innerOut a m ω)) P := by
    refine hi1.neg.integral_prod_left.congr (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.neg_apply, hF, hYe, add_assoc]
  have hpm : Measurable fun ω ↦ (outerOut a m ω, innerOut a m ω) := hOm.prodMk hIm
  have hFi' : Integrable F ((P.map (outerOut a m)).prod (P.map (innerOut a m))) := by
    rw [← hpair, integrable_map_measure hFm.aestronglyMeasurable hpm.aemeasurable]; exact hFi
  have hO : IsProbabilityMeasure (P.map (outerOut a m)) :=
    (Measure.isProbabilityMeasure_map_iff hOm.aemeasurable).2 inferInstance
  have h4 : ∫ ω, F (outerOut a m ω, innerOut a m ω) ∂P =
      ∫ x, ∫ y, F (x, y) ∂(P.map (innerOut a m)) ∂(P.map (outerOut a m)) := by
    rw [← integral_map (f := F) hpm.aemeasurable hFm.aestronglyMeasurable, hpair,
      integral_prod _ hFi']
  have h5 : (fun x ↦ ∫ y, F (x, y) ∂(P.map (innerOut a m))) ≤ᵐ[P.map (outerOut a m)]
      fun _ ↦ diffEntropy M + 4 * a ^ 2 / (2 * N) := by
    have hx : ∀ᵐ x ∂(P.map (outerOut a m)), ∑ i, x i ^ 2 ≤ 4 * a ^ 2 := by
      rw [ae_map_iff hOm.aemeasurable (measurableSet_le (Continuous.measurable (by fun_prop))
        measurable_const)]
      exact ae_of_all _ fun ω ↦ sum_sq_outerOut_le ha ω
    filter_upwards [hx] with x hx
    have h6 := integral_neg_log_mixtureDensity_add_le (β := P) hN hIm
      (fun ω i ↦ abs_innerOut_le ha ω i) x
    rw [integral_prod _ (integrable_log_mixtureDensity_add (β := P) hN hIm
      (fun ω i ↦ abs_innerOut_le ha ω i) x)] at h6
    have hFx : Measurable fun y ↦ F (x, y) := hFm.comp measurable_prodMk_left
    rw [integral_map hIm.aemeasurable hFx.aestronglyMeasurable]
    refine h6.trans ?_
    gcongr
  have h7 := integral_mono_ae hFi'.integral_prod_left
    (integrable_const (diffEntropy M + 4 * a ^ 2 / (2 * N))) h5
  rw [integral_const, probReal_univ, one_smul, ← h4, ← h3] at h7
  exact h1.trans (h2.trans h7)

end Ensemble

section Capacity

variable {W S N : ℝ}

/-- The capacity of `n = m + 2G` samples: the block `[G, G + m)` of input samples is uniform and
independent, the others are `0`. -/
private theorem le_channelCapacity_uniform {a : ℝ} (ha : 0 < a) (hN : 0 < N) (hS : 0 ≤ S) {G : ℕ}
    (haS : a * (1 + 2 / √(G + 1)) ≤ √S) (m n : ℕ) (hn : n = m + 2 * G) :
    ENNReal.ofReal (diffEntropy (mixtureDensity (whiteNoiseDensity N) (innerOut a m)
        (uniformSequence a)) - diffEntropy (whiteNoiseDensity (n := m) N)) ≤
      channelCapacity (additiveNoiseKernel (whiteNoise n N)) (peakConstraint W S n) := by
  have hP := isProbabilityMeasure_uniformSequence ha
  set enc : (Fin 1 → ℤ → ℝ) → Fin n → ℝ := fun x j ↦ ∑ k ∈ Finset.Ico (G : ℤ) (G + m),
    uniformSample a (k - G) (x 0) * trianglePulse ((j : ℕ) - k) with henc
  have hencm : Measurable enc := Measurable.of_eval fun j ↦ Finset.measurable_fun_sum _ fun k _ ↦
    ((measurable_uniformSample a _).comp (measurable_pi_apply 0)).mul_const _
  have hmem : (Measure.pi fun _ : Fin 1 ↦ uniformSequence a).map enc ∈ peakConstraint W S n := by
    refine ⟨(Measure.isProbabilityMeasure_map_iff hencm.aemeasurable).2 inferInstance, ?_⟩
    have hset : MeasurableSet {y : Fin n → ℝ | ∀ u : ℝ,
        (∑ k : Fin n, y k * sinc (π * (2 * W * u - (k : ℕ)))) ^ 2 ≤ S} := by
      rw [Set.ofPred_forall]
      exact (isClosed_iInter fun u ↦ isClosed_le (by fun_prop) continuous_const).measurableSet
    rw [ae_map_iff hencm.aemeasurable hset]
    refine ae_of_all _ fun x u ↦ ?_
    have h := abs_sum_trianglePulse_sinc_le (n := n) (G := G) (a := a)
      (x := fun k ↦ uniformSample a (k - G) (x 0)) (K := Finset.Ico (G : ℤ) (G + m))
      (fun k ↦ abs_clamp_le ha _) (fun k hk ↦ by rw [Finset.mem_Ico] at hk; omega) (2 * W * u)
    rw [← sq_abs, ← sq_sqrt hS]
    exact pow_le_pow_left₀ (abs_nonneg _) (h.trans haS) 2
  refine le_trans ?_ (le_biSup (fun μ ↦ mutualInfoMeasure (μ ⊗ₘ additiveNoiseKernel
    (whiteNoise n N))) hmem)
  have h := le_mutualInfoMeasure_blocks (q := 1) (β := uniformSequence a) hN
    (measurable_innerOut a m) (fun ω i ↦ abs_innerOut_le ha ω i) hencm
    (e := fun _ i ↦ (⟨G + i, by have := i.2; omega⟩ : Fin n))
    (fun _ i j h ↦ Fin.ext (by simpa using h)) (R := fun _ _ _ ↦ 0) (fun x b i ↦ ?_)
    (fun _ _ _ ↦ rfl) (E := 0) (fun _ _ ↦ by simp)
  · simpa using h
  · rw [Subsingleton.elim b 0, add_zero, henc, innerOut]
    refine Finset.sum_bij' (fun k _ ↦ k - G) (fun k _ ↦ k + G) ?_ ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
    · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
    · intro k _; ring
    · intro k _; ring
    · intro k _; congr 2; push_cast; ring

/-- The lower bound for the amplitude `√(θ S)`, with `θ < 1`. -/
private theorem le_capacityPerTimeLiminf_of_lt_one (hW : 0 < W) (hS : 0 < S) (hN : 0 < N) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ENNReal.ofReal (W * log (2 / (π * exp 1 ^ 3) * (θ * S / N))) ≤
      capacityPerTimeLiminf (fun n ↦ additiveNoiseKernel (whiteNoise n N))
        (fun n ↦ peakConstraint W S n) W := by
  set a := √(θ * S) with ha'
  have ha : 0 < a := sqrt_pos.2 (by positivity)
  have hP := isProbabilityMeasure_uniformSequence ha
  -- the length of the guard intervals
  have hcast : Tendsto (fun G : ℕ ↦ √((G : ℝ) + 1)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hG : Tendsto (fun G : ℕ ↦ √θ * (1 + 2 / √((G : ℝ) + 1))) atTop (𝓝 (√θ * (1 + 0))) :=
    ((tendsto_const_nhds.div_atTop hcast).const_add 1).const_mul _
  have hsθ : √θ * (1 + 0) < 1 := by
    rw [add_zero, mul_one]; exact (sqrt_lt' one_pos).2 (by simpa using hθ1)
  obtain ⟨G, hG⟩ := (hG.eventually (gt_mem_nhds hsθ)).exists
  have hamp : a * (1 + 2 / √((G : ℝ) + 1)) ≤ √S := by
    rw [ha', sqrt_mul hθ0.le]
    calc √θ * √S * (1 + 2 / √((G : ℝ) + 1)) = √θ * (1 + 2 / √((G : ℝ) + 1)) * √S := by ring
      _ ≤ 1 * √S := by gcongr
      _ = √S := one_mul _
  -- the entropy of the output
  obtain ⟨q, hq, hqd, hq₂, hqi⟩ := exists_hasBlockDensities_filterSeq ha
  have hre : (fun j ↦ (filterCoeff 1 (fun f ↦ (triangleGain 1 f : ℂ)) j).re) = trianglePulse := by
    funext j; rw [filterCoeff_triangleGain one_pos, Complex.ofReal_re]
  have hrate := hasDiffEntropyRate_filterSeq_triangle one_pos ha (measurable_uniformSample a)
    (iIndepFun_uniformSample ha) (hasLaw_uniformSample ha) (by rw [hre]; exact hq) hqi
  -- the bounds for the blocks
  set c := 1 / 2 * log (2 * π * N) + 1 / 2 with hc
  set b : ℕ → ℝ := fun n ↦ diffEntropy (q (n - 2 * G)) - 4 * a ^ 2 / (2 * N) -
    ((n - 2 * G : ℕ) : ℝ) * c with hb
  have hcap : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (b n) ≤
      channelCapacity (additiveNoiseKernel (whiteNoise n N)) (peakConstraint W S n) := by
    filter_upwards [eventually_gt_atTop (2 * G)] with n hn
    refine le_trans (ENNReal.ofReal_le_ofReal ?_)
      (le_channelCapacity_uniform ha hN hS.le hamp (n - 2 * G) n (by omega))
    have h1 := diffEntropy_output_le ha hN (m := n - 2 * G) (by omega) (hqd _) (hq _).2.2 (hq₂ _)
      (hqi _)
    rw [(diffEntropy_whiteNoiseDensity hN).2]
    simp only [hb, hc]
    linarith
  have hlim : Tendsto (fun n : ℕ ↦ b n / n) atTop (𝓝 (log (2 * a) - 1 - c)) := by
    have hsub : Tendsto (fun n : ℕ ↦ n - 2 * G) atTop atTop := tendsto_sub_atTop_nat _
    have h1 := (hrate.comp hsub).sub_const c
    have h2 : Tendsto (fun n : ℕ ↦ (((n - 2 * G : ℕ) : ℝ)) / n) atTop (𝓝 1) := by
      have h3 : Tendsto (fun n : ℕ ↦ 1 - (2 * G : ℝ) / n) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [sub_zero] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop (2 * G)] with n hn
      have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      rw [Nat.cast_sub hn.le]; push_cast; field_simp
    have h4 : Tendsto (fun n : ℕ ↦ 4 * a ^ 2 / (2 * N) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h5 := (h1.mul h2).sub h4
    rw [mul_one, sub_zero] at h5
    refine h5.congr' ?_
    filter_upwards [eventually_gt_atTop (2 * G)] with n hn
    have h6 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have h7 : ((n - 2 * G : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - 2 * G ≠ 0)
    simp only [Function.comp_apply, hb]
    field_simp
    ring
  refine le_trans (le_of_eq ?_) (le_capacityPerTimeLiminf
    (κ := fun n ↦ additiveNoiseKernel (whiteNoise n N)) (S := fun n ↦ peakConstraint W S n)
    hW hlim hcap)
  congr 1
  have h1 : log (2 * a) = 1 / 2 * log (4 * (θ * S)) := by
    rw [show 4 * (θ * S) = (2 * a) ^ 2 by rw [mul_pow, ha', sq_sqrt (by positivity)]; norm_num,
      log_pow]
    push_cast; ring
  have h2 : 2 / (π * exp 1 ^ 3) * (θ * S / N) = 4 * (θ * S) / (2 * π * N * exp 1 ^ 3) := by
    field_simp; ring
  rw [h2, log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity)
    (x := 2 * π * N), log_pow, log_exp, h1, hc]
  push_cast; ring

/-- In white Gaussian noise of power `N`, the capacity per unit of time under the peak power `S` is
at least `W log ((2 / πe³) (S / N))`. -/
theorem le_capacityPerTimeLiminf_peakConstraint (hW : 0 < W) (hS : 0 < S) (hN : 0 < N) :
    ENNReal.ofReal (W * log (2 / (π * exp 1 ^ 3) * (S / N))) ≤
      capacityPerTimeLiminf (fun n ↦ additiveNoiseKernel (whiteNoise n N))
        (fun n ↦ peakConstraint W S n) W := by
  have hlim : Tendsto (fun θ : ℝ ↦
      ENNReal.ofReal (W * log (2 / (π * exp 1 ^ 3) * (θ * S / N)))) (𝓝[<] 1)
      (𝓝 (ENNReal.ofReal (W * log (2 / (π * exp 1 ^ 3) * (1 * S / N))))) := by
    refine ENNReal.tendsto_ofReal (Tendsto.mono_left ?_ nhdsWithin_le_nhds)
    refine ContinuousAt.tendsto (ContinuousAt.mul continuousAt_const
      (ContinuousAt.log (by fun_prop) (by positivity)))
  rw [one_mul] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with θ hθ
  exact le_capacityPerTimeLiminf_of_lt_one hW hS hN hθ.1 hθ.2

end Capacity

end InformationTheory
