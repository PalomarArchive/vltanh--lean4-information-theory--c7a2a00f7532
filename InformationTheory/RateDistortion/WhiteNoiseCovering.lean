module

public import InformationTheory.RateDistortion.DimensionRate
public import InformationTheory.RateDistortion.GaussianCovering
public import InformationTheory.RateDistortion.WhiteNoiseWindow

/-! # Covering band limited white noise

Let `f` be white Gaussian noise of the band `W` and power `Q`, and `0 < ε² < Q`. For the root mean
square discrepancy over the time `T`, the least number of functions of the ensemble within `ε` of
which lie all its functions apart from a set of measure `δ ∈ (0, 1)` is
`exp (T (W log (Q / ε²) + o(1)))`.

* Upper bound (`eventually_exists_whiteNoise_covering`): the `2WT + O(1)` coefficients of the pulses
  near `[0, T]` are covered by balls (`eventually_exists_gaussian_covering`); the other pulses
  contribute little to the discrepancy.
* Lower bound (`eventually_le_card_whiteNoise_covering`): if `f` is within `ε` of a function `g`,
  the coefficients of the pulses well inside `[0, T]` are, by Bessel's inequality, in a ball of
  squared radius about `2WT ε²` around the numbers `2W ∫₀ᵀ g sₖ`, and the typical values in such a
  ball have a total probability about `(ε² / Q)^{WT}`.

## Main statements

* `InformationTheory.eventually_exists_whiteNoise_covering`
* `InformationTheory.eventually_le_card_whiteNoise_covering`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal

namespace InformationTheory

/-- Minkowski's inequality for finite sums, for bounds of the two terms. -/
theorem sum_add_sq_le_sq {ι : Type*} (s : Finset ι) (u v : ι → ℝ) {A B : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hu : ∑ i ∈ s, u i ^ 2 ≤ A ^ 2) (hv : ∑ i ∈ s, v i ^ 2 ≤ B ^ 2) :
    ∑ i ∈ s, (u i + v i) ^ 2 ≤ (A + B) ^ 2 := by
  have h1 : (∑ i ∈ s, u i * v i) ^ 2 ≤ (A * B) ^ 2 := by
    calc (∑ i ∈ s, u i * v i) ^ 2 ≤ (∑ i ∈ s, u i ^ 2) * ∑ i ∈ s, v i ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq s u v
      _ ≤ A ^ 2 * B ^ 2 := mul_le_mul hu hv (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  have h2 : ∑ i ∈ s, u i * v i ≤ A * B :=
    (le_abs_self _).trans (abs_le_of_sq_le_sq h1 (mul_nonneg hA hB))
  have h3 : ∑ i ∈ s, (u i + v i) ^ 2 =
      ∑ i ∈ s, u i ^ 2 + 2 * ∑ i ∈ s, u i * v i + ∑ i ∈ s, v i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h3]
  nlinarith

/-- The integral of the square is at most `r²` when the `L²` norm is at most `r`. -/
theorem lintegral_sq_le_iff_eLpNorm_le {ν : Measure ℝ} {h : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hh : Measurable h) :
    ∫⁻ t, ENNReal.ofReal (h t ^ 2) ∂ν ≤ ENNReal.ofReal (r ^ 2) ↔
      eLpNorm h 2 ν ≤ ENNReal.ofReal r := by
  have h1 : eLpNorm h 2 ν = (∫⁻ t, ENNReal.ofReal (h t ^ 2) ∂ν) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hh.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    congr 1
    refine lintegral_congr fun t ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      Real.norm_eq_abs]
    congr 1
    rw [Real.rpow_ofNat, sq_abs]
  have h2 : ENNReal.ofReal r = ENNReal.ofReal (r ^ 2) ^ (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg r) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq hr]
  rw [h1, h2, ENNReal.rpow_le_rpow_iff (by norm_num)]

/-- The root mean square discrepancy is at most `ε` when the `L²` norm of the difference on `(0, T]`
is at most `√T ε`. -/
theorem rmsDistance_le_iff_eLpNorm {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε : 0 ≤ ε) {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    rmsDistance T f g ≤ ENNReal.ofReal ε ↔
      eLpNorm (fun t ↦ f t - g t) 2 (volume.restrict (Set.Ioc 0 T)) ≤ ENNReal.ofReal (√T * ε) := by
  have hm : Measurable fun t ↦ f t - g t := hf.sub hg
  rw [rmsDistance_le_iff hT hε, ← lintegral_sq_le_iff_eLpNorm_le (by positivity) hm, mul_pow,
    Real.sq_sqrt hT.le]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W Q : ℝ}
  {a : ℤ → Ω → ℝ}

omit [MeasurableSpace Ω] in
/-- The sum over a window of successive pulses, as a sum over `Fin m`. -/
theorem sum_Icc_window (p : ℤ) (m : ℕ) (g : ℤ → ℝ) :
    ∑ k ∈ Finset.Icc p (p + m - 1), g k = ∑ i : Fin m, g (p + (i : ℕ)) := by
  symm
  refine Finset.sum_bij (fun i _ ↦ p + ((i : ℕ) : ℤ)) (fun i _ ↦ ?_) (fun i _ j _ h ↦ ?_)
    (fun k hk ↦ ?_) fun _ _ ↦ rfl
  · have := i.2
    rw [Finset.mem_Icc]
    constructor <;> omega
  · simpa [Fin.ext_iff] using h
  · rw [Finset.mem_Icc] at hk
    exact ⟨⟨(k - p).toNat, by omega⟩, Finset.mem_univ _, by simp only; omega⟩

omit [MeasurableSpace Ω] in
/-- The `L²` norm on `(0, T]` of the difference of two window sums is at most the `ℓ²` distance of
their coefficients over `√(2W)`. -/
theorem eLpNorm_windowSum_sub_le (hW : 0 < W) (a : ℤ → Ω → ℝ) (p : ℤ) (m : ℕ) (T : ℝ) (α β : Ω)
    {r : ℝ} (hr : 0 ≤ r)
    (h : ∑ i : Fin m, (a (p + (i : ℕ)) α - a (p + (i : ℕ)) β) ^ 2 ≤ 2 * W * r ^ 2) :
    eLpNorm (fun t ↦ windowSum W a (Finset.Icc p (p + m - 1)) α t -
      windowSum W a (Finset.Icc p (p + m - 1)) β t) 2 (volume.restrict (Set.Ioc 0 T)) ≤
        ENNReal.ofReal r := by
  set K := Finset.Icc p (p + m - 1) with hK
  have hL := (memLp_windowSum hW a K α).sub (memLp_windowSum hW a K β)
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
  have hm : Measurable fun t ↦ windowSum W a K α t - windowSum W a K β t :=
    ((continuous_windowSum a K α).sub (continuous_windowSum a K β)).measurable
  rw [← lintegral_sq_le_iff_eLpNorm_le hr hm]
  have h1 : (fun t ↦ (windowSum W a K α t - windowSum W a K β t) ^ 2) = fun t ↦
      (∑ k ∈ K, (a k α - a k β) * sinc (π * (2 * W * t - k))) ^ 2 := by
    funext t
    rw [windowSum, windowSum, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [sincPulse]; ring
  have h2 := integral_sum_sinc_sq hW K fun k ↦ a k α - a k β
  rw [← h1] at h2
  have h3 : Integrable fun t ↦ (windowSum W a K α t - windowSum W a K β t) ^ 2 := hL.integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal h3 (Eventually.of_forall fun _ ↦ sq_nonneg _), h2]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ (by positivity), hK, sum_Icc_window]
  linarith

/-- The number of pulses in a window that exceeds `[0, T]` by a fixed number of pulses is about
`2WT`. -/
private theorem tendsto_window_div (hW : 0 < W) (b : ℕ) :
    Tendsto (fun T : ℝ ↦ ((⌈2 * W * T⌉₊ + b : ℕ) : ℝ) / T) atTop (𝓝 (2 * W)) ∧
      Tendsto (fun T : ℝ ↦ ⌈2 * W * T⌉₊ + b) atTop atTop := by
  have h2W : 0 < 2 * W := by positivity
  constructor
  · have h1 : Tendsto (fun T : ℝ ↦ (⌈2 * W * T⌉₊ : ℝ) / T) atTop (𝓝 (2 * W)) :=
      tendsto_nat_ceil_mul_div_atTop h2W.le
    have h2 : Tendsto (fun T : ℝ ↦ (b : ℝ) / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine ((h1.add h2).congr fun T ↦ ?_).trans (by rw [add_zero])
    push_cast
    ring
  · exact tendsto_atTop_mono (fun T ↦ Nat.le_add_right _ _)
      (tendsto_nat_ceil_atTop.comp (tendsto_id.const_mul_atTop h2W))

/-- **Covering band limited white noise.** For `0 < ε² < Q`, `δ > 0` and `θ > 0`, for every large
`T` there are at most `exp (T (W log (Q / ε²) + θ))` functions of the ensemble such that all its
functions apart from a set of measure at most `δ` are within the root mean square distance `ε` of
one of them over the time `T`. -/
theorem eventually_exists_whiteNoise_covering (hW : 0 < W) (ha : ∀ n, Measurable (a n))
    (hind : iIndepFun a P) (hlaw : ∀ n, HasLaw (a n) (gaussianReal 0 Q.toNNReal) P) {ε δ θ : ℝ}
    (hε : 0 < ε) (hεQ : ε ^ 2 < Q) (hδ : 0 < δ) (hθ : 0 < θ) :
    ∀ᶠ T : ℝ in atTop, ∃ s : Finset Ω,
      P {β | ∀ α ∈ s, ENNReal.ofReal ε < rmsDistance T (sincSeries W fun n ↦ a n α)
        (sincSeries W fun n ↦ a n β)} ≤ ENNReal.ofReal δ ∧
      (s.card : ℝ) ≤ exp (T * (W * log (Q / ε ^ 2) + θ)) := by
  classical
  have hε2 : 0 < ε ^ 2 := by positivity
  have hQ : 0 < Q := hε2.trans hεQ
  have h2W : 0 < 2 * W := by positivity
  -- a squared radius `D < ε²` with nearly the same exponent
  obtain ⟨D, hD, hDε, hDlog⟩ : ∃ D, 0 < D ∧ D < ε ^ 2 ∧
      W * log (Q / D) < W * log (Q / ε ^ 2) + θ / 2 := by
    have hc : ContinuousAt (fun D : ℝ ↦ W * log (Q / D)) (ε ^ 2) :=
      ((continuousAt_const.div continuousAt_id hε2.ne').log (div_pos hQ hε2).ne').const_mul _
    have h1 : ∀ᶠ D in 𝓝[<] (ε ^ 2), W * log (Q / D) < W * log (Q / ε ^ 2) + θ / 2 :=
      (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const (by linarith)
    obtain ⟨D, h2, h3⟩ := (h1.and (Ioo_mem_nhdsLT hε2)).exists
    exact ⟨D, h3.1, h3.2, h2⟩
  have hDQ : D < Q := hDε.trans hεQ
  -- a tolerance
  obtain ⟨η, hη, hη1, hη2, hη3⟩ : ∃ η > 0, √(1 + η) * (√(D + η) + √η) + 2 * √η ≤ ε ∧
      (1 + η) * (2 * W) * (1 / 2 * log (Q / D) + η) ≤ W * log (Q / ε ^ 2) + θ ∧ 2 * η ≤ δ := by
    have hc1 : Continuous fun η : ℝ ↦ √(1 + η) * (√(D + η) + √η) + 2 * √η := by fun_prop
    have hc2 : Continuous fun η : ℝ ↦ (1 + η) * (2 * W) * (1 / 2 * log (Q / D) + η) := by fun_prop
    have h1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), √(1 + η) * (√(D + η) + √η) + 2 * √η < ε := by
      refine ((hc1.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_lt_const ?_
      simp only [add_zero, sqrt_one, sqrt_zero, one_mul, mul_zero]
      exact (Real.sqrt_lt' hε).2 hDε
    have h2 : ∀ᶠ η in 𝓝[>] (0 : ℝ),
        (1 + η) * (2 * W) * (1 / 2 * log (Q / D) + η) < W * log (Q / ε ^ 2) + θ := by
      refine ((hc2.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_lt_const ?_
      have h3 : (1 + 0) * (2 * W) * (1 / 2 * log (Q / D) + 0) = W * log (Q / D) := by ring
      rw [h3]; linarith
    obtain ⟨η, ⟨h3, h4⟩, h5⟩ := ((h1.and h2).and
      (Ioo_mem_nhdsGT (by positivity : 0 < δ / 2))).exists
    exact ⟨η, h5.1, h3.le, h4.le, by linarith [h5.2]⟩
  -- the margin of the window
  obtain ⟨L, hL1, hL2, hL3⟩ : ∃ L : ℕ, (1 : ℝ) ≤ L ∧ Q / L ≤ η ^ 2 ∧ 2 * (Q / L) ≤ η := by
    obtain ⟨L, hL⟩ := exists_nat_ge (max 1 (max (Q / η ^ 2) (2 * Q / η)))
    have h1 : (1 : ℝ) ≤ L := (le_max_left _ _).trans hL
    have h2 : Q / η ^ 2 ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
    have h3 : 2 * Q / η ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
    have hL0 : (0 : ℝ) < L := by linarith
    refine ⟨L, h1, ?_, ?_⟩
    · rw [div_le_iff₀ hL0]
      rw [div_le_iff₀ (by positivity)] at h2
      linarith
    · rw [← mul_div_assoc, div_le_iff₀ hL0]
      rw [div_le_iff₀ hη] at h3
      linarith
  have hL0 : (0 : ℝ) < L := by linarith
  obtain ⟨hlim1, hlim2⟩ := tendsto_window_div hW (2 * L + 1)
  filter_upwards [eventually_gt_atTop 0,
    hlim2.eventually (eventually_exists_gaussian_covering hD hDQ hη),
    hlim1.eventually_le_const (by nlinarith : 2 * W < (1 + η) * (2 * W))] with T hT hcov hmT
  set m := ⌈2 * W * T⌉₊ + (2 * L + 1) with hm
  have hm0 : (0 : ℝ) < m := by rw [hm]; positivity
  have hmT' : (m : ℝ) ≤ (1 + η) * (2 * W) * T := (div_le_iff₀ hT).1 hmT
  obtain ⟨M, c, hM, hc⟩ := hcov
  set p : ℤ := -(L : ℤ) with hp
  set K := Finset.Icc p (p + m - 1) with hK
  have hpL : (p : ℝ) + L ≤ 0 := by rw [hp]; push_cast; linarith
  have hqL : 2 * W * T ≤ ((p + m - 1 : ℤ) : ℝ) - L := by
    have : ((p + m - 1 : ℤ) : ℝ) - L = ⌈2 * W * T⌉₊ := by rw [hp, hm]; push_cast; ring
    rw [this]
    exact Nat.le_ceil _
  have hQTL : 0 < Q * T / L := by positivity
  -- functions of the ensemble with coefficients near the chosen points
  choose α hα1 hα2 using fun j : Fin M ↦ exists_windowSum_near hW hQ ha hind hlaw hL1 hT hpL hqL
    (c j) (mul_pos hm0 hη)
  have hαT : ENNReal.ofReal (2 * (Q * T / L)) ≤ ENNReal.ofReal (T * η) := by
    refine ENNReal.ofReal_le_ofReal ?_
    calc 2 * (Q * T / L) = T * (2 * (Q / L)) := by ring
      _ ≤ T * η := by gcongr
  refine ⟨Finset.univ.image α, ?_, ?_⟩
  swap
  · calc ((Finset.univ.image α).card : ℝ) ≤ M := by
          exact_mod_cast Finset.card_image_le.trans (by simp)
      _ ≤ exp (m * (1 / 2 * log (Q / D) + η)) := hM
      _ ≤ exp (T * (W * log (Q / ε ^ 2) + θ)) := by
          refine exp_le_exp.2 ?_
          have h1 : 0 ≤ 1 / 2 * log (Q / D) + η := by
            have := log_pos ((one_lt_div hD).2 hDQ); positivity
          calc m * (1 / 2 * log (Q / D) + η)
              ≤ (1 + η) * (2 * W) * T * (1 / 2 * log (Q / D) + η) := by gcongr
            _ = T * ((1 + η) * (2 * W) * (1 / 2 * log (Q / D) + η)) := by ring
            _ ≤ _ := by gcongr
  -- the functions that are not covered
  have hXm : Measurable fun ω (i : Fin m) ↦ a (p + (i : ℕ)) ω := Measurable.of_eval fun i ↦ ha _
  set B₁ : Set Ω := {β | ∀ j, m * (D + η) < ∑ i : Fin m, (a (p + (i : ℕ)) β - c j i) ^ 2} with hB₁
  set B₂ : Set Ω := {β | ENNReal.ofReal (T * η) ≤ windowError W a K T β} with hB₂
  have hP₁ : P B₁ ≤ ENNReal.ofReal η := by
    have hU : MeasurableSet {x : Fin m → ℝ | ∀ j, m * (D + η) < ∑ i, (x i - c j i) ^ 2} := by
      have : {x : Fin m → ℝ | ∀ j, m * (D + η) < ∑ i, (x i - c j i) ^ 2} =
          ⋂ j, {x : Fin m → ℝ | m * (D + η) < ∑ i, (x i - c j i) ^ 2} := by ext x; simp
      rw [this]
      exact MeasurableSet.iInter fun j ↦ measurableSet_lt measurable_const
        (by fun_prop : Measurable fun x : Fin m → ℝ ↦ ∑ i, (x i - c j i) ^ 2)
    rw [← map_coeff_eq_whiteNoise ha hind hlaw p m, Measure.map_apply hXm hU] at hc
    exact hc
  have hP₂ : P B₂ ≤ ENNReal.ofReal η := by
    have h1 := mul_meas_ge_le_lintegral (μ := P) (measurable_windowError (W := W) ha K T)
      (ENNReal.ofReal (T * η))
    have h2 := h1.trans (lintegral_windowError_le hW hQ ha hind hlaw hL1 hpL hqL)
    have hTη : ENNReal.ofReal (T * η) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hTη) (Or.inl ENNReal.ofReal_ne_top)] at h2
    refine h2.trans ?_
    rw [← ENNReal.ofReal_div_of_pos (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ (by positivity)]
    calc Q * T / L = T * (Q / L) := by ring
      _ ≤ T * η ^ 2 := by gcongr
      _ = η * (T * η) := by ring
  have hbad : {β | ∀ α' ∈ Finset.univ.image α, ENNReal.ofReal ε <
      rmsDistance T (sincSeries W fun n ↦ a n α') (sincSeries W fun n ↦ a n β)} ⊆ B₁ ∪ B₂ := by
    intro β hβ
    by_contra h
    rw [Set.mem_union, not_or] at h
    obtain ⟨h1, h2⟩ := h
    simp only [hB₁, Set.mem_ofPred_eq, not_forall, not_lt] at h1
    simp only [hB₂, Set.mem_ofPred_eq, not_le] at h2
    obtain ⟨j, hj⟩ := h1
    refine absurd (hβ (α j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))) (not_lt.2 ?_)
    have hfα := measurable_sincSeries (W := W) fun n ↦ a n (α j)
    have hfβ := measurable_sincSeries (W := W) fun n ↦ a n β
    rw [rmsDistance_le_iff_eLpNorm hT hε.le hfα hfβ]
    -- the three parts of the difference
    set ν := volume.restrict (Set.Ioc 0 T) with hν
    set Sα := windowSum W a K (α j) with hSα
    set Sβ := windowSum W a K β with hSβ
    have hSαm : Measurable Sα := (continuous_windowSum a K (α j)).measurable
    have hSβm : Measurable Sβ := (continuous_windowSum a K β).measurable
    have d1 : Measurable fun t ↦ sincSeries W (fun n ↦ a n (α j)) t - Sα t := hfα.sub hSαm
    have d2 : Measurable fun t ↦ sincSeries W (fun n ↦ a n β) t - Sβ t := hfβ.sub hSβm
    have d3 : Measurable fun t ↦ Sα t - Sβ t := hSαm.sub hSβm
    have hsq : (√(T * η)) ^ 2 = T * η := Real.sq_sqrt (by positivity)
    have e1 : eLpNorm (fun t ↦ sincSeries W (fun n ↦ a n (α j)) t - Sα t) 2 ν ≤
        ENNReal.ofReal √(T * η) := by
      rw [← lintegral_sq_le_iff_eLpNorm_le (Real.sqrt_nonneg _) d1, hsq]
      exact (hα2 j).trans hαT
    have e2 : eLpNorm (fun t ↦ sincSeries W (fun n ↦ a n β) t - Sβ t) 2 ν ≤
        ENNReal.ofReal √(T * η) := by
      rw [← lintegral_sq_le_iff_eLpNorm_le (Real.sqrt_nonneg _) d2, hsq]
      exact h2.le
    set r := √T * (√(1 + η) * (√(D + η) + √η)) with hr
    have hr0 : 0 ≤ r := by positivity
    have e3 : eLpNorm (fun t ↦ Sα t - Sβ t) 2 ν ≤ ENNReal.ofReal r := by
      refine eLpNorm_windowSum_sub_le hW a p m T (α j) β hr0 ?_
      have h3 := sum_add_sq_le_sq Finset.univ
        (fun i : Fin m ↦ a (p + (i : ℕ)) (α j) - c j i)
        (fun i : Fin m ↦ -(a (p + (i : ℕ)) β - c j i)) (A := √(m * η)) (B := √(m * (D + η)))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        (by rw [Real.sq_sqrt (by positivity)]; exact (hα1 j).le)
        (by rw [Real.sq_sqrt (by positivity)]; simpa only [neg_sq] using hj)
      have h4 : ∀ i : Fin m, a (p + (i : ℕ)) (α j) - c j i + -(a (p + (i : ℕ)) β - c j i) =
          a (p + (i : ℕ)) (α j) - a (p + (i : ℕ)) β := fun i ↦ by ring
      simp only [h4] at h3
      refine h3.trans ?_
      have h5 : (√(m * η) + √(m * (D + η))) ^ 2 = m * (√(D + η) + √η) ^ 2 := by
        rw [Real.sqrt_mul hm0.le, Real.sqrt_mul hm0.le, ← mul_add, mul_pow, Real.sq_sqrt hm0.le]
        ring
      rw [h5, hr, mul_pow, mul_pow, Real.sq_sqrt hT.le, Real.sq_sqrt (by positivity)]
      calc (m : ℝ) * (√(D + η) + √η) ^ 2 ≤ (1 + η) * (2 * W) * T * (√(D + η) + √η) ^ 2 := by gcongr
        _ = _ := by ring
    have hsplit : (fun t ↦ sincSeries W (fun n ↦ a n (α j)) t - sincSeries W (fun n ↦ a n β) t) =
        (fun t ↦ sincSeries W (fun n ↦ a n (α j)) t - Sα t) + (fun t ↦ Sα t - Sβ t) -
          fun t ↦ sincSeries W (fun n ↦ a n β) t - Sβ t := by
      funext t
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    rw [hsplit]
    calc _ ≤ (ENNReal.ofReal √(T * η) + ENNReal.ofReal r) + ENNReal.ofReal √(T * η) := by
          refine (eLpNorm_sub_le (by norm_num)).trans (add_le_add ?_ e2)
          exact (eLpNorm_add_le (by norm_num)).trans (add_le_add e1 e3)
      _ = ENNReal.ofReal (√T * (√(1 + η) * (√(D + η) + √η) + 2 * √η)) := by
          rw [← ENNReal.ofReal_add (Real.sqrt_nonneg _) hr0,
            ← ENNReal.ofReal_add (by positivity) (Real.sqrt_nonneg _), Real.sqrt_mul hT.le, hr]
          congr 1
          ring
      _ ≤ ENNReal.ofReal (√T * ε) := by gcongr
  calc _ ≤ P (B₁ ∪ B₂) := measure_mono hbad
    _ ≤ ENNReal.ofReal η + ENNReal.ofReal η := (measure_union_le _ _).trans (add_le_add hP₁ hP₂)
    _ = ENNReal.ofReal (2 * η) := by rw [← ENNReal.ofReal_add hη.le hη.le, two_mul]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hη3

omit [MeasurableSpace Ω] in
/-- When a function `g` is near white noise on `(0, T]`, the coefficients of the pulses `k ∈ J` of
the window are near the numbers `2W ∫₀ᵀ g sₖ`: Bessel's inequality, with the leakage of the pulses
outside `(0, T]`. -/
theorem sum_coeff_sub_sq_le (hW : 0 < W) (a : ℤ → Ω → ℝ) {K J : Finset ℤ} (hJ : J ⊆ K) {T : ℝ}
    {ω : Ω} {g : ℝ → ℝ} (hg : Measurable g) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h1 : eLpNorm (fun t ↦ g t - windowSum W a K ω t) 2 (volume.restrict (Set.Ioc 0 T)) ≤
      ENNReal.ofReal r)
    (h2 : ∑ k ∈ J, leakage W a K T k ω ^ 2 ≤ s ^ 2) :
    ∑ k ∈ J, (a k ω - 2 * W * ∫ t in Set.Ioc 0 T, g t * sincPulse W k t) ^ 2 ≤
      (√(2 * W) * r + s) ^ 2 := by
  have h2W : 0 < 2 * W := by positivity
  have hI : MeasurableSet (Set.Ioc (0 : ℝ) T) := measurableSet_Ioc
  set S := windowSum W a K ω with hS
  have hSL : MemLp S 2 volume := memLp_windowSum hW a K ω
  have hdm : Measurable fun t ↦ g t - S t := hg.sub (continuous_windowSum a K ω).measurable
  have hdL : MemLp (fun t ↦ g t - S t) 2 (volume.restrict (Set.Ioc 0 T)) :=
    h1.trans_lt ENNReal.ofReal_lt_top
  have hgL : MemLp g 2 (volume.restrict (Set.Ioc 0 T)) := by
    have := hdL.add (hSL.restrict (Set.Ioc 0 T))
    refine this.ae_eq (Eventually.of_forall fun t ↦ ?_)
    simp
  -- the difference on `(0, T]`, extended by `0`
  set h : ℝ → ℝ := (Set.Ioc 0 T).indicator fun t ↦ g t - S t with hh
  have hhL : MemLp h 2 volume := (memLp_indicator_iff_restrict hI.nullMeasurableSet).2 hdL
  have hbes := sum_sq_integral_mul_sincPulse_le hW hhL J
  have hen : ∫ t, h t ^ 2 ≤ r ^ 2 := by
    have h3 : ∫ t, h t ^ 2 = ∫ t in Set.Ioc 0 T, (g t - S t) ^ 2 := by
      rw [← integral_indicator hI]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      by_cases ht : t ∈ Set.Ioc 0 T
      · simp only [hh, Set.indicator_of_mem ht]
      · simp only [hh, Set.indicator_of_notMem ht]; norm_num
    rw [h3, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hdm.pow_const 2).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (sq_nonneg r)
      ((lintegral_sq_le_iff_eLpNorm_le hr hdm).2 h1)
  -- its products with the pulses
  have hprod : ∀ k ∈ J, 2 * W * ∫ t, h t * sincPulse W k t =
      2 * W * (∫ t in Set.Ioc 0 T, g t * sincPulse W k t) - (a k ω - leakage W a K T k ω) := by
    intro k hk
    have hsL := memLp_sincPulse hW k
    have hi1 : IntegrableOn (fun t ↦ g t * sincPulse W k t) (Set.Ioc 0 T) :=
      hgL.integrable_mul (hsL.restrict _)
    have hi2 : Integrable fun t ↦ S t * sincPulse W k t := hSL.integrable_mul hsL
    have h3 : ∫ t, h t * sincPulse W k t =
        (∫ t in Set.Ioc 0 T, g t * sincPulse W k t) -
          ∫ t in Set.Ioc 0 T, S t * sincPulse W k t := by
      rw [← integral_sub hi1 hi2.integrableOn, ← integral_indicator hI]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      by_cases ht : t ∈ Set.Ioc 0 T
      · simp only [hh, Set.indicator_of_mem ht]; ring
      · simp only [hh, Set.indicator_of_notMem ht, zero_mul]
    have h4 : 2 * W * ∫ t, S t * sincPulse W k t = a k ω := by
      have h5 : (fun t ↦ S t * sincPulse W k t) = fun t ↦
          ∑ j ∈ K, a j ω * (sincPulse W j t * sincPulse W k t) := by
        funext t
        rw [hS, windowSum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have h6 : ∀ j, Integrable fun t ↦ sincPulse W j t * sincPulse W k t := fun j ↦
        (memLp_sincPulse hW j).integrable_mul hsL
      rw [h5, integral_finsetSum _ fun j _ ↦ (h6 j).const_mul _]
      simp only [integral_const_mul, integral_sincPulse_mul hW]
      rw [Finset.sum_eq_single_of_mem k (hJ hk) fun j _ hjk ↦ by rw [ite_eq_right hjk, mul_zero],
        ite_eq_left rfl]
      field_simp
    have h5 : 2 * W * ∫ t in Set.Ioc 0 T, S t * sincPulse W k t = a k ω - leakage W a K T k ω := by
      have h6 := integral_add_compl hI hi2
      rw [leakage, ← h4, ← h6, mul_add]
      ring
    rw [h3, mul_sub, h5]
  have h3 : ∑ k ∈ J, (-(2 * W * ∫ t, h t * sincPulse W k t)) ^ 2 ≤ (√(2 * W) * r) ^ 2 := by
    simp only [neg_sq]
    rw [mul_pow, Real.sq_sqrt h2W.le]
    exact hbes.trans (by gcongr)
  have h4 := sum_add_sq_le_sq J _ (fun k ↦ leakage W a K T k ω) (by positivity) hs h3 h2
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun k hk ↦ ?_)) h4
  rw [hprod k hk]
  ring

/-- **The covering of band limited white noise needs so many functions.** For `0 < ε² < Q`,
`0 < δ < 1` and `θ > 0`, for every large `T`, a finite set of functions of the ensemble such that
all its functions apart from a set of measure at most `δ` are within the root mean square distance
`ε` of one of them over the time `T` has at least `exp (T (W log (Q / ε²) - θ))` elements. -/
theorem eventually_le_card_whiteNoise_covering (hW : 0 < W) (ha : ∀ n, Measurable (a n))
    (hind : iIndepFun a P) (hlaw : ∀ n, HasLaw (a n) (gaussianReal 0 Q.toNNReal) P) {ε δ θ : ℝ}
    (hε : 0 < ε) (hεQ : ε ^ 2 < Q) (hδ0 : 0 < δ) (hδ : δ < 1) (hθ : 0 < θ) :
    ∀ᶠ T : ℝ in atTop, ∀ s : Finset Ω,
      P {β | ∀ α ∈ s, ENNReal.ofReal ε < rmsDistance T (sincSeries W fun n ↦ a n α)
        (sincSeries W fun n ↦ a n β)} ≤ ENNReal.ofReal δ →
      exp (T * (W * log (Q / ε ^ 2) - θ)) ≤ s.card := by
  have hε2 : 0 < ε ^ 2 := by positivity
  have hQ : 0 < Q := hε2.trans hεQ
  have h2W : 0 < 2 * W := by positivity
  -- a tolerance, and the squared radius `D` of the balls of the coefficients
  obtain ⟨η, hη, hη1, hη2⟩ : ∃ η > 0,
      0 < log (Q / ((1 + η) * (ε + η) + η) ^ 2) - η / Q ∧
      W * log (Q / ε ^ 2) - θ / 2 <
        W / (1 + η) * (log (Q / ((1 + η) * (ε + η) + η) ^ 2) - η / Q) := by
    have hc : ContinuousAt (fun η : ℝ ↦ log (Q / ((1 + η) * (ε + η) + η) ^ 2) - η / Q) 0 := by
      refine ContinuousAt.sub (ContinuousAt.log ?_ ?_) (by fun_prop)
      · refine continuousAt_const.div (by fun_prop) ?_
        simp only [add_zero, one_mul]; exact hε2.ne'
      · simp only [add_zero, one_mul]; exact (div_pos hQ hε2).ne'
    have hc2 : ContinuousAt (fun η : ℝ ↦
        W / (1 + η) * (log (Q / ((1 + η) * (ε + η) + η) ^ 2) - η / Q)) 0 :=
      (continuousAt_const.div (by fun_prop) (by norm_num)).mul hc
    have h1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < log (Q / ((1 + η) * (ε + η) + η) ^ 2) - η / Q := by
      refine (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt ?_
      simp only [add_zero, one_mul, zero_div, sub_zero]
      exact log_pos ((one_lt_div hε2).2 hεQ)
    have h2 : ∀ᶠ η in 𝓝[>] (0 : ℝ), W * log (Q / ε ^ 2) - θ / 2 <
        W / (1 + η) * (log (Q / ((1 + η) * (ε + η) + η) ^ 2) - η / Q) := by
      refine (hc2.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt ?_
      simp only [add_zero, one_mul, zero_div, sub_zero, div_one]
      linarith
    obtain ⟨η, ⟨h3, h4⟩, h5⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    exact ⟨η, h5, h3, h4⟩
  set D := ((1 + η) * (ε + η) + η) ^ 2 with hD
  have hD0 : 0 < D := by positivity
  set E := log (Q / D) - η / Q with hE
  set β := (1 - δ) / 4 with hβ
  have hβ0 : 0 < β := by rw [hβ]; linarith
  obtain ⟨C, hC, hpow⟩ := exists_whiteNoise_power_le hQ.le
  -- the margin of the window
  obtain ⟨L, hL1, hL2⟩ : ∃ L : ℕ, (1 : ℝ) ≤ L ∧ Q / L ≤ β * η ^ 2 := by
    obtain ⟨L, hL⟩ := exists_nat_ge (max 1 (Q / (β * η ^ 2)))
    have h1 : (1 : ℝ) ≤ L := (le_max_left _ _).trans hL
    have h2 : Q / (β * η ^ 2) ≤ L := (le_max_right _ _).trans hL
    refine ⟨L, h1, ?_⟩
    rw [div_le_iff₀ (by linarith)]
    rw [div_le_iff₀ (by positivity)] at h2
    linarith
  have hL0 : (0 : ℝ) < L := by linarith
  -- conditions on `T`
  have hTW : Tendsto (fun T : ℝ ↦ 2 * W * T) atTop atTop := tendsto_id.const_mul_atTop h2W
  have hkey : 0 < 1 - 1 / (1 + η) := by
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  filter_upwards [eventually_gt_atTop 0, hTW.eventually_ge_atTop (2 * L + 1),
    (hTW.atTop_mul_const hkey).eventually_ge_atTop (2 * L),
    (hTW.atTop_mul_const (by positivity : 0 < β * η ^ 2 / (1 + η))).eventually_ge_atTop C,
    (tendsto_id.atTop_mul_const (by positivity : 0 < θ / 2)).eventually_ge_atTop (-log β)]
    with T hT hTL hTL2 hTC hTβ s hs
  -- the window, and the pulses well inside `[0, T]`
  set b := ⌊2 * W * T⌋₊ with hb
  have hb1 : (b : ℝ) ≤ 2 * W * T := Nat.floor_le (by positivity)
  have hb2 : 2 * W * T < b + 1 := Nat.lt_floor_add_one _
  have hbL : 2 * L ≤ b := by
    have : ((2 * L : ℕ) : ℝ) < b + 1 := by push_cast; linarith
    exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)
  set m := b + 1 - 2 * L with hm
  have hmb : (m : ℝ) = b + 1 - 2 * L := by
    rw [hm, Nat.cast_sub (by omega)]; push_cast; ring
  have hm0' : 0 < m := by omega
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm0'
  have hmT : 2 * W * T ≤ (1 + η) * m := by
    have h1 : 2 * W * T * (1 / (1 + η)) ≤ m := by
      rw [hmb]
      have : 2 * W * T * (1 - 1 / (1 + η)) = 2 * W * T - 2 * W * T * (1 / (1 + η)) := by ring
      rw [this] at hTL2
      linarith
    calc 2 * W * T = (1 + η) * (2 * W * T * (1 / (1 + η))) := by field_simp
      _ ≤ _ := by gcongr
  set K : Finset ℤ := Finset.Icc (-(L : ℤ)) (b + 1 + L) with hK
  set p : ℤ := (L : ℤ) with hp
  set J := Finset.Icc p (p + m - 1) with hJ
  have hJK : J ⊆ K := by
    refine Finset.Icc_subset_Icc ?_ ?_ <;> omega
  have hJmem : ∀ k ∈ J, (L : ℝ) ≤ k ∧ (k : ℝ) ≤ 2 * W * T - L := by
    intro k hk
    rw [hJ, Finset.mem_Icc] at hk
    constructor
    · exact_mod_cast hk.1
    · have h1 : k ≤ (b : ℤ) - L := by omega
      have h2 : (k : ℝ) ≤ b - L := by exact_mod_cast h1
      linarith
  have hpL : ((-(L : ℤ) : ℤ) : ℝ) + L ≤ 0 := by push_cast; linarith
  have hqL : 2 * W * T ≤ (((b : ℤ) + 1 + L : ℤ) : ℝ) - L := by push_cast; linarith
  have hJcard : (J.card : ℝ) = m := by
    rw [hJ, Int.card_Icc]
    have : (p + m - 1 + 1 - p).toNat = m := by omega
    rw [this]
  -- the exceptional events
  set B₁ : Set Ω := {ω | ENNReal.ofReal (T * η ^ 2) ≤ windowError W a K T ω} with hB₁
  set B₂ : Set Ω := {ω | m * η ^ 2 ≤ ∑ k ∈ J, leakage W a K T k ω ^ 2} with hB₂
  set B₃ : Set Ω := {ω | m * η ≤ |∑ i : Fin m, a (p + (i : ℕ)) ω ^ 2 - m * Q|} with hB₃
  have hXm : Measurable fun ω (i : Fin m) ↦ a (p + (i : ℕ)) ω := Measurable.of_eval fun i ↦ ha _
  have hP₁ : P B₁ ≤ ENNReal.ofReal β := by
    have h1 := mul_meas_ge_le_lintegral (μ := P) (measurable_windowError (W := W) ha K T)
      (ENNReal.ofReal (T * η ^ 2))
    have h2 := h1.trans (lintegral_windowError_le hW hQ ha hind hlaw hL1 hpL hqL)
    have hTη : ENNReal.ofReal (T * η ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hTη) (Or.inl ENNReal.ofReal_ne_top)] at h2
    refine h2.trans ?_
    rw [← ENNReal.ofReal_div_of_pos (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ (by positivity)]
    calc Q * T / L = T * (Q / L) := by ring
      _ ≤ T * (β * η ^ 2) := by gcongr
      _ = β * (T * η ^ 2) := by ring
  have hP₂ : P B₂ ≤ ENNReal.ofReal β := by
    have hlk := fun k (hk : k ∈ J) ↦
      integral_sq_leakage_le hW hQ ha hind hlaw K hL0 (hJmem k hk).1 (hJmem k hk).2
    have hi : Integrable (fun ω ↦ ∑ k ∈ J, leakage W a K T k ω ^ 2) P :=
      integrable_finsetSum _ fun k hk ↦ (hlk k hk).1
    have h1 : ∫ ω, ∑ k ∈ J, leakage W a K T k ω ^ 2 ∂P ≤ m * (Q / L) := by
      rw [integral_finsetSum _ fun k hk ↦ (hlk k hk).1]
      refine (Finset.sum_le_sum fun k hk ↦ (hlk k hk).2).trans (le_of_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul, hJcard]
    have h2 := mul_meas_ge_le_integral_of_nonneg (μ := P)
      (Eventually.of_forall fun ω ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg (leakage W a K T k ω)) hi
      (m * η ^ 2)
    have h3 : P.real B₂ ≤ β := by
      have h4 : m * η ^ 2 * P.real B₂ ≤ m * η ^ 2 * β := by
        calc m * η ^ 2 * P.real B₂ ≤ m * (Q / L) := h2.trans h1
          _ ≤ m * (β * η ^ 2) := by gcongr
          _ = _ := by ring
      exact le_of_mul_le_mul_left h4 (by positivity)
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal h3
  have hP₃ : P B₃ ≤ ENNReal.ofReal β := by
    have hU : MeasurableSet {x : Fin m → ℝ | m * η ≤ |∑ i, x i ^ 2 - m * Q|} :=
      measurableSet_le measurable_const
        (by fun_prop : Measurable fun x : Fin m → ℝ ↦ |∑ i, x i ^ 2 - m * Q|)
    have h1 := hpow m η hm0' hη
    rw [← map_coeff_eq_whiteNoise ha hind hlaw p m, Measure.map_apply hXm hU] at h1
    refine le_trans h1 (ENNReal.ofReal_le_ofReal ?_)
    rw [div_le_iff₀ (by positivity)]
    calc C ≤ 2 * W * T * (β * η ^ 2 / (1 + η)) := hTC
      _ ≤ (1 + η) * m * (β * η ^ 2 / (1 + η)) := by gcongr
      _ = β * (m * η ^ 2) := by field_simp
  -- each function covers a small set of the others
  have hcover : ∀ α : Ω, P ({ω | rmsDistance T (sincSeries W fun n ↦ a n α)
      (sincSeries W fun n ↦ a n ω) ≤ ENNReal.ofReal ε} ∩ (B₁ ∪ B₂ ∪ B₃)ᶜ) ≤
        ENNReal.ofReal (exp (-(m / 2 * E))) := by
    intro α
    set g := sincSeries W fun n ↦ a n α with hg
    have hgm : Measurable g := measurable_sincSeries _
    set c : Fin m → ℝ := fun i ↦
      2 * W * ∫ t in Set.Ioc 0 T, g t * sincPulse W (p + (i : ℕ)) t with hc
    have hU : MeasurableSet {x : Fin m → ℝ | ∑ i, (x i - c i) ^ 2 ≤ m * D ∧
        m * (Q - η) ≤ ∑ i, x i ^ 2} :=
      (measurableSet_le (by fun_prop : Measurable fun x : Fin m → ℝ ↦ ∑ i, (x i - c i) ^ 2)
        measurable_const).inter (measurableSet_le measurable_const
          (by fun_prop : Measurable fun x : Fin m → ℝ ↦ ∑ i, x i ^ 2))
    have h1 := whiteNoise_ball_inter_le (m := m) hQ hD0 η c
    rw [← map_coeff_eq_whiteNoise ha hind hlaw p m, Measure.map_apply hXm hU] at h1
    refine (measure_mono ?_).trans h1
    rintro ω ⟨hω, hωB⟩
    simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hωB
    obtain ⟨⟨hω1, hω2⟩, hω3⟩ := hωB
    simp only [hB₁, Set.mem_ofPred_eq, not_le] at hω1
    simp only [hB₂, Set.mem_ofPred_eq, not_le] at hω2
    simp only [hB₃, Set.mem_ofPred_eq, not_le] at hω3
    have hfm : Measurable (sincSeries W fun n ↦ a n ω) := measurable_sincSeries _
    have hSm : Measurable (windowSum W a K ω) := (continuous_windowSum a K ω).measurable
    -- the distance of `g` to the sum over the window
    have e1 := (rmsDistance_le_iff_eLpNorm hT hε.le hgm hfm).1 hω
    have d2 : Measurable fun t ↦ sincSeries W (fun n ↦ a n ω) t - windowSum W a K ω t :=
      hfm.sub hSm
    have e2 : eLpNorm (fun t ↦ sincSeries W (fun n ↦ a n ω) t - windowSum W a K ω t) 2
        (volume.restrict (Set.Ioc 0 T)) ≤ ENNReal.ofReal (√T * η) := by
      rw [← lintegral_sq_le_iff_eLpNorm_le (by positivity) d2, mul_pow, Real.sq_sqrt hT.le]
      exact hω1.le
    have e3 : eLpNorm (fun t ↦ g t - windowSum W a K ω t) 2 (volume.restrict (Set.Ioc 0 T)) ≤
        ENNReal.ofReal (√T * (ε + η)) := by
      have h2 : (fun t ↦ g t - windowSum W a K ω t) =
          (fun t ↦ g t - sincSeries W (fun n ↦ a n ω) t) +
            fun t ↦ sincSeries W (fun n ↦ a n ω) t - windowSum W a K ω t := by
        funext t; simp
      rw [h2, mul_add, ENNReal.ofReal_add (by positivity) (by positivity)]
      exact (eLpNorm_add_le (by norm_num)).trans (add_le_add e1 e2)
    have h3 := sum_coeff_sub_sq_le hW a hJK hgm (r := √T * (ε + η)) (s := √(m * η ^ 2))
      (by positivity) (Real.sqrt_nonneg _) e3
      (by rw [Real.sq_sqrt (by positivity)]; exact hω2.le)
    rw [hJ, sum_Icc_window p m
      fun k ↦ (a k ω - 2 * W * ∫ t in Set.Ioc 0 T, g t * sincPulse W k t) ^ 2] at h3
    refine ⟨h3.trans ?_, ?_⟩
    · have h4 : √(2 * W) * (√T * (ε + η)) + √(m * η ^ 2) ≤ √m * ((1 + η) * (ε + η) + η) := by
        have h5 : √(2 * W) * √T ≤ √m * (1 + η) := by
          rw [← Real.sqrt_mul h2W.le]
          refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
          rw [mul_pow, Real.sq_sqrt hm0.le]
          calc 2 * W * T ≤ (1 + η) * m := hmT
            _ ≤ (1 + η) ^ 2 * m := by gcongr; nlinarith
            _ = _ := by ring
        rw [Real.sqrt_mul hm0.le, Real.sqrt_sq hη.le]
        calc _ = √(2 * W) * √T * (ε + η) + √m * η := by ring
          _ ≤ √m * (1 + η) * (ε + η) + √m * η := by gcongr
          _ = _ := by ring
      calc _ ≤ (√m * ((1 + η) * (ε + η) + η)) ^ 2 := by gcongr
        _ = m * D := by rw [mul_pow, Real.sq_sqrt hm0.le]
    · have := (abs_lt.1 hω3).1
      change m * (Q - η) ≤ ∑ i : Fin m, a (p + (i : ℕ)) ω ^ 2
      linarith
  -- the count
  have htotal : (1 : ℝ≥0∞) ≤ ENNReal.ofReal δ +
      (ENNReal.ofReal β + ENNReal.ofReal β + ENNReal.ofReal β) +
        s.card * ENNReal.ofReal (exp (-(m / 2 * E))) := by
    set F : Ω → Set Ω := fun α ↦ {ω | rmsDistance T (sincSeries W fun n ↦ a n α)
      (sincSeries W fun n ↦ a n ω) ≤ ENNReal.ofReal ε} ∩ (B₁ ∪ B₂ ∪ B₃)ᶜ with hF
    have hsub : (Set.univ : Set Ω) ⊆ ({β | ∀ α ∈ s, ENNReal.ofReal ε <
        rmsDistance T (sincSeries W fun n ↦ a n α) (sincSeries W fun n ↦ a n β)} ∪
          (B₁ ∪ B₂ ∪ B₃)) ∪ ⋃ α ∈ s, F α := by
      intro ω _
      by_cases h1 : ω ∈ B₁ ∪ B₂ ∪ B₃
      · exact Or.inl (Or.inr h1)
      by_cases h2 : ∀ α ∈ s, ENNReal.ofReal ε <
          rmsDistance T (sincSeries W fun n ↦ a n α) (sincSeries W fun n ↦ a n ω)
      · exact Or.inl (Or.inl h2)
      · push Not at h2
        obtain ⟨α, hα, hα2⟩ := h2
        exact Or.inr (Set.mem_biUnion hα ⟨hα2, h1⟩)
    calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ ≤ _ := measure_mono hsub
      _ ≤ (ENNReal.ofReal δ + (ENNReal.ofReal β + ENNReal.ofReal β + ENNReal.ofReal β)) +
            ∑ α ∈ s, P (F α) := by
          refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
            (add_le_add hs ((measure_union_le _ _).trans (add_le_add
              ((measure_union_le _ _).trans (add_le_add hP₁ hP₂)) hP₃))))
              (measure_biUnion_finset_le s F))
      _ ≤ _ := by
          gcongr
          refine (Finset.sum_le_sum fun α _ ↦ hcover α).trans (le_of_eq ?_)
          rw [Finset.sum_const, nsmul_eq_mul]
  have hreal : β ≤ s.card * exp (-(m / 2 * E)) := by
    have h1 : ENNReal.ofReal δ + (ENNReal.ofReal β + ENNReal.ofReal β + ENNReal.ofReal β) +
        s.card * ENNReal.ofReal (exp (-(m / 2 * E))) ≤
        ENNReal.ofReal (δ + 3 * β + s.card * exp (-(m / 2 * E))) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity)
        (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      gcongr
      rw [← ENNReal.ofReal_add hβ0.le hβ0.le, ← ENNReal.ofReal_add (by positivity) hβ0.le]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have h2 := htotal.trans h1
    rw [ENNReal.one_le_ofReal] at h2
    rw [hβ] at h2 ⊢
    linarith
  have hcard : 0 < (s.card : ℝ) := by
    by_contra h
    have : (s.card : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
    rw [this, zero_mul] at hreal
    linarith
  rw [← exp_log hcard]
  refine exp_le_exp.2 ?_
  have h1 := log_le_log hβ0 hreal
  rw [log_mul hcard.ne' (exp_pos _).ne', log_exp] at h1
  have h2 : T * (W / (1 + η) * E) ≤ m / 2 * E := by
    have h3 : T * (W / (1 + η)) ≤ m / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
      linarith
    calc _ = T * (W / (1 + η)) * E := by ring
      _ ≤ _ := by gcongr
  have h3 : T * (W * log (Q / ε ^ 2) - θ / 2) ≤ T * (W / (1 + η) * E) := by gcongr
  have h4 : -log β ≤ T * (θ / 2) := hTβ
  calc T * (W * log (Q / ε ^ 2) - θ) = T * (W * log (Q / ε ^ 2) - θ / 2) - T * (θ / 2) := by ring
    _ ≤ _ := by linarith

end InformationTheory
