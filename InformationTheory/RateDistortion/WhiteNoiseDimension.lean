module

public import InformationTheory.RateDistortion.WhiteNoiseCovering
public import InformationTheory.RateDistortion.InterpolationBounds

/-! # The dimension rate of band limited white noise

White Gaussian noise of the band `W` has the dimension rate `2W` for the root mean square
discrepancy: the least number of functions of the ensemble that cover it at the precision `ε` over
the time `T` is `exp (T (W log (Q / ε²) + o(1)))`, and
`W log (Q / ε²) / log (1/ε) = 2W + W log Q / log (1/ε)`.

Almost every function of the ensemble is the sum of its cardinal series at every time: the series
converges at one time that is not a sample point, and the differences of its terms at two times are
summable as `|aₖ| / k²`.

## Main statements

* `InformationTheory.hasDimensionRate_whiteNoise`
* `InformationTheory.ae_forall_tendsto_sinc_gaussian`
* `InformationTheory.whiteNoise_isStationary_bandLimited`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal

namespace InformationTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W Q : ℝ}
  {a : ℤ → Ω → ℝ}

/-- **The dimension rate of band limited white noise** is `2W`. -/
theorem hasDimensionRate_whiteNoise (hW : 0 < W) (hQ : 0 < Q) (ha : ∀ n, Measurable (a n))
    (hind : iIndepFun a P) (hlaw : ∀ n, HasLaw (a n) (gaussianReal 0 Q.toNNReal) P) :
    HasDimensionRate P (fun T α β ↦ rmsDistance T (sincSeries W fun n ↦ a n α)
      (sincSeries W fun n ↦ a n β)) (2 * W) := by
  have hε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ^ 2 < Q := by
    filter_upwards [Ioo_mem_nhdsGT (Real.sqrt_pos.2 hQ)] with ε h
    exact ⟨h.1, (Real.lt_sqrt h.1.le).1 h.2⟩
  refine hasDimensionRate_of_exponent (e := fun ε ↦ W * log (Q / ε ^ 2)) ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    filter_upwards [hε] with ε ⟨h1, h2⟩ θ hθ
    exact eventually_exists_whiteNoise_covering hW ha hind hlaw h1 h2 hδ hθ
  · filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with δ hδ
    filter_upwards [hε] with ε ⟨h1, h2⟩ θ hθ
    exact eventually_le_card_whiteNoise_covering hW ha hind hlaw h1 h2 hδ.1 hδ.2 hθ
  · have hlog : Tendsto (fun ε : ℝ ↦ log (1 / ε)) (𝓝[>] 0) atTop := by
      simp only [one_div]
      exact tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
    have h1 : Tendsto (fun ε : ℝ ↦ 2 * W + W * log Q / log (1 / ε)) (𝓝[>] 0) (𝓝 (2 * W)) := by
      simpa using (tendsto_const_nhds (x := 2 * W)).add
        ((tendsto_const_nhds (x := W * log Q)).div_atTop hlog)
    refine h1.congr' ?_
    filter_upwards [hlog.eventually_gt_atTop 0, self_mem_nhdsWithin] with ε h2 h3
    have h4 : (0 : ℝ) < ε := h3
    have h5 : log (Q / ε ^ 2) = log Q + 2 * log (1 / ε) := by
      rw [log_div hQ.ne' (by positivity), log_pow, one_div, log_inv]
      push_cast
      ring
    rw [h5]
    field_simp
    ring

/-- Almost surely, the cardinal series with independent Gaussian coefficients converges at every
time to its sum. -/
theorem ae_forall_tendsto_sinc_gaussian (hW : 0 < W) (hQ : 0 ≤ Q) (ha : ∀ n, Measurable (a n))
    (hind : iIndepFun a P) (hlaw : ∀ n, HasLaw (a n) (gaussianReal 0 Q.toNNReal) P) :
    ∀ᵐ ω ∂P, ∀ t, Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M,
      a n ω * sinc (π * (2 * W * t - n))) atTop (𝓝 (sincSeries W (fun n ↦ a n ω) t)) := by
  have hw := summable_inv_one_add_int_sq
  have hL := memLp_of_hasLaw_gaussian ha hlaw
  have hsq := fun n ↦ (integral_sum_mul_sq_gaussian hQ ha hind hlaw {n} fun _ ↦ 1).2
  have habs : ∀ n, ∫⁻ ω, ENNReal.ofReal |a n ω| ∂P ≤ ENNReal.ofReal (1 + Q) := fun n ↦ by
    calc ∫⁻ ω, ENNReal.ofReal |a n ω| ∂P ≤ ∫⁻ ω, ENNReal.ofReal (1 + a n ω ^ 2) ∂P := by
          refine lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_
          rw [← sq_abs (a n ω)]
          nlinarith [sq_nonneg (|a n ω| - 1), abs_nonneg (a n ω)]
      _ = ENNReal.ofReal (1 + Q) := by
          have hi : Integrable (fun ω ↦ 1 + a n ω ^ 2) P :=
            (integrable_const 1).add (hL n).integrable_sq
          rw [← ofReal_integral_eq_lintegral_ofReal hi
            (Eventually.of_forall fun ω ↦ by positivity),
            integral_add (integrable_const 1) (hL n).integrable_sq]
          have h1 := hsq n
          simp only [Finset.sum_singleton, one_mul, one_pow, mul_one] at h1
          rw [h1]
          simp
  have hsum : ∀ᵐ ω ∂P, Summable fun n : ℤ ↦ |a n ω| * ((1 : ℝ) + (n : ℝ) ^ 2)⁻¹ := by
    have hm : ∀ n : ℤ, Measurable fun ω ↦ ENNReal.ofReal (|a n ω| * ((1 : ℝ) + (n : ℝ) ^ 2)⁻¹) :=
      fun n ↦ ((continuous_abs.measurable.comp (ha n)).mul_const
        ((1 : ℝ) + (n : ℝ) ^ 2)⁻¹).ennreal_ofReal
    have h1 : ∫⁻ ω, ∑' n : ℤ, ENNReal.ofReal (|a n ω| * ((1 : ℝ) + (n : ℝ) ^ 2)⁻¹) ∂P ≠ ⊤ := by
      rw [lintegral_tsum fun n ↦ (hm n).aemeasurable]
      have h2 : ∀ n : ℤ, ∫⁻ ω, ENNReal.ofReal (|a n ω| * ((1 : ℝ) + (n : ℝ) ^ 2)⁻¹) ∂P ≤
          ENNReal.ofReal (1 + Q) * ENNReal.ofReal ((1 : ℝ) + (n : ℝ) ^ 2)⁻¹ := fun n ↦ by
        simp only [ENNReal.ofReal_mul (abs_nonneg _)]
        have hm1 : Measurable fun ω ↦ ENNReal.ofReal |a n ω| :=
          (continuous_abs.measurable.comp (ha n)).ennreal_ofReal
        rw [lintegral_mul_const _ hm1]
        gcongr
        exact habs n
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum h2)
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw.tsum_ofReal_ne_top
    filter_upwards [ae_lt_top (by fun_prop) h1] with ω hω
    have h3 : Summable fun n : ℤ ↦
        (ENNReal.ofReal (|a n ω| * ((1 : ℝ) + (n : ℝ) ^ 2)⁻¹)).toReal :=
      ENNReal.summable_toReal hω.ne
    exact h3.congr fun n ↦ ENNReal.toReal_ofReal (by positivity)
  -- convergence at the time `1 / 4W`, half way between two sample points
  filter_upwards [hsum, ae_exists_tendsto_sinc_gaussian hW ha hind hlaw (1 / (4 * W))] with ω hω
    ⟨l, hl⟩ t
  suffices h : ∃ l', Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M,
      a n ω * sinc (π * (2 * W * t - n))) atTop (𝓝 l') by
    obtain ⟨l', hl'⟩ := h
    have : sincSeries W (fun n ↦ a n ω) t = l' := hl'.limUnder_eq
    rw [this]; exact hl'
  -- with `y = 2Wt`, `sinc (π (y - n)) - sin (π y) sinc (π (1/2 - n))` is `O(1 / (1 + n²))`
  have h2 : 2 * W * (1 / (4 * W)) = 1 / 2 := by field_simp; norm_num
  rw [h2] at hl
  set y := 2 * W * t with hy
  have hcmp : Summable fun n : ℤ ↦ a n ω * sinc (π * (y - n)) -
      sin (π * y) * (a n ω * sinc (π * (1 / 2 - n))) := by
    refine Summable.of_norm_bounded_eventually (hω.mul_left (8 * |1 / 2 - y|)) ?_
    have hfin : {n : ℤ | ¬ 2 * |y| + 2 ≤ |(n : ℝ)|}.Finite := by
      refine (Set.finite_Icc (-⌈2 * |y| + 2⌉) ⌈2 * |y| + 2⌉).subset fun n hn ↦ ?_
      have h3 : |(n : ℝ)| < 2 * |y| + 2 := not_le.1 hn
      have h4 := (abs_lt.1 h3)
      have h5 := Int.le_ceil (2 * |y| + 2)
      constructor
      · have : (-⌈2 * |y| + 2⌉ : ℝ) ≤ n := by linarith [h4.1]
        exact_mod_cast this
      · have : (n : ℝ) ≤ ⌈2 * |y| + 2⌉ := by linarith [h4.2]
        exact_mod_cast this
    filter_upwards [hfin.eventually_cofinite_notMem] with n hn
    have hn1 : 2 * |y| + 2 ≤ |(n : ℝ)| := by simpa using hn
    have hy0 := abs_nonneg y
    -- both centres are far from `n`
    have h3 : |(n : ℝ)| / 2 ≤ |y - n| := by
      have := abs_sub_abs_le_abs_sub (n : ℝ) y
      rw [abs_sub_comm] at this
      linarith
    have h4 : |(n : ℝ)| / 2 ≤ |1 / 2 - (n : ℝ)| := by
      have := abs_sub_abs_le_abs_sub (n : ℝ) (1 / 2)
      rw [abs_sub_comm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
      linarith
    have hn2 : 0 < |(n : ℝ)| := by linarith
    have hy1 : y - n ≠ 0 := abs_pos.1 (by linarith)
    have hy2 : 1 / 2 - (n : ℝ) ≠ 0 := abs_pos.1 (by linarith)
    have hsin : ∀ z : ℝ, sin (π * (z - n)) = (-1) ^ n * sin (π * z) := fun z ↦ by
      rw [show π * (z - n) = π * z - n * π by ring, Real.sin_sub_int_mul_pi]
    have h5 : a n ω * sinc (π * (y - n)) - sin (π * y) * (a n ω * sinc (π * (1 / 2 - n))) =
        a n ω * ((-1) ^ n * sin (π * y) * π⁻¹) * ((1 / 2 - y) / ((y - n) * (1 / 2 - n))) := by
      rw [sinc_of_ne_zero (mul_ne_zero pi_pos.ne' hy1),
        sinc_of_ne_zero (mul_ne_zero pi_pos.ne' hy2),
        hsin, hsin, show π * (1 / 2) = π / 2 by ring, sin_pi_div_two]
      have hkey : ∀ A e s u v : ℝ, u ≠ 0 → v ≠ 0 →
          A * (e * s / (π * u)) - s * (A * (e * 1 / (π * v))) =
            A * (e * s * π⁻¹) * ((v - u) / (u * v)) := fun A e s u v hu hv ↦ by
        field_simp
      have h9 := hkey (a n ω) ((-1) ^ n) (sin (π * y)) (y - n) (1 / 2 - n) hy1 hy2
      rwa [show 1 / 2 - (n : ℝ) - (y - n) = 1 / 2 - y by ring] at h9
    have h6 : |(-1 : ℝ) ^ n * sin (π * y) * π⁻¹| ≤ 1 := by
      rw [abs_mul, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
        abs_of_pos (inv_pos.2 pi_pos)]
      have h7 : π⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [pi_gt_three])
      calc |sin (π * y)| * π⁻¹ ≤ 1 * 1 := by
            gcongr
            exact abs_sin_le_one _
        _ = 1 := one_mul 1
    have h7 : |(1 / 2 - y) / ((y - n) * (1 / 2 - n))| ≤
        8 * |1 / 2 - y| * ((1 : ℝ) + (n : ℝ) ^ 2)⁻¹ := by
      rw [abs_div, abs_mul, ← div_eq_mul_inv]
      have h8 : (1 + (n : ℝ) ^ 2) / 8 ≤ |y - n| * |1 / 2 - (n : ℝ)| := by
        calc (1 + (n : ℝ) ^ 2) / 8 ≤ |(n : ℝ)| / 2 * (|(n : ℝ)| / 2) := by
              rw [← sq_abs (n : ℝ)]; nlinarith
          _ ≤ _ := by gcongr
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc |1 / 2 - y| * (1 + (n : ℝ) ^ 2) = 8 * |1 / 2 - y| * ((1 + (n : ℝ) ^ 2) / 8) := by ring
        _ ≤ _ := by gcongr
    rw [Real.norm_eq_abs, h5, abs_mul, abs_mul]
    calc |a n ω| * |(-1 : ℝ) ^ n * sin (π * y) * π⁻¹| *
          |(1 / 2 - y) / ((y - n) * (1 / 2 - n))|
        ≤ |a n ω| * 1 * (8 * |1 / 2 - y| * ((1 : ℝ) + (n : ℝ) ^ 2)⁻¹) := by gcongr
      _ = _ := by ring
  have hIcc : Tendsto (fun M : ℕ ↦ Finset.Icc (-(M : ℤ)) M) atTop atTop := by
    refine tendsto_atTop_finset_of_monotone (fun a b hab ↦ ?_) fun k ↦ ⟨k.natAbs, ?_⟩
    · exact Finset.Icc_subset_Icc (by omega) (by omega)
    · rw [Finset.mem_Icc]; omega
  refine ⟨_, ((hcmp.hasSum.comp hIcc).add (hl.const_mul (sin (π * y)))).congr fun M ↦ ?_⟩
  simp only [Function.comp]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- Band limited white noise is a stationary ensemble of finite power, almost every function of
which is the sum of the cardinal series of its samples at every time. -/
theorem whiteNoise_isStationary_bandLimited (hW : 0 < W) (hQ : 0 < Q) (ha : ∀ n, Measurable (a n))
    (hind : iIndepFun a P) (hlaw : ∀ n, HasLaw (a n) (gaussianReal 0 Q.toNNReal) P) :
    (∀ t, Measurable fun ω ↦ sincSeries W (fun n ↦ a n ω) t) ∧
      (∀ᵐ ω ∂P, ∀ t, Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
        sincSeries W (fun n ↦ a n ω) (k / (2 * W)) * sinc (π * (2 * W * t - k))) atTop
          (𝓝 (sincSeries W (fun n ↦ a n ω) t))) ∧
      IsStationaryEnsemble (P.map fun ω ↦ sincSeries W fun n ↦ a n ω) ∧
      Integrable (fun ω ↦ sincSeries W (fun n ↦ a n ω) 0 ^ 2) P := by
  refine ⟨fun t ↦ measurable_sincSeries_apply ha t, ?_,
    isStationaryEnsemble_sincSeries_gaussian hW ha hind hlaw, ?_⟩
  · filter_upwards [ae_forall_tendsto_sinc_gaussian hW hQ.le ha hind hlaw] with ω hω t
    have h : ∀ k : ℤ, sincSeries W (fun n ↦ a n ω) (k / (2 * W)) = a k ω := fun k ↦
      sincSeries_div hW (fun n ↦ a n ω) k
    simp only [h]
    exact hω t
  · have h := (integral_sub_windowSum_sq hW hQ ha hind hlaw ∅ 0).1
    simpa only [windowSum, Finset.sum_empty, sub_zero] using h

end InformationTheory
