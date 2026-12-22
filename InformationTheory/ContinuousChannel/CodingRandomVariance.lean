module

public import InformationTheory.ContinuousChannel.CodingMixture
public import InformationTheory.ContinuousChannel.CodingStability

/-! # White Gaussian noise of a variance drawn once

The noise is white Gaussian of power `N₁` or of power `N₂ > N₁`, with probability `1/2` each, the
same for the whole transmission. Its capacity per unit of time under the average power `P` is the
mean of the capacities `W log ((P + N₁) / N₁)` and `W log ((P + N₂) / N₂)` for the two noises, and
so is its capacity over the signals of mean square at most `P`.

The rate of transmission of an input law lies between the mean of its rates for the two noises,
less `log 2`, and this mean. So it is enough that some input laws have rates near the two capacities
at the same time. Laws carried by the signals of mean square at most `P` with a rate near the first
capacity exist, by the coding theorem and Fano's inequality; and a law with a rate near the first
capacity has a rate near the second one, by the entropy power inequality: the second received signal
is the first one with an additional white Gaussian noise of power `N₂ - N₁`.

## Main statements

* `InformationTheory.mul_exp_mutualInfoMeasure_whiteNoise_add_le`: the rates of one input law
  through two white Gaussian noises.
* `InformationTheory.hasCapacityPerTime_half_add_half_whiteNoise`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal

namespace InformationTheory

variable {n : ℕ} {P N₁ N₂ W : ℝ}

/-- For an input law of finite power, with the rates `I₁` and `I₂` through white Gaussian noises of
powers `N₁ < N₂`, `N₁ exp ((2/n) I₁) + (N₂ - N₁) ≤ N₂ exp ((2/n) I₂)`. Indeed `N exp ((2/n) I)` is
the entropy power of the received signal, and the second received signal is the first one with an
additional white Gaussian noise of power `N₂ - N₁` (the entropy power inequality). -/
theorem mul_exp_mutualInfoMeasure_whiteNoise_add_le (hn : 0 < n) (hN₁ : 0 < N₁) (hN : N₁ < N₂)
    {μ : Measure (Fin n → ℝ)} (hμ : μ ∈ powerConstraint n P) :
    N₁ * exp (2 / n * (mutualInfoMeasure
        (μ ⊗ₘ additiveNoiseKernel (whiteNoise n N₁))).toReal) + (N₂ - N₁) ≤
      N₂ * exp (2 / n * (mutualInfoMeasure
        (μ ⊗ₘ additiveNoiseKernel (whiteNoise n N₂))).toReal) := by
  have := hμ.1
  have hN₂ : 0 < N₂ := hN₁.trans hN
  -- the entropy power of the received signal is `N exp ((2/n) I)`
  have hrate : ∀ {N : ℝ}, 0 < N → N * exp (2 / n * (mutualInfoMeasure
      (μ ⊗ₘ additiveNoiseKernel (whiteNoise n N))).toReal) =
        entropyPower fun y ↦ ∫ x, whiteNoiseDensity N (y - x) ∂μ := fun {N} hN ↦ by
    have hq := isProbDensity_whiteNoiseDensity (n := n) hN
    have hqint := (diffEntropy_whiteNoiseDensity (n := n) hN).1
    have hr := integrable_negMulLog_integral_sub μ hμ.2.1 (measurable_whiteNoiseDensity N) hq hqint
      (secondMoment_whiteNoiseDensity hN).1
    rw [whiteNoise_eq_withDensity_whiteNoiseDensity hN,
      toReal_mutualInfoMeasure_compProd_additiveNoiseKernel μ hq hqint hr]
    nth_rw 1 [← entropyPower_whiteNoiseDensity hn hN]
    exact entropyPower_mul_exp_sub _ _
  rw [hrate hN₁, hrate hN₂]
  have hq₁ := isProbDensity_whiteNoiseDensity (n := n) hN₁
  have hm₁ := measurable_whiteNoiseDensity (n := n) N₁
  refine (add_entropyPower_le_conv_whiteNoise hn hm₁ hq₁
    (diffEntropy_whiteNoiseDensity (n := n) hN₁).1 (secondMoment_whiteNoiseDensity hN₁).1
    (sub_pos.2 hN) hμ).trans_eq ?_
  -- the two densities are those of `μ ∗ white noise of power N₂`
  have h1 := isProbDensity_integral_sub (μ ∗ whiteNoise n (N₂ - N₁)) hm₁ hq₁
  have h2 := isProbDensity_integral_sub μ (measurable_whiteNoiseDensity (n := n) N₂)
    (isProbDensity_whiteNoiseDensity hN₂)
  have hlaw : volume.withDensity (fun y ↦ ENNReal.ofReal
      (∫ x, whiteNoiseDensity N₁ (y - x) ∂(μ ∗ whiteNoise n (N₂ - N₁)))) =
      volume.withDensity fun y ↦ ENNReal.ofReal (∫ x, whiteNoiseDensity N₂ (y - x) ∂μ) := by
    rw [← additiveNoiseKernel_comp_withDensity _ hm₁ hq₁,
      ← additiveNoiseKernel_comp_withDensity _ (measurable_whiteNoiseDensity (n := n) N₂)
        (isProbDensity_whiteNoiseDensity hN₂),
      ← whiteNoise_eq_withDensity_whiteNoiseDensity hN₁,
      ← whiteNoise_eq_withDensity_whiteNoiseDensity hN₂, additiveNoiseKernel_comp_eq_conv,
      additiveNoiseKernel_comp_eq_conv, Measure.conv_assoc,
      whiteNoise_conv_whiteNoise (sub_nonneg.2 hN.le) hN₁.le, sub_add_cancel]
  have hae := (withDensity_eq_iff_of_sigmaFinite h1.2.1.1.aemeasurable.ennreal_ofReal
    h2.2.1.1.aemeasurable.ennreal_ofReal).1 hlaw
  have hH : diffEntropy (fun y ↦ ∫ x, whiteNoiseDensity N₁ (y - x) ∂(μ ∗ whiteNoise n (N₂ - N₁))) =
      diffEntropy fun y ↦ ∫ x, whiteNoiseDensity N₂ (y - x) ∂μ :=
    integral_congr_ae (hae.mono fun y hy ↦
      congrArg negMulLog ((ENNReal.ofReal_eq_ofReal_iff (h1.1 y) (h2.1 y)).1 hy))
  simp only [entropyPower, hH]

/-- The laws carried by the signals of mean square at most `P` have an average power at most
`P`. -/
theorem mem_powerConstraint_of_sum_sq_le {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ]
    (hμ : μ {x | ∑ i, x i ^ 2 ≤ n * P}ᶜ = 0) : μ ∈ powerConstraint n P := by
  have hb : ∀ᵐ x ∂μ, ∑ i, x i ^ 2 ≤ n * P := hμ
  have hi : Integrable (fun x : Fin n → ℝ ↦ ∑ i, x i ^ 2) μ :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) (n * P)
      (hb.mono fun x hx ↦ by
        rwa [norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)])
  refine ⟨inferInstance, hi, ?_⟩
  simpa using integral_mono_ae hi (integrable_const _) hb

/-- **The capacity for white Gaussian noise of a variance drawn once.** The noise is white Gaussian
of power `N₁` or `N₂ > N₁` with probability `1/2` each, for the whole transmission. Its capacity per
unit of time is `(W / 2) (log ((P + N₁) / N₁) + log ((P + N₂) / N₂))`, for the constraints `S n`
between that of the signals of mean square at most `P` and that of an average power at most `P`,
these two included. -/
theorem hasCapacityPerTime_half_add_half_whiteNoise (hP : 0 < P) (hN₁ : 0 < N₁) (hN : N₁ < N₂)
    (hW : 0 < W) {S : (n : ℕ) → Set (Measure (Fin n → ℝ))}
    (hS₁ : ∀ n : ℕ, {μ | IsProbabilityMeasure μ ∧ μ {x | ∑ i, x i ^ 2 ≤ n * P}ᶜ = 0} ⊆ S n)
    (hS₂ : ∀ n, S n ⊆ powerConstraint n P) :
    HasCapacityPerTime
      (fun n ↦ additiveNoiseKernel
        ((2 : ℝ≥0∞)⁻¹ • whiteNoise n N₁ + (2 : ℝ≥0∞)⁻¹ • whiteNoise n N₂)) S W
      (W / 2 * (log ((P + N₁) / N₁) + log ((P + N₂) / N₂))) := by
  have hN₂ : 0 < N₂ := hN₁.trans hN
  set l₁ := log ((P + N₁) / N₁) with hl₁
  set l₂ := log ((P + N₂) / N₂) with hl₂
  have h₁ : 0 < l₁ := log_pos (by rw [lt_div_iff₀ hN₁]; linarith)
  have h₂ : 0 < l₂ := log_pos (by rw [lt_div_iff₀ hN₂]; linarith)
  have h2r : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hfl : Tendsto (fun T : ℝ ↦ (⌊2 * W * T⌋₊ : ℝ) / T) atTop (𝓝 (2 * W)) :=
    tendsto_nat_floor_mul_div_atTop (by positivity)
  have hn1 : ∀ᶠ T : ℝ in atTop, 1 ≤ ⌊2 * W * T⌋₊ :=
    (tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop
      (by positivity : 0 < 2 * W))).eventually_ge_atTop 1
  refine ⟨by positivity, tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩⟩
  · obtain ⟨r, hr0, har, hrC⟩ := ENNReal.lt_iff_exists_real_btwn.1 ha
    have hrC' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr0).1 hrC
    -- an input law of rate `(W l₁ - η) T` for the noise `N₁` has a rate above `(n/2) g η` for `N₂`
    set g : ℝ → ℝ := fun η ↦ log ((N₁ * exp (l₁ - η / W) + (N₂ - N₁)) / N₂) with hg
    have hpos : ∀ η, 0 < N₁ * exp (l₁ - η / W) + (N₂ - N₁) := fun η ↦
      add_pos (mul_pos hN₁ (exp_pos _)) (sub_pos.2 hN)
    have hg0 : g 0 = l₂ := by
      simp only [hg, zero_div, sub_zero, hl₁, hl₂]
      rw [exp_log (by positivity)]
      congr 2
      field_simp
      ring
    have hgc : Continuous g := by
      simp only [hg]
      exact Continuous.log (by fun_prop) fun η ↦ (div_pos (hpos η) hN₂).ne'
    have hF : Tendsto (fun η ↦ 2⁻¹ * (W * l₁ - η) + 2⁻¹ * (W * g η)) (𝓝[>] 0)
        (𝓝 (W / 2 * (l₁ + l₂))) := by
      have h : Continuous fun η ↦ 2⁻¹ * (W * l₁ - η) + 2⁻¹ * (W * g η) := by fun_prop
      have h0 := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rw [hg0] at h0
      convert h0 using 2
      ring
    obtain ⟨η, hη, hη1, hη0⟩ := ((hF.eventually_const_lt hrC').and
      ((eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (by positivity : 0 < W * l₁))).and self_mem_nhdsWithin)).exists
    have hη0 : 0 < η := hη0
    -- the capacity for the noise `N₁` over the signals of mean square at most `P`
    have hC₁ := hasCapacityPerTime_of_channelCode
      (A := fun n ↦ {x : Fin n → ℝ | ∑ i, x i ^ 2 ≤ n * P})
      (fun n μ hμ ↦ by have := hμ.1; exact mem_powerConstraint_of_sum_sq_le hμ.2)
      (hasCapacityPerTime_whiteNoise hP.le hN₁ hW) fun R hR ε hε ↦
        eventually_exists_channelCode_of_lt
          (fun n ↦ isMemorylessKernel_additiveNoiseKernel_whiteNoise n N₁) (b := fun x ↦ x ^ 2)
          (by fun_prop) ⟨0, by simpa using hP.le⟩
          (channelCapacity_gaussianReal_costConstraint hP.le hN₁) hW
          (hR.trans_eq (by ring)) hε
    have hlim : Tendsto (fun T : ℝ ↦ 2⁻¹ * (W * l₁ - η) + 2⁻¹ * ((⌊2 * W * T⌋₊ : ℝ) / T / 2 * g η) -
        log 2 / T) atTop (𝓝 (2⁻¹ * (W * l₁ - η) + 2⁻¹ * (2 * W / 2 * g η) - 0)) :=
      (((hfl.div_const 2).mul_const _).const_mul _ |>.const_add _).sub
        (tendsto_const_nhds.div_atTop tendsto_id)
    rw [sub_zero, show 2 * W / 2 = W by ring] at hlim
    filter_upwards [hn1, eventually_gt_atTop 0, hlim.eventually_const_lt hη,
      hC₁.2.eventually_const_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
        (sub_lt_self (W * l₁) hη0))] with T hn hT0 hT hcap
    set n := ⌊2 * W * T⌋₊
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hTp : 0 < ENNReal.ofReal T := ENNReal.ofReal_pos.2 hT0
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl hTp.ne') (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_mul (by linarith), channelCapacity] at hcap
    simp only [lt_iSup_iff] at hcap
    obtain ⟨μ, hμ, hI⟩ := hcap
    have hprob := hμ.1
    have hμP := mem_powerConstraint_of_sum_sq_le hμ.2
    have hfin : ∀ {N : ℝ}, 0 < N →
        mutualInfoMeasure (μ ⊗ₘ additiveNoiseKernel (whiteNoise n N)) ≠ ⊤ := fun {N} hN ↦ by
      have h := le_iSup₂ (f := fun μ (_ : μ ∈ powerConstraint n P) ↦
        mutualInfoMeasure (μ ⊗ₘ additiveNoiseKernel (whiteNoise n N))) μ hμP
      refine ne_top_of_le_ne_top ?_ h
      change channelCapacity (additiveNoiseKernel (whiteNoise n N)) (powerConstraint n P) ≠ ⊤
      rw [channelCapacity_whiteNoise_powerConstraint hP.le hN]
      exact ENNReal.ofReal_ne_top
    set I₁ := (mutualInfoMeasure (μ ⊗ₘ additiveNoiseKernel (whiteNoise n N₁))).toReal with hI₁
    set I₂ := (mutualInfoMeasure (μ ⊗ₘ additiveNoiseKernel (whiteNoise n N₂))).toReal with hI₂
    have hx₁ : (W * l₁ - η) * T ≤ I₁ := (ENNReal.ofReal_le_iff_le_toReal (hfin hN₁)).1 hI.le
    have hx₂ : n / 2 * g η ≤ I₂ := by
      have h := mul_exp_mutualInfoMeasure_whiteNoise_add_le (by exact_mod_cast hn) hN₁ hN hμP
      rw [← hI₁, ← hI₂] at h
      have hnT : (n : ℝ) ≤ 2 * W * T := Nat.floor_le (by positivity)
      have h1 : l₁ - η / W ≤ 2 / n * I₁ := by
        have e : l₁ - η / W = 2 / (2 * W * T) * ((W * l₁ - η) * T) := by field_simp
        rw [e]
        have h0 : 0 ≤ (W * l₁ - η) * T := mul_nonneg (by linarith) hT0.le
        exact mul_le_mul (div_le_div_of_nonneg_left zero_le_two hn0 hnT) hx₁ h0 (by positivity)
      have h2 : N₁ * exp (l₁ - η / W) + (N₂ - N₁) ≤ N₂ * exp (2 / n * I₂) :=
        le_trans (by gcongr) h
      have h3 : g η ≤ 2 / n * I₂ := by
        simp only [hg]
        rw [log_le_iff_le_exp (div_pos (hpos η) hN₂), div_le_iff₀ hN₂, mul_comm (exp _)]
        exact h2
      calc n / 2 * g η ≤ n / 2 * (2 / n * I₂) := by gcongr
        _ = I₂ := by field_simp
    -- the rate for the drawn variance is at least the mean of the two rates less `log 2`
    have hhalf := half_mutualInfoMeasure_add_half_le μ (whiteNoise n N₁) (whiteNoise n N₂)
    rw [← ENNReal.ofReal_toReal (hfin hN₁), ← ENNReal.ofReal_toReal (hfin hN₂), ← hI₁, ← hI₂, h2r,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← h2r, ← tsub_le_iff_right,
      ← ENNReal.ofReal_sub _ (log_nonneg one_le_two)] at hhalf
    refine har.trans_le ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl hTp.ne') (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_mul hr0]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hhalf.trans
      (le_iSup₂ (f := fun μ (_ : μ ∈ S n) ↦ mutualInfoMeasure (μ ⊗ₘ additiveNoiseKernel
        ((2 : ℝ≥0∞)⁻¹ • whiteNoise n N₁ + (2 : ℝ≥0∞)⁻¹ • whiteNoise n N₂))) μ (hS₁ n hμ)))
    have h4 := (mul_lt_mul_of_pos_right hT hT0).le
    have h5 : (2⁻¹ * (W * l₁ - η) + 2⁻¹ * ((n : ℝ) / T / 2 * g η) - log 2 / T) * T =
        2⁻¹ * ((W * l₁ - η) * T) + 2⁻¹ * (n / 2 * g η) - log 2 := by field_simp
    linarith
  · -- the rate is at most the mean of the two rates
    have hup : ∀ n : ℕ, channelCapacity (additiveNoiseKernel
        ((2 : ℝ≥0∞)⁻¹ • whiteNoise n N₁ + (2 : ℝ≥0∞)⁻¹ • whiteNoise n N₂)) (S n) ≤
        ENNReal.ofReal (n * ((l₁ + l₂) / 4)) := by
      intro n
      have hmean : ENNReal.ofReal (n * ((l₁ + l₂) / 4)) = (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal
          (n / 2 * l₁) + 2⁻¹ * ENNReal.ofReal (n / 2 * l₂) := by
        rw [h2r, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
      rw [hmean, ← channelCapacity_whiteNoise_powerConstraint hP.le hN₁,
        ← channelCapacity_whiteNoise_powerConstraint hP.le hN₂]
      refine iSup₂_le fun μ hμ ↦ ?_
      have hμP := hS₂ n hμ
      have := hμP.1
      refine (mutualInfoMeasure_mixture_le μ _ _).trans ?_
      gcongr
      · exact le_iSup₂ (f := fun μ (_ : μ ∈ powerConstraint n P) ↦
          mutualInfoMeasure (μ ⊗ₘ additiveNoiseKernel (whiteNoise n N₁))) μ hμP
      · exact le_iSup₂ (f := fun μ (_ : μ ∈ powerConstraint n P) ↦
          mutualInfoMeasure (μ ⊗ₘ additiveNoiseKernel (whiteNoise n N₂))) μ hμP
    have hlim := ENNReal.tendsto_ofReal (hfl.mul_const ((l₁ + l₂) / 4))
    rw [show 2 * W * ((l₁ + l₂) / 4) = W / 2 * (l₁ + l₂) by ring] at hlim
    filter_upwards [hlim.eventually_lt_const ha, eventually_gt_atTop 0] with T hT hT0
    refine (ENNReal.div_le_div_right (hup _) _).trans_lt (lt_of_le_of_lt (le_of_eq ?_) hT)
    rw [← ENNReal.ofReal_div_of_pos hT0]
    congr 1
    ring

end InformationTheory
