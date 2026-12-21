module

public import InformationTheory.EntropyPower.GaussianMixture
public import Mathlib.Probability.Moments.Variance

/-! # The entropy power of white Gaussian noise plus a small signal

Let `Z` be white Gaussian noise on `ℝⁿ` (independent centred coordinates of variance `N`) and `S`
an independent signal of finite power with law `μ`. The density of `Z + √t S` is
`x ↦ ∫ φ_N(x - √t s) dμ(s)`, with `φ_N` the density of `Z`, and its entropy power is
`N + t n⁻¹ ∑ᵢ Var(Sᵢ) + o(t)` as `t → 0`: white noise absorbs a small signal, with an entropy power
equal to the noise power plus the signal power measured from the mean. The expansion is that of the
mutual information between signal and output at low signal-to-noise ratio (Guo, Shamai and Verdú
2005).

The upper bound is the maximum entropy at given second moments. For the lower bound the signal is
restricted to a cube, which costs a factor close to `1` and a small part of its power; for a bounded
signal the relative entropy of the output with respect to white noise is of order `t²`, by its `χ²`
divergence.

## Main statements

* `InformationTheory.tendsto_entropyPower_gaussian_add_sub_div`
-/

@[expose] public section

open MeasureTheory Real ProbabilityTheory Filter Topology

namespace InformationTheory

section Scaled

variable {n : ℕ} {N : ℝ}

/-- The noise plus `√t` times the signal, as a mixture of translates. -/
private noncomputable def scaledMixture (N : ℝ) (μ : Measure (Fin n → ℝ)) (t : ℝ) :
    (Fin n → ℝ) → ℝ :=
  mixtureDensity (whiteNoiseDensity N) (fun s ↦ √t • s) μ

private theorem measurable_scale (t : ℝ) : Measurable fun s : Fin n → ℝ ↦ √t • s :=
  measurable_const_smul _

variable {μ : Measure (Fin n → ℝ)}

private theorem integrable_scale (h₂ : ∀ i, Integrable (fun s ↦ s i ^ 2) μ) (t : ℝ) (i : Fin n) :
    Integrable (fun s ↦ (√t • s) i ^ 2) μ :=
  ((h₂ i).const_mul (√t ^ 2)).congr (Eventually.of_forall fun s ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]; ring)

private theorem integral_scale_sub_sq {t : ℝ} (ht : 0 ≤ t) (m : Fin n → ℝ) (i : Fin n) :
    ∫ s, ((√t • s) i - √t * m i) ^ 2 ∂μ = t * ∫ s, (s i - m i) ^ 2 ∂μ := by
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination ((s i - m i) ^ 2) * sq_sqrt ht

variable [IsProbabilityMeasure μ]

/-- The entropy power of noise plus signal is at most the noise power plus the signal power. -/
private theorem entropyPower_scaledMixture_le (hn : 0 < n) (hN : 0 < N)
    (h₂ : ∀ i, Integrable (fun s ↦ s i ^ 2) μ) {t : ℝ} (ht : 0 ≤ t) (m : Fin n → ℝ) :
    entropyPower (scaledMixture N μ t) ≤ N + t * ((∑ i, ∫ s, (s i - m i) ^ 2 ∂μ) / n) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hσ := measurable_scale (n := n) t
  have h0 := (secondMoment_mixtureDensity hσ hN (integrable_scale h₂ t) 0).1
  simp only [Pi.zero_apply, sub_zero] at h0
  refine (entropyPower_le_of_center hn (isProbDensity_mixtureDensity hσ hN)
    (integrable_negMulLog_mixtureDensity hσ hN (integrable_scale h₂ t)) h0
    fun i ↦ √t * m i).trans (le_of_eq ?_)
  rw [(secondMoment_mixtureDensity hσ hN (integrable_scale h₂ t) _).2]
  simp_rw [integral_scale_sub_sq ht]
  rw [← Finset.mul_sum]
  field_simp

/-- The entropy gained from a signal bounded by `K`, up to the second order in `t`. -/
private theorem le_diffEntropy_scaledMixture_sub (hN : 0 < N) {K : ℝ}
    (hK : ∀ᵐ s ∂μ, ∀ i, |s i| ≤ K) {t : ℝ} (ht : 0 ≤ t) (ht1 : n * (2 * K) ^ 2 / N * t ≤ 1) :
    t * ((2 * N)⁻¹ * ∑ i, ∫ s, (s i - ∫ s, s i ∂μ) ^ 2 ∂μ) - t ^ 2 * (n * (2 * K) ^ 2 / N) ^ 2 ≤
      diffEntropy (scaledMixture N μ t) - diffEntropy (whiteNoiseDensity (n := n) N) := by
  have hi : ∀ i, Integrable (fun s : Fin n → ℝ ↦ s i) μ := fun i ↦
    Integrable.of_bound (measurable_pi_apply i).aestronglyMeasurable K
      (hK.mono fun s hs ↦ hs i)
  have hm : ∀ i, |∫ s, s i ∂μ| ≤ K := fun i ↦ by
    have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun s ↦ s i)
      (hK.mono fun s hs ↦ hs i)
    simpa using h
  have hB : (√t * (2 * K)) ^ 2 = t * (2 * K) ^ 2 := by rw [mul_pow, sq_sqrt ht]
  have h := le_diffEntropy_mixture_of_bounded (ρ := μ) (measurable_scale t) hN
    (c := fun i ↦ √t * ∫ s, s i ∂μ) (B := √t * (2 * K))
    (hK.mono fun s hs i ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← mul_sub, abs_mul, abs_of_nonneg (sqrt_nonneg t)]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (sqrt_nonneg t)
      linarith [hs i, hm i])
    (fun i ↦ integral_const_mul (√t) fun s : Fin n → ℝ ↦ s i)
    (by rw [hB]; refine le_trans (le_of_eq ?_) ht1; ring)
  have h7 : ∀ i, ∫ s, ((√t • s) i - √t * ∫ s, s i ∂μ) ^ 2 ∂μ =
      t * ∫ s, (s i - ∫ s, s i ∂μ) ^ 2 ∂μ := fun i ↦
    integral_scale_sub_sq ht (fun i ↦ ∫ s, s i ∂μ) i
  simp only [h7] at h
  rw [hB, ← Finset.mul_sum] at h
  have e : (n * (t * (2 * K) ^ 2) / N) ^ 2 = t ^ 2 * (n * (2 * K) ^ 2 / N) ^ 2 := by ring
  rw [e] at h
  change _ ≤ diffEntropy (mixtureDensity _ _ _) - _
  linarith

/-- The cube of half-width `K`. -/
private def cube (n : ℕ) (K : ℕ) : Set (Fin n → ℝ) := {s | ∀ i, |s i| ≤ K}

private theorem measurableSet_cube (K : ℕ) : MeasurableSet (cube n K) := by
  have : cube n K = ⋂ i, {s : Fin n → ℝ | |s i| ≤ K} := by ext; simp [cube]
  rw [this]
  exact MeasurableSet.iInter fun i ↦ measurableSet_le (by fun_prop) measurable_const

private theorem monotone_cube : Monotone (cube n) := fun _ _ h _ hs i ↦
  (hs i).trans (by exact_mod_cast h)

private theorem iUnion_cube : ⋃ K, cube n K = Set.univ := by
  refine Set.eq_univ_of_forall fun s ↦ ?_
  obtain ⟨K, hK⟩ := exists_nat_ge (∑ i, |s i|)
  exact Set.mem_iUnion.2 ⟨K, fun i ↦ (Finset.single_le_sum (f := fun i ↦ |s i|)
    (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans hK⟩

omit [IsProbabilityMeasure μ] in
private theorem tendsto_setIntegral_cube {f : (Fin n → ℝ) → ℝ} (hf : Integrable f μ) :
    Tendsto (fun K ↦ ∫ s in cube n K, f s ∂μ) atTop (𝓝 (∫ s, f s ∂μ)) := by
  have h := tendsto_setIntegral_of_monotone (μ := μ) (f := f) measurableSet_cube monotone_cube
    hf.integrableOn
  rwa [iUnion_cube, setIntegral_univ] at h

/-- The power of the signal restricted to the cubes tends to the power of the signal. -/
private theorem tendsto_mul_power_cond (h₂ : ∀ i, Integrable (fun s ↦ s i ^ 2) μ) :
    Tendsto (fun K ↦ μ.real (cube n K)) atTop (𝓝 1) ∧
    Tendsto (fun K ↦ μ.real (cube n K) * ∑ i, ∫ s, (s i - ∫ s, s i ∂(cond μ (cube n K))) ^ 2
      ∂(cond μ (cube n K))) atTop (𝓝 (∑ i, variance (fun s ↦ s i) μ)) := by
  have h1 : ∀ i, Integrable (fun s : Fin n → ℝ ↦ s i) μ := fun i ↦
    ((memLp_two_iff_integrable_sq (measurable_pi_apply i).aestronglyMeasurable).2
      (h₂ i)).integrable one_le_two
  have hw : Tendsto (fun K ↦ μ.real (cube n K)) atTop (𝓝 1) := by
    have h := tendsto_setIntegral_cube (μ := μ) (integrable_const (1 : ℝ))
    simpa using h
  refine ⟨hw, ?_⟩
  have hvar : ∀ i, variance (fun s : Fin n → ℝ ↦ s i) μ =
      ∫ s, s i ^ 2 ∂μ - 1⁻¹ * (∫ s, s i ∂μ) ^ 2 := fun i ↦ by
    have h := variance_eq_sub ((memLp_two_iff_integrable_sq
      (measurable_pi_apply i).aestronglyMeasurable).2 (h₂ i))
    simpa using h
  have hlim : Tendsto (fun K ↦ ∑ i, (∫ s in cube n K, s i ^ 2 ∂μ -
      (μ.real (cube n K))⁻¹ * (∫ s in cube n K, s i ∂μ) ^ 2)) atTop
      (𝓝 (∑ i, variance (fun s ↦ s i) μ)) := by
    simp_rw [hvar]
    exact tendsto_finsetSum _ fun i _ ↦ (tendsto_setIntegral_cube (h₂ i)).sub
      ((hw.inv₀ one_ne_zero).mul ((tendsto_setIntegral_cube (h1 i)).pow 2))
  refine hlim.congr' ?_
  filter_upwards [hw.eventually (lt_mem_nhds one_pos)] with K hK
  have hK0 : μ (cube n K) ≠ 0 := fun h ↦ by simp [Measure.real, h] at hK
  have hp : IsProbabilityMeasure (cond μ (cube n K)) := cond_isProbabilityMeasure hK0
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have i1 := integrable_cond hK0 (h1 i)
  have i2 := integrable_cond hK0 (h₂ i)
  set c := ∫ s, s i ∂(cond μ (cube n K)) with hc
  have e : ∫ s, (s i - c) ^ 2 ∂(cond μ (cube n K)) =
      ∫ s, s i ^ 2 ∂(cond μ (cube n K)) - c ^ 2 := by
    have e1 : (fun s : Fin n → ℝ ↦ (s i - c) ^ 2) = fun s ↦ s i ^ 2 - 2 * c * s i + c ^ 2 := by
      funext s; ring
    have i3 : Integrable (fun s : Fin n → ℝ ↦ s i ^ 2 - 2 * c * s i) (cond μ (cube n K)) :=
      i2.sub (i1.const_mul _)
    rw [e1, integral_add i3 (integrable_const _), integral_sub i2 (i1.const_mul _),
      integral_const_mul, ← hc]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  rw [e, hc, integral_cond_eq, integral_cond_eq]
  field_simp

end Scaled

/-- The entropy power of white Gaussian noise of variance `N` plus `√t` times an independent signal
of law `μ` with finite second moments is `N + t n⁻¹ ∑ᵢ Var(Sᵢ) + o(t)` as `t → 0⁺`. -/
theorem tendsto_entropyPower_gaussian_add_sub_div {n : ℕ} (hn : 0 < n) {N : ℝ} (hN : 0 < N)
    (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (h₂ : Integrable (fun s ↦ ∑ i, s i ^ 2) μ) :
    Tendsto
      (fun t : ℝ ↦ (entropyPower
        (fun x ↦ ∫ s, ∏ i, gaussianPDFReal 0 N.toNNReal (x i - √t * s i) ∂μ) - N) / t)
      (𝓝[>] 0) (𝓝 ((∑ i, variance (fun s ↦ s i) μ) / n)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h₂i : ∀ i, Integrable (fun s : Fin n → ℝ ↦ s i ^ 2) μ := fun i ↦
    h₂.mono' ((measurable_pi_apply i).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact Finset.single_le_sum (f := fun i ↦ s i ^ 2) (fun j _ ↦ sq_nonneg _)
          (Finset.mem_univ i))
  have hdef : ∀ t : ℝ, (fun x : Fin n → ℝ ↦
      ∫ s, ∏ i, gaussianPDFReal 0 N.toNNReal (x i - √t * s i) ∂μ) = scaledMixture N μ t :=
    fun t ↦ rfl
  simp_rw [hdef]
  set V := ∑ i, variance (fun s ↦ s i) μ with hV
  have hVe : ∑ i, ∫ s, (s i - ∫ s, s i ∂μ) ^ 2 ∂μ = V := by
    rw [hV]
    exact Finset.sum_congr rfl fun i _ ↦
      (variance_eq_integral (measurable_pi_apply i).aemeasurable).symm
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · -- the lower bound, from the part of the signal in a large cube
    obtain ⟨hw, hP⟩ := tendsto_mul_power_cond h₂i
    have ha' : a * n < V := by rwa [lt_div_iff₀ hn'] at ha
    obtain ⟨K, hK1, hK2⟩ := ((hw.eventually (lt_mem_nhds one_pos)).and
      (hP.eventually (lt_mem_nhds ha'))).exists
    set w := μ.real (cube n K) with hwdef
    set VK := ∑ i, ∫ s, (s i - ∫ s, s i ∂(cond μ (cube n K))) ^ 2 ∂(cond μ (cube n K))
    have hK0 : μ (cube n K) ≠ 0 := fun h ↦ by simp [hwdef, Measure.real, h] at hK1
    have hp : IsProbabilityMeasure (cond μ (cube n K)) := cond_isProbabilityMeasure hK0
    have hbd : ∀ᵐ s ∂(cond μ (cube n K)), ∀ i, |s i| ≤ (K : ℝ) :=
      ae_cond_mem (measurableSet_cube K)
    set C := n * (2 * (K : ℝ)) ^ 2 / N with hC
    have hlim : Tendsto (fun t : ℝ ↦ 2 * N / n * (w * ((2 * N)⁻¹ * VK - t * C ^ 2))) (𝓝[>] 0)
        (𝓝 (2 * N / n * (w * ((2 * N)⁻¹ * VK - 0 * C ^ 2)))) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      exact Continuous.tendsto (by fun_prop) 0
    have hlt : a < 2 * N / n * (w * ((2 * N)⁻¹ * VK - 0 * C ^ 2)) := by
      have e : 2 * N / n * (w * ((2 * N)⁻¹ * VK - 0 * C ^ 2)) = w * VK / n := by field_simp; ring
      rw [e, lt_div_iff₀ hn']; exact hK2
    have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, C * t < 1 := by
      have h : Tendsto (fun t : ℝ ↦ C * t) (𝓝[>] 0) (𝓝 (C * 0)) :=
        Tendsto.mono_left (Continuous.tendsto (by fun_prop) 0) nhdsWithin_le_nhds
      exact h.eventually (gt_mem_nhds (by simp))
    filter_upwards [hlim.eventually (lt_mem_nhds hlt), hsmall, self_mem_nhdsWithin] with t h1 h2 h3
    have ht : 0 < t := h3
    refine h1.trans_le ?_
    have h4 := le_diffEntropy_scaledMixture_sub hN hbd ht.le h2.le
    have h5 := mul_le_diffEntropy_mixture_sub (measurable_scale t) hN (integrable_scale h₂i t)
      (measurableSet_cube K) hK0
    have h6 : w * (t * ((2 * N)⁻¹ * VK) - t ^ 2 * C ^ 2) ≤
        diffEntropy (scaledMixture N μ t) - diffEntropy (whiteNoiseDensity (n := n) N) :=
      (mul_le_mul_of_nonneg_left h4 hK1.le).trans h5
    set D := diffEntropy (scaledMixture N μ t) - diffEntropy (whiteNoiseDensity (n := n) N)
    rw [le_div_iff₀ ht, entropyPower_eq_mul_exp hn hN]
    have h7 := add_one_le_exp (2 / n * D)
    have h8 : 2 * N / n * (w * ((2 * N)⁻¹ * VK - t * C ^ 2)) * t =
        N * (2 / n * (w * (t * ((2 * N)⁻¹ * VK) - t ^ 2 * C ^ 2))) := by ring
    rw [h8]
    have h9 : 2 / n * (w * (t * ((2 * N)⁻¹ * VK) - t ^ 2 * C ^ 2)) ≤ 2 / n * D :=
      mul_le_mul_of_nonneg_left h6 (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left (h9.trans (by linarith : 2 / n * D ≤
      exp (2 / n * D) - 1)) hN.le]
  · -- the upper bound: the maximum entropy at given second moments
    filter_upwards [self_mem_nhdsWithin] with t h3
    have ht : 0 < t := h3
    refine lt_of_le_of_lt ?_ ha
    rw [div_le_iff₀ ht]
    have h := entropyPower_scaledMixture_le hn hN h₂i ht.le fun i ↦ ∫ s, s i ∂μ
    rw [hVe] at h
    linarith

end InformationTheory
