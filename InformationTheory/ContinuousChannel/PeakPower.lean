module

public import InformationTheory.ContinuousChannel.Basic
public import InformationTheory.Ensembles.Samples
public import InformationTheory.Sampling.Basic
public import Mathlib.Probability.ConditionalProbability

/-! # Signals of limited peak power

A signal of band `W` and duration `T` is the sum `f(t) = ∑ₖ xₖ sinc (π (2Wt - k))` of its `n = 2TW`
samples `xₖ = f(k / 2W)`, `0 ≤ k < n`. Its peak power is at most `S` if `f(t)² ≤ S` at every time
`t`, not only at the sample points (`peakConstraint`). Then each sample satisfies `xₖ² ≤ S`, so the
mean of the squared samples, the average power, is at most `S`. Among densities on `ℝⁿ` whose
samples satisfy `xₖ² ≤ S`, the uniform density on the cube `[-√S, √S]ⁿ` has the largest entropy,
`(n/2) log 4S`.

The filter of triangular characteristic `1 - |f| / W` on the band `[-W, W]` keeps the peak
limitation. The pulse `sin 2πWt / 2πWt`, of flat spectrum `1 / 2W`, becomes
`(1/2) sin² πWt / (πWt)²`, which is never negative, and the shifted pulses at the sample points sum
to `1` at every time (the filter has unit gain at frequency `0`). So a sequence of samples bounded
by `√S` gives, after the filter, a function bounded by `√S` at all times. The mean over the band of
the logarithm of the squared gain is `(1/W) ∫₀^W log ((W - f) / W)² df = -2`.

Independent samples with a common density `f` have the product densities and the entropy `H(f)`
per sample.

In white Gaussian noise the capacity under a peak power limitation depends only on the ratio of the
peak power to the noise power: multiplying the signals and the noise by `√r` multiplies both powers
by `r` and is a bijection of the signals sent and received.

## Main definitions

* `InformationTheory.peakConstraint`
* `InformationTheory.triangleGain`

## Main statements

* `InformationTheory.peakConstraint_subset_powerConstraint`
* `InformationTheory.diffEntropy_le_of_sq_le`, `InformationTheory.diffEntropy_uniform_cube`
* `InformationTheory.bandLimitedOfSpectrum_const`,
  `InformationTheory.bandLimitedOfSpectrum_triangle`:
  the pulse and its response.
* `InformationTheory.hasSum_half_sinc_sq`, `InformationTheory.abs_tsum_triangle_pulse_le`: the
  peak limitation of the output.
* `InformationTheory.integral_log_triangleGain_sq`
* `InformationTheory.hasBlockDensities_of_iIndepFun`, `InformationTheory.hasDiffEntropyRate_prod`
* `InformationTheory.channelCapacity_peakConstraint_mul`,
  `InformationTheory.channelCapacity_peakConstraint_eq_of_div_eq`: the dependence on the ratio of
  the powers.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal

namespace InformationTheory

variable {n : ℕ} {W S : ℝ}

/-- The input laws on `ℝⁿ` whose signals have peak power at most `S`: almost surely the function
of band `W` with the samples `x`, `t ↦ ∑ₖ xₖ sinc (π (2Wt - k))`, has its square at most `S` at
every time. -/
def peakConstraint (W S : ℝ) (n : ℕ) : Set (Measure (Fin n → ℝ)) :=
  {μ | IsProbabilityMeasure μ ∧
    ∀ᵐ x ∂μ, ∀ t : ℝ, (∑ k : Fin n, x k * sinc (π * (2 * W * t - (k : ℕ)))) ^ 2 ≤ S}

/-- A signal of peak power `S` has samples bounded by `√S`. -/
theorem sq_le_of_mem_peakConstraint (hW : 0 < W) {μ : Measure (Fin n → ℝ)}
    (hμ : μ ∈ peakConstraint W S n) : ∀ᵐ x ∂μ, ∀ k, x k ^ 2 ≤ S := by
  filter_upwards [hμ.2] with x hx k
  have h := hx ((k : ℕ) / (2 * W))
  have h1 : ∀ j : Fin n, x j * sinc (π * (2 * W * ((k : ℕ) / (2 * W)) - (j : ℕ))) =
      if j = k then x j else 0 := fun j ↦ by
    have e : π * (2 * W * ((k : ℕ) / (2 * W)) - (j : ℕ)) = (((k : ℕ) - (j : ℕ) : ℤ) : ℝ) * π := by
      push_cast; field_simp
    rw [e]
    split_ifs with hj
    · subst hj; simp
    · have h0 : (((k : ℕ) - (j : ℕ) : ℤ) : ℝ) ≠ 0 := by
        rw [Int.cast_ne_zero, sub_ne_zero]
        exact fun h ↦ hj (Fin.ext (by exact_mod_cast h.symm))
      rw [sinc_of_ne_zero (mul_ne_zero h0 pi_ne_zero), sin_int_mul_pi, zero_div, mul_zero]
  simp_rw [h1] at h
  simpa using h

/-- Since the average power is at most the peak power, an ensemble of peak power `S` has average
power at most `S`. -/
theorem peakConstraint_subset_powerConstraint (hW : 0 < W) :
    peakConstraint W S n ⊆ powerConstraint n S := by
  intro μ hμ
  have := hμ.1
  have hs := sq_le_of_mem_peakConstraint hW hμ
  have hb : ∀ᵐ x ∂μ, ∑ i, x i ^ 2 ≤ n * S := hs.mono fun x hx ↦ by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hx i
  have hi : Integrable (fun x : Fin n → ℝ ↦ ∑ i, x i ^ 2) μ :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) (n * S)
      (hb.mono fun x hx ↦ by
        rwa [norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)])
  refine ⟨hμ.1, hi, ?_⟩
  simpa using integral_mono_ae hi (integrable_const _) hb

private theorem measurableSet_cube (S : ℝ) :
    MeasurableSet (Set.univ.pi fun _ : Fin n ↦ Set.Icc (-√S) √S) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

private theorem volume_cube (S : ℝ) :
    volume (Set.univ.pi fun _ : Fin n ↦ Set.Icc (-√S) √S) = ENNReal.ofReal ((2 * √S) ^ n) := by
  rw [volume_pi_pi]
  simp only [volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by linarith [sqrt_nonneg S])]
  congr 2; ring

private theorem log_volume_cube (hS : 0 < S) :
    log (volume (Set.univ.pi fun _ : Fin n ↦ Set.Icc (-√S) √S)).toReal =
      n / 2 * log (4 * S) := by
  rw [volume_cube, ENNReal.toReal_ofReal (by positivity), log_pow,
    show 4 * S = (2 * √S) ^ 2 by rw [mul_pow, sq_sqrt hS.le]; norm_num, log_pow]
  push_cast; ring

/-- A density on `ℝⁿ` that vanishes outside the cube `xₖ² ≤ S` has entropy at most
`(n/2) log 4S`. -/
theorem diffEntropy_le_of_sq_le (hS : 0 < S) {p : (Fin n → ℝ) → ℝ} (hp : IsProbDensity p)
    (hp₀ : ∀ x, (∃ k, S < x k ^ 2) → p x = 0) (hint : Integrable fun x ↦ negMulLog (p x)) :
    diffEntropy p ≤ n / 2 * log (4 * S) := by
  have h := diffEntropy_le_log_measure (μ := volume) (measurableSet_cube S)
    (by rw [volume_cube]; exact ENNReal.ofReal_ne_top) hp (fun x hx ↦ hp₀ x ?_) hint
  · rwa [log_volume_cube hS] at h
  · by_contra hc
    push Not at hc
    exact hx fun k _ ↦ abs_le.1 (abs_le_sqrt (hc k))

/-- The uniform density on the cube `[-√S, √S]ⁿ` has entropy `(n/2) log 4S`. -/
theorem diffEntropy_uniform_cube (hS : 0 < S) :
    diffEntropy ((Set.univ.pi fun _ : Fin n ↦ Set.Icc (-√S) √S).indicator
      fun _ ↦ (1 / (2 * √S)) ^ n) = n / 2 * log (4 * S) := by
  have hv : volume (Set.univ.pi fun _ : Fin n ↦ Set.Icc (-√S) √S) ≠ 0 := by
    rw [volume_cube, Ne, ENNReal.ofReal_eq_zero, not_le]
    have := sqrt_pos.2 hS
    positivity
  have h := diffEntropy_uniform (μ := volume) (measurableSet_cube (n := n) S) hv
    (by rw [volume_cube]; exact ENNReal.ofReal_ne_top)
  rw [log_volume_cube hS] at h
  rw [← h, volume_cube, ENNReal.toReal_ofReal (by positivity), one_div, inv_pow]

/-- The characteristic `1 - |f| / W` of the triangular filter on the band `[-W, W]`, and `0`
outside. -/
noncomputable def triangleGain (W f : ℝ) : ℝ :=
  max (1 - |f| / W) 0

/-- The pulse of flat spectrum `1 / 2W` on the band `[-W, W]` is `sin 2πWt / 2πWt`. -/
theorem bandLimitedOfSpectrum_const (hW : 0 < W) (t : ℝ) :
    bandLimitedOfSpectrum W (fun _ ↦ (1 / (2 * W) : ℂ)) t = (sinc (2 * π * W * t) : ℂ) := by
  have hW' : (W : ℂ) ≠ 0 := by exact_mod_cast hW.ne'
  by_cases ht : t = 0
  · subst ht
    simp only [bandLimitedOfSpectrum, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      intervalIntegral.integral_const, sinc_zero, Complex.ofReal_one, Complex.real_smul]
    push_cast; field_simp; ring
  · have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
    have hI := Complex.I_ne_zero
    have hc : (2 * π * Complex.I * t : ℂ) ≠ 0 := by simp [ht, pi_ne_zero]
    have h1 : ∀ ν : ℝ, Complex.exp (2 * π * Complex.I * ν * t) =
        Complex.exp ((2 * π * Complex.I * t) * ν) := fun ν ↦ by congr 1; ring
    simp only [bandLimitedOfSpectrum, h1, intervalIntegral.integral_const_mul]
    rw [integral_exp_mul_complex hc, sinc_of_ne_zero (by positivity)]
    push_cast
    rw [Complex.sin]
    have e1 : (2 * π * Complex.I * t * W : ℂ) = 2 * π * W * t * Complex.I := by ring
    have e2 : (2 * π * Complex.I * t * -W : ℂ) = -(2 * π * W * t) * Complex.I := by ring
    rw [e1, e2]
    field_simp
    rw [Complex.I_sq]
    ring

/-- The triangular filter turns the pulse `sin 2πWt / 2πWt` into `(1/2) sin² πWt / (πWt)²`. -/
theorem bandLimitedOfSpectrum_triangle (hW : 0 < W) (t : ℝ) :
    bandLimitedOfSpectrum W (fun f ↦ (triangleGain W f / (2 * W) : ℂ)) t =
      ((1 / 2 * sinc (π * W * t) ^ 2 : ℝ) : ℂ) := by
  have hc1 : Continuous fun ν : ℝ ↦ (triangleGain W ν : ℂ) :=
    Complex.continuous_ofReal.comp (by unfold triangleGain; fun_prop)
  have hc : Continuous fun ν : ℝ ↦ (triangleGain W ν / (2 * W) : ℂ) *
      Complex.exp (2 * π * Complex.I * ν * t) :=
    (hc1.div_const _).mul (by fun_prop)
  have hsplit : bandLimitedOfSpectrum W (fun f ↦ (triangleGain W f / (2 * W) : ℂ)) t =
      ∫ ν in (0 : ℝ)..W, (((1 / W) * ((1 - ν / W) * cos (2 * π * t * ν)) : ℝ) : ℂ) := by
    rw [bandLimitedOfSpectrum, ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    have h2 := intervalIntegral.integral_comp_neg (a := 0) (b := W)
      (fun ν : ℝ ↦ (triangleGain W ν / (2 * W) : ℂ) * Complex.exp (2 * π * Complex.I * ν * t))
    rw [neg_zero] at h2
    have hcn : Continuous fun ν : ℝ ↦ (triangleGain W (-ν) / (2 * W) : ℂ) *
        Complex.exp (2 * π * Complex.I * (-ν : ℝ) * t) := hc.comp continuous_neg
    rw [← h2, ← intervalIntegral.integral_add (hcn.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun ν hν ↦ ?_
    rw [Set.uIcc_of_le hW.le] at hν
    have hg : triangleGain W ν = 1 - ν / W := by
      rw [triangleGain, abs_of_nonneg hν.1, max_eq_left]
      rw [sub_nonneg, div_le_one hW]; exact hν.2
    have hg' : triangleGain W (-ν) = 1 - ν / W := by rw [← hg]; simp [triangleGain]
    have hW' : (W : ℂ) ≠ 0 := by exact_mod_cast hW.ne'
    simp only [hg, hg']
    push_cast
    rw [Complex.cos]
    have e1 : (2 * π * Complex.I * -ν * t : ℂ) = -(2 * π * t * ν) * Complex.I := by ring
    have e2 : (2 * π * Complex.I * ν * t : ℂ) = 2 * π * t * ν * Complex.I := by ring
    rw [e1, e2]
    field_simp
    ring
  rw [hsplit, intervalIntegral.integral_ofReal]
  congr 1
  rw [intervalIntegral.integral_const_mul]
  by_cases ht : t = 0
  · subst ht
    have hd : ∀ ν ∈ Set.uIcc 0 W, HasDerivAt (fun ν : ℝ ↦ ν - ν ^ 2 / (2 * W)) (1 - ν / W) ν :=
      fun ν _ ↦ by
        have h := (hasDerivAt_id ν).sub (((hasDerivAt_id ν).pow 2).div_const (2 * W))
        refine h.congr_deriv ?_
        simp only [id]; field_simp; norm_num; ring
    simp only [mul_zero, zero_mul, cos_zero, mul_one, sinc_zero, one_pow]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    field_simp; ring
  · set c := 2 * π * t with hcdef
    have hc0 : c ≠ 0 := by rw [hcdef]; exact mul_ne_zero (by positivity) ht
    have hd : ∀ ν ∈ Set.uIcc 0 W, HasDerivAt
        (fun ν : ℝ ↦ (1 - ν / W) * (sin (c * ν) / c) - cos (c * ν) / (c ^ 2 * W))
        ((1 - ν / W) * cos (c * ν)) ν := fun ν _ ↦ by
      have hl : HasDerivAt (fun ν : ℝ ↦ c * ν) c ν := by
        simpa using (hasDerivAt_id ν).const_mul c
      have h := ((((hasDerivAt_id ν).div_const W).const_sub 1).mul
        (hl.sin.div_const c)).sub (hl.cos.div_const (c ^ 2 * W))
      refine h.congr_deriv ?_
      simp only [id]; field_simp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hx : π * W * t ≠ 0 := by positivity
    have hcos : cos (c * W) = 1 - 2 * sin (π * W * t) ^ 2 := by
      rw [show c * W = 2 * (π * W * t) by rw [hcdef]; ring, cos_two_mul,
        ← cos_sq_add_sin_sq (π * W * t)]
      ring
    rw [sinc_of_ne_zero hx, hcos, hcdef]
    simp only [mul_zero, sin_zero, cos_zero]
    field_simp
    ring

/-- The responses of the triangular filter to the pulses at the sample points sum to `1` at every
time: `∑ₖ (1/2) sinc² (πW (t - k / 2W)) = 1`. -/
theorem hasSum_half_sinc_sq (hW : 0 < W) (t : ℝ) :
    HasSum (fun k : ℤ ↦ 1 / 2 * sinc (π * W * (t - k / (2 * W))) ^ 2) 1 := by
  have key : ∀ s : ℝ, HasSum (fun l : ℤ ↦ sinc (π * (s - l)) ^ 2) 1 := fun s ↦ by
    have h := hasSum_sinc_mul_sinc (W := 1 / 2) (by norm_num) s s
    simpa [← sq] using h
  have h0 : HasSum (fun l : ℤ ↦ 1 / 2 * sinc (π * W * (t - (2 * l : ℤ) / (2 * W))) ^ 2)
      (1 / 2 * 1) := by
    refine ((key (W * t)).mul_left (1 / 2)).congr_fun fun l ↦ ?_
    congr 3; push_cast; field_simp
  have h1 : HasSum (fun l : ℤ ↦ 1 / 2 * sinc (π * W * (t - (2 * l + 1 : ℤ) / (2 * W))) ^ 2)
      (1 / 2 * 1) := by
    refine ((key (W * t - 1 / 2)).mul_left (1 / 2)).congr_fun fun l ↦ ?_
    congr 3; push_cast; field_simp; ring
  have i0 : Function.Injective fun l : ℤ ↦ 2 * l := fun a b h ↦ by simpa using h
  have i1 : Function.Injective fun l : ℤ ↦ 2 * l + 1 := fun a b h ↦ by simpa using h
  have hc : IsCompl (Set.range fun l : ℤ ↦ 2 * l) (Set.range fun l : ℤ ↦ 2 * l + 1) := by
    convert Int.isCompl_even_odd using 1
    · ext n; simp [even_iff_exists_two_mul]
    · ext n; simp [Odd]
  set g : ℤ → ℝ := fun k ↦ 1 / 2 * sinc (π * W * (t - k / (2 * W))) ^ 2 with hg
  have h2 : HasSum (g ∘ fun l : ℤ ↦ 2 * l) (1 / 2 * 1) := h0
  have h3 : HasSum (g ∘ fun l : ℤ ↦ 2 * l + 1) (1 / 2 * 1) := h1
  have h := HasSum.add_isCompl (f := g) hc (i0.hasSum_range_iff.2 h2) (i1.hasSum_range_iff.2 h3)
  norm_num at h
  exact h

/-- The output of the triangular filter for samples bounded by `√S` is bounded by `√S` at all
times: `|∑ₖ xₖ (1/2) sinc² (πW (t - k / 2W))| ≤ √S` when every `|xₖ| ≤ √S`. -/
theorem abs_tsum_triangle_pulse_le (hW : 0 < W) {x : ℤ → ℝ} (hx : ∀ k, |x k| ≤ √S) (t : ℝ) :
    |∑' k : ℤ, x k * (1 / 2 * sinc (π * W * (t - k / (2 * W))) ^ 2)| ≤ √S := by
  have h := (hasSum_half_sinc_sq hW t).mul_left √S
  rw [mul_one] at h
  rw [← norm_eq_abs]
  refine tsum_of_norm_bounded h fun k ↦ ?_
  rw [norm_mul, norm_eq_abs, norm_of_nonneg (by positivity :
    0 ≤ 1 / 2 * sinc (π * W * (t - k / (2 * W))) ^ 2)]
  exact mul_le_mul_of_nonneg_right (hx k) (by positivity)

/-- The mean over the band of the logarithm of the squared gain of the triangular filter:
`∫₀^W log ((W - f) / W)² df = -2W`. -/
theorem integral_log_triangleGain_sq (hW : 0 < W) :
    ∫ f in (0 : ℝ)..W, log (((W - f) / W) ^ 2) = -2 * W := by
  have h1 : ∀ f : ℝ, log (((W - f) / W) ^ 2) = 2 * log (1 - f / W) := fun f ↦ by
    rw [log_pow, sub_div, div_self hW.ne']; norm_num
  simp_rw [h1]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_div (fun x ↦ log x) hW.ne', div_self hW.ne', integral_log]
  simp

section Independent

variable {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]

/-- Independent samples with the common density `f` have the product densities. -/
theorem hasBlockDensities_of_iIndepFun {X : ℤ → Ω → ℝ} {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hfm : AEMeasurable f) (hX : ∀ k, Measurable (X k)) (hind : iIndepFun X prob)
    (hlaw : ∀ k, HasLaw (X k) (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) prob) :
    HasBlockDensities X prob fun _ x ↦ ∏ i, f (x i) :=
  hasBlockDensities_of_iIndepFun_withDensity hf hfm hX hind fun k ↦ (hlaw k).map_eq

/-- The product of `n` copies of a density `f` of finite entropy has the entropy `n H(f)`. -/
theorem diffEntropy_prod (n : ℕ) {f : ℝ → ℝ} (hf : IsProbDensity f)
    (hint : Integrable fun x ↦ negMulLog (f x)) :
    diffEntropy (fun x : Fin n → ℝ ↦ ∏ i, f (x i)) = n * diffEntropy f :=
  diffEntropy_fintype_prod n hf.2.1 hf.2.2 hint

/-- Independent samples with a common density `f` of finite entropy have the entropy `H(f)` per
sample. -/
theorem hasDiffEntropyRate_prod {f : ℝ → ℝ} (hf : IsProbDensity f)
    (hint : Integrable fun x ↦ negMulLog (f x)) :
    HasDiffEntropyRate (fun _ x ↦ ∏ i, f (x i)) (diffEntropy f) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [diffEntropy_prod n hf hint, mul_div_cancel_left₀ _ hn']

end Independent

section Scaling

variable {N r : ℝ}

/-- White noise multiplied by `√r` is white noise of power `r N`. -/
theorem map_smul_whiteNoise (hr : 0 ≤ r) (n : ℕ) (N : ℝ) :
    (whiteNoise n N).map (fun z ↦ √r • z) = whiteNoise n (r * N) := by
  have h1 : (gaussianReal 0 N.toNNReal).map (√r * ·) = gaussianReal 0 (r * N).toNNReal := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    rw [NNReal.coe_mul, NNReal.coe_mk, sq_sqrt hr, toNNReal_mul hr, NNReal.coe_mul,
      coe_toNNReal r hr]
  have h2 : ∀ _ : Fin n, AEMeasurable (√r * ·) (gaussianReal 0 N.toNNReal) := fun _ ↦ by fun_prop
  rw [whiteNoise, whiteNoise, ← h1]
  exact Measure.pi_map_pi h2

/-- The signals of peak power `S` multiplied by `√r` have peak power `r S`. -/
theorem map_smul_mem_peakConstraint (hr : 0 < r) {μ : Measure (Fin n → ℝ)}
    (hμ : μ ∈ peakConstraint W S n) :
    μ.map (fun x ↦ √r • x) ∈ peakConstraint W (r * S) n := by
  have := hμ.1
  have hm : Measurable fun x : Fin n → ℝ ↦ √r • x := measurable_const_smul _
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, ?_⟩
  have he : MeasurableEmbedding fun x : Fin n → ℝ ↦ √r • x :=
    measurableEmbedding_const_smul₀ (sqrt_pos.2 hr).ne'
  rw [he.ae_map_iff]
  filter_upwards [hμ.2] with x hx t
  have h : ∑ k : Fin n, (√r • x) k * sinc (π * (2 * W * t - (k : ℕ))) =
      √r * ∑ k : Fin n, x k * sinc (π * (2 * W * t - (k : ℕ))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [h, mul_pow, sq_sqrt hr.le]
  exact mul_le_mul_of_nonneg_left (hx t) hr.le

/-- The rate of transmission does not change when the signal and the white noise are multiplied by
`√r`. -/
theorem mutualInfoMeasure_map_smul_whiteNoise (hr : 0 < r) (μ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] (N : ℝ) :
    mutualInfoMeasure (μ.map (fun x ↦ √r • x) ⊗ₘ additiveNoiseKernel (whiteNoise n (r * N))) =
      mutualInfoMeasure (μ ⊗ₘ additiveNoiseKernel (whiteNoise n N)) := by
  set e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) := MeasurableEquiv.smul₀ (√r) (sqrt_pos.2 hr).ne' with he
  have hm : Measurable fun x : Fin n → ℝ ↦ √r • x := measurable_const_smul _
  have hcoe : ⇑e = fun x ↦ √r • x := rfl
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) hm.aemeasurable).2 inferInstance
  have hg : Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (p.1, p.1 + p.2) :=
    measurable_fst.prodMk measurable_add
  rw [← mutualInfoMeasure_map_prodMap_measurableEquiv e e
      (μ ⊗ₘ additiveNoiseKernel (whiteNoise n N)),
    compProd_additiveNoiseKernel, compProd_additiveNoiseKernel, hcoe, ← map_smul_whiteNoise hr.le,
    Measure.map_prod_map _ _ hm hm, Measure.map_map hg (hm.prodMap hm),
    Measure.map_map (hm.prodMap hm) hg]
  congr 2
  funext p
  simp [smul_add]

private theorem channelCapacity_peakConstraint_le_mul (hr : 0 < r) (n : ℕ) (W S N : ℝ) :
    channelCapacity (additiveNoiseKernel (whiteNoise n N)) (peakConstraint W S n) ≤
      channelCapacity (additiveNoiseKernel (whiteNoise n (r * N))) (peakConstraint W (r * S) n) :=
  iSup₂_le fun μ hμ ↦ by
    have := hμ.1
    rw [← mutualInfoMeasure_map_smul_whiteNoise hr μ N]
    exact le_iSup₂ (f := fun μ (_ : μ ∈ peakConstraint W (r * S) n) ↦
      mutualInfoMeasure (μ ⊗ₘ additiveNoiseKernel (whiteNoise n (r * N)))) _
      (map_smul_mem_peakConstraint hr hμ)

/-- Multiplying the peak power and the power of the white noise by `r` leaves the capacity of the
blocks of `n` samples unchanged. -/
theorem channelCapacity_peakConstraint_mul (hr : 0 < r) (n : ℕ) (W S N : ℝ) :
    channelCapacity (additiveNoiseKernel (whiteNoise n (r * N))) (peakConstraint W (r * S) n) =
      channelCapacity (additiveNoiseKernel (whiteNoise n N)) (peakConstraint W S n) := by
  refine le_antisymm ?_ (channelCapacity_peakConstraint_le_mul hr n W S N)
  have h := channelCapacity_peakConstraint_le_mul (inv_pos.2 hr) n W (r * S) (r * N)
  rwa [inv_mul_cancel_left₀ hr.ne', inv_mul_cancel_left₀ hr.ne'] at h

/-- The capacity of the blocks of `n` samples under a peak power limitation, in white Gaussian
noise, depends on the ratio of the peak power to the noise power only. -/
theorem channelCapacity_peakConstraint_eq_of_div_eq {S' N' : ℝ} (hN : 0 < N) (hN' : 0 < N')
    (h : S / N = S' / N') (n : ℕ) (W : ℝ) :
    channelCapacity (additiveNoiseKernel (whiteNoise n N)) (peakConstraint W S n) =
      channelCapacity (additiveNoiseKernel (whiteNoise n N')) (peakConstraint W S' n) := by
  have h1 := channelCapacity_peakConstraint_mul (div_pos hN' hN) n W S N
  rw [div_mul_cancel₀ _ hN.ne', show N' / N * S = S' by
    rw [div_mul_eq_mul_div, mul_div_assoc, h, mul_div_cancel₀ _ hN'.ne']] at h1
  exact h1.symm

end Scaling

end InformationTheory
