module

public import InformationTheory.Ensembles.FilterEntropy
public import InformationTheory.Ensembles.AEP
public import InformationTheory.Ensembles.Samples
public import InformationTheory.Sampling.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.AtTopBot.Interval

/-! # The entropy per sample of a filtered sequence

A filter acts on a sequence of samples by the discrete convolution
`Y k = ∑ⱼ h j * X (k - j)`; its frequency response is `H(ν) = ∑ⱼ h j e^{-2πijν}`, of period `1`, and
`h j = ∫_{-1/2}^{1/2} H(ν) e^{2πijν} dν` (`impulseResponse`). For a summable `h` the convolution is
the sum `filterSeq h X`; for a square integrable frequency response, `h` is only square summable,
and the output is the limit in `L²` of the symmetric partial sums (`IsFilterOutput`). For a
stationary sequence of finite power with entropy `H₁` per sample, the output has entropy
`H₁ + ∫_{-1/2}^{1/2} log |H(ν)| dν` per sample; when the integral is `-∞`, in particular when the
filter stops a set of frequencies of positive measure, the entropy per sample tends to `-∞`. For
Gaussian sequences this is the formula of Kolmogorov and Szegő for the entropy per sample in terms
of the spectral density.

A filter of characteristic `Y` on the band `[-W, W]` acts on the samples at the points `k / 2W` by
the discrete convolution with `filterCoeff W Y` (`InformationTheory.hasSum_filterCoeff_mul_sample`);
for a real filter (`Y(-f) = conj (Y f)`) these coefficients are real, and the frequency response of
the convolution is `ν ↦ Y(2Wν)`.

The power gain of a filter over the band `[0, W]`, `exp ((1/W) ∫₀^W log A(f)² df)` for the gain
`A(f) = |Y(f)|`, is the geometric mean of `A²` over the band.

## Main definitions

* `InformationTheory.filterSeq`, `InformationTheory.freqResponse`
* `InformationTheory.impulseResponse`, `InformationTheory.IsFilterOutput`
* `InformationTheory.filterPowerGain`

## Main statements

* `InformationTheory.HasDiffEntropyRate.filterSeq`,
  `InformationTheory.HasDiffEntropyRate.of_isFilterOutput`,
  `InformationTheory.tendsto_atBot_of_isFilterOutput`
* `InformationTheory.freqResponse_filterCoeff`, `InformationTheory.filterCoeff_eq_impulseResponse`
* `InformationTheory.filterPowerGain_comp_div`: the power gain does not depend on the width of the
  band when the gain is a function of `f / W`.
-/

@[expose] public section

open MeasureTheory Real Filter Topology

namespace InformationTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The sequence `Y k = ∑ⱼ h j * X (k - j)`, the output of the filter of impulse response `h`. -/
noncomputable def filterSeq (h : ℤ → ℝ) (X : ℤ → Ω → ℝ) : ℤ → Ω → ℝ :=
  fun k ω ↦ ∑' j, h j * X (k - j) ω

/-- The frequency response `ν ↦ ∑ⱼ h j e^{-2πijν}` of the filter of impulse response `h`. -/
noncomputable def freqResponse (h : ℤ → ℝ) (ν : ℝ) : ℂ :=
  ∑' j : ℤ, (h j : ℂ) * Complex.exp (-(2 * π * Complex.I * j * ν))

/-- The impulse response `j ↦ ∫_{-1/2}^{1/2} R(ν) e^{2πijν} dν` of the filter of frequency
response `R` on `(-1/2, 1/2]`. -/
noncomputable def impulseResponse (R : ℝ → ℂ) (j : ℤ) : ℂ :=
  ∫ ν in (-1 / 2 : ℝ)..(1 / 2), R ν * Complex.exp (2 * π * Complex.I * j * ν)

/-- `Z` is the output of the filter of impulse response `h` on `X`: for every `k`, the symmetric
partial sums `∑_{|j| ≤ M} h j * X (k - j)` tend to `Z k` in `L²(P)`. -/
def IsFilterOutput (h : ℤ → ℝ) (X Z : ℤ → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ k, Tendsto (fun M : ℕ ↦
    eLpNorm (fun ω ↦ ∑ j ∈ Finset.Icc (-(M : ℤ)) M, h j * X (k - j) ω - Z k ω) 2 P) atTop (𝓝 0)

/-- The power gain of a filter of gain `A` over the band `[0, W]`:
`exp ((1/W) ∫₀^W log A(f)² df)`, the geometric mean of `A²` over the band. -/
noncomputable def filterPowerGain (W : ℝ) (A : ℝ → ℝ) : ℝ :=
  exp ((1 / W) * ∫ f in (0 : ℝ)..W, log (A f ^ 2))

section Circle

open AddCircle

/-- The impulse response of a function `R` with `R(-ν) = conj (R ν)` is real. -/
theorem impulseResponse_re {R : ℝ → ℂ} (hRconj : ∀ ν, R (-ν) = (starRingEnd ℂ) (R ν)) (j : ℤ) :
    ((impulseResponse R j).re : ℂ) = impulseResponse R j := by
  have h1 : (starRingEnd ℂ) (impulseResponse R j) = impulseResponse R j := by
    rw [impulseResponse]
    rw [show (starRingEnd ℂ) (∫ ν in (-1 / 2 : ℝ)..(1 / 2),
        R ν * Complex.exp (2 * π * Complex.I * j * ν)) = ∫ ν in (-1 / 2 : ℝ)..(1 / 2),
          (starRingEnd ℂ) (R ν * Complex.exp (2 * π * Complex.I * j * ν)) from by
      simp only [intervalIntegral, map_sub, integral_conj]]
    have h2 : ∀ ν : ℝ, (starRingEnd ℂ) (R ν * Complex.exp (2 * π * Complex.I * j * ν)) =
        (fun ν : ℝ ↦ R ν * Complex.exp (2 * π * Complex.I * j * ν)) (-ν) := fun ν ↦ by
      simp only
      rw [map_mul, ← hRconj, ← Complex.exp_conj]
      congr 2
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast]
      push_cast
      ring
    simp_rw [h2]
    rw [intervalIntegral.integral_comp_neg
      (fun ν : ℝ ↦ R ν * Complex.exp (2 * π * Complex.I * j * ν))]
    norm_num
  exact Complex.conj_eq_iff_re.1 h1

/-- The impulse response as Fourier coefficients of the function on the circle `ℝ / ℤ`. -/
theorem fourierCoeff_liftIoc_eq_impulseResponse (R : ℝ → ℂ) (n : ℤ) :
    fourierCoeff (liftIoc (1 : ℝ) (-1 / 2) R) n = impulseResponse R (-n) := by
  rw [fourierCoeff_liftIoc_eq, fourierCoeffOn_eq_integral, impulseResponse]
  norm_num
  refine intervalIntegral.integral_congr fun ν _ ↦ ?_
  rw [mul_comm]
  congr 1
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast]
  ring

/-- The coefficients of the symmetric partial sums of a filter, on the powers of the shift. -/
noncomputable def filterPartial (h : ℤ → ℝ) (M : ℕ) : ℤ →₀ ℝ :=
  Finsupp.onFinset (Finset.Icc (-(M : ℤ)) M)
    (fun j ↦ if j ∈ Finset.Icc (-(M : ℤ)) M then h (-j) else 0)
    fun j hj ↦ by
      by_contra hcon
      simp [hcon] at hj

theorem sum_filterPartial (h : ℤ → ℝ) (M : ℕ) {E : Type*} [AddCommMonoid E] (f : ℤ → ℝ → E)
    (hf : ∀ j, f j 0 = 0) :
    (filterPartial h M).sum f = ∑ j ∈ Finset.Icc (-(M : ℤ)) M, f (-j) (h j) := by
  rw [filterPartial, Finsupp.onFinset_sum _ hf]
  refine Finset.sum_nbij' (fun j ↦ -j) (fun j ↦ -j) ?_ ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
  · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
  · intro j _; simp
  · intro j _; simp
  · intro j hj; simp only [hj, ite_true, neg_neg]

/-- The trigonometric polynomials of the partial sums of a filter tend to its frequency response in
`L²` of the circle. -/
theorem tendsto_trigPoly_filterPartial {R : ℝ → ℂ}
    (hR : MemLp R 2 (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))))
    (hRconj : ∀ ν, R (-ν) = (starRingEnd ℂ) (R ν)) :
    MemLp (liftIoc (1 : ℝ) (-1 / 2) R) 2 circleMeasure ∧
    Tendsto (fun M ↦ eLpNorm (trigPoly (filterPartial (fun j ↦ (impulseResponse R j).re) M) -
      liftIoc (1 : ℝ) (-1 / 2) R) 2 circleMeasure) atTop (𝓝 0) := by
  have hR' : MemLp R 2 (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1))) := by
    rwa [show (-1 / 2 + 1 : ℝ) = 1 / 2 by norm_num]
  have hL : MemLp (liftIoc (1 : ℝ) (-1 / 2) R) 2 circleMeasure := hR'.memLp_liftIoc.haarAddCircle
  refine ⟨hL, ?_⟩
  have h1 := (hasSum_fourier_series_L2 hL.toLp).comp (Finset.tendsto_Icc_neg (R := ℤ))
  have h2 : ∀ M : ℕ, ((∑ n ∈ Finset.Icc (-(M : ℤ)) M,
      fourierCoeff (hL.toLp : UnitAddCircle → ℂ) n • fourierLp (T := (1 : ℝ)) 2 n :
        Lp ℂ 2 circleMeasure) : UnitAddCircle → ℂ) =ᵐ[circleMeasure]
      trigPoly (filterPartial (fun j ↦ (impulseResponse R j).re) M) := by
    intro M
    have h3 : ∀ᵐ θ ∂circleMeasure, ∀ n : ℤ,
        ((fourierCoeff (hL.toLp : UnitAddCircle → ℂ) n • fourierLp (T := (1 : ℝ)) 2 n :
          Lp ℂ 2 circleMeasure) : UnitAddCircle → ℂ) θ =
          ((impulseResponse R (-n)).re : ℂ) * fourier n θ := ae_all_iff.2 fun n ↦ by
      filter_upwards [Lp.coeFn_smul (fourierCoeff (hL.toLp : UnitAddCircle → ℂ) n)
        (fourierLp (T := (1 : ℝ)) 2 n), coeFn_fourierLp (T := (1 : ℝ)) 2 n] with θ a1 a2
      rw [a1, Pi.smul_apply, a2, fourierCoeff_congr_ae hL.coeFn_toLp,
        fourierCoeff_liftIoc_eq_impulseResponse, impulseResponse_re hRconj, smul_eq_mul]
    filter_upwards [Lp.coeFn_finsetSum (Finset.Icc (-(M : ℤ)) M) fun n ↦
      fourierCoeff (hL.toLp : UnitAddCircle → ℂ) n • fourierLp (T := (1 : ℝ)) 2 n, h3] with θ a1 a2
    rw [a1, Finset.sum_apply, trigPoly, sum_filterPartial _ _ _ fun j ↦ by simp]
    rw [Finset.sum_congr rfl fun n _ ↦ a2 n]
    refine Finset.sum_nbij' (fun j ↦ -j) (fun j ↦ -j) ?_ ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
    · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
    · intro j _; simp
    · intro j _; simp
    · intro j _; simp only [neg_neg]
  have h4 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ hL.toLp).1 h1
  refine h4.congr fun M ↦ eLpNorm_congr_ae ?_
  filter_upwards [h2 M, hL.coeFn_toLp] with θ a1 a2
  rw [Pi.sub_apply, Pi.sub_apply, a2, ← a1]
  rfl

theorem circleMeasure_eq_volume : circleMeasure = (volume : Measure UnitAddCircle) := by
  rw [volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

/-- The map from `(-1/2, 1/2]` to the circle preserves the measure. -/
theorem measurePreserving_coe_circle : MeasurePreserving ((↑) : ℝ → UnitAddCircle)
    (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))) circleMeasure := by
  have h := UnitAddCircle.measurePreserving_mk (-1 / 2)
  rw [show (-1 / 2 + 1 : ℝ) = 1 / 2 by norm_num] at h
  rw [circleMeasure_eq_volume]
  exact h

theorem ae_liftIoc_coe {E : Type*} (f : ℝ → E) :
    ∀ᵐ ν : ℝ ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))),
      liftIoc (1 : ℝ) (-1 / 2) f (ν : UnitAddCircle) = f ν := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with ν hν
  exact liftIoc_coe_apply (by rwa [show (-1 / 2 + 1 : ℝ) = 1 / 2 by norm_num])

/-- The conditions on the logarithm of the modulus, on the circle and on `(-1/2, 1/2]`. -/
theorem circle_transfer {R : ℝ → ℂ}
    (hR : MemLp R 2 (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2)))) :
    ((∀ᵐ θ ∂circleMeasure, liftIoc (1 : ℝ) (-1 / 2) R θ ≠ 0) ↔
      ∀ᵐ ν ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))), R ν ≠ 0) ∧
    (Integrable (fun θ ↦ log ‖liftIoc (1 : ℝ) (-1 / 2) R θ‖) circleMeasure ↔
      IntervalIntegrable (fun ν ↦ log ‖R ν‖) volume (-1 / 2) (1 / 2)) ∧
    meanLog (liftIoc (1 : ℝ) (-1 / 2) R) = ∫ ν in (-1 / 2 : ℝ)..(1 / 2), log ‖R ν‖ := by
  have hR' : MemLp R 2 (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1))) := by
    rwa [show (-1 / 2 + 1 : ℝ) = 1 / 2 by norm_num]
  have hL : MemLp (liftIoc (1 : ℝ) (-1 / 2) R) 2 circleMeasure := hR'.memLp_liftIoc.haarAddCircle
  have hm := hL.aestronglyMeasurable
  have hmp := measurePreserving_coe_circle
  have hae := ae_liftIoc_coe R
  refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, ?_, ?_⟩
  · filter_upwards [hmp.quasiMeasurePreserving.ae h, hae] with ν h1 h2
    rwa [h2] at h1
  · have hs : NullMeasurableSet {θ | liftIoc (1 : ℝ) (-1 / 2) R θ = 0} circleMeasure :=
      hm.aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton 0)
    have h0 : circleMeasure {θ | liftIoc (1 : ℝ) (-1 / 2) R θ = 0} = 0 := by
      rw [← hmp.measure_preimage hs]
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [h, hae] with ν h1 h2 h3
      have h4 : liftIoc (1 : ℝ) (-1 / 2) R (ν : UnitAddCircle) = 0 := h3
      exact h1 (h2 ▸ h4)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with θ hθ using hθ
  · have hlm : AEStronglyMeasurable (fun θ ↦ log ‖liftIoc (1 : ℝ) (-1 / 2) R θ‖) circleMeasure :=
      (measurable_log.comp_aemeasurable hm.norm.aemeasurable).aestronglyMeasurable
    rw [← hmp.integrable_comp hlm, intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    refine integrable_congr ?_
    filter_upwards [hae] with ν h2
    simp only [Function.comp_apply, h2]
  · have h1 : (fun θ ↦ log ‖liftIoc (1 : ℝ) (-1 / 2) R θ‖) =
        liftIoc (1 : ℝ) (-1 / 2) fun ν ↦ log ‖R ν‖ := rfl
    rw [meanLog, h1, circleMeasure_eq_volume, integral_liftIoc_eq_intervalIntegral]
    norm_num

/-- The frequency response of a summable impulse response, as a function on the circle. -/
theorem freqResponse_eq_circle (h : ℤ → ℝ) (ν : ℝ) :
    freqResponse h ν = ∑' i : ℤ, fourier i (ν : UnitAddCircle) • ((h (-i) : ℝ) : ℂ) := by
  rw [freqResponse, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun j ↦ ?_
  rw [Equiv.neg_apply, fourier_coe_apply, smul_eq_mul, mul_comm]
  congr 2
  push_cast
  ring

theorem liftIoc_freqResponse (h : ℤ → ℝ) : liftIoc (1 : ℝ) (-1 / 2) (freqResponse h) =
    fun θ : UnitAddCircle ↦ ∑' i : ℤ, fourier i θ • ((h (-i) : ℝ) : ℂ) := by
  ext θ
  obtain ⟨ν, hν, rfl⟩ : ∃ ν ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1), (ν : UnitAddCircle) = θ :=
    ⟨equivIoc (1 : ℝ) (-1 / 2) θ, (equivIoc (1 : ℝ) (-1 / 2) θ).2, by simp⟩
  rw [liftIoc_coe_apply hν, freqResponse_eq_circle]

/-- The impulse response of the frequency response of a summable `h` is `h`. -/
theorem impulseResponse_freqResponse {h : ℤ → ℝ} (hh : Summable h) (j : ℤ) :
    impulseResponse (freqResponse h) j = h j := by
  have h1 := fourierCoeff_liftIoc_eq_impulseResponse (freqResponse h) (-j)
  rw [neg_neg] at h1
  rw [← h1, liftIoc_freqResponse]
  have h2 : Summable fun i : ℤ ↦ ‖((h (-i) : ℝ) : ℂ)‖ := by
    simp only [Complex.norm_real]
    exact ((Equiv.neg ℤ).summable_iff.2 hh).norm
  rw [fourierCoeff_tsum_fourier_smul h2]
  simp

theorem memLp_freqResponse {h : ℤ → ℝ} (hh : Summable h) :
    MemLp (freqResponse h) 2 (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))) := by
  have hb : ∀ (j : ℤ) (ν : ℝ), ‖(h j : ℂ) * Complex.exp (-(2 * π * Complex.I * j * ν))‖ ≤ ‖h j‖ :=
    fun j ν ↦ by
      rw [norm_mul, Complex.norm_real, show -(2 * π * Complex.I * j * ν) =
        ((-(2 * π * j * ν) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I,
        mul_one]
  have hc : Continuous (freqResponse h) :=
    continuous_tsum (fun j ↦ by fun_prop) hh.norm hb
  refine MemLp.of_bound hc.aestronglyMeasurable (∑' j, ‖h j‖) (ae_of_all _ fun ν ↦ ?_)
  exact tsum_of_norm_bounded hh.norm.hasSum fun j ↦ hb j ν

theorem freqResponse_neg (h : ℤ → ℝ) (ν : ℝ) :
    freqResponse h (-ν) = (starRingEnd ℂ) (freqResponse h ν) := by
  rw [freqResponse, freqResponse, Complex.conj_tsum]
  refine tsum_congr fun j ↦ ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast]
  push_cast
  ring

end Circle

section PathSpace

variable {P : Measure Ω} {X Z : ℤ → Ω → ℝ}

/-- The shift by `k` on the sequences indexed by `ℤ`. -/
def pathShift (k : ℤ) (ω : ℤ → ℝ) : ℤ → ℝ :=
  fun i ↦ ω (i + k)

theorem measurable_pathShift (k : ℤ) : Measurable (pathShift k) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (i + k)

theorem pathShift_one : pathShift 1 = sampleShift := rfl

/-- The shifts preserve the law of a stationary sequence. -/
theorem isShiftAction_pathShift (hstat : IsStationarySequence X P) :
    IsShiftAction pathShift (sampleLaw X P) := by
  have hadd : ∀ (a b : ℤ) (ω : ℤ → ℝ), pathShift (a + b) ω = pathShift a (pathShift b ω) :=
    fun a b ω ↦ by ext i; simp only [pathShift, add_assoc]
  have hzero : ∀ ω : ℤ → ℝ, pathShift 0 ω = ω := fun ω ↦ by ext i; simp [pathShift]
  have h1 : ∀ n : ℕ, MeasurePreserving (pathShift n) (sampleLaw X P) (sampleLaw X P) := fun n ↦ by
    have h := hstat.iterate n
    have e : sampleShift^[n] = pathShift n := by
      ext ω k; rw [iterate_sampleShift]; rfl
    rwa [e] at h
  refine ⟨hzero, hadd, fun a ↦ ?_⟩
  obtain ⟨n, rfl | rfl⟩ := a.eq_nat_or_neg
  · exact h1 n
  · refine ⟨measurable_pathShift _, ?_⟩
    conv_lhs => rw [← (h1 n).map_eq]
    rw [Measure.map_map (measurable_pathShift _) (measurable_pathShift _)]
    have : pathShift (-(n : ℤ)) ∘ pathShift n = id := by
      ext ω : 1
      rw [Function.comp_apply, ← hadd, neg_add_cancel, hzero, id]
    rw [this, Measure.map_id]

theorem measurePreserving_path (hX : ∀ k, Measurable (X k)) :
    MeasurePreserving (fun ω k ↦ X k ω) P (sampleLaw X P) :=
  ⟨Measurable.of_eval fun k ↦ hX k, rfl⟩

theorem memLp_coord (hX : ∀ k, Measurable (X k)) (h₂ : Integrable (fun ω ↦ X 0 ω ^ 2) P) :
    MemLp (fun ω : ℤ → ℝ ↦ ω 0) 2 (sampleLaw X P) := by
  have h1 : MemLp (X 0) 2 P := (memLp_two_iff_integrable_sq (hX 0).aestronglyMeasurable).2 h₂
  have h2 := (measurePreserving_path (P := P) hX).map_eq
  rw [← h2, memLp_map_measure_iff (measurable_pi_apply 0).aestronglyMeasurable
    (measurePreserving_path (P := P) hX).measurable.aemeasurable]
  exact h1

theorem memLp_apply (hX : ∀ k, Measurable (X k)) (hstat : IsStationarySequence X P)
    (h₂ : Integrable (fun ω ↦ X 0 ω ^ 2) P) (k : ℤ) :
    MemLp (X k) 2 P ∧ eLpNorm (X k) 2 P = eLpNorm (X 0) 2 P := by
  have hx := memLp_coord hX h₂
  have hσ := isShiftAction_pathShift hstat
  have hπ := measurePreserving_path (P := P) hX
  have h1 : ∀ k, X k = (fun ω : ℤ → ℝ ↦ ω 0) ∘ (pathShift k ∘ fun ω k ↦ X k ω) := fun k ↦ by
    ext ω; simp [pathShift]
  have h2 : ∀ k, eLpNorm (X k) 2 P = eLpNorm (fun ω : ℤ → ℝ ↦ ω 0) 2 (sampleLaw X P) := fun k ↦ by
    rw [h1 k]
    exact eLpNorm_comp_measurePreserving hx.aestronglyMeasurable ((hσ.preserving k).comp hπ)
  exact ⟨by rw [MemLp, h2]; exact hx, by rw [h2, h2]⟩

omit [MeasurableSpace Ω] in
/-- The partial sums of a filter, on the space of sequences. -/
theorem shiftSum_filterPartial (h : ℤ → ℝ) (M : ℕ) (k : ℤ) (ω : Ω) :
    shiftSum pathShift (fun ω : ℤ → ℝ ↦ ω 0) (filterPartial h M)
      (pathShift k fun k ↦ X k ω) = ∑ j ∈ Finset.Icc (-(M : ℤ)) M, h j * X (k - j) ω := by
  rw [shiftSum, sum_filterPartial _ _ _ fun j ↦ by simp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [pathShift]
  congr 2
  ring

/-- The output of a filter, as a function of the input sequence. -/
theorem exists_output [IsProbabilityMeasure P] (hX : ∀ k, Measurable (X k))
    (hstat : IsStationarySequence X P) (h₂ : Integrable (fun ω ↦ X 0 ω ^ 2) P) {h : ℤ → ℝ}
    (hZ : IsFilterOutput h X Z P) :
    ∃ ζ : (ℤ → ℝ) → ℝ, Measurable ζ ∧ MemLp ζ 2 (sampleLaw X P) ∧
      Tendsto (fun M ↦ eLpNorm (shiftSum pathShift (fun ω : ℤ → ℝ ↦ ω 0) (filterPartial h M) - ζ) 2
        (sampleLaw X P)) atTop (𝓝 0) ∧
      ∀ k, Z k =ᵐ[P] fun ω ↦ ζ (pathShift k fun k ↦ X k ω) := by
  have hx := memLp_coord hX h₂
  have hσ := isShiftAction_pathShift hstat
  have hπ := measurePreserving_path (P := P) hX
  set f : ℕ → (ℤ → ℝ) → ℝ := fun M ↦ shiftSum pathShift (fun ω : ℤ → ℝ ↦ ω 0) (filterPartial h M)
    with hf
  have hfL : ∀ M, MemLp (f M) 2 (sampleLaw X P) := fun M ↦ memLp_shiftSum hσ hx _
  have hmp : ∀ k : ℤ, MeasurePreserving (fun ω ↦ pathShift k fun k ↦ X k ω) P (sampleLaw X P) :=
    fun k ↦ (hσ.preserving k).comp hπ
  have hfc : ∀ k M, MemLp (f M ∘ fun ω ↦ pathShift k fun k ↦ X k ω) 2 P := fun k M ↦
    (hfL M).comp_measurePreserving (hmp k)
  have hZlim : ∀ k, Tendsto (fun M ↦
      eLpNorm ((f M ∘ fun ω ↦ pathShift k fun k ↦ X k ω) - Z k) 2 P) atTop (𝓝 0) := fun k ↦ by
    refine (hZ k).congr fun M ↦ ?_
    congr 1
    ext ω
    simp only [Pi.sub_apply, Function.comp_apply, hf, shiftSum_filterPartial]
  have hZL : ∀ k, MemLp (Z k) 2 P := fun k ↦ (tendsto_eLpNorm_of_tendsto_sub (hZlim k) (hfc k)).1
  -- the partial sums are Cauchy
  have hc : CauchySeq fun M ↦ (hfc 0 M).toLp :=
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (hfc 0) _ (hZL 0)).2 (hZlim 0)).cauchySeq
  have hc' : CauchySeq fun M ↦ (hfL M).toLp := by
    rw [Metric.cauchySeq_iff] at hc ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    have h1 := hN m hm k hk
    rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp] at h1 ⊢
    rw [show (f m ∘ fun ω ↦ pathShift 0 fun k ↦ X k ω) - (f k ∘ fun ω ↦ pathShift 0 fun k ↦ X k ω) =
      (f m - f k) ∘ fun ω ↦ pathShift 0 fun k ↦ X k ω from rfl,
      eLpNorm_comp_measurePreserving ((hfL m).sub (hfL k)).aestronglyMeasurable (hmp 0)] at h1
    exact h1
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hc'
  have hgL := Lp.memLp g
  set ζ : (ℤ → ℝ) → ℝ := hgL.aestronglyMeasurable.mk g with hζ
  have hζm : Measurable ζ := hgL.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hae : (g : (ℤ → ℝ) → ℝ) =ᵐ[sampleLaw X P] ζ := hgL.aestronglyMeasurable.ae_eq_mk
  have hζL : MemLp ζ 2 (sampleLaw X P) := hgL.ae_eq hae
  have hlim : Tendsto (fun M ↦ eLpNorm (f M - ζ) 2 (sampleLaw X P)) atTop (𝓝 0) := by
    refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ g).1 hg).congr fun M ↦ eLpNorm_congr_ae ?_
    filter_upwards [(hfL M).coeFn_toLp, hae] with ω a1 a2
    rw [Pi.sub_apply, Pi.sub_apply, a1, a2]
  refine ⟨ζ, hζm, hζL, hlim, fun k ↦ ?_⟩
  have h1 : Tendsto (fun M ↦ eLpNorm ((f M ∘ fun ω ↦ pathShift k fun k ↦ X k ω) -
      ζ ∘ fun ω ↦ pathShift k fun k ↦ X k ω) 2 P) atTop (𝓝 0) := by
    refine hlim.congr fun M ↦ ?_
    exact (eLpNorm_comp_measurePreserving ((hfL M).sub hζL).aestronglyMeasurable (hmp k)).symm
  have h2 := h1.add (hZlim k)
  rw [add_zero] at h2
  have h3 : eLpNorm (Z k - ζ ∘ fun ω ↦ pathShift k fun k ↦ X k ω) 2 P = 0 := by
    refine le_antisymm (ge_of_tendsto' h2 fun M ↦ ?_) zero_le
    have e : Z k - (ζ ∘ fun ω ↦ pathShift k fun k ↦ X k ω) =
        ((f M ∘ fun ω ↦ pathShift k fun k ↦ X k ω) - ζ ∘ fun ω ↦ pathShift k fun k ↦ X k ω) -
          ((f M ∘ fun ω ↦ pathShift k fun k ↦ X k ω) - Z k) := by abel
    rw [e]
    exact eLpNorm_sub_le one_le_two
  filter_upwards [(eLpNorm_eq_zero_iff two_ne_zero).1 h3] with ω hω
  exact sub_eq_zero.1 hω

/-- The output of a filter on the space of input sequences: a variable `ζ`, whose shifts have the
law of the output, a spectral measure of the input, and the symbol of `ζ`. -/
theorem exists_pathOutput [IsProbabilityMeasure P] {R : ℝ → ℂ}
    (hX : ∀ k, Measurable (X k)) (hstat : IsStationarySequence X P)
    (h₂ : Integrable (fun ω ↦ X 0 ω ^ 2) P)
    (hR : MemLp R 2 (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))))
    (hRconj : ∀ ν, R (-ν) = (starRingEnd ℂ) (R ν))
    (hZ : IsFilterOutput (fun j ↦ (impulseResponse R j).re) X Z P) :
    ∃ (ζ : (ℤ → ℝ) → ℝ) (ν : Measure UnitAddCircle) (F : UnitAddCircle → ℂ), Measurable ζ ∧
      (∀ n, (sampleLaw X P).map (orbitBlock (pathShift 1) ζ n) = P.map (sampleBlock Z n)) ∧
      IsFiniteMeasure ν ∧
      IsSpectralMeasure pathShift (fun ω : ℤ → ℝ ↦ ω 0) (sampleLaw X P) ν ∧ Measurable F ∧
      (∀ θ, F (-θ) = (starRingEnd ℂ) (F θ)) ∧
      F =ᵐ[circleMeasure] AddCircle.liftIoc (1 : ℝ) (-1 / 2) R ∧
      HasSymbol pathShift (fun ω : ℤ → ℝ ↦ ω 0) (sampleLaw X P) ν ζ F := by
  have : IsProbabilityMeasure (sampleLaw X P) := inferInstanceAs (IsProbabilityMeasure (P.map _))
  have hx := memLp_coord hX h₂
  have hσ := isShiftAction_pathShift hstat
  have hπ := measurePreserving_path (P := P) hX
  obtain ⟨ζ, hζm, hζL, hζlim, hZζ⟩ := exists_output hX hstat h₂ hZ
  obtain ⟨ν, hνf, hν⟩ := exists_spectralMeasure hσ hx
  obtain ⟨F, hFm, hFc, hFR, hFs⟩ := exists_symbol_of_tendsto hσ hx hν hζL hζlim
    (tendsto_trigPoly_filterPartial hR hRconj).2
  refine ⟨ζ, ν, F, hζm, fun n ↦ ?_, hνf, hν, hFm, hFc, hFR, hFs⟩
  have hm : Measurable (orbitBlock (pathShift 1) ζ n) :=
    Measurable.of_eval fun i ↦ hζm.comp ((measurable_pathShift 1).iterate i)
  rw [sampleLaw, Measure.map_map hm hπ.measurable]
  refine Measure.map_congr ?_
  have h1 : ∀ᵐ ω ∂P, ∀ k, Z k ω = ζ (pathShift k fun k ↦ X k ω) := ae_all_iff.2 hZζ
  filter_upwards [h1] with ω hω
  ext i
  simp only [Function.comp_apply, orbitBlock, sampleBlock]
  rw [hσ.iterate, hω]

/-- The data of a filtered sequence on the space of input sequences, when the output has block
densities `q n` of finite entropy: the variable, the spectral measure and the symbol of
`exists_pathOutput`, and block densities of the variable. -/
theorem exists_pathModel [IsProbabilityMeasure P] {q : (n : ℕ) → (Fin n → ℝ) → ℝ} {R : ℝ → ℂ}
    (hX : ∀ k, Measurable (X k)) (hstat : IsStationarySequence X P)
    (h₂ : Integrable (fun ω ↦ X 0 ω ^ 2) P)
    (hR : MemLp R 2 (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))))
    (hRconj : ∀ ν, R (-ν) = (starRingEnd ℂ) (R ν))
    (hZ : IsFilterOutput (fun j ↦ (impulseResponse R j).re) X Z P)
    (hq : HasBlockDensities Z P q) (hqint : ∀ n, Integrable fun x ↦ negMulLog (q n x)) :
    ∃ (ζ : (ℤ → ℝ) → ℝ) (q' : (n : ℕ) → (Fin n → ℝ) → ℝ) (ν : Measure UnitAddCircle)
      (F : UnitAddCircle → ℂ), IsFiniteMeasure ν ∧
      IsSpectralMeasure pathShift (fun ω : ℤ → ℝ ↦ ω 0) (sampleLaw X P) ν ∧
      IsOrbitDensity (pathShift 1) ζ q' (sampleLaw X P) ∧
      (∀ n, diffEntropy (q' n) = diffEntropy (q n)) ∧ Measurable F ∧
      (∀ θ, F (-θ) = (starRingEnd ℂ) (F θ)) ∧
      F =ᵐ[circleMeasure] AddCircle.liftIoc (1 : ℝ) (-1 / 2) R ∧
      HasSymbol pathShift (fun ω : ℤ → ℝ ↦ ω 0) (sampleLaw X P) ν ζ F := by
  have : IsProbabilityMeasure (sampleLaw X P) := inferInstanceAs (IsProbabilityMeasure (P.map _))
  obtain ⟨ζ, ν, F, hζm, hζZ, hνf, hν, hFm, hFc, hFR, hFs⟩ :=
    exists_pathOutput hX hstat h₂ hR hRconj hZ
  obtain ⟨q', hq', -, hqe⟩ := HasBlockDensities.exists_isOrbitDensity
    ((isShiftAction_pathShift hstat).preserving 1) hζm
    (fun n ↦ ⟨(hq n).1, (hq n).2.1, (hζZ n).trans (hq n).2.2⟩) hqint
  exact ⟨ζ, q', ν, F, hνf, hν, hq', hqe, hFm, hFc, hFR, hFs⟩

end PathSpace

/-- The entropy per sample of a filtered stationary sequence of finite power, for a real filter of
square integrable frequency response `R` (`R(-ν) = conj R(ν)`): if the input has entropy `H₁` per
sample and the output `Z` has block densities of finite entropy, the output has entropy
`H₁ + ∫_{-1/2}^{1/2} log |R(ν)| dν` per sample. The integral is finite in the sense that `R` has
almost no zero and `log |R|` is integrable; `Real.log 0 = 0` makes both conditions necessary.

For a finite response without zeros on the circle, `n` successive samples of the output are, up to a
bounded number of them, a linear transformation of those of the input that is diagonal in the
discrete frequencies; its Jacobian is the product of the gains (Shannon 1948). The general case
follows by approximation of `R` and of `1 / R` (`tendsto_diffEntropy_of_hasSymbol`). -/
theorem HasDiffEntropyRate.of_isFilterOutput {P : Measure Ω} [IsProbabilityMeasure P]
    {X Z : ℤ → Ω → ℝ} {p q : (n : ℕ) → (Fin n → ℝ) → ℝ} {H₁ : ℝ} {R : ℝ → ℂ}
    (hH₁ : HasDiffEntropyRate p H₁) (hX : ∀ k, Measurable (X k))
    (hstat : IsStationarySequence X P) (h₂ : Integrable (fun ω ↦ X 0 ω ^ 2) P)
    (hp : HasBlockDensities X P p) (hpint : ∀ n, Integrable fun x ↦ negMulLog (p n x))
    (hR : MemLp R 2 (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))))
    (hRconj : ∀ ν, R (-ν) = (starRingEnd ℂ) (R ν))
    (hlog : IntervalIntegrable (fun ν ↦ log ‖R ν‖) volume (-1 / 2) (1 / 2))
    (hR₀ : ∀ᵐ ν ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))), R ν ≠ 0)
    (hZ : IsFilterOutput (fun j ↦ (impulseResponse R j).re) X Z P)
    (hq : HasBlockDensities Z P q) (hqint : ∀ n, Integrable fun x ↦ negMulLog (q n x)) :
    HasDiffEntropyRate q (H₁ + ∫ ν in (-1 / 2 : ℝ)..(1 / 2), log ‖R ν‖) := by
  have : IsProbabilityMeasure (sampleLaw X P) := inferInstanceAs (IsProbabilityMeasure (P.map _))
  have hσ := isShiftAction_pathShift hstat
  obtain ⟨ζ, q', ν, F, hνf, hν, hq', hqe, hFm, hFc, hFR, hFs⟩ :=
    exists_pathModel hX hstat h₂ hR hRconj hZ hq hqint
  obtain ⟨p', hp', -, hpe⟩ := HasBlockDensities.exists_isOrbitDensity hstat
    (measurable_pi_apply 0) (hp.isDensityOf_sampleLaw hX) hpint
  obtain ⟨t1, t2, t3⟩ := circle_transfer hR
  have hF0 : ∀ᵐ θ ∂circleMeasure, F θ ≠ 0 := by
    filter_upwards [t1.2 hR₀, hFR] with θ a1 a2
    rwa [a2]
  have hFl : (fun θ ↦ log ‖AddCircle.liftIoc (1 : ℝ) (-1 / 2) R θ‖) =ᵐ[circleMeasure]
      fun θ ↦ log ‖F θ‖ := by
    filter_upwards [hFR] with θ a1
    rw [a1]
  have h1 := tendsto_diffEntropy_of_hasSymbol hσ (memLp_coord hX h₂) hν hp' hq' hFm hFc hFs hF0
    ((t2.2 hlog).congr hFl) (H := H₁) (by simp only [hpe]; exact hH₁)
  have h2 : meanLog F = ∫ ν in (-1 / 2 : ℝ)..(1 / 2), log ‖R ν‖ := by
    rw [← t3]; exact (integral_congr_ae hFl).symm
  rw [h2] at h1
  simp only [hqe] at h1
  exact h1

/-- The entropy per sample of a filtered stationary sequence of finite power when
`∫_{-1/2}^{1/2} log |R(ν)| dν = -∞`: if the frequency response `R` vanishes on a set of positive
measure, or if `log |R|` is not integrable, and the output `Z` has block densities of finite
entropy, the entropy per sample of the output tends to `-∞`. The input need not have densities. -/
theorem tendsto_atBot_of_isFilterOutput {P : Measure Ω} [IsProbabilityMeasure P]
    {X Z : ℤ → Ω → ℝ} {q : (n : ℕ) → (Fin n → ℝ) → ℝ} {R : ℝ → ℂ}
    (hX : ∀ k, Measurable (X k)) (hstat : IsStationarySequence X P)
    (h₂ : Integrable (fun ω ↦ X 0 ω ^ 2) P)
    (hR : MemLp R 2 (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))))
    (hRconj : ∀ ν, R (-ν) = (starRingEnd ℂ) (R ν))
    (hR₀ : ¬ ((∀ᵐ ν ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))), R ν ≠ 0) ∧
      IntervalIntegrable (fun ν ↦ log ‖R ν‖) volume (-1 / 2) (1 / 2)))
    (hZ : IsFilterOutput (fun j ↦ (impulseResponse R j).re) X Z P)
    (hq : HasBlockDensities Z P q) (hqint : ∀ n, Integrable fun x ↦ negMulLog (q n x)) :
    Tendsto (fun n : ℕ ↦ diffEntropy (q n) / n) atTop atBot := by
  have : IsProbabilityMeasure (sampleLaw X P) := inferInstanceAs (IsProbabilityMeasure (P.map _))
  have hσ := isShiftAction_pathShift hstat
  obtain ⟨ζ, q', ν, F, hνf, hν, hq', hqe, hFm, hFc, hFR, hFs⟩ :=
    exists_pathModel hX hstat h₂ hR hRconj hZ hq hqint
  obtain ⟨t1, t2, -⟩ := circle_transfer hR
  have hF1 : Integrable (fun θ ↦ ‖F θ‖) circleMeasure := by
    refine (((tendsto_trigPoly_filterPartial hR hRconj).1.integrable one_le_two).norm).congr ?_
    filter_upwards [hFR] with θ a1
    rw [a1]
  have h1 := tendsto_atBot_diffEntropy_of_hasSymbol hσ (memLp_coord hX h₂) hν hq' hFm hFc hFs hF1
    (fun ⟨a1, a2⟩ ↦ hR₀ ⟨t1.1 (by
      filter_upwards [a1, hFR] with θ b1 b2
      rwa [← b2]), t2.1 (a2.congr (by
      filter_upwards [hFR] with θ b1
      rw [b1]))⟩)
  simp only [hqe] at h1
  exact h1

/-- For a summable impulse response and a stationary sequence of finite power, the sum
`filterSeq h X` is the output of the filter. -/
theorem isFilterOutput_filterSeq {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ}
    {h : ℤ → ℝ} (hX : ∀ k, Measurable (X k)) (hstat : IsStationarySequence X P)
    (h₂ : Integrable (fun ω ↦ X 0 ω ^ 2) P) (hh : Summable h) :
    IsFilterOutput h X (InformationTheory.filterSeq h X) P := by
  intro k
  have hXL := memLp_apply hX hstat h₂
  set C := eLpNorm (X 0) 2 P with hC
  have hCt : C ≠ ⊤ := (hXL 0).1.eLpNorm_ne_top
  set u : ℤ → Ω → ℝ := fun j ω ↦ h j * X (k - j) ω with hu
  have hum : ∀ j, Measurable (u j) := fun j ↦ measurable_const.mul (hX _)
  have huC : ∀ j, eLpNorm (u j) 2 P = ‖h j‖ₑ * C := fun j ↦ by
    rw [show u j = h j • X (k - j) from rfl, eLpNorm_const_smul, (hXL _).2]
  have hhe : ∑' j, ‖h j‖ₑ ≠ ⊤ := by
    have h1 : ∀ j, ‖h j‖ₑ = ENNReal.ofReal ‖h j‖ := fun j ↦ (ofReal_norm _).symm
    simp_rw [h1]
    exact hh.norm.tsum_ofReal_ne_top
  -- almost sure convergence of the series
  have hsum : ∀ᵐ ω ∂P, Summable fun j ↦ u j ω := by
    have h1 : ∀ j, ∫⁻ ω, ‖u j ω‖ₑ ∂P ≤ ‖h j‖ₑ * C := fun j ↦ by
      rw [← eLpNorm_one_eq_lintegral_eNorm (hum j).aestronglyMeasurable, ← huC]
      exact eLpNorm_le_eLpNorm_of_exponent_le one_le_two
    have h2 : ∫⁻ ω, ∑' j, ‖u j ω‖ₑ ∂P ≠ ⊤ := by
      rw [lintegral_tsum fun j ↦ (hum j).eNorm.aemeasurable]
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hhe hCt) ?_
      rw [← ENNReal.tsum_mul_right]
      exact tsum_le_tsum h1
    filter_upwards [ae_lt_top (Measurable.tsum fun j ↦ (hum j).eNorm) h2] with ω hω
    refine Summable.of_norm ?_
    have h3 : ∀ j, ‖u j ω‖ₑ = ENNReal.ofReal ‖u j ω‖ := fun j ↦ (ofReal_norm _).symm
    simp_rw [h3] at hω
    have h4 := ENNReal.summable_toReal hω.ne
    simpa [ENNReal.toReal_ofReal] using h4
  set s : ℕ → Ω → ℝ := fun M ω ↦ ∑ j ∈ Finset.Icc (-(M : ℤ)) M, u j ω with hs
  have hsm : ∀ M, Measurable (s M) := fun M ↦ Finset.measurable_fun_sum _ fun j _ ↦ hum j
  have hslim : ∀ᵐ ω ∂P, Tendsto (fun M ↦ s M ω) atTop
      (𝓝 (InformationTheory.filterSeq h X k ω)) := by
    filter_upwards [hsum] with ω hω
    exact hω.hasSum.comp (Finset.tendsto_Icc_neg (R := ℤ))
  -- the tails of the series
  set r : ℕ → ENNReal := fun M ↦ ∑' j, ‖h j‖ₑ - ∑ j ∈ Finset.Icc (-(M : ℤ)) M, ‖h j‖ₑ with hr
  have hrlim : Tendsto (fun M ↦ r M * C) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℕ ↦ ∑ j ∈ Finset.Icc (-(M : ℤ)) M, ‖h j‖ₑ) atTop
        (𝓝 (∑' j, ‖h j‖ₑ)) := CompleteLattice.summable.hasSum.comp (Finset.tendsto_Icc_neg (R := ℤ))
    have h2 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := ∑' j, ‖h j‖ₑ)) h1 (Or.inl hhe)
    rw [tsub_self] at h2
    have h3 := ENNReal.Tendsto.mul_const h2 (Or.inr hCt)
    rwa [zero_mul] at h3
  have hdiff : ∀ M K, M ≤ K → eLpNorm (s M - s K) 2 P ≤ r M * C := by
    intro M K hMK
    have hsub : Finset.Icc (-(M : ℤ)) M ⊆ Finset.Icc (-(K : ℤ)) K :=
      Finset.Icc_subset_Icc (by omega) (by omega)
    have h1 : s M - s K = -∑ j ∈ Finset.Icc (-(K : ℤ)) K \ Finset.Icc (-(M : ℤ)) M, u j := by
      ext ω
      simp only [hs, Pi.sub_apply, Pi.neg_apply, Finset.sum_apply]
      rw [← Finset.sum_sdiff hsub]
      ring
    rw [h1, eLpNorm_neg]
    refine (eLpNorm_sum_le one_le_two).trans ?_
    simp_rw [huC]
    rw [← Finset.sum_mul]
    gcongr
    simp only [hr]
    refine ENNReal.le_sub_of_add_le_right ?_ ?_
    · exact ne_top_of_le_ne_top hhe (sum_le_tsum _)
    · rw [Finset.sum_sdiff hsub]
      exact sum_le_tsum _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrlim (fun _ ↦ zero_le)
    fun M ↦ ?_
  have h1 := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 2) (μ := P) (f := fun K ↦ s M - s K)
    (fun K ↦ ((hsm M).sub (hsm K)).aestronglyMeasurable)
    (fun ω ↦ s M ω - InformationTheory.filterSeq h X k ω)
    ((hsm M).aestronglyMeasurable.sub (aestronglyMeasurable_of_tendsto_ae atTop
      (fun K ↦ (hsm K).aestronglyMeasurable) hslim)) (by
      filter_upwards [hslim] with ω hω
      exact tendsto_const_nhds.sub hω)
  refine h1.trans ?_
  refine liminf_le_of_frequently_le' ?_
  exact ((eventually_ge_atTop M).mono fun K hK ↦ hdiff M K hK).frequently

/-- The entropy per sample of a filtered stationary sequence of finite power: if the input has
entropy `H₁` per sample and the output has block densities of finite entropy, the output has
entropy `H₁ + ∫_{-1/2}^{1/2} log |H(ν)| dν` per sample, `H` being the frequency response, with
almost no zero and with `log |H|` integrable. -/
theorem HasDiffEntropyRate.filterSeq {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℤ → Ω → ℝ} {p q : (n : ℕ) → (Fin n → ℝ) → ℝ} {H₁ : ℝ} {h : ℤ → ℝ}
    (hH₁ : HasDiffEntropyRate p H₁) (hX : ∀ k, Measurable (X k))
    (hstat : IsStationarySequence X P) (h₂ : Integrable (fun ω ↦ X 0 ω ^ 2) P)
    (hp : HasBlockDensities X P p) (hpint : ∀ n, Integrable fun x ↦ negMulLog (p n x))
    (hh : Summable h) (hlog : IntervalIntegrable (fun ν ↦ log ‖freqResponse h ν‖) volume (-1 / 2)
      (1 / 2))
    (hh₀ : ∀ᵐ ν ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))), freqResponse h ν ≠ 0)
    (hq : HasBlockDensities (InformationTheory.filterSeq h X) P q)
    (hqint : ∀ n, Integrable fun x ↦ negMulLog (q n x)) :
    HasDiffEntropyRate q (H₁ + ∫ ν in (-1 / 2 : ℝ)..(1 / 2), log ‖freqResponse h ν‖) := by
  have h1 : (fun j ↦ (impulseResponse (freqResponse h) j).re) = h := by
    ext j
    rw [impulseResponse_freqResponse hh, Complex.ofReal_re]
  exact hH₁.of_isFilterOutput hX hstat h₂ hp hpint (memLp_freqResponse hh) (freqResponse_neg h) hlog
    hh₀ (by rw [h1]; exact isFilterOutput_filterSeq hX hstat h₂ hh) hq hqint

/-- The coefficients `filterCoeff W Y` of a filter of characteristic `Y` on `[-W, W]` are the
impulse response of the frequency response `ν ↦ Y(2Wν)` on `(-1/2, 1/2]`. -/
theorem filterCoeff_eq_impulseResponse {W : ℝ} (hW : 0 < W) (Y : ℝ → ℂ) (j : ℤ) :
    filterCoeff W Y j = impulseResponse (fun ν ↦ Y (2 * W * ν)) j := by
  have h2W : 2 * W ≠ 0 := by positivity
  have h1 := intervalIntegral.integral_comp_mul_left (a := -1 / 2) (b := 1 / 2)
    (fun f : ℝ ↦ Y f * Complex.exp (2 * π * Complex.I * f * (j / (2 * W)))) h2W
  rw [show 2 * W * (-1 / 2) = -W by ring, show 2 * W * (1 / 2) = W by ring] at h1
  rw [impulseResponse, filterCoeff]
  have hWc : (W : ℂ) ≠ 0 := by exact_mod_cast hW.ne'
  have h2 : ∀ ν : ℝ, Y (2 * W * ν) * Complex.exp (2 * π * Complex.I * j * ν) =
      Y (2 * W * ν) * Complex.exp (2 * π * Complex.I * ((2 * W * ν : ℝ) : ℂ) * (j / (2 * W))) :=
    fun ν ↦ by
      congr 2
      push_cast
      field_simp
  simp_rw [h2]
  rw [h1, Complex.real_smul]
  push_cast
  rw [one_div]

/-- The rescaling of the band `(-W, W]` to `(-1/2, 1/2]`. -/
theorem map_mul_band {W : ℝ} (hW : 0 < W) :
    (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))).map (fun ν ↦ 2 * W * ν) =
      ENNReal.ofReal (2 * W)⁻¹ • volume.restrict (Set.Ioc (-W) W) := by
  have h2W : 2 * W ≠ 0 := by positivity
  have hpre : (fun ν : ℝ ↦ 2 * W * ν) ⁻¹' Set.Ioc (-W) W = Set.Ioc (-1 / 2 : ℝ) (1 / 2) := by
    ext ν
    simp only [Set.mem_preimage, Set.mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩; constructor <;> nlinarith
    · rintro ⟨h1, h2⟩; constructor <;> nlinarith
  rw [← hpre, ← Measure.restrict_map (measurable_const_mul _) measurableSet_Ioc,
    Real.map_volume_mul_left h2W, Measure.restrict_smul, abs_of_pos (by positivity)]

theorem memLp_comp_mul_band {W : ℝ} (hW : 0 < W) {Y : ℝ → ℂ}
    (hY : MemLp Y 2 (volume.restrict (Set.Ioc (-W) W))) :
    MemLp (fun ν ↦ Y (2 * W * ν)) 2 (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))) := by
  have h1 : MemLp Y 2 ((volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))).map fun ν ↦ 2 * W * ν) := by
    rw [map_mul_band hW]
    exact hY.smul_measure ENNReal.ofReal_ne_top
  exact (memLp_map_measure_iff h1.aestronglyMeasurable
    (measurable_const_mul _).aemeasurable).1 h1

theorem ae_comp_mul_band {W : ℝ} (hW : 0 < W) {p : ℝ → Prop} :
    (∀ᵐ ν ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))), p (2 * W * ν)) ↔
      ∀ᵐ f ∂(volume.restrict (Set.Ioc (-W) W)), p f := by
  have h2W : 2 * W ≠ 0 := by positivity
  have h1 := (MeasurableEquiv.mulLeft₀ (2 * W) h2W).measurableEmbedding.ae_map_iff (p := p)
    (μ := volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2)))
  have h2 : (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))).map
      (MeasurableEquiv.mulLeft₀ (2 * W) h2W) =
      ENNReal.ofReal (2 * W)⁻¹ • volume.restrict (Set.Ioc (-W) W) := map_mul_band hW
  rw [h2, Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.2 (by positivity)).ne'] at h1
  exact h1.symm

/-- For a real filter of square integrable characteristic `Y` on `[-W, W]` with summable
coefficients, the frequency response of the discrete convolution with `filterCoeff W Y` is
`ν ↦ Y(2Wν)` almost everywhere on `(-1/2, 1/2]`. -/
theorem freqResponse_filterCoeff {W : ℝ} (hW : 0 < W) {Y : ℝ → ℂ}
    (hY : MemLp Y 2 (volume.restrict (Set.Ioc (-W) W)))
    (hYconj : ∀ f, Y (-f) = (starRingEnd ℂ) (Y f))
    (hsum : Summable fun j ↦ (filterCoeff W Y j).re) :
    ∀ᵐ ν ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))),
      freqResponse (fun j ↦ (filterCoeff W Y j).re) ν = Y (2 * W * ν) := by
  set R : ℝ → ℂ := fun ν ↦ Y (2 * W * ν) with hR
  have hcoeff : (fun j ↦ (filterCoeff W Y j).re) = fun j ↦ (impulseResponse R j).re := by
    ext j; rw [filterCoeff_eq_impulseResponse hW]
  rw [hcoeff] at hsum ⊢
  have hRL := memLp_comp_mul_band hW hY
  have hRconj : ∀ ν, R (-ν) = (starRingEnd ℂ) (R ν) := fun ν ↦ by
    simp only [hR]; rw [mul_neg, hYconj]
  obtain ⟨-, h1⟩ := tendsto_trigPoly_filterPartial hRL hRconj
  -- the partial sums converge to the frequency response at every point
  obtain ⟨ns, hns, h2⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero h1).exists_seq_tendsto_ae
  have h3 : ∀ ν : ℝ, Tendsto (fun M ↦ trigPoly (filterPartial (fun j ↦ (impulseResponse R j).re) M)
      (ν : UnitAddCircle)) atTop (𝓝 (freqResponse (fun j ↦ (impulseResponse R j).re) ν)) := by
    intro ν
    have h4 : Summable fun j : ℤ ↦ (((impulseResponse R j).re : ℝ) : ℂ) *
        Complex.exp (-(2 * π * Complex.I * j * ν)) := by
      refine Summable.of_norm_bounded hsum.norm fun j ↦ ?_
      rw [norm_mul, Complex.norm_real, show -(2 * π * Complex.I * j * ν) =
        ((-(2 * π * j * ν) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I,
        mul_one]
    refine (h4.hasSum.comp (Finset.tendsto_Icc_neg (R := ℤ))).congr fun M ↦ ?_
    rw [trigPoly, sum_filterPartial _ _ _ fun j ↦ by simp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h5 : 2 * π * Complex.I * ((-j : ℤ) : ℂ) * ν / ((1 : ℝ) : ℂ) =
        -(2 * π * Complex.I * j * ν) := by push_cast; ring
    rw [fourier_coe_apply, h5]
  filter_upwards [measurePreserving_coe_circle.quasiMeasurePreserving.ae h2, ae_liftIoc_coe R]
    with ν a1 a2
  rw [a2] at a1
  exact tendsto_nhds_unique ((h3 ν).comp hns.tendsto_atTop) a1

/-- The power gain of the gain `f ↦ G (f / W)` over the band `[0, W]` is that of `G` over
`[0, 1]`. -/
theorem filterPowerGain_comp_div {W : ℝ} (hW : W ≠ 0) (G : ℝ → ℝ) :
    filterPowerGain W (fun f ↦ G (f / W)) = filterPowerGain 1 G := by
  simp only [filterPowerGain]
  rw [intervalIntegral.integral_comp_div (fun x ↦ log (G x ^ 2)) hW]
  simp [hW]

end InformationTheory
