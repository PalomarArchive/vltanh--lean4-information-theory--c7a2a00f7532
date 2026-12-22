module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! # The sampling theorem

A function of time `f` contains no frequencies over `W` (cycles per unit of time) if
`f(t) = ∫_{-W}^{W} F(ν) e^{2πiνt} dν` for a square integrable spectrum `F` on `[-W, W]`
(`IsBandLimited W f`). Such an `f` is determined by its samples at the points `n / 2W`:
`f(t) = ∑ₙ f(n / 2W) sinc (π (2Wt - n))`, with `sinc x = sin x / x`; the series converges
absolutely, since the samples are square summable. Conversely every square summable sequence is
the sequence of samples of one such function. The functions `t ↦ sinc (π (2Wt - n))` are
orthogonal, each of squared norm `1 / 2W`, so the energy `∫ f²` of a finite sum
`∑ₙ xₙ sinc (π (2Wt - n))` is `∑ₙ xₙ² / 2W`.

A filter of characteristic `Y` acts on a function of spectrum `F` by multiplying the spectrum by
`Y`. On the samples it acts by the discrete convolution with the coefficients
`(1/2W) ∫_{-W}^{W} Y(ν) e^{2πiνj/2W} dν` of the Fourier series of `Y` on `[-W, W]`.

## Main definitions

* `InformationTheory.bandLimitedOfSpectrum`, `InformationTheory.IsBandLimited`
* `InformationTheory.sincSeries`
* `InformationTheory.filterCoeff`

## Main statements

* `InformationTheory.hasSum_sinc_of_isBandLimited`: the sampling theorem (Kotelnikov 1933, Shannon
  1949); the series is the cardinal series of Whittaker (1915). The sum of the pulses
  `f(n / 2W) sinc (π (2Wt - n))` has the band and the samples of `f`, and the samples determine the
  function.
* `InformationTheory.isBandLimited_of_fourier`: a continuous integrable function whose Fourier
  transform vanishes outside `[-W, W]` contains no frequencies over `W`.
* `InformationTheory.eq_of_isBandLimited_of_sample_eq`,
  `InformationTheory.isBandLimited_tsum_sinc`: samples and band-limited functions correspond one
  to one.
* `InformationTheory.integral_sinc_mul_sinc`, `InformationTheory.integral_sum_sinc_sq`
* `InformationTheory.hasSum_sinc_mul_sinc`: `∑ₙ sinc (π (2Wt - n)) sinc (π (2Ws - n)) =
  sinc (2πW (t - s))`.
* `InformationTheory.hasSum_filterCoeff_mul_sample`: a filter acts on the samples by a discrete
  convolution.
-/

@[expose] public section

open MeasureTheory Real Filter Topology

namespace InformationTheory

/-- The function `t ↦ ∫_{-W}^{W} F(ν) e^{2πiνt} dν` whose spectrum on the band `[-W, W]` is `F`. -/
noncomputable def bandLimitedOfSpectrum (W : ℝ) (F : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ ν in (-W)..W, F ν * Complex.exp (2 * π * Complex.I * ν * t)

/-- `f` contains no frequencies over `W`: `f(t) = ∫_{-W}^{W} F(ν) e^{2πiνt} dν` for a square
integrable `F`. -/
def IsBandLimited (W : ℝ) (f : ℝ → ℂ) : Prop :=
  ∃ F : ℝ → ℂ, MemLp F 2 (volume.restrict (Set.Ioc (-W) W)) ∧ f = bandLimitedOfSpectrum W F

/-- The series `∑ₙ xₙ sinc (π (2Wt - n))`, as the limit of its symmetric partial sums over
`-M ≤ n ≤ M`. -/
noncomputable def sincSeries (W : ℝ) (x : ℤ → ℝ) (t : ℝ) : ℝ :=
  limUnder atTop fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M, x n * sinc (π * (2 * W * t - n))

/-- The coefficients `(1/2W) ∫_{-W}^{W} Y(ν) e^{2πiνj/2W} dν` of the Fourier series of a filter
characteristic `Y` on `[-W, W]`: the filter acts on samples at the points `n / 2W` by the
discrete convolution with them. -/
noncomputable def filterCoeff (W : ℝ) (Y : ℝ → ℂ) (j : ℤ) : ℂ :=
  1 / (2 * W) * ∫ ν in (-W)..W, Y ν * Complex.exp (2 * π * Complex.I * ν * (j / (2 * W)))

variable {W : ℝ}

section Parseval

open AddCircle in
/-- Parseval's identity for the Fourier basis of `[-W, W]`, in bilinear form. -/
private theorem hasSum_coeff_mul_coeff (hW : 0 < W) {F G : ℝ → ℂ}
    (hF : MemLp F 2 (volume.restrict (Set.Ioc (-W) W)))
    (hG : MemLp G 2 (volume.restrict (Set.Ioc (-W) W))) :
    HasSum (fun n : ℤ ↦
      (∫ ν in (-W)..W, F ν * Complex.exp (2 * π * Complex.I * ν * (n / (2 * W)))) *
        ∫ ν in (-W)..W, G ν * Complex.exp (-(2 * π * Complex.I * ν * (n / (2 * W)))))
      (2 * W * ∫ ν in (-W)..W, F ν * G ν) := by
  have : Fact (0 < 2 * W) := ⟨by positivity⟩
  have hW' : -W + 2 * W = W := by ring
  have hWc : (W : ℂ) ≠ 0 := by exact_mod_cast hW.ne'
  have hF' : MemLp (fun ν ↦ (starRingEnd ℂ) (F ν)) 2
      (volume.restrict (Set.Ioc (-W) (-W + 2 * W))) := by
    rw [hW']; exact hF.star
  have hG' : MemLp G 2 (volume.restrict (Set.Ioc (-W) (-W + 2 * W))) := by rwa [hW']
  have hf := hF'.memLp_liftIoc.haarAddCircle
  have hg := hG'.memLp_liftIoc.haarAddCircle
  have key := (fourierBasis (T := 2 * W)).hasSum_inner_mul_inner hf.toLp hg.toLp
  have coeffG : ∀ n : ℤ, inner ℂ (fourierBasis (T := 2 * W) n) hg.toLp =
      (1 / (2 * W) : ℂ) *
        ∫ ν in (-W)..W, G ν * Complex.exp (-(2 * π * Complex.I * ν * (n / (2 * W)))) := by
    intro n
    rw [← HilbertBasis.repr_apply_apply, fourierBasis_repr, fourierCoeff_congr_ae hg.coeFn_toLp,
      fourierCoeff_eq_intervalIntegral _ _ (-W), hW', Complex.real_smul]
    push_cast
    congr 1
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx ↦ ?_)
    rw [Set.uIoc_of_le (by linarith)] at hx
    rw [liftIoc_coe_apply (by rwa [hW']), fourier_coe_apply, smul_eq_mul, mul_comm]
    congr 2
    push_cast
    ring
  have coeffF : ∀ n : ℤ, inner ℂ hf.toLp (fourierBasis (T := 2 * W) n) =
      (1 / (2 * W) : ℂ) *
        ∫ ν in (-W)..W, F ν * Complex.exp (2 * π * Complex.I * ν * (n / (2 * W))) := by
    intro n
    rw [← inner_conj_symm, ← HilbertBasis.repr_apply_apply, fourierBasis_repr,
      fourierCoeff_congr_ae hf.coeFn_toLp,
      fourierCoeff_eq_intervalIntegral _ _ (-W), hW', Complex.real_smul, map_mul,
      Complex.conj_ofReal, intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith), ← integral_conj]
    push_cast
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    rw [liftIoc_coe_apply (by rwa [hW']), fourier_coe_apply, smul_eq_mul, map_mul,
      Complex.conj_conj, ← Complex.exp_conj, mul_comm]
    congr 2
    simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast]
    push_cast
    ring
  have total : inner ℂ hf.toLp hg.toLp = (1 / (2 * W) : ℂ) * ∫ ν in (-W)..W, F ν * G ν := by
    rw [L2.inner_def]
    have h1 : ∫ a, inner ℂ ((hf.toLp : Lp ℂ 2 (haarAddCircle (T := 2 * W))) a)
        ((hg.toLp : Lp ℂ 2 (haarAddCircle (T := 2 * W))) a) ∂haarAddCircle =
        ∫ a, liftIoc (2 * W) (-W) (fun ν ↦ F ν * G ν) a ∂haarAddCircle := by
      refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
      rw [hx, hy, RCLike.inner_apply']
      simp only [liftIoc, Function.comp_apply, Set.domRestrict_apply, Complex.conj_conj]
    rw [h1, integral_haarAddCircle, integral_liftIoc_eq_intervalIntegral, hW', Complex.real_smul]
    push_cast
    rw [one_div]
  rw [total] at key
  simp_rw [coeffF, coeffG] at key
  have e : ∀ a b : ℂ, a * b = (2 * W : ℂ) ^ 2 * (1 / (2 * W) * a * (1 / (2 * W) * b)) :=
    fun a b ↦ by field_simp
  have e' : ∀ a : ℂ, 2 * W * a = (2 * W : ℂ) ^ 2 * (1 / (2 * W) * a) := fun a ↦ by field_simp
  convert! key.mul_left ((2 * W : ℂ) ^ 2) using 1
  · ext n
    exact e _ _
  · exact e' _

private theorem memLp_exp (u : ℂ) :
    MemLp (fun ν : ℝ ↦ Complex.exp (2 * π * Complex.I * ν * u)) 2
      (volume.restrict (Set.Ioc (-W) W)) := by
  have hc : Continuous fun ν : ℝ ↦ Complex.exp (2 * π * Complex.I * ν * u) := by fun_prop
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -W) (b := W)).exists_bound_of_continuousOn hc.continuousOn
  refine MemLp.of_bound hc.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hC x (Set.Ioc_subset_Icc_self hx)

/-- The function whose spectrum on `[-W, W]` is `1`:
`∫_{-W}^{W} e^{2πiνu} dν = 2W sinc (2πWu)`. -/
theorem integral_exp_eq_sinc (hW : 0 < W) (u : ℝ) :
    ∫ ν in (-W)..W, Complex.exp (2 * π * Complex.I * ν * u) =
      2 * W * (sinc (2 * π * W * u) : ℂ) := by
  by_cases hu : u = 0
  · subst hu
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, intervalIntegral.integral_const,
      sinc_zero, Complex.ofReal_one, mul_one, Complex.real_smul]
    push_cast
    ring
  · have hc : (2 * π * Complex.I * u : ℂ) ≠ 0 := by
      simp [hu, Real.pi_ne_zero]
    have h1 : ∀ ν : ℝ, Complex.exp (2 * π * Complex.I * ν * u) =
        Complex.exp ((2 * π * Complex.I * u) * ν) := fun ν ↦ by congr 1; ring
    simp_rw [h1]
    rw [integral_exp_mul_complex hc, sinc_of_ne_zero (by positivity)]
    push_cast
    rw [Complex.sin]
    have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hW' : (W : ℂ) ≠ 0 := by exact_mod_cast hW.ne'
    have e1 : (2 * π * Complex.I * u * W : ℂ) = 2 * π * W * u * Complex.I := by ring
    have e2 : (2 * π * Complex.I * u * -W : ℂ) = -(2 * π * W * u) * Complex.I := by ring
    rw [e1, e2]
    have hI := Complex.I_ne_zero
    field_simp
    rw [Complex.I_sq]
    ring

private theorem sinc_shift (hW : 0 < W) (t : ℝ) (n : ℤ) :
    2 * π * W * (t - n / (2 * W)) = π * (2 * W * t - n) := by
  field_simp

/-- The product of the exponentials of two times, on the band. -/
private theorem integral_exp_mul_exp (hW : 0 < W) (a b : ℂ) (u : ℝ) (h : a + b = u) :
    ∫ ν in (-W)..W, Complex.exp (2 * π * Complex.I * ν * a) *
      Complex.exp (2 * π * Complex.I * ν * b) = 2 * W * (sinc (2 * π * W * u) : ℂ) := by
  rw [← integral_exp_eq_sinc hW, ← h]
  congr 1 with ν
  rw [← Complex.exp_add]
  congr 1
  ring

end Parseval

open scoped FourierTransform in
/-- A continuous integrable function whose Fourier transform vanishes outside `[-W, W]` contains
no frequencies over `W`. -/
theorem isBandLimited_of_fourier {f : ℝ → ℂ} (hf : Integrable f) (hc : Continuous f)
    (hF : ∀ ν, W < |ν| → 𝓕 f ν = 0) : IsBandLimited W f := by
  have hcF : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (by fun_prop) hf
  have hsub : Function.support (𝓕 f) ⊆ Set.Icc (-W) W := fun ν hν ↦ by
    by_contra h
    exact hν (hF ν (not_le.1 fun h' ↦ h (abs_le.1 h')))
  have hint : Integrable (𝓕 f) := hcF.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsub)
  refine ⟨𝓕 f, ?_, ?_⟩
  · obtain ⟨C, hC⟩ :=
      (isCompact_Icc (a := -W) (b := W)).exists_bound_of_continuousOn hcF.continuousOn
    refine MemLp.of_bound hcF.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hC x (Set.Ioc_subset_Icc_self hx)
  · ext t
    conv_lhs => rw [← hc.fourierInv_fourier_eq hf hint]
    rw [Real.fourierInv_eq', bandLimitedOfSpectrum]
    rcases lt_or_ge W 0 with hW | hW
    · have h0 : ∀ ν, 𝓕 f ν = 0 := fun ν ↦ hF ν (hW.trans_le (abs_nonneg ν))
      simp [h0]
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · congr 1 with ν
      rw [smul_eq_mul, mul_comm]
      congr 2
      simp only [RCLike.inner_apply, conj_trivial]
      push_cast
      ring
    · intro ν hν
      rw [Function.notMem_support.1 fun h ↦ hν (hsub h), zero_mul]

/-- The samples of a function that contains no frequencies over `W` are, up to the factor `2W`, the
Fourier coefficients of its spectrum on `[-W, W]`. -/
private theorem sample_eq_fourierCoeffOn (hW : 0 < W) (F : ℝ → ℂ) (n : ℤ) :
    bandLimitedOfSpectrum W F (n / (2 * W)) =
      2 * W * fourierCoeffOn (by linarith : -W < W) F (-n) := by
  have hWc : (W : ℂ) ≠ 0 := by exact_mod_cast hW.ne'
  have e : ∀ a : ℂ, a = 2 * W * (1 / (W - -W) * a) := fun a ↦ by
    rw [sub_neg_eq_add, ← two_mul]; field_simp
  rw [fourierCoeffOn_eq_integral, neg_neg, Complex.real_smul]
  push_cast
  rw [← e, bandLimitedOfSpectrum]
  congr 1 with ν
  rw [fourier_coe_apply, smul_eq_mul, mul_comm]
  congr 2
  push_cast
  rw [sub_neg_eq_add, ← two_mul]
  ring

/-- The samples determine the Fourier coefficients of the spectrum, hence the spectrum. -/
private theorem spectrum_ae_eq_of_sample_eq (hW : 0 < W) {F G : ℝ → ℂ}
    (hF : MemLp F 2 (volume.restrict (Set.Ioc (-W) W)))
    (hG : MemLp G 2 (volume.restrict (Set.Ioc (-W) W)))
    (h : ∀ n : ℤ, bandLimitedOfSpectrum W F (n / (2 * W)) =
      bandLimitedOfSpectrum W G (n / (2 * W))) :
    F =ᵐ[volume.restrict (Set.Ioc (-W) W)] G := by
  have hWW : -W < W := by linarith
  have hWc : (2 * W : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * W : ℝ) ≠ 0)
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (-W) W)) := ⟨by simp⟩
  have hc : ∀ n : ℤ, fourierCoeffOn hWW (F - G) n = 0 := fun n ↦ by
    have h1 := h (-n)
    rw [sample_eq_fourierCoeffOn hW, sample_eq_fourierCoeffOn hW, neg_neg] at h1
    have h2 := mul_left_cancel₀ hWc h1
    have hi : ∀ {H : ℝ → ℂ}, MemLp H 2 (volume.restrict (Set.Ioc (-W) W)) → IntervalIntegrable
        (fun x : ℝ ↦ fourier (-n) (x : AddCircle (W - -W)) • H x) volume (-W) W := fun {H} hH ↦ by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hWW.le]
      refine (hH.integrable one_le_two).bdd_mul (c := 1)
        (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x ↦ ?_)
      rw [fourier_apply]
      exact (Circle.norm_coe _).le
    rw [fourierCoeffOn_eq_integral] at h2 ⊢
    rw [fourierCoeffOn_eq_integral] at h2
    simp only [Pi.sub_apply, smul_sub]
    rw [intervalIntegral.integral_sub (hi hF) (hi hG), smul_sub, h2, sub_self]
  have h3 := hasSum_sq_fourierCoeffOn hWW (hF.sub hG)
  simp only [hc, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h3
  have h4 := (smul_eq_zero.1 (h3.unique hasSum_zero)).resolve_left
    (inv_ne_zero (by linarith))
  rw [intervalIntegral.integral_of_le hWW.le, integral_eq_zero_iff_of_nonneg
    (fun _ ↦ by positivity)
    ((memLp_two_iff_integrable_sq_norm (hF.sub hG).aestronglyMeasurable).1 (hF.sub hG))] at h4
  filter_upwards [h4] with x hx
  simpa [sub_eq_zero] using hx

/-- Two functions that contain no frequencies over `W` and have the same samples at the points
`n / 2W` are equal: the samples are the Fourier coefficients of the spectrum on `[-W, W]`, so they
determine the spectrum, and with it the function (Shannon 1949, Theorem 1). -/
theorem eq_of_isBandLimited_of_sample_eq (hW : 0 < W) {f g : ℝ → ℂ} (hf : IsBandLimited W f)
    (hg : IsBandLimited W g) (hfg : ∀ n : ℤ, f (n / (2 * W)) = g (n / (2 * W))) : f = g := by
  obtain ⟨F, hF, rfl⟩ := hf
  obtain ⟨G, hG, rfl⟩ := hg
  have h := spectrum_ae_eq_of_sample_eq hW hF hG hfg
  ext t
  rw [bandLimitedOfSpectrum, bandLimitedOfSpectrum, intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_of_le (by linarith)]
  refine integral_congr_ae ?_
  filter_upwards [h] with ν hν
  rw [hν]

/-- The pulse placed at the sample `n / 2W`: its spectrum is constant in the band `[-W, W]`, up to
the phase `e^{-2πiνn/2W}` of a delay by `n / 2W`. -/
private theorem bandLimitedOfSpectrum_pulse (hW : 0 < W) (n : ℤ) (t : ℝ) :
    bandLimitedOfSpectrum W
      (fun ν ↦ (2 * W : ℂ)⁻¹ * Complex.exp (2 * π * Complex.I * ν * (-(n / (2 * W))))) t =
      (sinc (π * (2 * W * t - n)) : ℂ) := by
  have hWc : (2 * W : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * W : ℝ) ≠ 0)
  simp only [bandLimitedOfSpectrum, mul_assoc (2 * (W : ℂ))⁻¹]
  rw [intervalIntegral.integral_const_mul,
    integral_exp_mul_exp hW _ _ (t - n / (2 * W)) (by push_cast; ring), sinc_shift hW,
    inv_mul_cancel_left₀ hWc]

open AddCircle in
/-- The sum of the pulses with square summable heights `xₙ` converges at every time, to a function
of the band. The spectra of the partial sums converge in `L²` (Riesz and Fischer), and the value at
time `t` is a continuous linear function of the spectrum in `L²`. -/
private theorem exists_hasSum_pulses (hW : 0 < W) {x : ℤ → ℂ}
    (hx : Summable fun n ↦ ‖x n‖ ^ 2) :
    ∃ F : ℝ → ℂ, MemLp F 2 (volume.restrict (Set.Ioc (-W) W)) ∧
      ∀ t : ℝ, HasSum (fun n : ℤ ↦ x n * (sinc (π * (2 * W * t - n)) : ℂ))
        (bandLimitedOfSpectrum W F t) := by
  have : Fact (0 < 2 * W) := ⟨by positivity⟩
  have hW' : -W + 2 * W = W := by ring
  have hx' : Memℓp (fun n ↦ x (-n)) 2 := by
    refine memℓp_gen ?_
    exact ((Equiv.neg ℤ).summable_iff.2 hx).congr fun n ↦ by simp
  set g : Lp ℂ 2 (haarAddCircle (T := 2 * W)) := fourierBasis.repr.symm ⟨_, hx'⟩ with hg
  have hsum : HasSum (fun n : ℤ ↦ x (-n) • fourierBasis (T := 2 * W) n) g :=
    fourierBasis.hasSum_repr_symm ⟨_, hx'⟩
  refine ⟨fun ν ↦ (2 * W : ℂ)⁻¹ * g (ν : AddCircle (2 * W)), ?_, fun t ↦ ?_⟩
  · have h := (Lp.memLp g).of_haarAddCircle.comp_measurePreserving
      (AddCircle.measurePreserving_mk (2 * W) (-W))
    rw [hW'] at h
    exact h.const_mul _
  · -- the value at time `t` as an inner product of spectra
    have hE' : MemLp (fun ν : ℝ ↦ Complex.exp (2 * π * Complex.I * ν * (-t : ℂ))) 2
        (volume.restrict (Set.Ioc (-W) (-W + 2 * W))) := by
      rw [hW']; exact memLp_exp _
    have hE := hE'.memLp_liftIoc.haarAddCircle
    have hinner : ∀ (H : Lp ℂ 2 (haarAddCircle (T := 2 * W))) (h : AddCircle (2 * W) → ℂ),
        H =ᵐ[haarAddCircle] h → inner ℂ hE.toLp H =
          bandLimitedOfSpectrum W (fun ν ↦ (2 * W : ℂ)⁻¹ * h (ν : AddCircle (2 * W))) t := by
      intro H h hH
      rw [L2.inner_def]
      have h1 : ∫ a, inner ℂ ((hE.toLp : Lp ℂ 2 (haarAddCircle (T := 2 * W))) a) (H a)
          ∂haarAddCircle = ∫ a, (starRingEnd ℂ) (liftIoc (2 * W) (-W)
            (fun ν : ℝ ↦ Complex.exp (2 * π * Complex.I * ν * (-t : ℂ))) a) * h a
            ∂haarAddCircle := by
        refine integral_congr_ae ?_
        filter_upwards [hE.coeFn_toLp, hH] with a h2 h3
        rw [h2, h3, RCLike.inner_apply']
      rw [h1, integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage (2 * W) (-W), hW',
        Complex.real_smul, bandLimitedOfSpectrum, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun ν hν ↦ ?_)
      rw [Set.uIoc_of_le (by linarith)] at hν
      rw [liftIoc_coe_apply (by rwa [hW']), ← Complex.exp_conj]
      simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      push_cast
      rw [mul_assoc (2 * (W : ℂ))⁻¹, mul_comm (h _)]
      congr 3
      ring
    have h1 := hsum.mapL (innerSL ℂ hE.toLp)
    simp only [innerSL_apply_apply, inner_smul_right] at h1
    rw [hinner g g (Filter.EventuallyEq.refl _ _)] at h1
    have h2 : ∀ n : ℤ, inner ℂ hE.toLp (fourierBasis (T := 2 * W) n) =
        (sinc (π * (2 * W * t - (-n : ℤ))) : ℂ) := fun n ↦ by
      rw [coe_fourierBasis, hinner _ _ (coeFn_fourierLp 2 n), ← bandLimitedOfSpectrum_pulse hW]
      congr 1 with ν
      rw [fourier_coe_apply]
      congr 2
      push_cast
      ring
    simp_rw [h2] at h1
    have h3 := (Equiv.neg ℤ).hasSum_iff.2 h1
    convert! h3 using 1
    ext n
    simp only [Function.comp_apply, Equiv.neg_apply, neg_neg]

private theorem sinc_pi_int (k n : ℤ) : sinc (π * (k - n)) = if n = k then 1 else 0 := by
  split_ifs with h
  · simp [h]
  · have h' : (k - n : ℝ) ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast Ne.symm h
    rw [sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero h')]
    have := Real.sin_int_mul_pi (k - n)
    push_cast at this
    rw [mul_comm, this, zero_div]

/-- The sum of the pulses takes the heights of the pulses at the samples: each pulse is `1` at its
own sample and `0` at the others. -/
private theorem eq_of_hasSum_pulses (hW : 0 < W) {x : ℤ → ℂ} {m : ℤ} {y : ℂ}
    (h : HasSum (fun n : ℤ ↦ x n * (sinc (π * (2 * W * (m / (2 * W) : ℝ) - n)) : ℂ)) y) :
    y = x m := by
  refine h.unique ?_
  convert! hasSum_single (f := fun n : ℤ ↦
    x n * (sinc (π * (2 * W * (m / (2 * W) : ℝ) - n)) : ℂ)) m fun n hn ↦ ?_ using 1
  · rw [mul_div_cancel₀ _ (by positivity : (2 * W) ≠ 0), sinc_pi_int]
    simp
  · rw [mul_div_cancel₀ _ (by positivity : (2 * W) ≠ 0), sinc_pi_int]
    simp [hn]

/-- The samples of a function that contains no frequencies over `W` are square summable, since they
are the Fourier coefficients of a square integrable spectrum. -/
private theorem summable_norm_sq_sample (hW : 0 < W) {f : ℝ → ℂ} (hf : IsBandLimited W f) :
    Summable fun n : ℤ ↦ ‖f (n / (2 * W))‖ ^ 2 := by
  obtain ⟨F, hF, rfl⟩ := hf
  have h := (hasSum_sq_fourierCoeffOn (by linarith : -W < W) hF).summable
  have h1 := ((Equiv.neg ℤ).summable_iff.2 h).mul_left (‖(2 * W : ℂ)‖ ^ 2)
  refine h1.congr fun n ↦ ?_
  rw [sample_eq_fourierCoeffOn hW, norm_mul (2 * W : ℂ), mul_pow]
  rfl

/-- **The sampling theorem** (Kotelnikov 1933; Shannon 1949), with the cardinal series of Whittaker
(1915). A function that contains no frequencies over `W` is the sum of the absolutely convergent
series `∑ₙ f(n / 2W) sinc (π (2Wt - n))`.

Proof by pulses: `sinc (π (2Wt - n))` is a pulse whose spectrum is constant in the band, up to the
phase of the delay, and which is `1` at the sample `n / 2W` and `0` at the other samples. The sum of
the pulses with the heights `f(n / 2W)` contains no frequencies over `W` and has the samples of `f`,
so it is `f` (`eq_of_isBandLimited_of_sample_eq`). The sum converges: the samples are square
summable, so the spectra of the partial sums converge in `L²`, and the value at a time `t` is
continuous in the spectrum. -/
theorem hasSum_sinc_of_isBandLimited (hW : 0 < W) {f : ℝ → ℂ} (hf : IsBandLimited W f)
    (t : ℝ) :
    HasSum (fun n : ℤ ↦ f (n / (2 * W)) * (sinc (π * (2 * W * t - n)) : ℂ)) (f t) := by
  obtain ⟨G, hG, hsum⟩ := exists_hasSum_pulses hW (summable_norm_sq_sample hW hf)
  have h : bandLimitedOfSpectrum W G = f :=
    eq_of_isBandLimited_of_sample_eq hW ⟨G, hG, rfl⟩ hf fun m ↦
      eq_of_hasSum_pulses hW (x := fun n : ℤ ↦ f (n / (2 * W))) (hsum (m / (2 * W)))
  rw [← h]
  rw [← h] at hsum
  exact hsum t

/-- Every square summable sequence is the sequence of samples of a function that contains no
frequencies over `W`: the sum of `∑ₙ xₙ sinc (π (2Wt - n))`. -/
theorem isBandLimited_tsum_sinc (hW : 0 < W) {x : ℤ → ℂ} (hx : Summable fun n ↦ ‖x n‖ ^ 2) :
    IsBandLimited W (fun t ↦ ∑' n, x n * (sinc (π * (2 * W * t - n)) : ℂ)) ∧
      ∀ m : ℤ, ∑' n, x n * (sinc (π * (2 * W * (m / (2 * W)) - n)) : ℂ) = x m := by
  obtain ⟨F, hF, hsum⟩ := exists_hasSum_pulses hW hx
  refine ⟨⟨F, hF, funext fun t ↦ (hsum t).tsum_eq⟩, fun m ↦ ?_⟩
  have h := hsum (m / (2 * W))
  rw [← eq_of_hasSum_pulses hW h, h.tsum_eq]

/-- The series `∑ₙ xₙ sinc (π (2Wt - n))` takes the value `xₖ` at `t = k / 2W`. -/
theorem sincSeries_div (hW : 0 < W) (x : ℤ → ℝ) (k : ℤ) : sincSeries W x (k / (2 * W)) = x k := by
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop k.natAbs] with M hM
  have h1 : ∀ n : ℤ, x n * sinc (π * (2 * W * (k / (2 * W)) - n)) = if n = k then x n else 0 := by
    intro n
    rw [mul_div_cancel₀ _ (by positivity : (2 * W) ≠ 0), sinc_pi_int, mul_ite, mul_one, mul_zero]
  simp_rw [h1]
  rw [Finset.sum_ite_eq', ite_eq_left]
  rw [Finset.mem_Icc]
  omega

/-- `∑ₙ sinc (π (2Wt - n)) sinc (π (2Ws - n)) = sinc (2πW (t - s))`. -/
theorem hasSum_sinc_mul_sinc (hW : 0 < W) (t s : ℝ) :
    HasSum (fun n : ℤ ↦ sinc (π * (2 * W * t - n)) * sinc (π * (2 * W * s - n)))
      (sinc (2 * π * W * (t - s))) := by
  have hWc : (W : ℂ) ≠ 0 := by exact_mod_cast hW.ne'
  have h := (hasSum_coeff_mul_coeff hW (memLp_exp (-s : ℂ)) (memLp_exp (t : ℂ))).mul_left
    ((2 * W : ℂ)⁻¹ ^ 2)
  have h1 : ∀ n : ℤ, ∫ ν in (-W)..W, Complex.exp (2 * π * Complex.I * ν * -s) *
      Complex.exp (2 * π * Complex.I * ν * (n / (2 * W))) =
      2 * W * (sinc (π * (2 * W * s - n)) : ℂ) := fun n ↦ by
    rw [integral_exp_mul_exp hW _ _ (-(s - n / (2 * W))) (by push_cast; ring), mul_neg, sinc_neg,
      sinc_shift hW]
  have h2 : ∀ n : ℤ, ∫ ν in (-W)..W, Complex.exp (2 * π * Complex.I * ν * t) *
      Complex.exp (-(2 * π * Complex.I * ν * (n / (2 * W)))) =
      2 * W * (sinc (π * (2 * W * t - n)) : ℂ) := fun n ↦ by
    simp_rw [← mul_neg]
    rw [integral_exp_mul_exp hW _ _ (t - n / (2 * W)) (by push_cast; ring), sinc_shift hW]
  simp_rw [h1, h2] at h
  rw [integral_exp_mul_exp hW _ _ (t - s) (by push_cast; ring)] at h
  rw [← Complex.hasSum_ofReal]
  convert! h using 1
  · ext n
    push_cast
    field_simp
  · field_simp

private theorem sinc_sq_le (x : ℝ) : sinc x ^ 2 ≤ 2 * (1 + x ^ 2)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h1 : sinc x ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_sinc_le_one x)
  have h2 : sinc x ^ 2 * x ^ 2 ≤ 1 := by
    by_cases hx : x = 0
    · simp [hx]
    · rw [sinc_of_ne_zero hx, div_pow, div_mul_cancel₀ _ (by positivity)]
      exact sin_sq_le_one x
  linarith

private theorem integrable_sinc_mul_sinc_unit (n m : ℤ) :
    Integrable fun u : ℝ ↦ sinc (π * (u - n)) * sinc (π * (u - m)) := by
  have hsq : ∀ k : ℤ, Integrable fun u : ℝ ↦ 2 * (1 + (π * (u - k)) ^ 2)⁻¹ := fun k ↦
    ((integrable_inv_one_add_sq.comp_mul_left' Real.pi_ne_zero).comp_sub_right (k : ℝ)).const_mul 2
  refine ((hsq n).add (hsq m)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun u ↦ ?_)
  have h1 := sinc_sq_le (π * (u - n))
  have h2 := sinc_sq_le (π * (u - m))
  rw [Real.norm_eq_abs, abs_mul]
  have h3 := two_mul_le_add_sq |sinc (π * (u - n))| |sinc (π * (u - m))|
  rw [sq_abs, sq_abs] at h3
  have h4 := mul_nonneg (abs_nonneg (sinc (π * (u - n)))) (abs_nonneg (sinc (π * (u - m))))
  simp only [Pi.add_apply]
  linarith

/-- Orthogonality of the integer translates of the cardinal sine, by cutting the line into unit
intervals and summing `∑ₖ sinc (π (u + k - n)) sinc (π (u + k - m)) = sinc (π (n - m))`. -/
private theorem integral_sinc_mul_sinc_unit (n m : ℤ) :
    ∫ u : ℝ, sinc (π * (u - n)) * sinc (π * (u - m)) = if n = m then 1 else 0 := by
  have hg := integrable_sinc_mul_sinc_unit n m
  have h1 := hg.hasSum_intervalIntegral_comp_add_int
  have h2 := hg.norm.hasSum_intervalIntegral_comp_add_int
  have hpt : ∀ u : ℝ, HasSum (fun k : ℤ ↦ sinc (π * (u + k - n)) * sinc (π * (u + k - m)))
      (if n = m then 1 else 0) := fun u ↦ by
    have h := hasSum_sinc_mul_sinc (W := 1 / 2) (by norm_num) (u - n) (u - m)
    have h' := (Equiv.neg ℤ).hasSum_iff.2 h
    have e : sinc (2 * π * (1 / 2) * (u - n - (u - m))) = if n = m then (1 : ℝ) else 0 := by
      rw [← sinc_pi_int m n]
      congr 1
      ring
    rw [e] at h'
    convert! h' using 1
    ext k
    simp only [Function.comp_apply, Equiv.neg_apply, Int.cast_neg]
    congr 2 <;> ring
  have h3 : HasSum (fun k : ℤ ↦ ∫ u in (0 : ℝ)..1,
      sinc (π * (u + k - n)) * sinc (π * (u + k - m)))
      (∫ _ in (0 : ℝ)..1, if n = m then (1 : ℝ) else 0) := by
    simp only [intervalIntegral.integral_of_le zero_le_one] at h2 ⊢
    have := hasSum_integral_of_summable_integral_norm
      (F := fun (k : ℤ) (u : ℝ) ↦ sinc (π * (u + k - n)) * sinc (π * (u + k - m)))
      (μ := volume.restrict (Set.Ioc (0 : ℝ) 1))
      (fun k ↦ (hg.comp_add_right (k : ℝ)).integrableOn) h2.summable
    simp_rw [fun u ↦ (hpt u).tsum_eq] at this
    exact this
  rw [h1.unique h3]
  simp

/-- The functions `t ↦ sinc (π (2Wt - n))` are orthogonal, each of squared norm `1 / 2W`. -/
theorem integral_sinc_mul_sinc (hW : 0 < W) (n m : ℤ) :
    ∫ t, sinc (π * (2 * W * t - n)) * sinc (π * (2 * W * t - m)) =
      if n = m then 1 / (2 * W) else 0 := by
  have h := Measure.integral_comp_mul_left
    (fun u : ℝ ↦ sinc (π * (u - n)) * sinc (π * (u - m))) (2 * W)
  rw [h, integral_sinc_mul_sinc_unit, abs_of_pos (by positivity), smul_eq_mul]
  split_ifs <;> simp

/-- The energy of a finite sum `∑ₙ xₙ sinc (π (2Wt - n))` is `∑ₙ xₙ² / 2W`. -/
theorem integral_sum_sinc_sq (hW : 0 < W) (s : Finset ℤ) (x : ℤ → ℝ) :
    ∫ t, (∑ n ∈ s, x n * sinc (π * (2 * W * t - n))) ^ 2 = (∑ n ∈ s, x n ^ 2) / (2 * W) := by
  have hint : ∀ n m : ℤ, Integrable fun t : ℝ ↦
      sinc (π * (2 * W * t - n)) * sinc (π * (2 * W * t - m)) := fun n m ↦
    (integrable_sinc_mul_sinc_unit n m).comp_mul_left' (by positivity : 2 * W ≠ 0)
  have h1 : ∀ t, (∑ n ∈ s, x n * sinc (π * (2 * W * t - n))) ^ 2 =
      ∑ n ∈ s, ∑ m ∈ s, x n * x m *
        (sinc (π * (2 * W * t - n)) * sinc (π * (2 * W * t - m))) := fun t ↦ by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
  simp_rw [h1]
  rw [integral_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun m _ ↦ (hint n m).const_mul _,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [integral_finsetSum _ fun m _ ↦ (hint n m).const_mul _]
  simp_rw [integral_const_mul, integral_sinc_mul_sinc hW, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq, ite_eq_left hn]
  ring

/-- A filter of square integrable characteristic `Y` acts on the samples of a function of
spectrum `F` by the discrete convolution with `filterCoeff W Y`: the output, of spectrum `Y F`,
has at `k / 2W` the value `∑ⱼ filterCoeff W Y j * f ((k - j) / 2W)`. -/
theorem hasSum_filterCoeff_mul_sample (hW : 0 < W) {F Y : ℝ → ℂ}
    (hF : MemLp F 2 (volume.restrict (Set.Ioc (-W) W)))
    (hY : MemLp Y 2 (volume.restrict (Set.Ioc (-W) W))) (k : ℤ) :
    HasSum (fun j : ℤ ↦ filterCoeff W Y j * bandLimitedOfSpectrum W F ((k - j) / (2 * W)))
      (bandLimitedOfSpectrum W (fun ν ↦ Y ν * F ν) (k / (2 * W))) := by
  have hWc : (W : ℂ) ≠ 0 := by exact_mod_cast hW.ne'
  have hG : MemLp (fun ν : ℝ ↦ F ν * Complex.exp (2 * π * Complex.I * ν * (k / (2 * W)))) 2
      (volume.restrict (Set.Ioc (-W) W)) := by
    refine hF.of_le (hF.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop)))
      (ae_of_all _ fun ν ↦ ?_)
    rw [norm_mul, show (2 * π * Complex.I * ν * (k / (2 * W)) : ℂ) =
      ((2 * π * ν * (k / (2 * W)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have h := (hasSum_coeff_mul_coeff hW hY hG).mul_left ((2 * W : ℂ)⁻¹)
  convert! h using 1
  · ext j
    rw [filterCoeff, bandLimitedOfSpectrum, one_div, mul_assoc]
    congr 2
    congr 1 with ν
    rw [mul_assoc (F ν), ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · rw [bandLimitedOfSpectrum, inv_mul_cancel_left₀ (by simpa using hWc)]
    congr 1 with ν
    push_cast
    ring

end InformationTheory
