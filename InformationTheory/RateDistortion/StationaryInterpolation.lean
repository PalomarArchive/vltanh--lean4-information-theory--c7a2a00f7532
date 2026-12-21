module

public import InformationTheory.Ensembles.Basic
public import InformationTheory.Ensembles.SpectralMeasure
public import InformationTheory.RateDistortion.InterpolationBounds
public import InformationTheory.RateDistortion.WhiteNoiseWindow
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! # Interpolation of a stationary band limited ensemble

Let `f` be a stationary ensemble of finite power `Q = E f(0)²`, whose functions are the sums of
their cardinal series `∑ₖ f(k / 2W) sinc (π (2Wt - k))`.

* A linear combination of samples, `∑ᵢ wᵢ f(nᵢ / 2W)`, has the mean square at most `Q B²` when
  `|∑ᵢ wᵢ e^{2πi nᵢ θ}| ≤ B` for every `θ` (`integral_sum_mul_sample_sq_le`): the mean square is the
  integral of the square of this modulus against the spectral measure of the samples.
* For the interpolation from samples at the points `i / R`, with kernels `ψᵢ`, the mean square of
the part of `f(t)` that comes from the samples outside a finite set `I` is at most `Q κ²`, with
  `κ = ∑_{i ∉ I} |ψᵢ(t)|` (`lintegral_sub_interpolation_sq_le`): the means of the partial sums of
the cardinal series converge to `f`, and their symbols are bounded by `1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal

namespace InformationTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ}
  {f : Ω → ℝ → ℝ}

omit [IsProbabilityMeasure P] in
/-- The values of a stationary ensemble have the same mean square at all times. -/
theorem integral_sq_apply_eq (hf : ∀ t, Measurable fun ω ↦ f ω t)
    (hstat : IsStationaryEnsemble (P.map f)) (hpow : Integrable (fun ω ↦ f ω 0 ^ 2) P) (t : ℝ) :
    MemLp (fun ω ↦ f ω t) 2 P ∧ ∫ ω, f ω t ^ 2 ∂P = ∫ ω, f ω 0 ^ 2 ∂P := by
  have hfm : Measurable f := Measurable.of_eval hf
  have hmp : MeasurePreserving (timeShift t) (P.map f) (P.map f) :=
    ⟨measurable_timeShift t, hstat t⟩
  have he : Measurable fun g : ℝ → ℝ ↦ g 0 := measurable_pi_apply 0
  have hx : MemLp (fun g : ℝ → ℝ ↦ g 0) 2 (P.map f) := by
    rw [memLp_two_iff_integrable_sq he.aestronglyMeasurable,
      integrable_map_measure (he.pow_const 2).aestronglyMeasurable hfm.aemeasurable]
    exact hpow
  have hval : ∀ g : ℝ → ℝ, timeShift t g 0 = g t := fun g ↦ by simp [timeShift]
  have h1 : MemLp (fun g : ℝ → ℝ ↦ g t) 2 (P.map f) := by
    have := hx.comp_measurePreserving hmp
    simpa only [Function.comp_def, hval] using this
  constructor
  · exact h1.comp_of_map hfm.aemeasurable
  · have h2 := integral_map (μ := P) hfm.aemeasurable (f := fun g : ℝ → ℝ ↦ g t ^ 2)
      ((measurable_pi_apply t).pow_const 2).aestronglyMeasurable
    have h3 := integral_map (μ := P) hfm.aemeasurable (f := fun g : ℝ → ℝ ↦ g 0 ^ 2)
      (he.pow_const 2).aestronglyMeasurable
    have h4 := integral_map (μ := P.map f) (measurable_timeShift t).aemeasurable
      (f := fun g : ℝ → ℝ ↦ g 0 ^ 2) (he.pow_const 2).aestronglyMeasurable
    rw [hstat t] at h4
    simp only [hval] at h4
    rw [← h2, ← h3, h4]

/-- **The mean square of a linear combination of samples** is at most `B²` times the power, when the
trigonometric polynomial of its coefficients is bounded by `B`. -/
theorem integral_sum_mul_sample_sq_le (hf : ∀ t, Measurable fun ω ↦ f ω t)
    (hstat : IsStationaryEnsemble (P.map f)) (hpow : Integrable (fun ω ↦ f ω 0 ^ 2) P)
    {ι : Type*} (s : Finset ι) (n : ι → ℤ) (w : ι → ℝ) {B : ℝ}
    (hB : ∀ θ : ℝ, ‖∑ i ∈ s, (w i : ℂ) * Complex.exp ((2 * π * n i * θ : ℝ) * Complex.I)‖ ≤ B) :
    Integrable (fun ω ↦ (∑ i ∈ s, w i * f ω (n i / (2 * W))) ^ 2) P ∧
      ∫ ω, (∑ i ∈ s, w i * f ω (n i / (2 * W))) ^ 2 ∂P ≤ B ^ 2 * ∫ ω, f ω 0 ^ 2 ∂P := by
  have hfm : Measurable f := Measurable.of_eval hf
  have hL : MemLp (fun ω ↦ ∑ i ∈ s, w i * f ω (n i / (2 * W))) 2 P :=
    memLp_finsetSum _ fun i _ ↦ (integral_sq_apply_eq hf hstat hpow _).1.const_mul _
  refine ⟨hL.integrable_sq, ?_⟩
  -- the shifts by a sample on the space of functions
  set μ := P.map f with hμ
  have hμp : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  set σ : ℤ → (ℝ → ℝ) → ℝ → ℝ := fun k ↦ timeShift (k / (2 * W)) with hσ
  set x : (ℝ → ℝ) → ℝ := fun g ↦ g 0 with hx
  have hxm : Measurable x := measurable_pi_apply 0
  have hact : IsShiftAction σ μ :=
    { zero := fun g ↦ by funext t; simp [hσ, timeShift]
      add := fun a b g ↦ by
        funext t
        simp only [hσ, timeShift]
        congr 1
        push_cast
        ring
      preserving := fun a ↦ ⟨measurable_timeShift _, hstat _⟩ }
  have hxL : MemLp x 2 μ := by
    rw [memLp_two_iff_integrable_sq hxm.aestronglyMeasurable, hμ,
      integrable_map_measure (hxm.pow_const 2).aestronglyMeasurable hfm.aemeasurable]
    exact hpow
  obtain ⟨ν, hν, hspec⟩ := exists_spectralMeasure hact hxL
  classical
  set c : ℤ →₀ ℝ := ∑ i ∈ s, Finsupp.single (n i) (w i) with hc
  have hshift : ∀ g, shiftSum σ x c g = ∑ i ∈ s, w i * g (n i / (2 * W)) := fun g ↦ by
    rw [shiftSum, hc, ← Finsupp.sum_finsetSum_index (fun _ ↦ zero_mul _)
      fun _ _ _ ↦ add_mul _ _ _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.sum_single_index (zero_mul _)]
    simp [hσ, hx, timeShift]
  have htrig : ∀ θ, ‖trigPoly c θ‖ ≤ B := fun θ ↦ by
    induction θ using QuotientAddGroup.induction_on with
    | H θ =>
      have h1 : trigPoly c (θ : UnitAddCircle) =
          ∑ i ∈ s, (w i : ℂ) * Complex.exp ((2 * π * n i * θ : ℝ) * Complex.I) := by
        rw [trigPoly, hc, ← Finsupp.sum_finsetSum_index (fun _ ↦ by simp)
          fun _ _ _ ↦ by push_cast; ring]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finsupp.sum_single_index (by simp), fourier_coe_apply]
        congr 2
        push_cast
        ring
      rw [h1]
      exact hB θ
  have hmass : ν.real Set.univ = ∫ ω, f ω 0 ^ 2 ∂P := by
    have h1 := hspec 0
    simp only [fourier_zero, Complex.one_re, integral_const, smul_eq_mul, mul_one] at h1
    rw [h1, covariance, hμ, integral_map hfm.aemeasurable (by
      exact (hxm.mul (hxm.comp (measurable_timeShift _))).aestronglyMeasurable)]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp [hσ, hx, timeShift, sq]
  have h2 := hspec.integral_eq hact hxL c
  have h3 : ∫ ω, (∑ i ∈ s, w i * f ω (n i / (2 * W))) ^ 2 ∂P = ∫ g, shiftSum σ x c g ^ 2 ∂μ := by
    rw [hμ, integral_map hfm.aemeasurable
      ((measurable_shiftSum hact hxm c).pow_const 2).aestronglyMeasurable]
    simp only [hshift]
  rw [h3, ← h2, ← hmass]
  calc ∫ θ, ‖trigPoly c θ‖ ^ 2 ∂ν ≤ ∫ _, B ^ 2 ∂ν := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (integrable_const _) (Eventually.of_forall fun θ ↦ ?_)
        exact pow_le_pow_left₀ (norm_nonneg _) (htrig θ) 2
    _ = _ := by rw [integral_const, smul_eq_mul, mul_comm]

/-- **The interpolation error of a stationary band limited ensemble.** When the pulses of the band
`W` are recovered from their samples at the points `i / R` by the kernels `ψᵢ` at the time `t`, the
mean square of the part of `f(t)` due to the samples outside a finite set `I` is at most `κ²` times
the power, for `∑_{i ∉ I} |ψᵢ(t)| ≤ κ`. -/
theorem lintegral_sub_interpolation_sq_le (hf : ∀ t, Measurable fun ω ↦ f ω t)
    (hband : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M,
      f ω (n / (2 * W)) * sinc (π * (2 * W * t - n))) atTop (𝓝 (f ω t)))
    (hstat : IsStationaryEnsemble (P.map f)) (hpow : Integrable (fun ω ↦ f ω 0 ^ 2) P)
    {R t : ℝ} {ψ : ℤ → ℝ}
    (hψ : ∀ k : ℤ, HasSum (fun i : ℤ ↦ sincPulse W k (i / R) * ψ i) (sincPulse W k t))
    (I : Finset ℤ) {κ : ℝ} (hs : Summable fun i ↦ |if i ∈ I then 0 else ψ i|)
    (hκ : ∑' i, |if i ∈ I then 0 else ψ i| ≤ κ) :
    ∫⁻ ω, ENNReal.ofReal ((f ω t - ∑ i ∈ I, f ω (i / R) * ψ i) ^ 2) ∂P ≤
      ENNReal.ofReal (κ ^ 2 * ∫ ω, f ω 0 ^ 2 ∂P) := by
  -- the coefficients of the error
  set r : ℤ → ℝ := fun k ↦ sincPulse W k t - ∑ i ∈ I, sincPulse W k (i / R) * ψ i with hr
  have hrsum : ∀ k, HasSum (fun i ↦ (if i ∈ I then 0 else ψ i) * sincPulse W k (i / R)) (r k) := by
    intro k
    have h1 : HasSum (fun i ↦ if i ∈ I then sincPulse W k (i / R) * ψ i else 0)
        (∑ i ∈ I, sincPulse W k (i / R) * ψ i) := by
      have h2 : HasSum (fun i ↦ if i ∈ I then sincPulse W k (i / R) * ψ i else 0)
          (∑ i ∈ I, if i ∈ I then sincPulse W k (i / R) * ψ i else 0) :=
        hasSum_sum_of_ne_finset_zero fun i hi ↦ by simp [hi]
      have h3 : ∑ i ∈ I, (if i ∈ I then sincPulse W k (i / R) * ψ i else 0) =
          ∑ i ∈ I, sincPulse W k (i / R) * ψ i :=
        Finset.sum_congr rfl fun i hi ↦ by simp [hi]
      rwa [h3] at h2
    refine ((hψ k).sub h1).congr_fun fun i ↦ ?_
    by_cases hi : i ∈ I <;> simp [hi, mul_comm]
  -- the means of the partial sums
  set A : ℕ → Ω → ℝ := fun J ω ↦ ∑ q ∈ Finset.range J ×ˢ Finset.range J,
    ((J : ℝ)⁻¹ * r ((q.1 : ℤ) - q.2)) * f ω ((((q.1 : ℤ) - q.2 : ℤ) : ℝ) / (2 * W)) with hA
  have hmean : ∀ᵐ ω ∂P, ∀ u, Tendsto (fun J : ℕ ↦ (J : ℝ)⁻¹ * ∑ j ∈ Finset.range J,
      ∑ l ∈ Finset.range J, f ω ((((j : ℤ) - l : ℤ) : ℝ) / (2 * W)) *
        sincPulse W ((j : ℤ) - l) u) atTop (𝓝 (f ω u)) := by
    filter_upwards [hband] with ω hω u
    refine (Filter.Tendsto.cesaro (hω u)).congr fun J ↦ ?_
    rw [sum_range_sub_eq (fun k ↦ f ω (k / (2 * W)) * sincPulse W k u) J]
    rfl
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun J ↦ A J ω) atTop
      (𝓝 (f ω t - ∑ i ∈ I, f ω (i / R) * ψ i)) := by
    filter_upwards [hmean] with ω hω
    have h1 := (hω t).sub (tendsto_finsetSum I fun i _ ↦ (hω (i / R)).mul_const (ψ i))
    refine h1.congr fun J ↦ ?_
    simp only [hA, hr, Finset.sum_product]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_sub, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  -- their mean squares
  have hκ0 : 0 ≤ κ := le_trans (tsum_nonneg fun _ ↦ abs_nonneg _) hκ
  have hbound : ∀ J : ℕ, 0 < J →
      ∫⁻ ω, ENNReal.ofReal (A J ω ^ 2) ∂P ≤ ENNReal.ofReal (κ ^ 2 * ∫ ω, f ω 0 ^ 2 ∂P) := by
    intro J hJ
    obtain ⟨h1, h2⟩ := integral_sum_mul_sample_sq_le (W := W) hf hstat hpow
      (Finset.range J ×ˢ Finset.range J) (fun q ↦ (q.1 : ℤ) - q.2)
      (fun q ↦ (J : ℝ)⁻¹ * r ((q.1 : ℤ) - q.2)) (B := κ) fun θ ↦ by
        -- the symbol is a sum of means bounded by `1`
        set Φ : ℤ → ℂ := fun i ↦ (J : ℂ)⁻¹ * ∑ j ∈ Finset.range J, ∑ l ∈ Finset.range J,
          (sincPulse W ((j : ℤ) - l) (i / R) : ℂ) *
            Complex.exp ((2 * π * ((j : ℝ) - l) * θ : ℝ) * Complex.I) with hΦ
        have h3 : HasSum (fun i ↦ ((if i ∈ I then 0 else ψ i : ℝ) : ℂ) * Φ i)
            (∑ q ∈ Finset.range J ×ˢ Finset.range J, (((J : ℝ)⁻¹ * r ((q.1 : ℤ) - q.2) : ℝ) : ℂ) *
              Complex.exp ((2 * π * (((q.1 : ℤ) - q.2 : ℤ) : ℝ) * θ : ℝ) * Complex.I)) := by
          have h4 : HasSum (fun i ↦ ∑ q ∈ Finset.range J ×ˢ Finset.range J,
              ((J : ℂ)⁻¹ * Complex.exp ((2 * π * (((q.1 : ℤ) - q.2 : ℤ) : ℝ) * θ : ℝ) *
                Complex.I)) * (((if i ∈ I then 0 else ψ i) *
                  sincPulse W ((q.1 : ℤ) - q.2) (i / R) : ℝ) : ℂ))
              (∑ q ∈ Finset.range J ×ˢ Finset.range J, ((J : ℂ)⁻¹ *
                Complex.exp ((2 * π * (((q.1 : ℤ) - q.2 : ℤ) : ℝ) * θ : ℝ) * Complex.I)) *
                  ((r ((q.1 : ℤ) - q.2) : ℝ) : ℂ)) :=
            hasSum_sum fun q _ ↦ (Complex.hasSum_ofReal.2 (hrsum _)).mul_left _
          have h5 : ∑ q ∈ Finset.range J ×ˢ Finset.range J,
              (((J : ℝ)⁻¹ * r ((q.1 : ℤ) - q.2) : ℝ) : ℂ) *
                Complex.exp ((2 * π * (((q.1 : ℤ) - q.2 : ℤ) : ℝ) * θ : ℝ) * Complex.I) =
              ∑ q ∈ Finset.range J ×ˢ Finset.range J, ((J : ℂ)⁻¹ *
                Complex.exp ((2 * π * (((q.1 : ℤ) - q.2 : ℤ) : ℝ) * θ : ℝ) * Complex.I)) *
                  ((r ((q.1 : ℤ) - q.2) : ℝ) : ℂ) :=
            Finset.sum_congr rfl fun q _ ↦ by push_cast; ring
          rw [h5]
          refine h4.congr_fun fun i ↦ ?_
          rw [hΦ, Finset.sum_product]
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          push_cast
          ring
        refine le_trans (h3.norm_le_of_bounded (hs.hasSum) fun i ↦ ?_) hκ
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (norm_fejer_sincPulse_le hJ _ _)
    rw [← ofReal_integral_eq_lintegral_ofReal h1 (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal h2
  -- Fatou's lemma
  have hAm : ∀ J, Measurable fun ω ↦ ENNReal.ofReal (A J ω ^ 2) := fun J ↦
    ((Finset.measurable_fun_sum _ fun q _ ↦ (hf _).const_mul _).pow_const 2).ennreal_ofReal
  calc ∫⁻ ω, ENNReal.ofReal ((f ω t - ∑ i ∈ I, f ω (i / R) * ψ i) ^ 2) ∂P
      = ∫⁻ ω, liminf (fun J ↦ ENNReal.ofReal (A J ω ^ 2)) atTop ∂P := by
        refine lintegral_congr_ae (hlim.mono fun ω hω ↦ ?_)
        exact (ENNReal.tendsto_ofReal (hω.pow 2)).liminf_eq.symm
    _ ≤ liminf (fun J ↦ ∫⁻ ω, ENNReal.ofReal (A J ω ^ 2) ∂P) atTop := lintegral_liminf_le hAm
    _ ≤ liminf (fun _ : ℕ ↦ ENNReal.ofReal (κ ^ 2 * ∫ ω, f ω 0 ^ 2 ∂P)) atTop := by
        refine liminf_le_liminf ?_
        filter_upwards [eventually_gt_atTop 0] with J hJ using hbound J hJ
    _ = _ := liminf_const _

end InformationTheory
