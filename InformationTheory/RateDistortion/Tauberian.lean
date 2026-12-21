module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # A Tauberian theorem for translation bounded densities

Let `V` be a euclidean space of dimension `d` and `w(x) = (1 + ‖x‖)^{-(d+1)}` (`polyWeight`). Let
`D` be a function with `sup_z ∫ |D(x)| w(x - z) dx < ∞`, and let `k` be an integrable function whose
Fourier transform has no zeros. If `∫ D(x) k(x - z) dx = 0` for every `z`, then `D = 0` almost
everywhere (`ae_eq_zero_of_correlation_eq_zero`). For a bounded `D` this is a form of Wiener's
Tauberian theorem.

Proof. Write `T f (z) = ∫ D(x) f(x - z) dx`. For an integrable `h`,
`∫ h(v) T f (z + v) dv = T (h * f) (z)`; so `∫ k(v) T f (z + v) dv = 0` for every Schwartz function
`f`. Let `f` have a Fourier transform supported in a small ball around `ξ₀`, and let `Ψ` be a
Schwartz function whose Fourier transform is `1` on this ball; then `Ψ * f = f`, so
`T f (z) = ∫ Ψ(v) T f (z + v) dv`, and

`k̂(ξ₀) T f (z) = ∫ k(u) ∫ (e^{-2πi⟨u, ξ₀⟩} Ψ(y) - Ψ(y - u)) T f (z + y) dy du`.

For `Ψ(y) = λ^d e^{2πi⟨ξ₀, y⟩} Ψ₀(λ y)` the inner integral of the absolute value of the kernel is
`∫ |Ψ₀(y) - Ψ₀(y - λ u)| dy`, which tends to `0` with `λ`. For small `λ` this gives
`‖T f‖_∞ ≤ q ‖T f‖_∞` with `q < 1`, so `T f = 0`. A smooth partition of unity on the Fourier side
gives `T f = 0` for every `f` whose Fourier transform is smooth with compact support, and these
functions approximate every smooth function with compact support.

## Main statements

* `InformationTheory.exists_lintegral_mul_polyWeight_le`
* `InformationTheory.ae_eq_zero_of_correlation_eq_zero`
-/

@[expose] public section

open MeasureTheory Real FourierTransform Filter Topology Module

open scoped ENNReal ContDiff RealInnerProductSpace SchwartzMap Manifold

namespace InformationTheory

section Weight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The weight `(1 + ‖x‖)^{-(d+1)}` on a space of dimension `d`. -/
noncomputable def polyWeight (x : E) : ℝ :=
  (1 + ‖x‖) ^ (-((finrank ℝ E : ℝ) + 1))

theorem polyWeight_pos (x : E) : 0 < polyWeight x :=
  rpow_pos_of_pos (by positivity) _

theorem continuous_polyWeight : Continuous (polyWeight : E → ℝ) :=
  Continuous.rpow_const (by fun_prop) fun x ↦ Or.inl (by positivity : (1 : ℝ) + ‖x‖ ≠ 0)

/-- `w(x) ≤ (1 + ‖y‖)^{d+1} w(x - y)`. -/
theorem polyWeight_le (x y : E) :
    polyWeight x ≤ (1 + ‖y‖) ^ ((finrank ℝ E : ℝ) + 1) * polyWeight (x - y) := by
  have h : 1 + ‖x - y‖ ≤ (1 + ‖y‖) * (1 + ‖x‖) := by
    have := norm_sub_le x y
    nlinarith [norm_nonneg x, norm_nonneg y]
  have hx : 0 < 1 + ‖x‖ := by positivity
  have hy : 0 < 1 + ‖y‖ := by positivity
  have hxy : 0 < 1 + ‖x - y‖ := by positivity
  have h1 := rpow_le_rpow hxy.le h (by positivity : 0 ≤ (finrank ℝ E : ℝ) + 1)
  rw [mul_rpow hy.le hx.le] at h1
  rw [polyWeight, polyWeight, rpow_neg hx.le, rpow_neg hxy.le, ← div_eq_mul_inv,
    le_div_iff₀ (rpow_pos_of_pos hxy _), inv_mul_eq_div, div_le_iff₀ (rpow_pos_of_pos hx _)]
  exact h1

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

theorem integrable_polyWeight : Integrable (polyWeight : E → ℝ) μ :=
  integrable_one_add_norm (by linarith)

/-- If `b ≥ 0` satisfies `∫ b(x) κ(x - y) dx ≤ 1` for every `y`, for a kernel `κ` bounded below by
`m > 0` on the unit ball, then `∫ b(x) w(x - z) dx` is bounded in `z`. -/
theorem exists_lintegral_mul_polyWeight_le {b κ : E → ℝ≥0∞} (hb : Measurable b)
    (hκ : Measurable κ) {m : ℝ≥0∞} (hm : m ≠ 0) (hm' : m ≠ ⊤)
    (hκm : ∀ v, ‖v‖ ≤ 1 → m ≤ κ v) (h : ∀ y, ∫⁻ x, b x * κ (x - y) ∂μ ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ z, ∫⁻ x, b x * ENNReal.ofReal (polyWeight (x - z)) ∂μ ≤ C := by
  set W : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (polyWeight x) with hW
  have hWm : Measurable W := continuous_polyWeight.measurable.ennreal_ofReal
  set c : ℝ≥0∞ := ENNReal.ofReal (2 ^ ((finrank ℝ E : ℝ) + 1)) with hc
  set β : ℝ≥0∞ := μ (Metric.closedBall 0 1) with hβ
  have hβ0 : β ≠ 0 := (Metric.measure_closedBall_pos μ 0 one_pos).ne'
  have hβt : β ≠ ⊤ := measure_closedBall_lt_top.ne
  -- the weight is at most a multiple of its average against `κ`
  have hle : ∀ u, W u * (m * β) ≤ c * ∫⁻ t, W t * κ (u - t) ∂μ := fun u ↦ by
    calc W u * (m * β) = ∫⁻ v in Metric.closedBall 0 1, W u * m ∂μ := by
          rw [setLIntegral_const, mul_assoc]
      _ ≤ ∫⁻ v in Metric.closedBall 0 1, c * (W (u - v) * κ v) ∂μ := by
          refine setLIntegral_mono' Metric.isClosed_closedBall.measurableSet fun v hv ↦ ?_
          have hv1 : ‖v‖ ≤ 1 := by simpa using hv
          have h1 : W u ≤ c * W (u - v) := by
            rw [hW, hc]
            simp only
            rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ((polyWeight_le u v).trans ?_)
            have := (polyWeight_pos (u - v)).le
            gcongr
            linarith
          calc W u * m ≤ (c * W (u - v)) * κ v := mul_le_mul' h1 (hκm v hv1)
            _ = _ := by ring
      _ ≤ ∫⁻ v, c * (W (u - v) * κ v) ∂μ := setLIntegral_le_lintegral _ _
      _ = c * ∫⁻ v, W (u - v) * κ v ∂μ := lintegral_const_mul _ (by fun_prop)
      _ = c * ∫⁻ t, W t * κ (u - t) ∂μ := by
          rw [← lintegral_sub_left_eq_self (fun t ↦ W t * κ (u - t)) u]
          simp
  have hmβ0 : m * β ≠ 0 := mul_ne_zero hm hβ0
  have hmβt : m * β ≠ ⊤ := ENNReal.mul_ne_top hm' hβt
  have hWt : ∫⁻ t, W t ∂μ ≠ ⊤ := (integrable_polyWeight (μ := μ)).lintegral_lt_top.ne
  refine ⟨c * (∫⁻ t, W t ∂μ) / (m * β), ?_, fun z ↦ ?_⟩
  · exact ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWt) hmβ0
  · have hbW : Measurable fun x ↦ b x * W (x - z) := by fun_prop
    rw [ENNReal.le_div_iff_mul_le (Or.inl hmβ0) (Or.inl hmβt), ← lintegral_mul_const _ hbW]
    calc ∫⁻ x, b x * W (x - z) * (m * β) ∂μ
        ≤ ∫⁻ x, c * ∫⁻ t, W t * (b x * κ (x - (z + t))) ∂μ ∂μ := by
          refine lintegral_mono fun x ↦ ?_
          calc b x * W (x - z) * (m * β) = b x * (W (x - z) * (m * β)) := by ring
            _ ≤ b x * (c * ∫⁻ t, W t * κ (x - z - t) ∂μ) := mul_le_mul_right (hle _) _
            _ = c * (b x * ∫⁻ t, W t * κ (x - z - t) ∂μ) := by ring
            _ = c * ∫⁻ t, W t * (b x * κ (x - (z + t))) ∂μ := by
                rw [← lintegral_const_mul _ (by fun_prop)]
                congr 2
                funext t
                rw [sub_sub]; ring
      _ = c * ∫⁻ t, ∫⁻ x, W t * (b x * κ (x - (z + t))) ∂μ ∂μ := by
          rw [lintegral_const_mul _ (Measurable.lintegral_prod_right' (f := fun p : E × E ↦
            W p.2 * (b p.1 * κ (p.1 - (z + p.2)))) (by fun_prop)),
            lintegral_lintegral_swap (by fun_prop)]
      _ ≤ c * ∫⁻ t, W t ∂μ := by
          gcongr with t
          rw [lintegral_const_mul _ (by fun_prop)]
          exact (mul_le_mul_right (h _) _).trans_eq (mul_one _)

end Weight

section Correlation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The correlation `T f (z) = ∫ D(x) f(x - z) dx`. -/
noncomputable def correlation (D : V → ℝ) (f : V → ℂ) (z : V) : ℂ :=
  ∫ x, (D x : ℂ) * f (x - z)

variable {D : V → ℝ}

/-- `∫ h(v) T f (z + v) dv = T (h * f) (z)` for an integrable `h` and a bounded correlation of the
absolute values. -/
theorem integral_mul_correlation (hD : Measurable D) {f h : V → ℂ} (hf : Measurable f)
    (hh : Integrable h) (hhm : Measurable h) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hb : ∀ z, ∫⁻ x, ‖D x‖ₑ * ‖f (x - z)‖ₑ ≤ C) (z : V) :
    ∫ v, h v * correlation D f (z + v) = ∫ x, (D x : ℂ) * ∫ v, h v * f (x - z - v) := by
  have hDc : Measurable fun x ↦ (D x : ℂ) := Complex.measurable_ofReal.comp hD
  have hm : Measurable fun p : V × V ↦ h p.1 * ((D p.2 : ℂ) * f (p.2 - (z + p.1))) := by fun_prop
  have hint : Integrable (fun p : V × V ↦ h p.1 * ((D p.2 : ℂ) * f (p.2 - (z + p.1))))
      (volume.prod volume) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm.eNorm.aemeasurable]
    simp only [eNorm_mul]
    calc ∫⁻ v, ∫⁻ x, ‖h v‖ₑ * (‖(D x : ℂ)‖ₑ * ‖f (x - (z + v))‖ₑ)
        ≤ ∫⁻ v, ‖h v‖ₑ * C := by
          refine lintegral_mono fun v ↦ ?_
          rw [lintegral_const_mul _ (by fun_prop)]
          gcongr
          refine le_trans (le_of_eq ?_) (hb (z + v))
          refine lintegral_congr fun x ↦ ?_
          congr 1
          rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]
      _ < ⊤ := by
          rw [lintegral_mul_const _ hhm.eNorm]
          exact ENNReal.mul_lt_top hh.2 hC.lt_top
  calc ∫ v, h v * correlation D f (z + v)
      = ∫ v, ∫ x, h v * ((D x : ℂ) * f (x - (z + v))) := by
        simp only [correlation, integral_const_mul]
    _ = ∫ x, ∫ v, h v * ((D x : ℂ) * f (x - (z + v))) := integral_integral_swap hint
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        simp only
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
        simp only [sub_sub]
        ring

/-- The convolution of an integrable function with an inverse Fourier transform:
`h * 𝓕⁻ θ = 𝓕⁻ (𝓕 h θ)`. -/
theorem integral_mul_fourierInv {h θ : V → ℂ} (hh : Integrable h) (hθ : Integrable θ) (u : V) :
    ∫ v, h v * 𝓕⁻ θ (u - v) = 𝓕⁻ (fun ξ ↦ 𝓕 h ξ * θ ξ) u := by
  have hint : Integrable (fun p : V × V ↦ h p.1 *
      (Complex.exp ((2 * π * ⟪p.2, u - p.1⟫ : ℝ) * Complex.I) * θ p.2)) (volume.prod volume) := by
    have h1 : Integrable (fun p : V × V ↦ h p.1 * θ p.2) (volume.prod volume) := hh.mul_prod hθ
    have hc : Continuous fun p : V × V ↦
        Complex.exp ((2 * π * ⟪p.2, u - p.1⟫ : ℝ) * Complex.I) := by fun_prop
    refine (h1.bdd_mul (c := 1) hc.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)).congr
      (Eventually.of_forall fun p ↦ ?_)
    · rw [Complex.norm_exp_ofReal_mul_I]
    · simp only; ring
  simp only [fourierInv_eq', fourier_eq', smul_eq_mul]
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  simp only
  rw [← mul_assoc, mul_comm (Complex.exp _) (∫ v, _), ← integral_mul_const, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  simp only
  have : Complex.exp ((2 * π * ⟪ξ, u - v⟫ : ℝ) * Complex.I) =
      Complex.exp ((-2 * π * ⟪v, ξ⟫ : ℝ) * Complex.I) *
        Complex.exp ((2 * π * ⟪ξ, u⟫ : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    rw [inner_sub_right, real_inner_comm v ξ]
    push_cast
    ring
  rw [this]
  ring

/-- Scaling and modulation: `𝓕⁻ (η((· - ξ₀)/λ)) (y) = λ^d e^{2πi⟨ξ₀, y⟩} 𝓕⁻ η (λ y)`. -/
theorem fourierInv_scaled (η : V → ℂ) (ξ₀ : V) {lam : ℝ} (hlam : 0 < lam) (y : V) :
    𝓕⁻ (fun ξ ↦ η (lam⁻¹ • (ξ - ξ₀))) y =
      (lam ^ finrank ℝ V : ℝ) * (Complex.exp ((2 * π * ⟪ξ₀, y⟫ : ℝ) * Complex.I) *
        𝓕⁻ η (lam • y)) := by
  simp only [fourierInv_eq', smul_eq_mul]
  rw [← integral_add_right_eq_self _ ξ₀]
  let H : V → ℂ := fun ζ ↦ Complex.exp ((2 * π * ⟪lam • ζ + ξ₀, y⟫ : ℝ) * Complex.I) * η ζ
  have h : ∫ ξ, H (lam⁻¹ • ξ) = |lam ^ finrank ℝ V| • ∫ ζ, H ζ :=
    Measure.integral_comp_inv_smul volume H lam
  have h1 : ∀ ξ : V, lam • lam⁻¹ • ξ = ξ := fun ξ ↦ by
    rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
  simp only [H, h1] at h
  simp only [add_sub_cancel_right]
  rw [h, abs_of_pos (pow_pos hlam _), Complex.real_smul,
    ← integral_const_mul (Complex.exp ((2 * π * ⟪ξ₀, y⟫ : ℝ) * Complex.I))]
  refine congrArg (fun a : ℂ ↦ ((lam ^ finrank ℝ V : ℝ) : ℂ) * a)
    (integral_congr_ae (Eventually.of_forall fun ζ : V ↦ ?_))
  simp only
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [inner_add_left, inner_smul_left, inner_smul_right]
  simp only [conj_trivial]
  push_cast
  ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- A Schwartz function is bounded by a multiple of the weight. -/
theorem exists_norm_le_mul_polyWeight (ψ : 𝓢(V, ℂ)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x, ‖ψ x‖ ≤ c * polyWeight x := by
  set d := finrank ℝ V
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (d + 1, 0)) (k := d + 1)
    (n := 0) le_rfl le_rfl ψ
  simp only [norm_iteratedFDeriv_zero] at h
  refine ⟨_, le_trans (by positivity) (h 0), fun x ↦ ?_⟩
  have hx : 0 < 1 + ‖x‖ := by positivity
  rw [polyWeight, rpow_neg hx.le, ← div_eq_mul_inv, le_div_iff₀ (rpow_pos_of_pos hx _), mul_comm]
  have he : (1 + ‖x‖) ^ ((d : ℝ) + 1) = (1 + ‖x‖) ^ (d + 1) := by
    rw [← rpow_natCast]; push_cast; rfl
  rw [he]
  exact h x

/-- The inverse Fourier transform of a smooth function with compact support is a Schwartz function
with that Fourier transform. -/
theorem exists_schwartz_fourierInv {θ : V → ℂ} (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ) :
    ∃ ψ : 𝓢(V, ℂ), (ψ : V → ℂ) = 𝓕⁻ θ ∧ 𝓕 (ψ : V → ℂ) = θ := by
  refine ⟨𝓕⁻ (hc.toSchwartzMap hθ), SchwartzMap.fourierInv_coe _, ?_⟩
  rw [← SchwartzMap.fourier_coe, fourier_fourierInv_eq]
  rfl

/-- The `L¹` distance of a Schwartz function to its translates tends to `0`. -/
theorem tendsto_integral_norm_sub_translate (ψ : 𝓢(V, ℂ)) :
    Tendsto (fun h : V ↦ ∫ y, ‖ψ y - ψ (y - h)‖) (𝓝 0) (𝓝 0) := by
  obtain ⟨c, hc, hψ⟩ := exists_norm_le_mul_polyWeight ψ
  have h0 : (0 : ℝ) = ∫ y : V, ‖ψ y - ψ (y - 0)‖ := by simp
  rw [h0]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y ↦ c * polyWeight y + c * (2 ^ ((finrank ℝ V : ℝ) + 1) * polyWeight y))
    (Eventually.of_forall fun h ↦ by fun_prop) ?_
    ((integrable_polyWeight.const_mul _).add ((integrable_polyWeight.const_mul _).const_mul _))
    (Eventually.of_forall fun y ↦ ?_)
  · filter_upwards [Metric.closedBall_mem_nhds (0 : V) one_pos] with h hh
    have hh1 : ‖h‖ ≤ 1 := by simpa using hh
    refine Eventually.of_forall fun y ↦ ?_
    rw [norm_norm]
    refine (norm_sub_le _ _).trans (add_le_add (hψ y) ((hψ _).trans ?_))
    gcongr
    have h1 := polyWeight_le (y - h) (-h)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at h1
    refine h1.trans ?_
    have := (polyWeight_pos y).le
    gcongr
    linarith
  · have : Continuous fun h : V ↦ ‖ψ y - ψ (y - h)‖ := by fun_prop
    exact this.tendsto 0

/-- The correlation with a Schwartz function is bounded and measurable. -/
theorem exists_norm_correlation_le (hD : Measurable D) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hDw : ∀ z, ∫⁻ x, ‖D x‖ₑ * ENNReal.ofReal (polyWeight (x - z)) ≤ C) (ψ : 𝓢(V, ℂ)) :
    ∃ C' : ℝ≥0∞, C' ≠ ⊤ ∧ (∀ z, ∫⁻ x, ‖D x‖ₑ * ‖ψ (x - z)‖ₑ ≤ C') ∧
      (∀ z, ‖correlation D ψ z‖ ≤ C'.toReal) ∧ Measurable (correlation D ψ) := by
  obtain ⟨c, hc, hψ⟩ := exists_norm_le_mul_polyWeight ψ
  have h1 : ∀ z, ∫⁻ x, ‖D x‖ₑ * ‖ψ (x - z)‖ₑ ≤ ENNReal.ofReal c * C := fun z ↦ by
    calc ∫⁻ x, ‖D x‖ₑ * ‖ψ (x - z)‖ₑ
        ≤ ∫⁻ x, ENNReal.ofReal c * (‖D x‖ₑ * ENNReal.ofReal (polyWeight (x - z))) := by
          refine lintegral_mono fun x ↦ ?_
          have : ‖ψ (x - z)‖ₑ ≤ ENNReal.ofReal c * ENNReal.ofReal (polyWeight (x - z)) := by
            rw [← ofReal_norm, ← ENNReal.ofReal_mul hc]
            exact ENNReal.ofReal_le_ofReal (hψ _)
          calc _ ≤ ‖D x‖ₑ * (ENNReal.ofReal c * ENNReal.ofReal (polyWeight (x - z))) := by gcongr
            _ = _ := by ring
      _ ≤ _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
          exact hDw z
  have hC' : ENNReal.ofReal c * C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC
  refine ⟨_, hC', h1, fun z ↦ ?_, ?_⟩
  · refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_mono hC' ?_)
    refine le_trans (le_of_eq (lintegral_congr fun x ↦ ?_)) (h1 z)
    rw [norm_mul, ENNReal.ofReal_mul (norm_nonneg _), Complex.norm_real, ofReal_norm, ofReal_norm]
  · have hψc := ψ.continuous.measurable
    have hm : Measurable fun p : V × V ↦ (D p.2 : ℂ) * ψ (p.2 - p.1) :=
      (Complex.measurable_ofReal.comp (hD.comp measurable_snd)).mul
        (hψc.comp (measurable_snd.sub measurable_fst))
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- The estimate at one frequency: when the Fourier transform of `k` does not vanish at `ξ₀`, the
correlation of `D` with a function whose Fourier transform is supported near `ξ₀` vanishes. -/
theorem exists_radius_correlation_eq_zero (hD : Measurable D) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hDw : ∀ z, ∫⁻ x, ‖D x‖ₑ * ENNReal.ofReal (polyWeight (x - z)) ≤ C) {k : V → ℂ}
    (hk : Integrable k) (hkm : Measurable k) (hDk : ∀ z, ∫⁻ x, ‖D x‖ₑ * ‖k (x - z)‖ₑ ≤ C)
    (hzero : ∀ z, correlation D k z = 0) (ξ₀ : V) (hξ₀ : 𝓕 k ξ₀ ≠ 0) :
    ∃ r > 0, ∀ θ : V → ℂ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      (∀ ξ, θ ξ ≠ 0 → ξ ∈ Metric.ball ξ₀ r) → ∀ z, correlation D (𝓕⁻ θ) z = 0 := by
  let η : ContDiffBump (0 : V) := ⟨1, 2, one_pos, one_lt_two⟩
  set ηc : V → ℂ := fun ξ ↦ (η ξ : ℂ) with hηc
  have hηd : ContDiff ℝ ∞ ηc := Complex.ofRealCLM.contDiff.comp η.contDiff
  have hηcs : HasCompactSupport ηc := η.hasCompactSupport.comp_left (g := fun x : ℝ ↦ (x : ℂ)) rfl
  obtain ⟨ψ₀, hψ₀, -⟩ := exists_schwartz_fourierInv hηd hηcs
  set osc : V → ℝ := fun h ↦ ∫ y, ‖ψ₀ y - ψ₀ (y - h)‖ with hosc
  have hosc0 : ∀ h, 0 ≤ osc h := fun h ↦ integral_nonneg fun _ ↦ norm_nonneg _
  have hψ₀i : Integrable ψ₀ := ψ₀.integrable
  have hoscle : ∀ h, osc h ≤ 2 * ∫ y, ‖ψ₀ y‖ := fun h ↦ by
    calc osc h ≤ ∫ y, (‖ψ₀ y‖ + ‖ψ₀ (y - h)‖) :=
          integral_mono (hψ₀i.sub (hψ₀i.comp_sub_right h)).norm
            (hψ₀i.norm.add (hψ₀i.comp_sub_right h).norm) fun y ↦ norm_sub_le _ _
      _ = _ := by
          rw [integral_add hψ₀i.norm (hψ₀i.comp_sub_right h).norm,
            integral_sub_right_eq_self (fun y ↦ ‖ψ₀ y‖) h]
          ring
  have hoscm : Measurable osc := by
    have hc : Continuous fun p : V × V ↦ ‖ψ₀ p.2 - ψ₀ (p.2 - p.1)‖ := by fun_prop
    exact (hc.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  -- choice of the scale
  have hlim : Tendsto (fun j : ℕ ↦ ∫ u, ‖k u‖ * osc (((j : ℝ) + 1)⁻¹ • u)) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ u, ‖k u‖ * 0 := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun u ↦ ‖k u‖ * (2 * ∫ y, ‖ψ₀ y‖))
      (fun j ↦ (hkm.norm.mul (hoscm.comp (measurable_const_smul _))).aestronglyMeasurable)
      (hk.norm.mul_const _) (fun j ↦ Eventually.of_forall fun u ↦ ?_)
      (Eventually.of_forall fun u ↦ ?_)
    · rw [norm_mul, norm_norm, Real.norm_of_nonneg (hosc0 _)]
      exact mul_le_mul_of_nonneg_left (hoscle _) (norm_nonneg _)
    · refine Tendsto.const_mul _ ((tendsto_integral_norm_sub_translate ψ₀).comp ?_)
      have h1 : Tendsto (fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)
      simpa using h1.smul_const u
  obtain ⟨j, hj⟩ := (hlim.eventually_lt_const (norm_pos_iff.2 hξ₀)).exists
  set lam : ℝ := ((j : ℝ) + 1)⁻¹ with hlam
  have hlam0 : 0 < lam := by positivity
  refine ⟨lam, hlam0, fun θ hθ hθc hθs ↦ ?_⟩
  obtain ⟨ψ, hψ, -⟩ := exists_schwartz_fourierInv hθ hθc
  rw [← hψ]
  obtain ⟨C', hC', hDψ, hvle, hvm⟩ := exists_norm_correlation_le hD hC hDw ψ
  set v := correlation D ψ with hv
  -- the function `Ψ`, whose Fourier transform is `1` near `ξ₀`
  set θ' : V → ℂ := fun ξ ↦ ηc (lam⁻¹ • (ξ - ξ₀)) with hθ'
  have hθ'd : ContDiff ℝ ∞ θ' := hηd.comp (contDiff_const.smul (contDiff_id.sub contDiff_const))
  have hθ'c : HasCompactSupport θ' := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall ξ₀ (2 * lam))
      fun ξ hξ ↦ ?_
    by_contra h
    rw [mem_closedBall_iff_norm, not_le] at h
    refine hξ ?_
    have : η (lam⁻¹ • (ξ - ξ₀)) = 0 := by
      refine η.zero_of_le_dist ?_
      change 2 ≤ _
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hlam0.le),
        inv_mul_eq_div, le_div_iff₀ hlam0]
      exact h.le
    simp only [hθ', hηc, this, Complex.ofReal_zero]
  obtain ⟨Ψ, hΨ, hΨF⟩ := exists_schwartz_fourierInv hθ'd hθ'c
  have hΨi : Integrable Ψ := Ψ.integrable
  have hprod : ∀ ξ, θ' ξ * θ ξ = θ ξ := fun ξ ↦ by
    by_cases h : θ ξ = 0
    · simp [h]
    · have h1 := hθs ξ h
      have h2 : η (lam⁻¹ • (ξ - ξ₀)) = 1 := by
        refine η.one_of_mem_closedBall ?_
        change _ ∈ Metric.closedBall 0 1
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hlam0.le),
          inv_mul_eq_div, div_le_one hlam0]
        exact (mem_ball_iff_norm.1 h1).le
      simp only [hθ', hηc, h2, Complex.ofReal_one, one_mul]
  have h1 : ∀ z, ∫ u, Ψ u * v (z + u) = v z := fun z ↦ by
    rw [hv, integral_mul_correlation hD ψ.continuous.measurable hΨi Ψ.continuous.measurable hC'
      hDψ z, correlation]
    congr 1
    funext x
    congr 1
    have h := integral_mul_fourierInv hΨi
      (hθ.continuous.integrable_of_hasCompactSupport hθc) (x - z)
    rw [hψ, h, hΨF]
    simp only [hprod]
  have h2 : ∀ z, ∫ u, k u * v (z + u) = 0 := fun z ↦ by
    have h3 := integral_mul_correlation hD hkm ψ.integrable ψ.continuous.measurable hC hDk z
    simp only [hzero, mul_zero, integral_zero] at h3
    rw [hv, integral_mul_correlation hD ψ.continuous.measurable hk hkm hC' hDψ z, h3]
    congr 1
    funext x
    congr 1
    rw [← integral_sub_left_eq_self _ volume (x - z)]
    simp only [sub_sub_cancel]
    exact integral_congr_ae (Eventually.of_forall fun u ↦ mul_comm _ _)
  -- the estimate
  have hvi : ∀ (z : V) {g : V → ℂ}, Integrable g → Integrable fun u ↦ g u * v (z + u) :=
    fun z g hg ↦ hg.mul_bdd (c := C'.toReal)
      (hvm.comp (measurable_const_add z)).aestronglyMeasurable
      (Eventually.of_forall fun u ↦ hvle _)
  have hest : ∀ M : ℝ, (∀ z, ‖v z‖ ≤ M) → ∀ z,
      ‖𝓕 k ξ₀‖ * ‖v z‖ ≤ (∫ u, ‖k u‖ * osc (lam • u)) * M := fun M hM z ↦ by
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z)
    have hΨosc : ∀ u, ∫ y, ‖Complex.exp ((-2 * π * ⟪u, ξ₀⟫ : ℝ) * Complex.I) * Ψ y - Ψ (y - u)‖ =
        osc (lam • u) := fun u ↦ by
      have hsc : ∀ y, Ψ y = (lam ^ finrank ℝ V : ℝ) *
          (Complex.exp ((2 * π * ⟪ξ₀, y⟫ : ℝ) * Complex.I) * ψ₀ (lam • y)) := fun y ↦ by
        rw [hΨ, hψ₀]; exact fourierInv_scaled ηc ξ₀ hlam0 y
      have h4 : ∀ y, ‖Complex.exp ((-2 * π * ⟪u, ξ₀⟫ : ℝ) * Complex.I) * Ψ y - Ψ (y - u)‖ =
          lam ^ finrank ℝ V * ‖ψ₀ (lam • y) - ψ₀ (lam • y - lam • u)‖ := fun y ↦ by
        rw [hsc, hsc]
        have h5 : Complex.exp ((2 * π * ⟪ξ₀, y - u⟫ : ℝ) * Complex.I) =
            Complex.exp ((-2 * π * ⟪u, ξ₀⟫ : ℝ) * Complex.I) *
              Complex.exp ((2 * π * ⟪ξ₀, y⟫ : ℝ) * Complex.I) := by
          rw [← Complex.exp_add]
          congr 1
          rw [inner_sub_right, real_inner_comm ξ₀ u]
          push_cast
          ring
        have h6 : Complex.exp ((-2 * π * ⟪u, ξ₀⟫ : ℝ) * Complex.I) *
            ((lam ^ finrank ℝ V : ℝ) * (Complex.exp ((2 * π * ⟪ξ₀, y⟫ : ℝ) * Complex.I) *
              ψ₀ (lam • y))) - (lam ^ finrank ℝ V : ℝ) *
              (Complex.exp ((2 * π * ⟪ξ₀, y - u⟫ : ℝ) * Complex.I) * ψ₀ (lam • (y - u))) =
            (lam ^ finrank ℝ V : ℝ) * (Complex.exp ((-2 * π * ⟪u, ξ₀⟫ : ℝ) * Complex.I) *
              (Complex.exp ((2 * π * ⟪ξ₀, y⟫ : ℝ) * Complex.I) *
                (ψ₀ (lam • y) - ψ₀ (lam • y - lam • u)))) := by
          rw [h5, smul_sub]; ring
        rw [h6, norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
          Complex.norm_exp_ofReal_mul_I, one_mul, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      simp_rw [h4]
      rw [integral_const_mul, Measure.integral_comp_smul volume
        (fun y ↦ ‖ψ₀ y - ψ₀ (y - lam • u)‖) lam, abs_of_pos (by positivity), smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    have hbr : ∀ u, ‖Complex.exp ((-2 * π * ⟪u, ξ₀⟫ : ℝ) * Complex.I) * v z - v (z + u)‖ ≤
        osc (lam • u) * M := fun u ↦ by
      have hi1 : Integrable fun y ↦ Complex.exp ((-2 * π * ⟪u, ξ₀⟫ : ℝ) * Complex.I) * Ψ y :=
        hΨi.const_mul _
      have hi2 : Integrable fun y ↦ Ψ (y - u) := hΨi.comp_sub_right u
      have h4 : v (z + u) = ∫ y, Ψ (y - u) * v (z + y) := by
        rw [← h1 (z + u), ← integral_sub_right_eq_self _ u]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        simp only
        congr 2
        abel
      have h5 : Complex.exp ((-2 * π * ⟪u, ξ₀⟫ : ℝ) * Complex.I) * v z =
          ∫ y, Complex.exp ((-2 * π * ⟪u, ξ₀⟫ : ℝ) * Complex.I) * Ψ y * v (z + y) := by
        conv_lhs => rw [← h1 z, ← integral_const_mul]
        simp only [mul_assoc]
      rw [h4, h5, ← integral_sub (hvi z hi1) (hvi z hi2), ← hΨosc, ← integral_mul_const]
      refine norm_integral_le_of_norm_le ((hi1.sub hi2).norm.mul_const M)
        (Eventually.of_forall fun y ↦ ?_)
      rw [← sub_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
    have hexp : Integrable fun u ↦ Complex.exp ((-2 * π * ⟪u, ξ₀⟫ : ℝ) * Complex.I) * k u :=
      hk.bdd_mul (c := 1) (by fun_prop : Continuous fun u : V ↦
        Complex.exp ((-2 * π * ⟪u, ξ₀⟫ : ℝ) * Complex.I)).aestronglyMeasurable
        (Eventually.of_forall fun u ↦ by rw [Complex.norm_exp_ofReal_mul_I])
    have h6 : 𝓕 k ξ₀ * v z =
        ∫ u, k u * (Complex.exp ((-2 * π * ⟪u, ξ₀⟫ : ℝ) * Complex.I) * v z - v (z + u)) := by
      have h7 : (fun u ↦ k u * (Complex.exp ((-2 * π * ⟪u, ξ₀⟫ : ℝ) * Complex.I) * v z -
          v (z + u))) = fun u ↦ Complex.exp ((-2 * π * ⟪u, ξ₀⟫ : ℝ) * Complex.I) * k u * v z -
            k u * v (z + u) := by funext u; ring
      rw [h7, integral_sub (hexp.mul_const _) (hvi z hk), h2, sub_zero, integral_mul_const,
        fourier_eq']
      rfl
    rw [← norm_mul, h6, ← integral_mul_const]
    refine norm_integral_le_of_norm_le ?_ (Eventually.of_forall fun u ↦ ?_)
    · refine Integrable.mul_const ?_ M
      exact hk.norm.mul_bdd (c := 2 * ∫ y, ‖ψ₀ y‖)
        (hoscm.comp (measurable_const_smul _)).aestronglyMeasurable
        (Eventually.of_forall fun u ↦ by rw [Real.norm_of_nonneg (hosc0 _)]; exact hoscle _)
    · rw [norm_mul, mul_assoc ‖k u‖]
      exact mul_le_mul_of_nonneg_left (hbr u) (norm_nonneg _)
  -- the supremum of `‖v‖` is `0`
  have hbdd : BddAbove (Set.range fun z ↦ ‖v z‖) := ⟨C'.toReal, Set.forall_mem_range.2 hvle⟩
  set M := ⨆ z, ‖v z‖ with hM
  have hM1 : ∀ z, ‖v z‖ ≤ M := fun z ↦ le_ciSup hbdd z
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM1 0)
  have hF : 0 < ‖𝓕 k ξ₀‖ := norm_pos_iff.2 hξ₀
  have hM2 : ‖𝓕 k ξ₀‖ * M ≤ (∫ u, ‖k u‖ * osc (lam • u)) * M := by
    rw [mul_comm, ← le_div_iff₀ hF]
    exact ciSup_le fun z ↦ by rw [le_div_iff₀ hF, mul_comm]; exact hest M hM1 z
  have hM3 : M = 0 := by
    by_contra h
    have hMp : 0 < M := lt_of_le_of_ne hM0 (Ne.symm h)
    exact absurd (le_of_mul_le_mul_right hM2 hMp) (not_le.2 hj)
  exact fun z ↦ norm_le_zero_iff.1 ((hM1 z).trans hM3.le)

/-- The correlation of `D` with every function whose Fourier transform is smooth with compact
support vanishes. -/
theorem correlation_fourierInv_eq_zero (hD : Measurable D) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hDw : ∀ z, ∫⁻ x, ‖D x‖ₑ * ENNReal.ofReal (polyWeight (x - z)) ≤ C) {k : V → ℂ}
    (hk : Integrable k) (hkm : Measurable k) (hDk : ∀ z, ∫⁻ x, ‖D x‖ₑ * ‖k (x - z)‖ₑ ≤ C)
    (hzero : ∀ z, correlation D k z = 0) (hF : ∀ ξ, 𝓕 k ξ ≠ 0) {θ : V → ℂ}
    (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ) (z : V) :
    correlation D (𝓕⁻ θ) z = 0 := by
  choose r hr0 hr using fun ξ₀ ↦
    exists_radius_correlation_eq_zero hD hC hDw hk hkm hDk hzero ξ₀ (hF ξ₀)
  obtain ⟨t, ht⟩ := hθc.elim_finite_subcover (fun ξ₀ ↦ Metric.ball ξ₀ (r ξ₀))
    (fun ξ₀ ↦ Metric.isOpen_ball) fun ξ _ ↦ Set.mem_iUnion.2 ⟨ξ, Metric.mem_ball_self (hr0 ξ)⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, V) (isClosed_tsupport θ)
    (fun i : t ↦ Metric.ball (i : V) (r i)) (fun i ↦ Metric.isOpen_ball) fun ξ hξ ↦ by
      obtain ⟨i, hi, hi'⟩ := Set.mem_iUnion₂.1 (ht hξ)
      exact Set.mem_iUnion.2 ⟨⟨i, hi⟩, hi'⟩
  have hfd : ∀ i, ContDiff ℝ ∞ fun ξ ↦ (f i ξ : ℂ) * θ ξ := fun i ↦
    (Complex.ofRealCLM.contDiff.comp (f i).contMDiff.contDiff).mul hθ
  have hfc : ∀ i, HasCompactSupport fun ξ ↦ (f i ξ : ℂ) * θ ξ := fun i ↦ hθc.mul_left
  have hsum : θ = fun ξ ↦ ∑ i, (f i ξ : ℂ) * θ ξ := by
    funext ξ
    rw [← Finset.sum_mul]
    by_cases h : ξ ∈ tsupport θ
    · have h1 := f.sum_eq_one h
      rw [finsum_eq_sum_of_fintype] at h1
      rw [← Complex.ofReal_sum, h1, Complex.ofReal_one, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport h, mul_zero]
  choose ψ hψ _ using fun i ↦ exists_schwartz_fourierInv (hfd i) (hfc i)
  have hinv : 𝓕⁻ θ = fun x ↦ ∑ i, ψ i x := by
    funext x
    simp only [hψ, fourierInv_eq']
    rw [← integral_finsetSum _ fun i _ ↦ ?_]
    · refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      simp only
      rw [← Finset.smul_sum]
      congr 1
      exact congrFun hsum ξ
    · have h1 : Integrable fun ξ ↦ (f i ξ : ℂ) * θ ξ :=
        (hfd i).continuous.integrable_of_hasCompactSupport (hfc i)
      exact h1.bdd_mul (c := 1) (by fun_prop : Continuous fun ξ : V ↦
        Complex.exp ((2 * π * ⟪ξ, x⟫ : ℝ) * Complex.I)).aestronglyMeasurable
        (Eventually.of_forall fun u ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  rw [hinv, correlation]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ ↦ ?_]
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    change correlation D (ψ i) z = 0
    rw [hψ]
    refine hr i _ (hfd i) (hfc i) (fun ξ hξ ↦ hf i (subset_tsupport _ ?_)) z
    intro h
    exact hξ (by rw [h, Complex.ofReal_zero, zero_mul])
  · obtain ⟨C', hC', hb, -, -⟩ := exists_norm_correlation_le hD hC hDw (ψ i)
    have hm : Measurable fun x ↦ (D x : ℂ) * ψ i (x - z) :=
      (Complex.measurable_ofReal.comp hD).mul
        ((ψ i).continuous.measurable.comp (measurable_id.sub_const z))
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun x ↦ ?_)) ((hb z).trans_lt hC'.lt_top)
    rw [eNorm_mul, ← ofReal_norm (D x : ℂ), Complex.norm_real, ofReal_norm]

/-- **A Tauberian theorem.** Let `D` have a bounded correlation with the weight
`(1 + ‖x‖)^{-(d+1)}`, and let `k` be integrable with a Fourier transform without zeros and
`∫ |D(x)| |k(x - z)| dx` bounded. If `∫ D(x) k(x - z) dx = 0` for every `z`, then `D = 0` almost
everywhere. -/
theorem ae_eq_zero_of_correlation_eq_zero (hD : Measurable D) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hDw : ∀ z, ∫⁻ x, ‖D x‖ₑ * ENNReal.ofReal (polyWeight (x - z)) ≤ C) {k : V → ℂ}
    (hk : Integrable k) (hkm : Measurable k) (hDk : ∀ z, ∫⁻ x, ‖D x‖ₑ * ‖k (x - z)‖ₑ ≤ C)
    (hzero : ∀ z, correlation D k z = 0) (hF : ∀ ξ, 𝓕 k ξ ≠ 0) : ∀ᵐ x, D x = 0 := by
  -- `D w` is integrable, so `D` is locally integrable
  have hDwi : Integrable fun x ↦ |D x| * polyWeight x := by
    refine ⟨((continuous_abs.measurable.comp hD).mul
      continuous_polyWeight.measurable).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun x ↦ ?_)) ((hDw 0).trans_lt hC.lt_top)
    rw [sub_zero, eNorm_mul, eNorm_abs, ← ofReal_norm (polyWeight x),
      Real.norm_of_nonneg (polyWeight_pos x).le]
  have hloc : LocallyIntegrable D := by
    rw [locallyIntegrable_iff]
    intro K hK
    obtain ⟨m, hm0, hm⟩ : ∃ m > 0, ∀ x ∈ K, m ≤ polyWeight x := by
      rcases K.eq_empty_or_nonempty with rfl | hne
      · exact ⟨1, one_pos, by simp⟩
      · obtain ⟨x₀, -, h⟩ := hK.exists_isMinOn hne (continuous_polyWeight (E := V)).continuousOn
        exact ⟨polyWeight x₀, polyWeight_pos _, fun x hx ↦ h hx⟩
    refine Integrable.mono' ((hDwi.const_mul m⁻¹).integrableOn (s := K)) hD.aestronglyMeasurable ?_
    refine (ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall fun x hx ↦ ?_)
    rw [Real.norm_eq_abs, inv_mul_eq_div, le_div_iff₀ hm0]
    exact mul_le_mul_of_nonneg_left (hm x hx) (abs_nonneg _)
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun g hg hgc ↦ ?_
  set gc : V → ℂ := fun x ↦ (g x : ℂ) with hgcdef
  have hgd : ContDiff ℝ ∞ gc := Complex.ofRealCLM.contDiff.comp hg
  have hgcs : HasCompactSupport gc := hgc.comp_left (g := fun x : ℝ ↦ (x : ℂ)) rfl
  set G : 𝓢(V, ℂ) := hgcs.toSchwartzMap hgd with hG
  have hGg : (G : V → ℂ) = gc := rfl
  obtain ⟨c, hc, hGc⟩ := exists_norm_le_mul_polyWeight G
  -- the cut-off on the Fourier side
  let η : ContDiffBump (0 : V) := ⟨1, 2, one_pos, one_lt_two⟩
  set ηc : V → ℂ := fun ξ ↦ (η ξ : ℂ) with hηc
  have hηd : ContDiff ℝ ∞ ηc := Complex.ofRealCLM.contDiff.comp η.contDiff
  have hηcs : HasCompactSupport ηc := η.hasCompactSupport.comp_left (g := fun x : ℝ ↦ (x : ℂ)) rfl
  obtain ⟨ψ₀, hψ₀, hψ₀F⟩ := exists_schwartz_fourierInv hηd hηcs
  have hψ₀1 : ∫ u, ψ₀ u = 1 := by
    have h1 := congrFun hψ₀F 0
    rw [fourier_eq'] at h1
    simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      one_smul] at h1
    rw [h1, hηc]
    have h2 : η (0 : V) = 1 := η.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
    simp only [h2, Complex.ofReal_one]
  -- the approximations `g_j (x) = ∫ ψ₀(u) g(x - u / (j + 1)) du`
  have happrox : ∀ j : ℕ, ∫ x, (D x : ℂ) * ∫ u, ψ₀ u * gc (x - ((j : ℝ) + 1)⁻¹ • u) = 0 := by
    intro j
    set lam : ℝ := (j : ℝ) + 1 with hlam
    have hlam0 : 0 < lam := by positivity
    set θ' : V → ℂ := fun ξ ↦ ηc (lam⁻¹ • (ξ - 0)) with hθ'
    have hθ'd : ContDiff ℝ ∞ θ' := hηd.comp (contDiff_const.smul (contDiff_id.sub contDiff_const))
    have hθ'c : HasCompactSupport θ' := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : V) (2 * lam))
        fun ξ hξ ↦ ?_
      by_contra h
      rw [mem_closedBall_iff_norm, not_le] at h
      refine hξ ?_
      have : η (lam⁻¹ • (ξ - 0)) = 0 := by
        refine η.zero_of_le_dist ?_
        change 2 ≤ _
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hlam0.le),
          inv_mul_eq_div, le_div_iff₀ hlam0]
        exact h.le
      simp only [hθ', hηc, this, Complex.ofReal_zero]
    obtain ⟨Ψ, hΨ, hΨF⟩ := exists_schwartz_fourierInv hθ'd hθ'c
    have h1 := correlation_fourierInv_eq_zero hD hC hDw hk hkm hDk hzero hF
      (θ := fun ξ ↦ θ' ξ * 𝓕 G ξ) (hθ'd.mul (𝓕 G).smooth') hθ'c.mul_right 0
    rw [correlation] at h1
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)) h1
    simp only [sub_zero]
    congr 1
    have h2 := integral_mul_fourierInv Ψ.integrable (𝓕 G).integrable x
    have h3 : 𝓕⁻ ((𝓕 G : 𝓢(V, ℂ)) : V → ℂ) = gc := by
      rw [← SchwartzMap.fourierInv_coe, fourierInv_fourier_eq, hGg]
    rw [h3, hΨF] at h2
    rw [← h2]
    have h4 : ∀ v, Ψ v = (lam ^ finrank ℝ V : ℝ) * ψ₀ (lam • v) := fun v ↦ by
      rw [hΨ, hψ₀]
      have := fourierInv_scaled ηc 0 hlam0 v
      rw [this]
      simp
    have h5 := Measure.integral_comp_smul (volume : Measure V)
      (fun u ↦ ψ₀ u * gc (x - lam⁻¹ • u)) lam
    have h6 : ∀ v : V, lam⁻¹ • lam • v = v := fun v ↦ by
      rw [smul_smul, inv_mul_cancel₀ hlam0.ne', one_smul]
    simp only [h6] at h5
    simp only [h4, mul_assoc]
    rw [integral_const_mul, h5, abs_of_pos (by positivity), Complex.real_smul, ← mul_assoc,
      ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one, one_mul]
  -- passage to the limit
  have hgcle : ∀ x, ‖gc x‖ ≤ c * polyWeight x := hGc
  obtain ⟨c₂, hc₂, hψc⟩ : ∃ c₂ : ℝ, 0 ≤ c₂ ∧ ∀ (j : ℕ) (x : V),
      ‖∫ u, ψ₀ u * gc (x - ((j : ℝ) + 1)⁻¹ • u)‖ ≤ c₂ * polyWeight x := by
    set d := (finrank ℝ V : ℝ) + 1 with hd
    have hpi : Integrable fun u ↦ ‖ψ₀ u‖ * (1 + ‖u‖) ^ d := by
      have h1 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
        (m := (2 * (finrank ℝ V + 1), 0)) (k := 2 * (finrank ℝ V + 1)) (n := 0) le_rfl le_rfl ψ₀
      simp only [norm_iteratedFDeriv_zero] at h1
      set A := 2 ^ (2 * (finrank ℝ V + 1)) * (Finset.Iic (2 * (finrank ℝ V + 1), 0)).sup
        (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) ψ₀ with hA
      refine (integrable_polyWeight.const_mul A).mono' ?_ (Eventually.of_forall fun u ↦ ?_)
      · exact (ψ₀.continuous.norm.mul (Continuous.rpow_const (by fun_prop)
          fun x ↦ Or.inl (by positivity : (1 : ℝ) + ‖x‖ ≠ 0))).aestronglyMeasurable
      · have hu : 0 < 1 + ‖u‖ := by positivity
        rw [Real.norm_of_nonneg (by positivity), polyWeight, rpow_neg hu.le, ← div_eq_mul_inv,
          le_div_iff₀ (rpow_pos_of_pos hu _), mul_assoc, ← rpow_add hu, mul_comm]
        refine le_trans (le_of_eq ?_) (h1 u)
        congr 1
        rw [← rpow_natCast]
        congr 1
        push_cast [hd]
        ring
    refine ⟨c * ∫ u, ‖ψ₀ u‖ * (1 + ‖u‖) ^ d, mul_nonneg hc (integral_nonneg fun _ ↦ by positivity),
      fun j x ↦ ?_⟩
    have h2 : c * (∫ u, ‖ψ₀ u‖ * (1 + ‖u‖) ^ d) * polyWeight x =
        ∫ u, c * (‖ψ₀ u‖ * (1 + ‖u‖) ^ d) * polyWeight x := by
      rw [integral_mul_const, integral_const_mul]
    rw [h2]
    refine norm_integral_le_of_norm_le ((hpi.const_mul c).mul_const _)
      (Eventually.of_forall fun u ↦ ?_)
    rw [norm_mul]
    have h3 : polyWeight (x - ((j : ℝ) + 1)⁻¹ • u) ≤ (1 + ‖u‖) ^ d * polyWeight x := by
      have h4 := polyWeight_le (x - ((j : ℝ) + 1)⁻¹ • u) (-(((j : ℝ) + 1)⁻¹ • u))
      rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at h4
      refine h4.trans ?_
      have h5 : ‖((j : ℝ) + 1)⁻¹ • u‖ ≤ ‖u‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by
          have : (0 : ℝ) ≤ j := j.cast_nonneg
          linarith))
      have := (polyWeight_pos x).le
      gcongr
    calc ‖ψ₀ u‖ * ‖gc (x - ((j : ℝ) + 1)⁻¹ • u)‖
        ≤ ‖ψ₀ u‖ * (c * ((1 + ‖u‖) ^ d * polyWeight x)) := by
          gcongr
          exact (hgcle _).trans (mul_le_mul_of_nonneg_left h3 hc)
      _ = _ := by ring
  have hlim : Tendsto (fun j : ℕ ↦ ∫ x, (D x : ℂ) * ∫ u, ψ₀ u * gc (x - ((j : ℝ) + 1)⁻¹ • u))
      atTop (𝓝 (∫ x, (D x : ℂ) * gc x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ c₂ * (|D x| * polyWeight x))
      (fun j ↦ ?_) (hDwi.const_mul _) (fun j ↦ Eventually.of_forall fun x ↦ ?_)
      (Eventually.of_forall fun x ↦ Tendsto.const_mul _ ?_)
    · have hc : Continuous fun p : V × V ↦ ψ₀ p.2 * gc (p.1 - ((j : ℝ) + 1)⁻¹ • p.2) := by
        have := hgd.continuous
        fun_prop
      exact ((Complex.measurable_ofReal.comp hD).mul
        (hc.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ |D x| * (c₂ * polyWeight x) := by gcongr; exact hψc j x
        _ = _ := by ring
    · have h1 : gc x = ∫ u, ψ₀ u * gc x := by rw [integral_mul_const, hψ₀1, one_mul]
      rw [h1]
      obtain ⟨B, hB⟩ := hgcs.exists_bound_of_continuous hgd.continuous
      refine tendsto_integral_of_dominated_convergence (fun u ↦ ‖ψ₀ u‖ * B)
        (fun j ↦ ?_) (ψ₀.integrable.norm.mul_const _) (fun j ↦ Eventually.of_forall fun u ↦ ?_)
        (Eventually.of_forall fun u ↦ Tendsto.const_mul _ ?_)
      · have := hgd.continuous
        exact (by fun_prop : Continuous fun u ↦
          ψ₀ u * gc (x - ((j : ℝ) + 1)⁻¹ • u)).aestronglyMeasurable
      · rw [norm_mul]; gcongr; exact hB _
      · have h2 : Tendsto (fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)
        have h3 : Tendsto (fun j : ℕ ↦ x - ((j : ℝ) + 1)⁻¹ • u) atTop (𝓝 x) := by
          simpa using tendsto_const_nhds.sub (h2.smul_const u)
        exact (hgd.continuous.tendsto x).comp h3
  simp only [happrox] at hlim
  have h0 := tendsto_nhds_unique hlim tendsto_const_nhds
  have h7 : ∫ x, (D x : ℂ) * gc x = ((∫ x, g x • D x : ℝ) : ℂ) := by
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)) integral_complex_ofReal
    simp only [smul_eq_mul, hgcdef]
    push_cast
    ring
  rw [h7] at h0
  exact_mod_cast h0

end Correlation

end InformationTheory
