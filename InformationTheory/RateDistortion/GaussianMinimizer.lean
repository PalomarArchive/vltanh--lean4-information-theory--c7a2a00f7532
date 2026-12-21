module

public import InformationTheory.RateDistortion.Variational
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! # The system of least rate for white Gaussian noise and the square distance

For the source of white Gaussian noise of power `Q` and the distance `∑ᵢ (xᵢ - yᵢ)²`, the Lagrangian
of multiplier `1 / 2N`, `0 < N < Q`, is minimized by the system whose output `y` is white Gaussian
noise of power `Q - N`, with `x = y + z` for a white Gaussian noise `z` of power `N` independent of
`y`. The source, the distance and this system satisfy the hypotheses of
`posterior_density_eq_const_of_isMinOn`.

## Main statements

* `InformationTheory.exists_isMinOn_whiteNoise`
* `InformationTheory.exists_exp_neg_sum_sq_le`, `InformationTheory.fourier_exp_neg_sum_sq_ne_zero`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real

open scoped ENNReal

namespace InformationTheory

variable {n : ℕ}

/-- `e^{-s ∑ᵢ zᵢ²}` is bounded by a multiple of `(1 + ‖z‖)^{-(n+1)}`. -/
theorem exists_exp_neg_sum_sq_le {s : ℝ} (hs : 0 < s) :
    ∃ K, ∀ z : Fin n → ℝ, exp (-s * ∑ i, z i ^ 2) ≤ K * (1 + ‖z‖) ^ (-((n : ℝ) + 1)) := by
  refine ⟨(n + 1).factorial * exp (s + 1 / (2 * s)), fun z ↦ ?_⟩
  set t := 1 + ‖z‖ with ht
  have ht0 : 0 < t := by positivity
  have h1 : ‖z‖ ^ 2 ≤ ∑ i, z i ^ 2 := by
    have h2 : ‖z‖ ≤ √(∑ i, z i ^ 2) := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i ↦ ?_
      rw [Real.norm_eq_abs]
      exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun i ↦ z i ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
    calc ‖z‖ ^ 2 ≤ √(∑ i, z i ^ 2) ^ 2 := by gcongr
      _ = _ := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h2 : t ^ (n + 1) ≤ (n + 1).factorial * exp t := by
    have := Real.pow_div_factorial_le_exp t ht0.le (n + 1)
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  have h3 : -s * ∑ i, z i ^ 2 + t ≤ s + 1 / (2 * s) := by
    have h4 : t ^ 2 / 2 - 1 ≤ ‖z‖ ^ 2 := by rw [ht]; nlinarith [sq_nonneg (‖z‖ - 1)]
    have h5 : s * (t ^ 2 / 2 - 1) ≤ s * ∑ i, z i ^ 2 := by gcongr; linarith
    have h6 : t ≤ s * t ^ 2 / 2 + 1 / (2 * s) := by
      have h7 : 0 ≤ (s * t - 1) ^ 2 / (2 * s) := by positivity
      have h8 : (s * t - 1) ^ 2 / (2 * s) = s * t ^ 2 / 2 - t + 1 / (2 * s) := by field_simp; ring
      linarith
    linarith
  rw [rpow_neg ht0.le, ← div_eq_mul_inv, le_div_iff₀ (rpow_pos_of_pos ht0 _)]
  have h4 : t ^ ((n : ℝ) + 1) = t ^ (n + 1) := by rw [← rpow_natCast]; push_cast; rfl
  rw [h4]
  calc exp (-s * ∑ i, z i ^ 2) * t ^ (n + 1)
      ≤ exp (-s * ∑ i, z i ^ 2) * ((n + 1).factorial * exp t) := by gcongr
    _ = (n + 1).factorial * exp (-s * ∑ i, z i ^ 2 + t) := by
        rw [exp_add (-s * ∑ i, z i ^ 2) t, mul_left_comm]
    _ ≤ _ := by gcongr

/-- The Fourier transform of `e^{-s ∑ᵢ zᵢ²}` has no zeros. -/
theorem fourier_exp_neg_sum_sq_ne_zero {s : ℝ} (hs : 0 < s) (ξ : Fin n → ℝ) :
    ∫ z : Fin n → ℝ, (exp (-s * ∑ i, z i ^ 2) : ℂ) *
      Complex.exp (-(2 * π * Complex.I * ∑ i, (ξ i : ℂ) * z i)) ≠ 0 := by
  have h := GaussianFourier.integral_cexp_neg_mul_sum_add (b := (s : ℂ)) (by simpa using hs)
    fun i ↦ -(2 * π * Complex.I) * (ξ i : ℂ)
  have h1 : ∀ z : Fin n → ℝ, (exp (-s * ∑ i, z i ^ 2) : ℂ) *
      Complex.exp (-(2 * π * Complex.I * ∑ i, (ξ i : ℂ) * z i)) =
        Complex.exp (-(s : ℂ) * ∑ i, (z i : ℂ) ^ 2 +
          ∑ i, -(2 * π * Complex.I) * (ξ i : ℂ) * z i) := fun z ↦ by
    push_cast
    rw [← Complex.exp_add]
    congr 1
    rw [Finset.mul_sum (a := 2 * (π : ℂ) * Complex.I), ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [h1]
  rw [h]
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
  left
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  exact div_ne_zero hpi hs'

/-- **The system of least rate for white Gaussian noise.** For white Gaussian noise of power `Q`,
the square distance and the multiplier `1 / 2N`, `0 < N < Q`, there is a system that minimizes the
Lagrangian with a finite value, and its output law is white Gaussian noise of power `Q - N`. -/
theorem exists_isMinOn_whiteNoise {Q N : ℝ} (hN : 0 < N) (hNQ : N < Q) :
    ∃ κ : Kernel (Fin n → ℝ) (Fin n → ℝ), IsMarkovKernel κ ∧
      (∀ κ' : Kernel (Fin n → ℝ) (Fin n → ℝ), IsMarkovKernel κ' →
        rateLagrangian (whiteNoise n Q) (fun x y ↦ ∑ i, (x - y) i ^ 2) (2 * N)⁻¹ κ ≤
          rateLagrangian (whiteNoise n Q) (fun x y ↦ ∑ i, (x - y) i ^ 2) (2 * N)⁻¹ κ') ∧
      rateLagrangian (whiteNoise n Q) (fun x y ↦ ∑ i, (x - y) i ^ 2) (2 * N)⁻¹ κ ≠ ⊤ ∧
      κ ∘ₘ whiteNoise n Q = whiteNoise n (Q - N) := by
  have hQ : 0 < Q := hN.trans hNQ
  have hQN : 0 < Q - N := sub_pos.2 hNQ
  have hs : 0 < (2 * N)⁻¹ := by positivity
  set ρ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun x y ↦ ∑ i, (x - y) i ^ 2 with hρdef
  have hρ : Measurable (Function.uncurry ρ) := by
    have : Continuous fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ ∑ i, (z.1 - z.2) i ^ 2 := by
      simp only [Pi.sub_apply]; fun_prop
    exact this.measurable
  have hρ₀ : ∀ x y, 0 ≤ ρ x y := fun x y ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  set q := whiteNoise n (Q - N) with hq
  -- the kernel is a multiple of the density of white noise of power `N`
  set c := exp (n / 2 * log (2 * π * N)) with hc
  have hc0 : 0 < c := exp_pos _
  have hk : ∀ x y, exp (-(2 * N)⁻¹ * ρ x y) = c * whiteNoiseDensity N (x - y) := fun x y ↦ by
    rw [← exp_log (whiteNoiseDensity_pos hN (x - y)), log_whiteNoiseDensity hN, hc, ← exp_add]
    congr 1
    simp only [hρdef]
    ring
  have hφm := fun N : ℝ ↦ measurable_whiteNoiseDensity (n := n) N
  have hZ : ∀ x, gibbsNorm ρ (2 * N)⁻¹ q x = c * whiteNoiseDensity Q x := fun x ↦ by
    rw [gibbsNorm, hq, whiteNoise_eq_withDensity_whiteNoiseDensity hQN,
      integral_withDensity_ofReal (hφm _).aemeasurable fun y ↦ (whiteNoiseDensity_pos hQN y).le]
    simp only [hk]
    have h1 : ∀ y, whiteNoiseDensity (Q - N) y * (c * whiteNoiseDensity N (x - y)) =
        c * (whiteNoiseDensity (Q - N) y * whiteNoiseDensity N (x - y)) := fun y ↦ by ring
    simp only [h1]
    rw [integral_const_mul]
    congr 1
    have h2 := congrFun (convDensity_whiteNoiseDensity (n := n) hQN hN) x
    rwa [sub_add_cancel] at h2
  set B : (Fin n → ℝ) → ℝ := fun x ↦ (c * whiteNoiseDensity Q x)⁻¹ with hB
  have hB0 : ∀ x, 0 < B x := fun x ↦ inv_pos.2 (mul_pos hc0 (whiteNoiseDensity_pos hQ x))
  have hBm : Measurable B := ((hφm Q).const_mul c).inv
  have hdual : ∀ y,
      ∫⁻ x, ENNReal.ofReal (B x * exp (-(2 * N)⁻¹ * ρ x y)) ∂(whiteNoise n Q) = 1 := by
    intro y
    have hm : Measurable fun x ↦ ENNReal.ofReal (B x * exp (-(2 * N)⁻¹ * ρ x y)) :=
      (hBm.mul ((measurable_exp_neg_mul hρ).comp measurable_prodMk_right)).ennreal_ofReal
    rw [whiteNoise_eq_withDensity_whiteNoiseDensity hQ,
      lintegral_withDensity_eq_lintegral_mul _ (hφm Q).ennreal_ofReal hm]
    have h1 : ∀ x, ENNReal.ofReal (whiteNoiseDensity Q x) *
        ENNReal.ofReal (B x * exp (-(2 * N)⁻¹ * ρ x y)) =
          ENNReal.ofReal (whiteNoiseDensity N (x - y)) := fun x ↦ by
      have h2 := whiteNoiseDensity_pos hQ x
      rw [← ENNReal.ofReal_mul h2.le, hk, hB]
      congr 1
      field_simp
    simp only [Pi.mul_apply, h1]
    rw [lintegral_sub_right_eq_self (fun x ↦ ENNReal.ofReal (whiteNoiseDensity N x)) y,
      (isProbDensity_whiteNoiseDensity hN).lintegral_ofReal]
  have hκ := isMarkovKernel_gibbsSystem hρ hρ₀ hs q
  refine ⟨gibbsSystem ρ (2 * N)⁻¹ q, hκ, fun κ' hκ' ↦ ?_, ?_, ?_⟩
  · refine rateLagrangian_gibbsSystem_le_of_dual hρ hρ₀ hs q hBm hB0
      (Filter.Eventually.of_forall fun x ↦ ?_) (fun y ↦ (hdual y).le) κ'
    rw [hZ, hB]
    exact inv_mul_cancel₀ (mul_pos hc0 (whiteNoiseDensity_pos hQ x)).ne'
  · refine ne_top_of_le_ne_top ?_ (rateLagrangian_gibbsSystem_le hρ hρ₀ hs q)
    have h1 : ∀ x, -log (gibbsNorm ρ (2 * N)⁻¹ q x) =
        n / 2 * log (2 * π * Q) - n / 2 * log (2 * π * N) + (2 * Q)⁻¹ * ∑ i, x i ^ 2 := fun x ↦ by
      rw [hZ, log_mul hc0.ne' (whiteNoiseDensity_pos hQ x).ne', hc, log_exp,
        log_whiteNoiseDensity hQ]
      ring
    simp only [gibbsValue, h1]
    have h2 : Integrable (fun x : Fin n → ℝ ↦ ∑ i, x i ^ 2) (whiteNoise n Q) :=
      integrable_finsetSum _ fun i _ ↦ (moments_whiteNoise_of_nonneg hQ.le i).2.1
    exact ((integrable_const _).add (h2.const_mul _)).lintegral_lt_top.ne
  · rw [← Measure.snd_compProd, compProd_gibbsSystem hρ hρ₀ hs]
    have hd : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦
        gibbsDensity ρ (2 * N)⁻¹ q z.1 z.2 := measurable_gibbsDensity hρ q
    ext A hA
    rw [Measure.snd_apply hA, ← Set.univ_prod,
      withDensity_apply _ (MeasurableSet.univ.prod hA), ← Measure.prod_restrict,
      Measure.restrict_univ, lintegral_prod_symm _ hd.aemeasurable]
    have h1 : ∀ y, ∫⁻ x, gibbsDensity ρ (2 * N)⁻¹ q x y ∂(whiteNoise n Q) = 1 := fun y ↦ by
      simp only [gibbsDensity, hZ]
      exact hdual y
    simp only [h1]
    rw [setLIntegral_const, one_mul]

/-- White Gaussian noise of positive power charges every nonempty open set. -/
theorem whiteNoise_pos_of_isOpen {Q : ℝ} (hQ : 0 < Q) {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (hne : U.Nonempty) : 0 < whiteNoise n Q U := by
  have hv : Q.toNNReal ≠ 0 := by simpa using hQ
  have h1 : (gaussianReal 0 Q.toNNReal).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 hv).isOpenPosMeasure
  have h2 : (whiteNoise n Q).IsOpenPosMeasure := by unfold whiteNoise; infer_instance
  exact hU.measure_pos _ hne

end InformationTheory
