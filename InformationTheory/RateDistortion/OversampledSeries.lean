module

public import InformationTheory.RateDistortion.SincWindow
public import InformationTheory.RateDistortion.Tauberian
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! # Interpolation from samples taken more often than the band requires

The pulses `sₖ(t) = sinc (π (2Wt - k))` of the band `W` are recovered from their samples at the
points `i / 2W'`, `W' > W`, by a kernel that decreases fast:
`sₖ(t) = ∑ᵢ sₖ(i / 2W') ψᵢ(t)`, `ψᵢ(t) = g(t - i / 2W') sinc (π (2W't - i))`, with `g` a Schwartz
function of the band `W' - W` and `g(0) = 1` (`exists_interpolation`). So the interpolation is
bounded, and the samples far from a time interval contribute little to the values in it, for any
bounded sequence of samples.

## Main statements

* `InformationTheory.exists_interpolation`
-/

@[expose] public section

open MeasureTheory Real Filter Topology FourierTransform

open scoped ContDiff SchwartzMap RealInnerProductSpace

namespace InformationTheory

/-- `sinc (πx) = ∫_{-1/2}^{1/2} e^{2πixθ} dθ`. -/
theorem sinc_pi_eq_integral (x : ℝ) :
    (sinc (π * x) : ℂ) =
      ∫ θ in (-(1 / 2) : ℝ)..(1 / 2), Complex.exp ((2 * π * x * θ : ℝ) * Complex.I) := by
  by_cases hx : x = 0
  · subst hx
    simp
    norm_num
  · have hc : 2 * π * x ≠ 0 := by positivity
    have h1 := intervalIntegral.integral_comp_mul_left (a := -(1 / 2)) (b := 1 / 2)
      (fun y : ℝ ↦ Complex.exp ((y : ℝ) * Complex.I)) hc
    rw [h1, show 2 * π * x * -(1 / 2) = -(π * x) by ring, show 2 * π * x * (1 / 2) = π * x by ring,
      integral_exp_mul_I_eq_sinc, Complex.real_smul]
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
    push_cast
    field_simp

variable {W : ℝ}

/-- **Interpolation with a fast decreasing kernel.** For `W < W'` there is a continuous function
`g`, bounded by a multiple of `(1 + u²)⁻²`, such that the pulses of the band `W` are recovered from
their samples at the points `i / 2W'`:
`sₖ(t) = ∑ᵢ sₖ(i / 2W') g(t - i / 2W') sinc (π (2W't - i))`. -/
theorem exists_interpolation (hW : 0 < W) {W' : ℝ} (hWW' : W < W') :
    ∃ (g : ℝ → ℝ) (C : ℝ), 0 ≤ C ∧ Continuous g ∧ (∀ u, |g u| ≤ C * ((1 + u ^ 2) ^ 2)⁻¹) ∧
      ∀ (k : ℤ) (t : ℝ), HasSum (fun i : ℤ ↦ sincPulse W k (i / (2 * W')) *
        (g (t - i / (2 * W')) * sincPulse W' i t)) (sincPulse W k t) := by
  have hW' : 0 < W' := hW.trans hWW'
  set b := W' - W with hb
  have hb0 : 0 < b := sub_pos.2 hWW'
  -- a Schwartz function of the band `b`, equal to `1` at `0`
  let η : ContDiffBump (0 : ℝ) := ⟨b / 2, b, by positivity, by linarith⟩
  have hηpos : 0 < ∫ x, η x := η.integral_pos
  set G : ℝ → ℂ := fun ξ ↦ ((η ξ / ∫ x, η x : ℝ) : ℂ) with hG
  have hGd : ContDiff ℝ ∞ G := Complex.ofRealCLM.contDiff.comp (η.contDiff.div_const _)
  have hGc : HasCompactSupport G :=
    η.hasCompactSupport.comp_left (g := fun x : ℝ ↦ ((x / ∫ x, η x : ℝ) : ℂ)) (by simp)
  have hG0 : ∀ ξ, b ≤ |ξ| → G ξ = 0 := fun ξ hξ ↦ by
    have : η ξ = 0 := η.zero_of_le_dist (by rw [Real.dist_0_eq_abs]; exact hξ)
    simp only [hG, this, zero_div, Complex.ofReal_zero]
  obtain ⟨ψ, hψ, hψF⟩ := exists_schwartz_fourierInv hGd hGc
  have hψ0 : ψ 0 = 1 := by
    rw [hψ, fourierInv_eq']
    simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      one_smul, hG]
    rw [integral_complex_ofReal, integral_div, div_self hηpos.ne', Complex.ofReal_one]
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ u, ‖ψ u‖ ≤ C * ((1 + u ^ 2) ^ 2)⁻¹ := by
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (4, 0)) (k := 4) (n := 0)
      le_rfl le_rfl ψ
    simp only [norm_iteratedFDeriv_zero] at h
    refine ⟨_, le_trans (by positivity) (h 0), fun u ↦ ?_⟩
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    refine le_trans ?_ (h u)
    gcongr
    calc (1 + u ^ 2) ^ 2 ≤ ((1 + ‖u‖) ^ 2) ^ 2 := by
          gcongr
          rw [Real.norm_eq_abs, ← sq_abs u]
          nlinarith [abs_nonneg u]
      _ = (1 + ‖u‖) ^ 4 := by ring
  refine ⟨fun u ↦ (ψ u).re, C, hC0, by fun_prop, fun u ↦ (Complex.abs_re_le_norm _).trans (hC u),
    fun k t ↦ ?_⟩
  -- the product of the pulse and of the translated function has the band `W'`
  set p : ℝ → ℂ := fun u ↦ (sincPulse W k u : ℂ) * ψ (t - u) with hp
  have hpc : Continuous p := by
    have := continuous_sincPulse (W := W) k
    fun_prop
  have hψi : Integrable fun u ↦ ψ (t - u) := ψ.integrable.comp_sub_left t
  have hpi : Integrable p := by
    refine hψi.bdd_mul (c := 1) (Complex.continuous_ofReal.comp
      (continuous_sincPulse (W := W) k)).aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
    rw [Complex.norm_real]
    exact abs_sincPulse_le_one k u
  have hpF : ∀ ν, W' < |ν| → 𝓕 p ν = 0 := by
    intro ν hν
    set I := volume.restrict (Set.Ioc (-(1 / 2) : ℝ) (1 / 2)) with hI
    have hsinc : ∀ u, (sincPulse W k u : ℂ) =
        ∫ θ, Complex.exp ((2 * π * (2 * W * u - k) * θ : ℝ) * Complex.I) ∂I := fun u ↦ by
      rw [sincPulse, sinc_pi_eq_integral, intervalIntegral.integral_of_le (by norm_num)]
    rw [fourier_eq']
    have h1 : ∀ u, Complex.exp ((-2 * π * ⟪u, ν⟫ : ℝ) * Complex.I) • p u =
        ∫ θ, Complex.exp ((2 * π * (2 * W * u - k) * θ - 2 * π * (u * ν) : ℝ) * Complex.I) *
          ψ (t - u) ∂I := fun u ↦ by
      rw [hp, smul_eq_mul]
      simp only
      rw [hsinc, ← mul_assoc, ← integral_const_mul, ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      simp only
      rw [← Complex.exp_add]
      congr 2
      have : ⟪u, ν⟫ = u * ν := by simp [mul_comm]
      rw [this]
      push_cast
      ring
    simp_rw [h1]
    have hint : Integrable (fun q : ℝ × ℝ ↦
        Complex.exp ((2 * π * (2 * W * q.1 - k) * q.2 - 2 * π * (q.1 * ν) : ℝ) * Complex.I) *
          ψ (t - q.1)) (volume.prod I) := by
      have h2 : Integrable (fun q : ℝ × ℝ ↦ ψ (t - q.1)) (volume.prod I) := hψi.comp_fst I
      have h3 : Continuous fun q : ℝ × ℝ ↦
          Complex.exp ((2 * π * (2 * W * q.1 - k) * q.2 - 2 * π * (q.1 * ν) : ℝ) * Complex.I) := by
        fun_prop
      exact h2.bdd_mul (c := 1) h3.aestronglyMeasurable
        (Eventually.of_forall fun q ↦ by rw [Complex.norm_exp_ofReal_mul_I])
    rw [integral_integral_swap hint]
    refine (setIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ ?_).trans (integral_zero _ _)
    -- the inner integral is a value of the Fourier transform of `ψ` outside its support
    have h4 : ∫ u, Complex.exp ((2 * π * (2 * W * u - k) * θ - 2 * π * (u * ν) : ℝ) * Complex.I) *
        ψ (t - u) = Complex.exp ((2 * π * (2 * W * t - k) * θ - 2 * π * (t * ν) : ℝ) * Complex.I) *
          𝓕 (ψ : ℝ → ℂ) (2 * W * θ - ν) := by
      rw [← integral_sub_left_eq_self _ volume t, fourier_eq', ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      simp only [sub_sub_cancel, smul_eq_mul]
      rw [← mul_assoc (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
      congr 2
      have : ⟪v, 2 * W * θ - ν⟫ = v * (2 * W * θ - ν) := by simp [mul_comm]
      rw [this]
      push_cast
      ring
    rw [h4, hψF, hG0, mul_zero]
    have h5 : |2 * W * θ| ≤ W := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * W)]
      have : |θ| ≤ 1 / 2 := abs_le.2 ⟨hθ.1.le, hθ.2⟩
      nlinarith
    have h6 := abs_sub_abs_le_abs_sub ν (2 * W * θ)
    rw [abs_sub_comm] at h6
    rw [hb]
    linarith
  have hsum := hasSum_sinc_of_isBandLimited hW' (isBandLimited_of_fourier hpi hpc hpF) t
  -- the real part of the sampling series of `p` at `t`
  have h7 := Complex.hasSum_re hsum
  have h8 : (p t).re = sincPulse W k t := by
    simp only [hp, sub_self, hψ0, mul_one, Complex.ofReal_re]
  rw [h8] at h7
  refine h7.congr_fun fun i ↦ ?_
  simp only [hp]
  rw [mul_assoc, Complex.re_ofReal_mul, Complex.re_mul_ofReal]
  rfl

end InformationTheory
