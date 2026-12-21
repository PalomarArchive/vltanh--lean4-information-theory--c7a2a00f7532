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

The averages `(1/J) ∑_{j, l < J} a_{j-l}` are the means of the symmetric partial sums of a series
(`sum_range_sub_eq`), and the corresponding means of the series `∑ₖ sₖ(t) e^{2πikθ}` are bounded by
`1` (`norm_fejer_sincPulse_le`), being averages of numbers of modulus `1` against the kernel of
Fejér.

## Main statements

* `InformationTheory.sum_range_sub_eq`
* `InformationTheory.norm_fejer_sincPulse_le`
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

/-- The double sum of `a_{j-l}` over `j, l < J` is the sum of the symmetric partial sums of `a`. -/
theorem sum_range_sub_eq {E : Type*} [AddCommGroup E] (b : ℤ → E) (J : ℕ) :
    ∑ j ∈ Finset.range J, ∑ l ∈ Finset.range J, b ((j : ℤ) - l) =
      ∑ M ∈ Finset.range J, ∑ k ∈ Finset.Icc (-(M : ℤ)) M, b k := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun M ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M, b k),
      ← ih]
    simp only [Finset.sum_range_succ (fun l ↦ b (_ - (l : ℤ)))]
    rw [Finset.sum_add_distrib, add_assoc]
    congr 1
    -- the new terms are the symmetric partial sum of order `J`
    have hsplit : Finset.Icc (-(J : ℤ)) J =
        (Finset.range J).image (fun j : ℕ ↦ (j : ℤ) - J) ∪
          (Finset.range (J + 1)).image (fun l : ℕ ↦ (J : ℤ) - l) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      constructor
      · intro h
        by_cases hk : k < 0
        · exact Or.inl ⟨(k + J).toNat, by omega, by omega⟩
        · exact Or.inr ⟨(J - k).toNat, by omega, by omega⟩
      · rintro (⟨j, hj, rfl⟩ | ⟨l, hl, rfl⟩) <;> omega
    have hdisj : Disjoint ((Finset.range J).image fun j : ℕ ↦ (j : ℤ) - J)
        ((Finset.range (J + 1)).image fun l : ℕ ↦ (J : ℤ) - l) := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_image, Finset.mem_range]
      rintro _ ⟨j, hj, rfl⟩ ⟨l, hl, h⟩
      omega
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_image (fun x _ y _ h ↦ by omega),
      Finset.sum_image (fun x _ y _ h ↦ by omega), Finset.sum_range_succ]

variable {W : ℝ}

/-- The means of order `J` of the series `∑ₖ sₖ(t) e^{2πikθ}` are bounded by `1`. -/
theorem norm_fejer_sincPulse_le {J : ℕ} (hJ : 0 < J) (t θ : ℝ) :
    ‖(J : ℂ)⁻¹ * ∑ j ∈ Finset.range J, ∑ l ∈ Finset.range J,
      (sincPulse W ((j : ℤ) - l) t : ℂ) *
        Complex.exp ((2 * π * ((j : ℝ) - l) * θ : ℝ) * Complex.I)‖ ≤ 1 := by
  have hJ' : (0 : ℝ) < J := Nat.cast_pos.2 hJ
  set x := 2 * W * t with hx
  -- the kernel
  set S : ℝ → ℂ := fun φ ↦ ∑ j ∈ Finset.range J, Complex.exp ((2 * π * j * (θ - φ) : ℝ) * Complex.I)
    with hS
  have hSc : Continuous S := by fun_prop
  have hsq : ∀ φ, ((‖S φ‖ ^ 2 : ℝ) : ℂ) = ∑ j ∈ Finset.range J, ∑ l ∈ Finset.range J,
      Complex.exp ((2 * π * ((j : ℝ) - l) * (θ - φ) : ℝ) * Complex.I) := fun φ ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, hS]
    simp only [map_sum]
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  -- the mean as an integral against the kernel
  have h1 : ∑ j ∈ Finset.range J, ∑ l ∈ Finset.range J, (sincPulse W ((j : ℤ) - l) t : ℂ) *
      Complex.exp ((2 * π * ((j : ℝ) - l) * θ : ℝ) * Complex.I) =
      ∫ φ in (-(1 / 2) : ℝ)..(1 / 2), Complex.exp ((2 * π * x * φ : ℝ) * Complex.I) *
        ((‖S φ‖ ^ 2 : ℝ) : ℂ) := by
    simp only [hsq, Finset.mul_sum]
    have hc : ∀ j l : ℕ, Continuous fun φ : ℝ ↦ Complex.exp ((2 * π * x * φ : ℝ) * Complex.I) *
        Complex.exp ((2 * π * ((j : ℝ) - l) * (θ - φ) : ℝ) * Complex.I) := fun j l ↦ by fun_prop
    rw [intervalIntegral.integral_finsetSum fun j _ ↦
      (continuous_finsetSum _ fun l _ ↦ hc j l).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun l _ ↦ (hc j l).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [sincPulse, sinc_pi_eq_integral, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [hx]
    push_cast
    ring
  -- the kernel has the integral `J`
  have h2 : ∫ φ in (-(1 / 2) : ℝ)..(1 / 2), ‖S φ‖ ^ 2 = J := by
    have h3 : ((∫ φ in (-(1 / 2) : ℝ)..(1 / 2), ‖S φ‖ ^ 2 : ℝ) : ℂ) = J := by
      rw [← intervalIntegral.integral_ofReal]
      simp only [hsq]
      have hc : ∀ j l : ℕ, Continuous fun φ : ℝ ↦
          Complex.exp ((2 * π * ((j : ℝ) - l) * (θ - φ) : ℝ) * Complex.I) := fun j l ↦ by fun_prop
      rw [intervalIntegral.integral_finsetSum fun j _ ↦
        (continuous_finsetSum _ fun l _ ↦ hc j l).intervalIntegrable _ _]
      have h4 : ∀ j ∈ Finset.range J, ∫ φ in (-(1 / 2) : ℝ)..(1 / 2), ∑ l ∈ Finset.range J,
          Complex.exp ((2 * π * ((j : ℝ) - l) * (θ - φ) : ℝ) * Complex.I) = 1 := by
        intro j hj
        rw [intervalIntegral.integral_finsetSum fun l _ ↦ (hc j l).intervalIntegrable _ _]
        have h5 : ∀ l : ℕ, ∫ φ in (-(1 / 2) : ℝ)..(1 / 2),
            Complex.exp ((2 * π * ((j : ℝ) - l) * (θ - φ) : ℝ) * Complex.I) =
            Complex.exp ((2 * π * ((j : ℝ) - l) * θ : ℝ) * Complex.I) *
              (sinc (π * ((l : ℤ) - (j : ℤ) : ℤ)) : ℂ) := fun l ↦ by
          rw [sinc_pi_eq_integral, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun φ _ ↦ ?_
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        simp only [h5]
        rw [Finset.sum_eq_single_of_mem j hj fun l _ hl ↦ ?_]
        · simp
        · have h6 : ((l : ℤ) - (j : ℤ) : ℤ) ≠ 0 := by omega
          have h7 : π * (((l : ℤ) - (j : ℤ) : ℤ) : ℝ) ≠ 0 :=
            mul_ne_zero pi_pos.ne' (by exact_mod_cast h6)
          rw [sinc_of_ne_zero h7, mul_comm π, Real.sin_int_mul_pi]
          simp
      rw [Finset.sum_congr rfl h4]
      simp
    exact_mod_cast h3
  rw [h1, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hJ', mul_one, ← h2]
  refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
    (ae_of_all _ fun φ _ ↦ ?_) ((hSc.norm.pow 2).intervalIntegrable _ _)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)]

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
