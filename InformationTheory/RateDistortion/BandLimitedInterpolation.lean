module

public import InformationTheory.Ensembles.Basic
public import InformationTheory.RateDistortion.InterpolationBounds
public import Mathlib.Analysis.Normed.Group.Tannery

/-! # Interpolation of a band limited ensemble of bounded power

Let `f` be an ensemble with `E f(t)² ≤ S` at every time `t`, whose functions are the sums of their
cardinal series `∑ₖ f(k / 2W) sinc (π (2Wt - k))`, the limits of the symmetric partial sums. When
the pulses of the band `W` are recovered from their samples at the points `i / R` by kernels `ψᵢ`
that decrease as `(1 + (t - i/R)²)⁻²`, almost every function of the ensemble is recovered by the
same kernels, `f(t) = ∑ᵢ f(i / R) ψᵢ(t)`, and the mean square of the part of the samples outside a
finite set `I` is at most `S κ²`, with `κ = ∑_{i ∉ I} |ψᵢ(t)|`
(`lintegral_sub_interpolation_sq_le`).

Proof. The cardinal series converges only conditionally. Since `E ∑ₖ |f(k / 2W)| / (1 + k²)` is
finite, almost every function has `∑ₖ |f(k / 2W)| / (1 + k²) < ∞`, and then the symmetric partial
sums of its cardinal series are bounded by `C (1 + t²)`, for a constant `C` that depends on the
function (`exists_abs_sum_sincPulse_le`): they are compared with those at `t = 1 / 4W`, by
`sinc (π (x - n)) = sin (πx) sinc (π (1/2 - n)) + (1/2 - x) sinc (π (x - n)) / (1/2 - n)`. This
bound is summable against the kernels, so the recovery passes from the partial sums to the function
(`hasSum_interpolation`). The mean square of the remainder is then bounded by the inequality of
Cauchy and Schwarz.

A stationary ensemble of finite power has the same mean square at all times
(`integral_sq_apply_eq`), and is an ensemble of bounded power.

## Main statements

* `InformationTheory.exists_abs_sum_sincPulse_le`
* `InformationTheory.hasSum_interpolation`
* `InformationTheory.lintegral_sub_interpolation_sq_le`
* `InformationTheory.integral_sq_apply_eq`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal

namespace InformationTheory

variable {W : ℝ}

/-- `sinc (π (x - n)) (x - n) = sin (πx) sinc (π (1/2 - n)) (1/2 - n)`: both sides are
`(-1)ⁿ sin (πx) / π`. -/
private theorem sinc_mul_sub_eq (x : ℝ) (n : ℤ) :
    sinc (π * (x - n)) * (x - n) = sin (π * x) * (sinc (π * (1 / 2 - n)) * (1 / 2 - n)) := by
  have key : ∀ y : ℝ, sinc (π * y) * y = sin (π * y) / π := fun y ↦ by
    by_cases hy : y = 0
    · simp [hy]
    · rw [sinc_of_ne_zero (mul_ne_zero pi_ne_zero hy)]
      field_simp
  rw [key, key, show π * (x - n) = π * x - n * π by ring,
    show π * (1 / 2 - n) = π / 2 - n * π by ring, sin_sub_int_mul_pi, sin_sub_int_mul_pi,
    sin_pi_div_two]
  ring

/-- `|sinc (π (x - n))| (1 + |n|) ≤ 2 (1 + |x|)`. -/
private theorem abs_sinc_mul_le (x : ℝ) (n : ℤ) :
    |sinc (π * (x - n))| * (1 + |(n : ℝ)|) ≤ 2 * (1 + |x|) := by
  have h1 : |sinc (π * (x - n))| ≤ 1 := abs_sinc_le_one _
  have h2 : |sinc (π * (x - n))| * |x - n| ≤ 1 := by
    by_cases hy : x - n = 0
    · simp [hy]
    · rw [sinc_of_ne_zero (mul_ne_zero pi_ne_zero hy), abs_div, abs_mul, abs_of_pos pi_pos,
        div_mul_eq_mul_div, div_le_one (by positivity)]
      have h3 := abs_sin_le_one (π * (x - n))
      have h4 : 0 ≤ |x - n| := abs_nonneg _
      nlinarith [pi_gt_three]
  have h3 : |(n : ℝ)| ≤ |x| + |x - n| := by
    have := abs_sub_abs_le_abs_sub (n : ℝ) x
    rw [abs_sub_comm] at this
    linarith
  nlinarith [abs_nonneg (sinc (π * (x - n))), abs_nonneg x, abs_nonneg (x - (n : ℝ))]

/-- **The symmetric partial sums of a cardinal series** whose coefficients have
`∑ₙ |aₙ| / (1 + n²) < ∞`, and which converges at `t = 1 / 4W`, are bounded by `C (1 + t²)`. -/
theorem exists_abs_sum_sincPulse_le (hW : 0 < W) {a : ℤ → ℝ}
    (ha : Summable fun n : ℤ ↦ |a n| * ((1 : ℝ) + (n : ℝ) ^ 2)⁻¹) {l : ℝ}
    (hl : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M, a n * sincPulse W n (1 / (4 * W)))
      atTop (𝓝 l)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ) (t : ℝ),
      |∑ n ∈ Finset.Icc (-(M : ℤ)) M, a n * sincPulse W n t| ≤ C * (1 + t ^ 2) := by
  obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _ hl).exists_norm_le
  replace hB : ∀ M : ℕ, |∑ n ∈ Finset.Icc (-(M : ℤ)) M, a n * sincPulse W n (1 / (4 * W))| ≤ B :=
    fun M ↦ hB _ ⟨M, rfl⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  set A := ∑' n : ℤ, |a n| * ((1 : ℝ) + (n : ℝ) ^ 2)⁻¹ with hA
  have hA0 : 0 ≤ A := tsum_nonneg fun n ↦ by positivity
  refine ⟨(B + 16 * A) * (1 + (2 * W) ^ 2), by positivity, fun M t ↦ ?_⟩
  set x := 2 * W * t with hx
  have h0 : ∀ n : ℤ, sincPulse W n (1 / (4 * W)) = sinc (π * (1 / 2 - n)) := fun n ↦ by
    rw [sincPulse]; congr 3; field_simp; norm_num
  have hn : ∀ n : ℤ, (1 / 2 - n : ℝ) ≠ 0 := fun n h ↦ by
    have h1 : (1 : ℤ) = 2 * n := by
      have h2 : (1 : ℝ) = 2 * n := by linarith
      exact_mod_cast h2
    omega
  have hn' : ∀ n : ℤ, 1 + |(n : ℝ)| ≤ 4 * |(1 / 2 - n : ℝ)| := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | h
    · norm_num [abs_of_pos]
    · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h
      have h2 := abs_sub_abs_le_abs_sub (n : ℝ) (1 / 2)
      rw [abs_sub_comm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h2
      linarith
  -- the comparison of the pulses at `t` with those at `1 / 4W`
  have h1 : ∀ n : ℤ, sincPulse W n t = sin (π * x) * sincPulse W n (1 / (4 * W)) +
      (1 / 2 - x) * (sincPulse W n t / (1 / 2 - n)) := fun n ↦ by
    have h2 := sinc_mul_sub_eq x n
    rw [h0, show sincPulse W n t = sinc (π * (x - n)) from rfl]
    have h3 := hn n
    rw [← mul_div_assoc, ← sub_eq_iff_eq_add, eq_comm, ← mul_left_inj' h3, sub_mul,
      div_mul_cancel₀ _ h3]
    linear_combination -h2
  have h2 : ∀ n : ℤ, |sincPulse W n t / (1 / 2 - n)| ≤
      8 * (1 + |x|) * ((1 : ℝ) + (n : ℝ) ^ 2)⁻¹ := fun n ↦ by
    have h3 := abs_sinc_mul_le x n
    have h4 : 0 < |(1 / 2 - n : ℝ)| := abs_pos.2 (hn n)
    have h5 : 0 ≤ |(n : ℝ)| := abs_nonneg _
    rw [abs_div, ← div_eq_mul_inv, div_le_div_iff₀ h4 (by positivity), ← sq_abs (n : ℝ)]
    change |sinc (π * (x - n))| * _ ≤ _
    calc |sinc (π * (x - n))| * (1 + |(n : ℝ)| ^ 2)
        ≤ |sinc (π * (x - n))| * (1 + |(n : ℝ)|) * (1 + |(n : ℝ)|) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
      _ ≤ 2 * (1 + |x|) * (4 * |(1 / 2 - n : ℝ)|) :=
          mul_le_mul h3 (hn' n) (by positivity) (by positivity)
      _ = _ := by ring
  have h3 : ∑ n ∈ Finset.Icc (-(M : ℤ)) M, a n * sincPulse W n t =
      sin (π * x) * ∑ n ∈ Finset.Icc (-(M : ℤ)) M, a n * sincPulse W n (1 / (4 * W)) +
        (1 / 2 - x) * ∑ n ∈ Finset.Icc (-(M : ℤ)) M, a n * (sincPulse W n t / (1 / 2 - n)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    conv_lhs => rw [h1 n]
    ring
  have h4 : |∑ n ∈ Finset.Icc (-(M : ℤ)) M, a n * (sincPulse W n t / (1 / 2 - n))| ≤
      8 * (1 + |x|) * A := by
    calc _ ≤ ∑ n ∈ Finset.Icc (-(M : ℤ)) M, |a n * (sincPulse W n t / (1 / 2 - n))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Icc (-(M : ℤ)) M,
          8 * (1 + |x|) * (|a n| * ((1 : ℝ) + (n : ℝ) ^ 2)⁻¹) := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [abs_mul]
          calc _ ≤ |a n| * (8 * (1 + |x|) * ((1 : ℝ) + (n : ℝ) ^ 2)⁻¹) :=
                mul_le_mul_of_nonneg_left (h2 n) (abs_nonneg _)
            _ = _ := by ring
      _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (ha.sum_le_tsum _ fun _ _ ↦ by positivity)
            (by positivity)
  have h5 : |1 / 2 - x| ≤ 1 + |x| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
  rw [h3]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h6 : |sin (π * x)| * |∑ n ∈ Finset.Icc (-(M : ℤ)) M, a n * sincPulse W n (1 / (4 * W))| ≤
      1 * B := mul_le_mul (abs_sin_le_one _) (hB M) (abs_nonneg _) zero_le_one
  have h7 : |1 / 2 - x| * |∑ n ∈ Finset.Icc (-(M : ℤ)) M, a n * (sincPulse W n t / (1 / 2 - n))| ≤
      (1 + |x|) * (8 * (1 + |x|) * A) :=
    mul_le_mul h5 h4 (abs_nonneg _) (by positivity)
  have h8 : (1 + |x|) ^ 2 ≤ 2 * (1 + x ^ 2) := by
    rw [← sq_abs x]; nlinarith [sq_nonneg (|x| - 1)]
  have h9 : 1 + x ^ 2 ≤ (1 + (2 * W) ^ 2) * (1 + t ^ 2) := by
    rw [hx]; nlinarith [sq_nonneg t, sq_nonneg W]
  calc _ ≤ 1 * B + (1 + |x|) * (8 * (1 + |x|) * A) := add_le_add h6 h7
    _ = B + 8 * A * (1 + |x|) ^ 2 := by ring
    _ ≤ B * (1 + x ^ 2) + 8 * A * (2 * (1 + x ^ 2)) := by
        refine add_le_add (le_mul_of_one_le_right hB0 (by nlinarith [sq_nonneg x])) ?_
        exact mul_le_mul_of_nonneg_left h8 (by positivity)
    _ = (B + 16 * A) * (1 + x ^ 2) := by ring
    _ ≤ (B + 16 * A) * ((1 + (2 * W) ^ 2) * (1 + t ^ 2)) :=
        mul_le_mul_of_nonneg_left h9 (by positivity)
    _ = _ := by ring

/-- **The recovery of a function from samples taken more often than its band requires.** Let `g` be
the sum of the cardinal series of the coefficients `a`, with `∑ₙ |aₙ| / (1 + n²) < ∞`. When the
pulses of the band `W` are recovered at the time `t` from their samples at the points `i / R` by
kernels `ψᵢ` with `|ψᵢ| ≤ C (1 + (t - i/R)²)⁻²`, so is `g`. -/
theorem hasSum_interpolation (hW : 0 < W) {a : ℤ → ℝ} {g : ℝ → ℝ}
    (ha : Summable fun n : ℤ ↦ |a n| * ((1 : ℝ) + (n : ℝ) ^ 2)⁻¹)
    (hg : ∀ t, Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M, a n * sincPulse W n t) atTop
      (𝓝 (g t)))
    {R C t : ℝ} (hR : 0 < R) {ψ : ℤ → ℝ}
    (hψ : ∀ k : ℤ, HasSum (fun i : ℤ ↦ sincPulse W k (i / R) * ψ i) (sincPulse W k t))
    (hψC : ∀ i, |ψ i| ≤ C * ((1 + (t - i / R) ^ 2) ^ 2)⁻¹) :
    HasSum (fun i : ℤ ↦ g (i / R) * ψ i) (g t) := by
  obtain ⟨D, hD0, hD⟩ := exists_abs_sum_sincPulse_le hW ha (hg _)
  obtain ⟨C₀, -, h₀⟩ := exists_tsum_inv_one_add_sq_le hR
  set S : ℕ → ℝ → ℝ := fun M u ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M, a n * sincPulse W n u with hS
  -- the bound of the terms
  set b : ℤ → ℝ := fun i ↦ 2 * D * C * (1 + t ^ 2) * ((1 : ℝ) + (t - i / R) ^ 2)⁻¹ with hb
  have hbs : Summable b := (h₀ t).1.mul_left _
  have hle : ∀ (v : ℝ) (i : ℤ), |v| ≤ D * (1 + (i / R : ℝ) ^ 2) → |v * ψ i| ≤ b i := by
    intro v i hv
    have h1 : 1 + (i / R : ℝ) ^ 2 ≤ 2 * (1 + t ^ 2) * (1 + (t - i / R) ^ 2) := by
      nlinarith [sq_nonneg (t - (t - i / R)), sq_nonneg (t + (t - i / R)),
        mul_nonneg (sq_nonneg t) (sq_nonneg (t - i / R))]
    have h2 : 0 < 1 + (t - i / R) ^ 2 := by positivity
    rw [abs_mul]
    calc |v| * |ψ i| ≤ D * (2 * (1 + t ^ 2) * (1 + (t - i / R) ^ 2)) *
          (C * ((1 + (t - i / R) ^ 2) ^ 2)⁻¹) :=
          mul_le_mul (hv.trans (mul_le_mul_of_nonneg_left h1 hD0)) (hψC i) (abs_nonneg _)
            (by positivity)
      _ = b i := by rw [hb]; field_simp
  have hSg : ∀ i : ℤ, |g (i / R)| ≤ D * (1 + (i / R : ℝ) ^ 2) := fun i ↦
    le_of_tendsto (hg _).abs (Eventually.of_forall fun M ↦ hD M _)
  have h1 : ∀ M, HasSum (fun i : ℤ ↦ S M (i / R) * ψ i) (S M t) := fun M ↦ by
    have h2 := hasSum_sum (s := Finset.Icc (-(M : ℤ)) M) fun n _ ↦ (hψ n).mul_left (a n)
    refine h2.congr_fun fun i ↦ ?_
    simp only [hS, Finset.sum_mul, mul_assoc]
  have h2 : Tendsto (fun M ↦ ∑' i : ℤ, S M (i / R) * ψ i) atTop
      (𝓝 (∑' i : ℤ, g (i / R) * ψ i)) :=
    tendsto_tsum_of_dominated_convergence hbs (fun i ↦ (hg _).mul_const _)
      (Eventually.of_forall fun M i ↦ hle _ i (hD M _))
  have h3 : ∑' i : ℤ, g (i / R) * ψ i = g t := by
    refine tendsto_nhds_unique h2 ((hg t).congr fun M ↦ (h1 M).tsum_eq.symm)
  have h4 : Summable fun i : ℤ ↦ g (i / R) * ψ i :=
    Summable.of_norm_bounded hbs fun i ↦ hle _ i (hSg i)
  exact h3 ▸ h4.hasSum

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ → ℝ}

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

/-- A stationary ensemble of finite power has a bounded power, `E f(t)² = E f(0)²`. -/
theorem lintegral_sq_apply_eq (hf : ∀ t, Measurable fun ω ↦ f ω t)
    (hstat : IsStationaryEnsemble (P.map f)) (hpow : Integrable (fun ω ↦ f ω 0 ^ 2) P) (t : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (f ω t ^ 2) ∂P = ENNReal.ofReal (∫ ω, f ω 0 ^ 2 ∂P) := by
  obtain ⟨h1, h2⟩ := integral_sq_apply_eq hf hstat hpow t
  rw [← h2, ofReal_integral_eq_lintegral_ofReal h1.integrable_sq
    (Eventually.of_forall fun _ ↦ sq_nonneg _)]

variable [IsProbabilityMeasure P]

/-- For an ensemble of bounded power, almost every function has `∑ₙ |f(n / 2W)| / (1 + n²) < ∞`. -/
private theorem ae_summable_abs_sample (hf : ∀ t, Measurable fun ω ↦ f ω t) {S : ℝ}
    (hpow : ∀ t, ∫⁻ ω, ENNReal.ofReal (f ω t ^ 2) ∂P ≤ ENNReal.ofReal S) :
    ∀ᵐ ω ∂P, Summable fun n : ℤ ↦ |f ω (n / (2 * W))| * ((1 : ℝ) + (n : ℝ) ^ 2)⁻¹ := by
  have hm : ∀ n : ℤ, Measurable fun ω ↦
      ENNReal.ofReal (|f ω (n / (2 * W))| * ((1 : ℝ) + (n : ℝ) ^ 2)⁻¹) := fun n ↦
    ((continuous_abs.measurable.comp (hf _)).mul_const _).ennreal_ofReal
  have h1 : ∫⁻ ω, ∑' n : ℤ, ENNReal.ofReal (|f ω (n / (2 * W))| * ((1 : ℝ) + (n : ℝ) ^ 2)⁻¹) ∂P ≠
      ⊤ := by
    rw [lintegral_tsum fun n ↦ (hm n).aemeasurable]
    have h2 : ∀ n : ℤ, ∫⁻ ω, ENNReal.ofReal (|f ω (n / (2 * W))| * ((1 : ℝ) + (n : ℝ) ^ 2)⁻¹) ∂P ≤
        (1 + ENNReal.ofReal S) * ENNReal.ofReal ((1 : ℝ) + (n : ℝ) ^ 2)⁻¹ := fun n ↦ by
      simp_rw [ENNReal.ofReal_mul (abs_nonneg _)]
      have hm' : Measurable fun ω ↦ ENNReal.ofReal |f ω (n / (2 * W))| :=
        (continuous_abs.measurable.comp (hf _)).ennreal_ofReal
      rw [lintegral_mul_const _ hm']
      gcongr
      calc ∫⁻ ω, ENNReal.ofReal |f ω (n / (2 * W))| ∂P
          ≤ ∫⁻ ω, (1 + ENNReal.ofReal (f ω (n / (2 * W)) ^ 2)) ∂P := by
            refine lintegral_mono fun ω ↦ ?_
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← sq_abs]
            nlinarith [sq_nonneg (|f ω (n / (2 * W))| - 1), abs_nonneg (f ω (n / (2 * W)))]
        _ ≤ 1 + ENNReal.ofReal S := by
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
            gcongr
            exact hpow _
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum h2)
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (by finiteness) summable_inv_one_add_int_sq.tsum_ofReal_ne_top
  filter_upwards [ae_lt_top (.tsum hm) h1] with ω hω
  have h2 := ENNReal.summable_toReal hω.ne
  refine h2.congr fun n ↦ ENNReal.toReal_ofReal (by positivity)

/-- **The interpolation error of a band limited ensemble of bounded power.** When the pulses of the
band `W` are recovered from their samples at the points `i / R` by the kernels `ψᵢ` at the time `t`,
with `|ψᵢ| ≤ C (1 + (t - i/R)²)⁻²`, the mean square of the part of `f(t)` due to the samples outside
a finite set `I` is at most `κ²` times the bound `S` of the power, for `∑_{i ∉ I} |ψᵢ| ≤ κ`. -/
theorem lintegral_sub_interpolation_sq_le (hW : 0 < W) (hf : ∀ t, Measurable fun ω ↦ f ω t)
    (hband : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M,
      f ω (n / (2 * W)) * sinc (π * (2 * W * t - n))) atTop (𝓝 (f ω t))) {S : ℝ}
    (hpow : ∀ t, ∫⁻ ω, ENNReal.ofReal (f ω t ^ 2) ∂P ≤ ENNReal.ofReal S)
    {R C t : ℝ} (hR : 0 < R) {ψ : ℤ → ℝ}
    (hψ : ∀ k : ℤ, HasSum (fun i : ℤ ↦ sincPulse W k (i / R) * ψ i) (sincPulse W k t))
    (hψC : ∀ i, |ψ i| ≤ C * ((1 + (t - i / R) ^ 2) ^ 2)⁻¹)
    (I : Finset ℤ) {κ : ℝ} (hs : Summable fun i ↦ |if i ∈ I then 0 else ψ i|)
    (hκ : ∑' i, |if i ∈ I then 0 else ψ i| ≤ κ) :
    ∫⁻ ω, ENNReal.ofReal ((f ω t - ∑ i ∈ I, f ω (i / R) * ψ i) ^ 2) ∂P ≤
      ENNReal.ofReal (κ ^ 2 * S) := by
  set w : ℤ → ℝ := fun i ↦ if i ∈ I then 0 else ψ i with hw
  have hκ0 : 0 ≤ κ := le_trans (tsum_nonneg fun _ ↦ abs_nonneg _) hκ
  -- the error is the part of the samples outside `I`
  have h1 : ∀ᵐ ω ∂P, HasSum (fun i : ℤ ↦ f ω (i / R) * w i)
      (f ω t - ∑ i ∈ I, f ω (i / R) * ψ i) := by
    filter_upwards [hband, ae_summable_abs_sample (W := W) hf hpow] with ω h2 h3
    have h4 := hasSum_interpolation hW h3 h2 hR hψ hψC
    have h5 : HasSum (fun i ↦ if i ∈ I then f ω (i / R) * ψ i else 0)
        (∑ i ∈ I, f ω (i / R) * ψ i) := by
      have h6 : HasSum (fun i ↦ if i ∈ I then f ω (i / R) * ψ i else 0)
          (∑ i ∈ I, if i ∈ I then f ω (i / R) * ψ i else 0) :=
        hasSum_sum_of_ne_finset_zero fun i hi ↦ by simp [hi]
      have h7 : ∑ i ∈ I, (if i ∈ I then f ω (i / R) * ψ i else 0) =
          ∑ i ∈ I, f ω (i / R) * ψ i :=
        Finset.sum_congr rfl fun i hi ↦ by simp [hi]
      rwa [h7] at h6
    refine (h4.sub h5).congr_fun fun i ↦ ?_
    by_cases hi : i ∈ I <;> simp [hw, hi]
  -- the inequality of Cauchy and Schwarz
  have h2 : ∀ᵐ ω ∂P, ENNReal.ofReal ((f ω t - ∑ i ∈ I, f ω (i / R) * ψ i) ^ 2) ≤
      ENNReal.ofReal κ * ∑' i : ℤ, ENNReal.ofReal |w i| * ENNReal.ofReal (f ω (i / R) ^ 2) := by
    filter_upwards [h1] with ω hω
    refine le_of_tendsto (ENNReal.tendsto_ofReal (hω.pow 2)) (Eventually.of_forall fun s ↦ ?_)
    have h3 : (∑ i ∈ s, f ω (i / R) * w i) ^ 2 ≤
        κ * ∑ i ∈ s, |w i| * f ω (i / R) ^ 2 := by
      have h4 := Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ √|w i|)
        fun i ↦ √|w i| * |f ω (i / R)|
      have h5 : ∀ i, √|w i| ^ 2 = |w i| := fun i ↦ sq_sqrt (abs_nonneg _)
      have h6 : |∑ i ∈ s, f ω (i / R) * w i| ≤
          ∑ i ∈ s, √|w i| * (√|w i| * |f ω (i / R)|) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_))
        rw [← mul_assoc, ← sq, h5, abs_mul, mul_comm]
      simp only [mul_pow, h5, sq_abs] at h4
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) h6 2).trans (h4.trans ?_)
      exact mul_le_mul_of_nonneg_right ((hs.sum_le_tsum s fun _ _ ↦ abs_nonneg _).trans hκ)
        (Finset.sum_nonneg fun i _ ↦ by positivity)
    refine (ENNReal.ofReal_le_ofReal h3).trans ?_
    rw [ENNReal.ofReal_mul hκ0, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity]
    simp_rw [ENNReal.ofReal_mul (abs_nonneg _)]
    gcongr
    exact sum_le_tsum s
  have hm : ∀ i : ℤ, Measurable fun ω ↦ ENNReal.ofReal (f ω (i / R) ^ 2) := fun i ↦
    ((hf _).pow_const 2).ennreal_ofReal
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal κ *
        ∑' i : ℤ, ENNReal.ofReal |w i| * ENNReal.ofReal (f ω (i / R) ^ 2) ∂P :=
        lintegral_mono_ae h2
    _ = ENNReal.ofReal κ *
        ∑' i : ℤ, ENNReal.ofReal |w i| * ∫⁻ ω, ENNReal.ofReal (f ω (i / R) ^ 2) ∂P := by
        rw [lintegral_const_mul _ (.tsum fun i ↦ (hm i).const_mul _),
          lintegral_tsum fun i ↦ ((hm i).const_mul _).aemeasurable]
        congr 1
        exact tsum_congr fun i ↦ lintegral_const_mul _ (hm i)
    _ ≤ ENNReal.ofReal κ * ∑' i : ℤ, ENNReal.ofReal |w i| * ENNReal.ofReal S := by
        gcongr with i
        exact hpow _
    _ = ENNReal.ofReal κ * (ENNReal.ofReal (∑' i, |w i|) * ENNReal.ofReal S) := by
        rw [ENNReal.tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hs]
    _ ≤ ENNReal.ofReal κ * (ENNReal.ofReal κ * ENNReal.ofReal S) := by gcongr
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul hκ0, ← sq, ENNReal.ofReal_mul (sq_nonneg κ)]

end InformationTheory
