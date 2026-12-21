module

public import InformationTheory.Sampling.Basic
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

/-! # The sampling theorem for a spectrum that is a complex measure

A function `f(t) = ∫ e^{2πiνt} dm(ν)`, with `m` a finite complex measure that has no mass outside
the open band `(-W, W)`, contains only frequencies below `W` (`HasFrequenciesBelow W f`). The class
contains the functions with a square integrable spectrum on `[-W, W]` (`IsBandLimited W`), and the
sinusoids of frequency below `W`, which have none. Such an `f` is determined by its samples at the
points `n / 2W`, and `f(t) = lim_M ∑_{|n| ≤ M} f(n / 2W) sinc (π (2Wt - n))`: the symmetric partial
sums of the cardinal series converge. The convergence need not be absolute.

The proof integrates the series of one exponential against `m`. With `x = 2Wt` and `u = ν / 2W`, let
`S_M(u) = ∑_{|n| ≤ M} sinc (π (x - n)) e^{2πiun}`, the symmetric partial sum of the Fourier series
of `u ↦ e^{2πiux}` on `[-1/2, 1/2]`.

* `S_M` is bounded uniformly in `M` and `u`: the mean of `S_0, …, S_M` is the integral of an
  exponential against the nonnegative kernel of Fejér, so it is at most `1`, and `S_M` differs from
  it by a bounded quantity, since the terms are `O(1/|n|)`.
* `S_M(u) → e^{2πiux}` for `|u| < 1/2`: the function `(1 + e^{2πiu}) e^{2πiux}` vanishes at both
  ends of the band and has an absolutely convergent Fourier series.
* The dominated convergence theorem gives the limit of the integrals.

The end points are excluded because the sinusoid `sin (2πWt)` vanishes at every point `n / 2W`.

## Main definitions

* `InformationTheory.HasFrequenciesBelow`

## Main statements

* `InformationTheory.norm_sum_sinc_mul_exp_le`, `InformationTheory.tendsto_sum_sinc_mul_exp`: the
  series of one exponential.
* `InformationTheory.HasFrequenciesBelow.tendsto_sum_sinc`: the sampling theorem.
* `InformationTheory.HasFrequenciesBelow.eq_of_sample_eq`: the samples determine the function.
* `InformationTheory.IsBandLimited.hasFrequenciesBelow`,
  `InformationTheory.hasFrequenciesBelow_sin`, `InformationTheory.not_isBandLimited_sin`: square
  integrable spectra and sinusoids.
* `InformationTheory.not_hasFrequenciesBelow_sin_two_pi_mul`: the sinusoid at the edge of the band.
-/

@[expose] public section

open MeasureTheory Real Filter Topology

namespace InformationTheory

section PartialSums

private theorem sum_Icc_succ (g : ℤ → ℂ) (N : ℕ) :
    ∑ n ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) (N + 1 : ℕ), g n =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N, g n + g (N + 1) + g (-(N + 1)) := by
  have h : Finset.Icc (-((N + 1 : ℕ) : ℤ)) (N + 1 : ℕ) =
      insert ((N : ℤ) + 1) (insert (-((N : ℤ) + 1)) (Finset.Icc (-(N : ℤ)) N)) := by
    ext n
    simp only [Finset.mem_insert, Finset.mem_Icc]
    push_cast
    omega
  rw [h, Finset.sum_insert, Finset.sum_insert]
  · ring
  · simp only [Finset.mem_Icc]; omega
  · simp only [Finset.mem_insert, Finset.mem_Icc]; omega

private theorem sum_Icc_eq_range (g : ℤ → ℂ) (N : ℕ) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) N, g n =
      ∑ j ∈ Finset.range N, g (j - N) + ∑ k ∈ Finset.range N, g (N - k) + g 0 := by
  have h1 : ∑ j ∈ Finset.range N, g (j - N) = ∑ j ∈ Finset.range N, g (-((j : ℤ) + 1)) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    congr 1
    omega
  have h2 : ∑ k ∈ Finset.range N, g (N - k) = ∑ j ∈ Finset.range N, g ((j : ℤ) + 1) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    congr 1
    omega
  rw [h1, h2]
  clear h1 h2
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
    ring

/-- The sum over a square of a function of `j - k` is the sum of the symmetric partial sums. -/
private theorem sum_sum_sub (g : ℤ → ℂ) (N : ℕ) :
    ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, g (j - k) =
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.Icc (-(m : ℤ)) m, g n := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ _ N, Finset.sum_range_succ (fun k : ℕ ↦ g (N - k)) N]
    simp_rw [Finset.sum_range_succ (fun k : ℕ ↦ g (_ - k)) N]
    rw [Finset.sum_add_distrib, ih, Finset.sum_range_succ _ N, sum_Icc_eq_range g N, sub_self]
    ring

/-- A symmetric partial sum is near the mean of the preceding ones when the terms are `O(1/|n|)`. -/
private theorem norm_mul_sum_sub_le {g : ℤ → ℂ} {C : ℝ} (hg : ∀ n : ℤ, |(n : ℝ)| * ‖g n‖ ≤ C)
    (N : ℕ) :
    ‖((N + 1 : ℕ) : ℂ) * ∑ n ∈ Finset.Icc (-(N : ℤ)) N, g n -
      ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.Icc (-(m : ℤ)) m, g n‖ ≤ 2 * C * N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : ((N + 1 + 1 : ℕ) : ℂ) * ∑ n ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) (N + 1 : ℕ), g n -
        ∑ m ∈ Finset.range (N + 1 + 1), ∑ n ∈ Finset.Icc (-(m : ℤ)) m, g n =
        (((N + 1 : ℕ) : ℂ) * ∑ n ∈ Finset.Icc (-(N : ℤ)) N, g n -
          ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.Icc (-(m : ℤ)) m, g n) +
        (((N + 1 : ℕ) : ℂ) * g (N + 1) + ((N + 1 : ℕ) : ℂ) * g (-(N + 1))) := by
      rw [Finset.sum_range_succ _ (N + 1), sum_Icc_succ]
      push_cast
      ring
    have h1 := hg (N + 1)
    have h2 := hg (-(N + 1))
    have h3 : |((N : ℤ) + 1 : ℤ)| = ((N : ℤ) + 1) := abs_of_nonneg (by positivity)
    rw [← Int.cast_abs, h3] at h1
    rw [← Int.cast_abs, abs_neg, h3] at h2
    rw [e]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add ih (norm_add_le _ _)).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    push_cast at h1 h2 ⊢
    linarith

variable (x u : ℝ)

private theorem norm_exp_two_pi (a : ℝ) : ‖Complex.exp (2 * π * Complex.I * a)‖ = 1 := by
  rw [show (2 * π * Complex.I * a : ℂ) = ((2 * π * a : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private theorem abs_mul_norm_pulse_le (n : ℤ) :
    |(n : ℝ)| * ‖(sinc (π * (x - n)) : ℂ) * Complex.exp (2 * π * Complex.I * u * n)‖ ≤
      1 + |x| := by
  have h0 : ‖Complex.exp (2 * π * Complex.I * u * n)‖ = 1 := by
    have := norm_exp_two_pi (u * n)
    push_cast at this
    rwa [← mul_assoc] at this
  rw [norm_mul, h0, mul_one, Complex.norm_real, Real.norm_eq_abs, ← abs_mul]
  have h1 : |(x - n) * sinc (π * (x - n))| ≤ 1 := by
    by_cases h : x - n = 0
    · simp [h]
    rw [sinc_of_ne_zero (by positivity), show (x - n) * (sin (π * (x - n)) / (π * (x - n))) =
      sin (π * (x - n)) / π by field_simp, abs_div, abs_of_pos pi_pos, div_le_one pi_pos]
    exact (abs_sin_le_one _).trans (by linarith [two_le_pi])
  have h2 : |x * sinc (π * (x - n))| ≤ |x| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sinc_le_one _)
  calc |(n : ℝ) * sinc (π * (x - n))|
      = |x * sinc (π * (x - n)) - (x - n) * sinc (π * (x - n))| := by congr 1; ring
    _ ≤ |x * sinc (π * (x - n))| + |(x - n) * sinc (π * (x - n))| := abs_sub _ _
    _ ≤ 1 + |x| := by linarith

/-- The double sum of the pulses as an integral over the band, with a nonnegative kernel (the kernel
of Fejér). -/
private theorem sum_sum_pulse (N : ℕ) :
    ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, (sinc (π * (x - ((j - k : ℤ)))) : ℂ) *
        Complex.exp (2 * π * Complex.I * u * ((j - k : ℤ))) =
      ∫ v in (-(1 / 2) : ℝ)..(1 / 2), Complex.exp (2 * π * Complex.I * v * x) *
        ((‖∑ j ∈ Finset.range N, Complex.exp (2 * π * Complex.I * (u - v) * j)‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : ∀ v : ℝ, Complex.exp (2 * π * Complex.I * v * x) *
      ((‖∑ j ∈ Finset.range N, Complex.exp (2 * π * Complex.I * (u - v) * j)‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        Complex.exp (2 * π * Complex.I * v * (x - ((j - k : ℤ)) : ℝ)) *
          Complex.exp (2 * π * Complex.I * u * ((j - k : ℤ))) := by
    intro v
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, map_sum,
      mul_comm (∑ _ ∈ _, _), Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_natCast]
    push_cast
    ring
  simp_rw [h1]
  rw [intervalIntegral.integral_finsetSum fun j _ ↦
    (continuous_finsetSum _ fun k _ ↦ by fun_prop).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun k _ ↦
    (by fun_prop : Continuous _).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_mul_const, integral_exp_eq_sinc (by norm_num)]
  congr 1
  push_cast
  rw [show 2 * π * (1 / 2) * (x - ((j : ℝ) - k)) = π * (x - (j - k)) by ring]
  ring

private theorem norm_sum_sum_pulse_le (N : ℕ) :
    ‖∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, (sinc (π * (x - ((j - k : ℤ)))) : ℂ) *
        Complex.exp (2 * π * Complex.I * u * ((j - k : ℤ)))‖ ≤ N := by
  have h0 := sum_sum_pulse 0 u N
  have h1 : ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, (sinc (π * (0 - ((j - k : ℤ)))) : ℂ) *
      Complex.exp (2 * π * Complex.I * u * ((j - k : ℤ))) = N := by
    rw [Finset.sum_congr rfl fun j hj ↦ Finset.sum_eq_single_of_mem j hj fun k _ hk ↦ ?_]
    · simp
    · have h : ((0 : ℝ) - ((j - k : ℤ))) ≠ 0 := by
        rw [zero_sub, neg_ne_zero]
        exact_mod_cast (by omega : (j : ℤ) - k ≠ 0)
      rw [sinc_of_ne_zero (mul_ne_zero pi_ne_zero h), zero_sub, mul_neg, sin_neg, mul_comm π,
        sin_int_mul_pi]
      simp
  rw [h1] at h0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at h0
  rw [intervalIntegral.integral_ofReal] at h0
  have h2 : (N : ℝ) = ∫ v in (-(1 / 2) : ℝ)..(1 / 2),
      ‖∑ j ∈ Finset.range N, Complex.exp (2 * π * Complex.I * (u - v) * j)‖ ^ 2 := by
    exact_mod_cast h0
  rw [sum_sum_pulse, h2]
  refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans_eq ?_
  refine intervalIntegral.integral_congr fun v _ ↦ ?_
  have h3 := norm_exp_two_pi (v * x)
  push_cast at h3
  rw [← mul_assoc] at h3
  simp only [norm_mul, h3, one_mul, Complex.norm_real, norm_pow, norm_norm]

/-- The symmetric partial sums of the series of pulses of a complex exponential are bounded,
uniformly in the frequency. -/
theorem norm_sum_sinc_mul_exp_le (M : ℕ) :
    ‖∑ n ∈ Finset.Icc (-(M : ℤ)) M,
      (sinc (π * (x - n)) : ℂ) * Complex.exp (2 * π * Complex.I * u * n)‖ ≤ 3 + 2 * |x| := by
  set g : ℤ → ℂ := fun n ↦ (sinc (π * (x - n)) : ℂ) * Complex.exp (2 * π * Complex.I * u * n)
    with hg
  have h1 := norm_mul_sum_sub_le (g := g) (abs_mul_norm_pulse_le x u) M
  have h2 : ‖∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.Icc (-(m : ℤ)) m, g n‖ ≤ (M + 1 : ℕ) := by
    rw [← sum_sum_sub]
    exact norm_sum_sum_pulse_le x u (M + 1)
  have h3 := norm_le_norm_sub_add (((M + 1 : ℕ) : ℂ) * ∑ n ∈ Finset.Icc (-(M : ℤ)) M, g n)
    (∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.Icc (-(m : ℤ)) m, g n)
  rw [norm_mul, Complex.norm_natCast] at h3
  have hM : (0 : ℝ) < (M + 1 : ℕ) := by positivity
  refine le_of_mul_le_mul_left (h3.trans ((add_le_add h1 h2).trans ?_)) hM
  push_cast
  nlinarith [abs_nonneg x, (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]

/-- Multiplication of a partial sum by `1 + z`, summed by parts. -/
private theorem one_add_mul_sum {q : ℤ → ℂ} {z : ℂ} (hq : ∀ n, q (n + 1) = q n * z) (c : ℤ → ℂ)
    (M : ℕ) :
    (1 + z) * ∑ n ∈ Finset.Icc (-(M : ℤ)) M, c n * q n =
      ∑ n ∈ Finset.Icc (-(M : ℤ)) M, (c n + c (n - 1)) * q n + c M * q (M + 1) -
        c (-M - 1) * q (-M) := by
  induction M with
  | zero =>
    have := hq 0
    simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, this]
    ring
  | succ M ih =>
    rw [sum_Icc_succ, sum_Icc_succ, mul_add, mul_add, ih]
    have h1 := hq (M + 1)
    have h2 := hq (-(M + 1))
    rw [show -((M : ℤ) + 1) + 1 = -M by ring] at h2
    push_cast
    rw [h1, h2, show (M : ℤ) + 1 - 1 = M by ring, show -(M : ℤ) - 1 = -(M + 1) by ring]
    ring

private theorem summable_sinc_mul_sinc (y : ℝ) :
    Summable fun n : ℤ ↦ sinc (π * (x - n)) * sinc (π * (y - n)) := by
  have h := (hasSum_sinc_mul_sinc (W := 1 / 2) (by norm_num) x y).summable
  simpa using h

/-- Consecutive pulses nearly cancel: the sums `sinc (π (x - n)) + sinc (π (x + 1 - n))` are
absolutely summable. -/
private theorem summable_sinc_add_sinc :
    Summable fun n : ℤ ↦ sinc (π * (x - n)) + sinc (π * (x + 1 - n)) := by
  have key : ∀ n : ℤ, sin (π * (x - n)) * (sinc (π * (x - n)) + sinc (π * (x + 1 - n))) =
      -(π * (sinc (π * (x - n)) * sinc (π * (x + 1 - n)))) := by
    intro n
    have e : ∀ y : ℝ, sin y = y * sinc y := fun y ↦ by
      by_cases hy : y = 0
      · simp [hy]
      · rw [sinc_of_ne_zero hy]; field_simp
    have h1 := e (π * (x - n))
    have h2 := e (π * (x + 1 - n))
    rw [show π * (x + 1 - n) = π * (x - n) + π by ring, sin_add_pi] at h2
    rw [show π * (x + 1 - n) = π * (x - n) + π by ring]
    linear_combination (sinc (π * (x - n) + π) - 0) * h1 - sinc (π * (x - n)) * h2
  by_cases hx : sin (π * x) = 0
  · obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 hx
    have hk' : x = k := by
      have := pi_ne_zero
      rw [mul_comm] at hk
      exact (mul_left_cancel₀ this hk).symm
    refine summable_of_ne_finset_zero (s := {k, k + 1}) fun n hn ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    have h1 : ∀ j : ℤ, j ≠ 0 → sinc (π * j) = 0 := fun j hj ↦ by
      rw [sinc_of_ne_zero (mul_ne_zero pi_ne_zero (by exact_mod_cast hj)), mul_comm,
        sin_int_mul_pi, zero_div]
    have h2 := h1 (k - n) (by omega)
    have h3 := h1 (k + 1 - n) (by omega)
    push_cast at h2 h3
    rw [hk', h2, h3, add_zero]
  · have h := ((summable_sinc_mul_sinc x (x + 1)).abs.mul_left (π / |sin (π * x)|))
    refine Summable.of_norm (h.congr fun n ↦ ?_)
    have h1 := congrArg abs (key n)
    have h2 : |sin (π * (x - n))| = |sin (π * x)| := by
      rw [show π * (x - n) = π * x - n * π by ring, sin_sub_int_mul_pi, abs_mul, abs_neg_one_zpow,
        one_mul]
    rw [abs_mul, h2, abs_neg, abs_mul, abs_of_pos pi_pos] at h1
    have h3 : |sin (π * x)| ≠ 0 := abs_ne_zero.2 hx
    rw [Real.norm_eq_abs, div_mul_eq_mul_div, ← h1]
    field_simp

private theorem tendsto_sinc_zero {s : ℕ → ℤ} (hs : Function.Injective s) :
    Tendsto (fun M : ℕ ↦ (sinc (π * (x - s M)) : ℂ)) atTop (𝓝 0) := by
  have h1 := (summable_sinc_mul_sinc x x).tendsto_cofinite_zero.comp hs.tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at h1
  have h2 := h1.sqrt
  rw [sqrt_zero] at h2
  refine tendsto_zero_iff_norm_tendsto_zero.2 (h2.congr fun M ↦ ?_)
  simp only [Function.comp_apply]
  rw [sqrt_mul_self_eq_abs, Complex.norm_real, Real.norm_eq_abs]

/-- Fourier series of `(1 + e^{2πiv}) e^{2πivx}` on `[-1/2, 1/2]`, which vanishes at both ends. -/
private theorem hasSum_sinc_add_sinc_mul_exp (hu : |u| < 1 / 2) :
    HasSum (fun n : ℤ ↦ ((sinc (π * (x - n)) : ℂ) + (sinc (π * (x + 1 - n)) : ℂ)) *
        Complex.exp (2 * π * Complex.I * u * n))
      ((1 + Complex.exp (2 * π * Complex.I * u)) * Complex.exp (2 * π * Complex.I * u * x)) := by
  set G : ℝ → ℂ := fun v ↦
    (1 + Complex.exp (2 * π * Complex.I * v)) * Complex.exp (2 * π * Complex.I * v * x) with hG
  have hGc : Continuous G := by fun_prop
  have h0 : G (-(1 / 2)) = G (-(1 / 2) + 1) := by
    have e1 : Complex.exp (2 * π * Complex.I * (-(1 / 2) : ℝ)) = -1 := by
      rw [show (2 * π * Complex.I * (-(1 / 2) : ℝ) : ℂ) = -(π * Complex.I) by push_cast; ring,
        Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    have e2 : Complex.exp (2 * π * Complex.I * (-(1 / 2) + 1 : ℝ)) = -1 := by
      rw [show (2 * π * Complex.I * (-(1 / 2) + 1 : ℝ) : ℂ) = π * Complex.I by push_cast; ring,
        Complex.exp_pi_mul_I]
    simp only [hG, e1, e2]
    ring
  set f : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨AddCircle.liftIco 1 (-(1 / 2)) G, AddCircle.liftIco_continuous h0 hGc.continuousOn⟩ with hf
  have hcoeff : ∀ n : ℤ, fourierCoeff f n =
      (sinc (π * (x - n)) : ℂ) + (sinc (π * (x + 1 - n)) : ℂ) := by
    intro n
    have h1 : fourierCoeff f n = fourierCoeffOn (lt_add_of_pos_right (-(1 / 2) : ℝ) one_pos) G n :=
      fourierCoeff_liftIco_eq G n
    rw [h1, fourierCoeffOn_eq_integral, show (-(1 / 2) + 1 : ℝ) = 1 / 2 by norm_num]
    have h2 : ∀ v : ℝ, (fourier (-n) (v : AddCircle ((1 / 2 : ℝ) - -(1 / 2)))) • G v =
        Complex.exp (2 * π * Complex.I * v * (x - n : ℝ)) +
          Complex.exp (2 * π * Complex.I * v * (x + 1 - n : ℝ)) := by
      intro v
      rw [fourier_coe_apply, smul_eq_mul, hG]
      simp only
      rw [add_mul, one_mul, mul_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 2 <;> · push_cast; ring
    simp_rw [h2]
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), integral_exp_eq_sinc (by norm_num),
      integral_exp_eq_sinc (by norm_num), show 2 * π * (1 / 2) * (x - n) = π * (x - n) by ring,
      show 2 * π * (1 / 2) * (x + 1 - n) = π * (x + 1 - n) by ring, Complex.real_smul]
    push_cast
    ring
  have hsum : Summable (fourierCoeff f) := by
    have h := Complex.summable_ofReal.2 (summable_sinc_add_sinc x)
    refine h.congr fun n ↦ ?_
    rw [hcoeff]
    push_cast
    rfl
  have h := has_pointwise_sum_fourier_series_of_summable hsum (u : AddCircle (1 : ℝ))
  have hu' := abs_lt.1 hu
  have hval : f (u : AddCircle (1 : ℝ)) = G u :=
    AddCircle.liftIco_coe_apply (f := G) (show u ∈ Set.Ico (-(1 / 2) : ℝ) (-(1 / 2) + 1) from
      ⟨hu'.1.le, by linarith [hu'.2]⟩)
  rw [hval] at h
  refine h.congr_fun fun n ↦ ?_
  rw [hcoeff, fourier_coe_apply, smul_eq_mul]
  congr 2
  push_cast
  ring

private theorem one_add_exp_ne_zero (hu : |u| < 1 / 2) :
    1 + Complex.exp (2 * π * Complex.I * u) ≠ 0 := by
  intro h
  have h1 : Complex.exp ((2 * π * u : ℝ) * Complex.I) = -1 := by
    rw [show ((2 * π * u : ℝ) * Complex.I : ℂ) = 2 * π * Complex.I * u by push_cast; ring]
    linear_combination h
  have h2 := congrArg Complex.re h1
  rw [Complex.exp_ofReal_mul_I_re, Complex.neg_re, Complex.one_re] at h2
  have h3 : 0 < cos (π * u) := by
    have := abs_lt.1 hu
    exact cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
  rw [show 2 * π * u = 2 * (π * u) by ring, cos_two_mul] at h2
  nlinarith

private theorem tendsto_sum_Icc_of_hasSum {g : ℤ → ℂ} {a : ℂ} (h : HasSum g a) :
    Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M, g n) atTop (𝓝 a) := by
  refine h.comp (tendsto_atTop_finset_of_monotone (fun a b hab ↦ ?_) fun n ↦ ⟨n.natAbs, ?_⟩)
  · exact Finset.Icc_subset_Icc (by omega) (by omega)
  · rw [Finset.mem_Icc]; omega

/-- For `|u| < 1/2`, `∑_{|n| ≤ M} sinc (π (x - n)) e^{2πiun} → e^{2πiux}`. -/
theorem tendsto_sum_sinc_mul_exp (hu : |u| < 1 / 2) :
    Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M,
        (sinc (π * (x - n)) : ℂ) * Complex.exp (2 * π * Complex.I * u * n)) atTop
      (𝓝 (Complex.exp (2 * π * Complex.I * u * x))) := by
  have hz := one_add_exp_ne_zero u hu
  set z := Complex.exp (2 * π * Complex.I * u) with hz'
  set q : ℤ → ℂ := fun n ↦ Complex.exp (2 * π * Complex.I * u * n) with hq'
  have hq : ∀ n, q (n + 1) = q n * z := fun n ↦ by
    rw [hq', hz', ← Complex.exp_add]
    push_cast
    ring_nf
  have hqn : ∀ n, ‖q n‖ = 1 := fun n ↦ by
    have := norm_exp_two_pi (u * n)
    push_cast at this
    rwa [← mul_assoc] at this
  have hb : ∀ {s r : ℕ → ℤ}, Function.Injective s →
      Tendsto (fun M : ℕ ↦ (sinc (π * (x - s M)) : ℂ) * q (r M)) atTop (𝓝 0) := by
    intro s r hs
    have h := tendsto_zero_iff_norm_tendsto_zero.1 (tendsto_sinc_zero x hs)
    refine tendsto_zero_iff_norm_tendsto_zero.2 (h.congr fun M ↦ ?_)
    rw [norm_mul, hqn, mul_one]
  have h1 := tendsto_sum_Icc_of_hasSum (hasSum_sinc_add_sinc_mul_exp x u hu)
  have h2 := hb (s := fun M ↦ M) (r := fun M ↦ M + 1) Nat.cast_injective
  have h3 := hb (s := fun M ↦ -M - 1) (r := fun M ↦ -M) fun a b h ↦ by simpa using h
  have h4 := ((h1.add h2).sub h3).const_mul (1 + z)⁻¹
  rw [add_zero, sub_zero, inv_mul_cancel_left₀ hz] at h4
  refine h4.congr fun M ↦ ?_
  rw [inv_mul_eq_iff_eq_mul₀ hz, one_add_mul_sum hq (fun n : ℤ ↦ (sinc (π * (x - n)) : ℂ))]
  congr 2
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 3
  push_cast
  ring_nf

end PartialSums

section ComplexMeasure

/-- The total variation of a complex measure is finite. -/
theorem isFiniteMeasure_variation {α : Type*} [MeasurableSpace α] (m : ComplexMeasure α) :
    IsFiniteMeasure m.variation := by
  have h : m.variation ≤ SignedMeasure.totalVariation (ComplexMeasure.re m) +
      SignedMeasure.totalVariation (ComplexMeasure.im m) := by
    refine VectorMeasure.variation_le_of_forall_eNorm_le fun s _ ↦ ?_
    rw [add_apply]
    refine le_trans ?_ (add_le_add (SignedMeasure.eNorm_le_totalVariation _ s)
      (SignedMeasure.eNorm_le_totalVariation _ s))
    simp only [ComplexMeasure.re_apply, ComplexMeasure.im_apply, ← ofReal_norm]
    rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (Complex.norm_le_abs_re_add_abs_im _)
  have : IsFiniteMeasure (SignedMeasure.totalVariation (ComplexMeasure.re m) +
      SignedMeasure.totalVariation (ComplexMeasure.im m)) := by
    unfold SignedMeasure.totalVariation
    infer_instance
  exact isFiniteMeasure_of_le _ h

/-- The integral against the complex measure of density `F` with respect to `μ` is the integral of
the product with `F`. -/
theorem integral_withDensityᵥ_mul {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → ℂ}
    (hF : Integrable F μ) {g : α → ℂ} (hg : Integrable g (μ.withDensityᵥ F).variation) :
    ∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℂ; μ.withDensityᵥ F] = ∫ x, g x * F x ∂μ := by
  have hvar := Measure.variation_withDensityᵥ hF
  have hFm : AEMeasurable (fun x ↦ ‖F x‖ₑ) μ := hF.aestronglyMeasurable.eNorm
  have hfin : IsFiniteMeasure (μ.withDensityᵥ F).variation := isFiniteMeasure_variation _
  -- products with `F`
  have hae : ∀ {f g : α → ℂ}, f =ᵐ[(μ.withDensityᵥ F).variation] g →
      (fun x ↦ f x * F x) =ᵐ[μ] fun x ↦ g x * F x := by
    intro f g h
    rw [hvar] at h
    filter_upwards [(ae_withDensity_iff' hFm).1 h] with x hx
    by_cases h0 : F x = 0
    · simp [h0]
    · rw [hx (by simpa using h0)]
  have hint : ∀ {f : α → ℂ}, Integrable f (μ.withDensityᵥ F).variation →
      Integrable (fun x ↦ f x * F x) μ ∧
        ∫ x, ‖f x * F x‖ ∂μ = ∫ x, ‖f x‖ ∂(μ.withDensityᵥ F).variation := by
    intro f hf
    have h1 : Integrable (fun x ↦ (‖F x‖ₑ).toReal • f x) μ := by
      rw [hvar] at hf
      exact (integrable_withDensity_iff_integrable_smul₀' hFm
        (ae_of_all _ fun x ↦ eNorm_lt_top)).1 hf
    simp only [toReal_eNorm, Complex.real_smul] at h1
    have h2 : ∀ x, F x * (‖F x‖⁻¹ : ℝ) * (‖F x‖ * f x) = f x * F x := fun x ↦ by
      by_cases h0 : F x = 0
      · simp [h0]
      · have : (‖F x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
        push_cast
        field_simp
    refine ⟨?_, ?_⟩
    · refine h1.mono (((hF.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable
          hF.aestronglyMeasurable.norm.inv₀)).mul h1.aestronglyMeasurable).congr
          (ae_of_all _ h2)) (ae_of_all _ fun x ↦ ?_)
      simp [mul_comm]
    · rw [hvar, integral_withDensity_eq_integral_toReal_smul₀ hFm
        (ae_of_all _ fun x ↦ eNorm_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp [mul_comm]
  refine Integrable.induction (fun g : α → ℂ ↦
    ∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℂ; μ.withDensityᵥ F] = ∫ x, g x * F x ∂μ)
    (fun c s hs _ ↦ ?_) (fun f g _ hf hg h1 h2 ↦ ?_) ?_ (fun f g hfg _ h ↦ ?_) hg
  · rw [VectorMeasure.integral_indicator_const c hs, ContinuousLinearMap.mul_apply',
      withDensityᵥ_apply hF hs, ← integral_const_mul, ← integral_indicator hs]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ s <;> simp [hx]
  · simp only [Pi.add_apply, add_mul]
    rw [VectorMeasure.integral_fun_add hf hg, h1, h2, integral_add (hint hf).1 (hint hg).1]
  · refine isClosed_eq VectorMeasure.continuous_integral
      (LipschitzWith.mk_one fun f g ↦ ?_).continuous
    have h1 := L1.integrable_coeFn f
    have h2 := L1.integrable_coeFn g
    rw [dist_eq_norm, ← integral_sub (hint h1).1 (hint h2).1, L1.dist_eq_integral_dist]
    simp_rw [← sub_mul, dist_eq_norm]
    exact (norm_integral_le_integral_norm _).trans_eq (hint (h1.sub h2)).2
  · rw [← VectorMeasure.integral_congr_ae hfg, h]
    exact integral_congr_ae (hae hfg)

/-- `f` contains only frequencies below `W`: `f(t) = ∫ e^{2πiνt} dm(ν)` for a complex measure `m`
(which has a finite total variation) without mass outside the open band `(-W, W)`. -/
def HasFrequenciesBelow (W : ℝ) (f : ℝ → ℂ) : Prop :=
  ∃ m : ComplexMeasure ℝ, m.variation (Set.Ioo (-W) W)ᶜ = 0 ∧
    ∀ t, f t = ∫ᵛ ν, Complex.exp (2 * π * Complex.I * ν * t) ∂[ContinuousLinearMap.mul ℝ ℂ; m]

variable {W : ℝ}

private theorem integrable_exp (m : ComplexMeasure ℝ) (t : ℝ) :
    m.Integrable fun ν : ℝ ↦ Complex.exp (2 * π * Complex.I * ν * t) := by
  have := isFiniteMeasure_variation m
  refine Integrable.of_bound (C := 1) (Continuous.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun ν ↦ ?_)
  have h := norm_exp_two_pi (ν * t)
  push_cast at h
  rw [← mul_assoc] at h
  exact h.le

/-- **The sampling theorem for a spectrum that is a complex measure.** If `f` contains only
frequencies below `W`, then `∑_{|n| ≤ M} f(n / 2W) sinc (π (2Wt - n)) → f(t)` for every `t`.

Proof: the partial sum is the integral over the frequencies of the partial sum for one exponential;
these are bounded uniformly and converge inside the band, so the dominated convergence theorem
applies to the total variation of the measure. -/
theorem HasFrequenciesBelow.tendsto_sum_sinc (hW : 0 < W) {f : ℝ → ℂ}
    (hf : HasFrequenciesBelow W f) (t : ℝ) :
    Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M,
      f (n / (2 * W)) * (sinc (π * (2 * W * t - n)) : ℂ)) atTop (𝓝 (f t)) := by
  obtain ⟨m, hm, hf⟩ := hf
  have hfin := isFiniteMeasure_variation m
  have hWc : (W : ℂ) ≠ 0 := by exact_mod_cast hW.ne'
  set B := ContinuousLinearMap.mul ℝ ℂ with hB
  -- the partial sum as an integral over the frequencies
  set S : ℕ → ℝ → ℂ := fun M ν ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M,
    (sinc (π * (2 * W * t - n)) : ℂ) * Complex.exp (2 * π * Complex.I * (ν / (2 * W) : ℝ) * n)
    with hS
  have hSc : ∀ M, Continuous (S M) := fun M ↦ by fun_prop
  have hSb : ∀ M ν, ‖S M ν‖ ≤ 3 + 2 * |2 * W * t| := fun M ν ↦
    norm_sum_sinc_mul_exp_le (2 * W * t) (ν / (2 * W)) M
  have hSi : ∀ M, m.Integrable (S M) := fun M ↦
    Integrable.of_bound (hSc M).aestronglyMeasurable _ (ae_of_all _ (hSb M))
  have hterm : ∀ (n : ℤ) (ν : ℝ), (sinc (π * (2 * W * t - n)) : ℂ) *
      Complex.exp (2 * π * Complex.I * (ν / (2 * W) : ℝ) * n) =
      sinc (π * (2 * W * t - n)) • Complex.exp (2 * π * Complex.I * ν * (n / (2 * W) : ℝ)) := by
    intro n ν
    rw [Complex.real_smul]
    congr 2
    push_cast
    ring
  have h1 : ∀ M : ℕ, ∑ n ∈ Finset.Icc (-(M : ℤ)) M,
      f (n / (2 * W)) * (sinc (π * (2 * W * t - n)) : ℂ) = ∫ᵛ ν, S M ν ∂[B; m] := by
    intro M
    rw [hS, VectorMeasure.integral_finsetSum]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp_rw [hterm n]
      rw [VectorMeasure.integral_fun_smul, hf, Complex.real_smul, mul_comm]
    · intro n _
      simp_rw [hterm n]
      exact (integrable_exp m _).fun_smul _
  simp_rw [h1, hf t]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h2 : Tendsto (fun M : ℕ ↦ ‖B‖ * ∫ ν, ‖S M ν - Complex.exp (2 * π * Complex.I * ν * t)‖
      ∂m.variation) atTop (𝓝 0) := by
    have h3 : Tendsto (fun M : ℕ ↦ ∫ ν, ‖S M ν - Complex.exp (2 * π * Complex.I * ν * t)‖
        ∂m.variation) atTop (𝓝 (∫ _, 0 ∂m.variation)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ 3 + 2 * |2 * W * t| + 1)
        (fun M ↦ (Continuous.aestronglyMeasurable (by fun_prop))) (integrable_const _)
        (fun M ↦ ae_of_all _ fun ν ↦ ?_) ?_
      · rw [norm_norm]
        have h := norm_exp_two_pi (ν * t)
        push_cast at h
        rw [← mul_assoc] at h
        exact (norm_sub_le _ _).trans (add_le_add (hSb M ν) h.le)
      · filter_upwards [mem_ae_iff.2 hm] with ν hν
        have hν' : |ν / (2 * W)| < 1 / 2 := by
          rw [abs_div, abs_of_pos (by positivity : 0 < 2 * W), div_lt_iff₀ (by positivity)]
          linarith [abs_lt.2 hν]
        have h := tendsto_iff_norm_sub_tendsto_zero.1
          (tendsto_sum_sinc_mul_exp (2 * W * t) (ν / (2 * W)) hν')
        refine h.congr fun M ↦ ?_
        rw [hS]
        congr 3
        push_cast
        field_simp
    rw [integral_zero] at h3
    simpa using h3.const_mul ‖B‖
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun M ↦ ?_) h2
  rw [← VectorMeasure.integral_fun_sub (hSi M) (integrable_exp m t)]
  exact VectorMeasure.norm_integral_le_integral_norm

/-- Two functions that contain only frequencies below `W` and have the same samples at the points
`n / 2W` are equal. -/
theorem HasFrequenciesBelow.eq_of_sample_eq (hW : 0 < W) {f g : ℝ → ℂ}
    (hf : HasFrequenciesBelow W f) (hg : HasFrequenciesBelow W g)
    (hfg : ∀ n : ℤ, f (n / (2 * W)) = g (n / (2 * W))) : f = g := by
  ext t
  have h := hf.tendsto_sum_sinc hW t
  simp_rw [hfg] at h
  exact tendsto_nhds_unique h (hg.tendsto_sum_sinc hW t)

/-- The sum of two functions that contain only frequencies below `W`. -/
theorem HasFrequenciesBelow.add {f g : ℝ → ℂ} (hf : HasFrequenciesBelow W f)
    (hg : HasFrequenciesBelow W g) : HasFrequenciesBelow W fun t ↦ f t + g t := by
  obtain ⟨m, hm, hf⟩ := hf
  obtain ⟨m', hm', hg⟩ := hg
  refine ⟨m + m', ?_, fun t ↦ ?_⟩
  · refine le_antisymm ((VectorMeasure.variation_add_le _).trans_eq ?_) zero_le
    simp [hm, hm']
  · rw [VectorMeasure.integral_add_vectorMeasure (integrable_exp m t) (integrable_exp m' t),
      ← hf, ← hg]

/-- A function `f(t) = ∫ F(ν) e^{2πiνt} dμ(ν)`, with `F` integrable for a measure `μ` without mass
outside `(-W, W)`, contains only frequencies below `W`. -/
theorem hasFrequenciesBelow_of_integrable {μ : Measure ℝ} (hμ : μ (Set.Ioo (-W) W)ᶜ = 0)
    {F : ℝ → ℂ} (hF : Integrable F μ) :
    HasFrequenciesBelow W fun t ↦ ∫ ν, F ν * Complex.exp (2 * π * Complex.I * ν * t) ∂μ := by
  refine ⟨μ.withDensityᵥ F, ?_, fun t ↦ ?_⟩
  · rw [Measure.variation_withDensityᵥ hF]
    exact withDensity_absolutelyContinuous _ _ hμ
  · rw [integral_withDensityᵥ_mul hF (integrable_exp _ t)]
    simp_rw [mul_comm]

/-- A function with a square integrable spectrum on `[-W, W]` contains only frequencies below `W`:
the end points have no mass for the measure of density `F`. -/
theorem IsBandLimited.hasFrequenciesBelow (hW : 0 ≤ W) {f : ℝ → ℂ} (hf : IsBandLimited W f) :
    HasFrequenciesBelow W f := by
  obtain ⟨F, hF, rfl⟩ := hf
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (-W) W)) := ⟨by simp⟩
  have hI := hF.integrable one_le_two
  rw [← restrict_Ioo_eq_restrict_Ioc] at hI
  convert! hasFrequenciesBelow_of_integrable (W := W) ?_ hI using 1
  · ext t
    rw [bandLimitedOfSpectrum, intervalIntegral.integral_of_le (by linarith),
      restrict_Ioo_eq_restrict_Ioc]
  · rw [Measure.restrict_apply measurableSet_Ioo.compl, Set.compl_inter_self, measure_empty]

/-- The exponential `c e^{2πiνt}` with `|ν| < W`: its spectrum is the mass `c` at `ν`. -/
theorem hasFrequenciesBelow_const_mul_exp {ν : ℝ} (hν : |ν| < W) (c : ℂ) :
    HasFrequenciesBelow W fun t ↦ c * Complex.exp (2 * π * Complex.I * ν * t) := by
  refine ⟨VectorMeasure.dirac ν c, ?_, fun t ↦ ?_⟩
  · rw [VectorMeasure.variation_dirac, smul_apply, Measure.dirac_apply' _
      measurableSet_Ioo.compl, Set.indicator_of_notMem, smul_zero]
    exact fun h ↦ h (abs_lt.1 hν)
  · rw [VectorMeasure.integral_dirac, ContinuousLinearMap.mul_apply']
    exact mul_comm _ _

/-- The sinusoid `a sin (2πνt + θ)` of frequency below `W`: its spectrum has two masses, at `ν` and
`-ν`. -/
theorem hasFrequenciesBelow_sin {ν : ℝ} (hν : |ν| < W) (a θ : ℝ) :
    HasFrequenciesBelow W fun t ↦ ((a * sin (2 * π * ν * t + θ) : ℝ) : ℂ) := by
  have h := (hasFrequenciesBelow_const_mul_exp hν
    (-(a * Complex.I / 2) * Complex.exp (θ * Complex.I))).add
    (hasFrequenciesBelow_const_mul_exp (ν := -ν) (by rwa [abs_neg])
      (a * Complex.I / 2 * Complex.exp (-(θ * Complex.I))))
  have e : ∀ a b c : ℂ, a * b * c = a * (b * c) := mul_assoc
  convert! h using 2 with t
  rw [e (-(a * Complex.I / 2)), e (a * Complex.I / 2), ← Complex.exp_add, ← Complex.exp_add]
  push_cast
  rw [Complex.sin, show θ * Complex.I + 2 * π * Complex.I * ν * t =
    (2 * π * ν * t + θ) * Complex.I by ring, show -(θ * Complex.I) + 2 * π * Complex.I * -ν * t =
    -(2 * π * ν * t + θ) * Complex.I by ring]
  ring

/-- A function whose spectrum on `[-W, W]` is square integrable tends to `0` at infinity. -/
theorem IsBandLimited.tendsto_zero (hW : 0 ≤ W) {f : ℝ → ℂ} (hf : IsBandLimited W f) :
    Tendsto f (cocompact ℝ) (𝓝 0) := by
  obtain ⟨F, hF, rfl⟩ := hf
  have h1 := (Real.tendsto_integral_exp_smul_cocompact ((Set.Ioc (-W) W).indicator F)).comp
    (Homeomorph.neg ℝ).isClosedEmbedding.tendsto_cocompact
  refine h1.congr fun t ↦ ?_
  rw [bandLimitedOfSpectrum, intervalIntegral.integral_of_le (by linarith),
    ← integral_indicator measurableSet_Ioc]
  simp only [Function.comp_apply, Homeomorph.coe_neg]
  congr 1
  ext ν
  by_cases hν : ν ∈ Set.Ioc (-W) W
  · rw [Set.indicator_of_mem hν, Set.indicator_of_mem hν, Circle.smul_def,
      Real.fourierChar_apply, smul_eq_mul, mul_comm]
    congr 2
    push_cast
    ring
  · simp [Set.indicator_of_notMem hν]

/-- A sinusoid has no square integrable spectrum, whatever its frequency, since it does not tend to
`0` at infinity. -/
theorem not_isBandLimited_sin (hW : 0 ≤ W) {ν a : ℝ} (hν : ν ≠ 0) (ha : a ≠ 0) (θ : ℝ) :
    ¬ IsBandLimited W fun t ↦ ((a * sin (2 * π * ν * t + θ) : ℝ) : ℂ) := by
  intro h
  have h1 := h.tendsto_zero hW
  have h2 : Tendsto (fun n : ℕ ↦ (n + (π / 2 - θ) / (2 * π)) * ν⁻¹) atTop (cocompact ℝ) := by
    have h3 : Tendsto (fun n : ℕ ↦ (n : ℝ) + (π / 2 - θ) / (2 * π)) atTop (cocompact ℝ) :=
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).mono_right atTop_le_cocompact
    exact (Homeomorph.mulRight₀ ν⁻¹ (inv_ne_zero hν)).isClosedEmbedding.tendsto_cocompact.comp h3
  have h4 := h1.comp h2
  have h5 : ∀ n : ℕ, sin (2 * π * ν * ((n + (π / 2 - θ) / (2 * π)) * ν⁻¹) + θ) = 1 := fun n ↦ by
    rw [show 2 * π * ν * ((n + (π / 2 - θ) / (2 * π)) * ν⁻¹) + θ = π / 2 + n * (2 * π) by
      field_simp; ring, sin_add_nat_mul_two_pi, sin_pi_div_two]
  have h6 := tendsto_nhds_unique (h4.congr fun n ↦ by
    simp only [Function.comp_apply, h5, mul_one]; rfl) tendsto_const_nhds
  exact ha (by exact_mod_cast h6.symm)

/-- The sinusoid `sin (2πWt)`, of frequency `W`, vanishes at every point `n / 2W`. -/
theorem sin_two_pi_mul_sample (hW : W ≠ 0) (n : ℤ) : sin (2 * π * W * (n / (2 * W))) = 0 := by
  rw [show 2 * π * W * (n / (2 * W)) = n * π by field_simp, sin_int_mul_pi]

/-- The sinusoid `sin (2πWt)`, at the edge of the band, is not determined by its samples, so it is
not among the functions that contain only frequencies below `W`: the end points of the band cannot
be allowed to have mass. -/
theorem not_hasFrequenciesBelow_sin_two_pi_mul (hW : 0 < W) :
    ¬ HasFrequenciesBelow W fun t ↦ (sin (2 * π * W * t) : ℂ) := by
  intro h
  have h0 : HasFrequenciesBelow W fun _ ↦ 0 := by
    simpa using hasFrequenciesBelow_const_mul_exp (W := W) (ν := 0) (by simpa using hW) 0
  have h1 := congrFun (h.eq_of_sample_eq hW h0 fun n ↦ by
    have := sin_two_pi_mul_sample hW.ne' n
    exact_mod_cast this) (1 / (4 * W))
  have h2 : sin (2 * π * W * (1 / (4 * W))) = 0 := by exact_mod_cast h1
  rw [show 2 * π * W * (1 / (4 * W)) = π / 2 by field_simp; norm_num, sin_pi_div_two] at h2
  exact one_ne_zero h2

end ComplexMeasure

end InformationTheory
