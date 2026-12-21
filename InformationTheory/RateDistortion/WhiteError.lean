module

public import InformationTheory.MutualInfo.Basic
public import InformationTheory.EntropyPower.GaussianMixture

/-! # The largest equivocation for a given mean square error

Let `x` be a block of `n` samples and `y` a recovered block, the joint law having the density
`j(x, y)` with respect to `dx ν(dy)`, for any `σ`-finite measure `ν`. When the average of
`∑ᵢ (xᵢ - yᵢ)²` is `n N`, the entropy of `x` when `y` is known is at most `(n/2) log 2πeN`: by
Gibbs's inequality it is at most `-∫∫ j(x, y) log φ_N(x - y)`, with `φ_N` the density of white
Gaussian noise of power `N`. The bound is attained when `x - y` is white Gaussian noise of power `N`
independent of `y`.

## Main statements

* `InformationTheory.condDiffEntropy_le_of_sum_sq_error`
* `InformationTheory.integral_and_condDiffEntropy_whiteError`
* `InformationTheory.isProbDensity_whiteError`, `InformationTheory.integrable_negMulLog_whiteError`
-/

@[expose] public section

open MeasureTheory Real

namespace InformationTheory

variable {n : ℕ}

/-- For a joint density `j(x, y)` with respect to `dx ν(dy)` with `∫∫ j ∑ᵢ (xᵢ - yᵢ)² = n N`, the
entropy of `x` when `y` is known is at most `(n/2) log 2πeN`. -/
theorem condDiffEntropy_le_of_sum_sq_error (hn : 0 < n) {ν : Measure (Fin n → ℝ)} [SigmaFinite ν]
    {j : (Fin n → ℝ) × (Fin n → ℝ) → ℝ} (hj : IsProbDensity j (volume.prod ν))
    (hint : Integrable (fun z ↦ negMulLog (j z)) (volume.prod ν))
    (hint₂ : Integrable (fun y ↦ negMulLog (densitySnd j volume y)) ν) {N : ℝ} (hN : 0 < N)
    (herr : ∫ z, j z * ∑ i, (z.1 i - z.2 i) ^ 2 ∂(volume.prod ν) = n * N) :
    condDiffEntropy (fun z ↦ j z.swap) ν volume ≤ n / 2 * log (2 * π * exp 1 * N) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set q := densitySnd j volume with hq
  have hqd : IsProbDensity q ν := hj.densitySnd
  have hφd := isProbDensity_whiteNoiseDensity (n := n) hN
  -- the density of white Gaussian error, with the same output law
  set g : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun z ↦ whiteNoiseDensity N (z.1 - z.2) * q z.2 with hg
  obtain ⟨hgi, hg1⟩ := integrable_and_integral_mixture (ρ := ν) (σ := fun y ↦ y) measurable_id
    (measurable_whiteNoiseDensity N) hφd.2.1 hqd.2.1
  have hgd : IsProbDensity g (volume.prod ν) := by
    refine ⟨fun z ↦ mul_nonneg (whiteNoiseDensity_pos hN _).le (hqd.1 _), hgi, ?_⟩
    rw [hg, integral_prod _ hgi, hg1, hφd.2.2, hqd.2.2, one_mul]
  have h0 : ∀ᵐ z ∂volume.prod ν, g z = 0 → j z = 0 := by
    filter_upwards [hj.ae_densitySnd_eq_zero] with z hz h
    exact hz ((mul_eq_zero.1 h).resolve_left (whiteNoiseDensity_pos hN _).ne')
  have hei : Integrable (fun z ↦ j z * ∑ i, (z.1 i - z.2 i) ^ 2) (volume.prod ν) := by
    by_contra h
    rw [integral_undef h] at herr
    exact (mul_pos hn' hN).ne herr
  have hlog : (fun z ↦ j z * log (g z)) =ᵐ[volume.prod ν] fun z ↦
      (-(n / 2 * log (2 * π * N))) * j z - (2 * N)⁻¹ * (j z * ∑ i, (z.1 i - z.2 i) ^ 2) +
        j z * log (q z.2) := by
    filter_upwards [hj.ae_densitySnd_eq_zero] with z hz
    by_cases h : j z = 0
    · simp [h]
    · rw [hg]
      simp only
      rw [log_mul (whiteNoiseDensity_pos hN _).ne' (mt hz h), log_whiteNoiseDensity hN]
      simp only [Pi.sub_apply]
      ring
  have hi1 : Integrable (fun z ↦ (-(n / 2 * log (2 * π * N))) * j z -
      (2 * N)⁻¹ * (j z * ∑ i, (z.1 i - z.2 i) ^ 2)) (volume.prod ν) :=
    (hj.2.1.const_mul _).sub (hei.const_mul _)
  have hi2 := hj.integrable_mul_log_densitySnd hint₂
  have hgibbs := diffEntropy_le_neg_integral_mul_log hj hgd h0 hint ((hi1.add hi2).congr hlog.symm)
  rw [integral_congr_ae hlog, integral_add hi1 hi2,
    integral_sub (hj.2.1.const_mul _) (hei.const_mul _), integral_const_mul, integral_const_mul,
    herr, hj.2.2, hj.integral_mul_log_densitySnd hint₂] at hgibbs
  have hchain := diffEntropy_prod_eq_add_condDiffEntropy hj.swap hint.swap hint₂
  have hsw : diffEntropy (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ j z.swap) (ν.prod volume) =
      diffEntropy j (volume.prod ν) := integral_prod_swap fun z ↦ negMulLog (j z)
  rw [hsw] at hchain
  have hfs : densityFst (fun z ↦ j z.swap) volume = q := rfl
  rw [hfs] at hchain
  have hl : log (2 * π * exp 1 * N) = log (2 * π * N) + 1 := by
    rw [show 2 * π * exp 1 * N = 2 * π * N * exp 1 by ring, log_mul (by positivity) (by positivity),
      log_exp]
  have hc : (2 * N)⁻¹ * (n * N) = n / 2 := by field_simp
  rw [hc] at hgibbs
  rw [hl]
  linarith

section WhiteError

variable {ν : Measure (Fin n → ℝ)} [SigmaFinite ν] {g : (Fin n → ℝ) → ℝ} {N : ℝ}

/-- The joint density `g(y) φ_N(x - y)` of `y` of density `g` and of `x = y + z`, with `z` white
Gaussian noise of power `N` independent of `y`. -/
theorem isProbDensity_whiteError (hg : IsProbDensity g ν) (hN : 0 < N) :
    IsProbDensity (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ g z.2 * whiteNoiseDensity N (z.1 - z.2))
      (volume.prod ν) := by
  have hφd := isProbDensity_whiteNoiseDensity (n := n) hN
  obtain ⟨hgi, hg1⟩ := integrable_and_integral_mixture (ρ := ν) (σ := fun y ↦ y) measurable_id
    (measurable_whiteNoiseDensity N) hφd.2.1 hg.2.1
  simp_rw [mul_comm (g _)]
  refine ⟨fun z ↦ mul_nonneg (whiteNoiseDensity_pos hN _).le (hg.1 _), hgi, ?_⟩
  rw [integral_prod _ hgi, hg1, hφd.2.2, hg.2.2, one_mul]

omit [SigmaFinite ν] in
theorem densitySnd_whiteError (hN : 0 < N) :
    densitySnd (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ g z.2 * whiteNoiseDensity N (z.1 - z.2)) =
      g := by
  funext y
  change ∫ x, g y * whiteNoiseDensity N (x - y) = g y
  rw [integral_const_mul, integral_sub_right_eq_self (fun x ↦ whiteNoiseDensity N x) y,
    (isProbDensity_whiteNoiseDensity hN).2.2, mul_one]

/-- The joint density of a white Gaussian error has finite entropy when `y` has. -/
theorem integrable_negMulLog_whiteError (hg : IsProbDensity g ν)
    (hint : Integrable (fun y ↦ negMulLog (g y)) ν) (hN : 0 < N) :
    Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦
      negMulLog (g z.2 * whiteNoiseDensity N (z.1 - z.2))) (volume.prod ν) := by
  have hφd := isProbDensity_whiteNoiseDensity (n := n) hN
  have h1 := (integrable_and_integral_mixture (ρ := ν) (σ := fun y ↦ y) measurable_id
    (measurable_whiteNoiseDensity N) hφd.2.1 hint).1
  have h2 := (integrable_and_integral_mixture (ρ := ν) (σ := fun y ↦ y) measurable_id
    (continuous_negMulLog.measurable.comp (measurable_whiteNoiseDensity N))
    (diffEntropy_whiteNoiseDensity hN).1 hg.2.1).1
  refine (h1.add h2).congr (Filter.Eventually.of_forall fun z ↦ ?_)
  simp only [Pi.add_apply, Function.comp, negMulLog_mul]
  ring

/-- When `x - y` is white Gaussian noise of power `N` independent of `y`, the average of
`∑ᵢ (xᵢ - yᵢ)²` is `n N` and the entropy of `x` when `y` is known is `(n/2) log 2πeN`. -/
theorem integral_and_condDiffEntropy_whiteError (hg : IsProbDensity g ν) (hN : 0 < N) :
    ∫ z : (Fin n → ℝ) × (Fin n → ℝ), (g z.2 * whiteNoiseDensity N (z.1 - z.2)) *
        ∑ i, (z.1 i - z.2 i) ^ 2 ∂(volume.prod ν) = n * N ∧
      condDiffEntropy (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦
          g z.1 * whiteNoiseDensity N (z.2 - z.1)) ν volume =
        n / 2 * log (2 * π * exp 1 * N) := by
  have hφd := isProbDensity_whiteNoiseDensity (n := n) hN
  constructor
  · obtain ⟨h1, h2⟩ := secondMoment_whiteNoiseDensity (n := n) hN
    obtain ⟨h3, h4⟩ := integrable_and_integral_mixture (ρ := ν) (σ := fun y ↦ y) measurable_id
      (f := fun x : Fin n → ℝ ↦ (∑ i, x i ^ 2) * whiteNoiseDensity N x)
      ((by fun_prop : Measurable fun x : Fin n → ℝ ↦ ∑ i, x i ^ 2).mul
        (measurable_whiteNoiseDensity N)) h1 hg.2.1
    have he : (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ (g z.2 * whiteNoiseDensity N (z.1 - z.2)) *
        ∑ i, (z.1 i - z.2 i) ^ 2) = fun z ↦ (∑ i, (z.1 - z.2) i ^ 2) *
          whiteNoiseDensity N (z.1 - z.2) * g z.2 := by
      funext z; simp only [Pi.sub_apply]; ring
    rw [he, integral_prod _ h3, h4, h2, hg.2.2, mul_one]
  · obtain ⟨h1, h2⟩ := diffEntropy_whiteNoiseDensity (n := n) hN
    obtain ⟨h3, h4⟩ := integrable_and_integral_mixture (ρ := ν) (σ := fun y ↦ y) measurable_id
      (f := fun x : Fin n → ℝ ↦ negMulLog (whiteNoiseDensity N x))
      (continuous_negMulLog.measurable.comp (measurable_whiteNoiseDensity N)) h1 hg.2.1
    have hfst : ∀ y, densityFst (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦
        g z.1 * whiteNoiseDensity N (z.2 - z.1)) volume y = g y := fun y ↦
      congrFun (densitySnd_whiteError (g := g) hN) y
    rw [condDiffEntropy]
    simp only [hfst]
    rw [← integral_neg]
    have he : (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ -((g z.1 * whiteNoiseDensity N (z.2 - z.1)) *
        log (g z.1 * whiteNoiseDensity N (z.2 - z.1) / g z.1))) =
        fun z ↦ (fun w : (Fin n → ℝ) × (Fin n → ℝ) ↦
          negMulLog (whiteNoiseDensity N (w.1 - w.2)) * g w.2) z.swap := by
      funext z
      simp only [Prod.fst_swap, Prod.snd_swap, negMulLog]
      by_cases h : g z.1 = 0
      · simp [h]
      · rw [mul_div_cancel_left₀ _ h]; ring
    rw [he, integral_prod_swap (μ := volume) (ν := ν) (fun w : (Fin n → ℝ) × (Fin n → ℝ) ↦
      negMulLog (whiteNoiseDensity N (w.1 - w.2)) * g w.2), integral_prod _ h3, h4, hg.2.2, mul_one]
    change diffEntropy (whiteNoiseDensity (n := n) N) = _
    rw [h2, show 2 * π * exp 1 * N = 2 * π * N * exp 1 by ring,
      log_mul (x := 2 * π * N) (by positivity) (by positivity), log_exp]
    ring

end WhiteError

end InformationTheory
