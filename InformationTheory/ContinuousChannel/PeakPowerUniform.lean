module

public import InformationTheory.ContinuousChannel.PeakPowerUpper

/-! # The uniform law on the signals of limited peak power

The signals of `n` samples whose peak power is at most `S` form a set of sample vectors
(`peakSamples`), which is `√S` times the set for the peak power `1`. This set is compact and has a
positive volume. Among the ensembles of these signals that have a density, the uniform law on the
set, and only this one, has the largest entropy, which is the logarithm of the volume of the set.

In white Gaussian noise of power `N`, the uniform law nearly maximizes the entropy of the received
signal too, when `S / N` is large: for a fixed number `n` of samples and `ε > 0`, no law on the set
gives a received entropy greater by more than `ε`, once `S / N` exceeds a bound that depends on `n`
and `ε`. This holds for the multiples `√S K` of any compact set `K` of positive volume. The entropy
received from the uniform law is at least the entropy `log (vol (√S K))` sent. The entropy received
from any law on `√S K` is at most its cross entropy with a density that is constant on the points
within `B √N` of `√S K`, `B` being large but fixed, and decreases outside like the density of the
noise. After division by `√S` this neighbourhood shrinks to `K`, so its volume tends to that of `K`.

## Main definitions

* `InformationTheory.peakSamples`

## Main statements

* `InformationTheory.diffEntropy_eq_log_measure_iff`: the density of largest entropy on a set is
  unique.
* `InformationTheory.exists_diffEntropy_received_le_uniform_add`: the uniform law on `√S K` and the
  received entropy.
* `InformationTheory.isCompact_peakSamples`, `InformationTheory.volume_peakSamples_ne_zero`,
  `InformationTheory.peakSamples_eq_smul`
* `InformationTheory.uniform_mem_peakConstraint`,
  `InformationTheory.diffEntropy_le_of_mem_peakConstraint`,
  `InformationTheory.diffEntropy_eq_iff_of_mem_peakConstraint`: the largest entropy under a peak
  power limitation.
* `InformationTheory.exists_diffEntropy_received_le_uniform_peakSamples_add`: the uniform law under
  a peak power limitation and the received entropy.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Metric

open scoped ENNReal Pointwise

namespace InformationTheory

section Uniform

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The uniform density `1 / μ s` on a set `s` of finite positive measure is a probability
density. -/
theorem isProbDensity_uniform {s : Set α} (hs : MeasurableSet s) (h₀ : μ s ≠ 0) (hμs : μ s ≠ ⊤) :
    IsProbDensity (s.indicator fun _ ↦ ((μ s).toReal)⁻¹) μ := by
  have hv : 0 < (μ s).toReal := ENNReal.toReal_pos h₀ hμs
  refine ⟨Set.indicator_nonneg fun _ _ ↦ by positivity,
    (integrableOn_const hμs).integrable_indicator hs, ?_⟩
  rw [integral_indicator_const _ hs, measureReal_def, smul_eq_mul, mul_inv_cancel₀ hv.ne']

/-- Among the densities that vanish almost everywhere outside a set `s` of finite positive measure,
only the uniform density has the largest entropy `log (μ s)`. Proof: the case of equality in Gibbs's
inequality. -/
theorem diffEntropy_eq_log_measure_iff {p : α → ℝ} {s : Set α} (hs : MeasurableSet s)
    (h₀ : μ s ≠ 0) (hμs : μ s ≠ ⊤) (hp : IsProbDensity p μ) (hps : ∀ᵐ x ∂μ, x ∉ s → p x = 0)
    (hint : Integrable (fun x ↦ negMulLog (p x)) μ) :
    diffEntropy p μ = log (μ s).toReal ↔ p =ᵐ[μ] s.indicator fun _ ↦ ((μ s).toReal)⁻¹ := by
  have hv : 0 < (μ s).toReal := ENNReal.toReal_pos h₀ hμs
  have heq : (fun x ↦ p x * log (s.indicator (fun _ ↦ ((μ s).toReal)⁻¹) x)) =ᵐ[μ]
      fun x ↦ p x * -log (μ s).toReal := by
    filter_upwards [hps] with x hx
    by_cases hxs : x ∈ s
    · simp [hxs, log_inv]
    · simp [hx hxs]
  have h := diffEntropy_eq_neg_integral_mul_log_iff hp (isProbDensity_uniform hs h₀ hμs)
    (hps.mono fun x hx h ↦ hx fun hxs ↦ by simp [hxs, hv.ne'] at h) hint
    ((hp.2.1.mul_const _).congr heq.symm)
  rwa [integral_congr_ae heq, integral_mul_const, hp.2.2, one_mul, neg_neg] at h

end Uniform

variable {n : ℕ} {W S N : ℝ}

section Received

/-- The squared excess of the distance of `y` from `K` over `b`. -/
private noncomputable def far (K : Set (Fin n → ℝ)) (b : ℝ) (y : Fin n → ℝ) : ℝ :=
  max (infDist y K - b) 0 ^ 2

private theorem continuous_far (K : Set (Fin n → ℝ)) (b : ℝ) : Continuous (far K b) := by
  have := continuous_infDist_pt K
  unfold far; fun_prop

private theorem far_nonneg (K : Set (Fin n → ℝ)) (b : ℝ) (y : Fin n → ℝ) : 0 ≤ far K b y :=
  sq_nonneg _

/-- The squared excess over `B` of the largest absolute value of a coordinate of `z`. -/
private noncomputable def normExcess (B : ℝ) (z : Fin n → ℝ) : ℝ := max (‖z‖ - B) 0 ^ 2

private theorem continuous_normExcess (B : ℝ) : Continuous (normExcess (n := n) B) := by
  unfold normExcess; fun_prop

private theorem normExcess_nonneg (B : ℝ) (z : Fin n → ℝ) : 0 ≤ normExcess B z := sq_nonneg _

private theorem sq_norm_le_sum (z : Fin n → ℝ) : ‖z‖ ^ 2 ≤ ∑ i, z i ^ 2 := by
  have h0 : 0 ≤ ∑ i, z i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  rw [← sq_sqrt h0]
  refine pow_le_pow_left₀ (norm_nonneg _)
    ((pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).2 fun i ↦ ?_) 2
  exact abs_le_sqrt (Finset.single_le_sum (f := fun i ↦ z i ^ 2) (fun i _ ↦ sq_nonneg _)
    (Finset.mem_univ i))

private theorem sum_sq_le (z : Fin n → ℝ) : ∑ i, z i ^ 2 ≤ n * ‖z‖ ^ 2 := by
  simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    (sq_abs (z i)).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm z i) 2)

private theorem normExcess_le {B : ℝ} (hB : 0 ≤ B) (z : Fin n → ℝ) :
    normExcess B z ≤ ∑ i, z i ^ 2 :=
  (pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) (norm_nonneg z)) 2).trans
    (sq_norm_le_sum z)

private theorem integrable_normExcess {B N : ℝ} (hB : 0 ≤ B) (hN : 0 ≤ N) :
    Integrable (normExcess (n := n) B) (whiteNoise n N) :=
  (integrable_and_integral_sum_sq_whiteNoise hN).1.mono'
    (continuous_normExcess B).aestronglyMeasurable (ae_of_all _ fun z ↦ by
      rw [norm_of_nonneg (normExcess_nonneg _ _)]; exact normExcess_le hB z)

private theorem tendsto_integral_normExcess (n : ℕ) :
    Tendsto (fun B : ℕ ↦ ∫ z, normExcess B z ∂(whiteNoise n 1)) atTop (𝓝 0) := by
  have h : Tendsto (fun B : ℕ ↦ ∫ z, normExcess B z ∂(whiteNoise n 1)) atTop
      (𝓝 (∫ _, (0 : ℝ) ∂(whiteNoise n 1))) := by
    refine tendsto_integral_of_dominated_convergence (fun z ↦ ∑ i, z i ^ 2)
      (fun B ↦ (continuous_normExcess B).aestronglyMeasurable)
      (integrable_and_integral_sum_sq_whiteNoise zero_le_one).1
      (fun B ↦ ae_of_all _ fun z ↦ ?_) (ae_of_all _ fun z ↦ ?_)
    · rw [norm_of_nonneg (normExcess_nonneg _ _)]
      exact normExcess_le (Nat.cast_nonneg B) z
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨M, hM⟩ := exists_nat_ge ‖z‖
      filter_upwards [eventually_ge_atTop M] with B hB
      have : (M : ℝ) ≤ B := by exact_mod_cast hB
      rw [normExcess, max_eq_right (by linarith)]; norm_num
  simpa using h

/-- The mean squared excess of white noise of power `N` over `B √N` is `N` times that of white noise
of power `1` over `B`. -/
private theorem integral_normExcess (hN : 0 ≤ N) (B : ℝ) :
    ∫ z, normExcess (B * √N) z ∂(whiteNoise n N) =
      N * ∫ z, normExcess B z ∂(whiteNoise n 1) := by
  have h := map_smul_whiteNoise hN n 1
  rw [mul_one] at h
  rw [← h, integral_map (measurable_const_smul _).aemeasurable
    (continuous_normExcess _).aestronglyMeasurable, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [normExcess]
  rw [norm_smul, norm_of_nonneg (sqrt_nonneg N), ← sq_sqrt hN, sqrt_sq (sqrt_nonneg N), ← mul_pow,
    mul_max_of_nonneg _ _ (sqrt_nonneg N), mul_zero, mul_sub, mul_comm B]

/-- As the noise vanishes, the integral of the function that is `1` within `B τ` of `K` and
decreases outside like the density of the noise of power `τ²` tends to the volume of `K`. -/
private theorem tendsto_integral_exp_far {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    (hKn : K.Nonempty) {B : ℝ} (hB : 0 ≤ B) :
    (∀ τ ∈ Set.Ioc (0 : ℝ) 1, Integrable fun u ↦ exp (-((2 * τ ^ 2)⁻¹ * far K (B * τ) u))) ∧
      Tendsto (fun τ : ℝ ↦ ∫ u, exp (-((2 * τ ^ 2)⁻¹ * far K (B * τ) u))) (𝓝[>] 0)
        (𝓝 (volume K).toReal) := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨x₀, hx₀⟩ := hKn
  have hR0 : 0 ≤ R := (norm_nonneg x₀).trans (hR x₀ hx₀)
  set D := R + B with hD
  have hn : (0 : ℝ) < n + 1 := by positivity
  -- an integrable bound
  set g : (Fin n → ℝ) → ℝ := fun u ↦ exp (D ^ 2 / 2) * ∏ i, exp (-(4 * (n + 1 : ℝ))⁻¹ * u i ^ 2)
    with hg
  have hgi : Integrable g := (Integrable.fintype_prod fun _ ↦
    integrable_exp_neg_mul_sq (by positivity)).const_mul _
  have hdist : ∀ u : Fin n → ℝ, ‖u‖ - R ≤ infDist u K := fun u ↦ by
    refine (le_infDist ⟨x₀, hx₀⟩).2 fun y hy ↦ ?_
    have h1 := norm_sub_norm_le u y
    rw [← dist_eq_norm] at h1
    linarith [hR y hy]
  have hle : ∀ τ ∈ Set.Ioc (0 : ℝ) 1, ∀ u, exp (-((2 * τ ^ 2)⁻¹ * far K (B * τ) u)) ≤ g u := by
    rintro τ ⟨hτ, hτ1⟩ u
    rw [hg]
    simp only
    rw [← exp_sum, ← exp_add, ← Finset.mul_sum]
    refine exp_le_exp.2 ?_
    have h1 : max (‖u‖ - D) 0 ≤ max (infDist u K - B * τ) 0 := by
      refine max_le_max ?_ le_rfl
      have := hdist u
      have := mul_le_of_le_one_right hB hτ1
      linarith
    have h2 : max (‖u‖ - D) 0 ^ 2 ≤ far K (B * τ) u := pow_le_pow_left₀ (le_max_right _ _) h1 2
    have h3 : (1 : ℝ) / 2 ≤ (2 * τ ^ 2)⁻¹ := by
      rw [one_div]
      exact inv_anti₀ (by positivity) (by nlinarith)
    have h4 : 1 / 2 * max (‖u‖ - D) 0 ^ 2 ≤ (2 * τ ^ 2)⁻¹ * far K (B * τ) u :=
      mul_le_mul h3 h2 (sq_nonneg _) (by positivity)
    have h5 : ‖u‖ ^ 2 / 4 ≤ 1 / 2 * max (‖u‖ - D) 0 ^ 2 + D ^ 2 / 2 := by
      have h0 := norm_nonneg u
      rcases le_total ‖u‖ D with h | h
      · nlinarith [sq_nonneg (max (‖u‖ - D) 0), pow_le_pow_left₀ h0 h 2]
      · rw [max_eq_left (by linarith)]
        nlinarith [sq_nonneg (‖u‖ - 2 * D)]
    have h6 : (4 * (n + 1 : ℝ))⁻¹ * ∑ i, u i ^ 2 ≤ ‖u‖ ^ 2 / 4 := by
      rw [inv_mul_le_iff₀ (by positivity)]
      have := sum_sq_le u
      nlinarith [sq_nonneg ‖u‖]
    linarith
  have hc : ∀ τ : ℝ, Continuous fun u ↦ exp (-((2 * τ ^ 2)⁻¹ * far K (B * τ) u)) := fun τ ↦ by
    have := continuous_far K (B * τ); fun_prop
  refine ⟨fun τ hτ ↦ hgi.mono' (hc τ).aestronglyMeasurable (ae_of_all _ fun u ↦ by
    rw [norm_of_nonneg (exp_pos _).le]; exact hle τ hτ u), ?_⟩
  have hvol : (volume K).toReal = ∫ u, K.indicator (fun _ ↦ (1 : ℝ)) u := by
    rw [integral_indicator_const _ hK.measurableSet, smul_eq_mul, mul_one, measureReal_def]
  rw [hvol]
  refine tendsto_integral_filter_of_dominated_convergence g
    (Eventually.of_forall fun τ ↦ (hc τ).aestronglyMeasurable) ?_ hgi (ae_of_all _ fun u ↦ ?_)
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with τ hτ
    exact ae_of_all _ fun u ↦ by rw [norm_of_nonneg (exp_pos _).le]; exact hle τ hτ u
  · by_cases hu : u ∈ K
    · rw [Set.indicator_of_mem hu]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      have : max (infDist u K - B * τ) 0 = 0 := by
        rw [infDist_zero_of_mem hu]
        exact max_eq_right (by have := mul_nonneg hB (le_of_lt hτ); linarith)
      rw [far, this]; simp
    · rw [Set.indicator_of_notMem hu]
      have hd : 0 < infDist u K := (hK.isClosed.notMem_iff_infDist_pos ⟨x₀, hx₀⟩).1 hu
      set d := infDist u K with hdd
      have ht : Tendsto (fun τ : ℝ ↦ τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      have h1 : Tendsto (fun τ : ℝ ↦ far K (B * τ) u) (𝓝[>] 0) (𝓝 (d ^ 2)) := by
        have h := (((ht.const_mul B).const_sub d).max (tendsto_const_nhds (x := (0 : ℝ)))).pow 2
        rwa [mul_zero, sub_zero, max_eq_left hd.le] at h
      have h2 : Tendsto (fun τ : ℝ ↦ (2 * τ ^ 2)⁻¹) (𝓝[>] 0) atTop := by
        refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
        · have h := (ht.pow 2).const_mul 2
          rwa [zero_pow two_ne_zero, mul_zero] at h
        · filter_upwards [self_mem_nhdsWithin] with τ hτ
          have : 0 < τ := hτ
          exact Set.mem_Ioi.2 (by positivity)
      exact tendsto_exp_neg_atTop_nhds_zero.comp (h2.atTop_mul_pos (by positivity) h1)

/-- **The uniform law nearly maximizes the entropy of the received signal.** Let `K ⊆ ℝⁿ` be a
compact set of positive volume and `ε > 0`. When `S / N` is large, the uniform law on `√S K`, which
has the largest entropy among the laws on this set, also gives nearly the largest entropy of the
signal received through white Gaussian noise of power `N`: no law on `√S K` gives an entropy greater
by more than `ε`.

Proof: the entropy received from the uniform law is at least `log (vol (√S K))`, since independent
noise does not decrease the entropy. The entropy received from any law on `√S K` is at most the
cross entropy with a density that is constant on the points within `B √N` of `√S K` and decreases
outside like the density of the noise. For `B` large the noise beyond `B √N` costs at most `ε / 2`,
and then for `S / N` large the volume of the neighbourhood, divided by `S ^ (n / 2)`, is close to
that of `K`. -/
theorem exists_diffEntropy_received_le_uniform_add {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    (hK₀ : volume K ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ S N : ℝ, 0 < N → r ≤ S / N →
      ∀ μ : Measure (Fin n → ℝ), IsProbabilityMeasure μ → (∀ᵐ x ∂μ, x ∈ √S • K) →
        diffEntropy (fun y : Fin n → ℝ ↦ ∫ x, whiteNoiseDensity N (y - x) ∂μ) ≤
          diffEntropy (fun y : Fin n → ℝ ↦ ∫ x, whiteNoiseDensity N (y - x)
            ∂(volume.withDensity fun x ↦ ENNReal.ofReal
              ((√S • K).indicator (fun _ ↦ ((volume (√S • K)).toReal)⁻¹) x))) + ε := by
  have hKn : K.Nonempty := nonempty_of_measure_ne_zero hK₀
  have hv : 0 < (volume K).toReal := ENNReal.toReal_pos hK₀ hK.measure_lt_top.ne
  obtain ⟨B, hB⟩ := ((tendsto_integral_normExcess n).eventually_lt_const hε).exists
  obtain ⟨hFi, hF⟩ := tendsto_integral_exp_far hK hKn (Nat.cast_nonneg B : (0 : ℝ) ≤ B)
  set F : ℝ → ℝ := fun τ ↦ ∫ u, exp (-((2 * τ ^ 2)⁻¹ * far K (B * τ) u)) with hFdef
  have hlim : Tendsto (fun r : ℝ ↦ log (F (√r)⁻¹)) atTop (𝓝 (log (volume K).toReal)) :=
    (hF.comp (tendsto_inv_atTop_nhdsGT_zero.comp tendsto_sqrt_atTop)).log hv.ne'
  obtain ⟨r, hr⟩ := eventually_atTop.1
    (hlim.eventually_lt_const (by linarith : log (volume K).toReal < log (volume K).toReal + ε / 2))
  refine ⟨max r 1, by positivity, fun S N hN hSN μ hμp hμ ↦ ?_⟩
  have hr1 : 1 ≤ S / N := (le_max_right _ _).trans hSN
  have hr2 := hr (S / N) ((le_max_left _ _).trans hSN)
  have hS : 0 < S := hN.trans_le ((one_le_div hN).1 hr1)
  have hs : 0 < √S := sqrt_pos.2 hS
  have hsN : 0 < √N := sqrt_pos.2 hN
  set τ := (√(S / N))⁻¹ with hτ
  have hτ' : τ = √N / √S := by rw [hτ, sqrt_div hS.le, inv_div]
  have hτ0 : 0 < τ := by rw [hτ']; positivity
  have hτ1 : τ ≤ 1 := inv_le_one_of_one_le₀ (one_le_sqrt.2 hr1)
  have hQc : IsCompact (√S • K) := hK.smul _
  have hQv : volume (√S • K) = ENNReal.ofReal (√S ^ n) * volume K := by
    rw [Measure.addHaar_smul_of_nonneg _ hs.le, Module.finrank_fin_fun]
  have hQ₀ : volume (√S • K) ≠ 0 := by
    rw [hQv]
    exact mul_ne_zero (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity) hK₀
  have hlogQ : log (volume (√S • K)).toReal = n * log √S + log (volume K).toReal := by
    rw [hQv, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      log_mul (by positivity) hv.ne', log_pow]
  -- the comparison function, in the units of the peak amplitude
  have hsc : ∀ u : Fin n → ℝ, (2 * N)⁻¹ * far (√S • K) (B * √N) (√S • u) =
      (2 * τ ^ 2)⁻¹ * far K (B * τ) u := fun u ↦ by
    have h1 : infDist (√S • u) (√S • K) - B * √N = √S * (infDist u K - B * τ) := by
      rw [infDist_smul₀, norm_of_nonneg hs.le, hτ']
      field_simp
    rw [far, far, h1, ← mul_zero √S, ← mul_max_of_nonneg _ _ hs.le, mul_zero, mul_pow, hτ', div_pow,
      sq_sqrt hS.le, sq_sqrt hN.le]
    field_simp
  have hcomp : (fun u : Fin n → ℝ ↦ exp (-((2 * N)⁻¹ * far (√S • K) (B * √N) (√S • u)))) =
      fun u ↦ exp (-((2 * τ ^ 2)⁻¹ * far K (B * τ) u)) := by
    funext u; rw [hsc]
  have hφi : Integrable fun y : Fin n → ℝ ↦ exp (-((2 * N)⁻¹ * far (√S • K) (B * √N) y)) := by
    rw [← integrable_comp_smul_iff volume _ hs.ne', hcomp]
    exact hFi τ ⟨hτ0, hτ1⟩
  have hφe : ∫ y : Fin n → ℝ, exp (-((2 * N)⁻¹ * far (√S • K) (B * √N) y)) = √S ^ n * F τ := by
    have h := Measure.integral_comp_smul_of_nonneg (μ := volume)
      (fun y : Fin n → ℝ ↦ exp (-((2 * N)⁻¹ * far (√S • K) (B * √N) y))) √S (hR := hs.le)
    rw [hcomp, Module.finrank_fin_fun, smul_eq_mul] at h
    rw [hFdef]
    simp only
    rw [h]
    field_simp
  have hF0 : 0 < F τ := integral_exp_pos (hFi τ ⟨hτ0, hτ1⟩)
  obtain ⟨R, hR⟩ := hQc.isBounded.exists_norm_le
  have hsq : ∀ i, Integrable (fun x : Fin n → ℝ ↦ x i ^ 2) μ := fun i ↦
    Integrable.of_bound ((measurable_pi_apply i).pow_const 2).aestronglyMeasurable (R ^ 2)
      (hμ.mono fun x hx ↦ by
        have := (norm_le_pi_norm x i).trans (hR x hx)
        rw [norm_eq_abs] at this
        rw [norm_of_nonneg (sq_nonneg _)]
        exact sq_le_sq' (neg_le_of_abs_le this) (le_of_abs_le this))
  have hup := diffEntropy_received_le_log_integral_exp_add hN hsq
    (φ := fun y ↦ (2 * N)⁻¹ * far (√S • K) (B * √N) y)
    (ψ := fun z ↦ (2 * N)⁻¹ * normExcess (B * √N) z)
    ((continuous_far _ _).measurable.const_mul _)
    (fun y ↦ mul_nonneg (by positivity) (far_nonneg _ _ _)) hφi
    ((integrable_normExcess (by positivity) hN.le).const_mul _)
    (hμ.mono fun x hx z ↦ by
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _)
        (max_le_max (sub_le_sub_right ?_ _) le_rfl) 2) (by positivity)
      refine (infDist_le_dist_of_mem hx).trans ?_
      rw [dist_eq_norm, add_sub_cancel_left])
  rw [hφe, integral_const_mul, integral_normExcess hN.le,
    log_mul (by positivity) hF0.ne', log_pow] at hup
  have hlow := log_volume_le_diffEntropy_received_uniform hN hQc.measurableSet hQ₀ hQc.isBounded
  rw [hlogQ] at hlow
  have h3 : (2 * N)⁻¹ * (N * ∫ z, normExcess B z ∂(whiteNoise n 1)) =
      1 / 2 * ∫ z, normExcess B z ∂(whiteNoise n 1) := by field_simp
  rw [h3] at hup
  linarith

end Received

section Peak

/-- The vectors of `n` samples whose signal, the function of band `W` with the samples `x`,
`t ↦ ∑ₖ xₖ sinc (π (2Wt - k))`, has its square at most `S` at every time. -/
def peakSamples (W S : ℝ) (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ t : ℝ, (∑ k : Fin n, x k * sinc (π * (2 * W * t - (k : ℕ)))) ^ 2 ≤ S}

/-- The laws of peak power at most `S` are the laws on the set `peakSamples W S n`. -/
theorem mem_peakConstraint_iff {μ : Measure (Fin n → ℝ)} :
    μ ∈ peakConstraint W S n ↔ IsProbabilityMeasure μ ∧ ∀ᵐ x ∂μ, x ∈ peakSamples W S n :=
  Iff.rfl

/-- A signal of peak power `S` has the squares of its samples at most `S`. -/
theorem sq_le_of_mem_peakSamples (hW : 0 < W) {x : Fin n → ℝ} (hx : x ∈ peakSamples W S n)
    (k : Fin n) : x k ^ 2 ≤ S := by
  have h : Measure.dirac x ∈ peakConstraint W S n :=
    ⟨inferInstance, by rw [ae_dirac_eq]; exact hx⟩
  have h' := sq_le_of_mem_peakConstraint hW h
  rw [ae_dirac_eq] at h'
  exact h' k

/-- The set of the signals of peak power at most `S` is compact. -/
theorem isCompact_peakSamples (hW : 0 < W) (S : ℝ) (n : ℕ) : IsCompact (peakSamples W S n) := by
  refine isCompact_of_isClosed_isBounded ?_ ?_
  · rw [peakSamples, Set.ofPred_forall]
    exact isClosed_iInter fun t ↦ isClosed_le (by fun_prop) continuous_const
  · refine isBounded_iff_forall_norm_le.2 ⟨√S, fun x hx ↦ ?_⟩
    exact (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).2 fun k ↦
      abs_le_sqrt (sq_le_of_mem_peakSamples hW hx k)

/-- The signals of peak power `S` are those of peak power `1` multiplied by `√S`. -/
theorem peakSamples_eq_smul (hS : 0 < S) (W : ℝ) (n : ℕ) :
    peakSamples W S n = √S • peakSamples W 1 n := by
  have hs : 0 < √S := sqrt_pos.2 hS
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hs.ne']
  refine forall_congr' fun t ↦ ?_
  have h : ∑ k : Fin n, ((√S)⁻¹ • x) k * sinc (π * (2 * W * t - (k : ℕ))) =
      (√S)⁻¹ * ∑ k : Fin n, x k * sinc (π * (2 * W * t - (k : ℕ))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [h, mul_pow, inv_pow, sq_sqrt hS.le, inv_mul_le_iff₀ hS, mul_one]

/-- The set of the signals of peak power at most `S > 0` has a positive volume: it contains the
signals whose samples have absolute values at most `√S / (n + 1)`. -/
theorem volume_peakSamples_ne_zero (hS : 0 < S) (W : ℝ) (n : ℕ) :
    volume (peakSamples W S n) ≠ 0 := by
  have hs : 0 < √S := sqrt_pos.2 hS
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hsub : closedBall 0 (√S / (n + 1)) ⊆ peakSamples W S n := by
    intro x hx t
    rw [mem_closedBall_zero_iff] at hx
    have h1 : |∑ k : Fin n, x k * sinc (π * (2 * W * t - (k : ℕ)))| ≤ √S := by
      calc |∑ k : Fin n, x k * sinc (π * (2 * W * t - (k : ℕ)))|
          ≤ ∑ k : Fin n, |x k * sinc (π * (2 * W * t - (k : ℕ)))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin n, √S / (n + 1) := Finset.sum_le_sum fun k _ ↦ by
            rw [abs_mul]
            exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sinc_le_one _)).trans
              ((norm_le_pi_norm x k).trans hx)
        _ = n * (√S / (n + 1)) := by simp
        _ ≤ √S := by rw [mul_div_assoc', div_le_iff₀ hn]; nlinarith
    rw [← sq_sqrt hS.le, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  exact ((measure_closedBall_pos volume 0 (div_pos hs hn)).trans_le (measure_mono hsub)).ne'

/-- The uniform law on the signals of peak power at most `S > 0` has the peak power `S`. -/
theorem uniform_mem_peakConstraint (hW : 0 < W) (hS : 0 < S) (n : ℕ) :
    (volume.withDensity fun x ↦ ENNReal.ofReal ((peakSamples W S n).indicator
      (fun _ ↦ ((volume (peakSamples W S n)).toReal)⁻¹) x)) ∈ peakConstraint W S n := by
  have hc := isCompact_peakSamples hW S n
  have hd := isProbDensity_uniform hc.measurableSet (volume_peakSamples_ne_zero hS W n)
    hc.measure_lt_top.ne
  refine mem_peakConstraint_iff.2 ⟨hd.isProbabilityMeasure_withDensity, ?_⟩
  filter_upwards [ae_withDensity_ofReal_pos hd.2.1.1.aemeasurable] with x hx
  by_contra h
  rw [Set.indicator_of_notMem h] at hx
  exact lt_irrefl _ hx

/-- The density of an ensemble of peak power `S` vanishes almost everywhere outside the set
`peakSamples W S n`. -/
theorem ae_eq_zero_of_mem_peakConstraint {p : (Fin n → ℝ) → ℝ} (hp : IsProbDensity p)
    (h : (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) ∈ peakConstraint W S n) :
    ∀ᵐ x, x ∉ peakSamples W S n → p x = 0 := by
  have h1 := (mem_peakConstraint_iff.1 h).2
  rw [ae_withDensity_iff' hp.2.1.1.aemeasurable.ennreal_ofReal] at h1
  filter_upwards [h1] with x hx hxs
  by_contra h0
  exact hxs (hx (ENNReal.ofReal_pos.2 ((hp.1 x).lt_of_ne' h0)).ne')

/-- An ensemble of peak power `S` with a density has at most the entropy
`log (vol (peakSamples W S n))`, which is the entropy of the uniform law on the signals of peak
power `S`. -/
theorem diffEntropy_le_of_mem_peakConstraint (hW : 0 < W) {p : (Fin n → ℝ) → ℝ}
    (hp : IsProbDensity p)
    (h : (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) ∈ peakConstraint W S n)
    (hint : Integrable fun x ↦ negMulLog (p x)) :
    diffEntropy p ≤ log (volume (peakSamples W S n)).toReal := by
  have hc := isCompact_peakSamples hW S n
  have he : p =ᵐ[volume] (peakSamples W S n).indicator p := by
    filter_upwards [ae_eq_zero_of_mem_peakConstraint hp h] with x hx
    by_cases hxs : x ∈ peakSamples W S n
    · rw [Set.indicator_of_mem hxs]
    · rw [Set.indicator_of_notMem hxs, hx hxs]
  have hn : (fun x ↦ negMulLog (p x)) =ᵐ[volume]
      fun x ↦ negMulLog ((peakSamples W S n).indicator p x) := he.mono fun x hx ↦ by
    simp only; rw [← hx]
  have h1 := diffEntropy_le_log_measure (μ := volume) hc.measurableSet hc.measure_lt_top.ne
    (p := (peakSamples W S n).indicator p)
    ⟨Set.indicator_nonneg fun x _ ↦ hp.1 x, hp.2.1.congr he, by rw [← integral_congr_ae he, hp.2.2]⟩
    (fun x hx ↦ Set.indicator_of_notMem hx p) (hint.congr hn)
  rwa [diffEntropy, ← integral_congr_ae hn] at h1

/-- Among the ensembles of peak power `S` that have a density, only the uniform law on the signals
of peak power `S` has the largest entropy. -/
theorem diffEntropy_eq_iff_of_mem_peakConstraint (hW : 0 < W) (hS : 0 < S) {p : (Fin n → ℝ) → ℝ}
    (hp : IsProbDensity p)
    (h : (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) ∈ peakConstraint W S n)
    (hint : Integrable fun x ↦ negMulLog (p x)) :
    diffEntropy p = log (volume (peakSamples W S n)).toReal ↔
      p =ᵐ[volume] (peakSamples W S n).indicator
        fun _ ↦ ((volume (peakSamples W S n)).toReal)⁻¹ :=
  have hc := isCompact_peakSamples hW S n
  diffEntropy_eq_log_measure_iff hc.measurableSet (volume_peakSamples_ne_zero hS W n)
    hc.measure_lt_top.ne hp (ae_eq_zero_of_mem_peakConstraint hp h) hint

/-- **The uniform law nearly maximizes the received entropy under a peak power limitation.** For a
fixed number `n` of samples and `ε > 0`, when `S / N` is large: among the signals of peak power `S`
at every time, the uniform law, which has the largest entropy, gives through white Gaussian noise of
power `N` a received signal whose entropy is within `ε` of the largest one. -/
theorem exists_diffEntropy_received_le_uniform_peakSamples_add (hW : 0 < W) (n : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ S N : ℝ, 0 < N → r ≤ S / N → ∀ μ ∈ peakConstraint W S n,
      diffEntropy (fun y : Fin n → ℝ ↦ ∫ x, whiteNoiseDensity N (y - x) ∂μ) ≤
        diffEntropy (fun y : Fin n → ℝ ↦ ∫ x, whiteNoiseDensity N (y - x)
          ∂(volume.withDensity fun x ↦ ENNReal.ofReal ((peakSamples W S n).indicator
            (fun _ ↦ ((volume (peakSamples W S n)).toReal)⁻¹) x))) + ε := by
  obtain ⟨r, hr0, hr⟩ := exists_diffEntropy_received_le_uniform_add
    (isCompact_peakSamples hW 1 n) (volume_peakSamples_ne_zero one_pos W n) hε
  refine ⟨r, hr0, fun S N hN hSN μ hμ ↦ ?_⟩
  have hS : 0 < S := by
    by_contra h
    exact absurd (hr0.trans_le hSN) (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hN.le))
  have h := hr S N hN hSN μ hμ.1
  rw [← peakSamples_eq_smul hS W n] at h
  exact h (mem_peakConstraint_iff.1 hμ).2

end Peak

end InformationTheory
