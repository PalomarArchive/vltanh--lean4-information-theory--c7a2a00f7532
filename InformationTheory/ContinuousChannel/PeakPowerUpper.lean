module

public import InformationTheory.ContinuousChannel.AdditiveNoise
public import InformationTheory.ContinuousChannel.PeakPower
public import InformationTheory.ContinuousChannel.PeakPowerBlocks

/-! # Upper bounds for the capacity under a peak power limitation

Bounds `a n` for the capacities of the blocks of `n` samples, with `a n / n → c`, give bounds `2W c`
for the lower and the upper capacity per unit of time (`le_capacityPerTimeLiminf`,
`capacityPerTimeLimsup_le`).

In white Gaussian noise of power `N`, the capacity under the peak power `S` is at most
`W log (1 + S / N)`, the capacity under the average power `S`
(`capacityPerTimeLimsup_peakConstraint_le`).

For large `S / N` a smaller bound holds, `W log (((2 / πe) S + N) / N · (1 + ε))`
(`capacityPerTimeLimsup_peakConstraint_le_of_large`). Only the limitation of the samples is used,
`xₖ² ≤ S`. The uniform distribution of the samples on `[-√S, √S]`, of entropy `(1/2) log 4S`, has
the largest entropy under it. The entropy of the received signal exceeds this value by an amount
that tends to `0` as `S → ∞`: it is at most its cross entropy with independent samples of a density
that is constant on `[-√S - B, √S + B]` and decreases outside like the noise density, with `B`
large but fixed.

## Main statements

* `InformationTheory.le_capacityPerTimeLiminf`, `InformationTheory.capacityPerTimeLimsup_le`
* `InformationTheory.capacityPerTimeLimsup_peakConstraint_le`
* `InformationTheory.diffEntropy_received_le_log_integral_exp_add`,
  `InformationTheory.log_volume_le_diffEntropy_received_uniform`: an upper bound for the entropy of
  the received signal by a cross entropy, and a lower bound for the uniform law on a set.
* `InformationTheory.eventually_diffEntropy_received_le`,
  `InformationTheory.eventually_diffEntropy_received_le_uniform_cube_add`: the entropy of the
  received signal under the limitation of the samples.
* `InformationTheory.capacityPerTimeLimsup_peakConstraint_le_of_large`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal

namespace InformationTheory

section Time

variable {κ : (n : ℕ) → Kernel (Fin n → ℝ) (Fin n → ℝ)} {S : (n : ℕ) → Set (Measure (Fin n → ℝ))}
  {W c : ℝ} {a : ℕ → ℝ}

private theorem tendsto_ofReal_div_time (hW : 0 < W)
    (ha : Tendsto (fun n : ℕ ↦ a n / n) atTop (𝓝 c)) :
    Tendsto (fun T : ℝ ↦ ⌊2 * W * T⌋₊) atTop atTop ∧
      Tendsto (fun T : ℝ ↦ ENNReal.ofReal (a ⌊2 * W * T⌋₊) / ENNReal.ofReal T) atTop
        (𝓝 (ENNReal.ofReal (2 * W * c))) := by
  have hW2 : 0 < 2 * W := by positivity
  have h1 : Tendsto (fun T : ℝ ↦ ⌊2 * W * T⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop hW2)
  have h2 : Tendsto (fun T : ℝ ↦ (⌊2 * W * T⌋₊ : ℝ) / T) atTop (𝓝 (2 * W)) :=
    tendsto_nat_floor_mul_div_atTop hW2.le
  refine ⟨h1, (ENNReal.tendsto_ofReal (h2.mul (ha.comp h1))).congr' ?_⟩
  filter_upwards [h1.eventually_gt_atTop 0, eventually_gt_atTop 0] with T hT hT0
  have : ((⌊2 * W * T⌋₊ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  rw [← ENNReal.ofReal_div_of_pos hT0]
  congr 1
  simp only [Function.comp_apply]
  field_simp

/-- If the capacities of the blocks of `n` samples are at least `a n`, with `a n / n → c`, the lower
capacity per unit of time is at least `2W c`. -/
theorem le_capacityPerTimeLiminf (hW : 0 < W) (ha : Tendsto (fun n : ℕ ↦ a n / n) atTop (𝓝 c))
    (h : ∀ᶠ n in atTop, ENNReal.ofReal (a n) ≤ channelCapacity (κ n) (S n)) :
    ENNReal.ofReal (2 * W * c) ≤ capacityPerTimeLiminf κ S W := by
  obtain ⟨h1, h2⟩ := tendsto_ofReal_div_time hW ha
  rw [← h2.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [h1.eventually h] with T hT
  exact ENNReal.div_le_div_right hT _

/-- If the capacities of the blocks of `n` samples are at most `a n`, with `a n / n → c`, the upper
capacity per unit of time is at most `2W c`. -/
theorem capacityPerTimeLimsup_le (hW : 0 < W) (ha : Tendsto (fun n : ℕ ↦ a n / n) atTop (𝓝 c))
    (h : ∀ᶠ n in atTop, channelCapacity (κ n) (S n) ≤ ENNReal.ofReal (a n)) :
    capacityPerTimeLimsup κ S W ≤ ENNReal.ofReal (2 * W * c) := by
  obtain ⟨h1, h2⟩ := tendsto_ofReal_div_time hW ha
  rw [← h2.limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [h1.eventually h] with T hT
  exact ENNReal.div_le_div_right hT _

theorem capacityPerTimeLiminf_le_limsup :
    capacityPerTimeLiminf κ S W ≤ capacityPerTimeLimsup κ S W :=
  liminf_le_limsup

private theorem tendsto_mul_div_nat (c : ℝ) :
    Tendsto (fun n : ℕ ↦ (n * c) / (n : ℝ)) atTop (𝓝 c) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

end Time

variable {n : ℕ} {W S N : ℝ}

/-- In white Gaussian noise of power `N`, the capacity per unit of time under the peak power `S` is
at most `W log (1 + S / N)`, the capacity under the average power `S`. -/
theorem capacityPerTimeLimsup_peakConstraint_le (hW : 0 < W) (hS : 0 ≤ S) (hN : 0 < N) :
    capacityPerTimeLimsup (fun n ↦ additiveNoiseKernel (whiteNoise n N))
      (fun n ↦ peakConstraint W S n) W ≤ ENNReal.ofReal (W * log (1 + S / N)) := by
  have h := capacityPerTimeLimsup_le (κ := fun n ↦ additiveNoiseKernel (whiteNoise n N))
    (S := fun n ↦ peakConstraint W S n) hW (tendsto_mul_div_nat (1 / 2 * log ((S + N) / N)))
    (Eventually.of_forall fun n ↦ by
      have h1 := channelCapacity_whiteNoise_powerConstraint (n := n) hS hN
      rw [show n / 2 * log ((S + N) / N) = n * (1 / 2 * log ((S + N) / N)) by ring] at h1
      rw [← h1]
      exact biSup_mono fun μ hμ ↦ peakConstraint_subset_powerConstraint hW hμ)
  refine h.trans (le_of_eq ?_)
  congr 1
  rw [show (S + N) / N = 1 + S / N by field_simp; ring]
  ring

section Large

/-- **The entropy of the received signal is at most a cross entropy.** Let `φ ≥ 0` be a function
such that `exp (-φ)` is integrable, and let `φ (x + z) ≤ ψ z` for almost all signals `x` and all
values `z` of the noise. Then the entropy of the signal received through white Gaussian noise is at
most `log ∫ exp (-φ)` plus the mean of `ψ` over the noise. Proof: Gibbs's inequality with the
density proportional to `exp (-φ)`. -/
theorem diffEntropy_received_le_log_integral_exp_add (hN : 0 < N) {μ : Measure (Fin n → ℝ)}
    [IsProbabilityMeasure μ] (hμ₂ : ∀ i, Integrable (fun x ↦ x i ^ 2) μ) {φ ψ : (Fin n → ℝ) → ℝ}
    (hφ : Measurable φ) (hφ₀ : ∀ y, 0 ≤ φ y) (hφi : Integrable fun y ↦ exp (-φ y))
    (hψ : Integrable ψ (whiteNoise n N)) (h : ∀ᵐ x ∂μ, ∀ z, φ (x + z) ≤ ψ z) :
    diffEntropy (fun y : Fin n → ℝ ↦ ∫ x, whiteNoiseDensity N (y - x) ∂μ) ≤
      log (∫ y, exp (-φ y)) + ∫ z, ψ z ∂(whiteNoise n N) := by
  set c := ∫ y, exp (-φ y) with hc
  have hc0 : 0 < c := integral_exp_pos hφi
  set m := mixtureDensity (whiteNoiseDensity (n := n) N) id μ with hm
  change diffEntropy m ≤ _
  have hid : Measurable (id : (Fin n → ℝ) → Fin n → ℝ) := measurable_id
  have hd : IsProbDensity m := isProbDensity_mixtureDensity hid hN
  have hmm : AEMeasurable m volume := hd.2.1.1.aemeasurable
  -- the comparison density
  have hgd : IsProbDensity fun y ↦ exp (-φ y) / c :=
    ⟨fun y ↦ (div_pos (exp_pos _) hc0).le, hφi.div_const c, by
      rw [integral_div, ← hc, div_self hc0.ne']⟩
  have hlogg : ∀ y, log (exp (-φ y) / c) = -(log c + φ y) := fun y ↦ by
    rw [log_div (exp_pos _).ne' hc0.ne', log_exp]; ring
  have hloggm : Measurable fun y ↦ log (exp (-φ y) / c) := by
    simp_rw [hlogg]; exact (measurable_const.add hφ).neg
  -- expectations under the joint law of signal and noise
  have hlaw := map_add_whiteNoise_eq_withDensity (β := μ) hN hid
  rw [← hm] at hlaw
  have hms : Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ id p.1 + p.2 :=
    measurable_fst.add measurable_snd
  have hle : ∀ᵐ p ∂(μ.prod (whiteNoise n N)), φ (id p.1 + p.2) ≤ ψ p.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with p hp using hp p.2
  have hi0 : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ φ (id p.1 + p.2))
      (μ.prod (whiteNoise n N)) :=
    (hψ.comp_snd μ).mono' (hφ.comp hms).aestronglyMeasurable
      (hle.mono fun p hp ↦ by rwa [norm_of_nonneg (hφ₀ _)])
  have hle' : ∫ p, φ (id p.1 + p.2) ∂(μ.prod (whiteNoise n N)) ≤ ∫ z, ψ z ∂(whiteNoise n N) := by
    refine (integral_mono_ae hi0 (hψ.comp_snd μ) hle).trans (le_of_eq ?_)
    rw [integral_prod _ (hψ.comp_snd μ)]
    simp
  have hi2 : Integrable fun y ↦ m y * log (exp (-φ y) / c) := by
    rw [← integrable_withDensity_ofReal_iff hmm hd.1, ← hlaw,
      integrable_map_measure hloggm.aestronglyMeasurable hms.aemeasurable]
    change Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ log (exp (-φ (id p.1 + p.2)) / c))
      (μ.prod (whiteNoise n N))
    simp_rw [hlogg]
    exact ((integrable_const _).add hi0).neg
  refine (diffEntropy_le_neg_integral_mul_log hd hgd
    (ae_of_all _ fun y h ↦ absurd h (div_pos (exp_pos _) hc0).ne')
    (integrable_negMulLog_mixtureDensity hid hN hμ₂) hi2).trans ?_
  rw [← integral_withDensity_ofReal hmm hd.1, ← hlaw,
    integral_map hms.aemeasurable hloggm.aestronglyMeasurable]
  simp_rw [hlogg]
  rw [integral_neg, neg_neg, integral_add (integrable_const _) hi0]
  simp only [integral_const, probReal_univ, one_smul]
  linarith

/-- **The entropy of the signal received from the uniform law on a set.** When the signal is
uniform on a bounded set `Q` of positive volume, the entropy of the signal received through white
Gaussian noise is at least the entropy `log (volume Q)` of the signal: independent noise does not
decrease the entropy. -/
theorem log_volume_le_diffEntropy_received_uniform (hN : 0 < N) {Q : Set (Fin n → ℝ)}
    (hQ : MeasurableSet Q) (h₀ : volume Q ≠ 0) (hQb : Bornology.IsBounded Q) :
    log (volume Q).toReal ≤
      diffEntropy (fun y : Fin n → ℝ ↦ ∫ x, whiteNoiseDensity N (y - x)
        ∂(volume.withDensity fun x ↦ ENNReal.ofReal
          (Q.indicator (fun _ ↦ ((volume Q).toReal)⁻¹) x))) := by
  have hQt : volume Q ≠ ⊤ := hQb.measure_lt_top.ne
  have hv : 0 < (volume Q).toReal := ENNReal.toReal_pos h₀ hQt
  set p : (Fin n → ℝ) → ℝ := Q.indicator fun _ ↦ ((volume Q).toReal)⁻¹ with hp
  have hpm : Measurable p := measurable_const.indicator hQ
  have hpd : IsProbDensity p := by
    refine ⟨Set.indicator_nonneg fun _ _ ↦ by positivity,
      (integrableOn_const hQt).integrable_indicator hQ, ?_⟩
    rw [hp, integral_indicator_const _ hQ, measureReal_def, smul_eq_mul, mul_inv_cancel₀ hv.ne']
  have hpint : Integrable fun x ↦ negMulLog (p x) := by
    have : (fun x ↦ negMulLog (p x)) = Q.indicator fun _ ↦ negMulLog ((volume Q).toReal)⁻¹ := by
      funext x
      by_cases hx : x ∈ Q <;> simp [hp, hx]
    rw [this]
    exact (integrableOn_const hQt).integrable_indicator hQ
  have hp₂ : Integrable fun x : Fin n → ℝ ↦ (∑ i, x i ^ 2) * p x := by
    obtain ⟨R, hR⟩ := hQb.exists_norm_le
    refine (hpd.2.1.const_mul (n * R ^ 2)).mono'
      ((Measurable.aestronglyMeasurable (by fun_prop)).mul hpd.2.1.1) (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ Q
    · rw [norm_mul, norm_of_nonneg (hpd.1 x), norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (hpd.1 x)
      have h : ∀ i, x i ^ 2 ≤ R ^ 2 := fun i ↦ by
        have := (norm_le_pi_norm x i).trans (hR x hx)
        rw [norm_eq_abs] at this
        exact sq_le_sq' (neg_le_of_abs_le this) (le_of_abs_le this)
      simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h i
    · simp [hp, hx]
  have hsw : (fun y ↦ ∫ x, whiteNoiseDensity N (y - x) ∂(volume.withDensity fun x ↦
      ENNReal.ofReal (p x))) = fun y ↦ ∫ z, p (y - z) ∂(whiteNoise n N) := by
    funext y
    rw [integral_withDensity_ofReal hpm.aemeasurable hpd.1,
      whiteNoise_eq_withDensity_whiteNoiseDensity hN, integral_withDensity_ofReal
        (measurable_whiteNoiseDensity N).aemeasurable (isProbDensity_whiteNoiseDensity hN).1,
      ← integral_sub_left_eq_self (fun x ↦ p x * whiteNoiseDensity N (y - x)) volume y]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only [sub_sub_cancel]
    ring
  have hlow := diffEntropy_le_diffEntropy_integral_sub (whiteNoise n N) hpd hpint
    (integrable_negMulLog_integral_sub (whiteNoise n N)
      (integrable_and_integral_sum_sq_whiteNoise hN.le).1 hpm hpd hpint hp₂)
  rwa [diffEntropy_uniform hQ h₀ hQt, ← hsw] at hlow

/-- The squared excess of `|y|` over `A`. -/
private noncomputable def excess (A y : ℝ) : ℝ := max (|y| - A) 0 ^ 2

private theorem continuous_excess (A : ℝ) : Continuous (excess A) := by
  unfold excess; fun_prop

private theorem excess_nonneg (A y : ℝ) : 0 ≤ excess A y := sq_nonneg _

private theorem excess_le_sq {A : ℝ} (hA : 0 ≤ A) (y : ℝ) : excess A y ≤ y ^ 2 := by
  rw [excess, ← sq_abs y]
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) (abs_nonneg _)) 2

private theorem excess_add_le {A B x z : ℝ} (hx : |x| ≤ A) :
    excess (A + B) (x + z) ≤ excess B z := by
  refine pow_le_pow_left₀ (le_max_right _ _) (max_le_max ?_ le_rfl) 2
  linarith [abs_add_le x z]

private theorem tendsto_integral_excess (N : ℝ) :
    Tendsto (fun B : ℕ ↦ ∫ z, excess B z ∂(gaussianReal 0 N.toNNReal)) atTop (𝓝 0) := by
  have h : Tendsto (fun B : ℕ ↦ ∫ z, excess B z ∂(gaussianReal 0 N.toNNReal)) atTop
      (𝓝 (∫ _, (0 : ℝ) ∂(gaussianReal 0 N.toNNReal))) := by
    refine tendsto_integral_of_dominated_convergence (fun z ↦ z ^ 2)
      (fun B ↦ (continuous_excess B).aestronglyMeasurable)
      ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).1
        (memLp_id_gaussianReal 2))
      (fun B ↦ ae_of_all _ fun z ↦ ?_) (ae_of_all _ fun z ↦ ?_)
    · rw [norm_of_nonneg (excess_nonneg _ _)]
      exact excess_le_sq (Nat.cast_nonneg B) z
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨M, hM⟩ := exists_nat_ge |z|
      filter_upwards [eventually_ge_atTop M] with B hB
      have : (M : ℝ) ≤ B := by exact_mod_cast hB
      rw [excess, max_eq_right (by linarith)]; norm_num
  simpa using h

/-- The function that is `1` on `[-A, A]` and decreases outside like the density of the noise. -/
private noncomputable def plateau (N A y : ℝ) : ℝ := exp (-((2 * N)⁻¹ * excess A y))

private theorem plateau_pos (N A y : ℝ) : 0 < plateau N A y := exp_pos _

private theorem integral_plateau_le (hN : 0 < N) {A : ℝ} (hA : 0 ≤ A) :
    Integrable (plateau N A) ∧ 0 < ∫ y, plateau N A y ∧
      ∫ y, plateau N A y ≤ 2 * A + 2 * √(2 * π * N) := by
  have hb : 0 < (2 * N)⁻¹ := by positivity
  have hg : ∀ m : ℝ, Integrable (fun y ↦ exp (-(2 * N)⁻¹ * (y - m) ^ 2)) ∧
      ∫ y, exp (-(2 * N)⁻¹ * (y - m) ^ 2) = √(2 * π * N) := fun m ↦ by
    refine ⟨(integrable_exp_neg_mul_sq hb).comp_sub_right m, ?_⟩
    rw [integral_sub_right_eq_self (fun y ↦ exp (-(2 * N)⁻¹ * y ^ 2)) m, integral_gaussian]
    congr 1; field_simp
  have hi1 : Integrable ((Set.Icc (-A) A).indicator fun _ ↦ (1 : ℝ)) :=
    (integrable_indicator_iff measurableSet_Icc).2 (by simp)
  have hi := (hi1.add (hg A).1).add (hg (-A)).1
  have hc : Continuous (plateau N A) := by
    unfold plateau; have := continuous_excess A; fun_prop
  have hle : ∀ y, plateau N A y ≤ (Set.Icc (-A) A).indicator (fun _ ↦ (1 : ℝ)) y +
      exp (-(2 * N)⁻¹ * (y - A) ^ 2) + exp (-(2 * N)⁻¹ * (y - -A) ^ 2) := fun y ↦ by
    have p1 := exp_pos (-(2 * N)⁻¹ * (y - A) ^ 2)
    have p2 := exp_pos (-(2 * N)⁻¹ * (y - -A) ^ 2)
    by_cases h1 : |y| ≤ A
    · rw [Set.indicator_of_mem (abs_le.1 h1)]
      have : plateau N A y ≤ 1 := exp_le_one_iff.2 (by
        have := mul_nonneg hb.le (excess_nonneg A y); linarith)
      linarith
    · rw [Set.indicator_of_notMem fun h ↦ h1 (abs_le.2 h)]
      push Not at h1
      rcases abs_cases y with ⟨h2, _⟩ | ⟨h2, _⟩
      · have : plateau N A y = exp (-(2 * N)⁻¹ * (y - A) ^ 2) := by
          rw [plateau, excess, h2, max_eq_left (by linarith), neg_mul]
        linarith
      · have : plateau N A y = exp (-(2 * N)⁻¹ * (y - -A) ^ 2) := by
          rw [plateau, excess, h2, max_eq_left (by linarith), neg_mul]
          congr 3; ring
        linarith
  have hP : Integrable (plateau N A) := hi.mono' hc.aestronglyMeasurable (ae_of_all _ fun y ↦ by
    rw [norm_of_nonneg (plateau_pos N A y).le]; exact hle y)
  refine ⟨hP, ?_, ?_⟩
  · rw [integral_pos_iff_support_of_nonneg (fun y ↦ (plateau_pos N A y).le) hP]
    have : Function.support (plateau N A) = Set.univ :=
      Set.eq_univ_of_forall fun y ↦ (plateau_pos N A y).ne'
    rw [this]; simp
  · refine (integral_mono hP hi hle).trans (le_of_eq ?_)
    have e1 : ∫ y, (Set.Icc (-A) A).indicator (fun _ ↦ (1 : ℝ)) y = 2 * A := by
      rw [integral_indicator measurableSet_Icc]
      simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ,
        volume_real_Icc]
      rw [max_eq_left (by linarith)]; ring
    have i1 : Integrable fun y ↦ (Set.Icc (-A) A).indicator (fun _ ↦ (1 : ℝ)) y +
        exp (-(2 * N)⁻¹ * (y - A) ^ 2) := hi1.add (hg A).1
    simp only [Pi.add_apply]
    rw [integral_add i1 (hg (-A)).1, integral_add hi1 (hg A).1, e1, (hg A).2, (hg (-A)).2]
    ring

/-- The entropy of a received signal, for input samples bounded by `A`. -/
private theorem diffEntropy_received_le (hN : 0 < N) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, ∀ k, |x k| ≤ A) :
    diffEntropy (mixtureDensity (whiteNoiseDensity N) id μ) ≤
      n * (log (2 * (A + B) + 2 * √(2 * π * N)) +
        (2 * N)⁻¹ * ∫ z, excess B z ∂(gaussianReal 0 N.toNNReal)) := by
  obtain ⟨hPi, hP0, hPle⟩ := integral_plateau_le hN (add_nonneg hA hB)
  have hexm : ∀ (C : ℝ) i, Measurable fun y : Fin n → ℝ ↦ excess C (y i) := fun C i ↦
    (continuous_excess C).measurable.comp (measurable_pi_apply i)
  have hz : ∀ i : Fin n, Integrable (fun z : Fin n → ℝ ↦ excess B (z i)) (whiteNoise n N) ∧
      ∫ z, excess B (z i) ∂(whiteNoise n N) = ∫ z, excess B z ∂(gaussianReal 0 N.toNNReal) :=
    fun i ↦ by
      refine ⟨(moments_whiteNoise hN i).1.mono' (hexm B i).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_), ?_⟩
      · rw [norm_of_nonneg (excess_nonneg _ _)]; exact excess_le_sq hB _
      · have h := (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 N.toNNReal) i).map_eq
        rw [← h, integral_map (measurable_pi_apply i).aemeasurable
          (continuous_excess B).aestronglyMeasurable]
        rfl
  have hsq : ∀ i, Integrable (fun x : Fin n → ℝ ↦ x i ^ 2) μ := fun i ↦
    Integrable.of_bound ((measurable_pi_apply i).pow_const 2).aestronglyMeasurable (A ^ 2)
      (hμ.mono fun x hx ↦ by
        rw [norm_of_nonneg (sq_nonneg _)]
        exact sq_le_sq' (neg_le_of_abs_le (hx i)) (le_of_abs_le (hx i)))
  -- the comparison density has independent samples
  have hexp : (fun y : Fin n → ℝ ↦ exp (-((2 * N)⁻¹ * ∑ i, excess (A + B) (y i)))) =
      fun y ↦ ∏ i, plateau N (A + B) (y i) := by
    funext y
    simp only [plateau]
    rw [← exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
  have h := diffEntropy_received_le_log_integral_exp_add hN hsq
    (φ := fun y ↦ (2 * N)⁻¹ * ∑ i, excess (A + B) (y i))
    (ψ := fun z ↦ (2 * N)⁻¹ * ∑ i, excess B (z i))
    ((Finset.measurable_fun_sum _ fun i _ ↦ hexm (A + B) i).const_mul _)
    (fun y ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ excess_nonneg _ _))
    (by rw [hexp]; exact Integrable.fintype_prod fun _ ↦ hPi)
    ((integrable_finsetSum _ fun i _ ↦ (hz i).1).const_mul _)
    (hμ.mono fun x hx z ↦ mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ excess_add_le (hx i)) (by positivity))
  rw [hexp, integral_fintype_prod_volume_eq_prod fun (_ : Fin n) y ↦ plateau N (A + B) y,
    integral_const_mul, integral_finsetSum _ fun i _ ↦ (hz i).1] at h
  simp only [(hz _).2, Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, log_pow] at h
  have h2 := mul_le_mul_of_nonneg_left (log_le_log hP0 hPle) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  refine h.trans ?_
  linarith

/-- **The entropy of the received signal for a limitation of the samples.** For `ε > 0`, for all
large `S`: when the squares of the samples of the signal are at most `S`, the entropy of `n` samples
received through white Gaussian noise of power `N` is at most
`(n/2) log ((4S + 2πeN) (1 + ε))`. -/
theorem eventually_diffEntropy_received_le (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ S in atTop, ∀ (n : ℕ) (μ : Measure (Fin n → ℝ)), IsProbabilityMeasure μ →
      (∀ᵐ x ∂μ, ∀ k, x k ^ 2 ≤ S) →
      diffEntropy (fun y : Fin n → ℝ ↦ ∫ x, whiteNoiseDensity N (y - x) ∂μ) ≤
        n / 2 * log ((4 * S + 2 * π * exp 1 * N) * (1 + ε)) := by
  have hl : 0 < log (1 + ε) := log_pos (by linarith)
  obtain ⟨B, hB⟩ := ((tendsto_integral_excess N).eventually
    (gt_mem_nhds (by positivity : 0 < N * (log (1 + ε) / 2)))).exists
  set δ := ∫ z, excess B z ∂(gaussianReal 0 N.toNNReal) with hδ
  set D := B + √(2 * π * N) with hD
  have hlim : Tendsto (fun S : ℝ ↦ 2 * log (1 + D / √S)) atTop (𝓝 (2 * log (1 + 0))) := by
    have h1 : Tendsto (fun S : ℝ ↦ D / √S) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_sqrt_atTop
    exact ((h1.const_add 1).log (by norm_num)).const_mul 2
  rw [add_zero, log_one, mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds (by positivity : 0 < log (1 + ε) / 2)),
    eventually_gt_atTop 0] with S hS hS0 n μ _ hμ
  have hs : 0 < √S := sqrt_pos.2 hS0
  have h1 := diffEntropy_received_le (B := B) hN hs.le (Nat.cast_nonneg B)
    (hμ.mono fun x hx k ↦ abs_le_sqrt (hx k))
  change diffEntropy (mixtureDensity (whiteNoiseDensity N) id μ) ≤ _
  have hDn : 0 ≤ D := by positivity
  have e1 : 2 * (√S + B) + 2 * √(2 * π * N) = 2 * √S * (1 + D / √S) := by
    rw [hD]; field_simp; ring
  have e2 : log (2 * √S) = 1 / 2 * log (4 * S) := by
    rw [show 4 * S = (2 * √S) ^ 2 by rw [mul_pow, sq_sqrt hS0.le]; norm_num, log_pow]
    push_cast; ring
  rw [e1, log_mul (by positivity) (by positivity), e2, ← hδ] at h1
  have h2 : log (4 * S) ≤ log (4 * S + 2 * π * exp 1 * N) :=
    log_le_log (by positivity) (le_add_of_nonneg_right (by positivity))
  have h3 : (2 * N)⁻¹ * δ ≤ log (1 + ε) / 4 := by
    rw [inv_mul_le_iff₀ (by positivity)]; linarith
  rw [log_mul (by positivity) (by positivity)]
  have h4 : 1 / 2 * log (4 * S) + log (1 + D / √S) + (2 * N)⁻¹ * δ ≤
      1 / 2 * (log (4 * S + 2 * π * exp 1 * N) + log (1 + ε)) := by linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  linarith

/-- **The uniform samples nearly maximize the entropy of the received signal.** For `ε > 0`, for all
large `S`: among the signals whose samples have squares at most `S`, the independent samples uniform
on `[-√S, √S]`, which have the largest entropy, give a received signal whose entropy per sample is
within `ε` of the largest one. Proof: the entropy of the received signal is at least the entropy
`(n/2) log 4S` of the signal, and at most `(n/2) log ((4S + 2πeN) (1 + ε))`. -/
theorem eventually_diffEntropy_received_le_uniform_cube_add (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ S in atTop, ∀ (n : ℕ) (μ : Measure (Fin n → ℝ)), IsProbabilityMeasure μ →
      (∀ᵐ x ∂μ, ∀ k, x k ^ 2 ≤ S) →
      diffEntropy (fun y : Fin n → ℝ ↦ ∫ x, whiteNoiseDensity N (y - x) ∂μ) ≤
        diffEntropy (fun y : Fin n → ℝ ↦ ∫ x, whiteNoiseDensity N (y - x)
          ∂(volume.withDensity fun x ↦ ENNReal.ofReal
            ((Set.univ.pi fun _ : Fin n ↦ Set.Icc (-√S) √S).indicator
              (fun _ ↦ (1 / (2 * √S)) ^ n) x))) + n * ε := by
  have hε' : 0 < exp ε - 1 := by linarith [add_one_lt_exp hε.ne']
  have hlim : Tendsto (fun S : ℝ ↦ log (1 + 2 * π * exp 1 * N / (4 * S))) atTop
      (𝓝 (log (1 + 0))) :=
    ((tendsto_const_nhds.div_atTop
      (tendsto_id.const_mul_atTop four_pos)).const_add 1).log (by norm_num)
  rw [add_zero, log_one] at hlim
  filter_upwards [eventually_diffEntropy_received_le hN hε', hlim.eventually_lt_const hε,
    eventually_gt_atTop 0] with S hS hS1 hS0 n μ hμp hμ
  have hs : 0 < √S := sqrt_pos.2 hS0
  set Q := Set.univ.pi fun _ : Fin n ↦ Set.Icc (-√S) √S with hQ
  -- the received signal has at least the entropy of the uniform samples
  have hQm : MeasurableSet Q := .univ_pi fun _ ↦ measurableSet_Icc
  have hQv : volume Q = ENNReal.ofReal ((2 * √S) ^ n) := by
    rw [hQ, volume_pi_pi]
    simp only [volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by linarith)]
    congr 2; ring
  have hQi : ((volume Q).toReal)⁻¹ = (1 / (2 * √S)) ^ n := by
    rw [hQv, ENNReal.toReal_ofReal (by positivity), one_div, inv_pow]
  have hlow := log_volume_le_diffEntropy_received_uniform hN hQm
    (by rw [hQv, Ne, ENNReal.ofReal_eq_zero, not_le]; positivity)
    (Bornology.IsBounded.pi fun _ ↦ Metric.isBounded_Icc _ _)
  rw [← diffEntropy_uniform hQm (by rw [hQv, Ne, ENNReal.ofReal_eq_zero, not_le]; positivity)
    (by rw [hQv]; exact ENNReal.ofReal_ne_top), hQi, diffEntropy_uniform_cube hS0] at hlow
  refine (hS n μ hμp hμ).trans ((le_of_eq ?_).trans (add_le_add hlow
    (mul_le_mul_of_nonneg_left (show 1 / 2 * (log (1 + 2 * π * exp 1 * N / (4 * S)) + ε) ≤ ε by
      linarith) (Nat.cast_nonneg n))))
  rw [add_sub_cancel, log_mul (by positivity) (exp_pos _).ne', log_exp,
    show 4 * S + 2 * π * exp 1 * N = 4 * S * (1 + 2 * π * exp 1 * N / (4 * S)) by field_simp,
    log_mul (by positivity) (by positivity)]
  ring

/-- The capacity of `n` samples under the peak power `S`, for large `S`. -/
private theorem eventually_channelCapacity_peakConstraint_le (hW : 0 < W) (hN : 0 < N) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ S in atTop, ∀ n, channelCapacity (additiveNoiseKernel (whiteNoise n N))
      (peakConstraint W S n) ≤
        ENNReal.ofReal (n * (1 / 2 * log ((2 / (π * exp 1) * S + N) / N * (1 + ε)))) := by
  filter_upwards [eventually_diffEntropy_received_le hN hε, eventually_gt_atTop 0] with S hS hS0 n
  rw [whiteNoise_eq_withDensity_whiteNoiseDensity (n := n) hN,
    channelCapacity_additiveNoiseKernel_eq_iSup_of_subset (isProbDensity_whiteNoiseDensity hN)
      (diffEntropy_whiteNoiseDensity hN).1 (secondMoment_whiteNoiseDensity hN).1
      (peakConstraint_subset_powerConstraint hW)]
  refine iSup₂_le fun μ hμ ↦ ENNReal.ofReal_le_ofReal ?_
  have h1 := hS n μ hμ.1 (sq_le_of_mem_peakConstraint hW hμ)
  rw [(diffEntropy_whiteNoiseDensity hN).2]
  have e1 : (2 / (π * exp 1) * S + N) / N * (1 + ε) =
      (4 * S + 2 * π * exp 1 * N) * (1 + ε) / (2 * π * N * exp 1) := by
    have := exp_pos 1
    field_simp; ring
  rw [e1, log_div (by positivity) (by positivity), log_mul (by positivity) (exp_pos 1).ne', log_exp]
  linarith

/-- In white Gaussian noise of power `N`, the capacity per unit of time under the peak power `S` is
at most `W log (((2 / πe) S + N) / N · (1 + ε))` for all large `S`. -/
theorem capacityPerTimeLimsup_peakConstraint_le_of_large (hW : 0 < W) (hN : 0 < N) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ S in atTop, capacityPerTimeLimsup (fun n ↦ additiveNoiseKernel (whiteNoise n N))
      (fun n ↦ peakConstraint W S n) W ≤
        ENNReal.ofReal (W * log ((2 / (π * exp 1) * S + N) / N * (1 + ε))) := by
  filter_upwards [eventually_channelCapacity_peakConstraint_le hW hN hε] with S hS
  refine (capacityPerTimeLimsup_le (κ := fun n ↦ additiveNoiseKernel (whiteNoise n N))
    (S := fun n ↦ peakConstraint W S n) hW (tendsto_mul_div_nat _)
    (Eventually.of_forall hS)).trans (le_of_eq ?_)
  congr 1; ring

end Large

end InformationTheory
