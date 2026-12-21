module

public import InformationTheory.ContinuousChannel.PeakPowerPulse
public import InformationTheory.ContinuousChannel.PeakPowerUpper
public import InformationTheory.EntropyPower.SmallSignal

/-! # The capacity under a small peak power

As `S / N → 0`, the capacity per unit of time under the peak power `S`, in white Gaussian noise of
power `N`, is `W log (1 + S / N)` to the first order (`eventually_le_capacityPerTimeLiminf_small`,
`tendsto_capacityPerTimeLiminf_div`, `tendsto_capacityPerTimeLimsup_div`). It is never larger.

The signals that approach this rate are made of series of `t` samples of the same value `+a` or
`-a`, chosen at random with probability `1/2` for each series, passed through the filter of
triangular characteristic. The output is peak limited to `a`; its samples inside a series are close
to `±a`, so its average power is close to `a²` when `t` is large. The entropy of the sum of a series
and of the noise is given by the theorem on the sum of a noise and a small signal, with `t` fixed
and `a → 0`.

Two corrections have an effect that is negligible in the limit. The signals have finitely many
samples: the first and the last `G` input samples are `0`, and the amplitude is `a = √(θ S)` with
`θ < 1` (`abs_sum_trianglePulse_sinc_le`). The output of a series is perturbed by the others: the
energy of this interference is at most `4a²` for each series, against `t a²` for the signal
(`le_mutualInfoMeasure_blocks`).

## Main statements

* `InformationTheory.eventually_le_capacityPerTimeLiminf_small`
* `InformationTheory.tendsto_capacityPerTimeLiminf_div`,
  `InformationTheory.tendsto_capacityPerTimeLimsup_div`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal

namespace InformationTheory

section Signs

/-- The law of a fair random bit. -/
private noncomputable def fairBit : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

private instance : IsProbabilityMeasure fairBit := ⟨by
  simp only [fairBit, smul_apply, add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩

private theorem integral_fairBit (f : Bool → ℝ) :
    ∫ b, f b ∂fairBit = (f true + f false) / 2 := by
  rw [fairBit, integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
    (integrable_dirac (by simp)), integral_dirac, integral_dirac]
  simp; ring

/-- The sign `+1` or `-1` of a bit. -/
private def signOf (b : Bool) : ℝ := if b then 1 else -1

private theorem abs_signOf (b : Bool) : |signOf b| = 1 := by cases b <;> simp [signOf]

end Signs

section Series

/-- The output samples of a series of `t` input samples equal to `1`. -/
private noncomputable def seriesOut (t : ℕ) (i : Fin t) : ℝ :=
  ∑ k ∈ Finset.Ico (0 : ℤ) t, trianglePulse ((i : ℕ) - k)

private theorem seriesOut_nonneg (t : ℕ) (i : Fin t) : 0 ≤ seriesOut t i :=
  Finset.sum_nonneg fun _ _ ↦ trianglePulse_nonneg _

private theorem seriesOut_le_one (t : ℕ) (i : Fin t) : seriesOut t i ≤ 1 :=
  sum_le_hasSum _ (fun _ _ ↦ trianglePulse_nonneg _) (hasSum_trianglePulse (i : ℕ))

private theorem one_sub_edgeBound_le (t : ℕ) (i : Fin t) : 1 - edgeBound t i ≤ seriesOut t i := by
  have h : 1 ≤ seriesOut t i + edgeBound t i := by
    refine le_of_tendsto (hasSum_trianglePulse (i : ℕ)) ?_
    filter_upwards [eventually_ge_atTop (Finset.Ico (0 : ℤ) t)] with J hJ
    rw [← Finset.sum_sdiff hJ, add_comm]
    have h1 := abs_sum_trianglePulse_outside_le (a := 1) (x := fun _ ↦ 1) (b := 0)
      (K := J \ Finset.Ico (0 : ℤ) t) (fun _ ↦ by simp) (fun k hk ↦ by
        have := (Finset.mem_sdiff.1 hk).2
        rw [Finset.mem_Ico] at this; omega) i
    simp only [one_mul, zero_add] at h1
    exact add_le_add le_rfl ((le_abs_self _).trans h1)
  linarith

/-- The energy of the output of a series is close to `t`. -/
private theorem le_sum_sq_seriesOut (t : ℕ) : t - 4 * √t ≤ ∑ i, seriesOut t i ^ 2 := by
  have h1 : ∀ i, 1 - 2 * edgeBound t i ≤ seriesOut t i ^ 2 := fun i ↦ by
    have h2 := one_sub_edgeBound_le t i
    have h3 := seriesOut_nonneg t i
    nlinarith [sq_nonneg (seriesOut t i - 1)]
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin t))) ↦ h1 i
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h2
  linarith [sum_edgeBound_le t]

end Series

section Ensemble

variable {q t G : ℕ} {a : ℝ}

/-- The input sample at the time `k`, up to the amplitude: the sign of the series that contains
`k`. -/
private def signAt (G t : ℕ) (x : Fin q → Bool) (k : ℤ) : ℝ :=
  if h : ((k - G) / t).toNat < q then signOf (x ⟨((k - G) / t).toNat, h⟩) else 1

private theorem abs_signAt (x : Fin q → Bool) (k : ℤ) : |signAt G t x k| ≤ 1 := by
  unfold signAt; split_ifs
  · exact (abs_signOf _).le
  · simp

/-- The times of the series `b`. -/
private def seriesTimes (G t b : ℕ) : Finset ℤ := Finset.Ico (G + t * b : ℤ) (G + t * b + t)

private theorem index_of_mem {b : ℕ} {k : ℤ} (hk : k ∈ seriesTimes G t b) :
    ((k - G) / t).toNat = b := by
  rw [seriesTimes, Finset.mem_Ico] at hk
  have ht : (0 : ℤ) < t := by omega
  have : (k - G) / t = b := by
    rw [Int.ediv_eq_iff_of_pos ht]
    constructor <;> nlinarith
  rw [this]; simp

private theorem signAt_of_mem {x : Fin q → Bool} {b : Fin q} {k : ℤ}
    (hk : k ∈ seriesTimes G t b) : signAt G t x k = signOf (x b) := by
  have h := index_of_mem hk
  have h' : ((k - G) / t).toNat < q := h ▸ b.2
  rw [signAt, dite_eq_left h']
  congr 2
  exact Fin.ext h

/-- All the times with an input sample that is not `0`. -/
private def inputTimes (G t q : ℕ) : Finset ℤ := Finset.Ico (G : ℤ) (G + t * q)

private theorem seriesTimes_subset (b : Fin q) : seriesTimes G t b ⊆ inputTimes G t q := by
  intro k hk
  rw [seriesTimes, Finset.mem_Ico] at hk
  rw [inputTimes, Finset.mem_Ico]
  have h1 : ((b : ℕ) : ℤ) + 1 ≤ q := by have := b.2; omega
  have h2 : (0 : ℤ) ≤ t * (b : ℕ) := by positivity
  have h3 : (t : ℤ) * ((b : ℕ) + 1) ≤ t * q := mul_le_mul_of_nonneg_left h1 (by positivity)
  constructor <;> linarith

private theorem signAt_update {x : Fin q → Bool} {b : Fin q} {c : Bool} {k : ℤ}
    (hk : k ∈ inputTimes G t q \ seriesTimes G t b) :
    signAt G t (Function.update x b c) k = signAt G t x k := by
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hk
  unfold signAt
  split_ifs with h
  · rw [Function.update_of_ne]
    intro hb
    apply h2
    have hb' : ((k - G) / t).toNat = b := congrArg Fin.val hb
    rw [inputTimes, Finset.mem_Ico] at h1
    have ht : (0 : ℤ) < t := by
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · subst h0; simp at h1; omega
      · exact_mod_cast h0
    have h3 : 0 ≤ (k - G) / t := Int.ediv_nonneg (by omega) ht.le
    have h4 : (k - G) / t = (b : ℕ) := by omega
    have h5 := Int.emod_add_mul_ediv (k - G) t
    have h6 := Int.emod_nonneg (k - G) ht.ne'
    have h7 := Int.emod_lt_of_pos (k - G) ht
    rw [h4] at h5
    rw [seriesTimes, Finset.mem_Ico]
    constructor <;> linarith
  · rfl

/-- The first `n` samples of the filter output, for the amplitude `a` and the signs `x`. -/
private noncomputable def seriesSignal (G t n : ℕ) (a : ℝ) (x : Fin q → Bool) (j : Fin n) : ℝ :=
  ∑ k ∈ inputTimes G t q, a * signAt G t x k * trianglePulse ((j : ℕ) - k)

/-- The law of the signal made of series satisfies the peak limitation. -/
private theorem map_seriesSignal_mem_peakConstraint {n : ℕ} {S W : ℝ} (ha : 0 ≤ a)
    (hn : 2 * G + t * q ≤ n) (hS : 0 ≤ S) (haS : a * (1 + 2 / √(G + 1)) ≤ √S) :
    (Measure.pi fun _ : Fin q ↦ fairBit).map (seriesSignal G t n a) ∈ peakConstraint W S n := by
  have hm : Measurable (seriesSignal (q := q) G t n a) := measurable_of_countable _
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, ?_⟩
  have hset : MeasurableSet {y : Fin n → ℝ | ∀ u : ℝ,
      (∑ k : Fin n, y k * sinc (π * (2 * W * u - (k : ℕ)))) ^ 2 ≤ S} := by
    rw [Set.ofPred_forall]
    exact (isClosed_iInter fun u ↦ isClosed_le (by fun_prop) continuous_const).measurableSet
  rw [ae_map_iff hm.aemeasurable hset]
  refine ae_of_all _ fun x u ↦ ?_
  have h := abs_sum_trianglePulse_sinc_le (n := n) (G := G) (a := a)
    (x := fun k ↦ a * signAt G t x k) (K := inputTimes G t q) (fun k ↦ by
      rw [abs_mul, abs_of_nonneg ha]; exact mul_le_of_le_one_right ha (abs_signAt x k))
    (fun k hk ↦ by
      rw [inputTimes, Finset.mem_Ico] at hk
      have : (2 * G + t * q : ℤ) ≤ n := by exact_mod_cast hn
      omega) (2 * W * u)
  rw [← sq_abs, ← sq_sqrt hS]
  exact pow_le_pow_left₀ (abs_nonneg _) (h.trans haS) 2

/-- The rate of the signal made of series: for each series, the entropy gained from its own output,
less `4a² / 2N`. -/
private theorem le_channelCapacity_series {n : ℕ} {S W N : ℝ} (hN : 0 < N) (ha : 0 ≤ a)
    (hn : 2 * G + t * q ≤ n) (hS : 0 ≤ S) (haS : a * (1 + 2 / √(G + 1)) ≤ √S) :
    ENNReal.ofReal (q * (diffEntropy (mixtureDensity (whiteNoiseDensity N)
        (fun c i ↦ a * (signOf c * seriesOut t i)) fairBit) -
        diffEntropy (whiteNoiseDensity (n := t) N) - 4 * a ^ 2 / (2 * N))) ≤
      channelCapacity (additiveNoiseKernel (whiteNoise n N)) (peakConstraint W S n) := by
  refine le_trans ?_ (le_biSup (fun μ ↦ mutualInfoMeasure (μ ⊗ₘ additiveNoiseKernel
    (whiteNoise n N))) (map_seriesSignal_mem_peakConstraint (q := q) (t := t) ha hn hS haS))
  have hlt : ∀ (b : Fin q) (i : Fin t), G + t * (b : ℕ) + i < n := fun b i ↦ by
    have h1 : t * ((b : ℕ) + 1) ≤ t * q := Nat.mul_le_mul_left t b.2
    have := i.2
    rw [mul_add, mul_one] at h1; omega
  refine le_mutualInfoMeasure_blocks (K := a) hN (measurable_of_countable _) (fun c i ↦ ?_)
    (measurable_of_countable _) (e := fun b i ↦ ⟨G + t * (b : ℕ) + i, hlt b i⟩)
    (fun b i j h ↦ Fin.ext (by simpa using h))
    (R := fun x b i ↦ ∑ k ∈ inputTimes G t q \ seriesTimes G t b,
      a * signAt G t x k * trianglePulse ((G + t * (b : ℕ) : ℤ) + (i : ℕ) - k))
    (fun x b i ↦ ?_) (fun x b c ↦ ?_) (fun x b ↦ ?_)
  · rw [abs_mul, abs_of_nonneg ha, abs_mul, abs_signOf, one_mul,
      abs_of_nonneg (seriesOut_nonneg t i)]
    exact mul_le_of_le_one_right ha (seriesOut_le_one t i)
  · simp only [seriesSignal]
    rw [← Finset.sum_sdiff (seriesTimes_subset (G := G) (t := t) b), add_comm]
    push_cast
    congr 1
    have h1 : ∀ k ∈ seriesTimes G t b, a * signAt G t x k *
        trianglePulse ((G : ℤ) + t * (b : ℕ) + (i : ℕ) - k) =
        a * signOf (x b) * trianglePulse ((G : ℤ) + t * (b : ℕ) + (i : ℕ) - k) := fun k hk ↦ by
      rw [signAt_of_mem hk]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, mul_assoc]
    congr 2
    rw [seriesOut, seriesTimes]
    refine Finset.sum_bij' (fun k _ ↦ k - (G + t * (b : ℕ))) (fun k _ ↦ k + (G + t * (b : ℕ)))
      ?_ ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Ico] at hk ⊢; constructor <;> linarith
    · intro k hk; rw [Finset.mem_Ico] at hk ⊢; constructor <;> linarith
    · intro k _; ring
    · intro k _; ring
    · intro k _; congr 1; ring
  · funext i
    exact Finset.sum_congr rfl fun k hk ↦ by rw [signAt_update hk]
  · have h1 : ∀ i : Fin t, (∑ k ∈ inputTimes G t q \ seriesTimes G t b, a * signAt G t x k *
        trianglePulse ((G + t * (b : ℕ) : ℤ) + (i : ℕ) - k)) ^ 2 ≤ a ^ 2 * edgeBound t i ^ 2 :=
      fun i ↦ by
        rw [← mul_pow, ← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) (abs_sum_trianglePulse_outside_le (fun k ↦ ?_)
          (fun k hk ↦ ?_) i) 2
        · rw [abs_mul, abs_of_nonneg ha]; exact mul_le_of_le_one_right ha (abs_signAt x k)
        · have := (Finset.mem_sdiff.1 hk).2
          rw [seriesTimes, Finset.mem_Ico] at this
          by_contra hc; push Not at hc; exact this hc
    refine (Finset.sum_le_sum fun i _ ↦ h1 i).trans ?_
    rw [← Finset.mul_sum]
    nlinarith [sum_sq_edgeBound_le t, sq_nonneg a]

/-- The theorem on the sum of a noise and a small signal, for a series of `t` samples: the entropy
gained is at least `(t/2) log (1 + η τ / N)` for the amplitude `√τ`, when `η` is less than the power
of the output of the series of amplitude `1`. -/
private theorem eventually_le_diffEntropy_series {N : ℝ} (hN : 0 < N) (ht : 0 < t) {η : ℝ}
    (hη0 : 0 ≤ η) (hη : η < (∑ i, seriesOut t i ^ 2) / t) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), t / 2 * log (1 + η * τ / N) ≤
      diffEntropy (mixtureDensity (whiteNoiseDensity N)
        (fun c i ↦ √τ * (signOf c * seriesOut t i)) fairBit) -
        diffEntropy (whiteNoiseDensity (n := t) N) := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  set w : Bool → Fin t → ℝ := fun c i ↦ signOf c * seriesOut t i with hw
  have hwm : Measurable w := measurable_of_countable _
  set μ := fairBit.map w with hμ
  have hμp : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hwm.aemeasurable).2 inferInstance
  have h₂ : Integrable (fun s : Fin t → ℝ ↦ ∑ i, s i ^ 2) μ := by
    rw [hμ, integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop))
      hwm.aemeasurable]
    exact Integrable.of_finite
  have hvar : ∑ i, variance (fun s : Fin t → ℝ ↦ s i) μ = ∑ i, seriesOut t i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [variance_eq_integral (measurable_pi_apply i).aemeasurable, hμ,
      integral_map hwm.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
      integral_map hwm.aemeasurable (measurable_pi_apply i).aestronglyMeasurable,
      integral_fairBit, integral_fairBit]
    simp only [hw, signOf]
    norm_num
  have h := tendsto_entropyPower_gaussian_add_sub_div ht hN μ h₂
  rw [hvar] at h
  filter_upwards [h.eventually (lt_mem_nhds hη), self_mem_nhdsWithin] with τ h1 h2
  have hτ : 0 < τ := h2
  have h3 : (fun x : Fin t → ℝ ↦ ∫ s, ∏ i, gaussianPDFReal 0 N.toNNReal (x i - √τ * s i) ∂μ) =
      mixtureDensity (whiteNoiseDensity N) (fun c i ↦ √τ * (signOf c * seriesOut t i))
        fairBit := by
    funext x
    have hc : Measurable fun s : Fin t → ℝ ↦ ∏ i, gaussianPDFReal 0 N.toNNReal (x i - √τ * s i) :=
      Finset.measurable_fun_prod _ fun i _ ↦ (measurable_gaussianPDFReal _ _).comp
        (measurable_const.sub ((measurable_pi_apply i).const_mul _))
    rw [hμ, integral_map hwm.aemeasurable hc.aestronglyMeasurable]
    rfl
  rw [h3, lt_div_iff₀ hτ, entropyPower_eq_mul_exp ht hN] at h1
  set Δ := diffEntropy (mixtureDensity (whiteNoiseDensity N)
    (fun c i ↦ √τ * (signOf c * seriesOut t i)) fairBit) -
      diffEntropy (whiteNoiseDensity (n := t) N) with hΔ
  have h4 : 1 + η * τ / N ≤ exp (2 / t * Δ) := by
    rw [← sub_nonneg]
    have : 0 ≤ (N * exp (2 / t * Δ) - N - η * τ) / N := div_nonneg (by linarith) hN.le
    refine this.trans (le_of_eq ?_)
    field_simp
    ring
  have h5 := (log_le_iff_le_exp (by positivity)).2 h4
  calc t / 2 * log (1 + η * τ / N) ≤ t / 2 * (2 / t * Δ) := by gcongr
    _ = Δ := by field_simp

end Ensemble

section Small

variable {W N : ℝ}

/-- For every `η < 1` and all small `S`, the lower capacity per unit of time under the peak power
`S` is at least `η W log (1 + S / N)`. -/
theorem eventually_le_capacityPerTimeLiminf_small (hW : 0 < W) (hN : 0 < N) {η : ℝ} (hη0 : 0 < η)
    (hη : η < 1) :
    ∀ᶠ S in 𝓝[>] (0 : ℝ), ENNReal.ofReal (η * (W * log (1 + S / N))) ≤
      capacityPerTimeLiminf (fun n ↦ additiveNoiseKernel (whiteNoise n N))
        (fun n ↦ peakConstraint W S n) W := by
  -- the amplitude factor
  obtain ⟨θ, hθ, hθ1⟩ := exists_between hη
  have hθ0 : 0 < θ := hη0.trans hθ
  -- the length of the guard intervals
  have hcast : Tendsto (fun G : ℕ ↦ √((G : ℝ) + 1)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hG : Tendsto (fun G : ℕ ↦ √θ * (1 + 2 / √((G : ℝ) + 1))) atTop (𝓝 (√θ * (1 + 0))) :=
    ((tendsto_const_nhds.div_atTop hcast).const_add 1).const_mul _
  have hsθ : √θ * (1 + 0) < 1 := by
    rw [add_zero, mul_one]; exact (sqrt_lt' one_pos).2 (by simpa using hθ1)
  obtain ⟨G, hG⟩ := (hG.eventually (gt_mem_nhds hsθ)).exists
  -- the length of the series
  have hT : Tendsto (fun t : ℕ ↦ θ * (1 - 4 / √(t : ℝ) - 4 / (t : ℝ))) atTop
      (𝓝 (θ * (1 - 0 - 0))) :=
    ((tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))).sub
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).const_mul θ
  obtain ⟨t, htη, ht⟩ := ((hT.eventually (lt_mem_nhds (by simpa using hθ))).and
    (eventually_gt_atTop 0)).exists
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  -- the power of the output of a series
  have hpow : 1 - 4 / √(t : ℝ) ≤ (∑ i, seriesOut t i ^ 2) / t := by
    rw [le_div_iff₀ ht']
    refine (le_of_eq ?_).trans (le_sum_sq_seriesOut t)
    have hs : 0 < √(t : ℝ) := sqrt_pos.2 ht'
    have h1 : (t : ℝ) = √t * √t := (mul_self_sqrt ht'.le).symm
    rw [sub_mul, one_mul, div_mul_eq_mul_div]
    congr 1
    rw [div_eq_iff hs.ne']
    linear_combination 4 * h1
  have hη1 : η / θ + 4 / t < 1 - 4 / √(t : ℝ) := by
    have : η / θ < 1 - 4 / √(t : ℝ) - 4 / t := by rw [div_lt_iff₀ hθ0]; linarith
    linarith
  obtain ⟨η', h1η', h2η'⟩ := exists_between hη1
  have hη'0 : 0 < η' := lt_trans (by positivity) h1η'
  have hηθ : η < θ * (η' - 4 / t) := by
    have : η / θ < η' - 4 / t := by linarith
    rwa [div_lt_iff₀ hθ0, mul_comm] at this
  -- small signals
  have hsmall := eventually_le_diffEntropy_series hN ht hη'0.le (h2η'.trans_le hpow)
  have hscale : Tendsto (fun S : ℝ ↦ θ * S) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun S : ℝ ↦ θ * S) (𝓝 0) (𝓝 (θ * 0)) :=
        Continuous.tendsto (by fun_prop) 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with S hS
      exact mul_pos hθ0 hS
  have hlim : Tendsto (fun S : ℝ ↦ η' * θ / (1 + η' * θ * S / N) - 4 * θ / t) (𝓝[>] 0)
      (𝓝 (η' * θ / (1 + η' * θ * 0 / N) - 4 * θ / t)) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    refine ContinuousAt.tendsto ?_
    refine ContinuousAt.sub (ContinuousAt.div (by fun_prop) (by fun_prop) (by simp))
      (by fun_prop)
  have hlt : η < η' * θ / (1 + η' * θ * 0 / N) - 4 * θ / t := by
    have : η' * θ / (1 + η' * θ * 0 / N) - 4 * θ / t = θ * (η' - 4 / t) := by simp; ring
    rwa [this]
  filter_upwards [hscale.eventually hsmall, hlim.eventually (lt_mem_nhds hlt),
    self_mem_nhdsWithin] with S h1 h2 hS'
  have hS : 0 < S := hS'
  have hx : 0 < S / N := div_pos hS hN
  -- the gain of a series
  set Δ := diffEntropy (mixtureDensity (whiteNoiseDensity N)
    (fun c i ↦ √(θ * S) * (signOf c * seriesOut t i)) fairBit) -
      diffEntropy (whiteNoiseDensity (n := t) N) with hΔ
  have hlogx : log (1 + S / N) ≤ S / N := by
    have := log_le_sub_one_of_pos (by positivity : 0 < 1 + S / N); linarith
  have hlogx0 : 0 ≤ log (1 + S / N) := log_nonneg (by linarith)
  have hgain : t * (η / 2 * log (1 + S / N)) ≤ Δ - 4 * √(θ * S) ^ 2 / (2 * N) := by
    set y := η' * (θ * S) / N with hy
    have hy0 : 0 < y := by positivity
    have h3 : y / (1 + y) ≤ log (1 + y) := by
      have h4 := one_sub_inv_le_log_of_pos (by positivity : 0 < 1 + y)
      refine le_trans (le_of_eq ?_) h4
      field_simp; ring
    have h5 : η' * θ / (1 + η' * θ * S / N) * (S / N) = y / (1 + y) := by
      rw [hy]; field_simp
    have h6 := mul_lt_mul_of_pos_right h2 hx
    rw [sub_mul, h5] at h6
    rw [sq_sqrt (by positivity)]
    have h7 : η * log (1 + S / N) ≤ η * (S / N) := mul_le_mul_of_nonneg_left hlogx hη0.le
    have h8 : η * log (1 + S / N) ≤ log (1 + y) - 4 * θ / t * (S / N) := by linarith
    have h9 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ (t : ℝ) / 2)
    have h10 : (t : ℝ) / 2 * (4 * θ / t * (S / N)) = 4 * (θ * S) / (2 * N) := by
      field_simp
    rw [mul_sub, h10] at h9
    linarith
  -- the capacities of the blocks
  have hamp : √(θ * S) * (1 + 2 / √((G : ℝ) + 1)) ≤ √S := by
    rw [sqrt_mul hθ0.le]
    calc √θ * √S * (1 + 2 / √((G : ℝ) + 1)) = √θ * (1 + 2 / √((G : ℝ) + 1)) * √S := by ring
      _ ≤ 1 * √S := by gcongr
      _ = √S := one_mul _
  have hcap : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (((n : ℝ) - (2 * G + t)) * (η / 2 * log (1 + S / N))) ≤
      channelCapacity (additiveNoiseKernel (whiteNoise n N)) (peakConstraint W S n) := by
    filter_upwards [eventually_ge_atTop (2 * G)] with n hn
    set q := (n - 2 * G) / t with hq
    have hq1 : t * q ≤ n - 2 * G := Nat.mul_div_le _ _
    have hq2 : n - 2 * G < t * (q + 1) := Nat.lt_mul_div_succ _ ht
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (le_channelCapacity_series (q := q) (t := t)
      (G := G) hN (sqrt_nonneg (θ * S)) (by omega) hS.le hamp)
    have h3 : (n : ℝ) - (2 * G + t) ≤ q * t := by
      have : n < t * q + t + 2 * G := by rw [mul_add, mul_one] at hq2; omega
      have h4 : (n : ℝ) < t * q + t + 2 * G := by exact_mod_cast this
      linarith
    calc _ ≤ q * t * (η / 2 * log (1 + S / N)) :=
          mul_le_mul_of_nonneg_right h3 (mul_nonneg (by positivity) hlogx0)
      _ = q * (t * (η / 2 * log (1 + S / N))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hgain (Nat.cast_nonneg _)
  have hrate : Tendsto (fun n : ℕ ↦
      ((n : ℝ) - (2 * G + t)) * (η / 2 * log (1 + S / N)) / (n : ℝ)) atTop
      (𝓝 (η / 2 * log (1 + S / N))) := by
    have h3 : Tendsto (fun n : ℕ ↦ (1 - (2 * G + t) / (n : ℝ)) * (η / 2 * log (1 + S / N))) atTop
        (𝓝 ((1 - 0) * (η / 2 * log (1 + S / N)))) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        tendsto_natCast_atTop_atTop)).mul_const _
    rw [sub_zero, one_mul] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  refine le_trans (le_of_eq ?_) (le_capacityPerTimeLiminf
    (κ := fun n ↦ additiveNoiseKernel (whiteNoise n N)) (S := fun n ↦ peakConstraint W S n)
    hW hrate hcap)
  congr 1; ring

private theorem eventually_mem_Icc_small (hW : 0 < W) (hN : 0 < N) {η : ℝ} (hη0 : 0 < η)
    (hη : η < 1) {C : ℝ → ℝ≥0∞}
    (h1 : ∀ S, capacityPerTimeLiminf (fun n ↦ additiveNoiseKernel (whiteNoise n N))
      (fun n ↦ peakConstraint W S n) W ≤ C S)
    (h2 : ∀ S, C S ≤ capacityPerTimeLimsup (fun n ↦ additiveNoiseKernel (whiteNoise n N))
      (fun n ↦ peakConstraint W S n) W) :
    ∀ᶠ S in 𝓝[>] (0 : ℝ), (C S).toReal / (W * log (1 + S / N)) ∈ Set.Icc η 1 := by
  filter_upwards [eventually_le_capacityPerTimeLiminf_small hW hN hη0 hη,
    self_mem_nhdsWithin] with S h3 hS'
  have hS : 0 < S := hS'
  have hl : 0 < W * log (1 + S / N) :=
    mul_pos hW (log_pos (by have := div_pos hS hN; linarith))
  have h4 := (h2 S).trans (capacityPerTimeLimsup_peakConstraint_le hW hS.le hN)
  have hfin : C S ≠ ⊤ := (h4.trans_lt ENNReal.ofReal_lt_top).ne
  constructor
  · rw [le_div_iff₀ hl]
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 (h3.trans (h1 S))
  · rw [div_le_one hl]
    exact ENNReal.toReal_le_of_le_ofReal hl.le h4

private theorem tendsto_div_small (hW : 0 < W) (hN : 0 < N) {C : ℝ → ℝ≥0∞}
    (h1 : ∀ S, capacityPerTimeLiminf (fun n ↦ additiveNoiseKernel (whiteNoise n N))
      (fun n ↦ peakConstraint W S n) W ≤ C S)
    (h2 : ∀ S, C S ≤ capacityPerTimeLimsup (fun n ↦ additiveNoiseKernel (whiteNoise n N))
      (fun n ↦ peakConstraint W S n) W) :
    Tendsto (fun S ↦ (C S).toReal / (W * log (1 + S / N))) (𝓝[>] 0) (𝓝 1) := by
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨η, h3, h4⟩ := exists_between (max_lt hb one_pos)
    filter_upwards [eventually_mem_Icc_small hW hN ((le_max_right b 0).trans_lt h3) h4 h1 h2]
      with S hS
    exact ((le_max_left b 0).trans_lt h3).trans_le hS.1
  · filter_upwards [eventually_mem_Icc_small hW hN (η := 1 / 2) (by norm_num) (by norm_num)
      h1 h2] with S hS
    exact hS.2.trans_lt hb

/-- As `S → 0`, the ratio of the lower capacity per unit of time under the peak power `S` to
`W log (1 + S / N)` tends to `1`. -/
theorem tendsto_capacityPerTimeLiminf_div (hW : 0 < W) (hN : 0 < N) :
    Tendsto (fun S ↦ (capacityPerTimeLiminf (fun n ↦ additiveNoiseKernel (whiteNoise n N))
      (fun n ↦ peakConstraint W S n) W).toReal / (W * log (1 + S / N))) (𝓝[>] 0) (𝓝 1) :=
  tendsto_div_small hW hN (fun _ ↦ le_rfl) fun _ ↦ capacityPerTimeLiminf_le_limsup

/-- As `S → 0`, the ratio of the upper capacity per unit of time under the peak power `S` to
`W log (1 + S / N)` tends to `1`. -/
theorem tendsto_capacityPerTimeLimsup_div (hW : 0 < W) (hN : 0 < N) :
    Tendsto (fun S ↦ (capacityPerTimeLimsup (fun n ↦ additiveNoiseKernel (whiteNoise n N))
      (fun n ↦ peakConstraint W S n) W).toReal / (W * log (1 + S / N))) (𝓝[>] 0) (𝓝 1) :=
  tendsto_div_small hW hN (fun _ ↦ capacityPerTimeLiminf_le_limsup) fun _ ↦ le_rfl

end Small

end InformationTheory
