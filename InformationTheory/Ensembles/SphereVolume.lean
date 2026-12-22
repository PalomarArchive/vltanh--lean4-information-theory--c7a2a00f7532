module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # The volume of a sphere in many dimensions

The ball of squared radius `n a` in `ℝⁿ` has the volume `(π n a)^{n/2} / Γ(n/2 + 1)`. By Stirling's
formula, the logarithm of this volume divided by `n` tends to `log √(2πe a)`.

## Main statements

* `InformationTheory.log_volume_sum_sq_le`: the logarithm of the volume.
* `InformationTheory.tendsto_logVolumeTerm`: its asymptotic value.
-/

@[expose] public section

open MeasureTheory Real Filter Topology

namespace InformationTheory

/-- The logarithm of the volume of the ball of squared radius `n` in `ℝⁿ`, divided by `n`. -/
noncomputable def logVolumeTerm (n : ℕ) : ℝ :=
  1 / 2 * log n + 1 / 2 * log π - log (Gamma (n / 2 + 1)) / n

/-- The logarithm of the volume of the ball of squared radius `n a` in `ℝⁿ`. -/
theorem log_volume_sum_sq_le {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a) :
    log (volume {x : Fin n → ℝ | ∑ i, x i ^ 2 ≤ n * a}).toReal / n =
      1 / 2 * log a + logVolumeTerm n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := EuclideanSpace.volume_closedBall (Fin n) 0 √(n * a)
  have hset : (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) √(n * a))) =
      volume {x : Fin n → ℝ | ∑ i, x i ^ 2 ≤ n * a} := by
    rw [← (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
      Metric.isClosed_closedBall.measurableSet.nullMeasurableSet]
    congr 1
    ext x
    simp only [Set.mem_preimage, mem_closedBall_zero_iff, EuclideanSpace.norm_eq, norm_eq_abs,
      sq_abs, Set.mem_ofPred_eq]
    exact sqrt_le_sqrt_iff (by positivity)
  have hG : 0 < Gamma ((n : ℝ) / 2 + 1) := Gamma_pos_of_pos (by positivity)
  rw [← hset, h, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (sqrt_nonneg _),
    ENNReal.toReal_ofReal (by positivity), Fintype.card_fin,
    log_mul (by positivity) (by positivity), log_div (by positivity) hG.ne', log_pow, log_pow,
    log_sqrt (by positivity),
    log_sqrt pi_pos.le, log_mul hn'.ne' ha.ne', logVolumeTerm]
  field_simp
  ring

/-- `log n! / n - log n → -1`. -/
theorem tendsto_log_factorial_div : Tendsto (fun n : ℕ ↦ log (n.factorial) / n - log n) atTop
    (𝓝 (-1)) := by
  have h1 : Tendsto (fun n : ℕ ↦ log (Stirling.stirlingSeq n) * (n : ℝ)⁻¹) atTop
      (𝓝 (log √π * 0)) :=
    ((continuousAt_log (sqrt_pos.2 pi_pos).ne').tendsto.comp
      Stirling.tendsto_stirlingSeq_sqrt_pi).mul tendsto_inv_atTop_nhds_zero_nat
  have h2 : Tendsto (fun n : ℕ ↦ log (n : ℝ) / n) atTop (𝓝 0) :=
    (isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  have h3 := (h1.add ((h2.const_mul (1 / 2)).add
    (tendsto_inv_atTop_nhds_zero_nat.const_mul (1 / 2 * log 2)))).add_const (-1)
  simp only [mul_zero, add_zero, zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Stirling.log_stirlingSeq_formula, log_div hn'.ne' (exp_pos 1).ne', log_exp,
    log_mul two_ne_zero hn'.ne']
  field_simp
  ring

/-- `log √(2πe a)` is the limit of the logarithm of the volume of the ball of squared radius `n a`,
divided by `n`: the case `a = 1`. -/
theorem tendsto_logVolumeTerm : Tendsto logVolumeTerm atTop (𝓝 (1 / 2 * log (2 * π * exp 1))) := by
  have hhalf : ∀ n : ℕ, 3 ≤ n → ∃ t ∈ Set.Icc (0 : ℝ) (1 / 2 * log n),
      log (Gamma ((n : ℝ) / 2 + 1)) =
        1 / 2 * (log n.factorial - n * log 2 + 1 / 2 * log π) + t := by
    intro n hn
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    set s : ℝ := (n + 1) / 2 with hs
    have hs2 : 2 ≤ s := by rw [hs]; linarith
    have hsp : 0 < Gamma s := Gamma_pos_of_pos (by linarith)
    have hsp' : 0 < Gamma (s + 1 / 2) := Gamma_pos_of_pos (by linarith)
    have hdup := Gamma_mul_Gamma_add_half s
    have e1 : 2 * s = n + 1 := by rw [hs]; ring
    have e2 : (1 : ℝ) - (n + 1) = -n := by ring
    have e3 : (n : ℝ) / 2 + 1 = s + 1 / 2 := by rw [hs]; ring
    rw [e1, Gamma_nat_eq_factorial, e2] at hdup
    have h1 : log (Gamma s) + log (Gamma (s + 1 / 2)) =
        log n.factorial - n * log 2 + 1 / 2 * log π := by
      rw [← log_mul hsp.ne' hsp'.ne', hdup, log_mul (by positivity) (by positivity),
        log_mul (by positivity) (by positivity), log_rpow two_pos, log_sqrt pi_pos.le]
      ring
    have h2 : Gamma s ≤ Gamma (s + 1 / 2) :=
      Gamma_strictMonoOn_Ici.monotoneOn hs2 (by simp only [Set.mem_Ici]; linarith) (by linarith)
    have h3 : Gamma (s + 1 / 2) ≤ Gamma (s + 1) :=
      Gamma_strictMonoOn_Ici.monotoneOn (by simp only [Set.mem_Ici]; linarith)
        (by simp only [Set.mem_Ici]; linarith) (by linarith)
    rw [Gamma_add_one (by linarith)] at h3
    have h2' := log_le_log hsp h2
    have h3' := log_le_log hsp' h3
    rw [log_mul (by linarith) hsp.ne'] at h3'
    have h4 : log s ≤ log n := log_le_log (by linarith) (by rw [hs]; linarith)
    rw [e3]
    exact ⟨log (Gamma (s + 1 / 2)) - 1 / 2 * (log n.factorial - n * log 2 + 1 / 2 * log π),
      ⟨by linarith, by linarith⟩, by ring⟩
  have h2 : Tendsto (fun n : ℕ ↦ 1 / 2 * log (n : ℝ) / n) atTop (𝓝 0) := by
    have := ((isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop).const_mul (1 / 2 : ℝ)
    simp only [mul_zero] at this
    exact this.congr fun n ↦ by simp [mul_div_assoc]
  choose! t ht hteq using hhalf
  have ht0 : Tendsto (fun n : ℕ ↦ t n / n) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ h2
    · filter_upwards [eventually_ge_atTop 3] with n hn
      exact div_nonneg (ht n hn).1 (Nat.cast_nonneg n)
    · filter_upwards [eventually_ge_atTop 3] with n hn
      exact div_le_div_of_nonneg_right (ht n hn).2 (Nat.cast_nonneg n)
  have h := (((tendsto_log_factorial_div.const_mul (-1 / 2)).add_const
    (1 / 2 * log 2 + 1 / 2 * log π)).sub
      (tendsto_inv_atTop_nhds_zero_nat.const_mul (1 / 4 * log π))).sub ht0
  have e : -1 / 2 * (-1) + (1 / 2 * log 2 + 1 / 2 * log π) - 1 / 4 * log π * 0 - 0 =
      1 / 2 * log (2 * π * exp 1) := by
    rw [log_mul (by positivity) (exp_pos 1).ne', log_mul two_ne_zero pi_pos.ne', log_exp]
    ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [logVolumeTerm, hteq n hn]
  field_simp
  ring

/-- `1/n` times the logarithm of the volume of the ball of squared radius `n a` in `ℝⁿ` tends to
`log √(2πe a)`. -/
theorem tendsto_log_volume_sum_sq_le {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ log (volume {x : Fin n → ℝ | ∑ i, x i ^ 2 ≤ n * a}).toReal / n) atTop
      (𝓝 (log √(2 * π * exp 1 * a))) := by
  have h := tendsto_logVolumeTerm.const_add (1 / 2 * log a)
  have e : 1 / 2 * log a + 1 / 2 * log (2 * π * exp 1) = log √(2 * π * exp 1 * a) := by
    rw [log_sqrt (by positivity), log_mul (by positivity) ha.ne']
    ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (log_volume_sum_sq_le hn ha).symm

end InformationTheory
