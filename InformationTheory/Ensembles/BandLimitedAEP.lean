module

public import InformationTheory.Ensembles.AEP
public import InformationTheory.Ensembles.BandLimited
public import InformationTheory.Ensembles.RateComparison
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Equipartition for ergodic band-limited ensembles

Let an ensemble of functions of time be stationary and ergodic under all time shifts, and limited to
the band `W`. The sequence of its samples at the points `k / 2W` is stationary, but it need not be
ergodic: the samples `sin (πk/2 + θ)` of `sin (πWt + θ)`, with `θ` uniform, are not. Still, if the
blocks of samples have continuous densities `p n` of finite entropy, and the entropy per sample is
`H`, then `-log p n / n → H` in probability (`tendsto_measure_abs_neg_log_of_isErgodicEnsemble`).

The limit is obtained by a division of the line into small cells, and it is constant because of the
shifts of time.

* The cells of the samples form a stationary sequence with finitely many letters, to which the
  property for such sequences applies. For small cells it gives that `-log p n / n` tends in `L¹` to
  a function `G`, invariant under the shift by one sample, of integral `H`
  (`IsOrbitDensity.exists_tendsto_integral_abs_infoRate`). Ergodicity is not used.
* A shift in time by `s / 2W`, `0 ≤ s < 1/2`, is on the samples the limit of combinations whose
  matrices have the quadratic form `≥ cos(πs) |v|²`: the Fejér means of the cardinal series. So
  `G ≤ G ∘ shift + log (1 / cos (πs))` (`ae_le_add_log_of_isPositiveApprox`).
* A shift by `s` is the `r`-th iterate of the shift by `s / r`, and `r log (1 / cos (πs / r)) → 0`.
  So `G ≤ G ∘ shift` for every shift; the shift preserves the law of `G`, so `G` is invariant under
  all shifts of time, and constant by the ergodicity of the ensemble.

## Main definitions

* `InformationTheory.fejerCoeff`

## Main statements

* `InformationTheory.le_fejerForm`: the quadratic form of the Fejér means.
* `InformationTheory.tendsto_measure_abs_neg_log_of_isErgodicEnsemble`
-/

@[expose] public section

open MeasureTheory Real Filter Topology

namespace InformationTheory

section Form

/-- `sinc (π a) = ∫_{-1/2}^{1/2} cos (2π a ν) dν`. -/
theorem sinc_pi_mul_eq_integral (a : ℝ) :
    sinc (π * a) = ∫ ν in (-1 / 2 : ℝ)..(1 / 2), cos (2 * π * a * ν) := by
  by_cases ha : a = 0
  · subst ha; norm_num
  have h : 2 * π * a ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left (fun x ↦ cos x) h, integral_cos,
    sinc_of_ne_zero (by positivity), show 2 * π * a * (1 / 2) = π * a by ring,
    show 2 * π * a * (-1 / 2) = -(π * a) by ring, sin_neg, smul_eq_mul]
  field_simp
  ring

theorem sinc_pi_mul_int (d : ℤ) : sinc (π * d) = if d = 0 then 1 else 0 := by
  split_ifs with h
  · simp [h]
  · have hd : (d : ℝ) ≠ 0 := by exact_mod_cast h
    rw [sinc_of_ne_zero (by positivity), mul_comm, sin_int_mul_pi, zero_div]

/-- The quadratic form of the shift by `s`, `0 ≤ s ≤ 1/2`, on the samples is at least
`cos (πs) |v|²`. -/
theorem le_sincForm {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) (n : ℕ) (v : Fin n → ℝ) :
    cos (π * s) * ∑ i, v i ^ 2 ≤
      ∑ i : Fin n, ∑ j : Fin n, v i * v j * sinc (π * (s + (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)))) := by
  set C : ℝ → ℝ := fun ν ↦ ∑ i : Fin n, v i * cos (2 * π * (i : ℕ) * ν) with hC
  set D : ℝ → ℝ := fun ν ↦ ∑ i : Fin n, v i * sin (2 * π * (i : ℕ) * ν) with hD
  have hCc : Continuous C := by fun_prop
  have hDc : Continuous D := by fun_prop
  -- the form as an integral over the frequencies
  have hform : ∀ t : ℝ, ∑ i : Fin n, ∑ j : Fin n,
      v i * v j * sinc (π * (t + (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)))) =
      ∫ ν in (-1 / 2 : ℝ)..(1 / 2), cos (2 * π * t * ν) * (C ν ^ 2 + D ν ^ 2) := by
    intro t
    simp_rw [sinc_pi_mul_eq_integral, ← intervalIntegral.integral_const_mul]
    have hi : ∀ i j : Fin n, IntervalIntegrable (fun ν : ℝ ↦ v i * v j *
        cos (2 * π * (t + (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ))) * ν)) volume (-1 / 2) (1 / 2) :=
      fun i j ↦ (by fun_prop : Continuous _).intervalIntegrable _ _
    simp_rw [← intervalIntegral.integral_finsetSum fun j _ ↦ hi _ j]
    rw [← intervalIntegral.integral_finsetSum fun i _ ↦
      (continuous_finsetSum _ fun j _ ↦ by fun_prop).intervalIntegrable _ _]
    refine intervalIntegral.integral_congr fun ν _ ↦ ?_
    have e1 : ∀ i j : Fin n, v i * v j *
        cos (2 * π * (t + (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ))) * ν) =
        cos (2 * π * t * ν) *
          ((v i * cos (2 * π * (i : ℕ) * ν)) * (v j * cos (2 * π * (j : ℕ) * ν)) +
          (v i * sin (2 * π * (i : ℕ) * ν)) * (v j * sin (2 * π * (j : ℕ) * ν))) -
        sin (2 * π * t * ν) *
          ((v i * sin (2 * π * (i : ℕ) * ν)) * (v j * cos (2 * π * (j : ℕ) * ν)) -
          (v i * cos (2 * π * (i : ℕ) * ν)) * (v j * sin (2 * π * (j : ℕ) * ν))) := by
      intro i j
      rw [show 2 * π * (t + (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ))) * ν =
        2 * π * t * ν + (2 * π * (i : ℕ) * ν - 2 * π * (j : ℕ) * ν) by ring, cos_add, cos_sub,
        sin_sub]
      ring
    simp only [e1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.sum_mul]
    simp only [hC, hD]
    ring
  have h0 := hform 0
  have h1 : ∑ i : Fin n, ∑ j : Fin n,
      v i * v j * sinc (π * (0 + (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)))) = ∑ i, v i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [sq]
    · intro j _ hj
      have : (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) = (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) : ℤ) := by
        push_cast; ring
      rw [zero_add, this, sinc_pi_mul_int, ite_eq_right, mul_zero]
      intro h
      exact hj (Fin.ext (by omega))
    · simp
  rw [h1] at h0
  rw [h0, hform s, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by norm_num)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _) fun ν hν ↦ ?_
  rw [mul_zero, zero_mul, cos_zero, one_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hν' : |ν| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hν.1], hν.2⟩
  rw [← cos_abs (2 * π * s * ν)]
  refine cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by nlinarith [pi_pos]) ?_
  rw [abs_mul, abs_of_nonneg (by positivity)]
  have : 0 ≤ π * s := by positivity
  nlinarith

/-- The coefficients `(1 - |d| / M) sinc (π (s + d))`, `|d| < M`, of the Fejér means of the cardinal
series for the shift by `s` samples. -/
noncomputable def fejerCoeff (s : ℝ) (M : ℕ) (d : ℤ) : ℝ :=
  if |d| < M then (1 - |(d : ℝ)| / M) * sinc (π * (s + d)) else 0

private theorem card_window (M n i j : ℕ) (hi : i < n) :
    (((Finset.range (n + M)).filter fun t ↦ (i ≤ t ∧ t < i + M) ∧ (j ≤ t ∧ t < j + M)).card : ℤ) =
      if |(i : ℤ) - j| < M then (M : ℤ) - |(i : ℤ) - j| else 0 := by
  have h : (Finset.range (n + M)).filter (fun t ↦ (i ≤ t ∧ t < i + M) ∧ (j ≤ t ∧ t < j + M)) =
      Finset.Ico (max i j) (min i j + M) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [h, Nat.card_Ico]
  rcases le_total i j with hij | hij
  · rw [max_eq_right hij, min_eq_left hij, abs_of_nonpos (by omega)]
    split_ifs <;> omega
  · rw [max_eq_left hij, min_eq_right hij, abs_of_nonneg (by omega)]
    split_ifs <;> omega

/-- The quadratic form of the Fejér means: `∑ᵢⱼ (1 - |i - j| / M)⁺ sinc (π (s + i - j)) vᵢ vⱼ` is at
least `cos (πs) |v|²`, since the weight is the mean of `1_J(i) 1_J(j)` over the windows `J` of
length `M`. -/
theorem le_fejerForm {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) {M : ℕ} (hM : 0 < M) (n : ℕ)
    (v : Fin n → ℝ) :
    cos (π * s) * ∑ i, v i ^ 2 ≤
      ∑ i : Fin n, v i * ∑ j : Fin n, fejerCoeff s M (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) * v j := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set e : ℕ → Fin n → ℝ := fun t i ↦ if (i : ℕ) ≤ t ∧ t < i + M then 1 else 0 with he
  have hee : ∀ i j : Fin n, ∑ t ∈ Finset.range (n + M), e t i * e t j =
      M * (if |((i : ℕ) : ℤ) - (j : ℕ)| < M then
        1 - |(((((i : ℕ) : ℤ) - (j : ℕ) : ℤ)) : ℝ)| / M else 0) := by
    intro i j
    have h1 : ∀ t, e t i * e t j =
        if ((i : ℕ) ≤ t ∧ t < i + M) ∧ ((j : ℕ) ≤ t ∧ t < j + M) then 1 else 0 := fun t ↦ by
      simp only [he, ite_and, mul_ite, mul_one, mul_zero]
      split_ifs <;> simp_all
    simp_rw [h1]
    rw [Finset.sum_boole]
    have h2 := card_window M n i j i.2
    have h3 : (((Finset.range (n + M)).filter fun t ↦ ((i : ℕ) ≤ t ∧ t < i + M) ∧
        ((j : ℕ) ≤ t ∧ t < j + M)).card : ℝ) = ((if |((i : ℕ) : ℤ) - (j : ℕ)| < M then
          (M : ℤ) - |((i : ℕ) : ℤ) - (j : ℕ)| else 0 : ℤ) : ℝ) := by exact_mod_cast h2
    rw [h3]
    split_ifs
    · push_cast
      field_simp
    · simp
  have h1 := Finset.sum_le_sum fun t (_ : t ∈ Finset.range (n + M)) ↦
    le_sincForm hs0 hs1 n fun i ↦ e t i * v i
  have h2 : ∑ t ∈ Finset.range (n + M), cos (π * s) * ∑ i, (e t i * v i) ^ 2 =
      M * (cos (π * s) * ∑ i, v i ^ 2) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have : ∀ i : Fin n, ∑ t ∈ Finset.range (n + M), (e t i * v i) ^ 2 = M * v i ^ 2 := fun i ↦ by
      have h := hee i i
      simp only [sub_self, abs_zero, Int.cast_zero, zero_div, sub_zero, Nat.cast_pos, hM, ite_true,
        mul_one] at h
      rw [← h, Finset.sum_mul]
      exact Finset.sum_congr rfl fun t _ ↦ by ring
    rw [Finset.sum_congr rfl fun i _ ↦ this i, ← Finset.mul_sum]
    ring
  have h3 : ∑ t ∈ Finset.range (n + M), ∑ i : Fin n, ∑ j : Fin n, e t i * v i * (e t j * v j) *
      sinc (π * (s + (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)))) =
      M * ∑ i : Fin n, v i * ∑ j : Fin n, fejerCoeff s M (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) * v j := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have : ∀ t, e t i * v i * (e t j * v j) * sinc (π * (s + (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)))) =
        e t i * e t j * (v i * v j * sinc (π * (s + (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ))))) :=
      fun t ↦ by ring
    simp_rw [this]
    rw [← Finset.sum_mul, hee, fejerCoeff]
    split_ifs
    · push_cast; ring
    · ring
  rw [h2, h3] at h1
  exact le_of_mul_le_mul_left h1 hM'

/-- The Fejér means `∑_{|n| < M} (1 - |n| / M) aₙ` are the means of the symmetric partial sums. -/
theorem sum_fejer_eq (a : ℤ → ℝ) {M : ℕ} (hM : 0 < M) :
    ∑ j ∈ Finset.range (2 * M), (if |(j : ℤ) - M| < M then
        (1 - |(((j : ℤ) - M : ℤ) : ℝ)| / M) * a (j - M) else 0) =
      (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M, ∑ n ∈ Finset.Icc (-(m : ℤ)) m, a n := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : ∑ j ∈ Finset.range (2 * M), (if |(j : ℤ) - M| < M then
        (1 - |(((j : ℤ) - M : ℤ) : ℝ)| / M) * a (j - M) else 0) =
      ∑ n ∈ Finset.Ico (-(M : ℤ)) M, if |n| < M then (1 - |(n : ℝ)| / M) * a n else 0 := by
    refine Finset.sum_nbij' (fun j ↦ (j : ℤ) - M) (fun n ↦ (n + M).toNat) ?_ ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
    · intro n hn; rw [Finset.mem_Ico] at hn; rw [Finset.mem_range]; omega
    · intro j hj; simp
    · intro n hn; rw [Finset.mem_Ico] at hn; omega
    · intro j hj; rfl
  rw [h1]
  have h2 : ∀ m ∈ Finset.range M, ∑ n ∈ Finset.Icc (-(m : ℤ)) m, a n =
      ∑ n ∈ Finset.Ico (-(M : ℤ)) M, if |n| ≤ m then a n else 0 := by
    intro m hm
    rw [Finset.mem_range] at hm
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext n
    simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ico, abs_le]
    omega
  rw [Finset.sum_congr rfl h2, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h3 : ((Finset.range M).filter fun m : ℕ ↦ |n| ≤ (m : ℤ)).card = M - n.natAbs := by
    have : (Finset.range M).filter (fun m : ℕ ↦ |n| ≤ (m : ℤ)) = Finset.Ico n.natAbs M := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, Int.abs_eq_natAbs]
      omega
    rw [this, Nat.card_Ico]
  rw [h3]
  have h4 : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [Int.abs_eq_natAbs]
  split_ifs with h
  · rw [Nat.cast_sub (by omega), h4]
    field_simp
  · rw [show M - n.natAbs = 0 by omega]
    simp

end Form

section Ensemble

variable {W : ℝ} {μ : Measure (ℝ → ℝ)} {p : (n : ℕ) → (Fin n → ℝ) → ℝ} {H : ℝ}

theorem timeShift_timeShift (s t : ℝ) (f : ℝ → ℝ) :
    timeShift s (timeShift t f) = timeShift (t + s) f := by
  ext u
  simp only [timeShift]
  congr 1
  ring

theorem timeShift_zero (f : ℝ → ℝ) : timeShift 0 f = f := by
  ext u
  simp [timeShift]

theorem iterate_timeShift (s : ℝ) (k : ℕ) (f : ℝ → ℝ) :
    (timeShift s)^[k] f = timeShift (k * s) f := by
  induction k with
  | zero => ext u; simp [timeShift]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, timeShift_timeShift]
    congr 1
    push_cast
    ring

theorem IsStationaryUnder.measurePreserving_timeShift (hμ : IsStationaryEnsemble μ) (s : ℝ) :
    MeasurePreserving (timeShift s) μ μ :=
  ⟨measurable_timeShift s, hμ s⟩

/-- The samples of an ensemble at the points `(s + k) / 2W`, along the orbit of the shift by one
sample. -/
theorem orbitBlock_timeShift (s : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    orbitBlock (timeShift (1 / (2 * W))) (fun f : ℝ → ℝ ↦ f (s / (2 * W))) n f =
      sampleBlock (samplesAt W) n (timeShift (s / (2 * W)) f) := by
  ext i
  simp only [orbitBlock, iterate_timeShift, sampleBlock, samplesAt, timeShift]
  congr 1
  push_cast
  ring

/-- The samples of a stationary ensemble at the points `(s + k) / 2W` have the densities of its
samples at the points `k / 2W`. -/
theorem isOrbitDensity_timeShift (hμ : IsStationaryEnsemble μ)
    (hp : HasBlockDensities (samplesAt W) μ p) (hpm : ∀ n, Measurable (p n))
    (hint : ∀ n, Integrable fun x ↦ negMulLog (p n x)) (s : ℝ) :
    IsOrbitDensity (timeShift (1 / (2 * W))) (fun f : ℝ → ℝ ↦ f (s / (2 * W))) p μ := by
  have hS := hμ.measurePreserving_timeShift (s / (2 * W))
  have hX : ∀ k, Measurable (samplesAt W k) := fun k ↦ measurable_pi_apply _
  refine ⟨hμ.measurePreserving_timeShift _, measurable_pi_apply _, hpm, fun n ↦
    ⟨(hp n).1, (hp n).2.1, ?_⟩, hint⟩
  rw [← (hp n).2.2, show orbitBlock (timeShift (1 / (2 * W))) (fun f : ℝ → ℝ ↦ f (s / (2 * W))) n =
    sampleBlock (samplesAt W) n ∘ timeShift (s / (2 * W)) from
      funext fun f ↦ orbitBlock_timeShift s n f,
    ← Measure.map_map (measurable_sampleBlock hX n) hS.measurable, hS.map_eq]

/-- The samples of a band-limited ensemble at the points `(s + k) / 2W`, `0 ≤ s ≤ 1/2`, are limits
in probability of combinations of its samples at the points `k / 2W`, with the coefficients
`fejerCoeff s`. -/
theorem isPositiveApprox_timeShift (hW : 0 < W) [IsProbabilityMeasure μ]
    (hμ : IsStationaryEnsemble μ) (hband : IsBandLimitedEnsemble W μ) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1 / 2) :
    IsPositiveApprox (timeShift (1 / (2 * W))) (fun f : ℝ → ℝ ↦ f (0 / (2 * W)))
      (fun f : ℝ → ℝ ↦ f (s / (2 * W))) μ (cos (π * s)) (fejerCoeff s) := by
  refine ⟨fun M d hd ↦ ite_eq_right (not_lt.2 hd), fun M n v hM ↦ le_fejerForm hs0 hs1 hM n v,
    fun δ hδ ↦ ?_⟩
  -- the Fejér means at the time `s / 2W`
  set V : ℕ → (ℝ → ℝ) → ℝ := fun M f ↦ (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M,
    ∑ n ∈ Finset.Icc (-(m : ℤ)) m, f (n / (2 * W)) * sinc (π * (s - n)) with hV
  have hVm : ∀ M, Measurable (V M) := fun M ↦
    measurable_const.mul (Finset.measurable_fun_sum _ fun m _ ↦ Finset.measurable_fun_sum _
      fun n _ ↦ (measurable_pi_apply _).mul measurable_const)
  have hVlim : ∀ᵐ f ∂μ, Tendsto (fun M ↦ V M f) atTop (𝓝 (f (s / (2 * W)))) := by
    filter_upwards [hband (s / (2 * W))] with f hf
    rw [mul_div_cancel₀ _ (by positivity : 2 * W ≠ 0)] at hf
    exact Filter.Tendsto.cesaro hf
  have h1 := tendstoInMeasure_iff_dist.1 (tendstoInMeasure_of_tendsto_ae
    (fun M ↦ (hVm M).aestronglyMeasurable) hVlim) δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  have hT := (hμ.measurePreserving_timeShift (1 / (2 * W))).iterate M
  have hms : MeasurableSet {f : ℝ → ℝ | δ ≤ dist (V M f) (f (s / (2 * W)))} :=
    measurableSet_le measurable_const ((hVm M).dist (measurable_pi_apply _))
  rw [← hT.measure_preimage hms.nullMeasurableSet]
  refine measure_mono fun f (hf : δ < _) ↦ ?_
  have h2 : filterApprox (timeShift (1 / (2 * W))) (fun f : ℝ → ℝ ↦ f (0 / (2 * W)))
      (fejerCoeff s M) M f = V M ((timeShift (1 / (2 * W)))^[M] f) := by
    simp only [hV]
    rw [← sum_fejer_eq
      (fun n ↦ (timeShift (1 / (2 * W)))^[M] f (n / (2 * W)) * sinc (π * (s - n))) hM, filterApprox]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h3 : (timeShift (1 / (2 * W)))^[M] f ((((j : ℤ) - M : ℤ) : ℝ) / (2 * W)) =
        (timeShift (1 / (2 * W)))^[j] f (0 / (2 * W)) := by
      simp only [iterate_timeShift, timeShift]
      congr 1
      push_cast
      ring
    rw [h3, fejerCoeff, abs_sub_comm (M : ℤ) (j : ℤ)]
    split_ifs with h
    · have h4 : |(((M : ℤ) - (j : ℤ) : ℤ) : ℝ)| = |(((j : ℤ) - (M : ℤ) : ℤ) : ℝ)| := by
        rw [← Int.cast_abs, ← Int.cast_abs, abs_sub_comm]
      rw [h4]
      have h5 : s + (((M : ℤ) - (j : ℤ) : ℤ) : ℝ) = s - (((j : ℤ) - (M : ℤ) : ℤ) : ℝ) := by
        push_cast; ring
      rw [h5]
      ring
    · ring
  rw [h2] at hf
  change δ ≤ dist (V M _) _
  rw [Real.dist_eq]
  exact hf.le

private theorem log_one_div_cos_le {u : ℝ} (hu : |u| ≤ 1) : log (1 / cos u) ≤ u ^ 2 := by
  have hu2 : u ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hu
  have h1 := one_sub_sq_div_two_le_cos (x := u)
  have h2 : 0 < cos u := by linarith
  have h3 : 1 / cos u ≤ 1 + u ^ 2 := by
    rw [div_le_iff₀ h2]
    nlinarith [sq_nonneg u, mul_nonneg (sq_nonneg u) (sub_nonneg.2 hu2)]
  have h4 := log_le_sub_one_of_pos (x := 1 / cos u) (by positivity)
  linarith

/-- **The asymptotic equipartition property for ergodic band-limited ensembles**, in probability.
The ensemble is stationary and ergodic under all time shifts, and limited to the band `W`; its
samples at the points `k / 2W` have continuous block densities of finite entropy, and the entropy
`H` per sample.

Proof by a division of the line into small cells: the property for the stationary sequence of the
cells, which has finitely many letters, gives a limit in `L¹`
(`IsOrbitDensity.exists_tendsto_integral_abs_infoRate`). The samples need not be ergodic under the
shift by one sample, so that this limit could depend on the function; that it is the constant `H`
follows from its invariance under the shifts of time by less than the distance of two samples
(`ae_le_add_log_of_isPositiveApprox`). -/
theorem tendsto_measure_abs_neg_log_of_isErgodicEnsemble (hW : 0 < W) [IsProbabilityMeasure μ]
    (herg : IsErgodicEnsemble μ) (hband : IsBandLimitedEnsemble W μ)
    (hp : HasBlockDensities (samplesAt W) μ p) (hcont : ∀ n, Continuous (p n))
    (hint : ∀ n, Integrable fun x ↦ negMulLog (p n x)) (hH : HasDiffEntropyRate p H) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ μ {f | ε ≤ |-log (p n (sampleBlock (samplesAt W) n f)) / n - H|}) atTop
      (𝓝 0) := by
  have hμ := herg.1
  have hpm : ∀ n, Measurable (p n) := fun n ↦ (hcont n).measurable
  set T := timeShift (α := ℝ) (1 / (2 * W)) with hT
  have hO := isOrbitDensity_timeShift hμ hp hpm hint
  obtain ⟨G, hG, hGT, hGH, hlim⟩ := (hO 0).exists_tendsto_integral_abs_infoRate hH
  have hS := fun s : ℝ ↦ hμ.measurePreserving_timeShift (s / (2 * W))
  have hGS : ∀ s, Integrable (fun f ↦ G (timeShift (s / (2 * W)) f)) μ := fun s ↦
    (hS s).integrable_comp_of_integrable hG
  -- a small shift
  have hsmall : ∀ s : ℝ, 0 ≤ s → s < 1 / 2 → ∀ᵐ f ∂μ,
      G f ≤ G (timeShift (s / (2 * W)) f) + log (1 / cos (π * s)) := by
    intro s hs0 hs1
    have hcos : 0 < cos (π * s) := cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
    refine ae_le_add_log_of_isPositiveApprox (hO 0) (hO s) hcont hcos (cos_le_one _)
      (isPositiveApprox_timeShift hW hμ hband hs0 hs1.le) hG (hGS s) hGT ?_ hlim ?_
    · have h1 := (hS s).quasiMeasurePreserving.ae hGT
      filter_upwards [h1] with f hf
      rw [← hf]
      congr 1
      simp only [timeShift_timeShift, add_comm]
    · refine hlim.congr fun n ↦ ?_
      rw [← integral_comp_of_preserving (hS s) (f := fun f ↦
        |infoRate T (fun f : ℝ → ℝ ↦ f (0 / (2 * W))) p n f - G f|)
        (((hO 0).integrable_infoRate n).sub hG).abs.aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun f ↦ ?_)
      simp only [infoRate, hT]
      rw [orbitBlock_timeShift, orbitBlock_timeShift, zero_div, timeShift_zero]
  -- iterates of small shifts
  have hiter : ∀ s : ℝ, 0 ≤ s → s < 1 / 2 → ∀ r : ℕ, ∀ᵐ f ∂μ,
      G f ≤ G (timeShift (r * s / (2 * W)) f) + r * log (1 / cos (π * s)) := by
    intro s hs0 hs1 r
    induction r with
    | zero =>
      refine ae_of_all _ fun f ↦ le_of_eq ?_
      simp [timeShift_zero]
    | succ r ih =>
      filter_upwards [ih, (hS (r * s)).quasiMeasurePreserving.ae (hsmall s hs0 hs1)] with f h1 h2
      rw [timeShift_timeShift, show (r : ℝ) * s / (2 * W) + s / (2 * W) =
        ((r + 1 : ℕ) : ℝ) * s / (2 * W) by push_cast; ring] at h2
      push_cast at h2 ⊢
      linarith
  have hshift : ∀ s : ℝ, 0 ≤ s → ∀ᵐ f ∂μ, G f ≤ G (timeShift (s / (2 * W)) f) := by
    intro s hs0
    obtain ⟨R, hR⟩ := exists_nat_gt (max (2 * s) (π * s))
    have h1 : ∀ᵐ f ∂μ, ∀ r : ℕ, R ≤ r → 0 < r →
        G f ≤ G (timeShift (s / (2 * W)) f) + (π * s) ^ 2 * (r : ℝ)⁻¹ := by
      refine ae_all_iff.2 fun r ↦ ?_
      by_cases hr : R ≤ r ∧ 0 < r
      · have hr' : (0 : ℝ) < r := by exact_mod_cast hr.2
        have hRr : max (2 * s) (π * s) < r := hR.trans_le (by exact_mod_cast hr.1)
        have h2 := hiter (s / r) (by positivity) (by
          rw [div_lt_iff₀ hr']; linarith [(le_max_left _ _).trans_lt hRr]) r
        filter_upwards [h2] with f hf _ _
        rw [mul_div_cancel₀ _ hr'.ne'] at hf
        refine hf.trans (add_le_add_right ?_ _)
        have h3 : |π * (s / r)| ≤ 1 := by
          rw [abs_of_nonneg (by positivity), ← mul_div_assoc, div_le_one hr']
          exact ((le_max_right _ _).trans_lt hRr).le
        calc r * log (1 / cos (π * (s / r))) ≤ r * (π * (s / r)) ^ 2 := by
              gcongr; exact log_one_div_cos_le h3
          _ = _ := by field_simp
      · exact ae_of_all _ fun f h2 h3 ↦ absurd ⟨h2, h3⟩ hr
    filter_upwards [h1] with f hf
    have h2 := ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((π * s) ^ 2)).const_add
      (G (timeShift (s / (2 * W)) f))
    rw [mul_zero, add_zero] at h2
    refine ge_of_tendsto h2 ?_
    filter_upwards [eventually_ge_atTop R, eventually_gt_atTop 0] with r hr hr0 using hf r hr hr0
  have hinv0 : ∀ s : ℝ, 0 ≤ s → ∀ᵐ f ∂μ, G (timeShift (s / (2 * W)) f) = G f := by
    intro s hs0
    have h1 : ∫ f, (G (timeShift (s / (2 * W)) f) - G f) ∂μ = 0 := by
      rw [integral_sub (hGS s) hG, integral_comp_of_preserving (hS s) hG.aestronglyMeasurable,
        sub_self]
    have h2 := (integral_eq_zero_iff_of_nonneg_ae ((hshift s hs0).mono fun f hf ↦ sub_nonneg.2 hf)
      ((hGS s).sub hG)).1 h1
    filter_upwards [h2] with f hf
    exact sub_eq_zero.1 hf
  have hinv : ∀ t : ℝ, ∀ᵐ f ∂μ, G (timeShift t f) = G f := by
    intro t
    have hts : ∀ t : ℝ, t = (2 * W * t) / (2 * W) := fun t ↦ by field_simp
    rcases le_total 0 t with ht | ht
    · have := hinv0 (2 * W * t) (by positivity)
      rwa [← hts] at this
    · have h1 := hinv0 (2 * W * (-t)) (by have : 0 ≤ -t := by linarith
                                          positivity)
      rw [← hts] at h1
      filter_upwards [(hμ.measurePreserving_timeShift t).quasiMeasurePreserving.ae h1] with f hf
      rw [← hf, timeShift_timeShift, add_neg_cancel, timeShift_zero]
  -- the limit is constant
  have hGc : ∀ᵐ f ∂μ, G f = H := by
    have hgm := hG.1.ae_eq_mk
    have hgmeas := hG.1.stronglyMeasurable_mk.measurable
    set g := hG.1.mk G with hg
    have hgi : Integrable g μ := hG.congr hgm
    have hgH : ∫ f, g f ∂μ = H := by rw [← hGH]; exact integral_congr_ae hgm.symm
    have hginv : ∀ t, ∀ᵐ f ∂μ, g (timeShift t f) = g f := fun t ↦ by
      filter_upwards [hgm, hinv t,
        (hμ.measurePreserving_timeShift t).quasiMeasurePreserving.ae hgm] with f h1 h2 h3
      rw [← h3, h2, h1]
    have hnull : ∀ B : Set ℝ, MeasurableSet B → (μ (g ⁻¹' B) = 0 ∨ ∀ᵐ f ∂μ, g f ∈ B) := by
      intro B hB
      rcases herg.2 (g ⁻¹' B) (hgmeas hB) (fun t ↦ by
        filter_upwards [hginv t] with f hf
        change g (timeShift t f) ∈ B ↔ g f ∈ B
        rw [hf]) with h | h
      · exact Or.inl h
      · exact Or.inr ((mem_ae_iff_prob_eq_one (hgmeas hB)).2 h)
    have hlt : ∀ᵐ f ∂μ, ¬ g f < H := by
      rcases hnull (Set.Iio H) measurableSet_Iio with h | h
      · exact measure_eq_zero_iff_ae_notMem.1 h
      · exfalso
        have h1 : ∫ f, (H - g f) ∂μ = 0 := by
          rw [integral_sub (integrable_const _) hgi, hgH]; simp
        have h2 := (integral_eq_zero_iff_of_nonneg_ae (h.mono fun f (hf : g f < H) ↦
          sub_nonneg.2 hf.le) ((integrable_const _).sub hgi)).1 h1
        obtain ⟨f, h3, h4⟩ := (h.and h2).exists
        exact (sub_pos.2 (h3 : g f < H)).ne' h4
    have hgt : ∀ᵐ f ∂μ, ¬ H < g f := by
      rcases hnull (Set.Ioi H) measurableSet_Ioi with h | h
      · exact measure_eq_zero_iff_ae_notMem.1 h
      · exfalso
        have h1 : ∫ f, (g f - H) ∂μ = 0 := by
          rw [integral_sub hgi (integrable_const _), hgH]; simp
        have h2 := (integral_eq_zero_iff_of_nonneg_ae (h.mono fun f (hf : H < g f) ↦
          sub_nonneg.2 hf.le) (hgi.sub (integrable_const _))).1 h1
        obtain ⟨f, h3, h4⟩ := (h.and h2).exists
        exact (sub_pos.2 (h3 : H < g f)).ne' h4
    filter_upwards [hlt, hgt, hgm] with f h1 h2 h3
    rw [h3]
    exact le_antisymm (not_lt.1 h2) (not_lt.1 h1)
  -- the limit in probability
  refine (tendsto_measure_abs_sub_of_tendsto_integral_abs_sub (hO 0).integrable_infoRate hG hlim
    hε).congr fun n ↦ measure_congr ?_
  filter_upwards [hGc] with f hf
  change ε ≤ |infoRate T (fun f : ℝ → ℝ ↦ f (0 / (2 * W))) p n f - G f| ↔
    ε ≤ |-log (p n (sampleBlock (samplesAt W) n f)) / n - H|
  rw [hf, infoRate, hT, orbitBlock_timeShift, zero_div, timeShift_zero]

end Ensemble

end InformationTheory
