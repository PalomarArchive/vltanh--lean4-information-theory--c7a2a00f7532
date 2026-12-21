module

public import InformationTheory.RateDistortion.GaussianSystem
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Moments.Variance

/-! # Covering a source by balls around points taken at random in a ball

Let `x` be a block of `m` samples of a source whose block power settles at `Q`:
`(1/m) ∑ᵢ xᵢ² → Q` in probability. Let `0 < D < Q`.

* For every `η > 0` and every large `m` there are at most `exp (m (½ log (Q / D) + η))` points, in
  the ball of squared radius `m (Q - D + η)`, such that `x` is, up to a probability `η`, at a
  squared distance at most `m (D + η)` from one of them (`eventually_exists_covering_of_power`).
  Proof by random choice of the points, uniformly in the ball of squared radius
  `m (Q - D + 4θ)`, `θ` small. For a typical `x` the points `c x + z`, with `c = 1 - D/Q` and `z` a
  typical value of white noise of power `v = c D`, are in this ball and near `x`; they fill a volume
  of about `(2πe v)^{m/2}`, while the volume of the ball is at most `(2πe (Q - D + 4θ))^{m/2}`, and
  `(Q - D) / v = Q / D`.
* White Gaussian noise of power `Q` is such a source (`eventually_exists_gaussian_covering`).
* A ball of squared radius `m D` contains typical values of white Gaussian noise of power `Q` of
  total probability at most `exp (-m/2 (log (Q / D) - η / Q))` (`whiteNoise_ball_inter_le`).

## Main statements

* `InformationTheory.exists_points_uncovered_le`: random choice.
* `InformationTheory.eventually_exists_covering_of_power`
* `InformationTheory.eventually_exists_gaussian_covering`
* `InformationTheory.whiteNoise_ball_inter_le`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal

namespace InformationTheory

/-- **Random choice of the points of a covering.** Let `μ` and `r` be probability measures and `E` a
measurable relation. If for each `x ∈ G` the points `y` with `(x, y) ∈ E` have `r`-measure at least
`s`, then some `M` points, in a given set `S` with `r Sᶜ = 0`, leave uncovered a set of measure at
most `μ Gᶜ + (1 - s)ᴹ`. -/
theorem exists_points_uncovered_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (r : Measure Y) [IsProbabilityMeasure r]
    {E : Set (X × Y)} (hE : MeasurableSet E) {G : Set X} (hG : MeasurableSet G) {s : ℝ≥0∞}
    (hs : ∀ x ∈ G, s ≤ r (Prod.mk x ⁻¹' E)) {S : Set Y} (hS : r Sᶜ = 0) (M : ℕ) :
    ∃ c : Fin M → Y, (∀ j, c j ∈ S) ∧ μ {x | ∀ j, (x, c j) ∉ E} ≤ μ Gᶜ + (1 - s) ^ M := by
  set R : Measure (Fin M → Y) := Measure.pi fun _ ↦ r with hR
  set U : Set (X × (Fin M → Y)) := {p | ∀ j, (p.1, p.2 j) ∉ E} with hU
  have hUm : MeasurableSet U := by
    have : U = ⋂ j, (fun p : X × (Fin M → Y) ↦ (p.1, p.2 j)) ⁻¹' Eᶜ := by
      ext p; simp [hU]
    rw [this]
    exact MeasurableSet.iInter fun j ↦
      (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)) hE.compl
  -- the average uncovered measure
  have h1 : ∫⁻ c, μ ((fun x ↦ (x, c)) ⁻¹' U) ∂R ≤ μ Gᶜ + (1 - s) ^ M := by
    rw [← Measure.prod_apply_symm hUm, Measure.prod_apply hUm,
      ← lintegral_add_compl _ hG, add_comm]
    refine add_le_add ?_ ?_
    · calc ∫⁻ x in Gᶜ, R (Prod.mk x ⁻¹' U) ∂μ ≤ ∫⁻ _ in Gᶜ, 1 ∂μ :=
            lintegral_mono fun x ↦ prob_le_one
        _ = μ Gᶜ := by simp
    · calc ∫⁻ x in G, R (Prod.mk x ⁻¹' U) ∂μ ≤ ∫⁻ _ in G, (1 - s) ^ M ∂μ := by
            refine setLIntegral_mono' hG fun x hx ↦ ?_
            have h2 : Prod.mk x ⁻¹' U = Set.univ.pi fun _ : Fin M ↦ (Prod.mk x ⁻¹' E)ᶜ := by
              ext c; simp [hU]
            rw [h2, hR, Measure.pi_pi]
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            gcongr
            rw [prob_compl_eq_one_sub (measurable_prodMk_left hE)]
            exact tsub_le_tsub_left (hs x hx) _
        _ ≤ _ := by
            rw [setLIntegral_const]
            exact mul_le_of_le_one_right' prob_le_one
  have hN : R {c | ¬ ∀ j, c j ∈ S} = 0 := by
    have h2 : ∀ᵐ c ∂R, ∀ j, c j ∈ S := by
      refine ae_all_iff.2 fun j ↦ ?_
      exact (measurePreserving_eval (fun _ : Fin M ↦ r) j).quasiMeasurePreserving.ae
        (measure_eq_zero_iff_ae_notMem.1 hS |>.mono fun y hy ↦ not_not.1 hy)
    exact ae_iff.1 h2
  obtain ⟨c, hcN, hc⟩ := exists_notMem_null_le_lintegral (μ := R)
    (f := fun c ↦ μ ((fun x ↦ (x, c)) ⁻¹' U))
    (measurable_measure_prodMk_right hUm).aemeasurable hN
  exact ⟨c, not_not.1 hcN, hc.trans h1⟩

variable {m : ℕ}

/-- Chebyshev's inequality for the power of white Gaussian noise: there is a constant `C`,
independent of the number of samples `m`, with `P(|∑ᵢ xᵢ² - m Q| ≥ m η) ≤ C / (m η²)`. -/
theorem exists_whiteNoise_power_le {Q : ℝ} (hQ : 0 ≤ Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (η : ℝ), 0 < m → 0 < η →
      whiteNoise m Q {x | m * η ≤ |∑ i, x i ^ 2 - m * Q|} ≤ ENNReal.ofReal (C / (m * η ^ 2)) := by
  have hL : MemLp (fun x : ℝ ↦ x ^ 2) 2 (gaussianReal 0 Q.toNNReal) := by
    have h4 : MemLp (fun x : ℝ ↦ x) 4 (gaussianReal 0 Q.toNNReal) :=
      memLp_id_gaussianReal' 4 (by simp)
    refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
    refine (h4.integrable_norm_pow (by norm_num)).congr (Eventually.of_forall fun x ↦ ?_)
    simp only [Real.norm_eq_abs]
    rw [← pow_mul]
    exact (Even.pow_abs (by decide : Even 4) x)
  refine ⟨variance (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 Q.toNNReal), variance_nonneg _ _,
    fun m η hm hη ↦ ?_⟩
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hmom := moments_whiteNoise_of_nonneg (n := m) hQ
  have hmean : ∫ x : Fin m → ℝ, ∑ i, x i ^ 2 ∂(whiteNoise m Q) = m * Q := by
    rw [integral_finsetSum _ fun i _ ↦ (hmom i).2.1, Finset.sum_congr rfl fun i _ ↦ (hmom i).2.2.2]
    simp
  have hLi : MemLp (fun x : Fin m → ℝ ↦ ∑ i, x i ^ 2) 2 (whiteNoise m Q) :=
    memLp_finsetSum _ fun i _ ↦ hL.comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 Q.toNNReal) i)
  have hvar : variance (fun x : Fin m → ℝ ↦ ∑ i, x i ^ 2) (whiteNoise m Q) =
      m * variance (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 Q.toNNReal) := by
    have h := variance_sum_pi (μ := fun _ : Fin m ↦ gaussianReal 0 Q.toNNReal)
      (X := fun _ x ↦ x ^ 2) fun _ ↦ hL
    have he : (∑ i : Fin m, fun x : Fin m → ℝ ↦ x i ^ 2) = fun x ↦ ∑ i, x i ^ 2 := by
      funext x; simp
    rw [he] at h
    rw [whiteNoise, h]
    simp
  have h := meas_ge_le_variance_div_sq hLi (mul_pos hm' hη)
  rw [hmean, hvar] at h
  refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  field_simp

/-- Chebyshev's inequality for the correlation of white Gaussian noise `z` of power `v` with a fixed
block `x`: `P(|∑ᵢ xᵢ zᵢ| ≥ m η) ≤ v ∑ᵢ xᵢ² / (m η)²`. -/
theorem whiteNoise_correlation_le {v : ℝ} (hv : 0 ≤ v) (x : Fin m → ℝ) {η : ℝ} (hm : 0 < m)
    (hη : 0 < η) :
    whiteNoise m v {z | m * η ≤ |∑ i, x i * z i|} ≤
      ENNReal.ofReal (v * (∑ i, x i ^ 2) / (m * η) ^ 2) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hL : ∀ i, MemLp (fun z : ℝ ↦ x i * z) 2 (gaussianReal 0 v.toNNReal) := fun i ↦
    (memLp_id_gaussianReal' 2 (by simp) : MemLp (fun z : ℝ ↦ z) 2 _).const_mul _
  have hmom := moments_whiteNoise_of_nonneg (n := m) hv
  have hmean : ∫ z : Fin m → ℝ, ∑ i, x i * z i ∂(whiteNoise m v) = 0 := by
    rw [integral_finsetSum _ fun i _ ↦ (hmom i).1.const_mul _]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_const_mul, (hmom i).2.2.1, mul_zero]
  have hLi : MemLp (fun z : Fin m → ℝ ↦ ∑ i, x i * z i) 2 (whiteNoise m v) :=
    memLp_finsetSum _ fun i _ ↦ (hL i).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 v.toNNReal) i)
  have hvar : variance (fun z : Fin m → ℝ ↦ ∑ i, x i * z i) (whiteNoise m v) =
      v * ∑ i, x i ^ 2 := by
    have h := variance_sum_pi (μ := fun _ : Fin m ↦ gaussianReal 0 v.toNNReal)
      (X := fun i z ↦ x i * z) hL
    have he : (∑ i : Fin m, fun z : Fin m → ℝ ↦ x i * z i) = fun z ↦ ∑ i, x i * z i := by
      funext x; simp
    rw [he] at h
    rw [whiteNoise, h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [variance_const_mul, variance_fun_id_gaussianReal, Real.coe_toNNReal _ hv, mul_comm]
  have h := meas_ge_le_variance_div_sq hLi (mul_pos hm' hη)
  rw [hmean, hvar] at h
  simpa only [sub_zero] using h

/-- **The probability of the typical values in a ball.** For white Gaussian noise `x` of power `Q`,
the values with `∑ᵢ xᵢ² ≥ m (Q - η)` in a ball of squared radius `m D` have a total probability at
most `exp (-m/2 (log (Q / D) - η / Q))`. Proof: on this set the density is at most
`(2πQ)^{-m/2} exp (-m (Q - η) / 2Q)`, and the volume of the ball is at most `(2πe D)^{m/2}`. -/
theorem whiteNoise_ball_inter_le {Q D : ℝ} (hQ : 0 < Q) (hD : 0 < D) (η : ℝ) (c : Fin m → ℝ) :
    whiteNoise m Q {x | ∑ i, (x i - c i) ^ 2 ≤ m * D ∧ m * (Q - η) ≤ ∑ i, x i ^ 2} ≤
      ENNReal.ofReal (exp (-(m / 2 * (log (Q / D) - η / Q)))) := by
  set A : Set (Fin m → ℝ) := {x | ∑ i, (x i - c i) ^ 2 ≤ m * D ∧ m * (Q - η) ≤ ∑ i, x i ^ 2}
  have hA : MeasurableSet A :=
    (measurableSet_le (by fun_prop : Measurable fun x : Fin m → ℝ ↦ ∑ i, (x i - c i) ^ 2)
      measurable_const).inter (measurableSet_le measurable_const
        (by fun_prop : Measurable fun x : Fin m → ℝ ↦ ∑ i, x i ^ 2))
  have hKm : Measurable fun x : Fin m → ℝ ↦ whiteNoiseDensity D (x - c) :=
    (measurable_whiteNoiseDensity D).comp (by fun_prop)
  rw [whiteNoise_eq_withDensity_whiteNoiseDensity hQ, withDensity_apply _ hA]
  calc ∫⁻ x in A, ENNReal.ofReal (whiteNoiseDensity Q x)
      ≤ ∫⁻ x in A, ENNReal.ofReal (exp (-(m / 2 * (log (Q / D) - η / Q)))) *
          ENNReal.ofReal (whiteNoiseDensity D (x - c)) := by
        refine setLIntegral_mono' hA fun x hx ↦ ?_
        rw [← ENNReal.ofReal_mul (exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← exp_log (whiteNoiseDensity_pos hQ x), ← exp_log (whiteNoiseDensity_pos hD (x - c)),
          ← exp_add]
        refine exp_le_exp.2 ?_
        rw [log_whiteNoiseDensity hQ, log_whiteNoiseDensity hD, log_div hQ.ne' hD.ne',
          log_mul (by positivity) hQ.ne', log_mul (by positivity) hD.ne']
        simp only [Pi.sub_apply]
        have h1 : (2 * D)⁻¹ * ∑ i, (x i - c i) ^ 2 ≤ m / 2 := by
          rw [inv_mul_le_iff₀ (by positivity)]
          exact hx.1.trans_eq (by ring)
        have h2 : m / 2 - m / 2 * (η / Q) ≤ (2 * Q)⁻¹ * ∑ i, x i ^ 2 := by
          rw [le_inv_mul_iff₀ (by positivity)]
          refine le_trans (le_of_eq ?_) hx.2
          field_simp
        linarith
    _ ≤ ∫⁻ x, ENNReal.ofReal (exp (-(m / 2 * (log (Q / D) - η / Q)))) *
          ENNReal.ofReal (whiteNoiseDensity D (x - c)) := setLIntegral_le_lintegral _ _
    _ = _ := by
        rw [lintegral_const_mul _ hKm.ennreal_ofReal,
          lintegral_sub_right_eq_self (fun x ↦ ENNReal.ofReal (whiteNoiseDensity D x)) c,
          (isProbDensity_whiteNoiseDensity hD).lintegral_ofReal, mul_one]

/-- The volume of the ball of squared radius `m s` is at most `(2πe s)^{m/2}`. -/
theorem volume_sum_sq_le {s : ℝ} (hs : 0 < s) :
    volume {y : Fin m → ℝ | ∑ i, y i ^ 2 ≤ m * s} ≤
      ENNReal.ofReal (exp (m / 2 * log (2 * π * s) + m / 2)) := by
  set S : Set (Fin m → ℝ) := {y | ∑ i, y i ^ 2 ≤ m * s} with hS
  have hSm : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  have h1 : ENNReal.ofReal (exp (-(m / 2 * log (2 * π * s) + m / 2))) * volume S ≤ 1 := by
    rw [← setLIntegral_const, ← (isProbDensity_whiteNoiseDensity (n := m) hs).lintegral_ofReal]
    refine (setLIntegral_mono' hSm fun y hy ↦ ENNReal.ofReal_le_ofReal ?_).trans
      (setLIntegral_le_lintegral _ _)
    rw [← exp_log (whiteNoiseDensity_pos hs y), log_whiteNoiseDensity hs]
    refine exp_le_exp.2 ?_
    have h2 : (2 * s)⁻¹ * ∑ i, y i ^ 2 ≤ m / 2 := by
      rw [inv_mul_le_iff₀ (by positivity)]
      exact (show ∑ i, y i ^ 2 ≤ m * s from hy).trans_eq (by ring)
    linarith
  calc volume S = ENNReal.ofReal (exp (m / 2 * log (2 * π * s) + m / 2)) *
        (ENNReal.ofReal (exp (-(m / 2 * log (2 * π * s) + m / 2))) * volume S) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, add_neg_cancel, exp_zero,
          ENNReal.ofReal_one, one_mul]
    _ ≤ _ := mul_le_of_le_one_right' h1

/-- The proportion of the ball of squared radius `m (Q - D + 4 η)` that is at a squared distance at
most `m (D + 4 η)` from a value `x` with `|∑ᵢ xᵢ² - m Q| < m η`. The points `c x + z`, for the
typical values `z` of white noise of power `v = c D`, are in both balls, and fill a volume of at
least `½ (2πe v)^{m/2} exp (-m η / 2v)`. -/
private theorem le_cond_ball {Q D : ℝ} (hD : 0 < D) (hDQ : D < Q) {η : ℝ} (hη : 0 < η)
    {x : Fin m → ℝ} (hx : |∑ i, x i ^ 2 - m * Q| < m * η)
    (hz : whiteNoise m (D * (1 - D / Q))
      {z | |∑ i, z i ^ 2 - m * (D * (1 - D / Q))| < m * η ∧ |∑ i, x i * z i| < m * η} ≥
        ENNReal.ofReal (1 / 2)) :
    ENNReal.ofReal (1 / 2 * exp (-(m * (1 / 2 * log (Q / D) +
      η * (2 / (Q - D) + 1 / (2 * (D * (1 - D / Q)))))))) ≤
        (volume : Measure (Fin m → ℝ))[|{y | ∑ i, y i ^ 2 ≤ m * (Q - D + 4 * η)}]
          {y | ∑ i, (x i - y i) ^ 2 ≤ m * (D + 4 * η)} := by
  have hQ : 0 < Q := hD.trans hDQ
  have hw : 0 < Q - D := sub_pos.2 hDQ
  set c := 1 - D / Q with hc
  have hc0 : 0 < c := by rw [hc, sub_pos, div_lt_one hQ]; exact hDQ
  have hc1 : c < 1 := by rw [hc]; linarith [div_pos hD hQ]
  have hcQ : c * Q = Q - D := by rw [hc]; field_simp
  set v := D * c with hv
  have hv0 : 0 < v := mul_pos hD hc0
  have hm0 : 0 ≤ (m : ℝ) := m.cast_nonneg
  set A : Set (Fin m → ℝ) :=
    {z | |∑ i, z i ^ 2 - m * v| < m * η ∧ |∑ i, x i * z i| < m * η} with hA
  have hAm : MeasurableSet A :=
    (measurableSet_lt (by fun_prop : Measurable fun z : Fin m → ℝ ↦ |∑ i, z i ^ 2 - m * v|)
      measurable_const).inter (measurableSet_lt
        (by fun_prop : Measurable fun z : Fin m → ℝ ↦ |∑ i, x i * z i|) measurable_const)
  set B : Set (Fin m → ℝ) := {y | ∑ i, (x i - y i) ^ 2 ≤ m * (D + 4 * η)} with hB
  set S : Set (Fin m → ℝ) := {y | ∑ i, y i ^ 2 ≤ m * (Q - D + 4 * η)} with hS
  have hSm : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
  have hc2 : c ^ 2 ≤ 1 := by nlinarith
  have hc3 : (1 - c) ^ 2 ≤ 1 := by nlinarith
  -- the points `c x + z`, `z ∈ A`, are in the ball around `x`
  have hsub : ∀ z ∈ A, c • x + z ∈ B := by
    rintro z ⟨hz1, hz2⟩
    obtain ⟨hz3, hz4⟩ := abs_lt.1 hz1
    obtain ⟨hz5, hz6⟩ := abs_lt.1 hz2
    have h1 : ∑ i, (x i - (c • x + z) i) ^ 2 =
        (1 - c) ^ 2 * ∑ i, x i ^ 2 - 2 * (1 - c) * ∑ i, x i * z i + ∑ i, z i ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    change ∑ i, (x i - (c • x + z) i) ^ 2 ≤ m * (D + 4 * η)
    rw [h1]
    have h2 : (1 - c) ^ 2 * Q + v = D := by
      rw [hv, hc]; field_simp; ring
    have h4 : (1 - c) ^ 2 * ∑ i, x i ^ 2 ≤ (1 - c) ^ 2 * (m * Q + m * η) := by
      gcongr; linarith
    have h5 : (1 - c) ^ 2 * (m * η) ≤ 1 * (m * η) := by gcongr
    have h6 : -(2 * (1 - c) * ∑ i, x i * z i) ≤ 2 * (m * η) := by
      have h7 : (1 - c) * -(∑ i, x i * z i) ≤ (1 - c) * (m * η) := by
        gcongr
        linarith
      have h8 : (1 - c) * (m * η) ≤ 1 * (m * η) := by
        gcongr; linarith
      nlinarith
    calc _ ≤ (1 - c) ^ 2 * (m * Q + m * η) + 2 * (m * η) + (m * v + m * η) := by linarith
      _ = m * ((1 - c) ^ 2 * Q + v) + ((1 - c) ^ 2 * (m * η)) + 3 * (m * η) := by ring
      _ ≤ m * D + 1 * (m * η) + 3 * (m * η) := by rw [h2]; linarith
      _ = _ := by ring
  -- and in the ball around `0`
  have hsub' : ∀ z ∈ A, c • x + z ∈ S := by
    rintro z ⟨hz1, hz2⟩
    obtain ⟨hz3, hz4⟩ := abs_lt.1 hz1
    obtain ⟨hz5, hz6⟩ := abs_lt.1 hz2
    have h1 : ∑ i, (c • x + z) i ^ 2 =
        c ^ 2 * ∑ i, x i ^ 2 + 2 * c * ∑ i, x i * z i + ∑ i, z i ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h2 : c ^ 2 * Q + v = Q - D := by
      rw [hv, ← hcQ]; have : D = Q - c * Q := by rw [hcQ]; ring
      rw [this]; ring
    change ∑ i, (c • x + z) i ^ 2 ≤ m * (Q - D + 4 * η)
    rw [h1]
    have h4 : c ^ 2 * ∑ i, x i ^ 2 ≤ c ^ 2 * (m * Q + m * η) := by gcongr; linarith
    have h5 : c ^ 2 * (m * η) ≤ 1 * (m * η) := by gcongr
    have h6 : c * ∑ i, x i * z i ≤ 1 * (m * η) := by
      calc c * ∑ i, x i * z i ≤ c * (m * η) := by gcongr
        _ ≤ _ := by gcongr
    calc _ ≤ c ^ 2 * (m * Q + m * η) + 2 * (m * η) + (m * v + m * η) := by linarith
      _ = m * (c ^ 2 * Q + v) + c ^ 2 * (m * η) + 3 * (m * η) := by ring
      _ ≤ _ := by rw [h2]; linarith
  -- the volume of `A`
  set a : ℝ := m / 2 * log (2 * π * v) + m / 2 - m * η / (2 * v) with ha
  have hvolA : ENNReal.ofReal (1 / 2 * exp a) ≤ volume A := by
    have h1 : ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal (exp (-a)) * volume A := by
      refine hz.le.trans ?_
      rw [whiteNoise_eq_withDensity_whiteNoiseDensity hv0, withDensity_apply _ hAm,
        ← setLIntegral_const]
      refine setLIntegral_mono' hAm fun z hz' ↦ ENNReal.ofReal_le_ofReal ?_
      rw [← exp_log (whiteNoiseDensity_pos hv0 z), log_whiteNoiseDensity hv0]
      refine exp_le_exp.2 ?_
      have h2 := (abs_lt.1 hz'.1).1
      have h3 : m / 2 - m * η / (2 * v) ≤ (2 * v)⁻¹ * ∑ i, z i ^ 2 := by
        rw [le_inv_mul_iff₀ (by positivity)]
        refine le_trans (le_of_eq ?_) (by linarith : m * v - m * η ≤ ∑ i, z i ^ 2)
        field_simp
      rw [ha]
      linarith
    calc ENNReal.ofReal (1 / 2 * exp a) = ENNReal.ofReal (exp a) * ENNReal.ofReal (1 / 2) := by
          rw [mul_comm, ENNReal.ofReal_mul (exp_pos _).le]
      _ ≤ ENNReal.ofReal (exp a) * (ENNReal.ofReal (exp (-a)) * volume A) := by gcongr
      _ = volume A := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, add_neg_cancel,
            exp_zero, ENNReal.ofReal_one, one_mul]
  have hAle : volume A ≤ volume (S ∩ B) := by
    have hBm : MeasurableSet B := measurableSet_le (by fun_prop) measurable_const
    rw [← (measurePreserving_add_left (volume : Measure (Fin m → ℝ)) (c • x)).measure_preimage
      (hSm.inter hBm).nullMeasurableSet]
    exact measure_mono fun z hz' ↦ ⟨hsub' z hz', hsub z hz'⟩
  -- the quotient of the volumes
  set b : ℝ := m / 2 * log (2 * π * (Q - D + 4 * η)) + m / 2 with hb
  have hvolS : volume S ≤ ENNReal.ofReal (exp b) := volume_sum_sq_le (by positivity)
  have hlog : log (Q - D + 4 * η) - log v ≤ log (Q / D) + 4 * η / (Q - D) := by
    have h1 : log (Q / D) = log (Q - D) - log v := by
      rw [← log_div hw.ne' hv0.ne', hv, ← hcQ]
      congr 1
      field_simp
    have h2 : log (Q - D + 4 * η) = log (Q - D) + log (1 + 4 * η / (Q - D)) := by
      rw [← log_mul hw.ne' (by positivity)]
      congr 1
      field_simp
    have h3 := log_le_sub_one_of_pos (show 0 < 1 + 4 * η / (Q - D) by positivity)
    rw [h1, h2]
    linarith
  rw [cond_apply hSm]
  calc _ ≤ (ENNReal.ofReal (exp b))⁻¹ * ENNReal.ofReal (1 / 2 * exp a) := by
        rw [← ENNReal.ofReal_inv_of_pos (exp_pos _), ← exp_neg,
          ← ENNReal.ofReal_mul (exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [show exp (-b) * (1 / 2 * exp a) = 1 / 2 * exp (-b + a) by rw [exp_add]; ring]
        gcongr
        rw [ha, hb, log_mul (by positivity) hv0.ne', log_mul (by positivity) (by positivity)]
        have h1 := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (m : ℝ) / 2)
        have h2 : m * (1 / 2 * log (Q / D) + η * (2 / (Q - D) + 1 / (2 * v))) =
            m / 2 * (log (Q / D) + 4 * η / (Q - D)) + m * η / (2 * v) := by
          field_simp
          ring
        rw [h2]
        linarith
    _ ≤ _ := by
        gcongr
        exact hvolA.trans hAle

/-- **Covering a source by points at random in a ball.** Let the blocks of `m` samples have the laws
`μ m`, with a power that settles at `Q`: `(1/m) ∑ᵢ xᵢ² → Q` in probability. For `0 < D < Q` and
`η > 0`, for every large `m`, there are at most `exp (m (½ log (Q / D) + η))` points in the ball of
squared radius `m (Q - D + η)` such that the block is, up to a probability `η`, at a squared
distance at most `m (D + η)` from one of them. -/
theorem eventually_exists_covering_of_power {Q D : ℝ} (hD : 0 < D) (hDQ : D < Q)
    {μ : (m : ℕ) → Measure (Fin m → ℝ)} [∀ m, IsProbabilityMeasure (μ m)]
    (hμ : ∀ θ > 0, Tendsto (fun m : ℕ ↦ μ m {x | m * θ ≤ |∑ i, x i ^ 2 - m * Q|}) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∃ (M : ℕ) (c : Fin M → Fin m → ℝ),
      (M : ℝ) ≤ exp (m * (1 / 2 * log (Q / D) + η)) ∧
      (∀ j, ∑ i, c j i ^ 2 ≤ m * (Q - D + η)) ∧
      μ m {x | ∀ j, m * (D + η) < ∑ i, (x i - c j i) ^ 2} ≤ ENNReal.ofReal η := by
  have hQ : 0 < Q := hD.trans hDQ
  have hw : 0 < Q - D := sub_pos.2 hDQ
  set v := D * (1 - D / Q) with hv
  have hv0 : 0 < v := mul_pos hD (by rw [sub_pos, div_lt_one hQ]; exact hDQ)
  set κ := 2 / (Q - D) + 1 / (2 * v) with hκ
  have hκ0 : 0 < κ := by positivity
  set L := 1 / 2 * log (Q / D) with hL
  have hL0 : 0 < L := mul_pos (by norm_num) (log_pos ((one_lt_div hD).2 hDQ))
  -- a smaller tolerance
  obtain ⟨θ, hθ, hθ1, hθ2⟩ : ∃ θ > 0, 4 * θ ≤ η ∧ θ * κ ≤ η / 4 := by
    refine ⟨min (η / 4) (η / (4 * κ)), by positivity, ?_, ?_⟩
    · linarith [min_le_left (η / 4) (η / (4 * κ))]
    · calc min (η / 4) (η / (4 * κ)) * κ ≤ η / (4 * κ) * κ := by gcongr; exact min_le_right _ _
        _ = η / 4 := by field_simp
  obtain ⟨C₂, hC₂, hZ⟩ := exists_whiteNoise_power_le hv0.le
  -- the conditions on `m`
  have hinv : ∀ a : ℝ, Tendsto (fun m : ℕ ↦ a / (m : ℝ)) atTop (𝓝 0) := fun a ↦
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hexp : Tendsto (fun m : ℕ ↦ exp (m * (η / 4))) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  have hexp2 : Tendsto (fun m : ℕ ↦ exp (-(1 / 2 * exp (m * (η / 4))))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (hexp.const_mul_atTop (by norm_num))
  filter_upwards [eventually_gt_atTop 0,
    (hμ θ hθ).eventually_le_const (ENNReal.ofReal_pos.2 (by positivity : 0 < η / 2)),
    (hinv (C₂ / θ ^ 2)).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4),
    (hinv (v * (Q + θ) / θ ^ 2)).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4),
    hexp.eventually_ge_atTop 2, hexp2.eventually_le_const (by positivity : 0 < η / 2)]
    with m hm h1 h2 h3 h4 h5
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  set G : Set (Fin m → ℝ) := {x | |∑ i, x i ^ 2 - m * Q| < m * θ} with hGdef
  have hGm : MeasurableSet G :=
    measurableSet_lt (by fun_prop : Measurable fun z : Fin m → ℝ ↦ |∑ i, z i ^ 2 - m * Q|)
      measurable_const
  set E : Set ((Fin m → ℝ) × (Fin m → ℝ)) :=
    {p | ∑ i, (p.1 i - p.2 i) ^ 2 ≤ m * (D + 4 * θ)} with hE
  have hEm : MeasurableSet E :=
    measurableSet_le (by fun_prop : Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦
      ∑ i, (p.1 i - p.2 i) ^ 2) measurable_const
  set s : ℝ := 1 / 2 * exp (-(m * (L + θ * κ))) with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := by
    have : exp (-(m * (L + θ * κ))) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    linarith
  -- the uniform law on the ball
  set S : Set (Fin m → ℝ) := {y | ∑ i, y i ^ 2 ≤ m * (Q - D + 4 * θ)} with hS
  have hSm : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  have hS0 : (volume : Measure (Fin m → ℝ)) S ≠ 0 := by
    have hopen : IsOpen {y : Fin m → ℝ | ∑ i, y i ^ 2 < m * (Q - D + 4 * θ)} :=
      isOpen_lt (by fun_prop) continuous_const
    refine (lt_of_lt_of_le (hopen.measure_pos volume ⟨0, ?_⟩) (measure_mono fun y hy ↦ ?_)).ne'
    · simp only [Set.mem_ofPred_eq, Pi.zero_apply]
      have : 0 < m * (Q - D + 4 * θ) := by positivity
      simpa using this
    · exact (show ∑ i, y i ^ 2 < m * (Q - D + 4 * θ) from hy).le
  have hS1 : (volume : Measure (Fin m → ℝ)) S ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (volume_sum_sq_le (by positivity))
  set r : Measure (Fin m → ℝ) := (volume : Measure (Fin m → ℝ))[|S] with hr
  have hrp : IsProbabilityMeasure r := cond_isProbabilityMeasure_of_finite hS0 hS1
  have hrS : r Sᶜ = 0 := by rw [hr, cond_apply hSm]; simp
  -- every typical value has many points near it
  have hnear : ∀ x ∈ G, ENNReal.ofReal s ≤ r (Prod.mk x ⁻¹' E) := fun x hx ↦ by
    refine le_cond_ball hD hDQ hθ hx ?_
    set A : Set (Fin m → ℝ) :=
      {z | |∑ i, z i ^ 2 - m * v| < m * θ ∧ |∑ i, x i * z i| < m * θ} with hA
    have hAm : MeasurableSet A :=
      (measurableSet_lt (by fun_prop : Measurable fun z : Fin m → ℝ ↦ |∑ i, z i ^ 2 - m * v|)
        measurable_const).inter (measurableSet_lt
          (by fun_prop : Measurable fun z : Fin m → ℝ ↦ |∑ i, x i * z i|) measurable_const)
    have hAc : whiteNoise m v Aᶜ ≤ ENNReal.ofReal (1 / 2) := by
      have hsub : Aᶜ ⊆ {z | m * θ ≤ |∑ i, z i ^ 2 - m * v|} ∪ {z | m * θ ≤ |∑ i, x i * z i|} := by
        intro z hz
        by_contra h
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at h
        exact hz h
      calc whiteNoise m v Aᶜ ≤ ENNReal.ofReal (C₂ / (m * θ ^ 2)) +
            ENNReal.ofReal (v * (∑ i, x i ^ 2) / (m * θ) ^ 2) :=
            (measure_mono hsub).trans ((measure_union_le _ _).trans
              (add_le_add (hZ m θ hm hθ) (whiteNoise_correlation_le hv0.le x hm hθ)))
        _ ≤ ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) := by
            refine add_le_add (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_ofReal ?_)
            · refine le_trans (le_of_eq ?_) h2
              field_simp
            · refine le_trans ?_ h3
              have hx2 : ∑ i, x i ^ 2 ≤ m * (Q + θ) := by
                have := (abs_lt.1 (show |∑ i, x i ^ 2 - m * Q| < m * θ from hx)).2
                linarith
              calc v * (∑ i, x i ^ 2) / (m * θ) ^ 2 ≤ v * (m * (Q + θ)) / (m * θ) ^ 2 := by gcongr
                _ = _ := by field_simp
        _ = _ := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    have h6 := prob_compl_eq_one_sub (μ := whiteNoise m v) hAm.compl
    rw [compl_compl] at h6
    rw [ge_iff_le, h6]
    refine le_trans (le_of_eq ?_) (tsub_le_tsub_left hAc 1)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
    norm_num
  set M := ⌈exp (m * (L + η / 2))⌉₊ with hM
  obtain ⟨c, hcS, hc⟩ := exists_points_uncovered_le (μ m) r hEm hGm hnear hrS M
  refine ⟨M, c, ?_, fun j ↦ (hcS j).trans (by gcongr), ?_⟩
  · -- the number of points
    have h7 : 1 ≤ exp (m * (L + η / 2)) := one_le_exp (by positivity)
    have h8 : 2 ≤ exp (m * (η / 2)) := h4.trans (exp_le_exp.2 (by gcongr; norm_num))
    calc (M : ℝ) ≤ exp (m * (L + η / 2)) + 1 := (Nat.ceil_lt_add_one (exp_pos _).le).le
      _ ≤ exp (m * (L + η / 2)) * 2 := by linarith
      _ ≤ exp (m * (L + η / 2)) * exp (m * (η / 2)) := by gcongr
      _ = exp (m * (L + η)) := by rw [← exp_add]; ring_nf
  · -- the uncovered set
    have hpow : (1 - ENNReal.ofReal s) ^ M ≤ ENNReal.ofReal (η / 2) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hs0.le,
        ← ENNReal.ofReal_pow (sub_nonneg.2 hs1)]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ h5)
      calc (1 - s) ^ M ≤ exp (-s) ^ M := by
            refine pow_le_pow_left₀ (sub_nonneg.2 hs1) ?_ M
            linarith [add_one_le_exp (-s)]
        _ = exp (-(s * M)) := by rw [← exp_natCast_mul]; ring_nf
        _ ≤ exp (-(1 / 2 * exp (m * (η / 4)))) := by
            refine exp_le_exp.2 (neg_le_neg ?_)
            calc 1 / 2 * exp (m * (η / 4))
                ≤ 1 / 2 * exp (-(m * (L + θ * κ)) + m * (L + η / 2)) := by
                  gcongr
                  have := mul_le_mul_of_nonneg_left hθ2 hm'.le
                  linarith
              _ = s * exp (m * (L + η / 2)) := by rw [exp_add, hs]; ring
              _ ≤ s * M := by gcongr; exact Nat.le_ceil _
    have hGc : μ m Gᶜ ≤ ENNReal.ofReal (η / 2) := by
      have : Gᶜ = {x : Fin m → ℝ | m * θ ≤ |∑ i, x i ^ 2 - m * Q|} := by
        ext x; simp [hGdef]
      rw [this]
      exact h1
    calc μ m {x | ∀ j, m * (D + η) < ∑ i, (x i - c j i) ^ 2}
        ≤ μ m {x | ∀ j, (x, c j) ∉ E} := by
          refine measure_mono fun x hx j hj ↦ ?_
          have h7 : ∑ i, (x i - c j i) ^ 2 ≤ m * (D + 4 * θ) := hj
          have h8 : m * (D + 4 * θ) ≤ m * (D + η) := by gcongr
          exact absurd (hx j) (not_lt.2 (h7.trans h8))
      _ ≤ μ m Gᶜ + (1 - ENNReal.ofReal s) ^ M := hc
      _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add hGc hpow
      _ = ENNReal.ofReal η := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

/-- **Covering white Gaussian noise.** For `0 < D < Q` and `η > 0`, for every large `m`, there are
at most `exp (m (½ log (Q / D) + η))` points such that white Gaussian noise of power `Q` on `m`
samples is, up to a probability `η`, at a squared distance at most `m (D + η)` from one of them. -/
theorem eventually_exists_gaussian_covering {Q D : ℝ} (hD : 0 < D) (hDQ : D < Q) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∃ (M : ℕ) (c : Fin M → Fin m → ℝ),
      (M : ℝ) ≤ exp (m * (1 / 2 * log (Q / D) + η)) ∧
      whiteNoise m Q {x | ∀ j, m * (D + η) < ∑ i, (x i - c j i) ^ 2} ≤ ENNReal.ofReal η := by
  obtain ⟨C, -, hC⟩ := exists_whiteNoise_power_le (hD.trans hDQ).le
  have h := eventually_exists_covering_of_power hD hDQ (μ := fun m ↦ whiteNoise m Q)
    (fun θ hθ ↦ ?_) hη
  · filter_upwards [h] with m hm
    obtain ⟨M, c, h1, -, h2⟩ := hm
    exact ⟨M, c, h1, h2⟩
  · have h1 : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (C / θ ^ 2 / m)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    refine (hC m θ hm hθ).trans (le_of_eq ?_)
    congr 1
    have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    field_simp

end InformationTheory
