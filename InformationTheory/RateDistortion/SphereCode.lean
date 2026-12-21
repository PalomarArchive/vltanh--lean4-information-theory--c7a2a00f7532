module

public import InformationTheory.RateDistortion.CodingBlocks
public import InformationTheory.RateDistortion.CodingConverse
public import InformationTheory.RateDistortion.CodingErgodic
public import InformationTheory.RateDistortion.GaussianCovering
public import InformationTheory.RateDistortion.MoreError

/-! # Codes of points in a sphere for the mean square error

Let `x` be a block of `m` samples of a source whose block power settles at `Q` in the mean:
`E |(1/m) ∑ᵢ xᵢ² - Q| → 0`. An ergodic source of finite power is of this kind, by the ergodic
theorem. Let `0 < N ≤ Q`.

For every `δ > 0` and every large `m` there is a code for the blocks of `m` samples, of at most
`exp (m (½ log (Q / N) + δ))` points in the ball of squared radius `m (Q - N + δ)`, whose mean
square error is at most `N` (`eventually_exists_sphereCode`). The points are those of the covering
`eventually_exists_covering_of_power`, taken at random in the ball, and the point `0`, which
represents the blocks that are far from all of them. So the rate of the source for the mean square
error `N` is at most `m (½ log (Q / N) + ε)` for every `ε > 0` and every large `m`
(`eventually_rateAtFidelity_meanSqError_le_of_power`): a code is a system of rate at most the
logarithm of the number of its points, and a smaller error does not cost a smaller rate.

## Main statements

* `InformationTheory.tendsto_integral_abs_blockPower_sub`: ergodic sources.
* `InformationTheory.eventually_exists_sphereCode`
* `InformationTheory.eventually_rateAtFidelity_meanSqError_le_of_power`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal

namespace InformationTheory

/-- For a stationary ergodic source of finite power, the power of the blocks of `m` samples tends in
the mean to the power of one sample. -/
theorem tendsto_integral_abs_blockPower_sub {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω}
    [IsProbabilityMeasure prob] {X : ℤ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (herg : IsErgodicSequence X prob) (h₂ : Integrable (fun ω ↦ X 0 ω ^ 2) prob) :
    Tendsto (fun m : ℕ ↦ ∫ x, |(∑ i, x i ^ 2) / m - ∫ ω, X 0 ω ^ 2 ∂prob|
      ∂(prob.map (sampleBlock X m))) atTop (𝓝 0) := by
  have hb : ∀ n, Measurable (sampleBlock X n) := fun n ↦ Measurable.of_eval fun i ↦ hX _
  have hφ : Measurable fun x : Fin 1 → ℝ ↦ x 0 ^ 2 := by fun_prop
  have hφi : Integrable (fun x : Fin 1 → ℝ ↦ x 0 ^ 2) (prob.map (sampleBlock X 1)) := by
    rw [integrable_map_measure hφ.aestronglyMeasurable (hb 1).aemeasurable]
    exact h₂
  have hφv : ∫ x : Fin 1 → ℝ, x 0 ^ 2 ∂(prob.map (sampleBlock X 1)) = ∫ ω, X 0 ω ^ 2 ∂prob := by
    rw [integral_map (hb 1).aemeasurable hφ.aestronglyMeasurable]
    rfl
  refine (tendsto_integral_abs_blockAverage_sub hX herg one_pos hφ hφi).congr fun m ↦ ?_
  have hc : Continuous fun x : Fin m → ℝ ↦
      |(∑ i, x i ^ 2) / m - ∫ ω, X 0 ω ^ 2 ∂prob| := by fun_prop
  rw [integral_map (hb m).aemeasurable hc.aestronglyMeasurable, hφv]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  simp only [Nat.cast_one, one_mul]
  congr 3
  rw [Fintype.sum_prod_type]
  simp [blockStart, sampleBlock]

variable {Q N : ℝ} {μ : (m : ℕ) → Measure (Fin m → ℝ)} [∀ m, IsProbabilityMeasure (μ m)]

/-- **Points at random in a sphere.** Let the power of the blocks of `m` samples of a source tend to
`Q` in the mean, and let `0 < N ≤ Q`. For every `δ > 0` and every large `m` there is a code of `M`
points, `M ≤ exp (m (½ log (Q / N) + δ))`, in the ball of squared radius `m (Q - N + δ)`, whose mean
square error is at most `N`. -/
theorem eventually_exists_sphereCode
    (h₂ : ∀ m, Integrable (fun x : Fin m → ℝ ↦ ∑ i, x i ^ 2) (μ m))
    (hμ : Tendsto (fun m : ℕ ↦ ∫ x, |(∑ i, x i ^ 2) / m - Q| ∂(μ m)) atTop (𝓝 0))
    (hN : 0 < N) (hNQ : N ≤ Q) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∃ (M : ℕ) (c : Fin M → Fin m → ℝ) (f : (Fin m → ℝ) → Fin M),
      Measurable f ∧ (M : ℝ) ≤ exp (m * (1 / 2 * log (Q / N) + δ)) ∧
        (∀ j, ∑ i, c j i ^ 2 ≤ m * (Q - N + δ)) ∧
        Integrable (fun x ↦ meanSqError x (c (f x))) (μ m) ∧
        ∫ x, meanSqError x (c (f x)) ∂(μ m) ≤ N := by
  have hQ : 0 < Q := hN.trans_le hNQ
  -- an error `D` slightly below `N`
  obtain ⟨D, ⟨hD1, hD2⟩, hDN, hD0⟩ : ∃ D, (1 / 2 * log (Q / D) < 1 / 2 * log (Q / N) + δ / 4 ∧
      Q - D < Q - N + δ / 2) ∧ D < N ∧ 0 < D := by
    have h1 : ContinuousAt (fun D ↦ 1 / 2 * log (Q / D)) N :=
      ((continuousAt_const.div continuousAt_id hN.ne').log (div_pos hQ hN).ne').const_mul _
    have h2 : ContinuousAt (fun D ↦ Q - D) N := by fun_prop
    have h3 := (h1.eventually_lt_const (u := 1 / 2 * log (Q / N) + δ / 4) (by linarith)).and
      (h2.eventually_lt_const (u := Q - N + δ / 2) (by linarith))
    have h4 : ∀ᶠ D in 𝓝[<] N, D < N := eventually_mem_nhdsWithin
    have h5 : ∀ᶠ D in 𝓝[<] N, 0 < D := nhdsWithin_le_nhds (lt_mem_nhds hN)
    exact ((h3.filter_mono nhdsWithin_le_nhds).and (h4.and h5)).exists
  have hDQ : D < Q := hDN.trans_le hNQ
  -- the allowance `η`
  obtain ⟨η, hη, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ δ / 4 ∧ η * (Q + 2) ≤ N - D := by
    refine ⟨min (δ / 4) ((N - D) / (Q + 2)), lt_min (by linarith) (by
      have := sub_pos.2 hDN; positivity), min_le_left _ _, ?_⟩
    calc min (δ / 4) ((N - D) / (Q + 2)) * (Q + 2) ≤ (N - D) / (Q + 2) * (Q + 2) := by
          gcongr; exact min_le_right _ _
      _ = N - D := by field_simp
  -- the block power, and its deviation from `Q`
  have hdev : ∀ m, Integrable (fun x : Fin m → ℝ ↦ |(∑ i, x i ^ 2) / m - Q|) (μ m) := fun m ↦
    (((h₂ m).div_const _).sub (integrable_const Q)).abs
  have hprob : ∀ θ > 0, Tendsto (fun m : ℕ ↦
      μ m {x | m * θ ≤ |∑ i, x i ^ 2 - m * Q|}) atTop (𝓝 0) := fun θ hθ ↦ by
    have h1 : Tendsto (fun m : ℕ ↦ ENNReal.ofReal
        ((∫ x, |(∑ i, x i ^ 2) / m - Q| ∂(μ m)) / θ)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (hμ.div_const θ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
    have h2 := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun x : Fin m → ℝ ↦ abs_nonneg ((∑ i, x i ^ 2) / m - Q)) (hdev m) θ
    have h3 : {x : Fin m → ℝ | m * θ ≤ |∑ i, x i ^ 2 - m * Q|} =
        {x | θ ≤ |(∑ i, x i ^ 2) / m - Q|} := by
      ext x
      have : ∑ i, x i ^ 2 - m * Q = m * ((∑ i, x i ^ 2) / m - Q) := by field_simp
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, this, abs_mul, abs_of_pos hm',
        mul_le_mul_iff_right₀ hm']
    rw [h3, ← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' hθ).2 h2)
  have hlog : ∀ᶠ m : ℕ in atTop, log 2 ≤ m * (δ / 2) :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)).eventually_ge_atTop _
  filter_upwards [eventually_exists_covering_of_power hD0 hDQ hprob hη,
    hμ.eventually_le_const hη, hlog, eventually_gt_atTop 0] with m hcov hdevm hlogm hm
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  obtain ⟨M, c, hM, hc, hU⟩ := hcov
  -- the points of the covering, and the point `0`
  set A : Fin M → Set (Fin m → ℝ) := fun j ↦ {x | ∑ i, (x i - c j i) ^ 2 ≤ m * (D + η)} with hA
  have hAm : ∀ j, MeasurableSet (A j) := fun j ↦
    measurableSet_le (by fun_prop) measurable_const
  obtain ⟨f, hf, hfs⟩ := exists_measurable_encoder A hAm
  set g : Fin (M + 1) → Fin m → ℝ := Fin.snoc (α := fun _ ↦ Fin m → ℝ) c 0 with hg
  set U : Set (Fin m → ℝ) := {x | ∀ j, m * (D + η) < ∑ i, (x i - c j i) ^ 2} with hUdef
  have hUm : MeasurableSet U := by
    have : U = ⋂ j, (A j)ᶜ := by ext x; simp [hUdef, hA]
    rw [this]
    exact MeasurableSet.iInter fun j ↦ (hAm j).compl
  have hUr : (μ m).real U ≤ η := ENNReal.toReal_le_of_le_ofReal hη.le hU
  have hmeas : Measurable fun x ↦ meanSqError x (g (f x)) := by
    have h1 : Measurable fun x ↦ g (f x) := (measurable_of_finite g).comp hf
    unfold meanSqError
    fun_prop
  have h0 : ∀ x, 0 ≤ meanSqError x (g (f x)) := fun x ↦ by unfold meanSqError; positivity
  -- the error of each block
  have hle : ∀ x, meanSqError x (g (f x)) ≤
      (D + η) + U.indicator (fun _ ↦ Q) x + |(∑ i, x i ^ 2) / m - Q| := fun x ↦ by
    rcases hfs x with ⟨j, hj, hxj⟩ | ⟨hj, hx⟩
    · have h1 : g (f x) = c j := by rw [hj, hg, Fin.snoc_castSucc]
      have h2 : meanSqError x (c j) ≤ D + η := by
        rw [meanSqError, div_le_iff₀ hm']
        linarith [show ∑ i, (x i - c j i) ^ 2 ≤ m * (D + η) from hxj]
      have h3 : 0 ≤ U.indicator (fun _ ↦ Q) x := Set.indicator_nonneg (fun _ _ ↦ hQ.le) x
      rw [h1]
      linarith [abs_nonneg ((∑ i, x i ^ 2) / m - Q)]
    · have h1 : g (f x) = 0 := by rw [hj, hg, Fin.snoc_last]
      have h2 : x ∈ U := fun j ↦ not_le.1 (hx j)
      have h3 : meanSqError x 0 = (∑ i, x i ^ 2) / m := by simp [meanSqError]
      rw [h1, h3, Set.indicator_of_mem h2]
      linarith [le_abs_self ((∑ i, x i ^ 2) / m - Q)]
  have hint : Integrable (fun x ↦ (D + η) + U.indicator (fun _ ↦ Q) x +
      |(∑ i, x i ^ 2) / m - Q|) (μ m) :=
    ((integrable_const _).add ((integrable_const Q).indicator hUm)).add (hdev m)
  have hi : Integrable (fun x ↦ meanSqError x (g (f x))) (μ m) :=
    hint.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (h0 x)]; exact hle x)
  refine ⟨M + 1, g, f, hf, ?_, fun j ↦ ?_, hi, ?_⟩
  · -- the number of points
    have h1 : (1 : ℝ) ≤ exp (m * (1 / 2 * log (Q / D) + η)) := one_le_exp (by
      have := log_nonneg ((one_le_div hD0).2 hDQ.le)
      positivity)
    calc ((M + 1 : ℕ) : ℝ) ≤ 2 * exp (m * (1 / 2 * log (Q / D) + η)) := by push_cast; linarith
      _ = exp (log 2 + m * (1 / 2 * log (Q / D) + η)) := by
          rw [exp_add, exp_log two_pos]
      _ ≤ exp (m * (δ / 2) + m * (1 / 2 * log (Q / N) + δ / 4 + δ / 4)) := by gcongr
      _ = exp (m * (1 / 2 * log (Q / N) + δ)) := by congr 1; ring
  · -- they are in the ball
    refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · rw [hg, Fin.snoc_last]
      have : 0 ≤ Q - N + δ := by linarith
      simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero]
      positivity
    · rw [hg, Fin.snoc_castSucc]
      exact (hc j).trans (mul_le_mul_of_nonneg_left (by linarith) hm'.le)
  · -- the mean square error
    refine (integral_mono hi hint hle).trans ?_
    have hUi : Integrable (U.indicator fun _ ↦ Q) (μ m) := (integrable_const Q).indicator hUm
    have h2 : Integrable (fun x ↦ (D + η) + U.indicator (fun _ ↦ Q) x) (μ m) :=
      (integrable_const _).add hUi
    rw [integral_add h2 (hdev m), integral_add (integrable_const _) hUi,
      integral_indicator_const _ hUm, integral_const, probReal_univ, one_smul, smul_eq_mul]
    have h1 : (μ m).real U * Q ≤ η * Q := by gcongr
    linarith

/-- **The rate by points at random in a sphere.** Let the power of the blocks of `m` samples of a
source tend to `Q` in the mean, and let `0 < N ≤ Q`. For every `ε > 0` and every large `m`, the rate
of the blocks of `m` samples for the mean square error `N` is at most `m (½ log (Q / N) + ε)`. -/
theorem eventually_rateAtFidelity_meanSqError_le_of_power
    (h₂ : ∀ m, Integrable (fun x : Fin m → ℝ ↦ ∑ i, x i ^ 2) (μ m))
    (hμ : Tendsto (fun m : ℕ ↦ ∫ x, |(∑ i, x i ^ 2) / m - Q| ∂(μ m)) atTop (𝓝 0))
    (hN : 0 < N) (hNQ : N ≤ Q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, rateAtFidelity (μ m) meanSqError N ≤
      ENNReal.ofReal (m * (1 / 2 * log (Q / N) + ε)) := by
  filter_upwards [eventually_exists_sphereCode h₂ hμ hN hNQ hε, eventually_gt_atTop 0]
    with m ⟨M, c, f, hf, hM, _, hi, hv⟩ hm
  have hρ : Measurable (Function.uncurry (meanSqError (n := m))) := by
    unfold meanSqError Function.uncurry
    fun_prop
  refine (rateAtFidelity_meanSqError_anti hm (μ m) hv).trans <|
    (rateAtFidelity_integral_sourceCode_le (μ m) hρ hf c hi).trans <| ENNReal.ofReal_le_ofReal ?_
  have hM0 : 0 < M := Fin.pos (f 0)
  rw [← log_exp (m * (1 / 2 * log (Q / N) + ε))]
  exact log_le_log (Nat.cast_pos.2 hM0) hM

end InformationTheory
