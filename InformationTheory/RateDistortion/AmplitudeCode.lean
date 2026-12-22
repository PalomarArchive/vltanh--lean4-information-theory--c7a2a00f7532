module

public import InformationTheory.RateDistortion.SphereCode
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Function.UniformIntegrable

/-! # Codes of points in a sphere with finitely many amplitudes

Let `x` be a block of `m` samples of a source of mean power at most `Q`, whose block power
`S(x) = (1/m) ∑ᵢ xᵢ²` is random: it need not settle at a value, as for a stationary source that is a
mixture of noises of different powers. The points in one sphere of `eventually_exists_sphereCode`
are for block powers that tend to `Q` in the mean. When the block powers are uniformly integrable,
one set of points in a sphere and finitely many amplitudes represent the source with a mean square
error `N ≤ Q` at the cost `½ log (Q / N)` per sample (`eventually_exists_amplitudeCode`):

* The block is brought to the power `Q`: `x = b x'` with `b = √(S(x) / Q)` and `∑ᵢ x'ᵢ² = m Q`. The
  covering `eventually_exists_covering_of_power` applies to `x'`: of about `(Q / D)^{m/2}` points
  taken at random in the ball of squared radius near `m (Q - D)`, one is at a squared distance at
  most about `m D` from `x'`, up to a small probability.
* The amplitude `b` is given to within `τ` by one of the finitely many numbers `τ j`, `τ j ≤ b`,
  when `S(x) ≤ K`. The recovered message is `τ j c`, `c` the point found for `x'`; its squared
  distance from `x` is about `b² m D = m D S(x) / Q`, whose mean is at most `m D`.
* The blocks with `S(x) > K`, and those for which no point is found, are represented by `0`, at the
  squared distance `m S(x)`. The first have a small part of the power when the block powers are
  uniformly integrable, as they are for a stationary source of finite power
  (`exists_blockPower_tail_le`), and the second have a small probability, of the order of `1 / K`.
* The points are brought into the ball of squared radius `m (Q - N)` by
  `exists_scaling_meanSqError_le`.

The number of the amplitudes does not depend on `m`, so that it does not count in the rate
(`eventually_rateAtFidelity_meanSqError_le_of_blockPower_tail`).

## Main statements

* `InformationTheory.exists_blockPower_tail_le`: stationary sources.
* `InformationTheory.eventually_exists_amplitudeCode`
* `InformationTheory.eventually_rateAtFidelity_meanSqError_le_of_blockPower_tail`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal NNReal

namespace InformationTheory

section Stationary

variable {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
  {X : ℤ → Ω → ℝ}

omit [IsProbabilityMeasure prob] in
/-- For a stationary source of finite power, the mean power of the blocks is that of one sample. -/
theorem integral_blockPower_of_isStationarySequence (hX : ∀ k, Measurable (X k))
    (hstat : IsStationarySequence X prob) (h₂ : Integrable (fun ω ↦ X 0 ω ^ 2) prob) (m : ℕ) :
    Integrable (fun x : Fin m → ℝ ↦ ∑ i, x i ^ 2) (prob.map (sampleBlock X m)) ∧
      ∫ x : Fin m → ℝ, ∑ i, x i ^ 2 ∂(prob.map (sampleBlock X m)) =
        m * ∫ ω, X 0 ω ^ 2 ∂prob := by
  have hsq : ∀ k : ℕ, Integrable (fun ω ↦ X (k : ℕ) ω ^ 2) prob ∧
      ∫ ω, X (k : ℕ) ω ^ 2 ∂prob = ∫ ω, X 0 ω ^ 2 ∂prob := fun k ↦ by
    have h := (hstat.identDistrib_apply hX k).comp (measurable_id.pow_const 2)
    exact ⟨h.integrable_iff.2 h₂, h.integral_eq⟩
  have hb : Measurable (sampleBlock X m) := Measurable.of_eval fun i ↦ hX _
  have hs : AEStronglyMeasurable (fun x : Fin m → ℝ ↦ ∑ i, x i ^ 2)
      (prob.map (sampleBlock X m)) :=
    (by fun_prop : Continuous fun x : Fin m → ℝ ↦ ∑ i, x i ^ 2).aestronglyMeasurable
  refine ⟨(integrable_map_measure hs hb.aemeasurable).2
    (integrable_finsetSum _ fun i _ ↦ (hsq i).1), ?_⟩
  rw [integral_map hb.aemeasurable hs]
  refine (integral_finsetSum _ fun (i : Fin m) _ ↦ (hsq i).1).trans ?_
  rw [Finset.sum_congr rfl fun (i : Fin m) _ ↦ (hsq i).2]
  simp

/-- **The powers of the blocks of a stationary source are uniformly integrable.** For a stationary
source of finite power and every `η > 0` there is a bound `K` such that the blocks of power above
`K` have at most the part `η` of the mean power, for every length `m`. -/
theorem exists_blockPower_tail_le (hX : ∀ k, Measurable (X k))
    (hstat : IsStationarySequence X prob) (h₂ : Integrable (fun ω ↦ X 0 ω ^ 2) prob) {η : ℝ}
    (hη : 0 < η) : ∃ K : ℝ, ∀ m : ℕ,
      ∫ x : Fin m → ℝ, {x : Fin m → ℝ | K < (∑ i, x i ^ 2) / m}.indicator
        (fun x ↦ (∑ i, x i ^ 2) / m) x ∂(prob.map (sampleBlock X m)) ≤ η := by
  have hid : ∀ k : ℕ, IdentDistrib (fun ω ↦ X (k : ℕ) ω ^ 2) (fun ω ↦ X ((0 : ℕ) : ℤ) ω ^ 2)
      prob prob := fun k ↦ (hstat.identDistrib_apply hX k).comp (measurable_id.pow_const 2)
  have h1 : UniformIntegrable (fun (k : ℕ) ω ↦ X (k : ℕ) ω ^ 2) 1 prob :=
    MemLp.uniformIntegrable_of_identDistrib (j := 0) le_rfl ENNReal.one_ne_top
      (memLp_one_iff_integrable.2 h₂) hid
  obtain ⟨C, hC⟩ := (uniformIntegrable_average_real le_rfl h1).spec one_ne_zero
    ENNReal.one_ne_top (ENNReal.ofReal_pos.2 hη)
  refine ⟨C, fun m ↦ ?_⟩
  have hb : Measurable (sampleBlock X m) := Measurable.of_eval fun i ↦ hX _
  have hS : Measurable fun x : Fin m → ℝ ↦ (∑ i, x i ^ 2) / m := by fun_prop
  have hA : MeasurableSet {x : Fin m → ℝ | (C : ℝ) < (∑ i, x i ^ 2) / m} :=
    measurableSet_lt measurable_const hS
  rw [integral_map hb.aemeasurable (hS.indicator hA).aestronglyMeasurable]
  have h0 : ∀ ω, 0 ≤ {x : Fin m → ℝ | (C : ℝ) < (∑ i, x i ^ 2) / m}.indicator
      (fun x ↦ (∑ i, x i ^ 2) / m) (sampleBlock X m ω) := fun ω ↦
    Set.indicator_nonneg (fun x _ ↦ by positivity) _
  have h2 := hC m
  have hG : Measurable ((∑ i ∈ Finset.range m, fun ω ↦ X (i : ℕ) ω ^ 2) / (m : Ω → ℝ)) := by
    refine Measurable.div ?_ measurable_const
    rw [show (∑ i ∈ Finset.range m, fun ω ↦ X (i : ℕ) ω ^ 2) =
      fun ω ↦ ∑ i ∈ Finset.range m, X (i : ℕ) ω ^ 2 by ext; simp]
    exact Finset.measurable_sum _ fun (i : ℕ) _ ↦ (hX i).pow_const 2
  rw [eLpNorm_one_eq_lintegral_eNorm
    (hG.indicator (measurableSet_le measurable_const hG.nnNorm)).aestronglyMeasurable] at h2
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0)
    ((hS.indicator hA).comp hb).aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal hη.le ((lintegral_mono fun ω ↦ ?_).trans h2)
  have h3 : ((∑ i ∈ Finset.range m, fun ω ↦ X (i : ℕ) ω ^ 2) / (m : Ω → ℝ)) ω =
      (∑ i, sampleBlock X m ω i ^ 2) / m := by
    simp only [Pi.div_apply, Finset.sum_apply, Pi.natCast_apply, sampleBlock]
    rw [Finset.sum_range fun k ↦ X (k : ℕ) ω ^ 2]
  by_cases h : (C : ℝ) < (∑ i, sampleBlock X m ω i ^ 2) / m
  · have h4 : ω ∈ {ω | C ≤ ‖((∑ i ∈ Finset.range m, fun ω ↦ X (i : ℕ) ω ^ 2) /
        (m : Ω → ℝ)) ω‖₊} := by
      rw [Set.mem_ofPred_eq, h3, ← NNReal.coe_le_coe, coe_nnNorm,
        Real.norm_of_nonneg (by positivity)]
      exact h.le
    rw [Set.indicator_of_mem h4, h3, Set.indicator_of_mem (by exact h),
      Real.eNorm_of_nonneg (by positivity)]
  · rw [Set.indicator_of_notMem (by exact h)]
    simp

end Stationary

/-- The error of an amplitude: for `x = b u`, a point `c` at a squared distance at most `m D` from
`u` and an amplitude `a` with `|b - a| ≤ τ`, the squared distance of `x` and `a c`. -/
private theorem sum_sq_mul_sub_mul_le {m : ℕ} {u c : Fin m → ℝ} {a b τ θ D r : ℝ} (hθ : 0 < θ)
    (hab : |b - a| ≤ τ) (hu : ∑ i, (u i - c i) ^ 2 ≤ m * D) (hc : ∑ i, c i ^ 2 ≤ m * r) :
    ∑ i, (b * u i - a * c i) ^ 2 ≤
      m * ((1 + θ) * b ^ 2 * D + (1 + θ⁻¹) * τ ^ 2 * r) := by
  have h1 : ∀ i, (b * u i - a * c i) ^ 2 ≤
      (1 + θ) * b ^ 2 * (u i - c i) ^ 2 + (1 + θ⁻¹) * (b - a) ^ 2 * c i ^ 2 := fun i ↦ by
    have h2 : b * u i - a * c i = b * (u i - c i) + (b - a) * c i := by ring
    have h3 : 0 ≤ (θ * (b * (u i - c i)) - (b - a) * c i) ^ 2 / θ := by positivity
    have h4 : (θ * (b * (u i - c i)) - (b - a) * c i) ^ 2 / θ =
        θ * (b * (u i - c i)) ^ 2 + θ⁻¹ * ((b - a) * c i) ^ 2 -
          2 * (b * (u i - c i)) * ((b - a) * c i) := by field_simp; ring
    rw [h2]
    rw [h4] at h3
    nlinarith
  have h5 : (b - a) ^ 2 ≤ τ ^ 2 := sq_le_sq' (abs_le.1 hab).1 (abs_le.1 hab).2
  calc ∑ i, (b * u i - a * c i) ^ 2
      ≤ ∑ i, ((1 + θ) * b ^ 2 * (u i - c i) ^ 2 + (1 + θ⁻¹) * (b - a) ^ 2 * c i ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ h1 i
    _ = (1 + θ) * b ^ 2 * ∑ i, (u i - c i) ^ 2 + (1 + θ⁻¹) * (b - a) ^ 2 * ∑ i, c i ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ (1 + θ) * b ^ 2 * (m * D) + (1 + θ⁻¹) * τ ^ 2 * (m * r) := by
        have h6 : 0 ≤ ∑ i, c i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
        gcongr
    _ = _ := by ring

variable {Q N : ℝ} {μ : (m : ℕ) → Measure (Fin m → ℝ)} [∀ m, IsProbabilityMeasure (μ m)]

/-- The block `x` brought to the power `Q`: `x = √(S(x) / Q) x'`, where `S(x)` is the power of `x`;
a block of power `0` is sent to a block of equal samples. -/
private noncomputable def normalizedBlock (Q : ℝ) {m : ℕ} (x : Fin m → ℝ) : Fin m → ℝ :=
  open Classical in
  if (∑ i, x i ^ 2) / m = 0 then fun _ ↦ √Q else fun i ↦ x i / √((∑ i, x i ^ 2) / m / Q)

private theorem measurable_normalizedBlock (Q : ℝ) (m : ℕ) :
    Measurable (normalizedBlock Q (m := m)) := by
  classical
  unfold normalizedBlock
  refine Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const) measurable_const ?_
  exact Measurable.of_eval fun i ↦ by fun_prop

private theorem normalizedBlock_spec (hQ : 0 < Q) {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ) :
    ∑ i, normalizedBlock Q x i ^ 2 = m * Q ∧
      ∀ i, x i = √((∑ i, x i ^ 2) / m / Q) * normalizedBlock Q x i := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hS : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  by_cases h : (∑ i, x i ^ 2) / m = 0
  · have h1 : ∑ i, x i ^ 2 = 0 := by
      rcases div_eq_zero_iff.1 h with h | h
      · exact h
      · exact absurd h hm'.ne'
    have h2 : ∀ i, x i = 0 := fun i ↦
      pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).1
        h1 i (Finset.mem_univ i))
    refine ⟨?_, fun i ↦ by rw [h, h2 i]; simp⟩
    simp [normalizedBlock, h, sq_sqrt hQ.le]
  · have h1 : 0 < (∑ i, x i ^ 2) / m := lt_of_le_of_ne (by positivity) (Ne.symm h)
    have h2 : 0 < √((∑ i, x i ^ 2) / m / Q) := sqrt_pos.2 (by positivity)
    have h3 : ∑ i, x i ^ 2 ≠ 0 := fun h0 ↦ h (by rw [h0, zero_div])
    simp only [normalizedBlock, h, ite_false]
    refine ⟨?_, fun i ↦ by field_simp⟩
    simp_rw [div_pow]
    rw [← Finset.sum_div, sq_sqrt (by positivity)]
    field_simp

/-- **Points at random in a sphere, with finitely many amplitudes.** Let the blocks of `m` samples
of a source have a mean power at most `Q` per sample and uniformly integrable powers, and let
`0 < N ≤ Q`. For every `δ > 0` there are finitely many amplitudes `a₁, …, a_J ≥ 0` such that, for
every large `m`, there is a set of `M` points, `M ≤ exp (m (½ log (Q / N) + δ))`, in the ball of
squared radius `m (Q - N)`, and an encoder of the blocks by a point `c` and an amplitude `a`, for
which the mean square error of the recovered message `a c` is at most `N`. -/
theorem eventually_exists_amplitudeCode
    (h₂ : ∀ m, Integrable (fun x : Fin m → ℝ ↦ ∑ i, x i ^ 2) (μ m))
    (hQ : ∀ m, 0 < m → ∫ x, (∑ i, x i ^ 2) / m ∂(μ m) ≤ Q)
    (htail : ∀ η > 0, ∃ K : ℝ, ∀ m, ∫ x, {x : Fin m → ℝ | K < (∑ i, x i ^ 2) / m}.indicator
      (fun x ↦ (∑ i, x i ^ 2) / m) x ∂(μ m) ≤ η)
    (hN : 0 < N) (hNQ : N ≤ Q) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (J : ℕ) (a : Fin J → ℝ), (∀ j, 0 ≤ a j) ∧ ∀ᶠ m : ℕ in atTop,
      ∃ (M : ℕ) (c : Fin M → Fin m → ℝ) (f : (Fin m → ℝ) → Fin J × Fin M),
        Measurable f ∧ (M : ℝ) ≤ exp (m * (1 / 2 * log (Q / N) + δ)) ∧
          (∀ i, ∑ k, c i k ^ 2 ≤ m * (Q - N)) ∧
          Integrable (fun x ↦ meanSqError x fun k ↦ a (f x).1 * c (f x).2 k) (μ m) ∧
          ∫ x, meanSqError x (fun k ↦ a (f x).1 * c (f x).2 k) ∂(μ m) ≤ N := by
  have hQ0 : 0 < Q := hN.trans_le hNQ
  -- an error `D` slightly below `N`, and the allowance `ρ`
  obtain ⟨D, ρ, hD0, hDN, hD1, hρ, hρδ, hρN, hcond⟩ :=
    exists_error_allowance hN hNQ (δ := δ / 4) (by positivity)
  have hDQ : D < Q := hDN.trans_le hNQ
  -- the bound `K` of the powers that are represented, and the allowance `η` of the covering
  obtain ⟨K₀, hK₀⟩ := htail (ρ / 8) (by positivity)
  set K := max K₀ 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  have hK0 : 0 < K := one_pos.trans_le hK1
  obtain ⟨η, hη, hη1, hη2, hη3⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ ρ / 4 ∧ K * η ≤ ρ / 8 ∧ η ≤ Q := by
    refine ⟨min (ρ / 4) (min (ρ / (8 * K)) Q), by positivity, min_le_left _ _, ?_,
      (min_le_right _ _).trans (min_le_right _ _)⟩
    calc K * min (ρ / 4) (min (ρ / (8 * K)) Q) ≤ K * (ρ / (8 * K)) := by
          gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
      _ = ρ / 8 := by field_simp
  -- the step `τ` of the amplitudes
  set θ := ρ / (8 * Q) with hθdef
  have hθ : 0 < θ := by positivity
  have hθQ : θ * Q = ρ / 8 := by rw [hθdef]; field_simp
  set τ := √(ρ / (8 * Q * (1 + θ⁻¹))) with hτdef
  have hτ : 0 < τ := sqrt_pos.2 (by positivity)
  have hτ2 : (1 + θ⁻¹) * τ ^ 2 * (2 * Q) = ρ / 4 := by
    rw [hτdef, sq_sqrt (by positivity)]; field_simp; norm_num
  set J := ⌊√(K / Q) / τ⌋₊ with hJ
  refine ⟨J + 1, fun j ↦ τ * (j : ℕ), fun j ↦ by positivity, ?_⟩
  -- the covering of the blocks brought to the power `Q`
  have hprob' : ∀ m, IsProbabilityMeasure ((μ m).map (normalizedBlock Q)) := fun m ↦
    (Measure.isProbabilityMeasure_map_iff (measurable_normalizedBlock Q m).aemeasurable).2
      inferInstance
  have hset : ∀ (m : ℕ) (ϑ : ℝ), MeasurableSet
      {x : Fin m → ℝ | m * ϑ ≤ |∑ i, x i ^ 2 - m * Q|} := fun m ϑ ↦
    measurableSet_le measurable_const (by fun_prop)
  have hpow : ∀ ϑ > 0, Tendsto (fun m : ℕ ↦ ((μ m).map (normalizedBlock Q))
      {x | m * ϑ ≤ |∑ i, x i ^ 2 - m * Q|}) atTop (𝓝 0) := fun ϑ hϑ ↦ by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
    rw [Measure.map_apply (measurable_normalizedBlock Q m) (hset m ϑ)]
    have : normalizedBlock Q ⁻¹' {x : Fin m → ℝ | m * ϑ ≤ |∑ i, x i ^ 2 - m * Q|} = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, (normalizedBlock_spec hQ0 hm x).1, sub_self,
        abs_zero, Set.mem_empty_iff_false, iff_false, not_le]
      positivity
    rw [this, measure_empty]
  have hlog : ∀ᶠ m : ℕ in atTop, log 2 ≤ m * (δ / 2) :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)).eventually_ge_atTop _
  filter_upwards [eventually_exists_covering_of_power hD0 hDQ hpow hη, hlog,
    eventually_gt_atTop 0] with m hcov hlogm hm
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  obtain ⟨M, c, hM, hc, hU⟩ := hcov
  set S : (Fin m → ℝ) → ℝ := fun x ↦ (∑ i, x i ^ 2) / m with hSdef
  have hSm : Measurable S := by simp only [hSdef]; fun_prop
  have hS0 : ∀ x, 0 ≤ S x := fun x ↦ by simp only [hSdef]; positivity
  have hSi : Integrable S (μ m) := (h₂ m).div_const _
  -- the points of the covering, and the point `0`
  set A : Fin M → Set (Fin m → ℝ) := fun j ↦ {x | ∑ i, (x i - c j i) ^ 2 ≤ m * (D + η)} with hA
  have hAm : ∀ j, MeasurableSet (A j) := fun j ↦ measurableSet_le (by fun_prop) measurable_const
  obtain ⟨f, hf, hfs⟩ := exists_measurable_encoder A hAm
  set g : Fin (M + 1) → Fin m → ℝ := Fin.snoc (α := fun _ ↦ Fin m → ℝ) c 0 with hg
  have hgr : ∀ i, ∑ k, g i k ^ 2 ≤ m * (Q - D + η) := fun i ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [hg, Fin.snoc_last]
      have : 0 ≤ Q - D + η := by linarith
      simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero]
      positivity
    · rw [hg, Fin.snoc_castSucc]
      exact hc j
  -- the amplitude, `0` for the powers above `K`
  set ℓ : (Fin m → ℝ) → ℕ := fun x ↦ if S x ≤ K then ⌊√(S x / Q) / τ⌋₊ else 0 with hℓ
  have hℓm : Measurable ℓ := by
    refine Measurable.ite (measurableSet_le hSm measurable_const) ?_ measurable_const
    exact (((hSm.div_const Q).sqrt).div_const τ).nat_floor
  have hℓJ : ∀ x, ℓ x < J + 1 := fun x ↦ by
    simp only [hℓ]
    split_ifs with h
    · refine Nat.lt_succ_of_le (Nat.floor_le_floor ?_)
      gcongr
    · exact Nat.succ_pos _
  set F : (Fin m → ℝ) → Fin (J + 1) × Fin (M + 1) := fun x ↦
    (Fin.ofNat (J + 1) (ℓ x), f (normalizedBlock Q x)) with hF
  have hFm : Measurable F :=
    ((measurable_of_countable (Fin.ofNat (J + 1))).comp hℓm).prodMk
      (hf.comp (measurable_normalizedBlock Q m))
  have hF1 : ∀ x, ((F x).1 : ℕ) = ℓ x := fun x ↦ Nat.mod_eq_of_lt (hℓJ x)
  set y : (Fin m → ℝ) → Fin m → ℝ := fun x k ↦ τ * ((F x).1 : ℕ) * g (F x).2 k with hy
  have hym : Measurable y := by
    have h1 : Measurable fun x ↦ (((F x).1 : ℕ) : ℝ) :=
      (measurable_of_countable fun p : Fin (J + 1) × Fin (M + 1) ↦ ((p.1 : ℕ) : ℝ)).comp hFm
    have h2 : Measurable fun x ↦ g (F x).2 :=
      (measurable_of_countable fun p : Fin (J + 1) × Fin (M + 1) ↦ g p.2).comp hFm
    exact Measurable.of_eval fun k ↦ (h1.const_mul τ).mul ((measurable_pi_apply k).comp h2)
  -- the blocks for which no point is found
  set U' : Set (Fin m → ℝ) := {x | ∀ j, m * (D + η) < ∑ i, (x i - c j i) ^ 2} with hU'
  have hUm' : MeasurableSet U' := by
    have : U' = ⋂ j, (A j)ᶜ := by ext x; simp [hU', hA]
    rw [this]
    exact MeasurableSet.iInter fun j ↦ (hAm j).compl
  set U : Set (Fin m → ℝ) := normalizedBlock Q ⁻¹' U' with hUdef
  have hUm : MeasurableSet U := measurable_normalizedBlock Q m hUm'
  have hUr : (μ m).real U ≤ η := by
    refine ENNReal.toReal_le_of_le_ofReal hη.le ?_
    rw [hUdef, ← Measure.map_apply (measurable_normalizedBlock Q m) hUm']
    exact hU
  set V : Set (Fin m → ℝ) := {x | K < S x} with hV
  have hVm : MeasurableSet V := measurableSet_lt measurable_const hSm
  have h0 : ∀ x, 0 ≤ meanSqError x (y x) := fun x ↦ by unfold meanSqError; positivity
  -- the error of each block
  have hE : ∀ x, y x = 0 → meanSqError x (y x) = S x := fun x h ↦ by
    rw [h]; simp [meanSqError, hSdef]
  have hle : ∀ x, meanSqError x (y x) ≤ (1 + θ) * (D + η) / Q * S x + ρ / 4 +
      U.indicator (fun _ ↦ K) x + V.indicator S x := fun x ↦ by
    have hUn : 0 ≤ U.indicator (fun _ ↦ K) x := Set.indicator_nonneg (fun _ _ ↦ hK0.le) x
    have hVn : 0 ≤ V.indicator S x := Set.indicator_nonneg (fun z _ ↦ hS0 z) x
    have h1 : 0 ≤ (1 + θ) * (D + η) / Q * S x := mul_nonneg (by positivity) (hS0 x)
    by_cases hxV : x ∈ V
    · have h2 : ℓ x = 0 := by simp only [hℓ, not_le.2 (show K < S x from hxV), ite_false]
      have h3 : y x = 0 := by funext k; simp [hy, hF1, h2]
      rw [hE x h3, Set.indicator_of_mem hxV]
      linarith
    have hxK : S x ≤ K := not_lt.1 hxV
    rcases hfs (normalizedBlock Q x) with ⟨j, hj, hxj⟩ | ⟨hj, hx⟩
    · obtain ⟨-, hb⟩ := normalizedBlock_spec hQ0 hm x
      set b := √(S x / Q) with hbdef
      have hb0 : 0 ≤ b := sqrt_nonneg _
      have hb2 : b ^ 2 = S x / Q := sq_sqrt (div_nonneg (hS0 x) hQ0.le)
      have hℓx : ℓ x = ⌊b / τ⌋₊ := by simp only [hℓ, hxK, ite_true, hbdef]
      have hab : |b - τ * (ℓ x : ℝ)| ≤ τ := by
        have h2 := Nat.floor_le (div_nonneg hb0 hτ.le)
        have h3 := Nat.lt_floor_add_one (b / τ)
        rw [← hℓx] at h2 h3
        rw [le_div_iff₀ hτ] at h2
        rw [div_lt_iff₀ hτ] at h3
        rw [abs_le]
        constructor <;> linarith
      have h4 := sum_sq_mul_sub_mul_le (θ := θ) hθ hab
        (show ∑ i, (normalizedBlock Q x i - c j i) ^ 2 ≤ m * (D + η) from hxj) (hc j)
      have h5 : meanSqError x (y x) ≤
          (1 + θ) * b ^ 2 * (D + η) + (1 + θ⁻¹) * τ ^ 2 * (Q - D + η) := by
        rw [meanSqError, div_le_iff₀' hm']
        refine le_of_eq_of_le (Finset.sum_congr rfl fun k _ ↦ ?_) h4
        have h6 : (F x).2 = j.castSucc := hj
        have h7 : y x k = τ * (ℓ x : ℝ) * c j k := by
          simp only [hy, hF1, h6, hg, Fin.snoc_castSucc]
        rw [h7]
        nth_rw 1 [hb k]
      have h8 : (1 + θ⁻¹) * τ ^ 2 * (Q - D + η) ≤ (1 + θ⁻¹) * τ ^ 2 * (2 * Q) := by
        have : Q - D + η ≤ 2 * Q := by linarith
        gcongr
      have h9 : (1 + θ) * b ^ 2 * (D + η) = (1 + θ) * (D + η) / Q * S x := by rw [hb2]; ring
      rw [h9] at h5
      linarith
    · have h2 : x ∈ U := fun j ↦ not_le.1 (hx j)
      have h3 : y x = 0 := by
        have h6 : (F x).2 = Fin.last M := hj
        funext k; simp [hy, h6, hg]
      rw [hE x h3, Set.indicator_of_mem h2]
      linarith
  have hUi : Integrable (U.indicator fun _ ↦ K) (μ m) := (integrable_const K).indicator hUm
  have hVi : Integrable (V.indicator S) (μ m) := hSi.indicator hVm
  have hi1 : Integrable (fun x ↦ (1 + θ) * (D + η) / Q * S x + ρ / 4) (μ m) :=
    (hSi.const_mul _).add (integrable_const _)
  have hi2 : Integrable (fun x ↦ (1 + θ) * (D + η) / Q * S x + ρ / 4 +
      U.indicator (fun _ ↦ K) x) (μ m) := hi1.add hUi
  have hint : Integrable (fun x ↦ (1 + θ) * (D + η) / Q * S x + ρ / 4 +
      U.indicator (fun _ ↦ K) x + V.indicator S x) (μ m) := hi2.add hVi
  have hmeas : Measurable fun x ↦ meanSqError x (y x) := by unfold meanSqError; fun_prop
  have hi : Integrable (fun x ↦ meanSqError x (y x)) (μ m) :=
    hint.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (h0 x)]; exact hle x)
  -- the mean square error
  have he : ∫ x, meanSqError x (y x) ∂(μ m) ≤ D + ρ := by
    refine (integral_mono hi hint hle).trans ?_
    rw [integral_add hi2 hVi, integral_add hi1 hUi,
      integral_add (hSi.const_mul _) (integrable_const _), integral_const_mul,
      integral_indicator_const _ hUm, integral_const, probReal_univ, one_smul, smul_eq_mul]
    have h1 : (1 + θ) * (D + η) / Q * ∫ x, S x ∂(μ m) ≤ (1 + θ) * (D + η) := by
      calc (1 + θ) * (D + η) / Q * ∫ x, S x ∂(μ m) ≤ (1 + θ) * (D + η) / Q * Q := by
            gcongr; exact hQ m hm
        _ = _ := by field_simp
    have h2 : (1 + θ) * (D + η) ≤ D + ρ / 2 := by
      have h3 : θ * (D + η) ≤ θ * (2 * Q) := by gcongr; linarith
      linarith
    have h3 : (μ m).real U * K ≤ ρ / 8 := by
      calc (μ m).real U * K ≤ η * K := by gcongr
        _ ≤ ρ / 8 := by linarith
    have h4 : ∫ x, V.indicator S x ∂(μ m) ≤ ρ / 8 := by
      have hsub : V ⊆ {x | K₀ < S x} := by
        intro z hz
        exact (le_max_left K₀ 1).trans_lt hz
      exact (integral_mono hVi (hSi.indicator (measurableSet_lt measurable_const hSm)) fun x ↦
        Set.indicator_le_indicator_of_subset hsub hS0 x).trans (hK₀ m)
    linarith
  -- the points in the ball of squared radius `m (Q - N)`
  obtain ⟨s, -, hsc, hsy⟩ := exists_scaling_meanSqError_le (ν := μ m) (D := D + ρ)
    (r := Q - D + ρ) hNQ (hρN.trans hNQ) (by linarith) (by linarith) hcond hSi (hQ m hm)
  obtain ⟨h1, h2⟩ := hsy y hym hi he
  have h3 : ∀ x k, s * y x k = τ * ((F x).1 : ℕ) * (s * g (F x).2 k) := fun x k ↦ by
    simp only [hy]; ring
  simp only [h3] at h1 h2
  refine ⟨M + 1, fun i k ↦ s * g i k, F, hFm, ?_, fun i ↦ hsc _ ((hgr i).trans ?_), h1, h2⟩
  · -- the number of points
    have h4 : (1 : ℝ) ≤ exp (m * (1 / 2 * log (Q / D) + η)) := one_le_exp (by
      have := log_nonneg ((one_le_div hD0).2 hDQ.le)
      positivity)
    calc ((M + 1 : ℕ) : ℝ) ≤ 2 * exp (m * (1 / 2 * log (Q / D) + η)) := by push_cast; linarith
      _ = exp (log 2 + m * (1 / 2 * log (Q / D) + η)) := by rw [exp_add, exp_log two_pos]
      _ ≤ exp (m * (δ / 2) + m * (1 / 2 * log (Q / N) + δ / 4 + δ / 4)) := by
          gcongr
          linarith
      _ = exp (m * (1 / 2 * log (Q / N) + δ)) := by congr 1; ring
  · exact mul_le_mul_of_nonneg_left (by linarith) hm'.le

/-- The rate of a code with `J` amplitudes and `M` points is at most `log J + log M`. -/
theorem rateAtFidelity_integral_amplitudeCode_le {m : ℕ} {ν : Measure (Fin m → ℝ)}
    [IsProbabilityMeasure ν] {J M : ℕ} (a : Fin J → ℝ) (c : Fin M → Fin m → ℝ)
    {f : (Fin m → ℝ) → Fin J × Fin M} (hf : Measurable f)
    (hi : Integrable (fun x ↦ meanSqError x fun k ↦ a (f x).1 * c (f x).2 k) ν) :
    rateAtFidelity ν meanSqError (∫ x, meanSqError x (fun k ↦ a (f x).1 * c (f x).2 k) ∂ν) ≤
      ENNReal.ofReal (log J + log M) := by
  have hρ : Measurable (Function.uncurry (meanSqError (n := m))) := by
    unfold meanSqError Function.uncurry
    fun_prop
  have h := rateAtFidelity_integral_sourceCode_le ν hρ (f := fun x ↦ finProdFinEquiv (f x))
    ((measurable_of_countable _).comp hf)
    (fun j k ↦ a (finProdFinEquiv.symm j).1 * c (finProdFinEquiv.symm j).2 k)
    (by simpa only [Equiv.symm_apply_apply] using hi)
  simp only [Equiv.symm_apply_apply] at h
  rwa [Nat.cast_mul, log_mul (Nat.cast_ne_zero.2 (Fin.pos (f 0).1).ne')
    (Nat.cast_ne_zero.2 (Fin.pos (f 0).2).ne')] at h

/-- **The rate by points at random in a sphere.** Let the blocks of `m` samples of a source have a
mean power at most `Q` per sample and uniformly integrable powers, and let `0 < N ≤ Q`. For every
`ε > 0` and every large `m`, the rate of the blocks of `m` samples for the mean square error `N` is
at most `m (½ log (Q / N) + ε)`: a code is a system of rate at most the logarithm of the number of
its messages, which are the pairs of a point and an amplitude, and a smaller error does not cost a
smaller rate. -/
theorem eventually_rateAtFidelity_meanSqError_le_of_blockPower_tail
    (h₂ : ∀ m, Integrable (fun x : Fin m → ℝ ↦ ∑ i, x i ^ 2) (μ m))
    (hQ : ∀ m, 0 < m → ∫ x, (∑ i, x i ^ 2) / m ∂(μ m) ≤ Q)
    (htail : ∀ η > 0, ∃ K : ℝ, ∀ m, ∫ x, {x : Fin m → ℝ | K < (∑ i, x i ^ 2) / m}.indicator
      (fun x ↦ (∑ i, x i ^ 2) / m) x ∂(μ m) ≤ η)
    (hN : 0 < N) (hNQ : N ≤ Q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, rateAtFidelity (μ m) meanSqError N ≤
      ENNReal.ofReal (m * (1 / 2 * log (Q / N) + ε)) := by
  obtain ⟨J, a, -, h⟩ := eventually_exists_amplitudeCode h₂ hQ htail hN hNQ (half_pos hε)
  have hlog : ∀ᶠ m : ℕ in atTop, log J ≤ m * (ε / 2) :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)).eventually_ge_atTop _
  filter_upwards [h, hlog, eventually_gt_atTop 0] with m ⟨M, c, f, hf, hM, _, hi, hv⟩ hlogm hm
  exact (rateAtFidelity_meanSqError_anti hm (μ m) hv).trans <|
    (rateAtFidelity_integral_amplitudeCode_le a c hf hi).trans <|
      ENNReal.ofReal_le_ofReal (by
        have h1 : log M ≤ m * (1 / 2 * log (Q / N) + ε / 2) := by
          rw [← log_exp (m * (1 / 2 * log (Q / N) + ε / 2))]
          exact log_le_log (Nat.cast_pos.2 (Fin.pos (f 0).2)) hM
        linarith)

end InformationTheory
