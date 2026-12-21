module

public import InformationTheory.Ensembles.BlockMixture
public import InformationTheory.Ensembles.Density
public import InformationTheory.Ensembles.ErgodicTheorem
public import InformationTheory.Ensembles.MeanErgodic
public import Mathlib.Analysis.PSeries

/-! # Equipartition along the orbits of a measure-preserving map, by mixtures of blocks

Let `T` preserve the probability measure `μ` and let `x` be a real random variable; the samples are
`x (T^k ω)`, `k = 0, 1, …`. Suppose that the block of `n` samples has a density `p n` of finite
entropy, and that `H(p n) / n → H`. Then `-log p n / n`, evaluated at the block, converges in `L¹`
to a function that `T` leaves invariant (`exists_tendsto_integral_abs_infoRate_of_blockMixture`),
and almost surely to `H` when `T` is ergodic (`ae_tendsto_infoRate_of_ergodic`).

The proof works on the densities themselves, without a division of the line into cells. It compares
`p n` with the mixture of products of block densities (`blockMixture`), which has integral at most
`1`: by Markov's inequality, `-log p n` is almost at most `-log` of the mixture. The convergence in
`L¹` by a division into cells is `IsOrbitDensity.exists_tendsto_integral_abs_infoRate`, in
`InformationTheory.Ensembles.EquipartitionCells`.

* Upper bound. For a fixed length `N`, cutting into blocks of length `N` in the `N` possible phases
  and averaging over the phases bounds `-log` of the mixture by the average of `-log p N / N` along
  the orbit, to which the ergodic theorem applies.
* Lower bound in the ergodic case. If `-log p n / n < c` for infinitely many `n`, the orbit is
  covered, up to a small proportion, by blocks on which `-log p l < c l`; this is the covering
  argument of the subadditive ergodic theorem (Steele 1989). It gives `H(p n) / n ≤ c + ε`.
* Convergence in `L¹`. The bound from above, together with the equality of the means, bounds the
  distance from `-log p n / n` to an invariant function; no ergodicity is needed.

## Main definitions

* `InformationTheory.orbitBlock`, `InformationTheory.IsOrbitDensity`, `InformationTheory.infoRate`

## Main statements

* `InformationTheory.exists_tendsto_integral_abs_of_invariant`: a sequence that comes near to
  invariant functions in `L¹` has an invariant limit.
* `InformationTheory.IsOrbitDensity.exists_tendsto_integral_abs_infoRate_of_blockMixture`
* `InformationTheory.IsOrbitDensity.ae_tendsto_infoRate_of_ergodic`
-/

@[expose] public section

open MeasureTheory Real Filter Topology

namespace InformationTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω} {x : Ω → ℝ}
  {p : (n : ℕ) → (Fin n → ℝ) → ℝ} {H : ℝ}

/-- The values `x (T^k ω)`, `k < n`, of a random variable along an orbit. -/
def orbitBlock {E : Type*} (T : Ω → Ω) (x : Ω → E) (n : ℕ) (ω : Ω) : Fin n → E :=
  fun i ↦ x (T^[i] ω)

section Limit

/-- The triangle inequality in `L¹`. -/
theorem integral_abs_sub_le_add {a b c : Ω → ℝ} (ha : Integrable a μ) (hb : Integrable b μ)
    (hc : Integrable c μ) :
    ∫ ω, |a ω - c ω| ∂μ ≤ ∫ ω, |a ω - b ω| ∂μ + ∫ ω, |b ω - c ω| ∂μ := by
  have h1 : Integrable (fun ω ↦ |a ω - b ω|) μ := (ha.sub hb).abs
  have h2 : Integrable (fun ω ↦ |b ω - c ω|) μ := (hb.sub hc).abs
  rw [← integral_add h1 h2]
  exact integral_mono (ha.sub hc).abs (h1.add h2) fun ω ↦ abs_sub_le _ _ _

/-- Convergence in `L¹` gives the convergence of the integrals. -/
theorem tendsto_integral_of_tendsto_integral_abs_sub {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ n, Integrable (f n) μ) (hg : Integrable g μ)
    (h : Tendsto (fun n ↦ ∫ ω, |f n ω - g ω| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, f n ω ∂μ) atTop (𝓝 (∫ ω, g ω ∂μ)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h)
  rw [← integral_sub (hf n) hg]
  exact norm_integral_le_integral_norm _

/-- Convergence in `L¹` gives convergence in probability, by Markov's inequality. -/
theorem tendsto_measure_abs_sub_of_tendsto_integral_abs_sub [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ}
    {g : Ω → ℝ} (hf : ∀ n, Integrable (f n) μ) (hg : Integrable g μ)
    (h : Tendsto (fun n ↦ ∫ ω, |f n ω - g ω| ∂μ) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ μ {ω | ε ≤ |f n ω - g ω|}) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n ↦ ENNReal.ofReal (ε⁻¹ * ∫ ω, |f n ω - g ω| ∂μ)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (h.const_mul ε⁻¹)
    rwa [mul_zero, ENNReal.ofReal_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    fun n ↦ ?_
  have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ abs_nonneg _)
    ((hf n).sub hg).abs ε
  simp only
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [inv_mul_eq_div, le_div_iff₀ hε, mul_comm]
  exact h1

/-- If integrable functions `f n` come, for large `n`, as near as one likes in `L¹` to integrable
functions that `T` leaves invariant, then they converge in `L¹` to an integrable function that `T`
leaves invariant, up to a null set. -/
theorem exists_tendsto_integral_abs_of_invariant (hT : MeasurePreserving T μ μ) {f : ℕ → Ω → ℝ}
    (hf : ∀ n, Integrable (f n) μ)
    (hclose : ∀ ε > 0, ∃ G : Ω → ℝ, Integrable G μ ∧ (fun ω ↦ G (T ω)) =ᵐ[μ] G ∧
      ∀ᶠ n in atTop, ∫ ω, |f n ω - G ω| ∂μ < ε) :
    ∃ g : Ω → ℝ, Integrable g μ ∧ (fun ω ↦ g (T ω)) =ᵐ[μ] g ∧
      Tendsto (fun n ↦ ∫ ω, |f n ω - g ω| ∂μ) atTop (𝓝 0) := by
  have hsymm : ∀ a b : Ω → ℝ, ∫ ω, |a ω - b ω| ∂μ = ∫ ω, |b ω - a ω| ∂μ := fun a b ↦ by
    simp only [abs_sub_comm]
  obtain ⟨g, hg, hlim⟩ := exists_tendsto_integral_abs_sub hf fun ε hε ↦ by
    obtain ⟨G, hG, -, hGn⟩ := hclose (ε / 2) (by positivity)
    obtain ⟨M, hM⟩ := eventually_atTop.1 hGn
    refine ⟨M, fun m hm n hn ↦ ?_⟩
    have h1 := integral_abs_sub_le_add (hf m) hG (hf n)
    have h2 := hM m hm
    have h3 := hM n hn
    rw [hsymm] at h3
    linarith
  refine ⟨g, hg, ?_, hlim⟩
  have hgT : Integrable (fun ω ↦ g (T ω)) μ := hT.integrable_comp_of_integrable hg
  have h0 : ∫ ω, |g (T ω) - g ω| ∂μ ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨G, hG, hGT, hGn⟩ := hclose (ε / 4) (by positivity)
    obtain ⟨n, h1, h2⟩ :=
      (hGn.and (hlim.eventually (gt_mem_nhds (by positivity : 0 < ε / 4)))).exists
    have hGg := integral_abs_sub_le_add hG (hf n) hg
    rw [hsymm G (f n)] at hGg
    have hGT' : Integrable (fun ω ↦ G (T ω)) μ := hT.integrable_comp_of_integrable hG
    have h3 := integral_abs_sub_le_add hgT hGT' hg
    have h4 : ∫ ω, |g (T ω) - G (T ω)| ∂μ = ∫ ω, |g ω - G ω| ∂μ :=
      integral_comp_of_preserving hT (f := fun ω ↦ |g ω - G ω|)
        (hg.sub hG).abs.aestronglyMeasurable
    have h5 : ∫ ω, |G (T ω) - g ω| ∂μ = ∫ ω, |G ω - g ω| ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hGT] with ω hω
      rw [hω]
    rw [h4, h5, hsymm g G] at h3
    linarith
  have h1 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) (hgT.sub hg).abs).1
    (le_antisymm h0 (integral_nonneg fun _ ↦ abs_nonneg _))
  filter_upwards [h1] with ω hω
  exact sub_eq_zero.1 (abs_eq_zero.1 hω)

end Limit

/-- The samples `x (T^k ω)` along the orbits of a measure-preserving map have measurable block
densities `p n` of finite entropy. -/
structure IsOrbitDensity (T : Ω → Ω) (x : Ω → ℝ) (p : (n : ℕ) → (Fin n → ℝ) → ℝ)
    (μ : Measure Ω) : Prop where
  preserving : MeasurePreserving T μ μ
  measurable_sample : Measurable x
  measurable : ∀ n, Measurable (p n)
  isDensityOf : ∀ n, IsDensityOf (p n) (orbitBlock T x n) μ volume
  integrable : ∀ n, Integrable fun y ↦ negMulLog (p n y)

/-- `-log p n / n` at the block of `n` samples. -/
noncomputable def infoRate (T : Ω → Ω) (x : Ω → ℝ) (p : (n : ℕ) → (Fin n → ℝ) → ℝ) (n : ℕ)
    (ω : Ω) : ℝ :=
  -log (p n (orbitBlock T x n ω)) / n

namespace IsOrbitDensity

theorem measurable_orbitBlock (h : IsOrbitDensity T x p μ) (n : ℕ) :
    Measurable (orbitBlock T x n) :=
  Measurable.of_eval fun i ↦ h.measurable_sample.comp (h.preserving.measurable.iterate i)

theorem nonneg (h : IsOrbitDensity T x p μ) (n : ℕ) (y : Fin n → ℝ) : 0 ≤ p n y :=
  (h.isDensityOf n).nonneg y

omit [MeasurableSpace Ω] in
theorem orbitBlock_iterate {E : Type*} {x : Ω → E} (n j : ℕ) (ω : Ω) :
    orbitBlock T x n (T^[j] ω) = fun i : Fin n ↦ x (T^[j + i] ω) := by
  ext i
  rw [orbitBlock, ← Function.iterate_add_apply, add_comm]

/-- Almost surely the densities are positive at all blocks of the orbit. -/
theorem ae_pos (h : IsOrbitDensity T x p μ) :
    ∀ᵐ ω ∂μ, ∀ n j, 0 < p n fun i : Fin n ↦ x (T^[j + i] ω) := by
  refine ae_all_iff.2 fun n ↦ ae_all_iff.2 fun j ↦ ?_
  have h1 := (h.preserving.iterate j).quasiMeasurePreserving.ae
    ((h.isDensityOf n).ae_pos (h.measurable_orbitBlock n))
  filter_upwards [h1] with ω hω
  rwa [orbitBlock_iterate] at hω

theorem integrable_cost (h : IsOrbitDensity T x p μ) (n : ℕ) :
    Integrable (fun ω ↦ -log (p n (orbitBlock T x n ω))) μ :=
  (h.isDensityOf n).integrable_neg_log (h.measurable_orbitBlock n) (h.integrable n)

theorem integrable_infoRate (h : IsOrbitDensity T x p μ) (n : ℕ) :
    Integrable (infoRate T x p n) μ :=
  (h.integrable_cost n).div_const _

theorem integral_infoRate (h : IsOrbitDensity T x p μ) (n : ℕ) :
    ∫ ω, infoRate T x p n ω ∂μ = diffEntropy (p n) / n := by
  rw [(h.isDensityOf n).diffEntropy_eq (h.measurable_orbitBlock n), ← integral_div]
  rfl

theorem lintegral_le_one [IsProbabilityMeasure μ] (h : IsOrbitDensity T x p μ) (n : ℕ) :
    ∫⁻ y, ENNReal.ofReal (p n y) ≤ 1 := by
  have h1 := (h.isDensityOf n).isProbDensity (h.measurable_orbitBlock n)
  rw [← ofReal_integral_eq_lintegral_ofReal h1.2.1 (ae_of_all _ h1.1), h1.2.2, ENNReal.ofReal_one]

/-- The ratio of the mixture of block densities to the density of the block. -/
noncomputable def mixtureRatio (T : Ω → Ω) (x : Ω → ℝ) (p : (n : ℕ) → (Fin n → ℝ) → ℝ) (n : ℕ)
    (ω : Ω) : ℝ :=
  blockMixture p n (fun k ↦ x (T^[k] ω)) / p n (orbitBlock T x n ω)

omit [MeasurableSpace Ω] in
theorem blockMixture_extendZero (n : ℕ) (ω : Ω) :
    blockMixture p n (extendZero (orbitBlock T x n ω)) = blockMixture p n fun k ↦ x (T^[k] ω) :=
  blockMixture_congr n fun k hk ↦ by simp [extendZero, hk, orbitBlock]

theorem measurable_mixture (h : IsOrbitDensity T x p μ) (n : ℕ) :
    Measurable fun y : Fin n → ℝ ↦ blockMixture p n (extendZero y) :=
  (measurable_blockMixture h.measurable n).comp measurable_extendZero

theorem mixtureRatio_nonneg (h : IsOrbitDensity T x p μ) (n : ℕ) (ω : Ω) :
    0 ≤ mixtureRatio T x p n ω :=
  div_nonneg (blockMixture_nonneg h.nonneg _ _) (h.nonneg _ _)

theorem integrable_mixtureRatio [IsProbabilityMeasure μ] (h : IsOrbitDensity T x p μ) (n : ℕ) :
    Integrable (mixtureRatio T x p n) μ ∧ ∫ ω, mixtureRatio T x p n ω ∂μ ≤ 1 := by
  have h1 := (h.isDensityOf n).integrable_div (h.measurable_orbitBlock n)
    (h.measurable_mixture n).aemeasurable (fun y ↦ blockMixture_nonneg h.nonneg _ _)
    (lintegral_blockMixture_le_one h.measurable h.nonneg h.lintegral_le_one n)
  simp only [blockMixture_extendZero] at h1
  exact h1

/-- `-log p n ≤ -log` of the mixture plus the ratio. -/
theorem ae_cost_le (h : IsOrbitDensity T x p μ) : ∀ᵐ ω ∂μ, ∀ n,
    -log (p n (orbitBlock T x n ω)) ≤
      -log (blockMixture p n fun k ↦ x (T^[k] ω)) + mixtureRatio T x p n ω := by
  refine ae_all_iff.2 fun n ↦ ?_
  have h1 := (h.isDensityOf n).ae_neg_log_le (h.measurable_orbitBlock n)
    (g := fun y ↦ blockMixture p n (extendZero y)) (by
      filter_upwards [h.ae_pos] with ω hω
      rw [blockMixture_extendZero]
      have := blockMixture_pos h.nonneg n (x := fun k ↦ x (T^[k] ω)) (hω 1) 0
      simpa using this)
  filter_upwards [h1] with ω hω
  rw [blockMixture_extendZero] at hω
  exact hω

/-- The cost of a block of length `1`, made nonnegative. -/
noncomputable def unitCost (T : Ω → Ω) (x : Ω → ℝ) (p : (n : ℕ) → (Fin n → ℝ) → ℝ) (ω : Ω) : ℝ :=
  log 2 + |-log (p 1 (orbitBlock T x 1 ω))|

omit [MeasurableSpace Ω] in
theorem unitCost_nonneg (ω : Ω) : 0 ≤ unitCost T x p ω :=
  add_nonneg (log_nonneg one_le_two) (abs_nonneg _)

theorem integrable_unitCost [IsFiniteMeasure μ] (h : IsOrbitDensity T x p μ) :
    Integrable (unitCost T x p) μ :=
  (integrable_const _).add (h.integrable_cost 1).abs

omit [MeasurableSpace Ω] in
theorem le_unitCost (j : ℕ) (ω : Ω) :
    log 2 + -log (p 1 fun i : Fin 1 ↦ x (T^[j + i] ω)) ≤ unitCost T x p (T^[j] ω) := by
  rw [unitCost, orbitBlock_iterate]
  gcongr
  exact le_abs_self _

/-- The cost of a block of length `N`: `log (N (N + 1)) - log p N`. -/
noncomputable def blockCost (T : Ω → Ω) (x : Ω → ℝ) (p : (n : ℕ) → (Fin n → ℝ) → ℝ) (N : ℕ)
    (ω : Ω) : ℝ :=
  log (N * (N + 1)) + -log (p N (orbitBlock T x N ω))

theorem integrable_blockCost [IsFiniteMeasure μ] (h : IsOrbitDensity T x p μ) (N : ℕ) :
    Integrable (blockCost T x p N) μ :=
  (integrable_const _).add (h.integrable_cost N)

theorem integral_blockCost [IsProbabilityMeasure μ] (h : IsOrbitDensity T x p μ) (N : ℕ) :
    ∫ ω, blockCost T x p N ω ∂μ = log (N * (N + 1)) + diffEntropy (p N) := by
  unfold blockCost
  rw [integral_add (integrable_const _) (h.integrable_cost N),
    (h.isDensityOf N).diffEntropy_eq (h.measurable_orbitBlock N)]
  simp

private theorem sum_range_mul (f : ℕ → ℝ) (N k : ℕ) :
    ∑ r ∈ Finset.range N, ∑ i ∈ Finset.range k, f (r + i * N) =
      ∑ j ∈ Finset.range (k * N), f j := by
  rw [Finset.sum_comm]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, add_mul, one_mul, Finset.sum_range_add]
    congr 1
    exact Finset.sum_congr rfl fun r _ ↦ by rw [add_comm]

/-- The bound of `-log` of the mixture by blocks of length `N`, averaged over the `N` phases. -/
noncomputable def phaseBound (T : Ω → Ω) (x : Ω → ℝ) (p : (n : ℕ) → (Fin n → ℝ) → ℝ) (N n : ℕ)
    (ω : Ω) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j ∈ Finset.range ((n / N - 1) * N), blockCost T x p N (T^[j] ω) +
    ((∑ j ∈ Finset.range N, unitCost T x p (T^[j] ω)) +
      ∑ j ∈ Finset.range (2 * N), unitCost T x p (T^[n - 2 * N + j] ω))

theorem neg_log_mixture_le_phaseBound (h : IsOrbitDensity T x p μ) {N : ℕ} (hN : 0 < N) :
    ∀ᵐ ω ∂μ, ∀ n, 2 * N ≤ n →
      -log (blockMixture p n fun k ↦ x (T^[k] ω)) ≤ phaseBound T x p N n ω := by
  filter_upwards [h.ae_pos] with ω hω n hn
  set k := n / N - 1 with hk
  have hk1 : k * N + N ≤ n := by
    have h1 := Nat.div_mul_le_self n N
    have h2 : 1 ≤ n / N := (Nat.one_le_div_iff hN).2 (by omega)
    have h3 : (k + 1) * N = n / N * N := by rw [hk, Nat.sub_add_cancel h2]
    nlinarith
  have hk2 : n < k * N + 2 * N := by
    have h1 := Nat.lt_div_mul_add (a := n) hN
    have h2 : 1 ≤ n / N := (Nat.one_le_div_iff hN).2 (by omega)
    have h3 : (k + 1) * N = n / N * N := by rw [hk, Nat.sub_add_cancel h2]
    nlinarith
  have hphase : ∀ r ∈ Finset.range N, -log (blockMixture p n fun k ↦ x (T^[k] ω)) ≤
      (∑ i ∈ Finset.range k, blockCost T x p N (T^[r + i * N] ω)) +
        ((∑ j ∈ Finset.range N, unitCost T x p (T^[j] ω)) +
          ∑ j ∈ Finset.range (2 * N), unitCost T x p (T^[n - 2 * N + j] ω)) := by
    intro r hr
    have hrN := Finset.mem_range.1 hr
    set e := n - (r + k * N) with he
    have hne : n = r + (k * N + e) := by omega
    have h1 := neg_log_blockMixture_le_periodic h.nonneg (x := fun k ↦ x (T^[k] ω)) hN (hω 1) (hω N)
      r k e
    rw [← hne] at h1
    refine h1.trans ?_
    have a1 : ∑ i ∈ Finset.range r, (log 2 + -log (p 1 fun a : Fin 1 ↦ x (T^[i + a] ω))) ≤
        ∑ j ∈ Finset.range N, unitCost T x p (T^[j] ω) :=
      (Finset.sum_le_sum fun i _ ↦ le_unitCost i ω).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hrN.le)
          fun _ _ _ ↦ unitCost_nonneg _)
    have a2 : ∑ i ∈ Finset.range k,
        (log (N * (N + 1)) + -log (p N fun a : Fin N ↦ x (T^[r + i * N + a] ω))) =
        ∑ i ∈ Finset.range k, blockCost T x p N (T^[r + i * N] ω) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [blockCost, orbitBlock_iterate]
    have a3 : ∑ i ∈ Finset.range e,
        (log 2 + -log (p 1 fun a : Fin 1 ↦ x (T^[r + k * N + i + a] ω))) ≤
        ∑ j ∈ Finset.range (2 * N), unitCost T x p (T^[n - 2 * N + j] ω) := by
      refine (Finset.sum_le_sum fun i _ ↦ le_unitCost (r + k * N + i) ω).trans ?_
      have e1 : ∑ i ∈ Finset.range e, unitCost T x p (T^[r + k * N + i] ω) =
          ∑ j ∈ Finset.Ico (r + k * N) n, unitCost T x p (T^[j] ω) := by
        rw [Finset.sum_Ico_eq_sum_range]
      have e2 : ∑ j ∈ Finset.range (2 * N), unitCost T x p (T^[n - 2 * N + j] ω) =
          ∑ j ∈ Finset.Ico (n - 2 * N) n, unitCost T x p (T^[j] ω) := by
        rw [Finset.sum_Ico_eq_sum_range, Nat.sub_sub_self hn]
      rw [e1, e2]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (by omega))
        fun _ _ _ ↦ unitCost_nonneg _
    rw [a2]
    linarith
  have hsum := Finset.sum_le_sum hphase
  rw [Finset.sum_add_distrib, sum_range_mul fun j ↦ blockCost T x p N (T^[j] ω)] at hsum
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [phaseBound]
  refine le_of_mul_le_mul_left (hsum.trans_eq ?_) hN'
  conv_rhs => rw [mul_add, mul_inv_cancel_left₀ hN'.ne']

theorem tendsto_phase_length {N : ℕ} (hN : 0 < N) :
    Tendsto (fun n : ℕ ↦ (n / N - 1) * N) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (((n / N - 1) * N : ℕ) : ℝ) / n) atTop (𝓝 1) := by
  have h1 : ∀ n : ℕ, n ≤ (n / N - 1) * N + 2 * N := by
    intro n
    have h1 := Nat.lt_div_mul_add (a := n) hN
    rcases Nat.eq_zero_or_pos (n / N) with h0 | h0
    · rw [h0] at h1; omega
    · have h3 : (n / N - 1 + 1) * N = n / N * N := by rw [Nat.sub_add_cancel h0]
      nlinarith
  have h2 : ∀ n : ℕ, (n / N - 1) * N ≤ n := fun n ↦
    (Nat.mul_le_mul_right N (Nat.sub_le _ _)).trans (Nat.div_mul_le_self n N)
  refine ⟨tendsto_atTop_mono (f := fun n ↦ n - 2 * N) (fun n ↦ by have := h1 n; omega)
    (tendsto_sub_atTop_nat _), ?_⟩
  have h3 : Tendsto (fun n : ℕ ↦ 1 - (2 * N : ℝ) / n) atTop (𝓝 1) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (2 * N : ℝ)).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h3 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have := h1 n
    have : (n : ℝ) ≤ ((n / N - 1) * N : ℕ) + 2 * N := by exact_mod_cast this
    rw [le_div_iff₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne']
    linarith
  · refine Eventually.of_forall fun n ↦ div_le_one_of_le₀ ?_ (Nat.cast_nonneg n)
    exact_mod_cast h2 n

/-- The upper bound in `L¹`: for each `N` there is an invariant function, of integral
`(log (N (N + 1)) + H(p N)) / N`, above which `-log p n / n` rises by a quantity that tends to `0`
in `L¹`. -/
theorem exists_upper [IsProbabilityMeasure μ] (h : IsOrbitDensity T x p μ) {N : ℕ} (hN : 0 < N) :
    ∃ G : Ω → ℝ, Integrable G μ ∧ (fun ω ↦ G (T ω)) =ᵐ[μ] G ∧
      ∫ ω, G ω ∂μ = (log (N * (N + 1)) + diffEntropy (p N)) / N ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∫ ω, max (infoRate T x p n ω - G ω) 0 ∂μ ≤ ε := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨g, hg, hgT, hlim⟩ := exists_tendsto_orbitAverage h.preserving (h.integrable_blockCost N)
  have hA := integrable_orbitAverage h.preserving (h.integrable_blockCost N)
  have hu := h.integrable_unitCost
  have hgint : ∫ ω, g ω ∂μ = log (N * (N + 1)) + diffEntropy (p N) := by
    rw [← h.integral_blockCost N]
    refine (tendsto_nhds_unique (f := fun n ↦ ∫ ω, orbitAverage T (blockCost T x p N) n ω ∂μ)
      (l := atTop) ?_ ?_).symm
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact (integral_orbitAverage h.preserving (h.integrable_blockCost N) hn).symm
    · refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ ?_) hlim)
      rw [← integral_sub (hA n) hg]
      exact norm_integral_le_integral_norm _
  refine ⟨fun ω ↦ g ω / N, hg.div_const _, ?_, by rw [integral_div, hgint], ?_⟩
  · filter_upwards [hgT] with ω hω
    rw [hω]
  obtain ⟨hK1, hK2⟩ := tendsto_phase_length hN
  set K : ℕ → ℕ := fun n ↦ (n / N - 1) * N with hK
  set U := ∫ ω, unitCost T x p ω ∂μ with hU
  -- the bound of the integral
  have hbound : ∀ n, 2 * N ≤ n → ∫ ω, max (infoRate T x p n ω - g ω / N) 0 ∂μ ≤
      (K n : ℝ) / n * (N : ℝ)⁻¹ * ∫ ω, |orbitAverage T (blockCost T x p N) (K n) ω - g ω| ∂μ +
        |(K n : ℝ) / n - 1| * (N : ℝ)⁻¹ * ∫ ω, |g ω| ∂μ + (3 * N * U + 1) * (n : ℝ)⁻¹ := by
    intro n hn
    have hn0 : 0 < n := by omega
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have huk : ∀ j, Integrable (fun ω ↦ unitCost T x p (T^[j] ω)) μ := fun j ↦
      (h.preserving.iterate j).integrable_comp_of_integrable hu
    have hukI : ∀ j, ∫ ω, unitCost T x p (T^[j] ω) ∂μ = U := fun j ↦
      integral_comp_of_preserving (h.preserving.iterate j) hu.aestronglyMeasurable
    set s1 : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range N, unitCost T x p (T^[j] ω) with hs1
    set s2 : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range (2 * N), unitCost T x p (T^[n - 2 * N + j] ω)
      with hs2
    have hs1i : Integrable s1 μ := integrable_finsetSum _ fun j _ ↦ huk j
    have hs2i : Integrable s2 μ := integrable_finsetSum _ fun j _ ↦ huk _
    have hs1I : ∫ ω, s1 ω ∂μ = N * U := by
      rw [hs1, integral_finsetSum _ fun j _ ↦ huk j]; simp [hukI]
    have hs2I : ∫ ω, s2 ω ∂μ = 2 * N * U := by
      rw [hs2, integral_finsetSum _ fun j _ ↦ huk _]; simp [hukI]
    obtain ⟨hr, hr1⟩ := h.integrable_mixtureRatio n
    have hd : Integrable (fun ω ↦ |orbitAverage T (blockCost T x p N) (K n) ω - g ω|) μ :=
      ((hA _).sub hg).abs
    have hga : Integrable (fun ω ↦ |g ω|) μ := hg.abs
    have hpt : ∀ᵐ ω ∂μ, max (infoRate T x p n ω - g ω / N) 0 ≤
        (K n : ℝ) / n * (N : ℝ)⁻¹ * |orbitAverage T (blockCost T x p N) (K n) ω - g ω| +
          |(K n : ℝ) / n - 1| * (N : ℝ)⁻¹ * |g ω| +
            (s1 ω + s2 ω + mixtureRatio T x p n ω) * (n : ℝ)⁻¹ := by
      filter_upwards [h.ae_cost_le, h.neg_log_mixture_le_phaseBound hN] with ω h1 h2
      have h0 : 0 ≤ s1 ω + s2 ω + mixtureRatio T x p n ω :=
        add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ unitCost_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ unitCost_nonneg _)) (h.mixtureRatio_nonneg n ω)
      refine max_le ?_ (by positivity)
      have h3 := (h1 n).trans (add_le_add_left (h2 n hn) _)
      have h4 : (∑ j ∈ Finset.range (K n), blockCost T x p N (T^[j] ω)) =
          K n * orbitAverage T (blockCost T x p N) (K n) ω := by
        rw [orbitAverage]
        rcases Nat.eq_zero_or_pos (K n) with h0 | h0
        · simp [h0]
        · rw [mul_inv_cancel_left₀ (by exact_mod_cast h0.ne')]
      rw [phaseBound, h4] at h3
      have h5 : infoRate T x p n ω ≤
          ((N : ℝ)⁻¹ * (K n * orbitAverage T (blockCost T x p N) (K n) ω) + (s1 ω + s2 ω) +
            mixtureRatio T x p n ω) / n := div_le_div_of_nonneg_right h3 hn'.le
      set A := orbitAverage T (blockCost T x p N) (K n) ω
      set c := (K n : ℝ) / n with hc
      have hc0 : 0 ≤ c := by positivity
      have h6 : ((N : ℝ)⁻¹ * (K n * A) + (s1 ω + s2 ω) + mixtureRatio T x p n ω) / n =
          c * (N : ℝ)⁻¹ * (A - g ω) + (c - 1) * (N : ℝ)⁻¹ * g ω + g ω / N +
            (s1 ω + s2 ω + mixtureRatio T x p n ω) * (n : ℝ)⁻¹ := by
        rw [hc]; field_simp; ring
      rw [h6] at h5
      have h7 : c * (N : ℝ)⁻¹ * (A - g ω) ≤ c * (N : ℝ)⁻¹ * |A - g ω| := by
        gcongr; exact le_abs_self _
      have h8 : (c - 1) * (N : ℝ)⁻¹ * g ω ≤ |c - 1| * (N : ℝ)⁻¹ * |g ω| := by
        refine (le_abs_self _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hN')]
      linarith
    have i1 := hd.const_mul ((K n : ℝ) / n * (N : ℝ)⁻¹)
    have i2 := hga.const_mul (|(K n : ℝ) / n - 1| * (N : ℝ)⁻¹)
    have i3 : Integrable (fun ω ↦ (s1 ω + s2 ω + mixtureRatio T x p n ω) * (n : ℝ)⁻¹) μ :=
      ((hs1i.add hs2i).add hr).mul_const _
    refine (integral_mono_ae (((h.integrable_infoRate n).sub (hg.div_const _)).pos_part)
      ((i1.add i2).add i3) hpt).trans ?_
    have i12 : Integrable (fun ω ↦ (K n : ℝ) / n * (N : ℝ)⁻¹ *
        |orbitAverage T (blockCost T x p N) (K n) ω - g ω| +
          |(K n : ℝ) / n - 1| * (N : ℝ)⁻¹ * |g ω|) μ := i1.add i2
    have hs12 : Integrable (fun ω ↦ s1 ω + s2 ω) μ := hs1i.add hs2i
    simp only [Pi.add_apply]
    rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
      integral_mul_const, integral_add hs12 hr, integral_add hs1i hs2i, hs1I, hs2I]
    gcongr
    linarith
  -- the bound tends to `0`
  have hz : Tendsto (fun n ↦ (K n : ℝ) / n * (N : ℝ)⁻¹ *
      ∫ ω, |orbitAverage T (blockCost T x p N) (K n) ω - g ω| ∂μ +
        |(K n : ℝ) / n - 1| * (N : ℝ)⁻¹ * ∫ ω, |g ω| ∂μ + (3 * N * U + 1) * (n : ℝ)⁻¹) atTop
      (𝓝 0) := by
    have t1 := (hK2.mul_const (N : ℝ)⁻¹).mul (hlim.comp hK1)
    have t2 := (((hK2.sub_const 1).abs).mul_const (N : ℝ)⁻¹).mul_const (∫ ω, |g ω| ∂μ)
    have t3 := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (3 * N * U + 1)
    have t := (t1.add t2).add t3
    simp only [sub_self, abs_zero, zero_mul, mul_zero, add_zero] at t
    exact t
  intro ε hε
  filter_upwards [hz.eventually (gt_mem_nhds hε), eventually_ge_atTop (2 * N)] with n h1 h2
  exact (hbound n h2).trans h1.le

/-- `(log (N (N + 1)) + H(p N)) / N → H`. -/
theorem tendsto_upper (hH : Tendsto (fun n : ℕ ↦ diffEntropy (p n) / n) atTop (𝓝 H)) :
    Tendsto (fun N : ℕ ↦ (log (N * (N + 1)) + diffEntropy (p N)) / N) atTop (𝓝 H) := by
  have h1 : Tendsto (fun N : ℕ ↦ log (N : ℝ) / N) atTop (𝓝 0) :=
    (isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun N : ℕ ↦ log ((N + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) * (((N : ℝ) + 1) / N))
      atTop (𝓝 (0 * 1)) := by
    refine ((tendsto_add_atTop_iff_nat 1).2 h1).mul ?_
    have := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp
  have h3 := (h1.add h2).add hH
  rw [zero_mul, zero_add, zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have : (0 : ℝ) < N := by exact_mod_cast hN
  rw [log_mul this.ne' (by positivity)]
  push_cast
  field_simp

/-- **Equipartition in `L¹`**, without ergodicity, by comparison with mixtures of blocks:
`-log p n / n` converges in `L¹` to an integrable function that `T` leaves invariant up to a null
set, of integral `H`. The mixture of products of block densities bounds `-log p n / n` from above by
an average along the orbit, whose limit is an invariant function of integral near `H`
(`exists_upper`); the means being nearly equal, the distance in `L¹` is small. The line is not
divided into cells; `IsOrbitDensity.exists_tendsto_integral_abs_infoRate` has the same conclusion
by such a division. -/
theorem exists_tendsto_integral_abs_infoRate_of_blockMixture [IsProbabilityMeasure μ]
    (h : IsOrbitDensity T x p μ)
    (hH : Tendsto (fun n : ℕ ↦ diffEntropy (p n) / n) atTop (𝓝 H)) :
    ∃ G : Ω → ℝ, Integrable G μ ∧ (fun ω ↦ G (T ω)) =ᵐ[μ] G ∧ ∫ ω, G ω ∂μ = H ∧
      Tendsto (fun n ↦ ∫ ω, |infoRate T x p n ω - G ω| ∂μ) atTop (𝓝 0) := by
  have ha := h.integrable_infoRate
  have hT := h.preserving
  obtain ⟨g, hg, hgT, hlim⟩ := exists_tendsto_integral_abs_of_invariant hT ha fun ε hε ↦ by
    obtain ⟨N, hN1, hN2⟩ := ((tendsto_upper hH).eventually
      (gt_mem_nhds (by linarith : H < H + ε / 5))).and (eventually_gt_atTop 0) |>.exists
    obtain ⟨G, hG, hGT, hGI, hGu⟩ := h.exists_upper hN2
    refine ⟨G, hG, hGT, ?_⟩
    filter_upwards [hGu (ε / 5) (by positivity),
      hH.eventually (lt_mem_nhds (by linarith : H - ε / 5 < H))] with n h1 h2
    have e : ∀ ω, |infoRate T x p n ω - G ω| =
        2 * max (infoRate T x p n ω - G ω) 0 - (infoRate T x p n ω - G ω) := fun ω ↦ by
      rcases le_total 0 (infoRate T x p n ω - G ω) with h | h
      · rw [abs_of_nonneg h, max_eq_left h]; ring
      · rw [abs_of_nonpos h, max_eq_right h]; ring
    have i1 : Integrable (fun ω ↦ infoRate T x p n ω - G ω) μ := (ha n).sub hG
    simp_rw [e]
    rw [integral_sub (i1.pos_part.const_mul 2) i1, integral_const_mul, integral_sub (ha n) hG,
      h.integral_infoRate, hGI]
    linarith
  refine ⟨g, hg, hgT, ?_, hlim⟩
  refine tendsto_nhds_unique (tendsto_integral_of_tendsto_integral_abs_sub ha hg hlim) ?_
  simp_rw [h.integral_infoRate]
  exact hH

section Ergodic

variable [IsProbabilityMeasure μ]

/-- Almost surely, for all large `n`, `-log p n ≤ -log` of the mixture `+ 2 log n` (Markov's
inequality and the Borel–Cantelli lemma). -/
theorem ae_eventually_cost_le (h : IsOrbitDensity T x p μ) : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
    -log (p n (orbitBlock T x n ω)) ≤
      -log (blockMixture p n fun k ↦ x (T^[k] ω)) + 2 * log n := by
  have hsum : Summable fun n : ℕ ↦ 1 / (n : ℝ) ^ 2 := summable_one_div_nat_pow.2 one_lt_two
  have hm : ∀ n : ℕ, 0 < n → μ {ω | (n : ℝ) ^ 2 ≤ mixtureRatio T x p n ω} ≤
      ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
    intro n hn
    have hn' : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    obtain ⟨hr, hr1⟩ := h.integrable_mixtureRatio n
    have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (h.mixtureRatio_nonneg n)) hr
      ((n : ℝ) ^ 2)
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ hn', mul_comm]
    exact h1.trans hr1
  have hne : ∑' n : ℕ, μ {ω | ((n + 1 : ℕ) : ℝ) ^ 2 ≤ mixtureRatio T x p (n + 1) ω} ≠ ⊤ := by
    have h2 := ((summable_nat_add_iff 1).2 hsum).tsum_ofReal_ne_top
    exact ne_top_of_le_ne_top h2 (tsum_le_tsum fun n ↦ hm (n + 1) n.succ_pos)
  filter_upwards [ae_eventually_notMem hne, h.ae_pos] with ω h1 h2
  obtain ⟨M, hM⟩ := eventually_atTop.1 h1
  filter_upwards [eventually_ge_atTop (M + 1)] with n hn
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h3 := hM n (by omega)
  simp only [not_le] at h3
  have hp0 : 0 < p (n + 1) (orbitBlock T x (n + 1) ω) := by
    have := h2 (n + 1) 0
    simp only [zero_add] at this
    exact this
  have hb0 : 0 < blockMixture p (n + 1) fun k ↦ x (T^[k] ω) := by
    simpa using blockMixture_pos h.nonneg (n + 1) (x := fun k ↦ x (T^[k] ω)) (h2 1) 0
  have h4 := log_le_log (div_pos hb0 hp0) h3.le
  rw [log_div hb0.ne' hp0.ne', log_pow] at h4
  push_cast at h4 ⊢
  linarith

theorem ae_tendsto_orbitAverage (hT : Ergodic T μ) {φ : Ω → ℝ} (hφ : Integrable φ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ orbitAverage T φ n ω) atTop (𝓝 (∫ ω, φ ω ∂μ)) :=
  tendsto_birkhoffAverage_of_ergodic hT hφ

/-- The upper bound, almost surely, for an ergodic map. -/
theorem ae_eventually_infoRate_le (h : IsOrbitDensity T x p μ) (hT : Ergodic T μ) {N : ℕ}
    (hN : 0 < N) : ∀ᵐ ω ∂μ, ∀ c > (log (N * (N + 1)) + diffEntropy (p N)) / N, ∀ᶠ n in atTop,
      infoRate T x p n ω < c := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨hK1, hK2⟩ := tendsto_phase_length hN
  filter_upwards [h.ae_eventually_cost_le, h.neg_log_mixture_le_phaseBound hN,
    ae_tendsto_orbitAverage hT (h.integrable_blockCost N),
    ae_tendsto_orbitAverage hT h.integrable_unitCost] with ω h1 h2 h3 h4 c hc
  set U := ∫ ω, unitCost T x p ω ∂μ
  have hsum : ∀ (φ : Ω → ℝ) (n : ℕ),
      ∑ j ∈ Finset.range n, φ (T^[j] ω) = n * orbitAverage T φ n ω := by
    intro φ n
    rw [orbitAverage]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · simp [h0]
    · rw [mul_inv_cancel_left₀ (by exact_mod_cast h0.ne')]
  have t1 : Tendsto (fun n : ℕ ↦ (N : ℝ)⁻¹ * ((((n / N - 1) * N : ℕ) : ℝ) / n *
      orbitAverage T (blockCost T x p N) ((n / N - 1) * N) ω)) atTop
      (𝓝 ((N : ℝ)⁻¹ * (1 * ∫ ω, blockCost T x p N ω ∂μ))) :=
    (hK2.mul (h3.comp hK1)).const_mul _
  have t2 : Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range N, unitCost T x p (T^[j] ω)) / n) atTop
      (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have t3 : Tendsto (fun n : ℕ ↦ orbitAverage T (unitCost T x p) n ω -
      ((n - 2 * N : ℕ) : ℝ) / n * orbitAverage T (unitCost T x p) (n - 2 * N) ω) atTop
      (𝓝 (U - 1 * U)) := by
    refine h4.sub (Tendsto.mul ?_ (h4.comp (tendsto_sub_atTop_nat _)))
    have := (tendsto_const_div_atTop_nhds_zero_nat (2 * N : ℝ)).const_sub 1
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop (2 * N)] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [Nat.cast_sub hn.le]
    push_cast
    field_simp
  have t4 : Tendsto (fun n : ℕ ↦ 2 * (log (n : ℝ) / n)) atTop (𝓝 0) := by
    simpa using ((isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop).const_mul (2 : ℝ)
  have t := (t1.add (t2.add t3)).add t4
  have e : (N : ℝ)⁻¹ * (1 * ∫ ω, blockCost T x p N ω ∂μ) + (0 + (U - 1 * U)) + 0 =
      (log (N * (N + 1)) + diffEntropy (p N)) / N := by
    rw [h.integral_blockCost N]; ring
  rw [e] at t
  filter_upwards [h1, t.eventually (gt_mem_nhds hc), eventually_ge_atTop (2 * N)] with n a1 a2 a3
  refine lt_of_le_of_lt ?_ a2
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have a4 := a1.trans (add_le_add_left (h2 n a3) _)
  have a5 : ∑ j ∈ Finset.range (2 * N), unitCost T x p (T^[n - 2 * N + j] ω) =
      n * orbitAverage T (unitCost T x p) n ω -
        (n - 2 * N : ℕ) * orbitAverage T (unitCost T x p) (n - 2 * N) ω := by
    rw [← hsum, ← hsum, eq_sub_iff_add_eq', ← Finset.sum_range_add, Nat.sub_add_cancel a3]
  rw [phaseBound, hsum, a5] at a4
  rw [infoRate, div_le_iff₀ hn']
  refine a4.trans_eq ?_
  field_simp

/-- If, along almost every orbit, `-log p n / n < c` for infinitely many `n`, then `H ≤ c`: the
covering argument. -/
theorem le_of_ae_frequently_infoRate_lt (h : IsOrbitDensity T x p μ)
    (hH : Tendsto (fun n : ℕ ↦ diffEntropy (p n) / n) atTop (𝓝 H)) {c : ℝ}
    (hc : ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, infoRate T x p n ω < c) : H ≤ c := by
  classical
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  -- the weight of a block of length `l ≥ M` costs at most `ε / 3` per term
  have hw : Tendsto (fun l : ℕ ↦ log (l * (l + 1)) / l) atTop (𝓝 0) := by
    have := tendsto_upper (p := fun _ _ ↦ 0) (H := 0) (by simp [diffEntropy])
    simpa [diffEntropy] using this
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hw.eventually (gt_mem_nhds (by positivity : 0 < ε / 3)))
  set c' := c + ε / 3 with hc'
  set ψ : Ω → ℝ := fun ω ↦ unitCost T x p ω + |c'| with hψ
  have hψi : Integrable ψ μ := h.integrable_unitCost.add (integrable_const _)
  have hψ0 : ∀ ω, 0 ≤ ψ ω := fun ω ↦ add_nonneg (unitCost_nonneg _) (abs_nonneg _)
  -- the starts of good blocks of length between `M + 1` and `L`
  set A : ℕ → Set Ω := fun L ↦ {ω | ∃ l, M < l ∧ l ≤ L ∧ infoRate T x p l ω < c} with hA
  have hrm : ∀ l, Measurable (infoRate T x p l) := fun l ↦
    ((measurable_log.comp ((h.measurable l).comp (h.measurable_orbitBlock l))).neg).div_const _
  have hAm : ∀ L, MeasurableSet (A L) := by
    intro L
    have : A L = ⋃ l ∈ Finset.Ioc M L, {ω | infoRate T x p l ω < c} := by
      ext ω; simp [hA, and_assoc]
    rw [this]
    exact Finset.measurableSet_biUnion _ fun l _ ↦ measurableSet_lt (hrm l) measurable_const
  have hAlim : Tendsto (fun L ↦ ∫ ω in (A L)ᶜ, ψ ω ∂μ) atTop (𝓝 0) := by
    have h1 := tendsto_setIntegral_of_antitone (μ := μ) (f := ψ) (s := fun L ↦ (A L)ᶜ)
      (fun L ↦ (hAm L).compl) (fun L L' hL ↦ Set.compl_subset_compl.2
        fun ω ⟨l, h1, h2, h3⟩ ↦ ⟨l, h1, h2.trans hL, h3⟩) ⟨0, hψi.integrableOn⟩
    have h2 : μ (⋂ L, (A L)ᶜ) = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hc] with ω hω
      obtain ⟨l, hl, hl'⟩ := (hω.and_eventually (eventually_gt_atTop M)).exists
      simp only [Set.mem_iInter, Set.mem_compl_iff, not_forall, not_not]
      exact ⟨l, l, hl', le_rfl, hl⟩
    rwa [setIntegral_measure_zero _ h2] at h1
  obtain ⟨L, hL⟩ := (hAlim.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))).exists
  set D := ∫ ω in (A L)ᶜ, ψ ω ∂μ with hD
  -- the bound by a cover, integrated
  have hbound : ∀ n : ℕ, diffEntropy (p n) ≤ c' * n + n * D + L * ∫ ω, ψ ω ∂μ + 1 := by
    intro n
    set G : ℕ → Ω → ℝ := fun i ω ↦ (A L)ᶜ.indicator ψ (T^[i] ω) with hG
    set F : ℕ → Ω → ℝ := fun i ω ↦ if n ≤ i + L then ψ (T^[i] ω) else 0 with hF
    have hψk : ∀ i, Integrable (fun ω ↦ ψ (T^[i] ω)) μ := fun i ↦
      (h.preserving.iterate i).integrable_comp_of_integrable hψi
    have hGi : ∀ i, Integrable (G i) μ := fun i ↦
      (h.preserving.iterate i).integrable_comp_of_integrable (hψi.indicator (hAm L).compl)
    have hGI : ∀ i, ∫ ω, G i ω ∂μ = D := fun i ↦ by
      rw [hD, ← integral_indicator (hAm L).compl]
      exact integral_comp_of_preserving (h.preserving.iterate i)
        (hψi.indicator (hAm L).compl).aestronglyMeasurable
    have hFi : ∀ i, Integrable (F i) μ := fun i ↦ by
      by_cases hi : n ≤ i + L
      · simpa only [hF, hi, ite_true] using hψk i
      · simp only [hF, hi, ite_false]; exact integrable_zero _ _ _
    have hFI : ∀ i, ∫ ω, F i ω ∂μ = if n ≤ i + L then ∫ ω, ψ ω ∂μ else 0 := fun i ↦ by
      by_cases hi : n ≤ i + L
      · simp only [hF, hi, ite_true]
        exact integral_comp_of_preserving (h.preserving.iterate i) hψi.aestronglyMeasurable
      · simp [hF, hi]
    set b : Ω → ℝ := fun ω ↦ c' * n + ∑ i ∈ Finset.range n, (G i ω + F i ω) with hb
    have hGFi : ∀ i ∈ Finset.range n, Integrable (fun ω ↦ G i ω + F i ω) μ := fun i _ ↦
      (hGi i).add (hFi i)
    have hsi : Integrable (fun ω ↦ ∑ i ∈ Finset.range n, (G i ω + F i ω)) μ :=
      integrable_finsetSum _ hGFi
    have hbi : Integrable b μ := (integrable_const _).add hsi
    have hle : ∀ᵐ ω ∂μ, -log (blockMixture p n (extendZero (orbitBlock T x n ω))) ≤ b ω := by
      filter_upwards [h.ae_pos] with ω hω
      rw [blockMixture_extendZero]
      have h1 := neg_log_blockMixture_le_cover h.nonneg (x := fun k ↦ x (T^[k] ω)) (c := c')
        (L := L) (good := fun j ↦ T^[j] ω ∈ A L) (ψ := fun j ↦ ψ (T^[j] ω)) (fun j ↦ hψ0 _) (hω 1)
        (fun j ↦ by
          have h2 := le_unitCost (T := T) (x := x) (p := p) j ω
          have h3 := neg_abs_le c'
          simp only [hψ]
          linarith)
        (by
          rintro j ⟨l, hl1, hl2, hl3⟩
          have hl0 : 0 < l := by omega
          have hl' : (0 : ℝ) < l := by exact_mod_cast hl0
          refine ⟨l, hl0, hl2, hω l j, ?_⟩
          have h2 := hM l hl1.le
          rw [infoRate, orbitBlock_iterate, div_lt_iff₀ hl'] at hl3
          rw [div_lt_iff₀ hl'] at h2
          rw [hc', add_mul]
          linarith) n 0
      simp only [zero_add] at h1
      refine h1.trans (add_le_add_right (Finset.sum_le_sum fun i _ ↦ ?_) _)
      have hG0 : 0 ≤ G i ω := Set.indicator_nonneg (fun ω _ ↦ hψ0 ω) _
      have hF0 : 0 ≤ F i ω := by
        simp only [hF]; split_ifs; exacts [hψ0 _, le_rfl]
      by_cases hg : T^[i] ω ∈ A L
      · by_cases hi : n ≤ i + L
        · simp only [hg, hi, not_true_eq_false, false_or, ite_true]
          have : F i ω = ψ (T^[i] ω) := by simp [hF, hi]
          linarith
        · simp only [hg, hi, not_true_eq_false, or_false, ite_false]
          linarith
      · have : G i ω = ψ (T^[i] ω) := Set.indicator_of_mem (s := (A L)ᶜ) hg ψ
        simp only [hg, not_false_eq_true, true_or, ite_true]
        linarith
    have h1 := (h.isDensityOf n).setIntegral_neg_log_le_of_le (h.measurable_orbitBlock n)
      (h.measurable_mixture n).aemeasurable (fun y ↦ blockMixture_nonneg h.nonneg _ _)
      (lintegral_blockMixture_le_one h.measurable h.nonneg h.lintegral_le_one n)
      (by
        filter_upwards [h.ae_pos] with ω hω
        rw [blockMixture_extendZero]
        simpa using blockMixture_pos h.nonneg n (x := fun k ↦ x (T^[k] ω)) (hω 1) 0)
      (h.integrable n) hbi hle Set.univ
    simp only [setIntegral_univ] at h1
    rw [← (h.isDensityOf n).diffEntropy_eq (h.measurable_orbitBlock n), hb,
      integral_add (integrable_const _) hsi,
      integral_finsetSum _ hGFi] at h1
    have h2 : ∀ i ∈ Finset.range n, ∫ ω, (G i ω + F i ω) ∂μ =
        D + if n ≤ i + L then ∫ ω, ψ ω ∂μ else 0 := fun i _ ↦ by
      rw [integral_add (hGi i) (hFi i), hGI, hFI]
    have hψI : 0 ≤ ∫ ω, ψ ω ∂μ := integral_nonneg hψ0
    have h3 : ∑ i ∈ Finset.range n, (if n ≤ i + L then ∫ ω, ψ ω ∂μ else 0) ≤ L * ∫ ω, ψ ω ∂μ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      gcongr
      calc _ ≤ (Finset.Ico (n - L) n).card := Finset.card_le_card fun i hi ↦ by
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hi ⊢; omega
        _ ≤ L := by rw [Nat.card_Ico]; omega
    rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at h1
    simp only [integral_const, probReal_univ, one_smul] at h1
    linarith
  have hlim : Tendsto (fun n : ℕ ↦ c' + D + (L * ∫ ω, ψ ω ∂μ + 1) * (n : ℝ)⁻¹) atTop
      (𝓝 (c' + D + (L * ∫ ω, ψ ω ∂μ + 1) * 0)) :=
    (tendsto_inv_atTop_nhds_zero_nat.const_mul _).const_add _
  have h2 : H ≤ c' + D + (L * ∫ ω, ψ ω ∂μ + 1) * 0 := by
    refine le_of_tendsto_of_tendsto hH hlim ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ hn']
    refine (hbound n).trans_eq ?_
    field_simp
    ring
  linarith

/-- If `-log p n / n < c` for infinitely many `n` along the orbit of `T ω`, then `-log p n / n < c'`
for infinitely many `n` along the orbit of `ω`, for every `c' > c`. -/
theorem ae_frequently_infoRate_of_map (h : IsOrbitDensity T x p μ) :
    ∀ᵐ ω ∂μ, ∀ c c', c < c' → (∃ᶠ n in atTop, infoRate T x p n (T ω) < c) →
      ∃ᶠ n in atTop, infoRate T x p n ω < c' := by
  filter_upwards [h.ae_eventually_cost_le, h.ae_pos] with ω h1 h2 c c' hcc hf
  -- the costs of the first sample and of the weights are `o(n)`
  set C := unitCost T x p ω with hC
  have t1 : Tendsto (fun n : ℕ ↦ log (n : ℝ) / n) atTop (𝓝 0) :=
    (isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  have t2 := tendsto_upper (p := fun _ _ ↦ (0 : ℝ)) (H := 0) (by simp [diffEntropy])
  have t3 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * n) atTop (𝓝 1) := by
    have := (tendsto_natCast_div_add_atTop (1 : ℝ))
    refine this.congr fun n ↦ ?_
    push_cast; rw [div_eq_inv_mul]
  have t : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * n *
      (c + ((log (n * (n + 1)) + diffEntropy (fun _ : Fin n → ℝ ↦ (0 : ℝ))) / n + C / n)) +
        2 * (log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 (1 * (c + (0 + 0)) + 2 * 0)) :=
    (t3.mul ((t2.add (tendsto_const_div_atTop_nhds_zero_nat C)).const_add c)).add
      (((tendsto_add_atTop_iff_nat 1).2 t1).const_mul 2)
  have hlt : 1 * (c + (0 + 0)) + 2 * 0 < c' := by linarith
  have h3 := (tendsto_add_atTop_nat 1).eventually h1
  have hf' := hf.and_eventually ((h3.and (t.eventually (gt_mem_nhds hlt))).and
    (eventually_gt_atTop 0))
  refine (tendsto_add_atTop_nat 1).frequently (hf'.mono fun n ⟨a1, ⟨a2, a3⟩, hn⟩ ↦ ?_)
  refine lt_of_le_of_lt ?_ a3
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hX : ∀ j, 0 < p 1 fun i : Fin 1 ↦ x (T^[j + i] ω) := h2 1
  have b1 := neg_log_blockMixture_le h.nonneg one_pos n (x := fun k ↦ x (T^[k] ω)) hX 0 (hX 0)
  have b2 := neg_log_blockMixture_le h.nonneg hn 0 (x := fun k ↦ x (T^[k] ω)) hX 1 (h2 n 1)
  have b3 := le_unitCost (T := T) (x := x) (p := p) 0 ω
  have b4 : orbitBlock T x n (T ω) = fun i : Fin n ↦ x (T^[1 + i] ω) :=
    orbitBlock_iterate (T := T) (x := x) n 1 ω
  have b5 : log (((1 : ℕ) : ℝ) * ((1 : ℕ) + 1)) = log 2 := by norm_num
  rw [infoRate, b4, div_lt_iff₀ hn'] at a1
  simp only [blockMixture, log_one, neg_zero, add_zero] at b2
  rw [b5, show 1 + n = n + 1 by omega] at b1
  simp only [zero_add, Function.iterate_zero, id] at b1 b2 b3 a2
  have b6 : diffEntropy (fun _ : Fin n → ℝ ↦ (0 : ℝ)) = 0 := by simp [diffEntropy]
  rw [infoRate, div_le_iff₀ hn1, b6]
  have b7 : (((n + 1 : ℕ) : ℝ)⁻¹ * n * (c + ((log (n * (n + 1)) + 0) / n + C / n)) +
      2 * (log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))) * ((n + 1 : ℕ) : ℝ) =
      c * n + log (n * (n + 1)) + C + 2 * log ((n + 1 : ℕ) : ℝ) := by
    field_simp
    ring
  rw [b7]
  linarith

/-- **The Shannon–McMillan–Breiman theorem for densities**, along the orbits of an ergodic map: if
the block entropies are finite and `H(p n) / n → H`, then `-log p n / n → H` almost surely. -/
theorem ae_tendsto_infoRate_of_ergodic (h : IsOrbitDensity T x p μ) (hT : Ergodic T μ)
    (hH : Tendsto (fun n : ℕ ↦ diffEntropy (p n) / n) atTop (𝓝 H)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ infoRate T x p n ω) atTop (𝓝 H) := by
  -- upper bound
  have hup : ∀ᵐ ω ∂μ, ∀ c > H, ∀ᶠ n in atTop, infoRate T x p n ω < c := by
    have h1 : ∀ᵐ ω ∂μ, ∀ N : ℕ, 0 < N → ∀ c > (log (N * (N + 1)) + diffEntropy (p N)) / N,
        ∀ᶠ n in atTop, infoRate T x p n ω < c := ae_all_iff.2 fun N ↦ by
      by_cases hN : 0 < N
      · filter_upwards [h.ae_eventually_infoRate_le hT hN] with ω hω _ using hω
      · exact ae_of_all _ fun ω h ↦ absurd h hN
    filter_upwards [h1] with ω hω c hc
    obtain ⟨N, h2, h3⟩ := (((tendsto_upper hH).eventually (gt_mem_nhds hc)).and
      (eventually_gt_atTop 0)).exists
    exact hω N h3 c h2
  -- lower bound: the set where the lower limit is at most `c` is invariant
  have hlow : ∀ c < H, ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, c ≤ infoRate T x p n ω := by
    intro c hc
    set E : Set Ω := {ω | ∀ k : ℕ, ∃ᶠ n in atTop, infoRate T x p n ω < c + 1 / (k + 1)} with hE
    have hrm : ∀ l, Measurable (infoRate T x p l) := fun l ↦
      ((measurable_log.comp ((h.measurable l).comp (h.measurable_orbitBlock l))).neg).div_const _
    have hEm : MeasurableSet E := by
      have : E = ⋂ k : ℕ, ⋂ M : ℕ, ⋃ n : ℕ, ⋃ _ : M ≤ n,
          {ω | infoRate T x p n ω < c + 1 / (k + 1)} := by
        ext ω; simp [hE, frequently_atTop]
      rw [this]
      exact .iInter fun k ↦ .iInter fun M ↦ .iUnion fun n ↦ .iUnion fun _ ↦
        measurableSet_lt (hrm n) measurable_const
    have hsub : T ⁻¹' E ≤ᵐ[μ] E := by
      filter_upwards [h.ae_frequently_infoRate_of_map] with ω hω hE' k
      have hk : c + 1 / ((k + 1 : ℕ) + 1 : ℝ) < c + 1 / (k + 1) := by
        have : (1 : ℝ) / ((k + 1 : ℕ) + 1) < 1 / (k + 1) := by
          apply one_div_lt_one_div_of_lt (by positivity)
          push_cast; linarith
        linarith
      exact hω _ _ hk (hE' (k + 1))
    have hinv : T ⁻¹' E =ᵐ[μ] E := ae_eq_of_ae_subset_of_measure_ge hsub
      (hT.toMeasurePreserving.measure_preimage hEm.nullMeasurableSet).ge
      (hT.measurable hEm).nullMeasurableSet (measure_ne_top _ _)
    rcases hT.toPreErgodic.ae_empty_or_univ hEm.nullMeasurableSet hinv with h0 | h0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (ae_eq_empty.1 h0)] with ω hω
      simp only [hE, Set.mem_ofPred_eq, not_forall, not_frequently, not_lt] at hω
      obtain ⟨k, hk⟩ := hω
      filter_upwards [hk] with n hn
      have : (0 : ℝ) ≤ 1 / (k + 1) := by positivity
      linarith
    · exfalso
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hc)
      have h1 := h.le_of_ae_frequently_infoRate_lt hH (c := c + 1 / (k + 1)) (by
        filter_upwards [eventuallyEqSet_univ.1 h0] with ω hω using hω k)
      linarith
  have hlow' : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ᶠ n in atTop, H - 1 / (k + 1) ≤ infoRate T x p n ω :=
    ae_all_iff.2 fun k ↦ hlow _ (sub_lt_self _ (by positivity))
  filter_upwards [hup, hlow'] with ω h1 h2
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, h1⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 ha)
  filter_upwards [h2 k] with n hn
  linarith

end Ergodic

end IsOrbitDensity

end InformationTheory
