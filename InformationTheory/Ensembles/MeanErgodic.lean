module

public import Mathlib.Analysis.InnerProductSpace.MeanErgodic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-! # The mean ergodic theorem in `L¹`

For a map `T` that preserves a probability measure and an integrable function `φ`, the averages
`n⁻¹ ∑_{k < n} φ ∘ T^k` converge in `L¹` to an integrable function that `T` leaves invariant up to
a null set. No ergodicity is assumed. The theorem follows from von Neumann's theorem in `L²`, since
the averages are contractions of `L¹`, in which the square integrable functions are dense.

## Main definitions

* `InformationTheory.orbitAverage`

## Main statements

* `InformationTheory.exists_tendsto_integral_abs_sub`: `L¹` is complete, for real functions.
* `InformationTheory.exists_tendsto_orbitAverage`: the mean ergodic theorem.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace InformationTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The average `n⁻¹ ∑_{k < n} φ (T^k ω)`. -/
noncomputable def orbitAverage (T : Ω → Ω) (φ : Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, φ (T^[k] ω)

/-- `L¹` is complete: a sequence of integrable functions that is Cauchy for `∫ |f - g|` converges to
an integrable function. -/
theorem exists_tendsto_integral_abs_sub {f : ℕ → Ω → ℝ} (hf : ∀ n, Integrable (f n) μ)
    (hc : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∫ ω, |f m ω - f n ω| ∂μ < ε) :
    ∃ g : Ω → ℝ, Integrable g μ ∧ Tendsto (fun n ↦ ∫ ω, |f n ω - g ω| ∂μ) atTop (𝓝 0) := by
  have hd : ∀ (a b : Ω → ℝ) (ha : Integrable a μ) (hb : Integrable b μ),
      dist (ha.toL1 a) (hb.toL1 b) = ∫ ω, |a ω - b ω| ∂μ := fun a b ha hb ↦ by
    rw [dist_eq_norm, ← Integrable.toL1_sub, L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [(ha.sub hb).coeFn_toL1] with ω hω
    rw [hω, Pi.sub_apply, Real.norm_eq_abs]
  have hC : CauchySeq fun n ↦ (hf n).toL1 (f n) := by
    refine Metric.cauchySeq_iff.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := hc ε hε
    exact ⟨N, fun m hm n hn ↦ by rw [hd]; exact hN m hm n hn⟩
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨g, L1.integrable_coeFn g, ?_⟩
  have h := tendsto_iff_dist_tendsto_zero.1 hg
  refine h.congr fun n ↦ ?_
  conv_lhs => rw [← Integrable.toL1_coeFn g (L1.integrable_coeFn g)]
  exact hd _ _ _ _

/-- The integral of a function of `T ω` is that of the function, for a measure-preserving `T`. -/
theorem integral_comp_of_preserving {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    {T : Ω → Ω'} (hT : MeasurePreserving T μ μ') {f : Ω' → ℝ} (hf : AEStronglyMeasurable f μ') :
    ∫ ω, f (T ω) ∂μ = ∫ x, f x ∂μ' := by
  rw [← hT.map_eq] at hf ⊢
  exact (integral_map hT.measurable.aemeasurable hf).symm

variable {T : Ω → Ω}

theorem integrable_orbitAverage (hT : MeasurePreserving T μ μ) {φ : Ω → ℝ} (hφ : Integrable φ μ)
    (n : ℕ) : Integrable (orbitAverage T φ n) μ :=
  (integrable_finsetSum _ fun k _ ↦ (hT.iterate k).integrable_comp_of_integrable hφ).const_mul _

theorem integral_orbitAverage (hT : MeasurePreserving T μ μ) {φ : Ω → ℝ} (hφ : Integrable φ μ)
    {n : ℕ} (hn : 0 < n) : ∫ ω, orbitAverage T φ n ω ∂μ = ∫ ω, φ ω ∂μ := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold orbitAverage
  have hi : ∀ k ∈ Finset.range n, Integrable (fun ω ↦ φ (T^[k] ω)) μ := fun k _ ↦
    (hT.iterate k).integrable_comp_of_integrable hφ
  rw [integral_const_mul, integral_finsetSum _ hi]
  have h : ∀ k ∈ Finset.range n, ∫ ω, φ (T^[k] ω) ∂μ = ∫ ω, φ ω ∂μ := fun k _ ↦
    integral_comp_of_preserving (hT.iterate k) hφ.aestronglyMeasurable
  rw [Finset.sum_congr rfl h]
  simp [hn']

/-- The averages are contractions of `L¹`. -/
theorem integral_abs_orbitAverage_sub_le (hT : MeasurePreserving T μ μ) {φ ψ : Ω → ℝ}
    (hφ : Integrable φ μ) (hψ : Integrable ψ μ) (n : ℕ) :
    ∫ ω, |orbitAverage T φ n ω - orbitAverage T ψ n ω| ∂μ ≤ ∫ ω, |φ ω - ψ ω| ∂μ := by
  have hd : Integrable (fun ω ↦ |φ ω - ψ ω|) μ := (hφ.sub hψ).abs
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [orbitAverage, Finset.range_zero, Finset.sum_empty, mul_zero, sub_self, abs_zero,
      integral_zero]
    exact integral_nonneg fun _ ↦ abs_nonneg _
  rw [← integral_orbitAverage hT hd hn]
  refine integral_mono ((integrable_orbitAverage hT hφ n).sub (integrable_orbitAverage hT hψ n)).abs
    (integrable_orbitAverage hT hd n) fun ω ↦ ?_
  simp only [orbitAverage]
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
  gcongr
  exact Finset.abs_sum_le_sum_abs _ _

variable [IsProbabilityMeasure μ]

/-- Von Neumann's mean ergodic theorem, for functions. -/
private theorem exists_tendsto_orbitAverage_of_memLp_two (hT : MeasurePreserving T μ μ) {ψ : Ω → ℝ}
    (hψ : MemLp ψ 2 μ) :
    ∃ g : Ω → ℝ, Integrable g μ ∧
      Tendsto (fun n ↦ ∫ ω, |orbitAverage T ψ n ω - g ω| ∂μ) atTop (𝓝 0) := by
  let U : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ := Lp.compMeasurePreservingₗᵢ ℝ T hT
  have hU : ‖U.toContinuousLinearMap‖ ≤ 1 := U.norm_toContinuousLinearMap_le
  have h := U.toContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection hU hψ.toLp
  set g : Lp ℝ 2 μ := _ with hg
  change Tendsto _ atTop (𝓝 g) at h
  have hit : ∀ k : ℕ, (U.toContinuousLinearMap)^[k] hψ.toLp =
      (hψ.comp_measurePreserving (hT.iterate k)).toLp := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      change Lp.compMeasurePreserving T hT _ = _
      rw [Lp.toLp_compMeasurePreserving]
      rfl
  have hav : ∀ n : ℕ, ((birkhoffAverage ℝ U.toContinuousLinearMap _root_.id n hψ.toLp : Lp ℝ 2 μ) :
      Ω → ℝ) =ᵐ[μ] orbitAverage T ψ n := by
    intro n
    simp only [birkhoffAverage, birkhoffSum, id, hit]
    have h1 := Lp.coeFn_smul ((n : ℝ)⁻¹)
      (∑ k ∈ Finset.range n, (hψ.comp_measurePreserving (hT.iterate k)).toLp)
    have h2 := Lp.coeFn_finsetSum (Finset.range n)
      fun k ↦ (hψ.comp_measurePreserving (hT.iterate k)).toLp
    have h3 : ∀ᵐ ω ∂μ, ∀ k : ℕ, ((hψ.comp_measurePreserving (hT.iterate k)).toLp : Lp ℝ 2 μ) ω =
        ψ (T^[k] ω) := ae_all_iff.2 fun k ↦ (hψ.comp_measurePreserving (hT.iterate k)).coeFn_toLp
    filter_upwards [h1, h2, h3] with ω h1 h2 h3
    rw [h1, Pi.smul_apply, h2, Finset.sum_apply, smul_eq_mul, orbitAverage]
    simp only [h3]
  refine ⟨g, (Lp.memLp g).integrable one_le_two, ?_⟩
  have h0 := tendsto_iff_norm_sub_tendsto_zero.1 h
  refine squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_) h0
  set v := birkhoffAverage ℝ U.toContinuousLinearMap _root_.id n hψ.toLp with hv
  have h1 : ∫ ω, |orbitAverage T ψ n ω - g ω| ∂μ = ∫ ω, ‖(v - g : Lp ℝ 2 μ) ω‖ ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hav n, Lp.coeFn_sub v g] with ω h2 h3
    rw [h3, Pi.sub_apply, ← h2, Real.norm_eq_abs]
  have h2 := eLpNorm_le_eLpNorm_of_exponent_le (p := 1) (q := 2) (μ := μ) one_le_two
    (f := (v - g : Lp ℝ 2 μ))
  rw [h1, integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable _), Lp.norm_def]
  rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)] at h2
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) h2

/-- **The mean ergodic theorem in `L¹`** (von Neumann 1932, by density of `L²`). For a map `T`
preserving a probability measure and an integrable `φ`, the averages of `φ` along the orbits of `T`
converge in `L¹` to an integrable function, invariant under `T` up to a null set. -/
theorem exists_tendsto_orbitAverage (hT : MeasurePreserving T μ μ) {φ : Ω → ℝ}
    (hφ : Integrable φ μ) :
    ∃ g : Ω → ℝ, Integrable g μ ∧ (fun ω ↦ g (T ω)) =ᵐ[μ] g ∧
      Tendsto (fun n ↦ ∫ ω, |orbitAverage T φ n ω - g ω| ∂μ) atTop (𝓝 0) := by
  have htri : ∀ {a b c : Ω → ℝ}, Integrable a μ → Integrable b μ → Integrable c μ →
      ∫ ω, |a ω - c ω| ∂μ ≤ ∫ ω, |a ω - b ω| ∂μ + ∫ ω, |b ω - c ω| ∂μ := by
    intro a b c ha hb hc
    have h1 : Integrable (fun ω ↦ |a ω - b ω|) μ := (ha.sub hb).abs
    have h2 : Integrable (fun ω ↦ |b ω - c ω|) μ := (hb.sub hc).abs
    rw [← integral_add h1 h2]
    exact integral_mono (ha.sub hc).abs (h1.add h2) fun ω ↦ abs_sub_le _ _ _
  have hsymm : ∀ a b : Ω → ℝ, ∫ ω, |a ω - b ω| ∂μ = ∫ ω, |b ω - a ω| ∂μ := fun a b ↦ by
    simp only [abs_sub_comm]
  have hA := integrable_orbitAverage hT hφ
  obtain ⟨g, hg, hlim⟩ := exists_tendsto_integral_abs_sub hA fun ε hε ↦ by
    obtain ⟨ψ, hψ, hψ2⟩ := (memLp_one_iff_integrable.2 hφ).exists_simpleFunc_eLpNorm_sub_lt
      ENNReal.one_ne_top (ε := ENNReal.ofReal (ε / 5)) (by simpa using hε)
    have hψ' : MemLp ψ 2 μ := ψ.memLp_of_isFiniteMeasure _ _
    have hψi : Integrable ψ μ := hψ'.integrable one_le_two
    have hclose : ∫ ω, |φ ω - ψ ω| ∂μ < ε / 5 := by
      have := ofReal_integral_norm_eq_lintegral_eNorm (hφ.sub hψi)
      rw [eLpNorm_one_eq_lintegral_eNorm (hφ.sub hψi).aestronglyMeasurable, ← this,
        ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hψ
      simpa using hψ
    obtain ⟨l, hl, hll⟩ := exists_tendsto_orbitAverage_of_memLp_two hT hψ'
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hll.eventually (gt_mem_nhds (by positivity : 0 < ε / 5)))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hB := integrable_orbitAverage hT hψi
    have h1 := htri (hA m) (hB m) (hA n)
    have h2 := htri (hB m) hl (hA n)
    have h3 := htri hl (hB n) (hA n)
    have h4 := integral_abs_orbitAverage_sub_le hT hφ hψi m
    have h5 := integral_abs_orbitAverage_sub_le hT hφ hψi n
    have h6 := hN m hm
    have h7 := hN n hn
    rw [hsymm] at h5 h7
    linarith [hsymm (orbitAverage T φ n) (orbitAverage T ψ n)]
  refine ⟨g, hg, ?_, hlim⟩
  -- the limit is invariant
  have hgT : Integrable (fun ω ↦ g (T ω)) μ := hT.integrable_comp_of_integrable hg
  have hle : ∀ n : ℕ, 0 < n → ∫ ω, |g (T ω) - g ω| ∂μ ≤
      2 * ∫ ω, |orbitAverage T φ n ω - g ω| ∂μ + 2 * (∫ ω, |φ ω| ∂μ) * (n : ℝ)⁻¹ := by
    intro n hn
    have hAT : Integrable (fun ω ↦ orbitAverage T φ n (T ω)) μ :=
      hT.integrable_comp_of_integrable (hA n)
    have h1 := htri hgT hAT hg
    have h2 := htri hAT (hA n) hg
    have h3 : ∫ ω, |g (T ω) - orbitAverage T φ n (T ω)| ∂μ =
        ∫ ω, |g ω - orbitAverage T φ n ω| ∂μ :=
      integral_comp_of_preserving hT (f := fun ω ↦ |g ω - orbitAverage T φ n ω|)
        (hg.sub (hA n)).abs.aestronglyMeasurable
    have hφn : Integrable (fun ω ↦ φ (T^[n] ω)) μ :=
      (hT.iterate n).integrable_comp_of_integrable hφ
    have h4 : ∫ ω, |orbitAverage T φ n (T ω) - orbitAverage T φ n ω| ∂μ ≤
        2 * (∫ ω, |φ ω| ∂μ) * (n : ℝ)⁻¹ := by
      have e : ∀ ω, orbitAverage T φ n (T ω) - orbitAverage T φ n ω =
          (n : ℝ)⁻¹ * (φ (T^[n] ω) - φ ω) := fun ω ↦ by
        rw [orbitAverage, orbitAverage, ← mul_sub]
        congr 1
        exact birkhoffSum_apply_sub_birkhoffSum T φ n ω
      calc _ ≤ ∫ ω, (n : ℝ)⁻¹ * (|φ (T^[n] ω)| + |φ ω|) ∂μ := by
            refine integral_mono (hAT.sub (hA n)).abs ((hφn.abs.add hφ.abs).const_mul _) fun ω ↦ ?_
            simp only [e]
            rw [abs_mul, abs_of_nonneg (by positivity)]
            gcongr
            exact abs_sub _ _
        _ = _ := by
            have hφn' : Integrable (fun ω ↦ |φ (T^[n] ω)|) μ := hφn.abs
            have hφ' : Integrable (fun ω ↦ |φ ω|) μ := hφ.abs
            rw [integral_const_mul, integral_add hφn' hφ',
              integral_comp_of_preserving (hT.iterate n) (f := fun ω ↦ |φ ω|)
                hφ.abs.aestronglyMeasurable]
            ring
    rw [h3, hsymm g] at h1
    linarith
  have h0 : ∫ ω, |g (T ω) - g ω| ∂μ ≤ 0 := by
    have hz := (hlim.const_mul 2).add
      ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * ∫ ω, |φ ω| ∂μ))
    rw [mul_zero, mul_zero, add_zero] at hz
    exact ge_of_tendsto hz ((eventually_gt_atTop 0).mono hle)
  have h1 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) (hgT.sub hg).abs).1
    (le_antisymm h0 (integral_nonneg fun _ ↦ abs_nonneg _))
  filter_upwards [h1] with ω hω
  exact sub_eq_zero.1 (abs_eq_zero.1 hω)

end InformationTheory
