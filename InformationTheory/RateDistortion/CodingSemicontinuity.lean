module

public import InformationTheory.RateDistortion.Basic
public import InformationTheory.RateDistortion.CodingCells
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! # The rate of a source near a fidelity

The mutual information is lower semicontinuous for the weak convergence of the joint laws
(`mutualInfoMeasure_le_of_tendsto`): for a bounded continuous `F`, the inequality of Donsker and
Varadhan `∫ F dP + 1 - ∫ exp F d(P_x × P_y) ≤ I(P)` passes to the limit; bounded measurable
functions are approximated in mean by bounded continuous ones, and the functions of finitely many
cells give the mutual information of the cells.

Let the continuous nonnegative distance `d` grow without bound in `y` uniformly for bounded `x`. The
joint laws of a given law of `x` and of bounded evaluation are tight, so that systems of evaluations
at most `v + δ`, for all `δ > 0`, and of mutual information at most `S` have a limit of evaluation
at most `v` and of mutual information at most `S` (`exists_kernel_le_of_forall_pos`). A system of
evaluation less than `v` becomes one of evaluation exactly `v` when the recovered message is
replaced, with a small probability and for bounded `x`, by a remote one
(`exists_kernel_eq_of_le`). Hence the rates at the fidelities `v' ≤ v + δ` are at least the rate at
`v` less `ε` (`exists_pos_le_rateAtFidelity_of_coercive`).

## Main statements

* `InformationTheory.mutualInfoMeasure_le_of_tendsto`
* `InformationTheory.exists_pos_le_rateAtFidelity_of_coercive`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Metric

open scoped ENNReal BoundedContinuousFunction

namespace InformationTheory

section Semicontinuity

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The inequality of Donsker and Varadhan with `log t ≤ t - 1`. -/
theorem integral_add_one_sub_integral_exp_le {P : Measure (α × β)} [IsProbabilityMeasure P]
    {S : ℝ} (hS₀ : 0 ≤ S) (hS : mutualInfoMeasure P ≤ ENNReal.ofReal S) {F : α × β → ℝ}
    (hF : Integrable F P) (hexp : Integrable (fun z ↦ exp (F z)) (P.fst.prod P.snd)) :
    ∫ z, F z ∂P + 1 - ∫ z, exp (F z) ∂(P.fst.prod P.snd) ≤ S := by
  have hfin : klDiv P (P.fst.prod P.snd) ≠ ⊤ := (hS.trans_lt ENNReal.ofReal_lt_top).ne
  have h1 := integral_le_klDiv_add_log_integral_exp hfin hF hexp
  have h2 := log_le_sub_one_of_pos (integral_exp_pos hexp)
  have h3 : (klDiv P (P.fst.prod P.snd)).toReal ≤ S := ENNReal.toReal_le_of_le_ofReal hS₀ hS
  linarith

/-- If `∫ F dP + 1 - ∫ exp F d(P_x × P_y) ≤ S` for every bounded measurable `F`, the mutual
information is at most `S`. -/
theorem mutualInfoMeasure_le_of_forall_bounded {P : Measure (α × β)} [IsProbabilityMeasure P]
    {S : ℝ} (h : ∀ (F : α × β → ℝ) (C : ℝ), Measurable F → (∀ z, |F z| ≤ C) →
      ∫ z, F z ∂P + 1 - ∫ z, exp (F z) ∂(P.fst.prod P.snd) ≤ S) :
    mutualInfoMeasure P ≤ ENNReal.ofReal S := by
  rw [← iSupPartitionMutualInfo_eq]
  refine iSup_le fun k ↦ iSup_le fun l ↦ iSup_le fun f ↦ iSup_le fun g ↦ iSup_le fun hf ↦
    iSup_le fun hg ↦ ENNReal.ofReal_le_ofReal ?_
  have hh := hf.prodMap hg
  let p : Fin k × Fin l → ℝ := cellDist P f g
  let r : Fin k × Fin l → ℝ := fun z ↦
    P.real ((f ⁻¹' {z.1}) ×ˢ Set.univ) * P.real (Set.univ ×ˢ (g ⁻¹' {z.2}))
  have hr : ∀ z, 0 ≤ r z := fun z ↦ mul_nonneg measureReal_nonneg measureReal_nonneg
  have hp : ∀ z, 0 ≤ p z := fun z ↦ measureReal_nonneg
  have hpre : ∀ z, Prod.map f g ⁻¹' {z} = (f ⁻¹' {z.1}) ×ˢ (g ⁻¹' {z.2}) := fun z ↦ by
    ext; simp [Prod.ext_iff]
  have hP : ∀ z, P.real (Prod.map f g ⁻¹' {z}) = p z := fun z ↦ by rw [hpre]; rfl
  have hQ : ∀ z, (P.fst.prod P.snd).real (Prod.map f g ⁻¹' {z}) = r z := fun z ↦ by
    have h2 : (f ⁻¹' {z.1}) ×ˢ (Set.univ : Set β) = Prod.fst ⁻¹' (f ⁻¹' {z.1}) := by ext; simp
    have h3 : (Set.univ : Set α) ×ˢ (g ⁻¹' {z.2}) = Prod.snd ⁻¹' (g ⁻¹' {z.2}) := by ext; simp
    simp only [r]
    rw [hpre, measureReal_prod_prod, h2, h3, measureReal_def, measureReal_def,
      Measure.fst_apply (hf (measurableSet_singleton _)),
      Measure.snd_apply (hg (measurableSet_singleton _))]
    rfl
  have hrp : ∀ z, r z = 0 → p z = 0 := fun z hz ↦ by
    refine le_antisymm ?_ (hp z)
    rcases mul_eq_zero.1 hz with h1 | h1
    · exact h1 ▸ measureReal_mono (Set.prod_mono_right (Set.subset_univ _))
    · exact h1 ▸ measureReal_mono (Set.prod_mono_left (Set.subset_univ _))
  have hpsum : ∑ z, p z = 1 := by
    have h1 := integral_comp_fintype P hh fun _ ↦ 1
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, hP] at h1
    exact h1.symm
  have hrsum : ∑ z, r z = 1 := by
    have h1 := integral_comp_fintype (P.fst.prod P.snd) hh fun _ ↦ 1
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, hQ] at h1
    exact h1.symm
  have hbound : ∀ m : ℕ, partitionMutualInfo P f g ≤ S + exp (-(m : ℝ)) := fun m ↦ by
    let H : Fin k × Fin l → ℝ := fun z ↦ if p z = 0 then -(m : ℝ) else log (p z / r z)
    have h1 := h (fun z ↦ H (Prod.map f g z)) (∑ z, |H z|)
      ((measurable_of_finite H).comp hh) fun z ↦
        Finset.single_le_sum (f := fun z ↦ |H z|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)
    rw [integral_comp_fintype P hh H,
      integral_comp_fintype (P.fst.prod P.snd) hh fun z ↦ exp (H z)] at h1
    simp only [hP, hQ] at h1
    have h2 : ∑ z, p z * H z = partitionMutualInfo P f g := by
      rw [partitionMutualInfo_eq_sum P hf hg]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases hz : p z = 0
      · rw [hz, zero_mul]
        change _ = p z * _
        rw [hz, zero_mul]
      · simp only [H, hz, ite_false]
        rfl
    have h3 : ∑ z, r z * exp (H z) ≤ exp (-(m : ℝ)) + 1 := by
      calc ∑ z, r z * exp (H z) ≤ ∑ z, (r z * exp (-(m : ℝ)) + p z) := by
            refine Finset.sum_le_sum fun z _ ↦ ?_
            by_cases hz : p z = 0
            · simp [H, hz]
            · have hrz : r z ≠ 0 := fun h0 ↦ hz (hrp z h0)
              simp only [H, hz, ite_false]
              rw [exp_log (div_pos ((hp z).lt_of_ne' hz) ((hr z).lt_of_ne' hrz)),
                mul_div_cancel₀ _ hrz]
              have := mul_nonneg (hr z) (exp_pos (-(m : ℝ))).le
              linarith
        _ = exp (-(m : ℝ)) + 1 := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, hrsum, hpsum, one_mul]
    rw [h2] at h1
    linarith
  have hlim : Tendsto (fun m : ℕ ↦ S + exp (-(m : ℝ))) atTop (𝓝 (S + 0)) :=
    (tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_add S
  rw [add_zero] at hlim
  exact ge_of_tendsto' hlim hbound

variable [TopologicalSpace α] [TopologicalSpace β] [BorelSpace α] [BorelSpace β]
  [PolishSpace α] [PolishSpace β]

/-- **The mutual information is lower semicontinuous** for the weak convergence of the joint
laws. -/
theorem mutualInfoMeasure_le_of_tendsto {ι : Type*} {L : Filter ι} [L.NeBot]
    {P : ι → ProbabilityMeasure (α × β)} {P₀ : ProbabilityMeasure (α × β)}
    (hP : Tendsto P L (𝓝 P₀)) {S : ℝ} (hS₀ : 0 ≤ S)
    (hS : ∀ i, mutualInfoMeasure (P i : Measure (α × β)) ≤ ENNReal.ofReal S) :
    mutualInfoMeasure (P₀ : Measure (α × β)) ≤ ENNReal.ofReal S := by
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable α
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable β
  -- the products of the marginals converge
  let m₁ : ProbabilityMeasure (α × β) → ProbabilityMeasure α := fun Q ↦
    Q.map Prod.fst
  let m₂ : ProbabilityMeasure (α × β) → ProbabilityMeasure β := fun Q ↦
    Q.map Prod.snd
  have hm : Tendsto (fun i ↦ (m₁ (P i)).prod (m₂ (P i))) L (𝓝 ((m₁ P₀).prod (m₂ P₀))) := by
    have h1 : Tendsto (fun i ↦ m₁ (P i)) L (𝓝 (m₁ P₀)) :=
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hP continuous_fst
    have h2 : Tendsto (fun i ↦ m₂ (P i)) L (𝓝 (m₂ P₀)) :=
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hP continuous_snd
    exact (ProbabilityMeasure.continuous_prod.tendsto (m₁ P₀, m₂ P₀)).comp (h1.prodMk_nhds h2)
  have hmm : ∀ Q : ProbabilityMeasure (α × β), (((m₁ Q).prod (m₂ Q) : ProbabilityMeasure (α × β)) :
      Measure (α × β)) = (Q : Measure (α × β)).fst.prod (Q : Measure (α × β)).snd := fun Q ↦ rfl
  -- bounded continuous functions
  have hcont : ∀ G : α × β →ᵇ ℝ, ∫ z, G z ∂(P₀ : Measure (α × β)) + 1 -
      ∫ z, exp (G z) ∂((P₀ : Measure (α × β)).fst.prod (P₀ : Measure (α × β)).snd) ≤ S := by
    intro G
    let E : α × β →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun z ↦ exp (G z))
      (continuous_exp.comp G.continuous) (exp ‖G‖) fun z ↦ by
        rw [Real.norm_of_nonneg (exp_pos _).le]
        exact exp_le_exp.2 ((le_abs_self _).trans (G.norm_coe_le_norm z))
    have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hP) G
    have h2 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hm) E
    simp only [hmm] at h2
    refine le_of_tendsto' ((h1.add_const 1).sub h2) fun i ↦ ?_
    exact integral_add_one_sub_integral_exp_le hS₀ (hS i) (G.integrable _) (E.integrable _)
  -- bounded measurable functions
  refine mutualInfoMeasure_le_of_forall_bounded fun F C hF hC ↦ ?_
  set Q := (P₀ : Measure (α × β)).fst.prod (P₀ : Measure (α × β)).snd with hQ
  have hC0 : 0 ≤ C := by
    obtain ⟨z⟩ : Nonempty (α × β) := (P₀ : Measure (α × β)).nonempty_of_neZero
    exact (abs_nonneg _).trans (hC z)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hFi : ∀ (μ : Measure (α × β)) [IsFiniteMeasure μ], Integrable F μ := fun μ _ ↦
    Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ hC)
  have hFe : Integrable (fun z ↦ exp (F z)) Q :=
    Integrable.of_bound (measurable_exp.comp hF).aestronglyMeasurable (exp C)
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (exp_pos _).le]
        exact exp_le_exp.2 ((le_abs_self _).trans (hC z)))
  obtain ⟨G₀, hG₀, hG₀i⟩ :=
    (hFi ((P₀ : Measure (α × β)) + Q)).exists_boundedContinuous_integral_sub_le
      (ε := ε / (1 + exp C)) (by positivity)
  -- the approximation, cut at the bound of `F`
  let G : α × β →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z ↦ max (-C) (min (G₀ z) C)) (continuous_const.max (G₀.continuous.min continuous_const))
    C fun z ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hGC : ∀ z, |G z| ≤ C := fun z ↦ by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hFG : ∀ z, |F z - G z| ≤ ‖F z - G₀ z‖ := fun z ↦ by
    have h1 := abs_le.1 (hC z)
    have h2 : F z = max (-C) (min (F z) C) := by rw [min_eq_left h1.2, max_eq_right h1.1]
    have h3 : |max (-C) (min (F z) C) - max (-C) (min (G₀ z) C)| ≤ |F z - G₀ z| := by
      refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
      rw [sub_self, abs_zero]
      refine max_le (abs_nonneg _) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
      rw [sub_self, abs_zero]
      exact max_le le_rfl (abs_nonneg _)
    rw [← h2] at h3
    exact h3
  have hdi : ∀ (μ : Measure (α × β)) [IsFiniteMeasure μ],
      Integrable (fun z ↦ |F z - G z|) μ := fun μ _ ↦ ((hFi μ).sub (G.integrable μ)).abs
  have hd : ∫ z, |F z - G z| ∂(P₀ : Measure (α × β)) + ∫ z, |F z - G z| ∂Q ≤
      ε / (1 + exp C) := by
    rw [← integral_add_measure (hdi _) (hdi _)]
    exact (integral_mono (hdi _) ((hFi _).sub hG₀i).norm hFG).trans hG₀
  have hexpLip : ∀ z, |exp (F z) - exp (G z)| ≤ exp C * |F z - G z| := fun z ↦ by
    have key : ∀ s t : ℝ, s ≤ C → t ≤ s → |exp s - exp t| ≤ exp C * |s - t| := fun s t hs hst ↦ by
      rw [abs_of_nonneg (sub_nonneg.2 (exp_le_exp.2 hst)), abs_of_nonneg (sub_nonneg.2 hst)]
      have h1 := add_one_le_exp (t - s)
      have h2 : exp t = exp s * exp (t - s) := by rw [← exp_add]; ring_nf
      have h3 : exp s - exp t ≤ exp s * (s - t) := by
        rw [h2]; nlinarith [exp_pos s]
      exact h3.trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 hs) (sub_nonneg.2 hst))
    rcases le_total (G z) (F z) with h | h
    · exact key _ _ ((le_abs_self _).trans (hC z)) h
    · rw [abs_sub_comm, abs_sub_comm (F z)]
      exact key _ _ ((le_abs_self _).trans (hGC z)) h
  have hGe : Integrable (fun z ↦ exp (G z)) Q :=
    Integrable.of_bound (measurable_exp.comp G.continuous.measurable).aestronglyMeasurable (exp C)
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (exp_pos _).le]
        exact exp_le_exp.2 ((le_abs_self _).trans (hGC z)))
  have h1 : ∫ z, F z ∂(P₀ : Measure (α × β)) ≤ ∫ z, G z ∂(P₀ : Measure (α × β)) +
      ∫ z, |F z - G z| ∂(P₀ : Measure (α × β)) := by
    rw [← integral_add (G.integrable _) (hdi _)]
    exact integral_mono (hFi _) ((G.integrable _).add (hdi _)) fun z ↦ by
      change F z ≤ G z + |F z - G z|
      linarith [le_abs_self (F z - G z)]
  have h2 : ∫ z, exp (G z) ∂Q ≤ ∫ z, exp (F z) ∂Q + exp C * ∫ z, |F z - G z| ∂Q := by
    rw [← integral_const_mul, ← integral_add hFe ((hdi _).const_mul _)]
    exact integral_mono hGe (hFe.add ((hdi _).const_mul _)) fun z ↦ by
      change exp (G z) ≤ exp (F z) + exp C * |F z - G z|
      linarith [hexpLip z, neg_abs_le (exp (F z) - exp (G z))]
  have h3 := hcont G
  have h4 : 0 ≤ ∫ z, |F z - G z| ∂(P₀ : Measure (α × β)) := integral_nonneg fun _ ↦ abs_nonneg _
  have h5 : 0 ≤ ∫ z, |F z - G z| ∂Q := integral_nonneg fun _ ↦ abs_nonneg _
  have h6 : (1 + exp C) * (∫ z, |F z - G z| ∂(P₀ : Measure (α × β)) + ∫ z, |F z - G z| ∂Q) ≤ ε := by
    rw [le_div_iff₀ (by positivity)] at hd
    linarith
  have h7 := exp_pos C
  nlinarith [mul_nonneg h7.le h4]

end Semicontinuity

section Coercive

variable {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] {d : ℝ → ℝ → ℝ} {v : ℝ}

/-- For a coercive distance, systems of mutual information at most `S` and of evaluations at most
`v + δ`, for every `δ > 0`, have a limit of mutual information at most `S` and of evaluation at most
`v`. -/
theorem exists_kernel_le_of_forall_pos (hd : Continuous (Function.uncurry d))
    (hd₀ : ∀ x y, 0 ≤ d x y)
    (hcoer : ∀ B K : ℝ, ∃ r, ∀ x y, |x| ≤ B → r ≤ |y| → K ≤ d x y) {S : ℝ} (hS₀ : 0 ≤ S)
    (h : ∀ δ > 0, ∃ κ : Kernel ℝ ℝ, IsMarkovKernel κ ∧
      Integrable (fun z ↦ d z.1 z.2) (μ₀ ⊗ₘ κ) ∧ ∫ z, d z.1 z.2 ∂(μ₀ ⊗ₘ κ) ≤ v + δ ∧
      mutualInfoMeasure (μ₀ ⊗ₘ κ) ≤ ENNReal.ofReal S) :
    ∃ κ : Kernel ℝ ℝ, IsMarkovKernel κ ∧ Integrable (fun z ↦ d z.1 z.2) (μ₀ ⊗ₘ κ) ∧
      ∫ z, d z.1 z.2 ∂(μ₀ ⊗ₘ κ) ≤ v ∧ mutualInfoMeasure (μ₀ ⊗ₘ κ) ≤ ENNReal.ofReal S := by
  have hdm : Measurable fun z : ℝ × ℝ ↦ d z.1 z.2 := hd.measurable
  choose κ hκM hκi hκv hκI using fun k : ℕ ↦ h (1 / ((k : ℝ) + 1)) (by positivity)
  let P : ℕ → ProbabilityMeasure (ℝ × ℝ) := fun k ↦ ⟨μ₀ ⊗ₘ κ k, inferInstance⟩
  have hv1 : ∀ k, ∫ z, d z.1 z.2 ∂(μ₀ ⊗ₘ κ k) ≤ v + 1 := fun k ↦ by
    refine (hκv k).trans ?_
    have : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    linarith
  have hv0 : 0 ≤ v + 1 := (integral_nonneg fun _ ↦ hd₀ _ _).trans (hv1 0)
  -- the joint laws are tight
  have htight : IsTightMeasureSet
      {((μ : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ)) | μ ∈ Set.range P} := by
    refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε hε ↦ ?_
    obtain ⟨e, he0, heε⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal e ≤ ε := by
      rcases eq_or_ne ε ⊤ with h1 | h1
      · exact ⟨1, one_pos, h1 ▸ le_top⟩
      · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' h1, ENNReal.ofReal_toReal_le⟩
    obtain ⟨B, hB⟩ := ((tendsto_setIntegral_compl_closedBall (ν := μ₀) measurable_id 0
      (integrable_const (1 : ℝ))).eventually (ge_mem_nhds (by positivity : 0 < e / 2))).exists
    have hB' : μ₀.real (closedBall (0 : ℝ) B)ᶜ ≤ e / 2 := by simpa using hB
    obtain ⟨r, hr⟩ := hcoer B (2 * (v + 1) / e + 1)
    have hK0 : 0 < 2 * (v + 1) / e + 1 := by positivity
    refine ⟨closedBall 0 B ×ˢ closedBall 0 r,
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _), ?_⟩
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    change (μ₀ ⊗ₘ κ k) _ ≤ ε
    refine le_trans ?_ heε
    rw [← ENNReal.ofReal_toReal (measure_ne_top (μ₀ ⊗ₘ κ k) _), ← measureReal_def]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (closedBall (0 : ℝ) B ×ˢ closedBall (0 : ℝ) r)ᶜ ⊆
        Prod.fst ⁻¹' (closedBall (0 : ℝ) B)ᶜ ∪
          {z : ℝ × ℝ | 2 * (v + 1) / e + 1 ≤ d z.1 z.2} := fun z hz ↦ by
      by_cases hz1 : z.1 ∈ closedBall (0 : ℝ) B
      · right
        have hz2 : z.2 ∉ closedBall (0 : ℝ) r := fun h2 ↦ hz ⟨hz1, h2⟩
        rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hz1 hz2
        exact hr _ _ hz1 (not_le.1 hz2).le
      · exact Or.inl hz1
    have h2 : (μ₀ ⊗ₘ κ k).real (Prod.fst ⁻¹' (closedBall (0 : ℝ) B)ᶜ) ≤ e / 2 := by
      refine le_trans (le_of_eq ?_) hB'
      rw [measureReal_def, ← Measure.fst_apply measurableSet_closedBall.compl,
        Measure.fst_compProd, measureReal_def]
    have h3 : (μ₀ ⊗ₘ κ k).real {z : ℝ × ℝ | 2 * (v + 1) / e + 1 ≤ d z.1 z.2} ≤ e / 2 := by
      have h4 := mul_meas_ge_le_integral_of_nonneg
        (f := fun z : ℝ × ℝ ↦ d z.1 z.2) (ae_of_all _ fun z ↦ hd₀ z.1 z.2) (hκi k)
        (2 * (v + 1) / e + 1)
      have h5 := h4.trans (hv1 k)
      have h6 : 2 * (v + 1) / e * (e / 2) = v + 1 := by field_simp
      by_contra hcon
      rw [not_le] at hcon
      have h7 := mul_lt_mul_of_pos_left hcon hK0
      nlinarith
    calc _ ≤ _ := measureReal_mono h1
      _ ≤ _ := measureReal_union_le _ _
      _ ≤ e := by linarith
  -- a limit along an ultrafilter
  have hcomp := isCompact_closure_of_isTightMeasureSet htight
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  obtain ⟨P₀, -, hP₀⟩ := hcomp.ultrafilter_le_nhds (U.map P) (by
    rw [le_principal_iff]
    exact Filter.Eventually.of_forall (f := (U : Filter ℕ)) (p := fun k ↦ P k ∈ closure _)
      fun k ↦ subset_closure ⟨k, rfl⟩)
  have hlim : Tendsto P U (𝓝 P₀) := hP₀
  -- its first marginal
  have hfst : (P₀ : Measure (ℝ × ℝ)).fst = μ₀ := by
    have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim
      (continuous_fst (X := ℝ) (Y := ℝ))
    have h2 : ∀ k, (P k).map (Prod.fst : ℝ × ℝ → ℝ) =
        (⟨μ₀, inferInstance⟩ : ProbabilityMeasure ℝ) := fun k ↦
      Subtype.ext (Measure.fst_compProd μ₀ (κ k))
    simp only [h2] at h1
    exact congrArg (fun Q : ProbabilityMeasure ℝ ↦ (Q : Measure ℝ))
      (tendsto_nhds_unique h1 tendsto_const_nhds)
  have hdis : μ₀ ⊗ₘ (P₀ : Measure (ℝ × ℝ)).condKernel = P₀ := by
    conv_lhs => rw [← hfst]
    exact Measure.disintegrate _ _
  -- its evaluation
  have hcut : ∀ m : ℕ, ∫ z, min (d z.1 z.2) m ∂(P₀ : Measure (ℝ × ℝ)) ≤ v := fun m ↦ by
    let G : ℝ × ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun z ↦ min (d z.1 z.2) m) (hd.min continuous_const) m fun z ↦ by
        rw [Real.norm_of_nonneg (le_min (hd₀ _ _) (Nat.cast_nonneg _))]
        exact min_le_right _ _
    have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim) G
    have h2 : Tendsto (fun k : ℕ ↦ v + 1 / ((k : ℝ) + 1)) U (𝓝 (v + 0)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hU).const_add v
    rw [add_zero] at h2
    refine le_of_tendsto_of_tendsto' h1 h2 fun k ↦ ?_
    exact (integral_mono (G.integrable _) (hκi k) fun z ↦ min_le_left _ _).trans (hκv k)
  have hlint : ∫⁻ z, ENNReal.ofReal (d z.1 z.2) ∂(P₀ : Measure (ℝ × ℝ)) ≤ ENNReal.ofReal v := by
    have h1 : Tendsto (fun m : ℕ ↦ ∫⁻ z, ENNReal.ofReal (min (d z.1 z.2) m)
        ∂(P₀ : Measure (ℝ × ℝ))) atTop
          (𝓝 (∫⁻ z, ENNReal.ofReal (d z.1 z.2) ∂(P₀ : Measure (ℝ × ℝ)))) := by
      refine lintegral_tendsto_of_tendsto_of_monotone
        (fun m ↦ (hdm.min measurable_const).ennreal_ofReal.aemeasurable)
        (ae_of_all _ fun z m m' hm ↦ ENNReal.ofReal_le_ofReal
          (min_le_min_left _ (by exact_mod_cast hm))) (ae_of_all _ fun z ↦ ?_)
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨m₀, hm₀⟩ := exists_nat_ge (d z.1 z.2)
      filter_upwards [eventually_ge_atTop m₀] with m hm
      rw [min_eq_left (hm₀.trans (by exact_mod_cast hm))]
    refine le_of_tendsto' h1 fun m ↦ ?_
    have h2 : Integrable (fun z : ℝ × ℝ ↦ min (d z.1 z.2) m) (P₀ : Measure (ℝ × ℝ)) :=
      Integrable.of_bound (hdm.min measurable_const).aestronglyMeasurable m
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg (le_min (hd₀ _ _) (Nat.cast_nonneg _))]
          exact min_le_right _ _)
    rw [← ofReal_integral_eq_lintegral_ofReal h2
      (ae_of_all _ fun z ↦ le_min (hd₀ _ _) (Nat.cast_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (hcut m)
  have hv : 0 ≤ v := by
    have h1 := hcut 0
    have h2 : ∫ z, min (d z.1 z.2) ((0 : ℕ) : ℝ) ∂(P₀ : Measure (ℝ × ℝ)) = 0 := by
      simp [min_eq_right (hd₀ _ _)]
    rwa [h2] at h1
  have hint : Integrable (fun z ↦ d z.1 z.2) (P₀ : Measure (ℝ × ℝ)) := by
    refine ⟨hdm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z ↦ hd₀ _ _)]
    exact hlint.trans_lt ENNReal.ofReal_lt_top
  refine ⟨(P₀ : Measure (ℝ × ℝ)).condKernel, inferInstance, ?_, ?_, ?_⟩
  · rw [hdis]; exact hint
  · rw [hdis, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z ↦ hd₀ _ _)
      hdm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hv hlint
  · rw [hdis]
    exact mutualInfoMeasure_le_of_tendsto hlim hS₀ hκI

/-- For a coercive distance, a system of evaluation at most `v` can be changed into one of
evaluation exactly `v`, at an arbitrarily small cost in the mutual information. -/
theorem exists_kernel_eq_of_le (hd : Continuous (Function.uncurry d)) (hd₀ : ∀ x y, 0 ≤ d x y)
    (hcoer : ∀ B K : ℝ, ∃ r, ∀ x y, |x| ≤ B → r ≤ |y| → K ≤ d x y) {κ : Kernel ℝ ℝ}
    [IsMarkovKernel κ] (hκ : Integrable (fun z ↦ d z.1 z.2) (μ₀ ⊗ₘ κ))
    (hv : ∫ z, d z.1 z.2 ∂(μ₀ ⊗ₘ κ) ≤ v) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ' : Kernel ℝ ℝ, IsMarkovKernel κ' ∧ Integrable (fun z ↦ d z.1 z.2) (μ₀ ⊗ₘ κ') ∧
      ∫ z, d z.1 z.2 ∂(μ₀ ⊗ₘ κ') = v ∧
      mutualInfoMeasure (μ₀ ⊗ₘ κ') ≤ mutualInfoMeasure (μ₀ ⊗ₘ κ) + ENNReal.ofReal ε := by
  classical
  rcases hv.eq_or_lt with hv | hv
  · exact ⟨κ, inferInstance, hκ, hv, le_self_add⟩
  have hdm : Measurable fun z : ℝ × ℝ ↦ d z.1 z.2 := hd.measurable
  set v₀ := ∫ z, d z.1 z.2 ∂(μ₀ ⊗ₘ κ) with hv₀
  have hv₀0 : 0 ≤ v₀ := integral_nonneg fun _ ↦ hd₀ _ _
  let D : ℝ → ℝ := fun x ↦ ∫ y, d x y ∂(κ x)
  have hD₀ : ∀ x, 0 ≤ D x := fun x ↦ integral_nonneg fun _ ↦ hd₀ _ _
  have hDi : Integrable D μ₀ :=
    ((Measure.integrable_compProd_iff hdm.aestronglyMeasurable).1 hκ).2.congr
      (ae_of_all _ fun x ↦ integral_congr_ae (ae_of_all _ fun y ↦ Real.norm_of_nonneg (hd₀ x y)))
  have hDv : ∫ x, D x ∂μ₀ = v₀ := (Measure.integral_compProd hκ).symm
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ log (1 / (1 - θ)) ≤ ε := by
    refine ⟨1 - exp (-ε), ?_, by linarith [exp_pos (-ε)], ?_⟩
    · have : exp (-ε) < 1 := by rw [exp_lt_one_iff]; linarith
      linarith
    · rw [sub_sub_cancel, one_div, log_inv, log_exp, neg_neg]
  -- a bounded set of messages of probability at least `1/2`
  obtain ⟨B, hB⟩ := ((tendsto_setIntegral_compl_closedBall (ν := μ₀) measurable_id 0
    (integrable_const (1 : ℝ))).eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have hSm : MeasurableSet (closedBall (0 : ℝ) B) := measurableSet_closedBall
  have hB' : 1 / 2 ≤ μ₀.real (closedBall (0 : ℝ) B) := by
    have h1 : μ₀.real (closedBall (0 : ℝ) B)ᶜ ≤ 1 / 2 := by simpa using hB
    rw [probReal_compl_eq_one_sub hSm] at h1
    linarith
  set S := closedBall (0 : ℝ) B with hS
  -- a remote message
  let K : ℝ := 2 * (v₀ + (v - v₀) / θ)
  have hvθ : 0 < (v - v₀) / θ := div_pos (by linarith) hθ₀
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨r, hr⟩ := hcoer B K
  let y₁ : ℝ := |r|
  have hy₁ : ∀ x ∈ S, K ≤ d x y₁ := fun x hx ↦ by
    rw [hS, mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx
    exact hr x y₁ hx (by simp only [y₁, abs_abs]; exact le_abs_self r)
  have hd1 : Measurable fun x ↦ d x y₁ := (hd.comp (Continuous.prodMk_left y₁)).measurable
  have hSi : IntegrableOn (fun x ↦ d x y₁) S μ₀ :=
    (hd.comp (Continuous.prodMk_left y₁)).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  let G : ℝ := ∫ x in S, d x y₁ ∂μ₀ - ∫ x in S, D x ∂μ₀
  have hG : (v - v₀) / θ ≤ G := by
    have h1 : K * μ₀.real S ≤ ∫ x in S, d x y₁ ∂μ₀ := by
      have h2 := setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hSi hSm hy₁
      rw [setIntegral_const, smul_eq_mul] at h2
      linarith
    have h2 : ∫ x in S, D x ∂μ₀ ≤ v₀ := hDv ▸ setIntegral_le_integral hDi (ae_of_all _ hD₀)
    have h3 : K * (1 / 2) ≤ K * μ₀.real S := mul_le_mul_of_nonneg_left hB' hK0
    have h4 : K * (1 / 2) = v₀ + (v - v₀) / θ := by simp only [K]; ring
    simp only [G]
    linarith
  have hG0 : 0 < G := hvθ.trans_le hG
  let s : ℝ := (v - v₀) / G
  have hs0 : 0 < s := div_pos (by linarith) hG0
  have hsθ : s ≤ θ := by
    rw [div_le_iff₀ hθ₀] at hG
    rw [div_le_iff₀ hG0]; linarith
  have hs1 : s < 1 := hsθ.trans_lt hθ₁
  let w : ℝ → ℝ := S.indicator fun _ ↦ s
  have hw : Measurable w := measurable_const.indicator hSm
  have hwin : ∀ x ∈ S, w x = s := fun x hx ↦ Set.indicator_of_mem hx _
  have hwout : ∀ x ∉ S, w x = 0 := fun x hx ↦ Set.indicator_of_notMem hx _
  have hw₀ : ∀ x, 0 ≤ w x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ hs0.le) x
  have hw₁ : ∀ x, w x ≤ 1 := fun x ↦ Set.indicator_le' (fun _ _ ↦ hs1.le) (fun _ _ ↦ zero_le_one) x
  have hM := isMarkovKernel_replaceKernel κ hw hw₀ hw₁ y₁
  have hls : 0 ≤ log (1 / (1 - s)) :=
    log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  -- the average distance for each message
  have hκx : ∀ᵐ x ∂μ₀, Integrable (fun y ↦ d x y) (κ x) :=
    ((Measure.integrable_compProd_iff hdm.aestronglyMeasurable).1 hκ).1
  have hdir : ∀ x, Integrable (fun y ↦ d x y) (ENNReal.ofReal (w x) • Measure.dirac y₁) :=
    fun x ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hx1 : ∀ᵐ x ∂μ₀, Integrable (fun y ↦ d x y) (replaceKernel κ hw y₁ x) := by
    filter_upwards [hκx] with x hx
    rw [replaceKernel_apply]
    exact (hdir x).add_measure (hx.smul_measure ENNReal.ofReal_ne_top)
  have hx2 : ∀ᵐ x ∂μ₀, ∫ y, d x y ∂(replaceKernel κ hw y₁ x) =
      w x * d x y₁ + (1 - w x) * D x := by
    filter_upwards [hκx] with x hx
    rw [replaceKernel_apply, integral_add_measure (hdir x)
      (hx.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
      integral_dirac, ENNReal.toReal_ofReal (hw₀ x),
      ENNReal.toReal_ofReal (by linarith [hw₁ x]), smul_eq_mul, smul_eq_mul]
  have he : (fun x ↦ w x * d x y₁ + (1 - w x) * D x) =
      fun x ↦ D x + s * (S.indicator (fun x ↦ d x y₁) x - S.indicator D x) := by
    ext x
    by_cases hx : x ∈ S
    · rw [hwin x hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx]; ring
    · rw [hwout x hx, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; ring
  have hSi' : Integrable (S.indicator fun x ↦ d x y₁) μ₀ := (integrable_indicator_iff hSm).2 hSi
  have hSD : Integrable (S.indicator D) μ₀ := hDi.indicator hSm
  have hmi : Integrable (fun x ↦ w x * d x y₁ + (1 - w x) * D x) μ₀ := by
    rw [he]
    exact hDi.add ((hSi'.sub hSD).const_mul s)
  have hint : Integrable (fun z ↦ d z.1 z.2) (μ₀ ⊗ₘ replaceKernel κ hw y₁) := by
    rw [Measure.integrable_compProd_iff hdm.aestronglyMeasurable]
    refine ⟨hx1, hmi.congr ?_⟩
    filter_upwards [hx2] with x hx
    rw [← hx]
    exact integral_congr_ae (ae_of_all _ fun y ↦ (Real.norm_of_nonneg (hd₀ x y)).symm)
  refine ⟨replaceKernel κ hw y₁, hM, hint, ?_, ?_⟩
  · rw [Measure.integral_compProd hint, integral_congr_ae hx2, he]
    have e1 := integral_add hDi ((hSi'.sub hSD).const_mul s)
    have e2 := integral_sub hSi' hSD
    simp only [Pi.sub_apply] at e1
    rw [e1, integral_const_mul, e2, hDv, integral_indicator hSm, integral_indicator hSm]
    change v₀ + (v - v₀) / G * G = v
    rw [div_mul_cancel₀ _ hG0.ne']
    ring
  · refine (mutualInfoMeasure_replaceKernel_le μ₀ κ hw hw₀ hw₁ y₁ hs0 hs1
      (g := fun _ ↦ log (1 / (1 - s))) (integrable_const _) (fun x ↦ ?_) fun x ↦ ?_).trans ?_
    · by_cases hx : x ∈ S
      · rwa [hwin x hx, div_self hs0.ne', log_one]
      · rwa [hwout x hx, zero_div, log_zero]
    · by_cases hx : x ∈ S
      · rwa [hwin x hx, div_self (by linarith), log_one]
      · rw [hwout x hx, sub_zero]
    · gcongr
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      refine le_trans (log_le_log (by apply div_pos one_pos; linarith) ?_) hθ
      exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- **The rate near a fidelity.** For a coercive distance, if the rate at the fidelity `v` is at
least `r`, then for every `ε > 0` the rates at all the fidelities at most `v + δ` are at least
`r - ε`, for some `δ > 0`. -/
theorem exists_pos_le_rateAtFidelity_of_coercive (hd : Continuous (Function.uncurry d))
    (hd₀ : ∀ x y, 0 ≤ d x y)
    (hcoer : ∀ B K : ℝ, ∃ r, ∀ x y, |x| ≤ B → r ≤ |y| → K ≤ d x y) {r : ℝ}
    (hr : ENNReal.ofReal r ≤ rateAtFidelity μ₀ d v) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ v' ≤ v + δ, ENNReal.ofReal (r - ε) ≤ rateAtFidelity μ₀ d v' := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ δ > 0, ∃ κ : Kernel ℝ ℝ, IsMarkovKernel κ ∧
      Integrable (fun z ↦ d z.1 z.2) (μ₀ ⊗ₘ κ) ∧ ∫ z, d z.1 z.2 ∂(μ₀ ⊗ₘ κ) ≤ v + δ ∧
      mutualInfoMeasure (μ₀ ⊗ₘ κ) < ENNReal.ofReal (r - ε) := fun δ hδ ↦ by
    obtain ⟨v', hv', h2⟩ := hcon δ hδ
    simp only [rateAtFidelity, iInf_lt_iff] at h2
    obtain ⟨κ, hκM, hκi, hκv, hκI⟩ := h2
    exact ⟨κ, hκM, hκi, hκv.trans_le hv', hκI⟩
  have hS₀ : 0 < r - ε := by
    obtain ⟨κ, -, -, -, h2⟩ := h1 1 one_pos
    exact ENNReal.ofReal_pos.1 (pos_of_gt h2)
  obtain ⟨κ, hκM, hκi, hκv, hκI⟩ := exists_kernel_le_of_forall_pos hd hd₀ hcoer hS₀.le
    fun δ hδ ↦ by
      obtain ⟨κ, h2, h3, h4, h5⟩ := h1 δ hδ
      exact ⟨κ, h2, h3, h4, h5.le⟩
  obtain ⟨κ', hκM', hκi', hκv', hκI'⟩ := exists_kernel_eq_of_le hd hd₀ hcoer hκi hκv
    (half_pos hε)
  have h2 : rateAtFidelity μ₀ d v ≤ mutualInfoMeasure (μ₀ ⊗ₘ κ') :=
    iInf_le_of_le κ' (iInf_le_of_le hκM' (iInf_le_of_le hκi' (iInf_le_of_le hκv' le_rfl)))
  have h3 : ENNReal.ofReal r ≤ ENNReal.ofReal (r - ε + ε / 2) := by
    refine hr.trans (h2.trans (hκI'.trans ?_))
    rw [ENNReal.ofReal_add hS₀.le (half_pos hε).le]
    gcongr
  rw [ENNReal.ofReal_le_ofReal_iff (by linarith)] at h3
  linarith

end Coercive

end InformationTheory
