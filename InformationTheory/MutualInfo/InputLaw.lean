module

public import InformationTheory.Entropy.Properties
public import InformationTheory.MutualInfo.Partition
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! # Small changes of the input law

For a channel `κ` and a finite division of the two spaces into cells, the mutual information of the
cells is a continuous function of the probabilities of the cells. The mutual information being the
least upper bound over the divisions, a value `a` below the mutual information of `μ ⊗ₘ κ` is still
below it after a small change of the input law `μ`:

* a small weight given to one letter `x₀`, which lowers the mean of a cost below any bound that it
  meets if the cost of `x₀` is below the bound;
* the conditioning on a large event, which can make several functions of the input bounded while the
  mean of an integrable cost hardly changes.

## Main statements

* `InformationTheory.exists_input_mean_lt`
* `InformationTheory.exists_input_cond`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal

namespace InformationTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

private theorem mutualInfo_eq_entropy_add_sub {α β : Type*} [Fintype α] [Fintype β]
    {p : α × β → ℝ} (hp : ∀ z, 0 ≤ p z) :
    mutualInfo p = entropy (marginalFst p) + entropy (marginalSnd p) - entropy p := by
  rw [mutualInfo, condEntropy_eq_entropy_sub (p := swapDist p) fun z ↦ hp _, entropy_swapDist,
    marginalFst_swapDist]
  ring

/-- The mutual information of the cells is a continuous function of their probabilities. -/
theorem tendsto_partitionMutualInfo {ι : Type*} {F : Filter ι} {P : ι → Measure (X × Y)}
    {Q : Measure (X × Y)} {k l : ℕ} {f : X → Fin k} {g : Y → Fin l}
    (h : ∀ z, Tendsto (fun t ↦ cellDist (P t) f g z) F (𝓝 (cellDist Q f g z))) :
    Tendsto (fun t ↦ partitionMutualInfo (P t) f g) F (𝓝 (partitionMutualInfo Q f g)) := by
  have hnn : ∀ (P : Measure (X × Y)) z, 0 ≤ cellDist P f g z := fun P z ↦ measureReal_nonneg
  simp only [partitionMutualInfo, mutualInfo_eq_entropy_add_sub (hnn _)]
  have hent : ∀ {κ : Type} [Fintype κ] {A : ι → κ → ℝ} {B : κ → ℝ},
      (∀ i, Tendsto (fun t ↦ A t i) F (𝓝 (B i))) →
      Tendsto (fun t ↦ entropy (A t)) F (𝓝 (entropy B)) := fun h ↦
    tendsto_finsetSum _ fun i _ ↦ (continuous_negMulLog.tendsto _).comp (h i)
  exact ((hent fun i ↦ tendsto_finsetSum _ fun j _ ↦ h (i, j)).add
    (hent fun j ↦ tendsto_finsetSum _ fun i _ ↦ h (i, j))).sub (hent h)

/-- If the probabilities of all products of measurable sets converge, a value below the mutual
information of the limit is eventually below the mutual information. -/
theorem eventually_lt_mutualInfoMeasure {ι : Type*} {F : Filter ι} {P : ι → Measure (X × Y)}
    {Q : Measure (X × Y)} [IsProbabilityMeasure Q] (hP : ∀ᶠ t in F, IsProbabilityMeasure (P t))
    (h : ∀ s t, MeasurableSet s → MeasurableSet t →
      Tendsto (fun i ↦ (P i).real (s ×ˢ t)) F (𝓝 (Q.real (s ×ˢ t))))
    {a : ℝ≥0∞} (ha : a < mutualInfoMeasure Q) : ∀ᶠ t in F, a < mutualInfoMeasure (P t) := by
  rw [← iSupPartitionMutualInfo_eq, iSupPartitionMutualInfo] at ha
  simp only [lt_iSup_iff] at ha
  obtain ⟨k, l, f, g, hf, hg, ha⟩ := ha
  have h1 : Tendsto (fun t ↦ ENNReal.ofReal (partitionMutualInfo (P t) f g)) F
      (𝓝 (ENNReal.ofReal (partitionMutualInfo Q f g))) :=
    ENNReal.tendsto_ofReal (tendsto_partitionMutualInfo fun z ↦
      h _ _ (hf (measurableSet_singleton z.1)) (hg (measurableSet_singleton z.2)))
  filter_upwards [h1.eventually_const_lt ha, hP] with t ht hPt
  exact ht.trans_le (ofReal_partitionMutualInfo_le _ hf hg)

/-- **A small weight for a cheap letter.** If the mean of a cost `c` under the input law `μ` is at
most `B` and a letter `x₀` has a cost below `B`, every value below the mutual information of
`μ ⊗ₘ κ` is below that of an input law of mean cost less than `B`. -/
theorem exists_input_mean_lt (κ : Kernel X Y) [IsMarkovKernel κ] (μ : Measure X)
    [IsProbabilityMeasure μ] {c : X → ℝ} (hc : Measurable c) (hi : Integrable c μ) {B : ℝ}
    (hB : ∫ x, c x ∂μ ≤ B) {x₀ : X} (hx₀ : c x₀ < B) {a : ℝ≥0∞}
    (ha : a < mutualInfoMeasure (μ ⊗ₘ κ)) :
    ∃ μ' : Measure X, IsProbabilityMeasure μ' ∧ Integrable c μ' ∧ ∫ x, c x ∂μ' < B ∧
      a < mutualInfoMeasure (μ' ⊗ₘ κ) := by
  set m : ℝ → Measure X := fun t ↦
    ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • Measure.dirac x₀ with hm
  have hprob : ∀ t ∈ Set.Ioo (0 : ℝ) 1, IsProbabilityMeasure (m t) := by
    intro t ht
    refine ⟨?_⟩
    simp only [hm, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith [ht.2]) ht.1.le]
    simp
  have hreal : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ s, (m t ⊗ₘ κ).real s =
      (1 - t) * (μ ⊗ₘ κ).real s + t * (Measure.dirac x₀ ⊗ₘ κ).real s := by
    intro t ht s
    have h2 : m t ⊗ₘ κ = ENNReal.ofReal (1 - t) • (μ ⊗ₘ κ) +
        ENNReal.ofReal t • (Measure.dirac x₀ ⊗ₘ κ) := by
      simp only [hm]
      rw [Measure.compProd_add_left, Measure.compProd_smul_left, Measure.compProd_smul_left]
    rw [h2, measureReal_add_apply (by simp [ENNReal.mul_eq_top]) (by simp [ENNReal.mul_eq_top]),
      measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply,
      ENNReal.toReal_ofReal (by linarith [ht.2]), ENNReal.toReal_ofReal ht.1.le]
  have h01 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have hev := eventually_lt_mutualInfoMeasure (F := 𝓝[>] (0 : ℝ)) (P := fun t ↦ m t ⊗ₘ κ)
    (Q := μ ⊗ₘ κ) (h01.mono fun t ht ↦ by have := hprob t ht; infer_instance)
    (fun s u _ _ ↦ by
      have h1 : Tendsto (fun t : ℝ ↦ (1 - t) * (μ ⊗ₘ κ).real (s ×ˢ u) +
          t * (Measure.dirac x₀ ⊗ₘ κ).real (s ×ˢ u)) (𝓝[>] 0) (𝓝 ((μ ⊗ₘ κ).real (s ×ˢ u))) := by
        have : Continuous fun t : ℝ ↦ (1 - t) * (μ ⊗ₘ κ).real (s ×ˢ u) +
            t * (Measure.dirac x₀ ⊗ₘ κ).real (s ×ˢ u) := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      exact h1.congr' (h01.mono fun t ht ↦ (hreal t ht _).symm)) ha
  obtain ⟨t, h2, ht⟩ := (hev.and h01).exists
  have hdint : Integrable c (Measure.dirac x₀) := integrable_dirac' hc.stronglyMeasurable (by simp)
  refine ⟨m t, hprob t ht, (hi.smul_measure ENNReal.ofReal_ne_top).add_measure
    (hdint.smul_measure ENNReal.ofReal_ne_top), ?_, h2⟩
  simp only [hm]
  rw [integral_add_measure (hi.smul_measure ENNReal.ofReal_ne_top)
    (hdint.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (by linarith [ht.2]), ENNReal.toReal_ofReal ht.1.le,
    integral_dirac' _ _ hc.stronglyMeasurable, smul_eq_mul, smul_eq_mul]
  nlinarith [ht.1, ht.2]

/-- **Conditioning on a large event.** If the events `E K` increase to the whole space and the mean
of a cost `c` under the input law `μ` is less than `B`, every value below the mutual information of
`μ ⊗ₘ κ` is below that of `μ` conditioned on some `E K`, with a mean cost less than `B`. -/
theorem exists_input_cond (κ : Kernel X Y) [IsMarkovKernel κ] (μ : Measure X)
    [IsProbabilityMeasure μ] {c : X → ℝ} (hi : Integrable c μ) {B : ℝ}
    (hB : ∫ x, c x ∂μ < B) {E : ℕ → Set X} (hE : ∀ K, MeasurableSet (E K)) (hmono : Monotone E)
    (hU : ⋃ K, E K = Set.univ) {a : ℝ≥0∞} (ha : a < mutualInfoMeasure (μ ⊗ₘ κ)) :
    ∃ K, μ (E K) ≠ 0 ∧ ∫ x, c x ∂μ[|E K] < B ∧ a < mutualInfoMeasure (μ[|E K] ⊗ₘ κ) := by
  have h1 : Tendsto (fun K ↦ μ.real (E K)) atTop (𝓝 1) := by
    have h := (ENNReal.tendsto_toReal (measure_ne_top μ (⋃ K, E K))).comp
      (tendsto_measure_iUnion_atTop (μ := μ) hmono)
    rw [hU, measure_univ, ENNReal.toReal_one] at h
    exact h
  have hpos : ∀ᶠ K in atTop, μ (E K) ≠ 0 := by
    filter_upwards [h1.eventually_const_lt zero_lt_one] with K hK h0
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hK
    exact lt_irrefl _ hK
  -- the mean cost
  have hmean : Tendsto (fun K ↦ ∫ x, c x ∂μ[|E K]) atTop (𝓝 (∫ x, c x ∂μ)) := by
    have h2 := tendsto_setIntegral_of_monotone (μ := μ) (f := c) hE hmono hi.integrableOn
    rw [hU, Measure.restrict_univ] at h2
    have h3 := (h1.inv₀ one_ne_zero).mul h2
    rw [inv_one, one_mul] at h3
    refine h3.congr fun K ↦ ?_
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    rfl
  -- the probabilities of the cells
  have hev := eventually_lt_mutualInfoMeasure (F := atTop) (P := fun K ↦ μ[|E K] ⊗ₘ κ)
    (Q := μ ⊗ₘ κ) (hpos.mono fun K hK ↦ by
      have := cond_isProbabilityMeasure (μ := μ) hK; infer_instance)
    (fun s t hs ht ↦ by
      have hm : Monotone fun K ↦ (s ∩ E K) ×ˢ t := fun K L hKL ↦
        Set.prod_mono (Set.inter_subset_inter_right _ (hmono hKL)) subset_rfl
      have hUn : ⋃ K, (s ∩ E K) ×ˢ t = s ×ˢ t := by
        rw [← Set.iUnion_prod_const, ← Set.inter_iUnion, hU, Set.inter_univ]
      have h2 := (ENNReal.tendsto_toReal (measure_ne_top (μ ⊗ₘ κ) (⋃ K, (s ∩ E K) ×ˢ t))).comp
        (tendsto_measure_iUnion_atTop (μ := μ ⊗ₘ κ) hm)
      rw [hUn] at h2
      have h3 := (h1.inv₀ one_ne_zero).mul h2
      rw [inv_one, one_mul] at h3
      refine h3.congr fun K ↦ ?_
      rw [Function.comp_apply, Function.comp_apply, measureReal_def (μ[|E K] ⊗ₘ κ),
        Measure.compProd_apply_prod hs ht, Measure.compProd_apply_prod (hs.inter (hE K)) ht,
        ProbabilityTheory.cond, Measure.restrict_smul, lintegral_smul_measure,
        Measure.restrict_restrict hs, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
      rfl) ha
  obtain ⟨K, hK, hK', hK''⟩ := (hpos.and ((hmean.eventually_lt_const hB).and hev)).exists
  exact ⟨K, hK, hK', hK''⟩

end InformationTheory
