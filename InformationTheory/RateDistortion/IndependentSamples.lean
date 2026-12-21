module

public import InformationTheory.RateDistortion.Divergence
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! # The information of a system on blocks of independent samples

Let `μ₀` be the law of one sample and `μ₀ⁿ` the law of a block of `n` independent samples.

* A system that acts on the samples independently, each through the kernel `κ₁`, has `n` times the
  mutual information of `κ₁`: `D` is additive over products.
* For any system `κ` on the blocks, let `P̄` be the average over `i` of the laws of the pairs
  `(xᵢ, yᵢ)`. Then `n I(P̄) ≤ I(μ₀ⁿ ⊗ₘ κ)`. Proof: for finite partitions of the two spaces, with
  the ratio `ρ = P̄(cell) / (P̄(strip) P̄(strip))`, apply the inequality of Donsker and Varadhan to
  `∑ᵢ log max (ρ(xᵢ, yᵢ), ε)`. The integral of its exponential against `μ₀ⁿ × P_y` is at most
  `(1 + ε)ⁿ`, since `∫ ρ(x, y) μ₀(dx) ≤ 1` for every `y`.

## Main statements

* `InformationTheory.klDiv_pi`
* `InformationTheory.mutualInfoMeasure_pi_compProd`
* `InformationTheory.mul_mutualInfoMeasure_averagePair_le`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real

open scoped ENNReal

namespace InformationTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The divergence of two product measures is the sum of the divergences of their factors. -/
theorem klDiv_prod_prod (μ μ' : Measure α) (ν ν' : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] :
    klDiv (μ.prod ν) (μ'.prod ν') = klDiv μ μ' + klDiv ν ν' := by
  rw [← Measure.compProd_const, ← Measure.compProd_const, klDiv_compProd_eq_add,
    Measure.compProd_const, Measure.compProd_const]
  congr 1
  rw [← klDiv_map_measurableEquiv MeasurableEquiv.prodComm]
  change klDiv ((μ.prod ν).map Prod.swap) ((μ.prod ν').map Prod.swap) = _
  rw [Measure.prod_swap, Measure.prod_swap]
  rw [← Measure.compProd_const, ← Measure.compProd_const, klDiv_compProd_left]

/-- The divergence of two product measures on blocks is the sum of the divergences of their
factors. -/
theorem klDiv_pi {n : ℕ} (μ ν : Fin n → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] :
    klDiv (Measure.pi μ) (Measure.pi ν) = ∑ i, klDiv (μ i) (ν i) := by
  induction n with
  | zero =>
    have : Measure.pi μ = Measure.pi ν := by
      rw [Measure.pi_of_empty, Measure.pi_of_empty]
    simp [this]
  | succ n ih =>
    have h1 := (measurePreserving_piFinSuccAbove μ 0).map_eq
    have h2 := (measurePreserving_piFinSuccAbove ν 0).map_eq
    rw [← klDiv_map_measurableEquiv (MeasurableEquiv.piFinSuccAbove (fun _ ↦ α) 0), h1, h2,
      klDiv_prod_prod, ih, Fin.sum_univ_succ]
    simp

/-- The joint law of a block of independent samples and of its image by a kernel acting on the
samples independently is, up to the order of the coordinates, the product of the joint laws of the
samples. -/
theorem map_arrowProd_pi_compProd {n : ℕ} (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    (κ₁ : Kernel α β) [IsMarkovKernel κ₁] (κ : Kernel (Fin n → α) (Fin n → β)) [IsMarkovKernel κ]
    (hκ : ∀ x, κ x = Measure.pi fun i ↦ κ₁ (x i)) :
    (Measure.pi fun _ : Fin n ↦ μ₀ ⊗ₘ κ₁).map (MeasurableEquiv.arrowProdEquivProdArrow α β (Fin n))
      = (Measure.pi fun _ : Fin n ↦ μ₀) ⊗ₘ κ := by
  set e := MeasurableEquiv.arrowProdEquivProdArrow α β (Fin n) with he
  suffices h : ((Measure.pi fun _ : Fin n ↦ μ₀) ⊗ₘ κ).map e.symm =
      Measure.pi fun _ : Fin n ↦ μ₀ ⊗ₘ κ₁ by
    rw [← h, Measure.map_map e.measurable e.symm.measurable]
    simp
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hU : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [Measure.map_apply e.symm.measurable hU, Measure.compProd_apply (e.symm.measurable hU)]
  have h1 : ∀ x : Fin n → α, κ x (Prod.mk x ⁻¹' (e.symm ⁻¹' Set.univ.pi s)) =
      ∏ i, κ₁ (x i) (Prod.mk (x i) ⁻¹' s i) := fun x ↦ by
    rw [hκ, ← Measure.pi_pi]
    congr 1
  simp_rw [h1]
  have hm : ∀ i, Measurable fun a ↦ κ₁ a (Prod.mk a ⁻¹' s i) := fun i ↦
    Kernel.measurable_kernel_prodMk_left (hs i)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
    (fun i (x : Fin n → α) ↦ κ₁ (x i) (Prod.mk (x i) ⁻¹' s i))
    (iIndepFun_pi (X := fun i a ↦ κ₁ a (Prod.mk a ⁻¹' s i)) fun i ↦ (hm i).aemeasurable)
    fun i ↦ (hm i).comp (measurable_pi_apply i)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Measure.compProd_apply (hs i)]
  exact (measurePreserving_eval (fun _ : Fin n ↦ μ₀) i).lintegral_comp (hm i)

/-- A system acting independently on independent samples has `n` times the mutual information of
the system for one sample. -/
theorem mutualInfoMeasure_pi_compProd {n : ℕ} (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    (κ₁ : Kernel α β) [IsMarkovKernel κ₁] (κ : Kernel (Fin n → α) (Fin n → β)) [IsMarkovKernel κ]
    (hκ : ∀ x, κ x = Measure.pi fun i ↦ κ₁ (x i)) :
    mutualInfoMeasure ((Measure.pi fun _ : Fin n ↦ μ₀) ⊗ₘ κ) =
      n * mutualInfoMeasure (μ₀ ⊗ₘ κ₁) := by
  have h1 := map_arrowProd_pi_compProd μ₀ κ₁ κ hκ
  have h2 : ((Measure.pi fun _ : Fin n ↦ μ₀) ⊗ₘ κ).snd =
      Measure.pi fun _ ↦ (μ₀ ⊗ₘ κ₁).snd := by
    rw [← h1, Measure.snd, Measure.map_map measurable_snd (MeasurableEquiv.measurable _)]
    exact Measure.pi_map_pi (μ := fun _ : Fin n ↦ μ₀ ⊗ₘ κ₁) (f := fun _ ↦ Prod.snd)
      (fun _ ↦ measurable_snd.aemeasurable)
  have h3 := (measurePreserving_arrowProdEquivProdArrow α β (Fin n) (fun _ ↦ μ₀)
    fun _ ↦ (μ₀ ⊗ₘ κ₁).snd).map_eq
  rw [mutualInfoMeasure, h2, Measure.fst_compProd, ← h3, ← h1, klDiv_map_measurableEquiv, klDiv_pi,
    mutualInfoMeasure, Measure.fst_compProd]
  simp

/-- The average over `i` of the laws of the pairs `(xᵢ, yᵢ)`, for a joint law of two blocks. -/
noncomputable def averagePair {n : ℕ} (P : Measure ((Fin n → α) × (Fin n → β))) :
    Measure (α × β) :=
  (n : ℝ≥0∞)⁻¹ • ∑ i, P.map fun z ↦ (z.1 i, z.2 i)

theorem measurable_pair_apply {n : ℕ} (i : Fin n) :
    Measurable fun z : (Fin n → α) × (Fin n → β) ↦ (z.1 i, z.2 i) :=
  ((measurable_pi_apply i).comp measurable_fst).prodMk
    ((measurable_pi_apply i).comp measurable_snd)

theorem isProbabilityMeasure_averagePair {n : ℕ} (hn : 0 < n)
    (P : Measure ((Fin n → α) × (Fin n → β))) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (averagePair P) := by
  refine ⟨?_⟩
  have : ∀ i : Fin n, P.map (fun z ↦ (z.1 i, z.2 i)) Set.univ = 1 := fun i ↦ by
    rw [Measure.map_apply (measurable_pair_apply i) MeasurableSet.univ]; simp
  simp only [averagePair, smul_apply, sum_apply, this, smul_eq_mul]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by simpa using hn.ne') (ENNReal.natCast_ne_top n)

theorem integrable_averagePair {n : ℕ} {P : Measure ((Fin n → α) × (Fin n → β))}
    (hn : 0 < n) {f : α × β → ℝ} (hf : Measurable f)
    (h : ∀ i, Integrable (fun z ↦ f (z.1 i, z.2 i)) P) : Integrable f (averagePair P) := by
  refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.2 (by simpa using hn.ne'))
  exact integrable_finsetSum_measure.2 fun i _ ↦
    (integrable_map_measure hf.aestronglyMeasurable (measurable_pair_apply i).aemeasurable).2 (h i)

/-- The average over the pairs: `n ∫ f dP̄ = ∫ ∑ᵢ f(xᵢ, yᵢ) dP`. -/
theorem integral_averagePair {n : ℕ} {P : Measure ((Fin n → α) × (Fin n → β))}
    {f : α × β → ℝ} (hf : Measurable f)
    (h : ∀ i, Integrable (fun z ↦ f (z.1 i, z.2 i)) P) :
    ∫ z, f z ∂(averagePair P) = (∫ z, ∑ i, f (z.1 i, z.2 i) ∂P) / n := by
  rw [averagePair, integral_smul_measure, integral_finsetSum_measure fun i _ ↦
    (integrable_map_measure hf.aestronglyMeasurable (measurable_pair_apply i).aemeasurable).2 (h i),
    integral_finsetSum _ fun i _ ↦ h i]
  rw [Finset.sum_congr rfl fun i _ ↦ integral_map (μ := P) (measurable_pair_apply i).aemeasurable
    hf.aestronglyMeasurable]
  simp [div_eq_inv_mul]

/-- For blocks of samples with the common law `μ₀`, the average pair has the first marginal
`μ₀`. -/
theorem fst_averagePair {n : ℕ} (hn : 0 < n) {P : Measure ((Fin n → α) × (Fin n → β))}
    (μ₀ : Measure α) [IsProbabilityMeasure μ₀] (hP : P.fst = Measure.pi fun _ ↦ μ₀) :
    (averagePair P).fst = μ₀ := by
  have h : ∀ i : Fin n, (P.map fun z ↦ (z.1 i, z.2 i)).map Prod.fst = μ₀ := fun i ↦ by
    rw [Measure.map_map measurable_fst (measurable_pair_apply i)]
    have h1 : (Measure.pi fun _ : Fin n ↦ μ₀).map (Function.eval i) = μ₀ :=
      (measurePreserving_eval (fun _ : Fin n ↦ μ₀) i).map_eq
    rw [← hP, Measure.fst, Measure.map_map (measurable_pi_apply i) measurable_fst] at h1
    exact h1
  ext s hs
  have h2 : ∀ i : Fin n, P.map (fun z ↦ (z.1 i, z.2 i)) (Prod.fst ⁻¹' s) = μ₀ s := fun i ↦ by
    rw [← Measure.map_apply measurable_fst hs, h i]
  rw [Measure.fst_apply hs]
  simp only [averagePair, smul_apply, sum_apply, h2, smul_eq_mul]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by simpa using hn.ne') (ENNReal.natCast_ne_top n),
    one_mul]

private theorem integral_comp_fin (μ : Measure α) [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {f : α → ι} (hf : Measurable f)
    (h : ι → ℝ) : ∫ a, h (f a) ∂μ = ∑ i, μ.real (f ⁻¹' {i}) * h i := by
  rw [← integral_map (φ := f) (f := h) hf.aemeasurable
      (measurable_of_finite h).aestronglyMeasurable,
    integral_fintype .of_finite]
  simp [map_measureReal_apply hf]

/-- Among the systems on blocks of independent samples, the average pair has at most the mutual
information per sample: `n I(P̄) ≤ I(P)`. -/
theorem mul_mutualInfoMeasure_averagePair_le {n : ℕ} (hn : 0 < n)
    (P : Measure ((Fin n → α) × (Fin n → β))) [IsProbabilityMeasure P]
    (μ₀ : Measure α) [IsProbabilityMeasure μ₀] (hP : P.fst = Measure.pi fun _ ↦ μ₀) :
    n * mutualInfoMeasure (averagePair P) ≤ mutualInfoMeasure P := by
  by_cases hfin : mutualInfoMeasure P = ⊤
  · rw [hfin]; exact le_top
  have hA := isProbabilityMeasure_averagePair hn P
  rw [← iSupPartitionMutualInfo_eq, mul_comm, ← ENNReal.le_div_iff_mul_le
    (Or.inl (by simpa using hn.ne')) (Or.inl (ENNReal.natCast_ne_top n))]
  refine iSup_le fun k ↦ iSup_le fun l ↦ iSup_le fun f ↦ iSup_le fun g ↦ iSup_le fun hf ↦
    iSup_le fun hg ↦ ?_
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hn.ne'))
    (Or.inl (ENNReal.natCast_ne_top n))]
  suffices h : n * partitionMutualInfo (averagePair P) f g ≤ (mutualInfoMeasure P).toReal by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul' (by positivity), mul_comm]
    exact (ENNReal.ofReal_le_ofReal h).trans ENNReal.ofReal_toReal_le
  set A := averagePair P with hAdef
  set c := cellDist A f g with hc
  set u : Fin k → ℝ := fun i ↦ A.real ((f ⁻¹' {i}) ×ˢ Set.univ) with hu
  set w : Fin l → ℝ := fun j ↦ A.real (Set.univ ×ˢ (g ⁻¹' {j})) with hw
  have hu' : ∀ i, μ₀.real (f ⁻¹' {i}) = u i := fun i ↦ by
    have h1 := fst_averagePair hn μ₀ hP
    simp only [hu]
    rw [← h1, measureReal_def, Measure.fst_apply (hf (measurableSet_singleton i)),
      measureReal_def, Set.prod_univ]
  have hc0 : ∀ z, 0 ≤ c z := fun z ↦ measureReal_nonneg
  have hu0 : ∀ i, 0 ≤ u i := fun z ↦ measureReal_nonneg
  have hw0 : ∀ i, 0 ≤ w i := fun z ↦ measureReal_nonneg
  have hcu : ∀ z, c z ≤ u z.1 := fun z ↦ measureReal_mono (Set.prod_mono subset_rfl
    (Set.subset_univ _))
  have hcw : ∀ z, c z ≤ w z.2 := fun z ↦ measureReal_mono (Set.prod_mono
    (Set.subset_univ _) subset_rfl)
  have hsumc : ∀ j, ∑ i, c (i, j) = w j := fun j ↦ by
    have h2 : (Set.univ ×ˢ (g ⁻¹' {j}) : Set (α × β)) =
        ⋃ i ∈ (Finset.univ : Finset (Fin k)), (f ⁻¹' {i}) ×ˢ (g ⁻¹' {j}) := by
      ext z; simp
    simp only [hw]
    rw [h2, measureReal_biUnion_finset]
    · rfl
    · intro a _ b _ hab
      refine Set.disjoint_left.2 fun z hz hz' ↦ hab ?_
      have h3 : f z.1 = a := hz.1
      have h4 : f z.1 = b := hz'.1
      exact h3.symm.trans h4
    · exact fun i _ ↦ (hf (measurableSet_singleton i)).prod (hg (measurableSet_singleton j))
  set ρ : Fin k × Fin l → ℝ := fun z ↦ c z / (u z.1 * w z.2) with hρ
  have hρ0 : ∀ z, 0 ≤ ρ z := fun z ↦ div_nonneg (hc0 z) (mul_nonneg (hu0 _) (hw0 _))
  have hsum1 : ∑ i, u i = 1 := by
    have h3 := integral_comp_fin μ₀ hf (fun _ ↦ (1 : ℝ))
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, hu'] at h3
    exact h3.symm
  have key : ∀ ε : ℝ, 0 < ε →
      n * partitionMutualInfo A f g ≤ (mutualInfoMeasure P).toReal + n * ε := by
    intro ε hε
    set L : Fin k × Fin l → ℝ := fun z ↦ log (max (ρ z) ε) with hL
    have hm0 : ∀ z, 0 < max (ρ z) ε := fun z ↦ lt_max_of_lt_right hε
    have hfgA : Measurable fun z : α × β ↦ (f z.1, g z.2) :=
      (hf.comp measurable_fst).prodMk (hg.comp measurable_snd)
    -- the average of `L` over the cells is at least the mutual information of the cells
    have h1 : partitionMutualInfo A f g ≤ ∫ z, L (f z.1, g z.2) ∂A := by
      rw [integral_comp_fin A hfgA L, partitionMutualInfo_eq_sum A hf hg]
      refine Finset.sum_le_sum fun z _ ↦ ?_
      have h2 : A.real ((fun z : α × β ↦ (f z.1, g z.2)) ⁻¹' {z}) = c z := by
        rw [hc, cellDist]; congr 1; ext y; simp [Prod.ext_iff]
      rw [h2]
      change c z * log (ρ z) ≤ c z * log (max (ρ z) ε)
      rcases (hc0 z).eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · have h5 : 0 < ρ z := div_pos h0 (mul_pos (h0.trans_le (hcu z)) (h0.trans_le (hcw z)))
        gcongr
        exact le_max_left _ _
    -- the function of Donsker and Varadhan
    have hfg : ∀ i : Fin n, Measurable fun z : (Fin n → α) × (Fin n → β) ↦
        (f (z.1 i), g (z.2 i)) := fun i ↦ hfgA.comp (measurable_pair_apply i)
    have hbdd : ∀ h : Fin k × Fin l → ℝ, ∃ C, ∀ z, ‖h z‖ ≤ C := fun h ↦
      ⟨∑ z, ‖h z‖, fun z ↦ Finset.single_le_sum (f := fun z ↦ ‖h z‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ z)⟩
    have hLi : ∀ i, Integrable (fun z ↦ L (f (z.1 i), g (z.2 i))) P := fun i ↦ by
      obtain ⟨C, hC⟩ := hbdd L
      exact Integrable.of_bound ((measurable_of_finite L).comp (hfg i)).aestronglyMeasurable C
        (Filter.Eventually.of_forall fun z ↦ hC _)
    have h2 : ∫ z, L (f z.1, g z.2) ∂A = (∫ z, ∑ i, L (f (z.1 i), g (z.2 i)) ∂P) / n :=
      integral_averagePair (f := fun z ↦ L (f z.1, g z.2)) ((measurable_of_finite L).comp hfgA) hLi
    set M := P.fst.prod P.snd with hM
    have hexpF : ∀ z : (Fin n → α) × (Fin n → β),
        exp (∑ i, L (f (z.1 i), g (z.2 i))) = ∏ i, max (ρ (f (z.1 i), g (z.2 i))) ε := fun z ↦ by
      rw [exp_sum]
      exact Finset.prod_congr rfl fun i _ ↦ exp_log (hm0 _)
    have hFm : Measurable fun z : (Fin n → α) × (Fin n → β) ↦
        ∏ i, max (ρ (f (z.1 i), g (z.2 i))) ε :=
      Finset.measurable_prod _ fun i _ ↦
        (measurable_of_finite fun z ↦ max (ρ z) ε).comp (hfg i)
    have hexpi : Integrable (fun z : (Fin n → α) × (Fin n → β) ↦
        ∏ i, max (ρ (f (z.1 i), g (z.2 i))) ε) M := by
      obtain ⟨C, hC⟩ := hbdd fun z ↦ max (ρ z) ε
      refine Integrable.of_bound hFm.aestronglyMeasurable (C ^ n)
        (Filter.Eventually.of_forall fun z ↦ ?_)
      rw [norm_prod]
      refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hC _).trans_eq ?_
      simp
    have h3 : ∫ z, ∏ i, max (ρ (f (z.1 i), g (z.2 i))) ε ∂M ≤ (1 + ε) ^ n := by
      rw [hM, integral_prod_symm _ hexpi, hP]
      have h4 : ∀ y : Fin n → β, ∫ x : Fin n → α, ∏ i, max (ρ (f (x i), g (y i))) ε
          ∂(Measure.pi fun _ ↦ μ₀) ≤ (1 + ε) ^ n := fun y ↦ by
        rw [integral_fintype_prod_eq_prod (fun i a ↦ max (ρ (f a, g (y i))) ε)]
        refine (Finset.prod_le_prod₀ (fun i _ ↦ integral_nonneg fun a ↦ (hm0 _).le)
          (g := fun _ : Fin n ↦ 1 + ε) fun i _ ↦ ?_).trans_eq (by simp)
        rw [integral_comp_fin μ₀ hf (fun j ↦ max (ρ (j, g (y i))) ε)]
        calc ∑ j, μ₀.real (f ⁻¹' {j}) * max (ρ (j, g (y i))) ε
            ≤ ∑ j, (c (j, g (y i)) / w (g (y i)) + u j * ε) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [hu']
              have h6 : u j * ρ (j, g (y i)) ≤ c (j, g (y i)) / w (g (y i)) := by
                rcases (hu0 j).eq_or_lt with h0 | h0
                · rw [← h0, zero_mul]; exact div_nonneg (hc0 _) (hw0 _)
                · simp only [hρ]
                  rw [← mul_div_assoc, mul_div_mul_left _ _ h0.ne']
              calc u j * max (ρ (j, g (y i))) ε ≤ u j * (ρ (j, g (y i)) + ε) := by
                    exact mul_le_mul_of_nonneg_left (max_le_add_of_nonneg (hρ0 _) hε.le) (hu0 j)
                _ ≤ _ := by rw [mul_add]; gcongr
          _ = (w (g (y i))) / w (g (y i)) + ε := by
              rw [Finset.sum_add_distrib, ← Finset.sum_div, hsumc, ← Finset.sum_mul, hsum1, one_mul]
          _ ≤ 1 + ε := by gcongr; exact div_self_le_one _
      calc _ ≤ ∫ _ : Fin n → β, (1 + ε) ^ n ∂P.snd := by
            rw [← hP]
            refine integral_mono (hexpi.integral_prod_right) (integrable_const _) fun y ↦ ?_
            rw [hP]; exact h4 y
        _ = _ := by simp
    have h5 := integral_le_klDiv_add_log_integral_exp (P := P) (M := M) hfin
      (F := fun z ↦ ∑ i, L (f (z.1 i), g (z.2 i))) (integrable_finsetSum _ fun i _ ↦ hLi i)
      (by simpa only [hexpF] using hexpi)
    simp only [hexpF] at h5
    have hpos : 0 < ∫ z, ∏ i, max (ρ (f (z.1 i), g (z.2 i))) ε ∂M := by
      have h7 : ε ^ n ≤ ∫ z, ∏ i, max (ρ (f (z.1 i), g (z.2 i))) ε ∂M := by
        calc ε ^ n = ∫ _, ε ^ n ∂M := by simp
          _ ≤ _ := by
            refine integral_mono (integrable_const _) hexpi fun z ↦ ?_
            calc ε ^ n = ∏ _i : Fin n, ε := by simp
              _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ hε.le) fun i _ ↦ le_max_right _ _
      exact (pow_pos hε n).trans_le h7
    have h8 : log (∫ z, ∏ i, max (ρ (f (z.1 i), g (z.2 i))) ε ∂M) ≤ n * ε := by
      refine (log_le_log hpos h3).trans ?_
      rw [log_pow]
      gcongr
      linarith [log_le_sub_one_of_pos (show 0 < 1 + ε by linarith)]
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    calc n * partitionMutualInfo A f g ≤ n * ∫ z, L (f z.1, g z.2) ∂A := by gcongr
      _ = ∫ z, ∑ i, L (f (z.1 i), g (z.2 i)) ∂P := by rw [h2]; field_simp
      _ ≤ _ := h5.trans (by rw [mutualInfoMeasure]; gcongr)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have := key (δ / n) (by positivity)
  rwa [mul_div_cancel₀ _ hn'.ne'] at this

end InformationTheory
