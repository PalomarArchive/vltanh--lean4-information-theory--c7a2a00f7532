module

public import InformationTheory.ContinuousChannel.Basic
public import InformationTheory.Ensembles.Samples
public import InformationTheory.RateDistortion.Divergence
public import InformationTheory.RateDistortion.GaussianMinimizer
public import Mathlib.Analysis.Subadditive
public import Mathlib.Probability.Kernel.Composition.Prod

/-! # The rate per unit of time of a stationary source exists

Two parts of a message are sent through two systems that act separately. Whatever the dependence of
the parts `x₁`, `x₂` of the message,
`I((x₁, x₂); (y₁, y₂)) ≤ I(x₁; y₁) + I(x₂; y₂)` when `y₁` and `y₂` are independent given the message
(`mutualInfoMeasure_compProd_prod_le`). When the evaluation of a block is the average of a distance
of the samples and both systems have the fidelity `v`, so has the pair. So the rate of the blocks of
`m + k` samples is at most the sum of the rates of the first `m` and of the last `k` samples
(`rateAtFidelity_blockDistortion_add_le`). For a stationary source the rates of the blocks are
subadditive, and the rate per sample converges to its greatest lower bound (Fekete's lemma) as soon
as one sample has a finite rate.

## Main statements

* `InformationTheory.mutualInfoMeasure_compProd_prod_le`
* `InformationTheory.rateAtFidelity_blockDistortion_add_le`
* `InformationTheory.exists_hasRatePerTime_blockDistortion`
* `InformationTheory.exists_hasRatePerTime_meanSqError`: a stationary source of finite power and the
  mean square error.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal

namespace InformationTheory

section Separate

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

private theorem map_assoc_compProd_prod (ν : Measure α) [IsProbabilityMeasure ν] (κ : Kernel α β)
    (η : Kernel α γ) [IsMarkovKernel κ] [IsMarkovKernel η] :
    (ν ⊗ₘ (κ ×ₖ η)).map (fun z ↦ ((z.1, z.2.1), z.2.2)) =
      (ν ⊗ₘ κ) ⊗ₘ η.comap Prod.fst measurable_fst := by
  have hg : Measurable fun z : α × (β × γ) ↦ ((z.1, z.2.1), z.2.2) := by fun_prop
  refine Measure.ext_of_lintegral _ fun F hF ↦ ?_
  have hF' : Measurable fun z : α × (β × γ) ↦ F ((z.1, z.2.1), z.2.2) := hF.comp hg
  rw [lintegral_map hF hg, Measure.lintegral_compProd hF', Measure.lintegral_compProd hF,
    Measure.lintegral_compProd hF.lintegral_kernel_prod_right']
  refine lintegral_congr fun x ↦ ?_
  have h1 : Measurable fun p : β × γ ↦ F ((x, p.1), p.2) := by fun_prop
  change ∫⁻ p, F ((x, p.1), p.2) ∂(κ ×ₖ η) x = ∫⁻ b, ∫⁻ c, F ((x, b), c) ∂η x ∂κ x
  rw [Kernel.lintegral_prod _ _ _ h1]

private theorem map_assoc_compProd_prod_swap (ν : Measure α) [IsProbabilityMeasure ν]
    (κ : Kernel α β) (η : Kernel α γ) [IsMarkovKernel κ] [IsMarkovKernel η] :
    (ν ⊗ₘ (κ ×ₖ η)).map (fun z ↦ ((z.1, z.2.2), z.2.1)) =
      (ν ⊗ₘ η) ⊗ₘ κ.comap Prod.fst measurable_fst := by
  have hg : Measurable fun z : α × (β × γ) ↦ ((z.1, z.2.2), z.2.1) := by fun_prop
  refine Measure.ext_of_lintegral _ fun F hF ↦ ?_
  have hF' : Measurable fun z : α × (β × γ) ↦ F ((z.1, z.2.2), z.2.1) := hF.comp hg
  rw [lintegral_map hF hg, Measure.lintegral_compProd hF', Measure.lintegral_compProd hF,
    Measure.lintegral_compProd hF.lintegral_kernel_prod_right']
  refine lintegral_congr fun x ↦ ?_
  have h1 : Measurable fun p : β × γ ↦ F ((x, p.2), p.1) := by fun_prop
  change ∫⁻ p, F ((x, p.2), p.1) ∂(κ ×ₖ η) x = ∫⁻ c, ∫⁻ b, F ((x, c), b) ∂κ x ∂η x
  rw [Kernel.lintegral_prod _ _ _ h1]
  exact lintegral_lintegral_swap h1.aemeasurable

/-- **Two systems that act separately.** When the recovered messages `y₁` and `y₂` are independent
given the message `x`, `I(x; (y₁, y₂)) ≤ I(x; y₁) + I(x; y₂)`. -/
theorem mutualInfoMeasure_compProd_prod_le (ν : Measure α) [IsProbabilityMeasure ν]
    (κ : Kernel α β) (η : Kernel α γ) [IsMarkovKernel κ] [IsMarkovKernel η] :
    mutualInfoMeasure (ν ⊗ₘ (κ ×ₖ η)) ≤
      mutualInfoMeasure (ν ⊗ₘ κ) + mutualInfoMeasure (ν ⊗ₘ η) := by
  set q := (ν ⊗ₘ κ).snd with hq
  set r := (ν ⊗ₘ η).snd with hr
  have hg : Measurable fun z : α × (β × γ) ↦ ((z.1, z.2.1), z.2.2) := by fun_prop
  -- the divergence from the law in which `x`, `y₁` and `y₂` are independent
  have h1 := mutualInfoMeasure_le_klDiv_prod (ν ⊗ₘ (κ ×ₖ η)) (q.prod r)
  rw [Measure.fst_compProd] at h1
  refine h1.trans ?_
  have h2 : klDiv (ν ⊗ₘ (κ ×ₖ η)) (ν.prod (q.prod r)) =
      klDiv ((ν ⊗ₘ κ) ⊗ₘ η.comap Prod.fst measurable_fst) ((ν.prod q).prod r) := by
    rw [← map_assoc_compProd_prod, ← klDiv_map_measurableEquiv MeasurableEquiv.prodAssoc.symm]
    congr 1
    exact (measurePreserving_prodAssoc ν q r).symm.map_eq
  -- the chain rule
  rw [h2, ← Measure.compProd_const (μ := ν.prod q), klDiv_compProd_eq_add]
  refine add_le_add ?_ ?_
  · rw [mutualInfoMeasure, Measure.fst_compProd]
  · -- the second term is the divergence of the law of `(x, y₂)`, the system for `y₁` being the same
    have e : ∀ z : (α × β) × γ, ((z.1.1, z.2), z.1.2) = MeasurableEquiv.prodAssoc.symm
        (Prod.map id Prod.swap (MeasurableEquiv.prodAssoc z)) := fun z ↦ rfl
    have hT : Measurable fun z : (α × β) × γ ↦ ((z.1.1, z.2), z.1.2) := by fun_prop
    have hT' : Measurable fun z : (α × γ) × β ↦ ((z.1.1, z.2), z.1.2) := by fun_prop
    let T : (α × β) × γ ≃ᵐ (α × γ) × β :=
      { toFun := fun z ↦ ((z.1.1, z.2), z.1.2)
        invFun := fun z ↦ ((z.1.1, z.2), z.1.2)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        measurable_toFun := hT
        measurable_invFun := hT' }
    have h3 : ∀ (η : Kernel α γ) [IsMarkovKernel η],
        ((ν ⊗ₘ κ) ⊗ₘ η.comap Prod.fst measurable_fst).map T =
          (ν ⊗ₘ η) ⊗ₘ κ.comap Prod.fst measurable_fst := fun η _ ↦ by
      rw [← map_assoc_compProd_prod, Measure.map_map T.measurable hg, ←
        map_assoc_compProd_prod_swap]
      rfl
    have h4 : (Kernel.const (α × β) r) = (Kernel.const α r).comap Prod.fst measurable_fst := rfl
    rw [← klDiv_map_measurableEquiv T, h4, h3, h3, klDiv_compProd_left, Measure.compProd_const,
      mutualInfoMeasure, Measure.fst_compProd]

/-- A system that acts on a part `f x` of the message transmits no more than its mutual information
for the source of the parts. -/
theorem mutualInfoMeasure_compProd_comap_le {α' : Type*} [MeasurableSpace α'] (ν : Measure α)
    [IsProbabilityMeasure ν] {f : α → α'} (hf : Measurable f) (κ : Kernel α' β)
    [IsMarkovKernel κ] :
    mutualInfoMeasure (ν ⊗ₘ κ.comap f hf) ≤ mutualInfoMeasure (ν.map f ⊗ₘ κ) := by
  have h := mutualInfoMeasure_compProd_comp_le ν (Kernel.deterministic f hf) κ Kernel.id
  rwa [Kernel.id_comp, Kernel.comp_deterministic_eq_comap, Measure.deterministic_comp_eq_map] at h

end Separate

/-- **Subadditivity.** For the evaluation of blocks by the average of a distance `d` of the samples,
the rate of a block of `m + k` samples is at most the sum of the rates of its first `m` samples and
of its last `k` samples, for the same fidelity `v`: the two parts are sent through two systems that
act separately. -/
theorem rateAtFidelity_blockDistortion_add_le {m k : ℕ} (hm : 0 < m) (ν : Measure (Fin (m + k) → ℝ))
    [IsProbabilityMeasure ν] {d : ℝ → ℝ → ℝ} (hd : Measurable (Function.uncurry d)) (v : ℝ) :
    rateAtFidelity ν (blockDistortion d) v ≤
      rateAtFidelity (ν.map fun x i ↦ x (Fin.castAdd k i)) (blockDistortion d) v +
        rateAtFidelity (ν.map fun x j ↦ x (Fin.natAdd m j)) (blockDistortion d) v := by
  set f₁ : (Fin (m + k) → ℝ) → Fin m → ℝ := fun x i ↦ x (Fin.castAdd k i) with hf₁
  set f₂ : (Fin (m + k) → ℝ) → Fin k → ℝ := fun x j ↦ x (Fin.natAdd m j) with hf₂
  have hm₁ : Measurable f₁ := by fun_prop
  have hm₂ : Measurable f₂ := by fun_prop
  have hp₁ : IsProbabilityMeasure (ν.map f₁) :=
    (Measure.isProbabilityMeasure_map_iff hm₁.aemeasurable).2 inferInstance
  have hp₂ : IsProbabilityMeasure (ν.map f₂) :=
    (Measure.isProbabilityMeasure_map_iff hm₂.aemeasurable).2 inferInstance
  have hbd : ∀ n, Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ blockDistortion d z.1 z.2 :=
    fun n ↦ (Finset.measurable_fun_sum _ fun i _ ↦ hd.comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))).div_const _
  simp only [rateAtFidelity, ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf fun κ₂ ↦ le_iInf fun hκ₂ ↦ le_iInf fun hi₂ ↦ le_iInf fun hv₂ ↦ le_iInf fun κ₁ ↦
    le_iInf fun hκ₁ ↦ le_iInf fun hi₁ ↦ le_iInf fun hv₁ ↦ ?_
  -- the pair of the two systems
  set η₁ : Kernel (Fin (m + k) → ℝ) (Fin m → ℝ) :=
    κ₁.comap f₁ hm₁ with hη₁
  set η₂ : Kernel (Fin (m + k) → ℝ) (Fin k → ℝ) :=
    κ₂.comap f₂ hm₂ with hη₂
  have hmη₁ : IsMarkovKernel η₁ := Kernel.IsMarkovKernel.comap _ hm₁
  have hmη₂ : IsMarkovKernel η₂ := Kernel.IsMarkovKernel.comap _ hm₂
  set κ := η₁ ×ₖ η₂ with hκ
  have hap : Measurable fun p : (Fin m → ℝ) × (Fin k → ℝ) ↦ Fin.append p.1 p.2 := by
    refine Measurable.of_eval fun i ↦ ?_
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i
    · simp only [Fin.append_left]; fun_prop
    · simp only [Fin.append_right]; fun_prop
  have hP : ν ⊗ₘ κ.map (fun p ↦ Fin.append p.1 p.2) =
      (ν ⊗ₘ κ).map (Prod.map id fun p ↦ Fin.append p.1 p.2) := Measure.compProd_map hap
  have hI : mutualInfoMeasure (ν ⊗ₘ κ.map fun p ↦ Fin.append p.1 p.2) ≤
      mutualInfoMeasure (ν.map f₁ ⊗ₘ κ₁) + mutualInfoMeasure (ν.map f₂ ⊗ₘ κ₂) := by
    rw [hP]
    exact (mutualInfoMeasure_map_prodMap_le _ measurable_id hap).trans <|
      (mutualInfoMeasure_compProd_prod_le ν _ _).trans <|
        add_le_add (mutualInfoMeasure_compProd_comap_le ν hm₁ κ₁)
          (mutualInfoMeasure_compProd_comap_le ν hm₂ κ₂)
  -- the laws of the two parts
  have hg₁ : Measurable fun z : (Fin (m + k) → ℝ) × ((Fin m → ℝ) × (Fin k → ℝ)) ↦
      (f₁ z.1, z.2.1) := by fun_prop
  have hg₂ : Measurable fun z : (Fin (m + k) → ℝ) × ((Fin m → ℝ) × (Fin k → ℝ)) ↦
      (f₂ z.1, z.2.2) := by fun_prop
  have hl₁ : (ν ⊗ₘ κ).map (fun z ↦ (f₁ z.1, z.2.1)) = ν.map f₁ ⊗ₘ κ₁ := by
    refine Measure.ext_of_lintegral _ fun F hF ↦ ?_
    have hF' : Measurable fun z : (Fin (m + k) → ℝ) × ((Fin m → ℝ) × (Fin k → ℝ)) ↦
        F (f₁ z.1, z.2.1) := hF.comp hg₁
    rw [lintegral_map hF hg₁, Measure.lintegral_compProd hF',
      Measure.lintegral_compProd hF, lintegral_map hF.lintegral_kernel_prod_right' hm₁]
    refine lintegral_congr fun x ↦ ?_
    have h1 : Measurable fun p : (Fin m → ℝ) × (Fin k → ℝ) ↦ F (f₁ x, p.1) := by fun_prop
    refine (Kernel.lintegral_prod _ _ _ h1).trans ?_
    simp only [lintegral_const, measure_univ, mul_one]
    rfl
  have hl₂ : (ν ⊗ₘ κ).map (fun z ↦ (f₂ z.1, z.2.2)) = ν.map f₂ ⊗ₘ κ₂ := by
    refine Measure.ext_of_lintegral _ fun F hF ↦ ?_
    have hF' : Measurable fun z : (Fin (m + k) → ℝ) × ((Fin m → ℝ) × (Fin k → ℝ)) ↦
        F (f₂ z.1, z.2.2) := hF.comp hg₂
    rw [lintegral_map hF hg₂, Measure.lintegral_compProd hF',
      Measure.lintegral_compProd hF, lintegral_map hF.lintegral_kernel_prod_right' hm₂]
    refine lintegral_congr fun x ↦ ?_
    have h1 : Measurable fun p : (Fin m → ℝ) × (Fin k → ℝ) ↦ F (f₂ x, p.2) := by fun_prop
    refine (Kernel.lintegral_prod _ _ _ h1).trans ?_
    simp only [lintegral_const, measure_univ, mul_one]
    rfl
  rw [← hl₁] at hi₁ hv₁
  rw [← hl₂] at hi₂ hv₂
  rw [integrable_map_measure (hbd _).aestronglyMeasurable hg₁.aemeasurable] at hi₁
  rw [integrable_map_measure (hbd _).aestronglyMeasurable hg₂.aemeasurable] at hi₂
  rw [integral_map hg₁.aemeasurable (hbd _).aestronglyMeasurable] at hv₁
  rw [integral_map hg₂.aemeasurable (hbd _).aestronglyMeasurable] at hv₂
  -- the evaluation of the whole block
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have he : ∀ z : (Fin (m + k) → ℝ) × ((Fin m → ℝ) × (Fin k → ℝ)),
      blockDistortion d z.1 (Fin.append z.2.1 z.2.2) =
        (m * blockDistortion d (f₁ z.1) z.2.1 + k * blockDistortion d (f₂ z.1) z.2.2) /
          (m + k) := fun z ↦ by
    have h1 : (m : ℝ) * blockDistortion d (f₁ z.1) z.2.1 = ∑ i, d (f₁ z.1 i) (z.2.1 i) := by
      rw [blockDistortion]; field_simp
    have h2 : (k : ℝ) * blockDistortion d (f₂ z.1) z.2.2 = ∑ j, d (f₂ z.1 j) (z.2.2 j) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · have : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
        rw [blockDistortion]; field_simp
    rw [h1, h2, blockDistortion, Fin.sum_univ_add]
    simp [hf₁, hf₂]
  have hap' : Measurable (Prod.map (id : (Fin (m + k) → ℝ) → _)
      fun p : (Fin m → ℝ) × (Fin k → ℝ) ↦ Fin.append p.1 p.2) := measurable_id.prodMap hap
  have hi := ((hi₁.const_mul (m : ℝ)).add (hi₂.const_mul (k : ℝ))).div_const ((m : ℝ) + k)
  have hmk : IsMarkovKernel (κ.map fun p ↦ Fin.append p.1 p.2) := Kernel.IsMarkovKernel.map _ hap
  refine iInf_le_of_le (κ.map fun p ↦ Fin.append p.1 p.2) <| iInf_le_of_le hmk <|
    iInf_le_of_le ?_ <| iInf_le_of_le ?_ hI
  · rw [hP, integrable_map_measure (hbd _).aestronglyMeasurable hap'.aemeasurable]
    exact hi.congr (Eventually.of_forall fun z ↦ (he z).symm)
  · rw [hP, integral_map hap'.aemeasurable (hbd _).aestronglyMeasurable]
    refine (integral_congr_ae (Eventually.of_forall he)).trans ?_
    have h1 := integral_add (hi₁.const_mul (m : ℝ)) (hi₂.const_mul (k : ℝ))
    simp only [Function.comp_def] at h1
    rw [integral_div, h1, integral_const_mul, integral_const_mul, hv₁, hv₂]
    field_simp

variable {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
  {X : ℤ → Ω → ℝ}

/-- For a stationary source, the rates of the blocks are subadditive in their length. -/
theorem rateAtFidelity_sampleBlock_add_le (hX : ∀ k, Measurable (X k))
    (hstat : IsStationarySequence X prob) {d : ℝ → ℝ → ℝ} (hd : Measurable (Function.uncurry d))
    (v : ℝ) {m : ℕ} (hm : 0 < m) (k : ℕ) :
    rateAtFidelity (prob.map (sampleBlock X (m + k))) (blockDistortion d) v ≤
      rateAtFidelity (prob.map (sampleBlock X m)) (blockDistortion d) v +
        rateAtFidelity (prob.map (sampleBlock X k)) (blockDistortion d) v := by
  have hB := measurable_sampleBlock hX (m + k)
  have := (Measure.isProbabilityMeasure_map_iff (μ := prob) hB.aemeasurable).2 inferInstance
  have h := rateAtFidelity_blockDistortion_add_le hm (prob.map (sampleBlock X (m + k))) hd v
  rw [Measure.map_map (by fun_prop) hB, Measure.map_map (by fun_prop) hB] at h
  have h1 : (fun (x : Fin (m + k) → ℝ) i ↦ x (Fin.castAdd k i)) ∘ sampleBlock X (m + k) =
      sampleBlock X m := rfl
  have h2 : prob.map ((fun (x : Fin (m + k) → ℝ) j ↦ x (Fin.natAdd m j)) ∘
      sampleBlock X (m + k)) = prob.map (sampleBlock X k) := by
    have h3 := (hstat.identDistrib hX m).comp
      (u := fun (x : ℤ → ℝ) (j : Fin k) ↦ x ((j : ℕ) : ℤ))
      (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
    refine Eq.trans ?_ h3.map_eq
    congr 1
    ext ω j
    simp [sampleBlock, add_comm]
  rwa [h1, h2] at h

/-- **The rate per unit of time of a stationary source exists**, for the evaluation of blocks by the
average of a distance of the samples and a fidelity `v` for which the rate of one sample is finite.
Proof: the rates of the blocks are subadditive, so the rate per sample converges (Fekete's
lemma). -/
theorem exists_hasRatePerTime_blockDistortion (hX : ∀ k, Measurable (X k))
    (hstat : IsStationarySequence X prob) {d : ℝ → ℝ → ℝ} (hd : Measurable (Function.uncurry d))
    {v : ℝ} (hfin : rateAtFidelity (prob.map (sampleBlock X 1)) (blockDistortion d) v ≠ ⊤) {W : ℝ}
    (hW : 0 < W) :
    ∃ R, HasRatePerTime (fun n ↦ prob.map (sampleBlock X n)) (fun _ ↦ blockDistortion d) W v R := by
  set a : ℕ → ℝ≥0∞ := fun n ↦ rateAtFidelity (prob.map (sampleBlock X n)) (blockDistortion d) v
  have hsub : ∀ {m : ℕ}, 0 < m → ∀ k, a (m + k) ≤ a m + a k := fun hm k ↦
    rateAtFidelity_sampleBlock_add_le hX hstat hd v hm k
  have hfin' : ∀ n, a (n + 1) ≠ ⊤ := fun n ↦ by
    induction n with
    | zero => exact hfin
    | succ n ih => exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ih, hfin⟩) (hsub n.succ_pos 1)
  have hfin₀ : ∀ {n : ℕ}, 0 < n → a n ≠ ⊤ := fun {n} hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact hfin' m
  set u : ℕ → ℝ := fun n ↦ if n = 0 then 0 else (a n).toReal with hu
  have hu0 : ∀ n, 0 ≤ u n := fun n ↦ by
    simp only [hu]; split_ifs
    exacts [le_rfl, ENNReal.toReal_nonneg]
  have hus : Subadditive u := fun m k ↦ by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [hu]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [hu]
    simp only [hu, hm.ne', hk.ne', (Nat.add_pos_left hm k).ne', ite_false]
    rw [← ENNReal.toReal_add (hfin₀ hm) (hfin₀ hk)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin₀ hm, hfin₀ hk⟩) (hsub hm k)
  have hbdd : BddBelow (Set.range fun n ↦ u n / n) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (hu0 n) (Nat.cast_nonneg n)⟩
  have hlim := hus.tendsto_lim hbdd
  have hc0 : 0 ≤ hus.lim := ge_of_tendsto' hlim fun n ↦ div_nonneg (hu0 n) (Nat.cast_nonneg n)
  refine ⟨2 * W * hus.lim, by positivity, tendsto_div_time_of_tendsto_div (a := a) hc0 ?_ hW⟩
  refine (ENNReal.tendsto_ofReal hlim).congr' ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 hn), ENNReal.ofReal_natCast]
  simp only [hu, hn.ne', ite_false]
  rw [ENNReal.ofReal_toReal (hfin₀ hn)]

/-- The rate per unit of time of a stationary source of finite power exists for every mean square
error `N > 0`. -/
theorem exists_hasRatePerTime_meanSqError (hX : ∀ k, Measurable (X k))
    (hstat : IsStationarySequence X prob) (h₂ : Integrable (fun ω ↦ X 0 ω ^ 2) prob) {N : ℝ}
    (hN : 0 < N) {W : ℝ} (hW : 0 < W) :
    ∃ R, HasRatePerTime (fun n ↦ prob.map (sampleBlock X n)) (fun _ ↦ meanSqError) W N R := by
  have hb := measurable_sampleBlock hX 1
  have hp := (Measure.isProbabilityMeasure_map_iff (μ := prob) hb.aemeasurable).2 inferInstance
  have hi : Integrable (fun x : Fin 1 → ℝ ↦ ∑ i, x i ^ 2) (prob.map (sampleBlock X 1)) := by
    rw [integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop)) hb.aemeasurable]
    simpa [Function.comp_def, sampleBlock] using h₂
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (rateAtFidelity_meanSqError_le_of_power one_pos hi
      (Q := ∫ x, ∑ i, x i ^ 2 ∂(prob.map (sampleBlock X 1))) (by simp) hN)
  exact exists_hasRatePerTime_blockDistortion hX hstat (d := fun x y ↦ (x - y) ^ 2)
    (by unfold Function.uncurry; fun_prop) hfin hW

end InformationTheory
