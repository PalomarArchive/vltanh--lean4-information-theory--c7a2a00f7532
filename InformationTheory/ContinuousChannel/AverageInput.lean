module

public import InformationTheory.ContinuousChannel.CodingProduct
public import InformationTheory.RateDistortion.IndependentSamples

/-! # The average input of a memoryless channel

Let a channel act on the samples of a block independently, each through the kernel `κ₁`, and let `μ`
be a law of the input block. The average input is the average over `i` of the laws of the samples
`xᵢ`. The mutual information of a block is at most `n` times that of one sample with the average
input: with `q` the law of the received sample for the average input, the divergence of `μ ⊗ₘ κ`
from `μ × qⁿ` is `n` times the divergence of the joint law of one sample from the product of its
marginals, since the likelihood ratio of the block is the product of those of the samples; and the
mutual information of the block is at most its divergence from `μ × qⁿ`. This contains both the
bound `I(xⁿ; yⁿ) ≤ ∑ᵢ I(xᵢ; yᵢ)` and the concavity of the mutual information in the input law.

## Main definitions

* `InformationTheory.averageInput`

## Main statements

* `InformationTheory.compProd_eq_withDensity_prod`
* `InformationTheory.mutualInfoMeasure_compProd_le_averageInput`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real

open scoped ENNReal

namespace InformationTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}

/-- The average over `i` of the laws of the samples `xᵢ` of a block of law `μ`. -/
noncomputable def averageInput (μ : Measure (Fin n → X)) : Measure X :=
  (n : ℝ≥0∞)⁻¹ • ∑ i, μ.map fun x ↦ x i

theorem isProbabilityMeasure_averageInput (hn : 0 < n) (μ : Measure (Fin n → X))
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (averageInput μ) := by
  refine ⟨?_⟩
  have h : ∀ i : Fin n, μ.map (fun x ↦ x i) Set.univ = 1 := fun i ↦ by
    rw [Measure.map_apply (measurable_pi_apply i) MeasurableSet.univ]; simp
  simp only [averageInput, smul_apply, sum_apply, h, smul_eq_mul]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by simpa using hn.ne') (ENNReal.natCast_ne_top n)

/-- A function of one sample that is integrable for each sample of the block is integrable for the
average input. -/
theorem integrable_averageInput (hn : 0 < n) {μ : Measure (Fin n → X)} {f : X → ℝ}
    (hf : Measurable f) (h : ∀ i, Integrable (fun x ↦ f (x i)) μ) :
    Integrable f (averageInput μ) := by
  refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.2 (by simpa using hn.ne'))
  exact integrable_finsetSum_measure.2 fun i _ ↦
    (integrable_map_measure hf.aestronglyMeasurable (measurable_pi_apply i).aemeasurable).2 (h i)

/-- The mean of a function for the average input: `∫ f dμ̄ = (1/n) ∫ ∑ᵢ f(xᵢ) dμ`. -/
theorem integral_averageInput {μ : Measure (Fin n → X)} {f : X → ℝ} (hf : Measurable f)
    (h : ∀ i, Integrable (fun x ↦ f (x i)) μ) :
    ∫ x, f x ∂(averageInput μ) = (∫ x, ∑ i, f (x i) ∂μ) / n := by
  rw [averageInput, integral_smul_measure, integral_finsetSum_measure fun i _ ↦
    (integrable_map_measure hf.aestronglyMeasurable (measurable_pi_apply i).aemeasurable).2 (h i),
    integral_finsetSum _ fun i _ ↦ h i]
  rw [Finset.sum_congr rfl fun i _ ↦ integral_map (μ := μ) (measurable_pi_apply i).aemeasurable
    hf.aestronglyMeasurable]
  simp [div_eq_inv_mul]

/-- What holds almost everywhere for the average input holds almost surely for each sample. -/
theorem ae_apply_of_ae_averageInput {μ : Measure (Fin n → X)} {p : X → Prop}
    (h : ∀ᵐ x ∂averageInput μ, p x) (i : Fin n) : ∀ᵐ x ∂μ, p (x i) := by
  have hac : μ.map (fun x ↦ x i) ≪ averageInput μ := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    rw [averageInput, smul_apply, smul_eq_mul, mul_eq_zero] at hs
    have h0 := hs.resolve_left (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n))
    rw [sum_apply] at h0
    exact (Finset.sum_eq_zero_iff.1 h0) i (Finset.mem_univ i)
  exact ae_of_ae_map (measurable_pi_apply i).aemeasurable (hac.ae_le h)

variable {κ₁ : Kernel X Y} [IsMarkovKernel κ₁] {κ : Kernel (Fin n → X) (Fin n → Y)}
  [IsMarkovKernel κ]

/-- The law of the pair `(xᵢ, yᵢ)` for a channel acting on the samples independently. -/
theorem map_pair_compProd (μ : Measure (Fin n → X)) [IsProbabilityMeasure μ]
    (hκ : ∀ x, κ x = Measure.pi fun i ↦ κ₁ (x i)) (i : Fin n) :
    (μ ⊗ₘ κ).map (fun z ↦ (z.1 i, z.2 i)) = μ.map (fun x ↦ x i) ⊗ₘ κ₁ := by
  have hm := measurable_pair_apply (α := X) (β := Y) (n := n) i
  ext s hs
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs), Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) (measurable_pi_apply i)]
  refine lintegral_congr fun x ↦ ?_
  rw [← (measurePreserving_eval (fun i ↦ κ₁ (x i)) i).measure_preimage
    (measurable_prodMk_left hs).nullMeasurableSet, hκ]
  rfl

/-- The average pair for a channel acting on the samples independently is the joint law of one
sample with the average input. -/
theorem averagePair_compProd (μ : Measure (Fin n → X)) [IsProbabilityMeasure μ]
    (hκ : ∀ x, κ x = Measure.pi fun i ↦ κ₁ (x i)) :
    averagePair (μ ⊗ₘ κ) = averageInput μ ⊗ₘ κ₁ := by
  ext s hs
  rw [averagePair, averageInput, Measure.compProd_apply hs, lintegral_smul_measure,
    lintegral_finsetSum_measure, smul_apply, sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_pair_compProd μ hκ i, Measure.compProd_apply hs]

/-- If the joint law of one sample with the average input has the density `r` with respect to
`μ̄ × q`, the joint law of the block has the density `∏ᵢ r(xᵢ, yᵢ)` with respect to `μ × qⁿ`. -/
theorem compProd_eq_withDensity_prod (hn : 0 < n) (μ : Measure (Fin n → X))
    [IsProbabilityMeasure μ] (hκ : ∀ x, κ x = Measure.pi fun i ↦ κ₁ (x i)) (q : Measure Y)
    [IsProbabilityMeasure q] {r : X × Y → ℝ≥0∞} (hr : Measurable r)
    (h : averageInput μ ⊗ₘ κ₁ = ((averageInput μ).prod q).withDensity r) :
    μ ⊗ₘ κ = (μ.prod (Measure.pi fun _ : Fin n ↦ q)).withDensity
      fun z ↦ ∏ i, r (z.1 i, z.2 i) := by
  have hprob := isProbabilityMeasure_averageInput hn μ
  set ν := (μ.prod (Measure.pi fun _ : Fin n ↦ q)).withDensity fun z ↦ ∏ i, r (z.1 i, z.2 i)
    with hν
  have hRm : Measurable fun z : (Fin n → X) × (Fin n → Y) ↦ ∏ i, r (z.1 i, z.2 i) :=
    Finset.measurable_prod _ fun i _ ↦ hr.comp (measurable_pair_apply i)
  -- the kernel for one sample, on one measurable set
  have h1 : ∀ t, MeasurableSet t →
      ∀ᵐ a ∂averageInput μ, κ₁ a t = ∫⁻ y in t, r (a, y) ∂q := by
    intro t ht
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (κ₁.measurable_coe ht)
      hr.lintegral_prod_right' fun s hs _ ↦ ?_
    rw [← Measure.compProd_apply_prod hs ht, h, withDensity_apply _ (hs.prod ht),
      ← Measure.prod_restrict, lintegral_prod _ hr.aemeasurable]
  -- the products of a measurable set and of a box
  have hbox : ∀ (s : Set (Fin n → X)) (t : Fin n → Set Y), MeasurableSet s →
      (∀ i, MeasurableSet (t i)) → (μ ⊗ₘ κ) (s ×ˢ Set.univ.pi t) = ν (s ×ˢ Set.univ.pi t) := by
    intro s t hs ht
    rw [Measure.compProd_apply_prod hs (.univ_pi ht), hν,
      withDensity_apply _ (hs.prod (.univ_pi ht)), ← Measure.prod_restrict,
      lintegral_prod _ hRm.aemeasurable]
    refine setLIntegral_congr_fun_ae hs ?_
    have h2 : ∀ᵐ x ∂μ, ∀ i, κ₁ (x i) (t i) = ∫⁻ y in t i, r (x i, y) ∂q :=
      ae_all_iff.2 fun i ↦ ae_apply_of_ae_averageInput (h1 (t i) (ht i)) i
    filter_upwards [h2] with x hx _
    rw [hκ, Measure.pi_pi, setLIntegral_pi_prod_eval (fun _ : Fin n ↦ q)
      (f := fun i y ↦ r (x i, y)) (fun i ↦ hr.comp measurable_prodMk_left) ht]
    exact Finset.prod_congr rfl fun i _ ↦ hx i
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  -- for a fixed set of inputs, two finite measures that agree on the boxes
  have hν1 : ν Set.univ = 1 := by
    have h2 := hbox Set.univ (fun _ ↦ Set.univ) .univ fun _ ↦ .univ
    rw [Set.pi_univ, Set.univ_prod_univ, measure_univ] at h2
    exact h2.symm
  have hνf : IsFiniteMeasure ν := ⟨by rw [hν1]; exact ENNReal.one_lt_top⟩
  have h3 : ((μ ⊗ₘ κ).restrict (s ×ˢ Set.univ)).map Prod.snd =
      (ν.restrict (s ×ˢ Set.univ)).map Prod.snd := by
    have happ : ∀ (ρ : Measure ((Fin n → X) × (Fin n → Y))) (u : Set (Fin n → Y)),
        MeasurableSet u → (ρ.restrict (s ×ˢ Set.univ)).map Prod.snd u = ρ (s ×ˢ u) := by
      intro ρ u hu
      rw [Measure.map_apply measurable_snd hu, Measure.restrict_apply (measurable_snd hu)]
      congr 1
      ext z
      simp [and_comm]
    refine ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      have hu' : ∀ i, MeasurableSet (u i) := fun i ↦ hu i (Set.mem_univ i)
      rw [happ _ _ (.univ_pi hu'), happ _ _ (.univ_pi hu')]
      exact hbox s u hs hu'
    · rw [happ _ _ .univ, happ _ _ .univ, ← Set.pi_univ (Set.univ : Set (Fin n))]
      exact hbox s (fun _ ↦ Set.univ) hs fun _ ↦ .univ
  have h4 := congrArg (fun ρ : Measure (Fin n → Y) ↦ ρ t) h3
  simp only [Measure.map_apply measurable_snd ht, Measure.restrict_apply (measurable_snd ht)] at h4
  have h5 : (Prod.snd ⁻¹' t : Set ((Fin n → X) × (Fin n → Y))) ∩ s ×ˢ Set.univ = s ×ˢ t := by
    ext z
    simp [and_comm]
  rwa [h5] at h4

/-- **The mutual information of a block** sent through a channel acting on the samples
independently is at most `n` times the mutual information of one sample with the average input. -/
theorem mutualInfoMeasure_compProd_le_averageInput (hn : 0 < n) (μ : Measure (Fin n → X))
    [IsProbabilityMeasure μ] (hκ : ∀ x, κ x = Measure.pi fun i ↦ κ₁ (x i)) :
    mutualInfoMeasure (μ ⊗ₘ κ) ≤ n * mutualInfoMeasure (averageInput μ ⊗ₘ κ₁) := by
  have hprob := isProbabilityMeasure_averageInput hn μ
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  set Pa := averageInput μ ⊗ₘ κ₁ with hPa
  by_cases hfin : mutualInfoMeasure Pa = ⊤
  · rw [hfin, ENNReal.mul_top hn0]
    exact le_top
  set q := Pa.snd with hq
  have hmut : mutualInfoMeasure Pa = klDiv Pa ((averageInput μ).prod q) := by
    rw [mutualInfoMeasure, ← hq, hPa, Measure.fst_compProd]
  rw [hmut] at hfin ⊢
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.1 hfin
  set r := Pa.rnDeriv ((averageInput μ).prod q) with hr
  have hrm : Measurable r := Measure.measurable_rnDeriv _ _
  have hdens := compProd_eq_withDensity_prod hn μ hκ q hrm
    (Measure.withDensity_rnDeriv_eq _ _ hac).symm
  set P := μ ⊗ₘ κ with hP
  set Q := μ.prod (Measure.pi fun _ : Fin n ↦ q) with hQ
  have hRm : Measurable fun z : (Fin n → X) × (Fin n → Y) ↦ ∏ i, r (z.1 i, z.2 i) :=
    Finset.measurable_prod _ fun i _ ↦ hrm.comp (measurable_pair_apply i)
  have hPQ : P ≪ Q := hdens ▸ withDensity_absolutelyContinuous _ _
  -- the law of each pair is absolutely continuous with respect to the average pair
  have hle : ∀ i, P.map (fun z ↦ (z.1 i, z.2 i)) ≤ (n : ℝ≥0∞) • Pa := by
    intro i
    rw [hPa, ← averagePair_compProd μ hκ, averagePair, smul_smul, ENNReal.mul_inv_cancel hn0
      (ENNReal.natCast_ne_top n), one_smul]
    exact Measure.le_iff.2 fun s _ ↦ by
      rw [sum_apply]
      exact Finset.single_le_sum (f := fun i ↦ P.map (fun z ↦ (z.1 i, z.2 i)) s)
        (fun _ _ ↦ zero_le) (Finset.mem_univ i)
  have hposa : ∀ᵐ z ∂Pa, 0 < r z ∧ r z < ⊤ :=
    (Measure.rnDeriv_pos hac).and (hac.ae_le (Measure.rnDeriv_lt_top _ _))
  have hpos : ∀ᵐ z ∂P, ∀ i, 0 < r (z.1 i, z.2 i) ∧ r (z.1 i, z.2 i) < ⊤ := by
    refine ae_all_iff.2 fun i ↦ ?_
    have h1 : P.map (fun z ↦ (z.1 i, z.2 i)) ≪ Pa :=
      (Measure.absolutelyContinuous_of_le (hle i)).trans Measure.smul_absolutelyContinuous
    exact ae_of_ae_map (measurable_pair_apply i).aemeasurable (h1.ae_le hposa)
  set L : X × Y → ℝ := llr Pa ((averageInput μ).prod q) with hL
  have hLm : Measurable L := measurable_llr _ _
  have hLi : ∀ i, Integrable (fun z : (Fin n → X) × (Fin n → Y) ↦ L (z.1 i, z.2 i)) P := by
    intro i
    refine (integrable_map_measure hLm.aestronglyMeasurable
      (measurable_pair_apply i).aemeasurable).1 ?_
    exact (hint.smul_measure (ENNReal.natCast_ne_top n)).mono_measure (hle i)
  have hllr : llr P Q =ᵐ[P] fun z ↦ ∑ i, L (z.1 i, z.2 i) := by
    have h1 : P.rnDeriv Q =ᵐ[Q] fun z ↦ ∏ i, r (z.1 i, z.2 i) := by
      conv_lhs => rw [hdens]
      exact Measure.rnDeriv_withDensity _ hRm
    filter_upwards [hPQ.ae_le h1, hpos] with z hz hz'
    rw [llr, hz, ENNReal.toReal_prod, log_prod fun i _ ↦
      (ENNReal.toReal_pos (hz' i).1.ne' (hz' i).2.ne).ne']
    rfl
  have hsum : Integrable (fun z : (Fin n → X) × (Fin n → Y) ↦ ∑ i, L (z.1 i, z.2 i)) P :=
    integrable_finsetSum _ fun i _ ↦ hLi i
  have hmean : ∫ z, ∑ i, L (z.1 i, z.2 i) ∂P = n * ∫ z, L z ∂Pa := by
    have h1 := integral_averagePair (P := P) hLm hLi
    rw [hP, averagePair_compProd μ hκ, ← hPa] at h1
    rw [h1]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
    rfl
  have h1 := mutualInfoMeasure_le_klDiv_prod P (Measure.pi fun _ : Fin n ↦ q)
  rw [hP, Measure.fst_compProd, ← hP, ← hQ, klDiv_of_ac_of_integrable hPQ (hsum.congr hllr.symm),
    integral_congr_ae hllr, hmean] at h1
  refine h1.trans (le_of_eq ?_)
  rw [klDiv_of_ac_of_integrable hac hint, ← ENNReal.ofReal_natCast n,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  simp [hL]

end InformationTheory
