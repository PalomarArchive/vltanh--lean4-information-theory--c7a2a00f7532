module

public import InformationTheory.EntropyPower.Basic
public import InformationTheory.Ensembles.Density
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Probability.HasLaw
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Sequences of samples and their entropy per sample

A band-limited ensemble of functions of time is described by its samples at the points `k / 2W`,
`k ∈ ℤ`: a sequence `X : ℤ → Ω → ℝ` of random variables on a probability space `(Ω, P)`. The
sequence is stationary if the shift by one sample preserves its law, and ergodic if the shift is
ergodic for its law. `p n` is the joint density of the `n` successive samples
`X 0, …, X (n - 1)`; the entropy per sample (per degree of freedom) is `H = lim H(p n) / n`.

Independent samples with a common density `f` have the product densities and the entropy `H(f)` per
sample. For centred Gaussian samples of variance `N` it is `log √(2πeN)`, the largest entropy per
sample of any stationary sequence of power `E X₀² = N`; so the entropy power `exp (2H) / (2πe)` of a
stationary sequence is at most its power. With `2W` samples per unit of time, the entropy per unit
of time is `2W H`.

## Main definitions

* `InformationTheory.sampleBlock`, `InformationTheory.sampleLaw`, `InformationTheory.sampleShift`
* `InformationTheory.IsStationarySequence`, `InformationTheory.IsErgodicSequence`
* `InformationTheory.HasBlockDensities`, `InformationTheory.HasDiffEntropyRate`

## Main statements

* `InformationTheory.hasBlockDensities_of_iIndepFun`, `InformationTheory.hasDiffEntropyRate_prod`:
  independent samples with a common density.
* `InformationTheory.hasBlockDensities_of_iIndepFun_gaussian`,
  `InformationTheory.diffEntropy_prod_gaussianPDFReal`,
  `InformationTheory.hasDiffEntropyRate_prod_gaussianPDFReal`: independent Gaussian samples.
* `InformationTheory.HasDiffEntropyRate.le_log_sqrt`,
  `InformationTheory.HasDiffEntropyRate.entropyPowerOf_le`: maximum entropy for a given power.
* `InformationTheory.HasDiffEntropyRate.tendsto_div_time`: the entropy per unit of time.
-/

@[expose] public section

open MeasureTheory Real ProbabilityTheory Filter Topology

namespace InformationTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The vector `(X 0, …, X (n - 1))` of `n` successive samples. -/
def sampleBlock (X : ℤ → Ω → ℝ) (n : ℕ) (ω : Ω) : Fin n → ℝ :=
  fun i ↦ X ((i : ℕ) : ℤ) ω

/-- The law of the sequence of samples, a measure on `ℤ → ℝ`. -/
noncomputable def sampleLaw (X : ℤ → Ω → ℝ) (P : Measure Ω) : Measure (ℤ → ℝ) :=
  P.map fun ω k ↦ X k ω

/-- The shift by one sample. -/
def sampleShift (x : ℤ → ℝ) : ℤ → ℝ :=
  fun k ↦ x (k + 1)

/-- The sequence of samples is stationary: the shift by one sample preserves its law. -/
def IsStationarySequence (X : ℤ → Ω → ℝ) (P : Measure Ω) : Prop :=
  MeasurePreserving sampleShift (sampleLaw X P) (sampleLaw X P)

/-- The sequence of samples is ergodic: the shift by one sample is ergodic for its law. -/
def IsErgodicSequence (X : ℤ → Ω → ℝ) (P : Measure Ω) : Prop :=
  Ergodic sampleShift (sampleLaw X P)

/-- `p n` is a joint density of the `n` successive samples `X 0, …, X (n - 1)`, for every `n`: a
nonnegative function, measurable up to a Lebesgue null set, such that the law of the samples is
`p n` times Lebesgue measure. Measurability is part of the meaning: `Measure.withDensity` of a
nonmeasurable function sees only a measurable function below it. -/
def HasBlockDensities (X : ℤ → Ω → ℝ) (P : Measure Ω) (p : (n : ℕ) → (Fin n → ℝ) → ℝ) :
    Prop :=
  ∀ n, (∀ x, 0 ≤ p n x) ∧ AEMeasurable (p n) volume ∧
    P.map (sampleBlock X n) = volume.withDensity fun x ↦ ENNReal.ofReal (p n x)

/-- The entropy per sample of the densities `p n` of `n` successive samples is `H`:
`H(p n) / n → H`. -/
def HasDiffEntropyRate (p : (n : ℕ) → (Fin n → ℝ) → ℝ) (H : ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ diffEntropy (p n) / n) atTop (𝓝 H)

theorem HasBlockDensities.isDensityOf {X : ℤ → Ω → ℝ} {P : Measure Ω}
    {p : (n : ℕ) → (Fin n → ℝ) → ℝ} (h : HasBlockDensities X P p) (n : ℕ) :
    IsDensityOf (p n) (sampleBlock X n) P volume :=
  ⟨(h n).1, (h n).2.1, (h n).2.2⟩

theorem measurable_sampleBlock {X : ℤ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (n : ℕ) :
    Measurable (sampleBlock X n) :=
  Measurable.of_eval fun _ ↦ hX _

theorem measurable_sampleShift : Measurable sampleShift :=
  Measurable.of_eval fun k ↦ measurable_pi_apply (k + 1)

theorem iterate_sampleShift (m : ℕ) (x : ℤ → ℝ) (k : ℤ) :
    sampleShift^[m] x k = x (k + m) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', sampleShift, ih]
    congr 1
    push_cast
    ring

/-- For a stationary sequence, the samples shifted by `m` have the same joint law as the
samples. -/
theorem IsStationarySequence.identDistrib {X : ℤ → Ω → ℝ} {P : Measure Ω}
    (hX : ∀ k, Measurable (X k)) (hstat : IsStationarySequence X P) (m : ℕ) :
    IdentDistrib (fun ω (k : ℤ) ↦ X (k + m) ω) (fun ω k ↦ X k ω) P P := by
  have hm : ∀ a : ℤ, Measurable fun ω (k : ℤ) ↦ X (k + a) ω := fun a ↦
    Measurable.of_eval fun k ↦ hX _
  have hm0 : Measurable fun ω (k : ℤ) ↦ X k ω := Measurable.of_eval fun k ↦ hX _
  refine ⟨(hm m).aemeasurable, hm0.aemeasurable, ?_⟩
  have h := (hstat.iterate m).map_eq
  rw [sampleLaw, Measure.map_map (measurable_sampleShift.iterate m) hm0] at h
  rw [← h]
  congr 1
  ext ω k
  simp [iterate_sampleShift]

section Product

/-- The product of laws of densities `fᵢ` has the density `x ↦ ∏ᵢ fᵢ(xᵢ)`. -/
theorem pi_withDensity_ofReal_family {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : ∀ i x, 0 ≤ f i x)
    (hfi : ∀ i, Integrable (f i)) :
    Measure.pi (fun i ↦ volume.withDensity fun x ↦ ENNReal.ofReal (f i x)) =
      volume.withDensity fun x : Fin n → ℝ ↦ ENNReal.ofReal (∏ i, f i (x i)) := by
  have : ∀ i, IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f i x)) := fun i ↦
    isFiniteMeasure_withDensity_ofReal (hfi i).2
  refine Measure.pi_eq fun s hs ↦ ?_
  have hint : Integrable fun x : Fin n → ℝ ↦ ∏ i, (s i).indicator (f i) (x i) :=
    Integrable.fintype_prod fun i ↦ (hfi i).indicator (hs i)
  have hind : ∀ x : Fin n → ℝ,
      (Set.univ.pi s).indicator (fun x ↦ ENNReal.ofReal (∏ i, f i (x i))) x =
        ENNReal.ofReal (∏ i, (s i).indicator (f i) (x i)) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      congr 1
      exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hx i trivial) _).symm
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _),
        ENNReal.ofReal_zero]
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [hind]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦
      Finset.prod_nonneg fun i _ ↦ Set.indicator_nonneg (fun y _ ↦ hf i y) _),
    integral_fintype_prod_volume_eq_prod, ENNReal.ofReal_prod_of_nonneg fun i _ ↦
      integral_nonneg fun y ↦ Set.indicator_nonneg (fun y _ ↦ hf i y) _]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [withDensity_apply _ (hs i), integral_indicator (hs i),
    ofReal_integral_eq_lintegral_ofReal (hfi i).integrableOn (ae_of_all _ (hf i))]

/-- The product of `n` copies of the law of density `f` has the density `x ↦ ∏ᵢ f (xᵢ)`. -/
theorem pi_withDensity_ofReal (n : ℕ) {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (hfi : Integrable f) :
    Measure.pi (fun _ : Fin n ↦ volume.withDensity fun x ↦ ENNReal.ofReal (f x)) =
      volume.withDensity fun x : Fin n → ℝ ↦ ENNReal.ofReal (∏ i, f (x i)) :=
  pi_withDensity_ofReal_family (fun _ ↦ hf) fun _ ↦ hfi

/-- Independent samples with the common density `f` have the product densities. -/
theorem hasBlockDensities_of_iIndepFun {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℤ → Ω → ℝ} {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (hfm : AEMeasurable f)
    (hX : ∀ k, Measurable (X k)) (hind : iIndepFun X P)
    (hlaw : ∀ k, HasLaw (X k) (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) P) :
    HasBlockDensities X P fun _ x ↦ ∏ i, f (x i) := by
  have hfi : Integrable f := by
    refine ⟨hfm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf)).2 ?_⟩
    have h : (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) Set.univ = 1 := by
      rw [← (hlaw 0).map_eq, Measure.map_apply (hX 0) MeasurableSet.univ, Set.preimage_univ,
        measure_univ]
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h
    rw [h]
    exact ENNReal.one_lt_top
  refine fun n ↦ ⟨fun x ↦ Finset.prod_nonneg fun i _ ↦ hf _,
    (Integrable.fintype_prod (f := fun _ : Fin n ↦ f) fun _ ↦ hfi).aemeasurable, ?_⟩
  have hinj : Function.Injective fun i : Fin n ↦ ((i : ℕ) : ℤ) := fun i j h ↦ by
    simpa [Fin.ext_iff] using h
  have h := (iIndepFun_iff_map_fun_eq_pi_map fun i : Fin n ↦
    (hX ((i : ℕ) : ℤ)).aemeasurable).1 (hind.precomp hinj)
  simp_rw [fun k ↦ (hlaw k).map_eq] at h
  rw [← pi_withDensity_ofReal n hf hfi]
  exact h

private theorem negMulLog_fintype_prod {n : ℕ} (f : ℝ → ℝ) (x : Fin n → ℝ) :
    negMulLog (∏ i, f (x i)) =
      ∑ i, ∏ j, (if j = i then fun y ↦ negMulLog (f y) else f) (x j) := by
  by_cases h0 : ∃ i, f (x i) = 0
  · obtain ⟨i, hi⟩ := h0
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, negMulLog_zero]
    refine (Finset.sum_eq_zero fun k _ ↦ Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
    split_ifs <;> simp [hi]
  · push Not at h0
    rw [negMulLog, log_prod fun i _ ↦ h0 i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have he : ∏ j ∈ Finset.univ.erase i,
        (if j = i then fun y ↦ negMulLog (f y) else f) (x j) =
        ∏ j ∈ Finset.univ.erase i, f (x j) :=
      Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
    rw [he]
    simp only [↓reduceIte, negMulLog]
    ring

private theorem integrable_prod_ite {n : ℕ} {f : ℝ → ℝ} (hfi : Integrable f)
    (hint : Integrable fun x ↦ negMulLog (f x)) (i : Fin n) : Integrable fun x : Fin n → ℝ ↦
      ∏ j, (if j = i then fun y ↦ negMulLog (f y) else f) (x j) :=
  Integrable.fintype_prod fun j ↦ by split_ifs; exacts [hint, hfi]

/-- The product of `n` copies of a density of finite entropy has finite entropy. -/
theorem integrable_negMulLog_fintype_prod (n : ℕ) {f : ℝ → ℝ} (hfi : Integrable f)
    (hint : Integrable fun x ↦ negMulLog (f x)) :
    Integrable fun x : Fin n → ℝ ↦ negMulLog (∏ i, f (x i)) := by
  simp_rw [negMulLog_fintype_prod]
  exact integrable_finsetSum _ fun i _ ↦ integrable_prod_ite hfi hint i

/-- The product of `n` copies of a density `f` of finite entropy has the entropy `n H(f)`. -/
theorem diffEntropy_prod (n : ℕ) {f : ℝ → ℝ} (hf : IsProbDensity f)
    (hint : Integrable fun x ↦ negMulLog (f x)) :
    diffEntropy (fun x : Fin n → ℝ ↦ ∏ i, f (x i)) = n * diffEntropy f := by
  rw [diffEntropy]
  simp_rw [negMulLog_fintype_prod]
  rw [integral_finsetSum _ fun i _ ↦ integrable_prod_ite hf.2.1 hint i]
  have hv : ∀ i : Fin n, ∫ x : Fin n → ℝ,
      ∏ j, (if j = i then fun y ↦ negMulLog (f y) else f) (x j) = diffEntropy f := by
    intro i
    rw [integral_fintype_prod_volume_eq_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      Finset.prod_eq_one fun j hj ↦ by simp [Finset.ne_of_mem_erase hj, hf.2.2]]
    simp [diffEntropy]
  simp [hv]

/-- Independent samples with a common density `f` of finite entropy have the entropy `H(f)` per
sample. -/
theorem hasDiffEntropyRate_prod {f : ℝ → ℝ} (hf : IsProbDensity f)
    (hint : Integrable fun x ↦ negMulLog (f x)) :
    HasDiffEntropyRate (fun _ x ↦ ∏ i, f (x i)) (diffEntropy f) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [diffEntropy_prod n hf hint, mul_div_cancel_left₀ _ hn']

end Product

variable {P : Measure Ω} [IsProbabilityMeasure P]

section Gaussian

/-- Independent centred Gaussian samples of variance `N` have the product densities. -/
theorem hasBlockDensities_of_iIndepFun_gaussian {X : ℤ → Ω → ℝ} {N : ℝ} (hN : 0 < N)
    (hX : ∀ k, Measurable (X k)) (hind : iIndepFun X P)
    (hlaw : ∀ k, HasLaw (X k) (gaussianReal 0 N.toNNReal) P) :
    HasBlockDensities X P fun _ x ↦ ∏ i, gaussianPDFReal 0 N.toNNReal (x i) := by
  have h := gaussianReal_of_var_ne_zero 0 (Real.toNNReal_pos.2 hN).ne'
  exact hasBlockDensities_of_iIndepFun (gaussianPDFReal_nonneg _ _)
    (measurable_gaussianPDFReal _ _).aemeasurable hX hind fun k ↦ h ▸ hlaw k

/-- `log φ(x) = -(1/2) log (2πN) - x² / 2N` for the centred Gaussian density of variance `N`. -/
theorem log_gaussianPDFReal_zero {N : ℝ} (hN : 0 < N) (x : ℝ) :
    log (gaussianPDFReal 0 N.toNNReal x) = -(1 / 2 * log (2 * π * N)) - x ^ 2 / (2 * N) := by
  rw [gaussianPDFReal, Real.coe_toNNReal N hN.le, log_mul (by positivity) (exp_pos _).ne', log_exp,
    log_inv, log_sqrt (by positivity)]
  ring

theorem integrable_sq_mul_gaussianPDFReal_zero (v : NNReal) :
    Integrable fun x ↦ x ^ 2 * gaussianPDFReal 0 v x := by
  by_cases hv : v = 0
  · simp [hv]
  have h := (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq
  rw [gaussianReal_of_var_ne_zero _ hv, integrable_withDensity_iff
    (measurable_gaussianPDF 0 v) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at h
  simpa using h

/-- The Gaussian density has finite entropy. -/
theorem integrable_negMulLog_gaussianPDFReal {N : ℝ} (hN : 0 < N) :
    Integrable fun x ↦ negMulLog (gaussianPDFReal 0 N.toNNReal x) := by
  have h : (fun x ↦ negMulLog (gaussianPDFReal 0 N.toNNReal x)) = fun x ↦
      1 / 2 * log (2 * π * N) * gaussianPDFReal 0 N.toNNReal x +
        1 / (2 * N) * (x ^ 2 * gaussianPDFReal 0 N.toNNReal x) := by
    ext x
    rw [negMulLog, log_gaussianPDFReal_zero hN]
    ring
  rw [h]
  exact ((integrable_gaussianPDFReal _ _).const_mul _).add
    ((integrable_sq_mul_gaussianPDFReal_zero _).const_mul _)

/-- The product of `n` centred Gaussian densities of variance `N` has entropy
`n log √(2πeN)`. -/
theorem diffEntropy_prod_gaussianPDFReal (n : ℕ) {N : ℝ} (hN : 0 < N) :
    diffEntropy (fun x : Fin n → ℝ ↦ ∏ i, gaussianPDFReal 0 N.toNNReal (x i)) =
      n * log √(2 * π * exp 1 * N) := by
  rw [diffEntropy_prod n ⟨gaussianPDFReal_nonneg _ _, integrable_gaussianPDFReal _ _,
      integral_gaussianPDFReal_eq_one 0 (Real.toNNReal_pos.2 hN).ne'⟩
    (integrable_negMulLog_gaussianPDFReal hN)]
  have h := diffEntropy_gaussianPDFReal 0 (sqrt_pos.2 hN)
  rw [sq_sqrt hN.le] at h
  rw [h, ← sqrt_mul (by positivity)]

/-- Independent centred Gaussian samples of variance `N` have the entropy `log √(2πeN)` per
sample. -/
theorem hasDiffEntropyRate_prod_gaussianPDFReal {N : ℝ} (hN : 0 < N) :
    HasDiffEntropyRate (fun _ x ↦ ∏ i, gaussianPDFReal 0 N.toNNReal (x i))
      (log √(2 * π * exp 1 * N)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [diffEntropy_prod_gaussianPDFReal n hN]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- `-log ∏ᵢ φ(xᵢ) = ∑ᵢ ((1/2) log (2πN) + xᵢ² / 2N)` for the centred Gaussian density `φ` of
variance `N`. -/
theorem neg_log_prod_gaussianPDFReal {ι : Type*} (s : Finset ι) {N : ℝ} (hN : 0 < N) (x : ι → ℝ) :
    -log (∏ i ∈ s, gaussianPDFReal 0 N.toNNReal (x i)) =
      ∑ i ∈ s, (1 / 2 * log (2 * π * N) + x i ^ 2 / (2 * N)) := by
  rw [log_prod fun i _ ↦ (gaussianPDFReal_pos _ _ _ (Real.toNNReal_pos.2 hN).ne').ne',
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [log_gaussianPDFReal_zero hN]
  ring

end Gaussian

section Power

variable {X : ℤ → Ω → ℝ} {p : (n : ℕ) → (Fin n → ℝ) → ℝ} {H : ℝ}

omit [IsProbabilityMeasure P] in
/-- The samples of a stationary sequence have the same law. -/
theorem IsStationarySequence.identDistrib_apply (hX : ∀ k, Measurable (X k))
    (hstat : IsStationarySequence X P) (m : ℕ) : IdentDistrib (X m) (X 0) P P := by
  have h := (hstat.identDistrib hX m).comp (measurable_pi_apply (0 : ℤ))
  simpa [Function.comp_def] using h

/-- The block densities of a sequence of samples are probability densities. -/
theorem HasBlockDensities.isProbDensity (hX : ∀ k, Measurable (X k))
    (hp : HasBlockDensities X P p) (n : ℕ) : IsProbDensity (p n) :=
  (hp.isDensityOf n).isProbDensity (measurable_sampleBlock hX n)

omit [IsProbabilityMeasure P] in
/-- The second moment of the block density of `n` samples is the sum of the mean squared samples. -/
theorem HasBlockDensities.integrable_and_integral_sum_sq (hX : ∀ k, Measurable (X k))
    (hp : HasBlockDensities X P p) (h₂ : ∀ k, Integrable (fun ω ↦ X k ω ^ 2) P) (n : ℕ) :
    Integrable (fun x ↦ (∑ i, x i ^ 2) * p n x) ∧
      ∫ x, (∑ i, x i ^ 2) * p n x = ∑ i : Fin n, ∫ ω, X (i : ℕ) ω ^ 2 ∂P := by
  have hd := hp.isDensityOf n
  have hB := measurable_sampleBlock hX n
  have hF : Measurable fun x : Fin n → ℝ ↦ ∑ i, x i ^ 2 := by fun_prop
  simp_rw [mul_comm _ (p n _)]
  refine ⟨(hd.integrable_comp_iff hB hF.aemeasurable).1
    (integrable_finsetSum _ fun i _ ↦ h₂ _), ?_⟩
  rw [← hd.integral_comp hB hF.aemeasurable]
  exact integral_finsetSum _ fun (i : Fin n) _ ↦ h₂ _

omit [IsProbabilityMeasure P] in
/-- The second moment of the density of `n` samples of a stationary sequence is `n E X₀²`. -/
theorem IsStationarySequence.integrable_and_integral_sum_sq (hX : ∀ k, Measurable (X k))
    (hstat : IsStationarySequence X P) (h₂ : Integrable (fun ω ↦ X 0 ω ^ 2) P)
    (hp : HasBlockDensities X P p) (n : ℕ) :
    Integrable (fun x ↦ (∑ i, x i ^ 2) * p n x) ∧
      ∫ x, (∑ i, x i ^ 2) * p n x = n * ∫ ω, X 0 ω ^ 2 ∂P := by
  have hid : ∀ k : ℤ, IdentDistrib (fun ω ↦ X k ω ^ 2) (fun ω ↦ X 0 ω ^ 2) P P := fun k ↦ by
    refine IdentDistrib.comp ?_ (measurable_id.pow_const 2)
    obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
    · exact hstat.identDistrib_apply hX m
    · have h := (hstat.identDistrib hX m).comp (measurable_pi_apply (-m : ℤ))
      simpa [Function.comp_def] using h.symm
  obtain ⟨h, h'⟩ := hp.integrable_and_integral_sum_sq hX (fun k ↦ (hid k).integrable_iff.2 h₂) n
  exact ⟨h, by simp [h', (hid _).integral_eq]⟩

/-- The power of a sequence with a density is positive. -/
theorem HasBlockDensities.integral_sq_pos (hX : ∀ k, Measurable (X k))
    (hp : HasBlockDensities X P p) (h₂ : Integrable (fun ω ↦ X 0 ω ^ 2) P) :
    0 < ∫ ω, X 0 ω ^ 2 ∂P := by
  refine (integral_nonneg fun ω ↦ sq_nonneg _).lt_of_ne fun h ↦ ?_
  have h1 := (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg (X 0 ω)) h₂).1 h.symm
  have h2 : ∀ᵐ ω ∂P, sampleBlock X 1 ω ≠ 0 := by
    refine (hp.isDensityOf 1).ae_comp (q := fun x ↦ x ≠ 0) (measurable_sampleBlock hX 1) ?_
    have : ∀ᵐ x : Fin 1 → ℝ, x ≠ 0 := by simp [ae_iff]
    filter_upwards [this] with x hx _ using hx
  obtain ⟨ω, h3, h4⟩ := (h1.and h2).exists
  refine h4 (funext fun i ↦ ?_)
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  simpa [sampleBlock] using h3

/-- The entropy of `n` samples of a stationary sequence of power `E X₀² = N` is at most
`n log √(2πeN)`: the second moments of the samples have the sum `n N`, and white Gaussian noise has
the largest entropy for its second moments. -/
theorem diffEntropy_le_of_isStationarySequence (hX : ∀ k, Measurable (X k))
    (hstat : IsStationarySequence X P) (hp : HasBlockDensities X P p) (n : ℕ)
    (hint : Integrable fun x ↦ negMulLog (p n x)) (h₂ : Integrable (fun ω ↦ X 0 ω ^ 2) P) :
    diffEntropy (p n) ≤ n * log √(2 * π * exp 1 * ∫ ω, X 0 ω ^ 2 ∂P) := by
  have hN := hp.integral_sq_pos hX h₂
  set N := ∫ ω, X 0 ω ^ 2 ∂P with hNdef
  obtain ⟨h1, h3⟩ := hstat.integrable_and_integral_sum_sq hX h₂ hp n
  refine (diffEntropy_le_of_secondMoment (hp.isProbDensity hX n) hint h1 0 hN).trans_eq ?_
  simp only [Pi.zero_apply, sub_zero, h3, ← hNdef]
  rw [log_sqrt (by positivity), show 2 * π * exp 1 * N = 2 * π * N * exp 1 by ring,
    log_mul (by positivity) (exp_pos 1).ne', log_exp]
  field_simp

/-- A stationary sequence of power `E X₀² = N` has entropy at most `log √(2πeN)` per sample, the
entropy of independent Gaussian samples of variance `N`. -/
theorem HasDiffEntropyRate.le_log_sqrt (hH : HasDiffEntropyRate p H)
    (hX : ∀ k, Measurable (X k)) (hstat : IsStationarySequence X P) (hp : HasBlockDensities X P p)
    (hint : ∀ n, Integrable fun x ↦ negMulLog (p n x))
    (h₂ : Integrable (fun ω ↦ X 0 ω ^ 2) P) :
    H ≤ log √(2 * π * exp 1 * ∫ ω, X 0 ω ^ 2 ∂P) := by
  refine le_of_tendsto hH ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [div_le_iff₀' (by exact_mod_cast hn)]
  exact diffEntropy_le_of_isStationarySequence hX hstat hp n (hint n) h₂

/-- The entropy power `exp (2H) / (2πe)` of a stationary sequence is at most its power
`E X₀²`. -/
theorem HasDiffEntropyRate.entropyPowerOf_le (hH : HasDiffEntropyRate p H)
    (hX : ∀ k, Measurable (X k)) (hstat : IsStationarySequence X P) (hp : HasBlockDensities X P p)
    (hint : ∀ n, Integrable fun x ↦ negMulLog (p n x))
    (h₂ : Integrable (fun ω ↦ X 0 ω ^ 2) P) :
    entropyPowerOf H ≤ ∫ ω, X 0 ω ^ 2 ∂P := by
  rw [← entropyPowerOf_log_sqrt (hp.integral_sq_pos hX h₂)]
  unfold entropyPowerOf
  gcongr
  exact hH.le_log_sqrt hX hstat hp hint h₂

end Power

/-- With `2W` samples per unit of time, the entropy of the samples in a time `T`, divided by
`T`, tends to `2W H`. -/
theorem HasDiffEntropyRate.tendsto_div_time {p : (n : ℕ) → (Fin n → ℝ) → ℝ} {H : ℝ}
    (hH : HasDiffEntropyRate p H) {W : ℝ} (hW : 0 < W) :
    Tendsto (fun T : ℝ ↦ diffEntropy (p ⌊2 * W * T⌋₊) / T) atTop (𝓝 (2 * W * H)) := by
  have hW2 : 0 < 2 * W := by positivity
  have h1 : Tendsto (fun T : ℝ ↦ ⌊2 * W * T⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop hW2)
  have h2 : Tendsto (fun T : ℝ ↦ (⌊2 * W * T⌋₊ : ℝ) / T) atTop (𝓝 (2 * W)) :=
    tendsto_nat_floor_mul_div_atTop hW2.le
  refine (h2.mul (hH.comp h1)).congr' ?_
  filter_upwards [h1.eventually_gt_atTop 0] with T hT
  have : ((⌊2 * W * T⌋₊ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  simp only [Function.comp_apply]
  field_simp

end InformationTheory
