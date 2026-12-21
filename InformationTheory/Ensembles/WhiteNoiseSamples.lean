module

public import InformationTheory.Ensembles.BandLimited
public import InformationTheory.Ensembles.WhiteNoise

/-! # The samples of band-limited white noise

Band-limited white noise is the law of `t ↦ ∑ₙ aₙ sinc (π (2Wt - n))` for independent centred
Gaussian coefficients `aₙ` of variance `N`. It is an ensemble limited to the band `W`, and its
samples at the points `k / 2W` are the `aₖ`: their blocks have the product Gaussian densities, which
are continuous and of finite entropy, with the entropy `log √(2πeN)` per sample.

## Main statements

* `InformationTheory.isBandLimitedEnsemble_sincSeries_gaussian`
* `InformationTheory.hasBlockDensities_samplesAt_sincSeries_gaussian`
* `InformationTheory.exists_isErgodicEnsemble_isBandLimitedEnsemble`: an ergodic band-limited
  ensemble with continuous block densities of finite entropy and a finite entropy per sample.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

namespace InformationTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {a : ℤ → Ω → ℝ} {W N : ℝ}

theorem measurable_sincSeries_coeff (ha : ∀ n, Measurable (a n)) :
    Measurable fun ω ↦ sincSeries W fun n ↦ a n ω := by
  refine Measurable.of_eval fun t ↦ ?_
  exact (StronglyMeasurable.limUnder fun M ↦ (Finset.measurable_fun_sum _ fun n _ ↦
    (ha n).mul_const _).stronglyMeasurable).measurable

/-- The samples of a cardinal series are its coefficients. -/
theorem samplesAt_sincSeries (hW : 0 < W) (x : ℤ → ℝ) (k : ℤ) :
    samplesAt W k (sincSeries W x) = x k :=
  sincSeries_div hW x k

variable [IsProbabilityMeasure P]

/-- Band-limited white noise is an ensemble limited to the band `W`. -/
theorem isBandLimitedEnsemble_sincSeries_gaussian (hW : 0 < W) (ha : ∀ n, Measurable (a n))
    (hind : iIndepFun a P) (hlaw : ∀ n, HasLaw (a n) (gaussianReal 0 N.toNNReal) P) :
    IsBandLimitedEnsemble W (P.map fun ω ↦ sincSeries W fun n ↦ a n ω) := by
  intro t
  have hF := measurable_sincSeries_coeff (W := W) ha
  set S : ℕ → (ℝ → ℝ) → ℝ := fun M f ↦
    ∑ n ∈ Finset.Icc (-(M : ℤ)) M, f (n / (2 * W)) * sinc (π * (2 * W * t - n)) with hS
  have hSm : ∀ M, Measurable (S M) := fun M ↦ Finset.measurable_fun_sum _ fun n _ ↦
    (measurable_pi_apply _).mul_const _
  have hms : MeasurableSet {f : ℝ → ℝ | Tendsto (fun M ↦ S M f) atTop (𝓝 (f t))} :=
    measurableSet_tendsto_fun (f := S) hSm (measurable_pi_apply t)
  have key : ∀ᵐ ω ∂P, Tendsto (fun M ↦ S M (sincSeries W fun n ↦ a n ω)) atTop
      (𝓝 (sincSeries W (fun n ↦ a n ω) t)) := by
    filter_upwards [ae_exists_tendsto_sinc_gaussian hW ha hind hlaw t] with ω hω
    have h1 : ∀ M, S M (sincSeries W fun n ↦ a n ω) =
        ∑ n ∈ Finset.Icc (-(M : ℤ)) M, a n ω * sinc (π * (2 * W * t - n)) := fun M ↦
      Finset.sum_congr rfl fun n _ ↦ by rw [sincSeries_div hW]
    simp_rw [h1]
    exact tendsto_nhds_limUnder hω
  exact (ae_map_iff hF.aemeasurable hms).2 key

/-- The samples of band-limited white noise of power `N` have the product Gaussian densities. -/
theorem hasBlockDensities_samplesAt_sincSeries_gaussian (hW : 0 < W) (hN : 0 < N)
    (ha : ∀ n, Measurable (a n)) (hind : iIndepFun a P)
    (hlaw : ∀ n, HasLaw (a n) (gaussianReal 0 N.toNNReal) P) :
    HasBlockDensities (samplesAt W) (P.map fun ω ↦ sincSeries W fun n ↦ a n ω)
      fun _ x ↦ ∏ i, gaussianPDFReal 0 N.toNNReal (x i) := by
  intro n
  obtain ⟨h1, h2, h3⟩ := hasBlockDensities_of_iIndepFun_gaussian hN ha hind hlaw n
  refine ⟨h1, h2, ?_⟩
  have hX : ∀ k, Measurable (samplesAt W k) := fun k ↦ measurable_pi_apply _
  rw [Measure.map_map (measurable_sampleBlock hX n) (measurable_sincSeries_coeff ha), ← h3]
  congr 1
  ext ω i
  exact samplesAt_sincSeries hW _ _

theorem continuous_prod_gaussianPDFReal (n : ℕ) (v : NNReal) :
    Continuous fun x : Fin n → ℝ ↦ ∏ i, gaussianPDFReal 0 v (x i) := by
  unfold gaussianPDFReal
  fun_prop

/-- **An ergodic band-limited ensemble with continuous block densities.** Band-limited white noise
of power `N` is stationary and ergodic under all time shifts, limited to the band `W`, and its
samples have continuous block densities of finite entropy, with the entropy `log √(2πeN)` per
sample. -/
theorem exists_isErgodicEnsemble_isBandLimitedEnsemble (hW : 0 < W) (hN : 0 < N) :
    ∃ (μ : Measure (ℝ → ℝ)) (p : (n : ℕ) → (Fin n → ℝ) → ℝ), IsProbabilityMeasure μ ∧
      IsErgodicEnsemble μ ∧ IsBandLimitedEnsemble W μ ∧ HasBlockDensities (samplesAt W) μ p ∧
      (∀ n, Continuous (p n)) ∧ (∀ n, Integrable fun x ↦ negMulLog (p n x)) ∧
      HasDiffEntropyRate p (log √(2 * π * exp 1 * N)) := by
  set Q : Measure (ℤ → ℝ) := Measure.infinitePi fun _ ↦ gaussianReal 0 N.toNNReal with hQ
  have ha : ∀ n : ℤ, Measurable fun x : ℤ → ℝ ↦ x n := fun n ↦ measurable_pi_apply n
  have hind : iIndepFun (fun (n : ℤ) (x : ℤ → ℝ) ↦ x n) Q :=
    iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have hlaw : ∀ n : ℤ, HasLaw (fun x : ℤ → ℝ ↦ x n) (gaussianReal 0 N.toNNReal) Q := fun n ↦
    ⟨(ha n).aemeasurable, Measure.infinitePi_map_eval _ _⟩
  exact ⟨Q.map fun x ↦ sincSeries W fun n ↦ x n, _, inferInstance,
    isErgodicEnsemble_sincSeries_gaussian hW ha hind hlaw,
    isBandLimitedEnsemble_sincSeries_gaussian hW ha hind hlaw,
    hasBlockDensities_samplesAt_sincSeries_gaussian hW hN ha hind hlaw,
    fun n ↦ continuous_prod_gaussianPDFReal n _,
    fun n ↦ integrable_negMulLog_fintype_prod n (integrable_gaussianPDFReal _ _)
      (integrable_negMulLog_gaussianPDFReal hN),
    hasDiffEntropyRate_prod_gaussianPDFReal hN⟩

end InformationTheory
