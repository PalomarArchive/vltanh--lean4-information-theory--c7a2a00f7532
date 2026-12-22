module

public import InformationTheory.Differential.Law
public import InformationTheory.Ensembles.EquipartitionCells
public import InformationTheory.Ensembles.ErgodicTheorem
public import InformationTheory.Ensembles.OutputDensity
public import InformationTheory.Ensembles.Szego
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import ErgodicEquipartition.Defs

/-!
# Solution: the ergodic theorem, equipartition and the entropy of stationary sequences

The statements of `palomar/ErgodicEquipartition/Challenge.lean`, word for word, proved from the
library. The definitions of the Challenge are in `palomar/ErgodicEquipartition/Defs.lean`. The
library works with densities of the blocks and with sequences indexed by `ℤ`; the first sections
take the laws of the blocks to their densities, and the orbits of a map to sequences.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Real

namespace ErgodicEquipartition

/-! ### Laws and densities -/

section Law

variable {E : Type*} [MeasureSpace E] [SigmaFinite (volume : Measure E)] {p : E → ℝ}
  {μ : Measure E}

theorem entropy_eq_of_density (hp : InformationTheory.IsProbDensity p)
    (h : μ = volume.withDensity fun x ↦ ENNReal.ofReal (p x)) :
    entropy μ = InformationTheory.diffEntropy p := by
  rw [entropy, h, hp.integral_llr_withDensity]

theorem hasFiniteEntropy_iff_of_density (hp : InformationTheory.IsProbDensity p)
    (h : μ = volume.withDensity fun x ↦ ENNReal.ofReal (p x)) :
    HasFiniteEntropy μ ↔ Integrable fun x ↦ negMulLog (p x) := by
  rw [← hp.integrable_llr_withDensity_iff, ← h]
  exact ⟨fun h ↦ h.2, fun h' ↦ ⟨h ▸ withDensity_absolutelyContinuous _ _, h'⟩⟩

theorem hasFiniteEntropy_map_iff [IsFiniteMeasure μ] (e : E ≃ᵐ E) (he : MeasurePreserving e) :
    HasFiniteEntropy (μ.map e) ↔ HasFiniteEntropy μ :=
  ⟨fun h ↦ have h' := (InformationTheory.absolutelyContinuous_map_iff e he).1 h.1
    ⟨h', (InformationTheory.integrable_llr_map_iff e he h').1 h.2⟩,
    fun h ↦ ⟨(InformationTheory.absolutelyContinuous_map_iff e he).2 h.1,
      (InformationTheory.integrable_llr_map_iff e he h.1).2 h.2⟩⟩

theorem entropy_map [IsFiniteMeasure μ] (e : E ≃ᵐ E) (he : MeasurePreserving e)
    (h : μ ≪ volume) : entropy (μ.map e) = entropy μ := by
  rw [entropy, InformationTheory.integral_llr_map e he h, entropy]

end Law

/-! ### Blocks along the orbits -/

section Block

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω}

omit [MeasurableSpace Ω] in
theorem block_eq (x : Ω → E) (n : ℕ) : block T x n = InformationTheory.orbitBlock T x n := rfl

theorem measurable_block [MeasurableSpace E] (hT : Measurable T) {x : Ω → E} (hx : Measurable x)
    (n : ℕ) : Measurable (block T x n) :=
  Measurable.of_eval fun i ↦ hx.comp (hT.iterate i)

theorem isProbabilityMeasure_blockLaw [MeasurableSpace E] (hT : Measurable T) {x : Ω → E}
    (hx : Measurable x) (n : ℕ) : IsProbabilityMeasure (blockLaw T x μ n) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_block hT hx n).aemeasurable).2 inferInstance

variable {x : Ω → ℝ} {h : ℝ}

/-- The densities of the blocks. -/
noncomputable def blockDensity (T : Ω → Ω) (x : Ω → ℝ) (μ : Measure Ω) (n : ℕ) (y : Fin n → ℝ) :
    ℝ :=
  ((blockLaw T x μ n).rnDeriv volume y).toReal

theorem blockLaw_eq (hT : Measurable T) (hx : Measurable x) {n : ℕ}
    (h : HasFiniteEntropy (blockLaw T x μ n)) :
    blockLaw T x μ n = volume.withDensity fun y ↦ ENNReal.ofReal (blockDensity T x μ n y) :=
  have := isProbabilityMeasure_blockLaw (μ := μ) hT hx n
  (InformationTheory.withDensity_ofReal_toReal_rnDeriv h.1).symm

theorem isProbDensity_blockDensity (hT : Measurable T) (hx : Measurable x) {n : ℕ}
    (h : HasFiniteEntropy (blockLaw T x μ n)) :
    InformationTheory.IsProbDensity (blockDensity T x μ n) :=
  have := isProbabilityMeasure_blockLaw (μ := μ) hT hx n
  InformationTheory.isProbDensity_toReal_rnDeriv h.1

theorem isOrbitDensity (hT : MeasurePreserving T μ μ) (hx : Measurable x)
    (h : ∀ n, HasFiniteEntropy (blockLaw T x μ n)) :
    InformationTheory.IsOrbitDensity T x (blockDensity T x μ) μ where
  preserving := hT
  measurable_sample := hx
  measurable _ := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  isDensityOf n := ⟨(isProbDensity_blockDensity hT.measurable hx (h n)).1,
    (isProbDensity_blockDensity hT.measurable hx (h n)).2.1.aemeasurable,
    blockLaw_eq hT.measurable hx (h n)⟩
  integrable n := (hasFiniteEntropy_iff_of_density
    (isProbDensity_blockDensity hT.measurable hx (h n)) (blockLaw_eq hT.measurable hx (h n))).1
      (h n)

theorem HasEntropyRate.tendsto_diffEntropy (hT : Measurable T) (hx : Measurable x)
    (hh : HasEntropyRate T x μ h) :
    InformationTheory.HasDiffEntropyRate (blockDensity T x μ) h := by
  refine hh.2.congr fun n ↦ ?_
  rw [entropy_eq_of_density (isProbDensity_blockDensity hT hx (hh.1 n))
    (blockLaw_eq hT hx (hh.1 n))]

omit [IsProbabilityMeasure μ] in
/-- An entropy for each sample, from densities of the blocks. -/
theorem hasEntropyRate_of_density {p : (n : ℕ) → (Fin n → ℝ) → ℝ}
    (hp : ∀ n, InformationTheory.IsProbDensity (p n))
    (hlaw : ∀ n, blockLaw T x μ n = volume.withDensity fun y ↦ ENNReal.ofReal (p n y))
    (hint : ∀ n, Integrable fun y ↦ negMulLog (p n y))
    (hh : InformationTheory.HasDiffEntropyRate p h) : HasEntropyRate T x μ h := by
  refine ⟨fun n ↦ (hasFiniteEntropy_iff_of_density (hp n) (hlaw n)).2 (hint n), ?_⟩
  exact hh.congr fun n ↦ by rw [entropy_eq_of_density (hp n) (hlaw n)]

omit [IsProbabilityMeasure μ] in
theorem infoRate_eq (n : ℕ) (ω : Ω) :
    InformationTheory.infoRate T x (blockDensity T x μ) n ω =
      -llr (blockLaw T x μ n) volume (block T x n ω) / n := rfl

end Block

/-! ### The sequence of an invertible map -/

section Perm

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {T : Equiv.Perm Ω} {x z : Ω → ℝ}

/-- The sequence `x (T^k ω)`, `k ∈ ℤ`. -/
def orbitSequence (T : Equiv.Perm Ω) (x : Ω → ℝ) (k : ℤ) (ω : Ω) : ℝ := x ((T ^ k) ω)

omit [IsProbabilityMeasure μ] in
theorem measurePreserving_zpow (hT : MeasurePreserving T μ μ) (hT' : Measurable T.symm) (k : ℤ) :
    MeasurePreserving (T ^ k : Equiv.Perm Ω) μ μ := by
  have hs : MeasurePreserving T.symm μ μ := by
    let e : Ω ≃ᵐ Ω := ⟨T, hT.measurable, hT'⟩
    exact MeasurePreserving.symm e hT
  have key : ∀ (S : Equiv.Perm Ω), MeasurePreserving S μ μ → ∀ n : ℕ,
      MeasurePreserving (S ^ n : Equiv.Perm Ω) μ μ := fun S hS n ↦ by
    rw [← Equiv.Perm.iterate_eq_pow]
    exact hS.iterate n
  cases k with
  | ofNat n => simpa using key T hT n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    exact key T⁻¹ hs (n + 1)

omit [IsProbabilityMeasure μ] in
theorem measurable_orbitSequence (hT : MeasurePreserving T μ μ) (hT' : Measurable T.symm)
    (hx : Measurable x) (k : ℤ) : Measurable (orbitSequence T x k) :=
  hx.comp (measurePreserving_zpow hT hT' k).measurable

omit [MeasurableSpace Ω] in
theorem sampleBlock_orbitSequence (n : ℕ) :
    InformationTheory.sampleBlock (orbitSequence T x) n = block T x n := by
  ext ω i
  simp [InformationTheory.sampleBlock, orbitSequence, block, Equiv.Perm.iterate_eq_pow]

omit [IsProbabilityMeasure μ] in
theorem isStationarySequence_orbitSequence (hT : MeasurePreserving T μ μ)
    (hT' : Measurable T.symm) (hx : Measurable x) :
    InformationTheory.IsStationarySequence (orbitSequence T x) μ := by
  have hX : Measurable fun ω (k : ℤ) ↦ orbitSequence T x k ω :=
    Measurable.of_eval (measurable_orbitSequence hT hT' hx)
  refine ⟨InformationTheory.measurable_sampleShift, ?_⟩
  rw [InformationTheory.sampleLaw, Measure.map_map InformationTheory.measurable_sampleShift hX]
  have : InformationTheory.sampleShift ∘ (fun ω (k : ℤ) ↦ orbitSequence T x k ω) =
      (fun ω (k : ℤ) ↦ orbitSequence T x k ω) ∘ T := by
    ext ω k
    simp [InformationTheory.sampleShift, orbitSequence, zpow_add]
  rw [this, ← Measure.map_map hX hT.measurable, hT.map_eq]

omit [IsProbabilityMeasure μ] in
theorem isFilterOutput_orbitSequence (hT : MeasurePreserving T μ μ) (hT' : Measurable T.symm)
    (hx : Measurable x) (hz : Measurable z) {R : ℝ → ℂ} (h : IsFilterOutput T R x z μ) :
    InformationTheory.IsFilterOutput (fun j ↦ (InformationTheory.impulseResponse R j).re)
      (orbitSequence T x) (orbitSequence T z) μ := by
  intro k
  refine h.congr fun M ↦ ?_
  rw [← eLpNorm_comp_measurePreserving ?_ (measurePreserving_zpow hT hT' k)]
  · refine congrArg (eLpNorm · 2 μ) (funext fun ω ↦ ?_)
    simp only [Function.comp_apply, orbitSequence, ← Equiv.Perm.mul_apply, ← zpow_add]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [neg_add_eq_sub]
    rfl
  · refine Measurable.aestronglyMeasurable (Measurable.sub ?_ hz)
    exact Finset.measurable_sum _ fun j _ ↦
      (hx.comp (measurePreserving_zpow hT hT' _).measurable).const_mul _

/-- The densities of the blocks, for the sequence indexed by `ℤ`. -/
theorem hasBlockDensities_orbitSequence (hT : MeasurePreserving T μ μ) (hx : Measurable x)
    (h : ∀ n, HasFiniteEntropy (blockLaw T x μ n)) :
    InformationTheory.HasBlockDensities (orbitSequence T x) μ (blockDensity T x μ) := fun n ↦ by
  have := (isOrbitDensity hT hx h).isDensityOf n
  rw [sampleBlock_orbitSequence]
  exact ⟨this.1, this.2, this.3⟩

end Perm

/-! ### Normal sequences with a spectral density -/

section Gaussian

open scoped Matrix

variable {S : ℝ → ℝ}

theorem toeplitz_eq (S : ℝ → ℝ) (n : ℕ) : toeplitz S n = Matrix.of fun i j : Fin n ↦
    ∫ ν in (-1 / 2 : ℝ)..(1 / 2), S ν * cos (2 * π * ((i : ℤ) - j : ℤ) * ν) := by
  ext i j
  simp [toeplitz]

theorem posDef_toeplitz (hS₀ : ∀ ν, 0 ≤ S ν)
    (hSpos : ∀ᵐ ν ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))), 0 < S ν)
    (hSeven : ∀ ν, S (-ν) = S ν) (hS : IntervalIntegrable S volume (-1 / 2) (1 / 2)) (n : ℕ) :
    (toeplitz S n).PosDef := by
  have hle : (-1 / 2 : ℝ) ≤ 1 / 2 := by norm_num
  have hS' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1 hS
  have hsq : ∀ ν, ‖((√(S ν) : ℝ) : ℂ)‖ ^ 2 = S ν := fun ν ↦ by
    rw [Complex.norm_real, norm_eq_abs, sq_abs, sq_sqrt (hS₀ ν)]
  have h := InformationTheory.posDef_toeplitz_frequencyResponse (R := fun ν ↦ ((√(S ν) : ℝ) : ℂ))
    ?_ (fun ν ↦ by simp [hSeven]) ?_ n
  · simpa only [hsq, ← toeplitz_eq] using h
  · have hm : AEStronglyMeasurable (fun ν ↦ ((√(S ν) : ℝ) : ℂ))
        (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))) :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable
        (continuous_sqrt.comp_aestronglyMeasurable hS'.aestronglyMeasurable)
    rw [← memLp_norm_iff hm, memLp_two_iff_integrable_sq hm.norm]
    exact hS'.congr (.of_forall fun ν ↦ (hsq ν).symm)
  · intro h0
    have h1 : ∀ᵐ ν ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))), False := by
      filter_upwards [h0, hSpos] with ν h2 h3
      rw [Complex.ofReal_eq_zero] at h2
      exact (sqrt_pos.2 h3).ne' h2
    have h2 := Measure.restrict_eq_zero.1 (ae_eq_bot.1 (eventually_false_iff_eq_bot.1 h1))
    rw [volume_Ioc] at h2
    norm_num at h2

theorem diffEntropy_gaussianDensity_toeplitz {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) :
    InformationTheory.diffEntropy (InformationTheory.gaussianDensity A⁻¹) =
      n / 2 * log (2 * π * exp 1) + 1 / 2 * log A.det := by
  have h0 : (0 : ℝ) < 2 * π * exp 1 := by positivity
  rw [InformationTheory.diffEntropy_gaussianDensity hA.inv, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv', log_mul (by positivity) (rpow_pos_of_pos (inv_pos.2 hA.det_pos) _).ne',
    log_rpow h0, log_rpow (inv_pos.2 hA.det_pos), log_inv]
  ring

/-- The law of a vector whose linear forms are normal, with the covariance matrix `A`, is that of
the density `gaussianDensity A⁻¹` moved by the mean. -/
theorem map_eq_of_gaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {Y : Fin n → Ω → ℝ} (hY : ∀ i, Measurable (Y i))
    (hG : HasGaussianLaw (fun ω i ↦ Y i ω) μ) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hcov : ∀ i j, cov[Y i, Y j; μ] = A i j) :
    μ.map (fun ω i ↦ Y i ω) = (volume.withDensity fun y ↦
      ENNReal.ofReal (InformationTheory.gaussianDensity A⁻¹ y)).map
        (MeasurableEquiv.addRight fun i ↦ ∫ ω, Y i ω ∂μ) := by
  have hY' : Measurable fun ω i ↦ Y i ω := Measurable.of_eval hY
  have hp := InformationTheory.isProbDensity_gaussianDensity hA.inv
  have := hp.isProbabilityMeasure_withDensity
  have : IsProbabilityMeasure (μ.map fun ω i ↦ Y i ω) :=
    (Measure.isProbabilityMeasure_map_iff hY'.aemeasurable).2 inferInstance
  refine InformationTheory.ext_of_map_dotProduct fun t ↦ ?_
  have hdot : Measurable fun y : Fin n → ℝ ↦ t ⬝ᵥ y := by fun_prop
  have hYi : ∀ i, HasGaussianLaw (Y i) μ := fun i ↦ hG.eval i
  have h2 : ∀ i, MemLp (fun ω ↦ t i * Y i ω) 2 μ := fun i ↦ (hYi i).memLp_two.const_mul _
  have hL : HasGaussianLaw (fun ω ↦ t ⬝ᵥ fun i ↦ Y i ω) μ := by
    let L : (Fin n → ℝ) →L[ℝ] ℝ := ∑ i, t i • ContinuousLinearMap.proj i
    have : (fun ω ↦ t ⬝ᵥ fun i ↦ Y i ω) = fun ω ↦ L fun i ↦ Y i ω := by
      ext ω
      simp [L, dotProduct]
    rw [this]
    exact hG.map L
  rw [Measure.map_map hdot hY', Measure.map_map hdot (by fun_prop)]
  have h3 : (fun y : Fin n → ℝ ↦ t ⬝ᵥ y) ∘ (MeasurableEquiv.addRight fun i ↦ ∫ ω, Y i ω ∂μ) =
      (· + t ⬝ᵥ fun i ↦ ∫ ω, Y i ω ∂μ) ∘ fun y ↦ t ⬝ᵥ y := by
    ext y
    exact dotProduct_add t y _
  rw [h3, ← Measure.map_map (by fun_prop) hdot,
    InformationTheory.map_dotProduct_withDensity_gaussianDensity hA, gaussianReal_map_add_const]
  refine hL.map_eq_gaussianReal.trans ?_
  congr 2
  · rw [zero_add]
    simp only [dotProduct]
    rw [integral_finsetSum _ fun i _ ↦ (h2 i).integrable one_le_two]
    exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
  · simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [variance_fun_sum h2]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, hcov]
    ring

end Gaussian

end ErgodicEquipartition

namespace ErgodicEquipartitionChallenge

open ErgodicEquipartition

section Systems

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω}

/-- **The pointwise ergodic theorem.** For an ergodic map, the averages of an integrable function
along almost every orbit tend to its mean. -/
theorem tendsto_birkhoffAverage (hT : Ergodic T μ) {φ : Ω → ℝ} (hφ : Integrable φ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T φ n ω) atTop (𝓝 (∫ ω, φ ω ∂μ)) := by
  simpa only [birkhoffAverage, birkhoffSum, smul_eq_mul] using
    InformationTheory.tendsto_birkhoffAverage_of_ergodic hT hφ

/-- **The pointwise ergodic theorem for flows.** Here `S t` moves the points by the time `t`, each
`S t` preserves `μ`, and a set that every `S t` leaves invariant, up to a null set, has the measure
`0` or `1`. -/
theorem tendsto_flowAverage {S : ℝ → Ω → Ω} (hS : Measurable (Function.uncurry S))
    (hS0 : ∀ ω, S 0 ω = ω) (hSadd : ∀ s t ω, S (s + t) ω = S s (S t ω))
    (hμ : ∀ t, MeasurePreserving (S t) μ μ)
    (hinv : ∀ A, MeasurableSet A → (∀ t, S t ⁻¹' A =ᵐ[μ] A) → μ A = 0 ∨ μ A = 1)
    {φ : Ω → ℝ} (hφ : Integrable φ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun a : ℝ ↦ a⁻¹ * ∫ t in (0 : ℝ)..a, φ (S t ω)) atTop
      (𝓝 (∫ ω, φ ω ∂μ)) :=
  InformationTheory.tendsto_flowAverage_of_isErgodicUnder hS hS0 hSadd
    ⟨fun t ↦ (hμ t).map_eq, hinv⟩ hφ

/-- For letters of a finite alphabet, the mean of minus the logarithm of the probability of the
block is Shannon's entropy `-∑ P(w) log P(w)` of the law of the block. -/
theorem integral_neg_log_blockLaw {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (hT : MeasurePreserving T μ μ) {a : Ω → A} (ha : Measurable a)
    (n : ℕ) :
    ∫ ω, -log ((blockLaw T a μ n).real {block T a n ω}) ∂μ =
      ∑ w, negMulLog ((blockLaw T a μ n).real {w}) := by
  have hlaw : ∀ w, (blockLaw T a μ n).real {w} = InformationTheory.orbitLaw T a μ n w := fun w ↦
    map_measureReal_apply (measurable_block hT.measurable ha n) (measurableSet_singleton w)
  simp only [hlaw]
  exact (InformationTheory.integral_neg_log_orbitLaw hT.measurable ha n).2

/-- **Equipartition for letters** (Shannon, McMillan). For a stationary sequence of letters of a
finite alphabet, the entropy of a block for each letter has a limit `h`. Minus the logarithm of the
probability of the block that occurs, divided by its length, converges in the mean to an invariant
function `G` of mean `h`. For an ergodic sequence `G` is the constant `h`. -/
theorem tendsto_neg_log_blockLaw {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (hT : MeasurePreserving T μ μ) {a : Ω → A} (ha : Measurable a) :
    ∃ (h : ℝ) (G : Ω → ℝ),
      Tendsto (fun n : ℕ ↦ (∑ w, negMulLog ((blockLaw T a μ n).real {w})) / n) atTop (𝓝 h) ∧
      Integrable G μ ∧ G ∘ T =ᵐ[μ] G ∧ ∫ ω, G ω ∂μ = h ∧
      Tendsto (fun n : ℕ ↦ ∫ ω, |-log ((blockLaw T a μ n).real {block T a n ω}) / n - G ω| ∂μ)
        atTop (𝓝 0) ∧
      (Ergodic T μ → G =ᵐ[μ] fun _ ↦ h) := by
  have hlaw : ∀ n w, (blockLaw T a μ n).real {w} = InformationTheory.orbitLaw T a μ n w :=
    fun n w ↦ map_measureReal_apply (measurable_block hT.measurable ha n)
      (measurableSet_singleton w)
  simp only [hlaw]
  obtain ⟨h, -, hh⟩ := (InformationTheory.isStationaryLaw_orbitLaw hT ha).exists_tendsto
  obtain ⟨G, hG, hGT, hGh, hlim⟩ :=
    InformationTheory.exists_tendsto_integral_abs_orbitLaw hT ha hh
  refine ⟨h, G, hh, hG, hGT, hGh, hlim, fun hE ↦ ?_⟩
  obtain ⟨c, hc⟩ := hE.ae_eq_const_of_ae_eq_comp_ae hG.aestronglyMeasurable hGT
  have : c = h := by rw [← hGh, integral_congr_ae hc]; simp
  rw [← this]
  exact hc

/-- The entropy of the law of density `f` is `-∫ f log f`, and it is finite exactly when this
integral converges. -/
theorem entropy_withDensity {E : Type*} [MeasureSpace E] [SigmaFinite (volume : Measure E)]
    {f : E → ℝ} (hf : ∀ y, 0 ≤ f y) (hfi : Integrable f) (hf1 : ∫ y, f y = 1) :
    entropy (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) = -∫ y, f y * log (f y) ∧
      (HasFiniteEntropy (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) ↔
        Integrable fun y ↦ f y * log (f y)) := by
  have hp : InformationTheory.IsProbDensity f := ⟨hf, hfi, hf1⟩
  have hneg : (fun y ↦ negMulLog (f y)) = fun y ↦ -(f y * log (f y)) :=
    funext fun y ↦ by rw [negMulLog, neg_mul]
  refine ⟨?_, ?_⟩
  · rw [entropy_eq_of_density hp rfl, InformationTheory.diffEntropy, ← integral_neg, hneg]
  · rw [hasFiniteEntropy_iff_of_density hp rfl, hneg]
    exact integrable_neg_iff

variable {x : Ω → ℝ} {h : ℝ}

/-- For independent samples, the entropy for each sample is the entropy of one sample. -/
theorem hasEntropyRate_of_iIndepFun (hT : MeasurePreserving T μ μ) (hx : Measurable x)
    (hind : iIndepFun (fun (k : ℕ) ω ↦ x (T^[k] ω)) μ) (hent : HasFiniteEntropy (μ.map x)) :
    HasEntropyRate T x μ (entropy (μ.map x)) := by
  have : IsProbabilityMeasure (μ.map x) :=
    (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).2 inferInstance
  set f : ℝ → ℝ := fun t ↦ ((μ.map x).rnDeriv volume t).toReal with hf
  have hfp : InformationTheory.IsProbDensity f :=
    InformationTheory.isProbDensity_toReal_rnDeriv hent.1
  have hlaw1 := (InformationTheory.withDensity_ofReal_toReal_rnDeriv hent.1).symm
  have hfint := (hasFiniteEntropy_iff_of_density hfp hlaw1).1 hent
  have hlaw : ∀ n, blockLaw T x μ n =
      volume.withDensity fun y : Fin n → ℝ ↦ ENNReal.ofReal (∏ i, f (y i)) := fun n ↦ by
    rw [← InformationTheory.pi_withDensity_ofReal n hfp.1 hfp.2.1, ← hlaw1]
    have h1 : iIndepFun (fun (i : Fin n) ω ↦ x (T^[i] ω)) μ :=
      hind.precomp (g := fun i : Fin n ↦ (i : ℕ)) Fin.val_injective
    have h2 := (iIndepFun_iff_map_fun_eq_pi_map
      fun i : Fin n ↦ (hx.comp (hT.measurable.iterate i)).aemeasurable).1 h1
    refine h2.trans ?_
    congr 1
    ext1 i
    rw [← Measure.map_map hx (hT.measurable.iterate i), (hT.iterate i).map_eq]
  refine hasEntropyRate_of_density (p := fun n y ↦ ∏ i, f (y i)) (fun n ↦ ?_) hlaw
    (fun n ↦ InformationTheory.integrable_negMulLog_fintype_prod n hfp.2.1 hfint) ?_
  · exact (InformationTheory.IsDensityOf.mk (fun y ↦ Finset.prod_nonneg fun i _ ↦ hfp.1 _)
      (Integrable.fintype_prod fun _ ↦ hfp.2.1).aemeasurable
      (hlaw n)).isProbDensity (measurable_block hT.measurable hx n)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    rw [InformationTheory.diffEntropy_fintype_prod n hfp.2.1 hfp.2.2 hfint,
      entropy_eq_of_density hfp hlaw1]
    field_simp

/-- **Equipartition for densities, in the mean.** For a stationary sequence of real samples with
the entropy `h` for each sample, minus the logarithm of the density of the block that occurs,
divided by its length, converges in the mean to an invariant function of mean `h`. -/
theorem tendsto_neg_llr_blockLaw (hT : MeasurePreserving T μ μ) (hx : Measurable x)
    (hh : HasEntropyRate T x μ h) :
    ∃ G : Ω → ℝ, Integrable G μ ∧ G ∘ T =ᵐ[μ] G ∧ ∫ ω, G ω ∂μ = h ∧
      Tendsto (fun n : ℕ ↦ ∫ ω, |-llr (blockLaw T x μ n) volume (block T x n ω) / n - G ω| ∂μ)
        atTop (𝓝 0) :=
  (isOrbitDensity hT hx hh.1).exists_tendsto_integral_abs_infoRate
    (hh.tendsto_diffEntropy hT.measurable hx)

/-- **Equipartition for densities, almost surely** (Shannon, McMillan, Breiman). For an ergodic
sequence of real samples with the entropy `h` for each sample, minus the logarithm of the density of
the block that occurs, divided by its length, tends to `h` almost surely. -/
theorem ae_tendsto_neg_llr_blockLaw (hT : Ergodic T μ) (hx : Measurable x)
    (hh : HasEntropyRate T x μ h) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ -llr (blockLaw T x μ n) volume (block T x n ω) / n) atTop
      (𝓝 h) :=
  (isOrbitDensity hT.toMeasurePreserving hx hh.1).ae_tendsto_infoRate_of_ergodic hT
    (hh.tendsto_diffEntropy hT.measurable hx)

end Systems

section Gaussian

variable {S : ℝ → ℝ}

/-- **Szegő's theorem.** Let `S` be an even spectral density, positive almost everywhere, with
`S` and `log S` integrable. The matrices of the covariances are positive definite, and the logarithm
of their determinant, divided by the size, tends to the integral of `log S`. -/
theorem tendsto_log_det_toeplitz (hS0 : ∀ ν, 0 ≤ S ν)
    (hSpos : ∀ᵐ ν ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))), 0 < S ν)
    (hSeven : ∀ ν, S (-ν) = S ν) (hS : IntervalIntegrable S volume (-1 / 2) (1 / 2))
    (hlog : IntervalIntegrable (fun ν ↦ log (S ν)) volume (-1 / 2) (1 / 2)) :
    (∀ n, (toeplitz S n).PosDef) ∧
      Tendsto (fun n : ℕ ↦ log (toeplitz S n).det / n) atTop
        (𝓝 (∫ ν in (-1 / 2 : ℝ)..(1 / 2), log (S ν))) := by
  have hpos := posDef_toeplitz hS0 hSpos hSeven hS
  refine ⟨hpos, ?_⟩
  have h := InformationTheory.hasDiffEntropyRate_gaussianDensity_toeplitz hS0 hSpos hSeven hS hlog
  simp only [InformationTheory.HasDiffEntropyRate, ← toeplitz_eq,
    diffEntropy_gaussianDensity_toeplitz (hpos _)] at h
  have h2 := (h.sub_const (1 / 2 * log (2 * π * exp 1))).const_mul 2
  refine (h2.congr' ?_).trans_eq (by congr 1; ring)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω}
  {x : Ω → ℝ}

/-- **The entropy of a normal sequence with a spectral density.** Let the samples `x (T^k ω)` be
jointly normal, with the covariances `∫ S(ν) cos (2πkν) dν`. Their entropy for each sample is
`(1/2) log (2πe) + (1/2) ∫ log S`. For white noise of variance `N`, `S` is the constant `N` and the
entropy is `(1/2) log (2πeN)`. -/
theorem hasEntropyRate_of_isGaussianProcess (hS0 : ∀ ν, 0 ≤ S ν)
    (hSpos : ∀ᵐ ν ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))), 0 < S ν)
    (hSeven : ∀ ν, S (-ν) = S ν) (hS : IntervalIntegrable S volume (-1 / 2) (1 / 2))
    (hlog : IntervalIntegrable (fun ν ↦ log (S ν)) volume (-1 / 2) (1 / 2))
    (hT : MeasurePreserving T μ μ) (hx : Measurable x)
    (hG : IsGaussianProcess (fun (k : ℕ) ω ↦ x (T^[k] ω)) μ)
    (hcov : ∀ k : ℕ, cov[fun ω ↦ x (T^[k] ω), x; μ] =
      ∫ ν in (-1 / 2 : ℝ)..(1 / 2), S ν * cos (2 * π * k * ν)) :
    HasEntropyRate T x μ
      (1 / 2 * log (2 * π * exp 1) + 1 / 2 * ∫ ν in (-1 / 2 : ℝ)..(1 / 2), log (S ν)) := by
  have hpos := posDef_toeplitz hS0 hSpos hSeven hS
  have hYm : ∀ k : ℕ, Measurable fun ω ↦ x (T^[k] ω) := fun k ↦ hx.comp (hT.measurable.iterate k)
  -- the covariances of two samples depend on the difference of the times
  have hle : ∀ i j : ℕ, j ≤ i → cov[fun ω ↦ x (T^[i] ω), fun ω ↦ x (T^[j] ω); μ] =
      ∫ ν in (-1 / 2 : ℝ)..(1 / 2), S ν * cos (2 * π * ((i : ℝ) - j) * ν) := fun i j hij ↦ by
    have h1 : (fun ω ↦ x (T^[i] ω)) = (fun ω ↦ x (T^[i - j] ω)) ∘ T^[j] := by
      ext ω
      rw [Function.comp_apply, ← Function.iterate_add_apply, Nat.sub_add_cancel hij]
    have h2 : (fun ω ↦ x (T^[j] ω)) = x ∘ T^[j] := rfl
    rw [h1, h2, ← covariance_map (by rw [(hT.iterate j).map_eq]; exact (hYm _).aestronglyMeasurable)
      (by rw [(hT.iterate j).map_eq]; exact hx.aestronglyMeasurable)
      (hT.measurable.iterate j).aemeasurable, (hT.iterate j).map_eq, hcov, Nat.cast_sub hij]
  have hcov' : ∀ i j : ℕ, cov[fun ω ↦ x (T^[i] ω), fun ω ↦ x (T^[j] ω); μ] =
      ∫ ν in (-1 / 2 : ℝ)..(1 / 2), S ν * cos (2 * π * ((i : ℝ) - j) * ν) := fun i j ↦ by
    rcases le_total j i with hij | hij
    · exact hle i j hij
    · rw [covariance_comm, hle j i hij]
      refine intervalIntegral.integral_congr fun ν _ ↦ ?_
      rw [← cos_neg]
      ring_nf
  have hlaw : ∀ n, blockLaw T x μ n = (volume.withDensity fun y ↦
      ENNReal.ofReal (InformationTheory.gaussianDensity (toeplitz S n)⁻¹ y)).map
        (MeasurableEquiv.addRight fun i : Fin n ↦ ∫ ω, x (T^[i] ω) ∂μ) := fun n ↦ by
    refine map_eq_of_gaussian (Y := fun (i : Fin n) ω ↦ x (T^[i] ω)) (fun i ↦ hYm i) ?_ (hpos n)
      fun i j ↦ hcov' i j
    have h1 := hG.hasGaussianLaw (Finset.range n)
    let L : (Finset.range n → ℝ) →L[ℝ] (Fin n → ℝ) :=
      ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj ⟨i, Finset.mem_range.2 i.2⟩
    exact h1.map L
  have hadd : ∀ (n : ℕ) (c : Fin n → ℝ), MeasurePreserving (MeasurableEquiv.addRight c) :=
    fun n c ↦ measurePreserving_add_right volume c
  have hd := fun n ↦ InformationTheory.isProbDensity_gaussianDensity (hpos n).inv
  have hP := fun n ↦ (hd n).isProbabilityMeasure_withDensity
  refine ⟨fun n ↦ ?_, ?_⟩
  · rw [hlaw, hasFiniteEntropy_map_iff _ (hadd n _), hasFiniteEntropy_iff_of_density (hd n) rfl]
    exact InformationTheory.integrable_negMulLog_gaussianDensity (hpos n).inv
  · refine Tendsto.congr (fun n ↦ ?_)
      (InformationTheory.hasDiffEntropyRate_gaussianDensity_toeplitz hS0 hSpos hSeven hS hlog)
    rw [hlaw, entropy_map _ (hadd n _) (withDensity_absolutelyContinuous _ _),
      entropy_eq_of_density (hd n) rfl, toeplitz_eq]

end Gaussian

section Filter

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {T : Equiv.Perm Ω} {x z : Ω → ℝ} {R : ℝ → ℂ} {h : ℝ}

/-- When the impulse response `r` is summable, the frequency response is the sum of the series
`∑ r j e^{-2πijν}`, and the output of the filter is the convolution `∑ r j x (T^(-j) ω)`. -/
theorem isFilterOutput_tsum (hT : MeasurePreserving T μ μ) (hT' : Measurable T.symm)
    (hx : Measurable x) (hx2 : MemLp x 2 μ) {r : ℤ → ℝ} (hr : Summable r)
    (hR : ∀ ν, R ν = ∑' j : ℤ, (r j : ℂ) * Complex.exp (-(2 * π * Complex.I * j * ν))) :
    (∀ j, impulseResponse R j = r j) ∧
      IsFilterOutput T R x (fun ω ↦ ∑' j : ℤ, r j * x ((T ^ (-j)) ω)) μ := by
  have hR' : R = InformationTheory.freqResponse r := funext hR
  have h1 : ∀ j, impulseResponse R j = r j := fun j ↦ by
    have := congrArg Complex.re (InformationTheory.impulseResponse_freqResponse hr j)
    rw [← hR'] at this
    exact this
  refine ⟨h1, ?_⟩
  have h2 := InformationTheory.isFilterOutput_filterSeq (measurable_orbitSequence hT hT' hx)
    (isStationarySequence_orbitSequence hT hT' hx)
    (by simpa [orbitSequence] using hx2.integrable_sq) hr 0
  simpa only [IsFilterOutput, h1, InformationTheory.filterSeq, orbitSequence, zero_sub] using h2

/-- **The entropy of the output of a filter.** Let `x (T^k ω)` be a stationary sequence of finite
variance with the entropy `h` for each sample, and `R` the frequency response of a filter, square
integrable, with almost no zero and with `log ‖R‖` integrable. The blocks of the output have a
finite entropy, and the output has the entropy `h + ∫ log ‖R ν‖ dν` for each sample. -/
theorem hasEntropyRate_of_isFilterOutput (hT : MeasurePreserving T μ μ) (hT' : Measurable T.symm)
    (hx : Measurable x) (hx2 : MemLp x 2 μ) (hz : Measurable z)
    (hR : MemLp R 2 (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))))
    (hRconj : ∀ ν, R (-ν) = (starRingEnd ℂ) (R ν))
    (hR0 : ∀ᵐ ν ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))), R ν ≠ 0)
    (hlog : IntervalIntegrable (fun ν ↦ log ‖R ν‖) volume (-1 / 2) (1 / 2))
    (hout : IsFilterOutput T R x z μ) (hh : HasEntropyRate T x μ h) :
    HasEntropyRate T z μ (h + ∫ ν in (-1 / 2 : ℝ)..(1 / 2), log ‖R ν‖) := by
  obtain ⟨q, hq, hqint, hqh⟩ :=
    (hh.tendsto_diffEntropy hT.measurable hx).exists_of_isFilterOutput
      (measurable_orbitSequence hT hT' hx) (isStationarySequence_orbitSequence hT hT' hx)
      (by simpa [orbitSequence] using hx2.integrable_sq)
      (hasBlockDensities_orbitSequence hT hx hh.1) (isOrbitDensity hT hx hh.1).integrable
      hR hRconj hlog hR0 (isFilterOutput_orbitSequence hT hT' hx hz hout)
  have hlaw : ∀ n, blockLaw T z μ n = volume.withDensity fun y ↦ ENNReal.ofReal (q n y) :=
    fun n ↦ by rw [blockLaw, ← sampleBlock_orbitSequence, (hq n).2.2]
  refine hasEntropyRate_of_density (fun n ↦ ?_) hlaw hqint hqh
  have := (hq.isDensityOf n).isProbDensity
    (InformationTheory.measurable_sampleBlock (measurable_orbitSequence hT hT' hz) n)
  exact this

/-- When the filter stops a set of frequencies of positive measure, or when `log ‖R‖` is not
integrable, and the blocks of the output have a finite entropy, this entropy divided by the length
tends to `-∞`. -/
theorem tendsto_entropy_atBot_of_isFilterOutput (hT : MeasurePreserving T μ μ)
    (hT' : Measurable T.symm) (hx : Measurable x) (hx2 : MemLp x 2 μ) (hz : Measurable z)
    (hR : MemLp R 2 (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))))
    (hRconj : ∀ ν, R (-ν) = (starRingEnd ℂ) (R ν))
    (hR0 : ¬((∀ᵐ ν ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))), R ν ≠ 0) ∧
      IntervalIntegrable (fun ν ↦ log ‖R ν‖) volume (-1 / 2) (1 / 2)))
    (hout : IsFilterOutput T R x z μ) (hent : ∀ n, HasFiniteEntropy (blockLaw T z μ n)) :
    Tendsto (fun n : ℕ ↦ entropy (blockLaw T z μ n) / n) atTop atBot := by
  refine (InformationTheory.tendsto_atBot_of_isFilterOutput
    (measurable_orbitSequence hT hT' hx) (isStationarySequence_orbitSequence hT hT' hx)
    (by simpa [orbitSequence] using hx2.integrable_sq) hR hRconj hR0
    (isFilterOutput_orbitSequence hT hT' hx hz hout) (hasBlockDensities_orbitSequence hT hz hent)
    (isOrbitDensity hT hz hent).integrable).congr fun n ↦ ?_
  rw [entropy_eq_of_density (isProbDensity_blockDensity hT.measurable hz (hent n))
    (blockLaw_eq hT.measurable hz (hent n))]

end Filter

end ErgodicEquipartitionChallenge
