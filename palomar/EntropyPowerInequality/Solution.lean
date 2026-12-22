module

public import InformationTheory.Differential.Cramer
public import InformationTheory.Differential.Law
public import InformationTheory.EntropyPower.Ensembles
public import InformationTheory.Ensembles.Szego
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import EntropyPowerInequality.Defs

/-!
# Solution: the entropy power inequality

The statements of `palomar/EntropyPowerInequality/Challenge.lean`, word for word, proved from the
library. The definitions of the Challenge are in `palomar/EntropyPowerInequality/Defs.lean`. The
library works with densities on `Fin n → ℝ`; the first sections take a law on the Euclidean space to
its density in coordinates (`HasDensity`), and relate the entropies, the normal laws, the
convolutions and the sequences of the two sides.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Real

namespace EntropyPowerInequality

/-! ### Laws on two spaces of the same volume -/

section Map

variable {E F : Type*} [MeasureSpace E] [MeasureSpace F] [SigmaFinite (volume : Measure E)]
  {μ : Measure E} [IsFiniteMeasure μ]

theorem llr_map (e : E ≃ᵐ F) (he : MeasurePreserving e) (h : μ ≪ volume) :
    (fun x ↦ llr (μ.map e) volume (e x)) =ᵐ[μ] llr μ volume := by
  have := e.measurableEmbedding.rnDeriv_map μ volume
  rw [he.map_eq] at this
  filter_upwards [h.ae_le this] with x hx
  rw [llr, hx, llr]

omit [SigmaFinite (volume : Measure E)] [IsFiniteMeasure μ] in
theorem absolutelyContinuous_map_iff (e : E ≃ᵐ F) (he : MeasurePreserving e) :
    μ.map e ≪ volume ↔ μ ≪ volume := by
  rw [← he.map_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ h.map e.measurable⟩
  have := h.map e.symm.measurable
  rwa [Measure.map_map e.symm.measurable e.measurable,
    Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id,
    Measure.map_id] at this

theorem hasFiniteEntropy_map_iff (e : E ≃ᵐ F) (he : MeasurePreserving e) :
    HasFiniteEntropy (μ.map e) ↔ HasFiniteEntropy μ := by
  have key : ∀ h : μ ≪ volume, Integrable (llr (μ.map e) volume) (μ.map e) ↔
      Integrable (llr μ volume) μ := fun h ↦ by
    rw [e.measurableEmbedding.integrable_map_iff]
    exact integrable_congr (llr_map e he h)
  exact ⟨fun h ↦ have h' := (absolutelyContinuous_map_iff e he).1 h.1; ⟨h', (key h').1 h.2⟩,
    fun h ↦ ⟨(absolutelyContinuous_map_iff e he).2 h.1, (key h.1).2 h.2⟩⟩

theorem entropy_map (e : E ≃ᵐ F) (he : MeasurePreserving e) (h : μ ≪ volume) :
    entropy (μ.map e) = entropy μ := by
  rw [entropy, e.measurableEmbedding.integral_map, integral_congr_ae (llr_map e he h), entropy]

end Map

/-! ### Laws and their densities in coordinates -/

section Coordinates

variable {n : ℕ}

/-- The coordinates of a vector. -/
noncomputable def coords (n : ℕ) : EuclideanSpace ℝ (Fin n) ≃ᵐ (Fin n → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm

@[simp] theorem coords_apply (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : coords n x i = x i := rfl

theorem measurePreserving_coords : MeasurePreserving (coords n) :=
  EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]

/-- The law `μ` has the density `p` in coordinates. -/
def HasDensity (μ : Measure (EuclideanSpace ℝ (Fin n))) (p : (Fin n → ℝ) → ℝ) : Prop :=
  InformationTheory.IsProbDensity p ∧
    μ.map (coords n) = volume.withDensity fun x ↦ ENNReal.ofReal (p x)

theorem exists_hasDensity (h : μ ≪ volume) : ∃ p, HasDensity μ p := by
  have : IsProbabilityMeasure (μ.map (coords n)) :=
    (Measure.isProbabilityMeasure_map_iff (coords n).measurable.aemeasurable).2 inferInstance
  have h' := (absolutelyContinuous_map_iff _ measurePreserving_coords).2 h
  exact ⟨_, InformationTheory.isProbDensity_toReal_rnDeriv h',
    (InformationTheory.withDensity_ofReal_toReal_rnDeriv h').symm⟩

variable {p : (Fin n → ℝ) → ℝ}

omit [IsProbabilityMeasure μ] in
theorem HasDensity.isProbabilityMeasure (h : HasDensity μ p) : IsProbabilityMeasure μ := by
  have := h.1.isProbabilityMeasure_withDensity
  rw [← h.2] at this
  exact (Measure.isProbabilityMeasure_map_iff (coords n).measurable.aemeasurable).1 this

omit [IsProbabilityMeasure μ] in
theorem HasDensity.absolutelyContinuous (h : HasDensity μ p) : μ ≪ volume :=
  (absolutelyContinuous_map_iff _ measurePreserving_coords).1
    (h.2 ▸ withDensity_absolutelyContinuous _ _)

theorem HasDensity.entropy_eq (h : HasDensity μ p) :
    entropy μ = InformationTheory.diffEntropy p := by
  rw [← entropy_map _ measurePreserving_coords h.absolutelyContinuous, h.2, entropy,
    h.1.integral_llr_withDensity]

theorem HasDensity.hasFiniteEntropy_iff (h : HasDensity μ p) :
    HasFiniteEntropy μ ↔ Integrable fun x ↦ negMulLog (p x) := by
  rw [← h.1.integrable_llr_withDensity_iff, ← h.2,
    ← hasFiniteEntropy_map_iff _ measurePreserving_coords]
  exact ⟨fun h ↦ h.2, fun h' ↦ ⟨h.2 ▸ withDensity_absolutelyContinuous _ _, h'⟩⟩

omit [IsProbabilityMeasure μ] in
theorem HasDensity.integral_eq (h : HasDensity μ p) (f : (Fin n → ℝ) → ℝ) :
    ∫ x, f (coords n x) ∂μ = ∫ x, f x * p x := by
  rw [← (coords n).measurableEmbedding.integral_map, h.2,
    integral_withDensity_eq_integral_toReal_smul₀ h.1.2.1.aemeasurable.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (.of_forall fun x ↦ by
    simp [ENNReal.toReal_ofReal (h.1.1 x), mul_comm])

omit [IsProbabilityMeasure μ] in
theorem HasDensity.integrable_iff (h : HasDensity μ p) (f : (Fin n → ℝ) → ℝ) :
    Integrable (fun x ↦ f (coords n x)) μ ↔ Integrable fun x ↦ f x * p x := by
  have : Integrable (fun x ↦ f (coords n x)) μ ↔ Integrable f (μ.map (coords n)) :=
    ((coords n).measurableEmbedding.integrable_map_iff).symm
  rw [this, h.2, integrable_withDensity_iff_integrable_smul₀'
    h.1.2.1.aemeasurable.ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integrable_congr (.of_forall fun x ↦ by
    simp [ENNReal.toReal_ofReal (h.1.1 x), mul_comm])

omit [IsProbabilityMeasure μ] in
theorem HasDensity.integrable_sum_sq (h : HasDensity μ p) (h2 : MemLp id 2 μ) :
    Integrable fun x ↦ (∑ i, x i ^ 2) * p x := by
  rw [← h.integrable_iff fun x ↦ ∑ i, x i ^ 2]
  simpa [EuclideanSpace.real_norm_sq_eq] using h2.integrable_norm_pow two_ne_zero

theorem entropyPower_eq (h : HasDensity μ p) :
    entropyPower μ = InformationTheory.entropyPower p := by
  rw [entropyPower, h.entropy_eq, InformationTheory.entropyPower, InformationTheory.entropyPowerOf,
    mul_div_assoc]

omit [IsProbabilityMeasure μ] in
/-- The sum of two independent vectors has the convolution of the densities. -/
theorem HasDensity.conv {ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure ν]
    {q : (Fin n → ℝ) → ℝ} (hp : HasDensity μ p) (hq : HasDensity ν q) :
    HasDensity (μ ∗ ν) (InformationTheory.convDensity p q) := by
  refine ⟨InformationTheory.isProbDensity_convDensity hp.1 hq.1, ?_⟩
  rw [← InformationTheory.conv_withDensity_ofReal hp.1.2.1 hq.1.2.1 hp.1.1 hq.1.1, ← hp.2, ← hq.2]
  exact Measure.map_conv_continuousLinearMap
    (EuclideanSpace.equiv (Fin n) ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ))

end Coordinates

/-! ### Translations -/

section Translation

variable {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem measurePreserving_addRight (c : EuclideanSpace ℝ (Fin n)) :
    MeasurePreserving (MeasurableEquiv.addRight c) :=
  measurePreserving_add_right volume c

theorem multivariateGaussian_eq_map (m : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ) :
    multivariateGaussian m S = (multivariateGaussian 0 S).map (MeasurableEquiv.addRight m) := by
  rw [multivariateGaussian, multivariateGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext x : 1
  simp [add_comm]

theorem isProbabilityMeasure_map_addRight (c : EuclideanSpace ℝ (Fin n)) :
    IsProbabilityMeasure (μ.map (MeasurableEquiv.addRight c)) :=
  (Measure.isProbabilityMeasure_map_iff
    (MeasurableEquiv.addRight c).measurable.aemeasurable).2 inferInstance

omit [IsProbabilityMeasure μ] in
theorem map_addRight_neg (c : EuclideanSpace ℝ (Fin n)) :
    (μ.map (MeasurableEquiv.addRight (-c))).map (MeasurableEquiv.addRight c) = μ := by
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  convert Measure.map_id
  ext x : 1
  simp

end Translation

/-! ### Normal laws -/

section Gaussian

variable {n : ℕ} {S T : Matrix (Fin n) (Fin n) ℝ}

/-- The centred normal law has the density `gaussianDensity` of the library. -/
theorem hasDensity_multivariateGaussian (hS : S.PosDef) :
    HasDensity (multivariateGaussian 0 S) (InformationTheory.gaussianDensity S⁻¹) := by
  have h := InformationTheory.isProbDensity_gaussianDensity hS.inv
  refine ⟨h, ?_⟩
  have := h.isProbabilityMeasure_withDensity
  have : IsProbabilityMeasure ((multivariateGaussian 0 S).map (coords n)) :=
    (Measure.isProbabilityMeasure_map_iff (coords n).measurable.aemeasurable).2 inferInstance
  refine InformationTheory.ext_of_map_dotProduct fun t ↦ ?_
  rw [InformationTheory.map_dotProduct_withDensity_gaussianDensity hS,
    Measure.map_map (by fun_prop) (coords n).measurable]
  have : (fun x ↦ t ⬝ᵥ x) ∘ (coords n) = innerSL ℝ (WithLp.toLp 2 t) := by
    ext x
    simp [dotProduct, PiLp.inner_apply, mul_comm]
  rw [this, IsGaussian.map_eq_gaussianReal]
  congr 2
  · rw [(innerSL ℝ (WithLp.toLp 2 t)).integral_comp_id_comm IsGaussian.integrable_id]
    simp
  · have := covarianceBilin_self (μ := multivariateGaussian 0 S) IsGaussian.memLp_two_id
      (WithLp.toLp 2 t)
    rw [covarianceBilin_multivariateGaussian hS.posSemidef] at this
    exact this.symm

theorem hasFiniteEntropy_multivariateGaussian (m : EuclideanSpace ℝ (Fin n)) (hS : S.PosDef) :
    HasFiniteEntropy (multivariateGaussian m S) := by
  rw [multivariateGaussian_eq_map, hasFiniteEntropy_map_iff _ (measurePreserving_addRight m),
    (hasDensity_multivariateGaussian hS).hasFiniteEntropy_iff]
  exact InformationTheory.integrable_negMulLog_gaussianDensity hS.inv

theorem entropy_multivariateGaussian_eq (m : EuclideanSpace ℝ (Fin n)) (hS : S.PosDef) :
    entropy (multivariateGaussian m S) =
      InformationTheory.diffEntropy (InformationTheory.gaussianDensity S⁻¹) := by
  rw [multivariateGaussian_eq_map, entropy_map _ (measurePreserving_addRight m)
    (hasDensity_multivariateGaussian hS).absolutelyContinuous,
    (hasDensity_multivariateGaussian hS).entropy_eq]

theorem entropyPower_multivariateGaussian_eq (m : EuclideanSpace ℝ (Fin n)) (hS : S.PosDef) :
    entropyPower (multivariateGaussian m S) =
      InformationTheory.entropyPower (InformationTheory.gaussianDensity S⁻¹) := by
  rw [← entropyPower_eq (hasDensity_multivariateGaussian hS), entropyPower, entropyPower,
    entropy_multivariateGaussian_eq m hS, entropy_multivariateGaussian_eq 0 hS]

theorem diffEntropy_gaussianDensity_inv (hS : S.PosDef) :
    InformationTheory.diffEntropy (InformationTheory.gaussianDensity S⁻¹) =
      1 / 2 * log ((2 * π * exp 1) ^ n * S.det) := by
  have h0 : (0 : ℝ) < 2 * π * exp 1 := by positivity
  rw [InformationTheory.diffEntropy_gaussianDensity hS.inv, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv', log_mul (by positivity) (rpow_pos_of_pos (inv_pos.2 hS.det_pos) _).ne',
    log_mul (by positivity) hS.det_pos.ne', log_rpow h0, log_rpow (inv_pos.2 hS.det_pos), log_inv,
    log_pow]
  ring

/-- The sum of independent normal vectors is normal: means and covariances add. -/
theorem multivariateGaussian_conv (m m' : EuclideanSpace ℝ (Fin n)) (hS : S.PosSemidef)
    (hT : T.PosSemidef) :
    multivariateGaussian m S ∗ multivariateGaussian m' T =
      multivariateGaussian (m + m') (S + T) := by
  refine Measure.ext_of_charFun (funext fun x ↦ ?_)
  rw [charFun_conv, charFun_multivariateGaussian hS, charFun_multivariateGaussian hT,
    charFun_multivariateGaussian (hS.add hT), ← Complex.exp_add]
  congr 1
  simp only [Matrix.add_mulVec, dotProduct_add, inner_add_right]
  push_cast
  ring

end Gaussian

/-! ### Covariances -/

section Covariance

open scoped InnerProductSpace

variable {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]

theorem covarianceBilin_eq (h2 : MemLp id 2 μ) (x y : EuclideanSpace ℝ (Fin n)) :
    covarianceBilin μ x y = x.ofLp ⬝ᵥ (covMatrix μ).mulVec y.ofLp := by
  have hb : ∀ i j, covarianceBilin μ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      covMatrix μ i j := fun i j ↦ by
    rw [covarianceBilin_apply_eq_cov h2]
    simp only [EuclideanSpace.inner_single_left, map_one, one_mul, covMatrix, Matrix.of_apply]
  have hs : ∀ z : EuclideanSpace ℝ (Fin n), z = ∑ i, z i • EuclideanSpace.single i (1 : ℝ) :=
    fun z ↦ by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hs x, hs y]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, hb,
    smul_eq_mul, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem posDef_covMatrix (hμ : μ ≪ volume) (h2 : MemLp id 2 μ) : (covMatrix μ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    simp [covMatrix, covariance_comm (μ := μ) (fun x ↦ x j)]
  set t : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x with ht
  have h1 := covarianceBilin_eq h2 t t
  rw [covarianceBilin_self h2] at h1
  rw [star_trivial, ← show t.ofLp = x from rfl, ← h1]
  refine lt_of_le_of_ne (variance_nonneg _ _) fun h0 ↦ ?_
  have hL : MemLp (fun u ↦ ⟪t, u⟫_ℝ) 2 μ := h2.const_inner t
  have h3 := ae_eq_integral_of_variance_eq_zero hL h0.symm
  set a := ∫ u, ⟪t, u⟫_ℝ ∂μ
  -- the hyperplane has the volume `0`
  have h4 : volume {u : EuclideanSpace ℝ (Fin n) | ⟪t, u⟫_ℝ = a} = 0 := by
    have ht0 : t ≠ 0 := fun h ↦ hx (by simpa [ht] using h)
    have hn : ⟪t, t⟫_ℝ ≠ 0 := inner_self_ne_zero.2 ht0
    have e : {u : EuclideanSpace ℝ (Fin n) | ⟪t, u⟫_ℝ = a} =
        (fun u ↦ -((a / ⟪t, t⟫_ℝ) • t) + u) ⁻¹' (LinearMap.ker (innerSL ℝ t).toLinearMap) := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker,
        ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_add_right, inner_neg_right,
        inner_smul_right, div_mul_cancel₀ _ hn]
      exact ⟨fun h ↦ by rw [h]; ring, fun h ↦ by linarith⟩
    rw [e, measure_preimage_add]
    refine Measure.addHaar_submodule _ _ fun h ↦ hn ?_
    have : t ∈ LinearMap.ker (innerSL ℝ t).toLinearMap := h ▸ Submodule.mem_top
    simpa using this
  have h5 : ∀ᵐ u ∂μ, u ∉ {u : EuclideanSpace ℝ (Fin n) | ⟪t, u⟫_ℝ = a} :=
    measure_eq_zero_iff_ae_notMem.1 (hμ h4)
  obtain ⟨u, hu, hu'⟩ := (h3.and h5).exists
  exact hu' hu

end Covariance

/-! ### The entropy power inequality -/

section Inequality

variable {n : ℕ} {μ ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν]

theorem hasFiniteEntropy_conv (hμ : HasFiniteEntropy μ) (hν : HasFiniteEntropy ν)
    (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) : HasFiniteEntropy (μ ∗ ν) := by
  obtain ⟨p, hp⟩ := exists_hasDensity hμ.1
  obtain ⟨q, hq⟩ := exists_hasDensity hν.1
  exact (hp.conv hq).hasFiniteEntropy_iff.2 (InformationTheory.integrable_negMulLog_convDensity hp.1
    hq.1 (hq.hasFiniteEntropy_iff.1 hν) (hp.integrable_sum_sq hμ2) (hq.integrable_sum_sq hν2))

theorem entropyPower_add_le_conv (hn : 0 < n) (hμ : HasFiniteEntropy μ) (hν : HasFiniteEntropy ν)
    (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) :
    entropyPower μ + entropyPower ν ≤ entropyPower (μ ∗ ν) := by
  obtain ⟨p, hp⟩ := exists_hasDensity hμ.1
  obtain ⟨q, hq⟩ := exists_hasDensity hν.1
  rw [entropyPower_eq hp, entropyPower_eq hq, entropyPower_eq (hp.conv hq)]
  exact InformationTheory.entropyPower_add_entropyPower_le hn hp.1 hq.1
    (hp.hasFiniteEntropy_iff.1 hμ) (hq.hasFiniteEntropy_iff.1 hν) (hp.integrable_sum_sq hμ2)
    (hq.integrable_sum_sq hν2)

end Inequality

/-! ### Sequences -/

section Sequences

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : ℤ → Ω → ℝ} {h : ℝ}

theorem measurable_block (hX : ∀ k, Measurable (X k)) (n : ℕ) :
    Measurable fun ω ↦ (WithLp.toLp 2 fun i : Fin n ↦ X i ω : EuclideanSpace ℝ (Fin n)) :=
  (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i ↦ hX i)

theorem isStationary_iff (hX : ∀ k, Measurable (X k)) :
    IsStationary X P ↔ InformationTheory.IsStationarySequence X P := by
  have h1 : Measurable fun ω (k : ℤ) ↦ X k ω := Measurable.of_eval hX
  have h2 : P.map (fun ω k ↦ X (k + 1) ω) =
      (InformationTheory.sampleLaw X P).map InformationTheory.sampleShift := by
    rw [InformationTheory.sampleLaw, Measure.map_map InformationTheory.measurable_sampleShift h1]
    rfl
  rw [IsStationary, h2]
  exact ⟨fun h ↦ ⟨InformationTheory.measurable_sampleShift, h⟩, fun h ↦ h.map_eq⟩

variable [IsProbabilityMeasure P]

theorem isProbabilityMeasure_blockLaw (hX : ∀ k, Measurable (X k)) (n : ℕ) :
    IsProbabilityMeasure (blockLaw X P n) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_block hX n).aemeasurable).2 inferInstance

/-- Densities of the blocks of a sequence that has an entropy for each sample. -/
theorem HasEntropyRate.exists_hasDensity (hX : ∀ k, Measurable (X k)) (hh : HasEntropyRate X P h) :
    ∃ p : (n : ℕ) → (Fin n → ℝ) → ℝ, ∀ n, HasDensity (blockLaw X P n) (p n) := by
  have : ∀ n, ∃ p, HasDensity (blockLaw X P n) p := fun n ↦
    have := isProbabilityMeasure_blockLaw (P := P) hX n
    EntropyPowerInequality.exists_hasDensity (hh.1 n).1
  exact ⟨fun n ↦ (this n).choose, fun n ↦ (this n).choose_spec⟩

omit [IsProbabilityMeasure P] in
theorem hasBlockDensities (hX : ∀ k, Measurable (X k)) {p : (n : ℕ) → (Fin n → ℝ) → ℝ}
    (hp : ∀ n, HasDensity (blockLaw X P n) (p n)) : InformationTheory.HasBlockDensities X P p := by
  refine fun n ↦ ⟨(hp n).1.1, (hp n).1.2.1.aemeasurable, ?_⟩
  rw [← (hp n).2, blockLaw, Measure.map_map (coords n).measurable (measurable_block hX n)]
  rfl

omit [IsProbabilityMeasure P] in
theorem memLp_blockLaw (hX : ∀ k, Measurable (X k)) (hs : IsStationary X P)
    (h2 : MemLp (X 0) 2 P) (n : ℕ) : MemLp id 2 (blockLaw X P n) := by
  have hk : ∀ k : ℕ, MemLp (X k) 2 P := fun k ↦ by
    have := ((isStationary_iff hX).1 hs).identDistrib hX k
    have h3 := this.comp (measurable_pi_apply (0 : ℤ))
    have h4 : IdentDistrib (X k) (X 0) P P := by simpa [Function.comp_def] using h3
    exact h4.memLp_iff.2 h2
  rw [blockLaw, memLp_map_measure_iff aestronglyMeasurable_id (measurable_block hX n).aemeasurable]
  exact MemLp.of_eval_piLp fun i ↦ hk i

theorem blockLaw_add (hX : ∀ k, Measurable (X k)) (hY : ∀ k, Measurable (Y k))
    (hXY : IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ Y k ω) P) (n : ℕ) :
    blockLaw (fun k ω ↦ X k ω + Y k ω) P n = blockLaw X P n ∗ blockLaw Y P n := by
  have hm : Measurable fun x : ℤ → ℝ ↦
      (WithLp.toLp 2 fun i : Fin n ↦ x i : EuclideanSpace ℝ (Fin n)) :=
    (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i ↦ measurable_pi_apply _)
  exact (hXY.comp hm hm).map_add_eq_map_conv_map (measurable_block hX n) (measurable_block hY n)

end Sequences

end EntropyPowerInequality

namespace EntropyPowerInequalityChallenge

open EntropyPowerInequality

/-- The entropy of the law of density `f` is `-∫ f log f`, and it is finite exactly when this
integral converges. -/
theorem entropy_withDensity {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hfi : Integrable f) (hf1 : ∫ x, f x = 1) :
    entropy (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) = -∫ x, f x * log (f x) ∧
      (HasFiniteEntropy (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) ↔
        Integrable fun x ↦ f x * log (f x)) := by
  have hp : InformationTheory.IsProbDensity f := ⟨hf, hfi, hf1⟩
  have hneg : (fun x ↦ negMulLog (f x)) = fun x ↦ -(f x * log (f x)) :=
    funext fun x ↦ by rw [negMulLog, neg_mul]
  refine ⟨?_, ?_⟩
  · rw [entropy, hp.integral_llr_withDensity, InformationTheory.diffEntropy, ← integral_neg, hneg]
  · rw [← integrable_neg_iff (f := fun x ↦ f x * log (f x))]
    have := hp.integrable_llr_withDensity_iff
    rw [hneg] at this
    exact ⟨fun h ↦ this.1 h.2, fun h ↦ ⟨withDensity_absolutelyContinuous _ _, this.2 h⟩⟩

/-- The entropy of the uniform law on a set of finite positive volume is the logarithm of the
volume. -/
theorem entropy_uniform {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s)
    (h0 : volume s ≠ 0) (htop : volume s ≠ ⊤) :
    HasFiniteEntropy volume[|s] ∧ entropy volume[|s] = log (volume.real s) := by
  set v := volume.real s with hv
  have hv0 : 0 < v := ENNReal.toReal_pos h0 htop
  set f : EuclideanSpace ℝ (Fin n) → ℝ := s.indicator fun _ ↦ v⁻¹ with hf
  have hf0 : ∀ x, 0 ≤ f x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ (inv_pos.2 hv0).le) x
  have hfi : Integrable f := (integrable_indicator_iff hs).2 (integrableOn_const htop)
  have hf1 : ∫ x, f x = 1 := by
    rw [hf, integral_indicator hs, setIntegral_const, smul_eq_mul, ← hv, mul_inv_cancel₀ hv0.ne']
  have hlaw : volume[|s] = volume.withDensity fun x ↦ ENNReal.ofReal (f x) := by
    have : (fun x ↦ ENNReal.ofReal (f x)) = s.indicator fun _ ↦ (volume s)⁻¹ := by
      ext x
      by_cases hx : x ∈ s
      · simp only [hf, Set.indicator_of_mem hx]
        rw [ENNReal.ofReal_inv_of_pos hv0, hv, Measure.real, ENNReal.ofReal_toReal htop]
      · simp [hf, Set.indicator_of_notMem hx]
    rw [this, withDensity_indicator hs, withDensity_const, ProbabilityTheory.cond]
  have hmul : (fun x ↦ f x * log (f x)) = s.indicator fun _ ↦ v⁻¹ * log v⁻¹ := by
    ext x
    by_cases hx : x ∈ s
    · simp [hf, Set.indicator_of_mem hx]
    · simp [hf, Set.indicator_of_notMem hx]
  obtain ⟨h1, h2⟩ := entropy_withDensity hf0 hfi hf1
  rw [hlaw]
  refine ⟨h2.2 ?_, ?_⟩
  · rw [hmul]
    exact (integrable_indicator_iff hs).2 (integrableOn_const htop)
  · rw [h1, hmul, integral_indicator hs, setIntegral_const, smul_eq_mul, ← hv, ← mul_assoc,
      mul_inv_cancel₀ hv0.ne', one_mul, log_inv, neg_neg]

/-- The entropy of the normal law of covariance matrix `S` is `(1/2) log ((2πe)ⁿ det S)`. -/
theorem entropy_multivariateGaussian {n : ℕ} (m : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    HasFiniteEntropy (multivariateGaussian m S) ∧
      entropy (multivariateGaussian m S) = 1 / 2 * log ((2 * π * exp 1) ^ n * S.det) :=
  ⟨hasFiniteEntropy_multivariateGaussian m hS, by
    rw [entropy_multivariateGaussian_eq m hS, diffEntropy_gaussianDensity_inv hS]⟩

/-- The entropy power of the normal law of covariance matrix `S` is `(det S)^{1/n}`. For `S = v I`,
that is for independent coordinates of variance `v`, it is `v`. -/
theorem entropyPower_multivariateGaussian {n : ℕ} (hn : 0 < n) (m : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    entropyPower (multivariateGaussian m S) = S.det ^ (1 / n : ℝ) := by
  rw [entropyPower_multivariateGaussian_eq m hS,
    InformationTheory.entropyPower_gaussianDensity hn hS.inv,
    Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hS.det_pos.ne')]

/-- **The normal law has the largest entropy for its covariances.** Let `μ` be a law with a finite
entropy and a finite mean square. Its covariance matrix `S` is positive definite, its entropy is at
most that of a normal law with the covariance matrix `S`, and the two are equal only when `μ` is
normal. -/
theorem entropy_le_of_covMatrix {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hμ : HasFiniteEntropy μ) (h2 : MemLp id 2 μ) :
    (covMatrix μ).PosDef ∧
      entropy μ ≤ 1 / 2 * log ((2 * π * exp 1) ^ n * (covMatrix μ).det) ∧
      (entropy μ = 1 / 2 * log ((2 * π * exp 1) ^ n * (covMatrix μ).det) ↔
        μ = multivariateGaussian (∫ x, x ∂μ) (covMatrix μ)) := by
  have hS := posDef_covMatrix hμ.1 h2
  set c := ∫ x, x ∂μ with hc
  set e := MeasurableEquiv.addRight (-c)
  have he : MeasurePreserving e := measurePreserving_addRight (-c)
  have := isProbabilityMeasure_map_addRight (μ := μ) (-c)
  have hμ' : HasFiniteEntropy (μ.map e) := (hasFiniteEntropy_map_iff e he).2 hμ
  obtain ⟨p, hp⟩ := exists_hasDensity hμ'.1
  have hcoord : ∀ i, MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) 2 μ := fun i ↦
    h2.eval_piLp i
  have hci : ∀ i, ∫ x, x i ∂μ = c i := fun i ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_id_comm (h2.integrable one_le_two))
  have hmul : ∀ i j, Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (x i - c i) * (x j - c j)) μ :=
    fun i j ↦ ((hcoord i).sub (memLp_const _)).integrable_mul ((hcoord j).sub (memLp_const _))
  have hm : ∀ i j, Integrable fun x : Fin n → ℝ ↦ x i * x j * p x := fun i j ↦ by
    rw [← hp.integrable_iff fun x ↦ x i * x j, e.measurableEmbedding.integrable_map_iff]
    simpa [e, Function.comp_def, sub_eq_add_neg] using hmul i j
  have hA : ∀ i j, ∫ x : Fin n → ℝ, x i * x j * p x = covMatrix μ i j := fun i j ↦ by
    rw [← hp.integral_eq fun x ↦ x i * x j, e.measurableEmbedding.integral_map]
    simp only [covMatrix, Matrix.of_apply, covariance, hci]
    simp [e, sub_eq_add_neg]
  have hint := hp.hasFiniteEntropy_iff.1 hμ'
  have h1 : entropy μ = InformationTheory.diffEntropy p := by
    rw [← hp.entropy_eq, entropy_map e he hμ.1]
  rw [← diffEntropy_gaussianDensity_inv hS, h1]
  refine ⟨hS, InformationTheory.diffEntropy_le_diffEntropy_gaussianDensity hp.1 hint hm hA, ?_⟩
  rw [InformationTheory.diffEntropy_eq_diffEntropy_gaussianDensity_iff hp.1 hint hm hA]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h3 : μ.map e = multivariateGaussian 0 (covMatrix μ) := by
      refine (coords n).map_measurableEquiv_injective ?_
      rw [hp.2, (hasDensity_multivariateGaussian hS).2]
      exact withDensity_congr_ae (h.mono fun x hx ↦ by simp only [hx])
    rw [multivariateGaussian_eq_map, ← h3, map_addRight_neg]
  · rw [← InformationTheory.diffEntropy_eq_diffEntropy_gaussianDensity_iff hp.1 hint hm hA, ← h1]
    conv_lhs => rw [h]
    exact entropy_multivariateGaussian_eq c hS

/-- The entropy power is at most the mean square distance to any point `c`, divided by the number
of coordinates. For the mean `c`, it is at most the average of the variances of the coordinates. -/
theorem entropyPower_le {n : ℕ} (hn : 0 < n) {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hμ : HasFiniteEntropy μ) (h2 : MemLp id 2 μ)
    (c : EuclideanSpace ℝ (Fin n)) :
    entropyPower μ ≤ (∫ x, ‖x - c‖ ^ 2 ∂μ) / n := by
  obtain ⟨p, hp⟩ := exists_hasDensity hμ.1
  rw [entropyPower_eq hp]
  refine (InformationTheory.entropyPower_le_of_center hn hp.1 (hp.hasFiniteEntropy_iff.1 hμ)
    (hp.integrable_sum_sq h2) c).trans_eq ?_
  rw [← hp.integral_eq fun x ↦ ∑ i, (x i - c i) ^ 2]
  simp [EuclideanSpace.real_norm_sq_eq]

/-- **The entropy power inequality.** For two independent vectors with finite entropies and finite
mean squares, the sum has a finite entropy, and its entropy power is at least the sum of the two
entropy powers. -/
theorem entropyPower_add_le {n : ℕ} (hn : 0 < n) {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : HasFiniteEntropy μ)
    (hν : HasFiniteEntropy ν) (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) :
    HasFiniteEntropy (μ ∗ ν) ∧ entropyPower μ + entropyPower ν ≤ entropyPower (μ ∗ ν) :=
  ⟨hasFiniteEntropy_conv hμ hν hμ2 hν2, entropyPower_add_le_conv hn hμ hν hμ2 hν2⟩

/-- Two independent normal vectors give equality in the entropy power inequality exactly when their
covariance matrices are proportional. -/
theorem entropyPower_add_eq_iff {n : ℕ} (hn : 0 < n) (m m' : EuclideanSpace ℝ (Fin n))
    {S T : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (hT : T.PosDef) :
    entropyPower (multivariateGaussian m S) + entropyPower (multivariateGaussian m' T) =
        entropyPower (multivariateGaussian m S ∗ multivariateGaussian m' T) ↔
      ∃ K : ℝ, 0 < K ∧ S = K • T := by
  have hS' := Matrix.nonsing_inv_nonsing_inv S (isUnit_iff_ne_zero.2 hS.det_pos.ne')
  have hT' := Matrix.nonsing_inv_nonsing_inv T (isUnit_iff_ne_zero.2 hT.det_pos.ne')
  have h := InformationTheory.entropyPower_add_entropyPower_gaussianDensity_eq_iff hn hS.inv hT.inv
  rw [InformationTheory.convDensity_gaussianDensity hS.inv hT.inv, hS', hT',
    ← entropyPower_multivariateGaussian_eq m hS, ← entropyPower_multivariateGaussian_eq m' hT,
    ← entropyPower_multivariateGaussian_eq (m + m') (hS.add hT)] at h
  rw [multivariateGaussian_conv m m' hS.posSemidef hT.posSemidef, h]
  have key : ∀ (A B : Matrix (Fin n) (Fin n) ℝ) (K : ℝ), B.PosDef → 0 < K → A = K • B →
      A⁻¹ = K⁻¹ • B⁻¹ := by
    intro A B K hB hK hAB
    have := invertibleOfNonzero hK.ne'
    rw [hAB, Matrix.inv_smul _ _ (isUnit_iff_ne_zero.2 hB.det_pos.ne'), invOf_eq_inv]
  exact ⟨fun ⟨K, hK, h⟩ ↦ ⟨K⁻¹, inv_pos.2 hK, by rw [← hS', key _ _ K hT.inv hK h, hT']⟩,
    fun ⟨K, hK, h⟩ ↦ ⟨K⁻¹, inv_pos.2 hK, key _ _ K hT hK h⟩⟩

/-- **The entropy power inequality for stationary sequences.** Let `X` and `Y` be independent
stationary sequences of finite variance, with the entropies `h₁` and `h₂` for each sample. Their sum
has an entropy `h` for each sample, and the entropy powers, here without the common factor
`1 / (2πe)`, satisfy the same inequality. -/
theorem exists_hasEntropyRate_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℤ → Ω → ℝ} {h₁ h₂ : ℝ} (hX : ∀ k, Measurable (X k))
    (hY : ∀ k, Measurable (Y k)) (hXs : IsStationary X P) (hYs : IsStationary Y P)
    (hXY : IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ Y k ω) P)
    (hX2 : MemLp (X 0) 2 P) (hY2 : MemLp (Y 0) 2 P)
    (h₁X : HasEntropyRate X P h₁) (h₂Y : HasEntropyRate Y P h₂) :
    ∃ h, HasEntropyRate (fun k ω ↦ X k ω + Y k ω) P h ∧
      exp (2 * h₁) + exp (2 * h₂) ≤ exp (2 * h) := by
  have hZ : ∀ k, Measurable fun ω ↦ X k ω + Y k ω := fun k ↦ (hX k).add (hY k)
  have hPX := isProbabilityMeasure_blockLaw (P := P) hX
  have hPY := isProbabilityMeasure_blockLaw (P := P) hY
  have hfin : ∀ n, HasFiniteEntropy (blockLaw (fun k ω ↦ X k ω + Y k ω) P n) := fun n ↦ by
    rw [blockLaw_add hX hY hXY]
    exact hasFiniteEntropy_conv (h₁X.1 n) (h₂Y.1 n) (memLp_blockLaw hX hXs hX2 n)
      (memLp_blockLaw hY hYs hY2 n)
  obtain ⟨p, hp⟩ := h₁X.exists_hasDensity hX
  obtain ⟨q, hq⟩ := h₂Y.exists_hasDensity hY
  have hr : ∀ n, HasDensity (blockLaw (fun k ω ↦ X k ω + Y k ω) P n)
      (InformationTheory.convDensity (p n) (q n)) := fun n ↦ by
    rw [blockLaw_add hX hY hXY]
    exact (hp n).conv (hq n)
  have hPZ := isProbabilityMeasure_blockLaw (P := P) hZ
  have rate : ∀ {Z : ℤ → Ω → ℝ} {f : (n : ℕ) → (Fin n → ℝ) → ℝ} {h : ℝ},
      (∀ n, HasDensity (blockLaw Z P n) (f n)) → (∀ n, IsProbabilityMeasure (blockLaw Z P n)) →
      (Tendsto (fun n : ℕ ↦ entropy (blockLaw Z P n) / n) atTop (𝓝 h) ↔
        InformationTheory.HasDiffEntropyRate f h) := fun hf hPf ↦ by
    simp only [(hf _).entropy_eq, InformationTheory.HasDiffEntropyRate]
  obtain ⟨h, hh, hle, -⟩ := InformationTheory.HasDiffEntropyRate.exists_entropyPowerOf_add_le
    ((rate hp hPX).1 h₁X.2) ((rate hq hPY).1 h₂Y.2) hX hY hXY ((isStationary_iff hX).1 hXs)
    ((isStationary_iff hY).1 hYs) hX2.integrable_sq hY2.integrable_sq (hasBlockDensities hX hp)
    (hasBlockDensities hY hq) (hasBlockDensities hZ hr)
    (fun n ↦ (hp n).hasFiniteEntropy_iff.1 (h₁X.1 n))
    (fun n ↦ (hq n).hasFiniteEntropy_iff.1 (h₂Y.1 n))
  refine ⟨h, ⟨hfin, (rate hr hPZ).2 hh⟩, ?_⟩
  simp only [InformationTheory.entropyPowerOf, ← add_div] at hle
  exact (div_le_div_iff_of_pos_right (by positivity)).1 hle

/-- **Cramér's theorem.** In a separable normed space, the sum of two independent vectors is normal
exactly when both are normal. A normal law may be degenerate: a point mass is normal. -/
theorem isGaussian_conv_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsGaussian (μ ∗ ν) ↔ IsGaussian μ ∧ IsGaussian ν := by
  have key : ∀ (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      IsGaussian (μ ∗ ν) → IsGaussian ν := fun μ ν _ _ h ↦ by
    refine isGaussian_of_map_eq_gaussianReal fun L ↦ ?_
    have h1 := h.map_eq_gaussianReal L
    rw [Measure.map_conv_continuousLinearMap] at h1
    have : IsProbabilityMeasure (μ.map L) :=
      (Measure.isProbabilityMeasure_map_iff L.continuous.aemeasurable).2 inferInstance
    have : IsProbabilityMeasure (ν.map L) :=
      (Measure.isProbabilityMeasure_map_iff L.continuous.aemeasurable).2 inferInstance
    exact InformationTheory.exists_eq_gaussianReal_of_conv_eq_gaussianReal _ _ h1
  exact ⟨fun h ↦ ⟨key ν μ (by rwa [Measure.conv_comm]), key μ ν h⟩, fun ⟨_, _⟩ ↦ isGaussian_conv⟩

end EntropyPowerInequalityChallenge
