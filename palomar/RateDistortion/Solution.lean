module

public import InformationTheory.Differential.Law
public import InformationTheory.RateDistortion.CodingConverse
public import InformationTheory.RateDistortion.CodingConvexity
public import InformationTheory.RateDistortion.CodingErgodic
public import InformationTheory.RateDistortion.ErrorFrequency
public import InformationTheory.RateDistortion.ExistsMinimizer
public import InformationTheory.RateDistortion.MoreError
public import InformationTheory.RateDistortion.RateLagrangian
public import InformationTheory.RateDistortion.StationaryRate
public import RateDistortion.Defs

/-!
# Solution: the rate of a source for a fidelity criterion

The statements of `palomar/RateDistortion/Challenge.lean`, word for word, proved from the library.
The definitions of the Challenge are in `palomar/RateDistortion/Defs.lean`. The first sections
relate them to those of the library, where a distance has real values, the rate is the greatest
lower bound over the systems whose mean distance is exactly a given number, and a source of
sequences is a sequence of random variables.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace RateDistortion

/-! ### The definitions of the Challenge and those of the library -/

section Systems

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
  [IsProbabilityMeasure μ] {d : α → β → ℝ≥0} {κ : Kernel α β} [IsMarkovKernel κ]

theorem mutualInfo_eq (μ : Measure α) [IsProbabilityMeasure μ] (κ : Kernel α β)
    [IsMarkovKernel κ] : mutualInfo μ κ = InformationTheory.mutualInfoMeasure (μ ⊗ₘ κ) := by
  rw [mutualInfo, InformationTheory.mutualInfoMeasure, Measure.fst_compProd, Measure.snd_compProd]

theorem lagrangian_eq (μ : Measure α) [IsProbabilityMeasure μ] (d : α → β → ℝ≥0) (κ : Kernel α β)
    [IsMarkovKernel κ] (s : ℝ≥0) : mutualInfo μ κ + s * distortion μ κ d =
      InformationTheory.rateLagrangian μ (fun x y ↦ (d x y : ℝ)) s κ := by
  simp [mutualInfo_eq, InformationTheory.rateLagrangian, distortion]

theorem measurable_coe (hd : Measurable (Function.uncurry d)) :
    Measurable (Function.uncurry fun x y ↦ (d x y : ℝ)) := hd.coe_nnreal_real

omit [IsProbabilityMeasure μ] [IsMarkovKernel κ] in
theorem integrable_of_distortion_ne_top (hd : Measurable (Function.uncurry d))
    (h : distortion μ κ d ≠ ⊤) : Integrable (fun z : α × β ↦ (d z.1 z.2 : ℝ)) (μ ⊗ₘ κ) := by
  refine ⟨(measurable_coe hd).aestronglyMeasurable, ?_⟩
  simpa [HasFiniteIntegral, distortion, lt_top_iff_ne_top] using h

omit [IsProbabilityMeasure μ] [IsMarkovKernel κ] in
theorem integral_eq_toReal (hd : Measurable (Function.uncurry d)) :
    ∫ z, (d z.1 z.2 : ℝ) ∂(μ ⊗ₘ κ) = (distortion μ κ d).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun z ↦ NNReal.coe_nonneg _)
    (measurable_coe hd).aestronglyMeasurable]
  simp [distortion]

omit [IsProbabilityMeasure μ] [IsMarkovKernel κ] in
theorem distortion_eq_ofReal (h : Integrable (fun z : α × β ↦ (d z.1 z.2 : ℝ)) (μ ⊗ₘ κ)) :
    distortion μ κ d = ENNReal.ofReal (∫ z, (d z.1 z.2 : ℝ) ∂(μ ⊗ₘ κ)) := by
  rw [ofReal_integral_eq_lintegral_ofReal h (.of_forall fun z ↦ NNReal.coe_nonneg _)]
  simp [distortion]

omit [IsProbabilityMeasure μ] in
theorem rate_le {D : ℝ≥0∞} (h : distortion μ κ d ≤ D) : rate μ d D ≤ mutualInfo μ κ :=
  iInf_le_of_le κ <| iInf_le_of_le inferInstance <| iInf_le_of_le h le_rfl

omit [IsProbabilityMeasure μ] [IsMarkovKernel κ] in
theorem rate_anti : Antitone (rate μ d) := fun _ _ h ↦
  le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hD ↦ rate_le (hD.trans h)

omit [IsProbabilityMeasure μ] [IsMarkovKernel κ] in
theorem exists_lt_of_rate_lt {D r : ℝ≥0∞} (h : rate μ d D < r) :
    ∃ κ : Kernel α β, IsMarkovKernel κ ∧ distortion μ κ d ≤ D ∧ mutualInfo μ κ < r := by
  simp only [rate, iInf_lt_iff] at h
  obtain ⟨κ, hκ, hD, h⟩ := h
  exact ⟨κ, hκ, hD, h⟩

/-- A system of finite mean distance has at least the rate of the library for its mean distance. -/
theorem rateAtFidelity_le (hd : Measurable (Function.uncurry d)) (h : distortion μ κ d ≠ ⊤) :
    InformationTheory.rateAtFidelity μ (fun x y ↦ (d x y : ℝ)) (distortion μ κ d).toReal ≤
      mutualInfo μ κ := by
  rw [mutualInfo_eq]
  exact iInf_le_of_le κ <| iInf_le_of_le inferInstance <|
    iInf_le_of_le (integrable_of_distortion_ne_top hd h) <|
      iInf_le_of_le (integral_eq_toReal hd) le_rfl

/-- The rate for the mean distance `D` is at most the rate of the library for every smaller one. -/
theorem rate_le_rateAtFidelity {v : ℝ} {D : ℝ≥0∞} (hv : ENNReal.ofReal v ≤ D) :
    rate μ d D ≤ InformationTheory.rateAtFidelity μ (fun x y ↦ (d x y : ℝ)) v := by
  refine le_iInf fun κ ↦ le_iInf fun hκ ↦ le_iInf fun hi ↦ le_iInf fun hv' ↦ ?_
  rw [← mutualInfo_eq]
  exact rate_le (by rwa [distortion_eq_ofReal hi, hv'])

end Systems

section Blocks

variable {n : ℕ}

theorem coe_blockDist (d : ℝ → ℝ → ℝ≥0) (x y : Fin n → ℝ) :
    (blockDist d n x y : ℝ) = InformationTheory.blockDistortion (fun a b ↦ (d a b : ℝ)) x y := by
  simp [blockDist, InformationTheory.blockDistortion]

theorem coe_blockDist_sqDist (x y : Fin n → ℝ) :
    (blockDist sqDist n x y : ℝ) = InformationTheory.meanSqError x y := by
  simp [blockDist, sqDist, InformationTheory.meanSqError]

theorem measurable_blockDist {d : ℝ → ℝ → ℝ≥0} (hd : Measurable (Function.uncurry d)) (n : ℕ) :
    Measurable (Function.uncurry (blockDist d n)) :=
  (Finset.measurable_fun_sum _ fun i _ ↦ hd.comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))).div_const _

theorem measurable_sqDist : Measurable (Function.uncurry sqDist) := by
  unfold sqDist Function.uncurry
  fun_prop

/-- For the mean square error, the rate is that of the library, where the error is exactly `N`: more
error can always be added. -/
theorem rate_sqDist_eq (hn : 0 < n) (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] (N : ℝ≥0) :
    rate μ (blockDist sqDist n) N =
      InformationTheory.rateAtFidelity μ InformationTheory.meanSqError N := by
  have hfun : (fun x y : Fin n → ℝ ↦ (blockDist sqDist n x y : ℝ)) =
      InformationTheory.meanSqError := by
    funext x y
    exact coe_blockDist_sqDist x y
  refine le_antisymm (hfun ▸ rate_le_rateAtFidelity (by simp)) ?_
  refine le_iInf fun κ ↦ le_iInf fun hκ ↦ le_iInf fun hD ↦ ?_
  have h := rateAtFidelity_le (measurable_blockDist measurable_sqDist n)
    (ne_top_of_le_ne_top ENNReal.coe_ne_top hD)
  rw [hfun] at h
  exact (InformationTheory.rateAtFidelity_meanSqError_anti hn μ
    (ENNReal.toReal_le_coe_of_le_coe hD)).trans h

theorem measurable_block (n : ℕ) : Measurable fun (x : ℤ → ℝ) (i : Fin n) ↦ x i := by fun_prop

instance (μ : Measure (ℤ → ℝ)) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (blockLaw μ n) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_block n).aemeasurable).2 inferInstance

/-- The samples of a random sequence, as the random variables of the library. -/
theorem sampleLaw_eval (μ : Measure (ℤ → ℝ)) :
    InformationTheory.sampleLaw (fun (k : ℤ) (x : ℤ → ℝ) ↦ x k) μ = μ := Measure.map_id

end Blocks

/-! ### Subadditivity -/

/-- Two parts of a block are sent through two systems that act separately, so that the rate of a
block of `m + k` samples is at most the sum of the rates of its first `m` and last `k` samples. -/
theorem rate_add_le {d : ℝ → ℝ → ℝ≥0} (hd : Measurable (Function.uncurry d)) {m k : ℕ}
    (hm : 0 < m) (ν : Measure (Fin (m + k) → ℝ)) [IsProbabilityMeasure ν] (D : ℝ≥0∞) :
    rate ν (blockDist d (m + k)) D ≤
      rate (ν.map fun x i ↦ x (Fin.castAdd k i)) (blockDist d m) D +
        rate (ν.map fun x j ↦ x (Fin.natAdd m j)) (blockDist d k) D := by
  set f₁ : (Fin (m + k) → ℝ) → Fin m → ℝ := fun x i ↦ x (Fin.castAdd k i)
  set f₂ : (Fin (m + k) → ℝ) → Fin k → ℝ := fun x j ↦ x (Fin.natAdd m j)
  have hm₁ : Measurable f₁ := by fun_prop
  have hm₂ : Measurable f₂ := by fun_prop
  have hp₁ : IsProbabilityMeasure (ν.map f₁) :=
    (Measure.isProbabilityMeasure_map_iff hm₁.aemeasurable).2 inferInstance
  have hp₂ : IsProbabilityMeasure (ν.map f₂) :=
    (Measure.isProbabilityMeasure_map_iff hm₂.aemeasurable).2 inferInstance
  conv_rhs => simp only [rate, ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf fun κ₂ ↦ le_iInf fun hκ₂ ↦ le_iInf fun hD₂ ↦ le_iInf fun κ₁ ↦
    le_iInf fun hκ₁ ↦ le_iInf fun hD₁ ↦ ?_
  have hη₁ : IsMarkovKernel (κ₁.comap f₁ hm₁) := Kernel.IsMarkovKernel.comap _ hm₁
  have hη₂ : IsMarkovKernel (κ₂.comap f₂ hm₂) := Kernel.IsMarkovKernel.comap _ hm₂
  set κ := κ₁.comap f₁ hm₁ ×ₖ κ₂.comap f₂ hm₂
  have hap : Measurable fun p : (Fin m → ℝ) × (Fin k → ℝ) ↦ Fin.append p.1 p.2 := by
    refine Measurable.of_eval fun i ↦ ?_
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i
    · simp only [Fin.append_left]; fun_prop
    · simp only [Fin.append_right]; fun_prop
  have hκ : IsMarkovKernel (κ.map fun p ↦ Fin.append p.1 p.2) := Kernel.IsMarkovKernel.map _ hap
  have hI : mutualInfo ν (κ.map fun p ↦ Fin.append p.1 p.2) ≤
      mutualInfo (ν.map f₁) κ₁ + mutualInfo (ν.map f₂) κ₂ := by
    simp only [mutualInfo_eq]
    rw [Measure.compProd_map hap]
    exact (InformationTheory.mutualInfoMeasure_map_prodMap_le _ measurable_id hap).trans <|
      (InformationTheory.mutualInfoMeasure_compProd_prod_le ν _ _).trans <|
        add_le_add (InformationTheory.mutualInfoMeasure_compProd_comap_le ν hm₁ κ₁)
          (InformationTheory.mutualInfoMeasure_compProd_comap_le ν hm₂ κ₂)
  refine (rate_le ?_).trans hI
  -- The distance of the whole block is the mean of those of its parts.
  have hmk : ((m : ℝ≥0∞) + k) ≠ 0 := by simp [hm.ne']
  have hmk' : ((m : ℝ≥0∞) + k) ≠ ⊤ := by simp
  have he (x : Fin (m + k) → ℝ) (p : (Fin m → ℝ) × (Fin k → ℝ)) :
      (blockDist d (m + k) x (Fin.append p.1 p.2) : ℝ≥0∞) =
        ((m : ℝ≥0∞) + k)⁻¹ * (m * blockDist d m (f₁ x) p.1 + k * blockDist d k (f₂ x) p.2) := by
    have h1 : (m : ℝ≥0) * blockDist d m (f₁ x) p.1 = ∑ i, d (f₁ x i) (p.1 i) := by
      have : (m : ℝ≥0) ≠ 0 := by exact_mod_cast hm.ne'
      rw [blockDist]; field_simp
    have h2 : (k : ℝ≥0) * blockDist d k (f₂ x) p.2 = ∑ j, d (f₂ x j) (p.2 j) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · have : (k : ℝ≥0) ≠ 0 := by exact_mod_cast hk.ne'
        rw [blockDist]; field_simp
    have h3 : blockDist d (m + k) x (Fin.append p.1 p.2) =
        ((m : ℝ≥0) + k)⁻¹ * (m * blockDist d m (f₁ x) p.1 + k * blockDist d k (f₂ x) p.2) := by
      rw [h1, h2, blockDist, Fin.sum_univ_add, div_eq_inv_mul]
      simp [f₁, f₂]
    have h4 : ((m : ℝ≥0) + k) ≠ 0 := by positivity
    rw [h3]
    push_cast [ENNReal.coe_inv h4]
    rfl
  have hB₁ : Measurable fun z : (Fin m → ℝ) × (Fin m → ℝ) ↦ (blockDist d m z.1 z.2 : ℝ≥0∞) :=
    (measurable_blockDist hd m).coe_nnreal_ennreal
  have hB₂ : Measurable fun z : (Fin k → ℝ) × (Fin k → ℝ) ↦ (blockDist d k z.1 z.2 : ℝ≥0∞) :=
    (measurable_blockDist hd k).coe_nnreal_ennreal
  have hB : Measurable fun z : (Fin (m + k) → ℝ) × (Fin (m + k) → ℝ) ↦
      (blockDist d (m + k) z.1 z.2 : ℝ≥0∞) := (measurable_blockDist hd (m + k)).coe_nnreal_ennreal
  have hx₁ (x : Fin (m + k) → ℝ) : Measurable fun p : (Fin m → ℝ) × (Fin k → ℝ) ↦
      (blockDist d m (f₁ x) p.1 : ℝ≥0∞) := hB₁.comp (measurable_const.prodMk measurable_fst)
  have hx₂ (x : Fin (m + k) → ℝ) : Measurable fun p : (Fin m → ℝ) × (Fin k → ℝ) ↦
      (blockDist d k (f₂ x) p.2 : ℝ≥0∞) := hB₂.comp (measurable_const.prodMk measurable_snd)
  have hG₁ : Measurable fun x ↦ ∫⁻ y, (blockDist d m (f₁ x) y : ℝ≥0∞) ∂κ₁ (f₁ x) :=
    hB₁.lintegral_kernel_prod_right'.comp hm₁
  have hG₂ : Measurable fun x ↦ ∫⁻ y, (blockDist d k (f₂ x) y : ℝ≥0∞) ∂κ₂ (f₂ x) :=
    hB₂.lintegral_kernel_prod_right'.comp hm₂
  have hsum : distortion ν (κ.map fun p ↦ Fin.append p.1 p.2) (blockDist d (m + k)) =
      ((m : ℝ≥0∞) + k)⁻¹ * (m * distortion (ν.map f₁) κ₁ (blockDist d m) +
        k * distortion (ν.map f₂) κ₂ (blockDist d k)) := by
    simp only [distortion]
    rw [Measure.lintegral_compProd hB, Measure.lintegral_compProd hB₁,
      Measure.lintegral_compProd hB₂, lintegral_map hB₁.lintegral_kernel_prod_right' hm₁,
      lintegral_map hB₂.lintegral_kernel_prod_right' hm₂,
      ← lintegral_const_mul _ hG₁, ← lintegral_const_mul _ hG₂,
      ← lintegral_add_left (hG₁.const_mul _),
      ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hmk)]
    refine lintegral_congr fun x ↦ ?_
    have hBx : Measurable fun y ↦ (blockDist d (m + k) x y : ℝ≥0∞) :=
      hB.comp (measurable_const.prodMk measurable_id)
    rw [Kernel.map_apply _ hap]
    refine (lintegral_map hBx hap).trans ((lintegral_congr fun p ↦ he x p).trans ?_)
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hmk),
      lintegral_add_left ((hx₁ x).const_mul _), lintegral_const_mul _ (hx₁ x),
      lintegral_const_mul _ (hx₂ x), Kernel.prod_apply, lintegral_prod _ (hx₁ x).aemeasurable,
      lintegral_prod _ (hx₂ x).aemeasurable]
    simp [Kernel.comap_apply]
  calc distortion ν (κ.map fun p ↦ Fin.append p.1 p.2) (blockDist d (m + k))
      ≤ ((m : ℝ≥0∞) + k)⁻¹ * (m * D + k * D) := by rw [hsum]; gcongr
    _ = D := by rw [← add_mul, ← mul_assoc, ENNReal.inv_mul_cancel hmk hmk', one_mul]

end RateDistortion

namespace RateDistortionChallenge

open RateDistortion

/-! ### Any source -/

section AnySource

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
  [IsProbabilityMeasure μ] {d : α → β → ℝ≥0}

theorem rate_convex (d : α → β → ℝ≥0) {a b : ℝ≥0∞} (hab : a + b = 1) (D₁ D₂ : ℝ≥0∞) :
    rate μ d (a * D₁ + b * D₂) ≤ a * rate μ d D₁ + b * rate μ d D₂ := by
  rcases eq_or_ne a 0 with rfl | ha
  · obtain rfl : b = 1 := by simpa using hab
    simp
  rcases eq_or_ne b 0 with rfl | hb
  · obtain rfl : a = 1 := by simpa using hab
    simp
  have ha' : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_self_add)
  have hb' : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_add_self)
  conv_rhs => simp only [rate, ENNReal.mul_iInf_of_ne ha ha', ENNReal.mul_iInf_of_ne hb hb',
    ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf fun κ₂ ↦ le_iInf fun hκ₂ ↦ le_iInf fun hD₂ ↦ le_iInf fun κ₁ ↦ le_iInf fun hκ₁ ↦
    le_iInf fun hD₁ ↦ ?_
  -- One of the two systems is chosen at random, the first with probability `a`.
  have hab' : a.toReal + b.toReal = 1 := by
    rw [← ENNReal.toReal_add ha' hb', hab, ENNReal.toReal_one]
  have hκ := InformationTheory.isMarkovKernel_mixKernel (κ₁ := κ₁) (κ₂ := κ₂)
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg hab'
  have hP := InformationTheory.compProd_mixKernel hκ μ
  rw [ENNReal.ofReal_toReal ha', ENNReal.ofReal_toReal hb'] at hP
  refine (rate_le (κ := InformationTheory.mixKernel a.toReal b.toReal κ₁ κ₂) ?_).trans ?_
  · rw [distortion, hP, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
    exact add_le_add (mul_le_mul_right hD₁ a) (mul_le_mul_right hD₂ b)
  · simp only [mutualInfo_eq, hP]
    exact InformationTheory.mutualInfoMeasure_add_smul_le
      (by rw [Measure.fst_compProd, Measure.fst_compProd]) hab

theorem rate_le_log_of_code (hd : Measurable (Function.uncurry d)) {M : ℕ} {f : α → Fin M}
    (hf : Measurable f) (g : Fin M → β) {D : ℝ≥0∞} (hD : ∫⁻ x, d x (g (f x)) ∂μ ≤ D) :
    rate μ d D ≤ ENNReal.ofReal (Real.log M) := by
  rcases eq_or_ne D ⊤ with rfl | hD'
  · obtain ⟨κ, hκ, hI, -⟩ := InformationTheory.exists_kernel_of_sourceCode μ (ρ := fun _ _ ↦ 0)
      measurable_const hf g (integrable_const 0)
    exact (rate_le le_top).trans (mutualInfo_eq μ κ ▸ hI)
  have hint : Integrable (fun x ↦ (d x (g (f x)) : ℝ)) μ := by
    refine ⟨(hd.comp (measurable_id.prodMk
      ((measurable_of_finite g).comp hf))).coe_nnreal_real.aestronglyMeasurable, ?_⟩
    simpa [HasFiniteIntegral] using hD.trans_lt hD'.lt_top
  obtain ⟨κ, hκ, hI, hi, hv⟩ := InformationTheory.exists_kernel_of_sourceCode μ (measurable_coe hd)
    hf g hint
  refine (rate_le ?_).trans (mutualInfo_eq μ κ ▸ hI)
  rw [distortion_eq_ofReal hi, hv, ofReal_integral_eq_lintegral_ofReal hint
    (.of_forall fun x ↦ NNReal.coe_nonneg _)]
  simpa using hD

theorem isMin_iff_exp_form (hd : Measurable (Function.uncurry d)) {s : ℝ≥0} (hs : 0 < s)
    {κ : Kernel α β} [IsMarkovKernel κ] (hκ : mutualInfo μ κ + s * distortion μ κ d ≠ ⊤) :
    (∀ κ' : Kernel α β, IsMarkovKernel κ' →
        mutualInfo μ κ + s * distortion μ κ d ≤ mutualInfo μ κ' + s * distortion μ κ' d) ↔
      ∃ B : α → ℝ, Measurable B ∧ (∀ x, 0 < B x) ∧
        μ ⊗ₘ κ = (μ.prod (κ ∘ₘ μ)).withDensity
          (fun z ↦ ENNReal.ofReal (B z.1 * Real.exp (-s * d z.1 z.2))) ∧
        ∀ y, ∫⁻ x, ENNReal.ofReal (B x * Real.exp (-s * d x y)) ∂μ ≤ 1 := by
  rw [lagrangian_eq] at hκ
  rw [← InformationTheory.isMinOn_rateLagrangian_iff_exists_exp_form (measurable_coe hd)
    (fun x y ↦ NNReal.coe_nonneg _) (NNReal.coe_pos.2 hs) hκ, lagrangian_eq]
  exact forall₂_congr fun κ' hκ' ↦ by rw [lagrangian_eq]

theorem rate_eq_of_exp_form (hd : Measurable (Function.uncurry d)) {s : ℝ≥0} (hs : 0 < s)
    {κ : Kernel α β} [IsMarkovKernel κ] (hκ : distortion μ κ d ≠ ⊤) {q : Measure β}
    [IsProbabilityMeasure q] {B : α → ℝ} (hB : Measurable B) (hB0 : ∀ x, 0 ≤ B x)
    (hP : μ ⊗ₘ κ = (μ.prod q).withDensity
      fun z ↦ ENNReal.ofReal (B z.1 * Real.exp (-s * d z.1 z.2)))
    (h1 : ∀ y, ∫⁻ x, ENNReal.ofReal (B x * Real.exp (-s * d x y)) ∂μ ≤ 1) :
    rate μ d (distortion μ κ d) = mutualInfo μ κ := by
  refine le_antisymm (rate_le le_rfl) (le_iInf fun κ' ↦ le_iInf fun hκ' ↦ le_iInf fun hD ↦ ?_)
  have h := InformationTheory.rateLagrangian_le_of_exp_form (measurable_coe hd)
    (fun x y ↦ NNReal.coe_nonneg _) (NNReal.coe_pos.2 hs) hB hB0 hP h1 κ'
  rw [← lagrangian_eq, ← lagrangian_eq] at h
  refine ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top ENNReal.coe_ne_top hκ) (h.trans ?_)
  gcongr

theorem exp_form_of_rate_eq (hd : Measurable (Function.uncurry d)) {κ : Kernel α β}
    [IsMarkovKernel κ] {D₀ D D₁ : ℝ≥0} (hκ : distortion μ κ d ≤ D)
    (hκD : mutualInfo μ κ = rate μ d D) (h0 : D₀ < D) (h0' : rate μ d D₀ ≠ ⊤) (h1 : D < D₁)
    (h1' : rate μ d D₁ < rate μ d D) :
    ∃ s : ℝ≥0, 0 < s ∧ ∃ B : α → ℝ, Measurable B ∧ (∀ x, 0 < B x) ∧
      μ ⊗ₘ κ = (μ.prod (κ ∘ₘ μ)).withDensity
        (fun z ↦ ENNReal.ofReal (B z.1 * Real.exp (-s * d z.1 z.2))) ∧
      ∀ y, ∫⁻ x, ENNReal.ofReal (B x * Real.exp (-s * d x y)) ∂μ ≤ 1 := by
  have hκtop : distortion μ κ d ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hκ
  have hfin : rate μ d D ≠ ⊤ :=
    ne_top_of_le_ne_top h0' (rate_anti (ENNReal.coe_le_coe.2 h0.le))
  -- The mean distance of `κ` is `D`: the rate is convex, and smaller for a greater distance.
  have hκ' : distortion μ κ d = D := by
    by_contra hne
    lift distortion μ κ d to ℝ≥0 using hκtop with v hv
    have hvD : v < D := lt_of_le_of_ne (ENNReal.coe_le_coe.1 hκ) fun h ↦ hne (by rw [h])
    have hvD₁ : (0 : ℝ) < D₁ - v := sub_pos.2 (NNReal.coe_lt_coe.2 (hvD.trans h1))
    have hvD' : (0 : ℝ) < D - v := sub_pos.2 (NNReal.coe_lt_coe.2 hvD)
    have h1D : (0 : ℝ) < D₁ - D := sub_pos.2 (NNReal.coe_lt_coe.2 h1)
    let a : ℝ≥0 := ⟨(D₁ - D) / (D₁ - v), by positivity⟩
    let b : ℝ≥0 := ⟨(D - v) / (D₁ - v), by positivity⟩
    have hab : a + b = 1 := by
      ext
      change ((D₁ : ℝ) - D) / (D₁ - v) + (D - v) / (D₁ - v) = 1
      field_simp
      ring
    have hmean : a * v + b * D₁ = D := by
      ext
      change ((D₁ : ℝ) - D) / (D₁ - v) * v + (D - v) / (D₁ - v) * D₁ = D
      field_simp
      ring
    have hb : (b : ℝ≥0∞) ≠ 0 := by
      have : 0 < b := div_pos hvD' hvD₁
      exact_mod_cast this.ne'
    have h := rate_convex μ d (a := a) (b := b) (by exact_mod_cast hab) v D₁
    rw [show (a : ℝ≥0∞) * v + b * D₁ = D by exact_mod_cast congrArg ((↑) : ℝ≥0 → ℝ≥0∞) hmean] at h
    have h2 : rate μ d v ≤ rate μ d D := hκD ▸ rate_le hv.ge
    refine lt_irrefl _ (h.trans_lt ?_)
    calc (a : ℝ≥0∞) * rate μ d v + b * rate μ d D₁
        < a * rate μ d D + b * rate μ d D := by
          refine ENNReal.add_lt_add_of_le_of_lt ?_ (by gcongr) ?_
          · exact ENNReal.mul_ne_top ENNReal.coe_ne_top (ne_top_of_le_ne_top hfin h2)
          · exact (ENNReal.mul_lt_mul_iff_right hb ENNReal.coe_ne_top).2 h1'
      _ = rate μ d D := by
          rw [← add_mul, ← ENNReal.coe_add, hab, ENNReal.coe_one, one_mul]
  have hD : (distortion μ κ d).toReal = D := by rw [hκ', ENNReal.coe_toReal]
  obtain ⟨κ₀, hκ₀, hd₀, hI₀⟩ := exists_lt_of_rate_lt h0'.lt_top
  obtain ⟨κ₁, hκ₁, hd₁, hI₁⟩ := exists_lt_of_rate_lt h1'
  have hR := rate_le_rateAtFidelity (μ := μ) (d := d) (v := D) (D := D) (by simp)
  obtain ⟨s, hs, B, hB, hB0, hP, -, -, hB1⟩ :=
    InformationTheory.exists_exp_form_of_mutualInfoMeasure_eq_rateAtFidelity (measurable_coe hd)
      (fun x y ↦ NNReal.coe_nonneg _) (κ := κ) (integrable_of_distortion_ne_top hd hκtop)
      (v₀ := (distortion μ κ₀ d).toReal) (v₁ := D) (v₂ := (distortion μ κ₁ d).toReal)
      ((integral_eq_toReal hd).trans hD)
      (by
        rw [← mutualInfo_eq]
        exact le_antisymm (hκD.trans_le hR) (hD ▸ rateAtFidelity_le hd hκtop))
      ((ENNReal.toReal_le_coe_of_le_coe hd₀).trans_lt (NNReal.coe_lt_coe.2 h0))
      (ne_top_of_le_ne_top hI₀.ne
        (rateAtFidelity_le hd (ne_top_of_le_ne_top ENNReal.coe_ne_top hd₀)))
      (by
        by_contra h
        refine hI₁.not_ge (rate_le ?_)
        rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.coe_ne_top hd₁),
          ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (not_lt.1 h))
      (((rateAtFidelity_le hd (ne_top_of_le_ne_top ENNReal.coe_ne_top hd₁)).trans_lt hI₁).trans_le
        hR)
  exact ⟨⟨s, hs.le⟩, hs, B, hB, hB0, hP, hB1⟩

theorem exists_isMin [TopologicalSpace β] [TopologicalSpace.MetrizableSpace β] [BorelSpace β]
    [CompactSpace β] [Nonempty β] (hd : Measurable (Function.uncurry d))
    (hc : ∀ x, Continuous (d x)) {s : ℝ≥0} (hs : 0 < s) :
    ∃ κ : Kernel α β, IsMarkovKernel κ ∧ ∀ κ' : Kernel α β, IsMarkovKernel κ' →
      mutualInfo μ κ + s * distortion μ κ d ≤ mutualInfo μ κ' + s * distortion μ κ' d := by
  obtain ⟨κ, hκ, h⟩ := InformationTheory.exists_isMinOn_rateLagrangian μ (measurable_coe hd)
    (fun x y ↦ NNReal.coe_nonneg _) (fun x ↦ NNReal.continuous_coe.comp (hc x))
    (NNReal.coe_pos.2 hs) isCompact_univ (c := id) measurable_id (fun y ↦ Set.mem_univ y)
    (.of_forall fun x y ↦ le_rfl)
  exact ⟨κ, hκ, fun κ' hκ' ↦ by rw [lagrangian_eq, lagrangian_eq]; exact h κ' hκ'⟩

end AnySource

/-! ### Stationary ergodic sources -/

section Sequences

variable {μ : Measure (ℤ → ℝ)} [IsProbabilityMeasure μ] {d : ℝ → ℝ → ℝ≥0}

theorem tendsto_rate_div (hμ : MeasurePreserving shift μ μ) (hd : Measurable (Function.uncurry d))
    {D : ℝ≥0∞} (h1 : rate (blockLaw μ 1) (blockDist d 1) D ≠ ⊤) :
    Tendsto (fun n : ℕ ↦ rate (blockLaw μ n) (blockDist d n) D / n) atTop
      (𝓝 (sourceRate μ d D)) := by
  set a : ℕ → ℝ≥0∞ := fun n ↦ rate (blockLaw μ n) (blockDist d n) D with ha
  have hshift (m k : ℕ) : (blockLaw μ (m + k)).map (fun x j ↦ x (Fin.natAdd m j)) =
      blockLaw μ k := by
    have h := (hμ.iterate m).map_eq
    rw [blockLaw, Measure.map_map (by fun_prop) (measurable_block _), blockLaw]
    conv_rhs => rw [← h, Measure.map_map (measurable_block k) (hμ.iterate m).measurable]
    congr 1
    ext x j
    have hit (m : ℕ) (x : ℤ → ℝ) (i : ℤ) : shift^[m] x i = x (i + m) := by
      induction m generalizing x with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply, ih, shift]
        congr 1
        push_cast
        ring
    simp [hit, add_comm]
  have hsub {m : ℕ} (hm : 0 < m) (k : ℕ) : a (m + k) ≤ a m + a k := by
    have h := rate_add_le hd (k := k) hm (blockLaw μ (m + k)) D
    rw [hshift, blockLaw, Measure.map_map (by fun_prop) (measurable_block _)] at h
    exact h
  have hfin (n : ℕ) : a (n + 1) ≠ ⊤ := by
    induction n with
    | zero => exact h1
    | succ n ih => exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ih, h1⟩) (hsub n.succ_pos 1)
  have hfin₀ {n : ℕ} (hn : 0 < n) : a n ≠ ⊤ := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact hfin m
  -- Fekete's lemma for the rates as real numbers.
  set u : ℕ → ℝ := fun n ↦ if n = 0 then 0 else (a n).toReal with hu
  have hun {n : ℕ} (hn : 0 < n) : ENNReal.ofReal (u n / n) = a n / n := by
    rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 hn), ENNReal.ofReal_natCast]
    simp only [hu, hn.ne', ite_false]
    rw [ENNReal.ofReal_toReal (hfin₀ hn)]
  have hu0 (n : ℕ) : 0 ≤ u n := by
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
  have hlim : Tendsto (fun n : ℕ ↦ a n / n) atTop (𝓝 (ENNReal.ofReal hus.lim)) :=
    (ENNReal.tendsto_ofReal (hus.tendsto_lim hbdd)).congr'
      ((eventually_gt_atTop 0).mono fun n hn ↦ hun hn)
  have heq : ENNReal.ofReal hus.lim = sourceRate μ d D := by
    refine le_antisymm (le_iInf fun n ↦ le_iInf fun hn ↦ ?_)
      (ge_of_tendsto hlim ((eventually_gt_atTop 0).mono fun n hn ↦
        iInf_le_of_le n (iInf_le_of_le hn le_rfl)))
    change _ ≤ a n / n
    rw [← hun hn]
    exact ENNReal.ofReal_le_ofReal (hus.lim_le_div hbdd hn.ne')
  rwa [heq] at hlim

theorem exists_code (hμ : Ergodic shift μ) (hd : Continuous (Function.uncurry d)) {y₀ : ℝ}
    (hy₀ : ∫⁻ x, d (x 0) y₀ ∂μ ≠ ⊤) {D : ℝ≥0∞} (hD : D ≠ ⊤) {R : ℝ}
    (hR : sourceRate μ d D < ENNReal.ofReal R) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∃ (M : ℕ) (f : (Fin N → ℝ) → Fin M) (g : Fin M → Fin N → ℝ),
      (M : ℝ) ≤ Real.exp (N * R) ∧ Measurable f ∧
        ∫⁻ x, blockDist d N x (g (f x)) ∂(blockLaw μ N) ≤ D + ε := by
  wlog hε1 : ε ≠ ⊤ generalizing ε
  · filter_upwards [this one_pos ENNReal.one_ne_top] with N ⟨M, f, g, hM, hf, hD⟩
    exact ⟨M, f, g, hM, hf, hD.trans (by rw [not_not.1 hε1, add_top]; exact le_top)⟩
  -- A system of the blocks of `n` samples whose information for each sample is below `R`.
  simp only [sourceRate, iInf_lt_iff] at hR
  obtain ⟨n, hn, hR⟩ := hR
  have hn' : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  rw [ENNReal.div_lt_iff (.inl hn') (.inl (by simp))] at hR
  obtain ⟨κ, hκ, hκD, hI⟩ := exists_lt_of_rate_lt hR
  rw [mutualInfo_eq] at hI
  have hdm : Measurable (Function.uncurry d) := hd.measurable
  have hκtop := ne_top_of_le_ne_top hD hκD
  have hdc (N : ℕ) (x y : Fin N → ℝ) := coe_blockDist d x y
  have hint := integrable_of_distortion_ne_top (measurable_blockDist hdm n) hκtop
  have hv := integral_eq_toReal (μ := blockLaw μ n) (κ := κ) (measurable_blockDist hdm n)
  simp only [hdc] at hint hv
  set I := InformationTheory.mutualInfoMeasure (blockLaw μ n ⊗ₘ κ) with hIdef
  have hItop : I ≠ ⊤ := hI.ne_top
  have hR0 : 0 < R := by
    by_contra h
    simp [ENNReal.ofReal_of_nonpos (not_lt.1 h)] at hI
  have hIR : I.toReal / n < R := by
    rw [div_lt_iff₀ (Nat.cast_pos.2 hn)]
    have h := (ENNReal.toReal_lt_toReal hItop (by finiteness)).2 hI
    simpa [ENNReal.toReal_ofReal hR0.le] using h
  obtain ⟨η, hη, hηR, hηε⟩ : ∃ η > 0, I.toReal / n + η ≤ R ∧ η ≤ ε.toReal :=
    ⟨min (R - I.toReal / n) ε.toReal, lt_min (sub_pos.2 hIR) (ENNReal.toReal_pos hε.ne' hε1),
      by linarith [min_le_left (R - I.toReal / n) ε.toReal], min_le_right _ _⟩
  have href : Integrable (fun x : ℤ → ℝ ↦ (d (x 0) y₀ : ℝ)) μ := by
    have hm₀ : Measurable fun a : ℝ ↦ d a y₀ := hdm.comp (measurable_id.prodMk measurable_const)
    have hm : Measurable fun x : ℤ → ℝ ↦ d (x 0) y₀ := hm₀.comp (measurable_pi_apply 0)
    refine ⟨hm.coe_nnreal_real.aestronglyMeasurable, ?_⟩
    simpa [HasFiniteIntegral, lt_top_iff_ne_top] using hy₀
  obtain ⟨F, hF⟩ := InformationTheory.eventually_exists_code_of_kernel
    (X := fun (k : ℤ) (x : ℤ → ℝ) ↦ x k) (prob := μ) (fun k ↦ measurable_pi_apply k)
    (by rw [InformationTheory.IsErgodicSequence, sampleLaw_eval]; exact hμ)
    (d := fun a b ↦ (d a b : ℝ)) (NNReal.continuous_coe.comp hd) (fun x y ↦ NNReal.coe_nonneg _)
    href hn (κ := κ) hint hItop hη
  filter_upwards [hF] with N ⟨M, f, g, hM, hf, _, hi, hle⟩
  refine ⟨M, f, g, hM.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hηR
    (Nat.cast_nonneg N))), hf, ?_⟩
  change ∫ x, _ ∂(blockLaw μ N) ≤ ∫ z, _ ∂(blockLaw μ n ⊗ₘ κ) + η at hle
  change Integrable _ (blockLaw μ N) at hi
  simp only [← hdc] at hi hle
  have hle' : ∫ x, (blockDist d N x (g (f x)) : ℝ) ∂(blockLaw μ N) ≤
      (distortion (blockLaw μ n) κ (blockDist d n)).toReal + ε.toReal := by
    rw [← hv]
    simp only [← hdc]
    linarith
  calc ∫⁻ x, blockDist d N x (g (f x)) ∂(blockLaw μ N)
      = ENNReal.ofReal (∫ x, (blockDist d N x (g (f x)) : ℝ) ∂(blockLaw μ N)) := by
        rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x ↦ NNReal.coe_nonneg _)]
        simp
    _ ≤ distortion (blockLaw μ n) κ (blockDist d n) + ε := by
        refine (ENNReal.ofReal_le_ofReal hle').trans (ENNReal.ofReal_add_le.trans ?_)
        rw [ENNReal.ofReal_toReal hκtop, ENNReal.ofReal_toReal hε1]
    _ ≤ D + ε := by gcongr

theorem sourceRate_le_of_code (hd : Measurable (Function.uncurry d)) {N : ℕ} (hN : 0 < N) {M : ℕ}
    {f : (Fin N → ℝ) → Fin M} (hf : Measurable f) (g : Fin M → Fin N → ℝ) {D : ℝ≥0∞}
    (hD : ∫⁻ x, blockDist d N x (g (f x)) ∂(blockLaw μ N) ≤ D) :
    N * sourceRate μ d D ≤ ENNReal.ofReal (Real.log M) := by
  refine le_trans ?_ (rate_le_log_of_code (blockLaw μ N) (measurable_blockDist hd N) hf g hD)
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast hN.ne')) (.inl (by simp))]
  exact iInf_le_of_le N (iInf_le_of_le hN le_rfl)

end Sequences

/-! ### Known values and bounds -/

theorem rate_fairDigits_zero {n : ℕ} (hn : 0 < n) :
    rate (uniformOn (Set.univ : Set (Fin n → Bool)))
      (fun x y : Fin n → Bool ↦ (hammingDist x y / n : ℝ≥0)) 0 =
        ENNReal.ofReal (n * Real.log 2) := by
  have hd : Measurable (Function.uncurry fun x y : Fin n → Bool ↦ (hammingDist x y / n : ℝ≥0)) :=
    .of_discrete
  have hfun : (fun x y : Fin n → Bool ↦ ((hammingDist x y / n : ℝ≥0) : ℝ)) =
      fun x y ↦ (hammingDist x y : ℝ) / n := by
    funext x y
    push_cast
    rfl
  rw [← InformationTheory.rateAtFidelity_hammingDist_zero hn, ← hfun]
  refine le_antisymm (rate_le_rateAtFidelity (by simp)) ?_
  refine le_iInf fun κ ↦ le_iInf fun hκ ↦ le_iInf fun hD ↦ ?_
  have h0 := le_antisymm hD zero_le
  have h := rateAtFidelity_le hd (h0 ▸ ENNReal.zero_ne_top)
  rwa [h0, ENNReal.toReal_zero] at h

theorem rate_whiteNoise {n : ℕ} (hn : 0 < n) {Q N : ℝ≥0} (hQ : 0 < Q) (hN : 0 < N) :
    rate (Measure.pi fun _ : Fin n ↦ gaussianReal 0 Q) (blockDist sqDist n) N =
      ENNReal.ofReal (n / 2 * Real.log (Q / N)) := by
  rw [rate_sqDist_eq hn, ← InformationTheory.rateAtFidelity_whiteNoise_meanSqError hn
    (NNReal.coe_pos.2 hQ) (NNReal.coe_pos.2 hN), InformationTheory.whiteNoise, Real.toNNReal_coe]

theorem rate_le_of_power {n : ℕ} (hn : 0 < n) (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    {Q N : ℝ≥0} (hQ : ∫⁻ x, ∑ i, ‖x i‖ₑ ^ 2 ∂μ ≤ n * Q) (hN : 0 < N) :
    rate μ (blockDist sqDist n) N ≤ ENNReal.ofReal (n / 2 * Real.log (Q / N)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hN' : (0 : ℝ) < N := NNReal.coe_pos.2 hN
  have he (x : Fin n → ℝ) : ∑ i, ‖x i‖ₑ ^ 2 = ENNReal.ofReal (∑ i, x i ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sq_nonneg _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), Real.eNorm_eq_ofReal_abs]
  simp only [he] at hQ
  have hm : AEStronglyMeasurable (fun x : Fin n → ℝ ↦ ∑ i, x i ^ 2) μ :=
    Measurable.aestronglyMeasurable (by fun_prop)
  have h0 (x : Fin n → ℝ) : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hint : Integrable (fun x : Fin n → ℝ ↦ ∑ i, x i ^ 2) μ :=
    (lintegral_ofReal_ne_top_iff_integrable hm (.of_forall h0)).1
      (ne_top_of_le_ne_top (by finiteness) hQ)
  set P := (∫ x, ∑ i, x i ^ 2 ∂μ) / n with hP
  have hPQ : P ≤ Q := by
    rw [hP, div_le_iff₀ hn', integral_eq_lintegral_of_nonneg_ae (.of_forall h0) hm, mul_comm]
    refine (ENNReal.toReal_mono (by finiteness) hQ).trans_eq (by simp)
  have hP0 : 0 ≤ P := div_nonneg (integral_nonneg h0) hn'.le
  rw [rate_sqDist_eq hn]
  refine (InformationTheory.rateAtFidelity_meanSqError_le_of_power hn hint (Q := P)
    (by rw [hP]; field_simp) hN').trans ?_
  rcases hP0.eq_or_lt with h | h
  · simp [← h]
  · gcongr

theorem le_rate_of_density {n : ℕ} (hn : 0 < n) (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (hμ : μ ≪ volume) (hint : Integrable (llr μ volume) μ) {N : ℝ≥0} (hN : 0 < N) :
    ENNReal.ofReal (-∫ x, llr μ volume x ∂μ -
        n / 2 * Real.log (2 * Real.pi * Real.exp 1 * N)) ≤ rate μ (blockDist sqDist n) N := by
  rw [rate_sqDist_eq hn]
  have hp := InformationTheory.isProbDensity_toReal_rnDeriv hμ
  have h := InformationTheory.ofReal_le_rateAtFidelity_meanSqError hn hp
    ((InformationTheory.integrable_negMulLog_toReal_rnDeriv_iff hμ).2 hint) (NNReal.coe_pos.2 hN)
  rw [InformationTheory.withDensity_ofReal_toReal_rnDeriv hμ] at h
  convert h using 2
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hN' : (0 : ℝ) < N := NNReal.coe_pos.2 hN
  rw [InformationTheory.entropyPower, InformationTheory.entropyPowerOf,
    InformationTheory.diffEntropy_toReal_rnDeriv hμ, Real.log_div (by positivity) hN'.ne',
    Real.log_div (by positivity) (by positivity), Real.log_exp,
    Real.log_mul (by positivity) hN'.ne']
  field_simp
  ring

end RateDistortionChallenge
