module

public import InformationTheory.RateDistortion.Basic
public import Mathlib.Probability.Kernel.WithDensity

/-! # The systems of exponential form

For a source law `μ`, a nonnegative distance `ρ`, a multiplier `s > 0` and a probability measure `r`
on the outputs, let `Z_r(x) = ∫ e^{-s ρ(x, y)} r(dy)` (`gibbsNorm`) and let the system `κ_r`
(`gibbsSystem`) send `x` into the law `e^{-s ρ(x, y)} r(dy) / Z_r(x)`. For every system `κ`, in
`[0, ∞]`,

`D(μ ⊗ₘ κ ‖ μ × r) + s ∫ ρ = D(μ ⊗ₘ κ ‖ μ ⊗ₘ κ_r) + ∫ -log Z_r dμ`

(`klDiv_add_lintegral_eq`). Hence the Lagrangian of `κ` is at least `W(r) = ∫ -log Z_r dμ`
(`gibbsValue`) for the output law `r` of `κ`, and the Lagrangian of `κ_r` is at most `W(r)`.

## Main definitions

* `InformationTheory.gibbsNorm`, `InformationTheory.gibbsSystem`, `InformationTheory.gibbsValue`

## Main statements

* `InformationTheory.klDiv_add_lintegral_neg_llr`
* `InformationTheory.klDiv_add_lintegral_eq`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real

open scoped ENNReal

namespace InformationTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- For probability measures `P ≪ M`, the negative part of the logarithm of the likelihood ratio has
a finite integral under `P`, and the divergence is the difference of the integrals of the positive
and of the negative part. -/
theorem klDiv_add_lintegral_neg_llr {P M : Measure α} [IsProbabilityMeasure P]
    [IsProbabilityMeasure M] (h : P ≪ M) :
    ∫⁻ x, ENNReal.ofReal (-llr P M x) ∂P ≠ ⊤ ∧
      klDiv P M + ∫⁻ x, ENNReal.ofReal (-llr P M x) ∂P = ∫⁻ x, ENNReal.ofReal (llr P M x) ∂P := by
  have hm : Measurable (llr P M) := measurable_llr _ _
  have hneg : ∫⁻ x, ENNReal.ofReal (-llr P M x) ∂P ≠ ⊤ := by
    have hm' : Measurable fun x ↦ ENNReal.ofReal (-llr P M x) := hm.neg.ennreal_ofReal
    rw [← lintegral_rnDeriv_mul h hm'.aemeasurable]
    refine ne_top_of_le_ne_top (b := 1) ENNReal.one_ne_top ?_
    calc ∫⁻ x, P.rnDeriv M x * ENNReal.ofReal (-llr P M x) ∂M ≤ ∫⁻ _, 1 ∂M := by
          refine lintegral_mono_ae ((Measure.rnDeriv_lt_top P M).mono fun x hx ↦ ?_)
          rw [← ENNReal.ofReal_toReal hx.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [llr]
          set t := (P.rnDeriv M x).toReal with ht
          have := negMulLog_le_one_sub_self (x := t) ENNReal.toReal_nonneg
          rw [negMulLog] at this
          have h0 : 0 ≤ t := ENNReal.toReal_nonneg
          linarith
      _ = 1 := by simp
  refine ⟨hneg, ?_⟩
  by_cases hi : Integrable (llr P M) P
  · rw [klDiv_of_ac_of_integrable h hi]
    have h1 := integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi
    have h2 : ∫⁻ x, ENNReal.ofReal (llr P M x) ∂P ≠ ⊤ :=
      hi.lintegral_lt_top.ne
    have h3 := integral_llr_add_sub_measure_univ_nonneg h hi
    simp only [probReal_univ, add_sub_cancel_right] at h3 ⊢
    rw [h1] at h3 ⊢
    rw [← ENNReal.toReal_sub_of_le (by
      exact (ENNReal.toReal_le_toReal hneg h2).1 (sub_nonneg.1 h3)) h2,
      ENNReal.ofReal_toReal (ENNReal.sub_ne_top h2)]
    exact tsub_add_cancel_of_le ((ENNReal.toReal_le_toReal hneg h2).1 (sub_nonneg.1 h3))
  · rw [klDiv_of_not_integrable hi, top_add]
    by_contra h2
    refine hi ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have h4 : ∀ x, ENNReal.ofReal ‖llr P M x‖ =
        ENNReal.ofReal (llr P M x) + ENNReal.ofReal (-llr P M x) := fun x ↦ by
      rw [Real.norm_eq_abs]
      rcases le_total 0 (llr P M x) with h | h
      · rw [abs_of_nonneg h, ENNReal.ofReal_of_nonpos (neg_nonpos.2 h), add_zero]
      · rw [abs_of_nonpos h, ENNReal.ofReal_of_nonpos h, zero_add]
    simp_rw [h4]
    rw [lintegral_add_left hm.ennreal_ofReal]
    exact ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 (Ne.symm h2), lt_top_iff_ne_top.2 hneg⟩

section Gibbs

variable {ρ : α → β → ℝ} {s : ℝ}

/-- The normalization `Z_r(x) = ∫ e^{-s ρ(x, y)} r(dy)`. -/
noncomputable def gibbsNorm (ρ : α → β → ℝ) (s : ℝ) (r : Measure β) (x : α) : ℝ :=
  ∫ y, exp (-s * ρ x y) ∂r

theorem measurable_exp_neg_mul (hρ : Measurable (Function.uncurry ρ)) :
    Measurable fun z : α × β ↦ exp (-s * ρ z.1 z.2) :=
  measurable_exp.comp (hρ.const_mul (-s))

omit [MeasurableSpace α] [MeasurableSpace β] in
theorem exp_neg_mul_le_one (hρ₀ : ∀ x y, 0 ≤ ρ x y) (hs : 0 < s) (x : α) (y : β) :
    exp (-s * ρ x y) ≤ 1 :=
  exp_le_one_iff.2 (by nlinarith [hρ₀ x y])

theorem integrable_exp_neg_mul (hρ : Measurable (Function.uncurry ρ)) (hρ₀ : ∀ x y, 0 ≤ ρ x y)
    (hs : 0 < s) (r : Measure β) [IsFiniteMeasure r] (x : α) :
    Integrable (fun y ↦ exp (-s * ρ x y)) r :=
  .of_bound ((measurable_exp_neg_mul hρ).comp measurable_prodMk_left).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (exp_pos _).le]; exact exp_neg_mul_le_one hρ₀ hs x y)

theorem measurable_gibbsNorm (hρ : Measurable (Function.uncurry ρ)) (r : Measure β) [SFinite r] :
    Measurable (gibbsNorm ρ s r) :=
  (measurable_exp_neg_mul hρ).stronglyMeasurable.integral_prod_right'.measurable

theorem gibbsNorm_pos (hρ : Measurable (Function.uncurry ρ)) (hρ₀ : ∀ x y, 0 ≤ ρ x y)
    (hs : 0 < s) (r : Measure β) [IsProbabilityMeasure r] (x : α) : 0 < gibbsNorm ρ s r x :=
  integral_exp_pos (integrable_exp_neg_mul hρ hρ₀ hs r x)

theorem gibbsNorm_le_one (hρ : Measurable (Function.uncurry ρ)) (hρ₀ : ∀ x y, 0 ≤ ρ x y)
    (hs : 0 < s) (r : Measure β) [IsProbabilityMeasure r] (x : α) : gibbsNorm ρ s r x ≤ 1 := by
  calc gibbsNorm ρ s r x ≤ ∫ _, 1 ∂r := integral_mono (integrable_exp_neg_mul hρ hρ₀ hs r x)
        (integrable_const _) fun y ↦ exp_neg_mul_le_one hρ₀ hs x y
    _ = 1 := by simp

/-- The density `e^{-s ρ(x, y)} / Z_r(x)`. -/
noncomputable def gibbsDensity (ρ : α → β → ℝ) (s : ℝ) (r : Measure β) (x : α) (y : β) : ℝ≥0∞ :=
  ENNReal.ofReal ((gibbsNorm ρ s r x)⁻¹ * exp (-s * ρ x y))

theorem measurable_gibbsDensity (hρ : Measurable (Function.uncurry ρ)) (r : Measure β) [SFinite r] :
    Measurable (Function.uncurry (gibbsDensity ρ s r)) :=
  ((((measurable_gibbsNorm hρ r).comp measurable_fst).inv).mul
    (measurable_exp_neg_mul hρ)).ennreal_ofReal

/-- The system that sends `x` into the law `e^{-s ρ(x, y)} r(dy) / Z_r(x)`. -/
noncomputable def gibbsSystem (ρ : α → β → ℝ) (s : ℝ) (r : Measure β) [SFinite r] : Kernel α β :=
  Kernel.withDensity (Kernel.const α r) (gibbsDensity ρ s r)

theorem isMarkovKernel_gibbsSystem (hρ : Measurable (Function.uncurry ρ)) (hρ₀ : ∀ x y, 0 ≤ ρ x y)
    (hs : 0 < s) (r : Measure β) [IsProbabilityMeasure r] : IsMarkovKernel (gibbsSystem ρ s r) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  have hZ := gibbsNorm_pos hρ hρ₀ hs r x
  rw [gibbsSystem, Kernel.withDensity_apply' _ (measurable_gibbsDensity hρ r), Kernel.const_apply,
    setLIntegral_univ]
  simp only [gibbsDensity]
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrable_exp_neg_mul hρ hρ₀ hs r x).const_mul _)
    (Filter.Eventually.of_forall fun y ↦ mul_nonneg (inv_nonneg.2 hZ.le) (exp_pos _).le),
    integral_const_mul]
  change ENNReal.ofReal ((gibbsNorm ρ s r x)⁻¹ * gibbsNorm ρ s r x) = 1
  rw [inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]

/-- The joint law of the system `κ_r` has the density `e^{-s ρ(x, y)} / Z_r(x)` with respect to
`μ × r`. -/
theorem compProd_gibbsSystem (hρ : Measurable (Function.uncurry ρ)) (hρ₀ : ∀ x y, 0 ≤ ρ x y)
    (hs : 0 < s) (μ : Measure α) [SFinite μ] (r : Measure β) [IsProbabilityMeasure r] :
    μ ⊗ₘ gibbsSystem ρ s r = (μ.prod r).withDensity fun z ↦ gibbsDensity ρ s r z.1 z.2 := by
  have := isMarkovKernel_gibbsSystem hρ hρ₀ hs r
  have hd : Measurable fun z : α × β ↦ gibbsDensity ρ s r z.1 z.2 := measurable_gibbsDensity hρ r
  ext A hA
  rw [Measure.compProd_apply hA, withDensity_apply _ hA, ← lintegral_indicator hA,
    lintegral_prod _ (hd.indicator hA).aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  rw [gibbsSystem, Kernel.withDensity_apply' _ (measurable_gibbsDensity hρ r), Kernel.const_apply,
    ← lintegral_indicator (measurable_prodMk_left hA)]
  rfl

/-- The value `W(r) = ∫ -log Z_r dμ`, in `[0, ∞]`. -/
noncomputable def gibbsValue (μ : Measure α) (ρ : α → β → ℝ) (s : ℝ) (r : Measure β) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (-log (gibbsNorm ρ s r x)) ∂μ

/-- For every joint law `P` of first marginal `μ`,
`D(P ‖ μ × r) + s ∫ ρ dP = D(P ‖ μ ⊗ₘ κ_r) + ∫ -log Z_r dμ`. -/
theorem klDiv_add_lintegral_eq (hρ : Measurable (Function.uncurry ρ)) (hρ₀ : ∀ x y, 0 ≤ ρ x y)
    (hs : 0 < s) {μ : Measure α} [IsProbabilityMeasure μ] (r : Measure β) [IsProbabilityMeasure r]
    {P : Measure (α × β)} [IsProbabilityMeasure P] (hP : P.fst = μ) :
    klDiv P (μ.prod r) + ENNReal.ofReal s * ∫⁻ z, ENNReal.ofReal (ρ z.1 z.2) ∂P =
      klDiv P (μ ⊗ₘ gibbsSystem ρ s r) + gibbsValue μ ρ s r := by
  have := isMarkovKernel_gibbsSystem hρ hρ₀ hs r
  have hZ := gibbsNorm_pos hρ hρ₀ hs r
  have hZ1 := gibbsNorm_le_one hρ hρ₀ hs r
  have hZm := measurable_gibbsNorm (s := s) hρ r
  set M := μ.prod r with hM
  set M' := μ ⊗ₘ gibbsSystem ρ s r with hM'
  have hd : Measurable fun z : α × β ↦ gibbsDensity ρ s r z.1 z.2 := measurable_gibbsDensity hρ r
  have hd0 : ∀ z : α × β, 0 < (gibbsNorm ρ s r z.1)⁻¹ * exp (-s * ρ z.1 z.2) := fun z ↦
    mul_pos (inv_pos.2 (hZ _)) (exp_pos _)
  have hMM' : M' = M.withDensity fun z ↦ gibbsDensity ρ s r z.1 z.2 :=
    compProd_gibbsSystem hρ hρ₀ hs μ r
  have h1 : M' ≪ M := hMM' ▸ withDensity_absolutelyContinuous _ _
  have h2 : M ≪ M' := by
    rw [hMM']
    exact withDensity_absolutelyContinuous' hd.aemeasurable (Filter.Eventually.of_forall fun z ↦
      (ENNReal.ofReal_pos.2 (hd0 z)).ne')
  by_cases hPM : P ≪ M
  swap
  · rw [klDiv_of_not_ac hPM, klDiv_of_not_ac fun h ↦ hPM (h.trans h1), top_add, top_add]
  have hPM' : P ≪ M' := hPM.trans h2
  have hrn : M'.rnDeriv M =ᵐ[M] fun z ↦ gibbsDensity ρ s r z.1 z.2 := by
    conv_lhs => rw [hMM']
    exact Measure.rnDeriv_withDensity _ hd
  have hll : ∀ᵐ z ∂P, llr P M z + s * ρ z.1 z.2 =
      llr P M' z + -log (gibbsNorm ρ s r z.1) := by
    filter_upwards [hPM.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := M) hPM'), hPM.ae_le hrn,
      Measure.rnDeriv_pos hPM', hPM'.ae_le (Measure.rnDeriv_lt_top P M')] with z h3 h4 h5 h6
    simp only [llr]
    rw [← h3, Pi.mul_apply, h4, gibbsDensity, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hd0 z).le,
      log_mul (ENNReal.toReal_pos h5.ne' h6.ne).ne' (hd0 z).ne',
      log_mul (inv_pos.2 (hZ _)).ne' (exp_pos _).ne', log_exp, log_inv]
    ring
  obtain ⟨hn1, he1⟩ := klDiv_add_lintegral_neg_llr hPM
  obtain ⟨hn2, he2⟩ := klDiv_add_lintegral_neg_llr hPM'
  have hm1 : Measurable (llr P M) := measurable_llr _ _
  have hm2 : Measurable (llr P M') := measurable_llr _ _
  have hρm : Measurable fun z : α × β ↦ ENNReal.ofReal (ρ z.1 z.2) := hρ.ennreal_ofReal
  have hW : gibbsValue μ ρ s r = ∫⁻ z, ENNReal.ofReal (-log (gibbsNorm ρ s r z.1)) ∂P := by
    have h3 : Measurable fun x ↦ ENNReal.ofReal (-log (gibbsNorm ρ s r x)) :=
      hZm.log.neg.ennreal_ofReal
    rw [gibbsValue, ← hP, Measure.fst, lintegral_map h3 measurable_fst]
  rw [hW, ← lintegral_const_mul _ hρm]
  set A := ∫⁻ z, ENNReal.ofReal (-llr P M z) ∂P with hA
  set A' := ∫⁻ z, ENNReal.ofReal (-llr P M' z) ∂P with hA'
  have key : ∫⁻ z, ENNReal.ofReal (llr P M z) ∂P +
      ∫⁻ z, ENNReal.ofReal s * ENNReal.ofReal (ρ z.1 z.2) ∂P + A' =
      ∫⁻ z, ENNReal.ofReal (llr P M' z) ∂P +
        ∫⁻ z, ENNReal.ofReal (-log (gibbsNorm ρ s r z.1)) ∂P + A := by
    have m1 : Measurable fun z ↦ ENNReal.ofReal (llr P M z) +
        ENNReal.ofReal s * ENNReal.ofReal (ρ z.1 z.2) := hm1.ennreal_ofReal.add (hρm.const_mul _)
    have m2 : Measurable fun z ↦ ENNReal.ofReal (llr P M' z) +
        ENNReal.ofReal (-log (gibbsNorm ρ s r z.1)) :=
      hm2.ennreal_ofReal.add (hZm.log.neg.ennreal_ofReal.comp measurable_fst)
    rw [hA, hA', ← lintegral_add_left hm1.ennreal_ofReal, ← lintegral_add_left m1,
      ← lintegral_add_left hm2.ennreal_ofReal, ← lintegral_add_left m2]
    refine lintegral_congr_ae (hll.mono fun z hz ↦ ?_)
    have h3 : 0 ≤ s * ρ z.1 z.2 := mul_nonneg hs.le (hρ₀ _ _)
    have h4 : 0 ≤ -log (gibbsNorm ρ s r z.1) := neg_nonneg.2 (log_nonpos (hZ _).le (hZ1 _))
    beta_reduce
    have h5 : ∀ a : ℝ, ENNReal.ofReal a = ENNReal.ofReal (max a 0) := fun a ↦ by
      rcases le_total a 0 with h | h
      · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
      · rw [max_eq_left h]
    rw [← ENNReal.ofReal_mul hs.le, h5 (llr P M z), h5 (llr P M' z), h5 (-llr P M z),
      h5 (-llr P M' z), ← ENNReal.ofReal_add (le_max_right _ _) h3,
      ← ENNReal.ofReal_add (by positivity) (le_max_right _ _),
      ← ENNReal.ofReal_add (le_max_right _ _) h4,
      ← ENNReal.ofReal_add (add_nonneg (le_max_right _ _) h4) (le_max_right _ _)]
    congr 1
    have h6 : ∀ a : ℝ, max a 0 = a + max (-a) 0 := fun a ↦ by
      rcases le_total a 0 with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
      · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring
    rw [h6 (llr P M z), h6 (llr P M' z)]
    linarith
  rw [← he1, ← he2] at key
  have h7 : A + A' ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hn1, hn2⟩
  refine (ENNReal.add_left_inj h7).1 ?_
  calc _ = _ := by ring
    _ = _ := key
    _ = _ := by ring

end Gibbs

end InformationTheory
