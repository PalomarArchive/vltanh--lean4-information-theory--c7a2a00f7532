module

public import InformationTheory.RateDistortion.CodingBlocks
public import InformationTheory.RateDistortion.CodingConverse
public import InformationTheory.RateDistortion.CodingSemicontinuity

/-! # A stationary source that is not ergodic: a mixture of two white noises

The rate of a source relative to a fidelity criterion depends on the source through averages, and a
code on each of its sample sequences. For a mixture `μ = (ν₁ + ν₂) / 2` of two sources, the two
differ.

* The rate of transmission of a system is, up to a bounded amount, the average of its rates for `ν₁`
  and `ν₂`: `I(ν₁ ⊗ κ) + I(ν₂ ⊗ κ) ≤ 2 I(μ ⊗ κ)`, since the density of `μ ⊗ κ` with respect to the
  product of `μ` and the output law is also that of `νᵢ ⊗ κ` with respect to the product of `νᵢ` and
  this law (`mutualInfoMeasure_add_le_two_mul_half`), and, for two systems `κ₁` and `κ₂`, the
  average of the laws `νᵢ ⊗ κᵢ` is the joint law of a system for `μ` whose information is at most
  the average of the informations plus `log 4` (`exists_kernel_half`).
* A code carries the same number of messages for `ν₁` and for `ν₂`.

For the white Gaussian noises of powers `1` and `4`, the mean square error, and `0 < v ≤ 1`, the
rate per sample is `(1/2) log (2 / v)`, the average of `(1/2) log (1 / v)` and `(1/2) log (4 / v)`,
while a code of rate `C` per sample has the mean square errors at least `e^{-2C}` and `4 e^{-2C}` on
the two noises, hence at least `(5/2) e^{-2C}` on the mixture. The coding theorem fails for the
capacities between `(1/2) log (2 / v)` and `(1/2) log (5 / (2v))`.

## Main statements

* `InformationTheory.mutualInfoMeasure_add_le_two_mul_half`, `InformationTheory.exists_kernel_half`
* `InformationTheory.mul_exp_le_of_rateAtFidelity_whiteNoise_le`: the least mean square error at a
  given rate.
* `InformationTheory.isStationarySequence_noiseMixture`,
  `InformationTheory.hasRatePerTime_noiseMixture`,
  `InformationTheory.exists_pos_lt_integral_sourceCode_noiseMixture`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal

namespace InformationTheory

section Half

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

private theorem isProbabilityMeasure_half (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • μ + (2⁻¹ : ℝ≥0∞) • ν) := by
  refine ⟨?_⟩
  simp [ENNReal.inv_two_add_inv_two]

private theorem lintegral_half (μ ν : Measure α) (F : α → ℝ≥0∞) :
    ∫⁻ x, F x ∂((2⁻¹ : ℝ≥0∞) • μ + (2⁻¹ : ℝ≥0∞) • ν) =
      2⁻¹ * ∫⁻ x, F x ∂μ + 2⁻¹ * ∫⁻ x, F x ∂ν := by
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul,
    smul_eq_mul]

private theorem integrable_half_iff {μ ν : Measure α} {F : α → ℝ} :
    Integrable F ((2⁻¹ : ℝ≥0∞) • μ + (2⁻¹ : ℝ≥0∞) • ν) ↔ Integrable F μ ∧ Integrable F ν := by
  rw [integrable_add_measure, integrable_smul_measure (by simp) (by simp),
    integrable_smul_measure (by simp) (by simp)]

private theorem integral_half {μ ν : Measure α} {F : α → ℝ} (h1 : Integrable F μ)
    (h2 : Integrable F ν) :
    ∫ x, F x ∂((2⁻¹ : ℝ≥0∞) • μ + (2⁻¹ : ℝ≥0∞) • ν) = (∫ x, F x ∂μ + ∫ x, F x ∂ν) / 2 := by
  rw [integral_add_measure (h1.smul_measure (by simp)) (h2.smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure]
  simp
  ring

private theorem half_compProd (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ : Kernel α β) [IsMarkovKernel κ] :
    ((2⁻¹ : ℝ≥0∞) • μ + (2⁻¹ : ℝ≥0∞) • ν) ⊗ₘ κ =
      (2⁻¹ : ℝ≥0∞) • (μ ⊗ₘ κ) + (2⁻¹ : ℝ≥0∞) • (ν ⊗ₘ κ) := by
  have := isProbabilityMeasure_half μ ν
  refine Measure.ext_of_lintegral _ fun F hF ↦ ?_
  rw [lintegral_half, Measure.lintegral_compProd hF, Measure.lintegral_compProd hF,
    Measure.lintegral_compProd hF, lintegral_half]

/-- If `μ ⊗ₘ κ` has the density `h` with respect to `μ × r`, and `ν` is absolutely continuous with
respect to `μ`, then `ν ⊗ₘ κ` has the density `h` with respect to `ν × r`. -/
private theorem compProd_eq_withDensity_of_ac {μ ν : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hν : ν ≪ μ) {κ : Kernel α β} [IsMarkovKernel κ] {r : Measure β}
    [IsProbabilityMeasure r] {h : α × β → ℝ≥0∞} (hh : Measurable h)
    (hμ : μ ⊗ₘ κ = (μ.prod r).withDensity h) : ν ⊗ₘ κ = (ν.prod r).withDensity h := by
  refine Measure.ext_of_lintegral _ fun F hF ↦ ?_
  set w := ν.rnDeriv μ with hw
  have hwm : Measurable w := Measure.measurable_rnDeriv _ _
  have e : ν = μ.withDensity w := (Measure.withDensity_rnDeriv_eq _ _ hν).symm
  have hwF : Measurable fun z : α × β ↦ w z.1 * F z := (hwm.comp measurable_fst).mul hF
  have h1 := congrArg (fun P ↦ ∫⁻ z, w z.1 * F z ∂P) hμ
  rw [Measure.lintegral_compProd hwF, lintegral_withDensity_eq_lintegral_mul _ hh hwF,
    lintegral_prod _ (hh.mul hwF).aemeasurable] at h1
  rw [Measure.lintegral_compProd hF, lintegral_withDensity_eq_lintegral_mul _ hh hF,
    lintegral_prod _ (hh.mul hF).aemeasurable, e,
    lintegral_withDensity_eq_lintegral_mul _ hwm hF.lintegral_kernel_prod_right',
    lintegral_withDensity_eq_lintegral_mul _ hwm (hh.mul hF).lintegral_prod_right']
  refine Eq.trans (lintegral_congr fun x ↦ ?_) (h1.trans (lintegral_congr fun x ↦ ?_))
  · simp only [Pi.mul_apply]
    exact (lintegral_const_mul _ (hF.comp measurable_prodMk_left)).symm
  · simp only [Pi.mul_apply]
    refine Eq.trans (lintegral_congr fun y ↦ ?_)
      (lintegral_const_mul (w x) ((hh.mul hF).comp measurable_prodMk_left))
    ring

/-- **The rate for a mixture is at least the average of the rates.** For the mixture
`(ν₁ + ν₂) / 2` of two sources and any system `κ`, the sum of the informations of `κ` for `ν₁` and
`ν₂` is at most twice its information for the mixture. -/
theorem mutualInfoMeasure_add_le_two_mul_half (ν₁ ν₂ : Measure α) [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] (κ : Kernel α β) [IsMarkovKernel κ] :
    mutualInfoMeasure (ν₁ ⊗ₘ κ) + mutualInfoMeasure (ν₂ ⊗ₘ κ) ≤
      2 * mutualInfoMeasure (((2⁻¹ : ℝ≥0∞) • ν₁ + (2⁻¹ : ℝ≥0∞) • ν₂) ⊗ₘ κ) := by
  have := isProbabilityMeasure_half ν₁ ν₂
  set μ := (2⁻¹ : ℝ≥0∞) • ν₁ + (2⁻¹ : ℝ≥0∞) • ν₂ with hμ
  set P := μ ⊗ₘ κ with hP
  have hfst : P.fst = μ := Measure.fst_compProd _ _
  by_cases hac : P ≪ μ.prod P.snd
  swap
  · have : mutualInfoMeasure P = ⊤ := by
      rw [mutualInfoMeasure, hfst]; exact klDiv_of_not_ac hac
    rw [this]; simp
  let h := P.rnDeriv (μ.prod P.snd)
  have hh : Measurable h := Measure.measurable_rnDeriv _ _
  have hd : P = (μ.prod P.snd).withDensity h := (Measure.withDensity_rnDeriv_eq _ _ hac).symm
  -- the divergence of `ν ⊗ κ`, for `ν` one of the two sources
  have key : ∀ ν : Measure α, IsProbabilityMeasure ν → ν ≪ μ → mutualInfoMeasure (ν ⊗ₘ κ) ≤
      ∫⁻ z, ENNReal.ofReal (klFun (h z).toReal) ∂(ν.prod P.snd) := by
    intro ν _ hν
    have h1 := compProd_eq_withDensity_of_ac hν hh hd
    have h2 : ν ⊗ₘ κ ≪ ν.prod P.snd := h1 ▸ withDensity_absolutelyContinuous _ _
    have h3 := mutualInfoMeasure_le_klDiv_prod (ν ⊗ₘ κ) P.snd
    rw [Measure.fst_compProd, klDiv_eq_lintegral_klFun_of_ac h2] at h3
    refine h3.trans (le_of_eq (lintegral_congr_ae ?_))
    have h4 : (ν ⊗ₘ κ).rnDeriv (ν.prod P.snd) =ᵐ[ν.prod P.snd] h := by
      conv_lhs => rw [h1]
      exact Measure.rnDeriv_withDensity _ hh
    filter_upwards [h4] with z hz
    rw [hz]
  have hac₁ : ν₁ ≪ μ := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    simp only [hμ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_eq_zero, mul_eq_zero, ENNReal.inv_eq_zero, ENNReal.ofNat_ne_top, false_or] at hs
    exact hs.1
  have hac₂ : ν₂ ≪ μ := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    simp only [hμ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_eq_zero, mul_eq_zero, ENNReal.inv_eq_zero, ENNReal.ofNat_ne_top, false_or] at hs
    exact hs.2
  have hF : Measurable fun z ↦ ENNReal.ofReal (klFun (h z).toReal) :=
    (measurable_klFun.comp hh.ennreal_toReal).ennreal_ofReal
  have h5 : mutualInfoMeasure P = ∫⁻ z, ENNReal.ofReal (klFun (h z).toReal) ∂(μ.prod P.snd) := by
    rw [mutualInfoMeasure, hfst, klDiv_eq_lintegral_klFun_of_ac hac]
  have h6 : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel (by simp) (by simp)
  rw [h5, lintegral_prod _ hF.aemeasurable, hμ, lintegral_half, mul_add, ← mul_assoc, ← mul_assoc,
    h6, one_mul, one_mul, ← lintegral_prod _ hF.aemeasurable, ← lintegral_prod _ hF.aemeasurable]
  exact add_le_add (key ν₁ inferInstance hac₁) (key ν₂ inferInstance hac₂)

/-- **The rate for a mixture is at most the average of the rates, up to a constant.** For two
sources `ν₁`, `ν₂` and a system for each, there is a system for the mixture `(ν₁ + ν₂) / 2` whose
joint law is the average of the two joint laws; its information is at most the average of the two
informations plus `log 4`. -/
theorem exists_kernel_half [StandardBorelSpace β] [Nonempty β] (ν₁ ν₂ : Measure α)
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] (κ₁ κ₂ : Kernel α β) [IsMarkovKernel κ₁]
    [IsMarkovKernel κ₂] {S₁ S₂ : ℝ} (hS₁ : 0 ≤ S₁) (hS₂ : 0 ≤ S₂)
    (h₁ : mutualInfoMeasure (ν₁ ⊗ₘ κ₁) ≤ ENNReal.ofReal S₁)
    (h₂ : mutualInfoMeasure (ν₂ ⊗ₘ κ₂) ≤ ENNReal.ofReal S₂) :
    ∃ κ : Kernel α β, IsMarkovKernel κ ∧
      ((2⁻¹ : ℝ≥0∞) • ν₁ + (2⁻¹ : ℝ≥0∞) • ν₂) ⊗ₘ κ =
        (2⁻¹ : ℝ≥0∞) • (ν₁ ⊗ₘ κ₁) + (2⁻¹ : ℝ≥0∞) • (ν₂ ⊗ₘ κ₂) ∧
      mutualInfoMeasure (((2⁻¹ : ℝ≥0∞) • ν₁ + (2⁻¹ : ℝ≥0∞) • ν₂) ⊗ₘ κ) ≤
        ENNReal.ofReal ((S₁ + S₂) / 2 + log 4) := by
  set P₁ := ν₁ ⊗ₘ κ₁ with hP₁
  set P₂ := ν₂ ⊗ₘ κ₂ with hP₂
  have := isProbabilityMeasure_half P₁ P₂
  set P := (2⁻¹ : ℝ≥0∞) • P₁ + (2⁻¹ : ℝ≥0∞) • P₂ with hP
  have hfst : P.fst = (2⁻¹ : ℝ≥0∞) • P₁.fst + (2⁻¹ : ℝ≥0∞) • P₂.fst := by
    simp only [Measure.fst, hP]
    rw [Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_smul] <;>
      exact measurable_fst.aemeasurable
  have hsnd : P.snd = (2⁻¹ : ℝ≥0∞) • P₁.snd + (2⁻¹ : ℝ≥0∞) • P₂.snd := by
    simp only [Measure.snd, hP]
    rw [Measure.map_add _ _ measurable_snd, Measure.map_smul, Measure.map_smul] <;>
      exact measurable_snd.aemeasurable
  have hf₁ : P₁.fst = ν₁ := Measure.fst_compProd _ _
  have hf₂ : P₂.fst = ν₂ := Measure.fst_compProd _ _
  have hdis : ((2⁻¹ : ℝ≥0∞) • ν₁ + (2⁻¹ : ℝ≥0∞) • ν₂) ⊗ₘ P.condKernel = P := by
    rw [← hf₁, ← hf₂, ← hfst]
    exact P.disintegrate _
  refine ⟨P.condKernel, inferInstance, hdis, ?_⟩
  rw [hdis]
  refine mutualInfoMeasure_le_of_forall_bounded fun F C hF hFC ↦ ?_
  have hFi : ∀ (Q : Measure (α × β)) [IsProbabilityMeasure Q], Integrable F Q := fun Q _ ↦
    Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ hFC)
  have hexp : ∀ (Q : Measure (α × β)) [IsProbabilityMeasure Q],
      Integrable (fun z ↦ exp (F z)) Q := fun Q _ ↦
    Integrable.of_bound (measurable_exp.comp hF).aestronglyMeasurable (exp C)
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (exp_pos _).le]
        exact exp_le_exp.2 ((le_abs_self _).trans (hFC z)))
  -- the product of the marginals of the average is at least a quarter of each product
  have hprod : P.fst.prod P.snd =
      (2⁻¹ : ℝ≥0∞) • ((2⁻¹ : ℝ≥0∞) • P₁.fst.prod P₁.snd + (2⁻¹ : ℝ≥0∞) • P₁.fst.prod P₂.snd) +
      (2⁻¹ : ℝ≥0∞) •
        ((2⁻¹ : ℝ≥0∞) • P₂.fst.prod P₁.snd + (2⁻¹ : ℝ≥0∞) • P₂.fst.prod P₂.snd) := by
    refine Measure.ext_of_lintegral _ fun G hG ↦ ?_
    have hG' : ∀ (r : Measure β) [IsProbabilityMeasure r],
        Measurable fun x ↦ 2⁻¹ * ∫⁻ y, G (x, y) ∂r := fun r _ ↦
      hG.lintegral_prod_right'.const_mul _
    rw [lintegral_prod _ hG.aemeasurable, hfst, hsnd]
    simp only [lintegral_half]
    rw [lintegral_add_left (hG' _), lintegral_add_left (hG' _),
      lintegral_const_mul _ hG.lintegral_prod_right',
      lintegral_const_mul _ hG.lintegral_prod_right',
      lintegral_const_mul _ hG.lintegral_prod_right',
      lintegral_const_mul _ hG.lintegral_prod_right',
      lintegral_prod _ hG.aemeasurable, lintegral_prod _ hG.aemeasurable,
      lintegral_prod _ hG.aemeasurable, lintegral_prod _ hG.aemeasurable]
  have hq : (∫ z, exp (F z) ∂(P₁.fst.prod P₁.snd)) / 4 +
      (∫ z, exp (F z) ∂(P₂.fst.prod P₂.snd)) / 4 ≤ ∫ z, exp (F z) ∂(P.fst.prod P.snd) := by
    rw [hprod, integral_half (integrable_half_iff.2 ⟨hexp _, hexp _⟩)
      (integrable_half_iff.2 ⟨hexp _, hexp _⟩), integral_half (hexp _) (hexp _),
      integral_half (hexp _) (hexp _)]
    have h1 : 0 ≤ ∫ z, exp (F z) ∂(P₁.fst.prod P₂.snd) := integral_nonneg fun _ ↦ (exp_pos _).le
    have h2 : 0 ≤ ∫ z, exp (F z) ∂(P₂.fst.prod P₁.snd) := integral_nonneg fun _ ↦ (exp_pos _).le
    linarith
  -- the variational inequality for each of the two laws, with `F - log 4`
  have key : ∀ (Q : Measure (α × β)) [IsProbabilityMeasure Q] {S : ℝ}, 0 ≤ S →
      mutualInfoMeasure Q ≤ ENNReal.ofReal S →
      ∫ z, F z ∂Q + 1 - (∫ z, exp (F z) ∂(Q.fst.prod Q.snd)) / 4 ≤ S + log 4 := by
    intro Q _ S hS₀ hS
    have h1 : (fun z ↦ exp (F z - log 4)) = fun z ↦ exp (F z) / 4 := by
      funext z; rw [exp_sub, exp_log (by norm_num)]
    have h2 := integral_add_one_sub_integral_exp_le hS₀ hS
      (F := fun z ↦ F z - log 4) ((hFi Q).sub (integrable_const _)) (by
        rw [h1]; exact (hexp _).div_const _)
    rw [h1, integral_div, integral_sub (hFi Q) (integrable_const _)] at h2
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h2
    linarith
  have k₁ := key P₁ hS₁ h₁
  have k₂ := key P₂ hS₂ h₂
  have h3 : ∫ z, F z ∂P = (∫ z, F z ∂P₁ + ∫ z, F z ∂P₂) / 2 := integral_half (hFi _) (hFi _)
  have h4 : 0 ≤ ∫ z, exp (F z) ∂(P₁.fst.prod P₁.snd) := integral_nonneg fun _ ↦ (exp_pos _).le
  have h5 : 0 ≤ ∫ z, exp (F z) ∂(P₂.fst.prod P₂.snd) := integral_nonneg fun _ ↦ (exp_pos _).le
  rw [h3]
  linarith

end Half

section WhiteNoise

variable {n : ℕ}

private theorem measurable_meanSqError :
    Measurable (Function.uncurry (meanSqError (n := n))) :=
  measurable_uncurry_blockDistortion (d := fun a b ↦ (a - b) ^ 2)
    (by unfold Function.uncurry; fun_prop) n

private theorem meanSqError_nonneg (x y : Fin n → ℝ) : 0 ≤ meanSqError x y :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- The rate for the mean square error `t²` is at most the rate for the mean square error `0`:
the constant `t` is added to every recovered sample. -/
private theorem rateAtFidelity_sq_le (hn : 0 < n) (μ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] (t : ℝ) :
    rateAtFidelity μ meanSqError (t ^ 2) ≤ rateAtFidelity μ meanSqError 0 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  refine le_iInf fun κ ↦ le_iInf fun hκ ↦ le_iInf fun hi ↦ le_iInf fun hv ↦ ?_
  let s : (Fin n → ℝ) → Fin n → ℝ := fun y i ↦ y i + t
  have hs : Measurable s := Measurable.of_eval fun i ↦
    (measurable_pi_apply (X := fun _ : Fin n ↦ ℝ) i).add_const t
  have hm : Measurable (Prod.map (id : (Fin n → ℝ) → Fin n → ℝ) s) := measurable_id.prodMap hs
  have e : μ ⊗ₘ κ.map s = (μ ⊗ₘ κ).map (Prod.map id s) := Measure.compProd_map hs
  have hκ' : IsMarkovKernel (κ.map s) := Kernel.IsMarkovKernel.map κ hs
  -- the recovered message is equal to the message
  have h0 : ∀ᵐ z ∂(μ ⊗ₘ κ), meanSqError z.1 (s z.2) = t ^ 2 := by
    have h1 := (integral_eq_zero_iff_of_nonneg (fun z ↦ meanSqError_nonneg _ _) hi).1 hv
    filter_upwards [h1] with z hz
    have h2 : ∑ i, (z.1 i - z.2 i) ^ 2 = 0 := by
      have h3 : (∑ i, (z.1 i - z.2 i) ^ 2) / (n : ℝ) = 0 := hz
      rcases div_eq_zero_iff.1 h3 with h4 | h4
      · exact h4
      · exact absurd h4 hn'
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at h2
    have h3 : ∀ i, (z.1 i - s z.2 i) ^ 2 = t ^ 2 := fun i ↦ by
      have h4 := pow_eq_zero_iff two_ne_zero |>.1 (h2 i (Finset.mem_univ i))
      have h5 : z.1 i - s z.2 i = -t := by simp only [s]; linarith
      rw [h5, neg_sq]
    rw [meanSqError, Finset.sum_congr rfl fun i _ ↦ h3 i]
    simp [hn']
  have hmm : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ meanSqError z.1 z.2 :=
    measurable_meanSqError
  refine iInf_le_of_le (κ.map s) (iInf_le_of_le hκ' (iInf_le_of_le ?_ (iInf_le_of_le ?_ ?_)))
  · rw [e, integrable_map_measure hmm.aestronglyMeasurable hm.aemeasurable]
    exact (integrable_const (t ^ 2)).congr (h0.mono fun z hz ↦ hz.symm)
  · rw [e, integral_map hm.aemeasurable hmm.aestronglyMeasurable]
    refine (integral_congr_ae h0).trans ?_
    simp
  · rw [e]
    exact mutualInfoMeasure_map_prodMap_le _ measurable_id hs

/-- **The least mean square error at a given rate.** For white Gaussian noise of power `Q` on
`n ≥ 1` samples, a mean square error `w` of rate at most `S` is at least `Q e^{-2S/n}`. -/
theorem mul_exp_le_of_rateAtFidelity_whiteNoise_le (hn : 0 < n) {Q : ℝ} (hQ : 0 < Q) {w S : ℝ}
    (hw : 0 ≤ w) (hS : 0 ≤ S)
    (h : rateAtFidelity (whiteNoise n Q) meanSqError w ≤ ENNReal.ofReal S) :
    Q * exp (-(2 * S / n)) ≤ w := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hpos : ∀ {w : ℝ}, 0 < w → rateAtFidelity (whiteNoise n Q) meanSqError w ≤
      ENNReal.ofReal S → Q * exp (-(2 * S / n)) ≤ w := by
    intro w hw h
    rw [rateAtFidelity_whiteNoise_meanSqError hn hQ hw, ENNReal.ofReal_le_ofReal_iff hS] at h
    have h1 : log (Q / w) ≤ 2 * S / n := by
      rw [le_div_iff₀ hn']; linarith
    have h2 := (log_le_iff_le_exp (by positivity)).1 h1
    rw [div_le_iff₀ hw] at h2
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    linarith
  rcases hw.eq_or_lt with rfl | hw
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h1 := hpos hε (by
      have h2 := rateAtFidelity_sq_le hn (whiteNoise n Q) (√ε)
      rw [sq_sqrt hε.le] at h2
      exact h2.trans h)
    linarith
  · exact hpos hw h

/-- The law of `n` samples of the mixture in equal parts of the white Gaussian noises of powers `1`
and `4`. -/
noncomputable def noiseMixture (n : ℕ) : Measure (Fin n → ℝ) :=
  (2⁻¹ : ℝ≥0∞) • whiteNoise n 1 + (2⁻¹ : ℝ≥0∞) • whiteNoise n 4

instance (n : ℕ) : IsProbabilityMeasure (noiseMixture n) := by
  unfold noiseMixture
  exact isProbabilityMeasure_half _ _

/-- The rate of the mixture for the mean square error `v ≤ 1` is the average
`(n/2) log (2 / v)` of the rates of the two noises, up to a bounded amount. -/
theorem rateAtFidelity_noiseMixture_mem_Icc (hn : 0 < n) {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) :
    rateAtFidelity (noiseMixture n) meanSqError v ∈
      Set.Icc (ENNReal.ofReal (n / 2 * log (2 / v)))
        (ENNReal.ofReal (n / 2 * log (2 / v) + (1 + log 4))) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  constructor
  · refine le_iInf fun κ ↦ le_iInf fun hκ ↦ le_iInf fun hi ↦ le_iInf fun hv' ↦ ?_
    by_cases hfin : mutualInfoMeasure (noiseMixture n ⊗ₘ κ) = ⊤
    · rw [hfin]; exact le_top
    have hsum := mutualInfoMeasure_add_le_two_mul_half (whiteNoise n 1) (whiteNoise n 4) κ
    change _ ≤ 2 * mutualInfoMeasure (noiseMixture n ⊗ₘ κ) at hsum
    have hfin2 : 2 * mutualInfoMeasure (noiseMixture n ⊗ₘ κ) ≠ ⊤ :=
      ENNReal.mul_ne_top (by simp) hfin
    have hf₁ := ne_top_of_le_ne_top hfin2 (le_self_add.trans hsum)
    have hf₂ := ne_top_of_le_ne_top hfin2 (le_add_self.trans hsum)
    rw [noiseMixture, half_compProd] at hi hv'
    obtain ⟨hi₁, hi₂⟩ := integrable_half_iff.1 hi
    rw [integral_half hi₁ hi₂] at hv'
    set S₁ := (mutualInfoMeasure (whiteNoise n 1 ⊗ₘ κ)).toReal with hS₁
    set S₂ := (mutualInfoMeasure (whiteNoise n 4 ⊗ₘ κ)).toReal with hS₂
    have h₁ := mul_exp_le_of_rateAtFidelity_whiteNoise_le hn one_pos (S := S₁)
      (integral_nonneg fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ meanSqError_nonneg z.1 z.2)
      ENNReal.toReal_nonneg (by
        rw [ENNReal.ofReal_toReal hf₁]
        exact iInf_le_of_le κ (iInf_le_of_le hκ (iInf_le_of_le hi₁ (iInf_le_of_le rfl le_rfl))))
    have h₂ := mul_exp_le_of_rateAtFidelity_whiteNoise_le hn four_pos (S := S₂)
      (integral_nonneg fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ meanSqError_nonneg z.1 z.2)
      ENNReal.toReal_nonneg (by
        rw [ENNReal.ofReal_toReal hf₂]
        exact iInf_le_of_le κ (iInf_le_of_le hκ (iInf_le_of_le hi₂ (iInf_le_of_le rfl le_rfl))))
    -- the arithmetic mean of the two errors is at least their geometric mean
    have h3 : 2 * exp (-((S₁ + S₂) / n)) ≤ v := by
      have h4 : exp (-(2 * S₁ / n)) = exp (-(S₁ / n)) ^ 2 := by
        rw [← exp_natCast_mul]; congr 1; push_cast; ring
      have h5 : exp (-(2 * S₂ / n)) = exp (-(S₂ / n)) ^ 2 := by
        rw [← exp_natCast_mul]; congr 1; push_cast; ring
      have h6 : exp (-((S₁ + S₂) / n)) = exp (-(S₁ / n)) * exp (-(S₂ / n)) := by
        rw [← exp_add]; congr 1; ring
      rw [h4] at h₁
      rw [h5] at h₂
      rw [h6]
      nlinarith [sq_nonneg (exp (-(S₁ / n)) - 2 * exp (-(S₂ / n)))]
    have h4 : n / 2 * log (2 / v) ≤ (S₁ + S₂) / 2 := by
      have h5 : 2 / v ≤ exp ((S₁ + S₂) / n) := by
        rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)] at h3
        rw [div_le_iff₀ hv]
        linarith
      have h6 := (log_le_iff_le_exp (by positivity)).2 h5
      rw [le_div_iff₀ hn'] at h6
      linarith
    have h5 : S₁ + S₂ ≤ 2 * (mutualInfoMeasure (noiseMixture n ⊗ₘ κ)).toReal := by
      have h6 := ENNReal.toReal_mono hfin2 hsum
      rwa [ENNReal.toReal_add hf₁ hf₂, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h6
    exact ENNReal.ofReal_le_of_le_toReal (by linarith)
  · -- a system near the least rate for each of the two noises
    have hsys : ∀ Q : ℝ, 1 ≤ Q → ∃ κ : Kernel (Fin n → ℝ) (Fin n → ℝ), IsMarkovKernel κ ∧
        Integrable (fun z ↦ meanSqError z.1 z.2) (whiteNoise n Q ⊗ₘ κ) ∧
        ∫ z, meanSqError z.1 z.2 ∂(whiteNoise n Q ⊗ₘ κ) = v ∧
        mutualInfoMeasure (whiteNoise n Q ⊗ₘ κ) ≤ ENNReal.ofReal (n / 2 * log (Q / v) + 1) := by
      intro Q hQ
      have h0 : 0 ≤ log (Q / v) := log_nonneg ((one_le_div hv).2 (hv1.trans hQ))
      have h1 : rateAtFidelity (whiteNoise n Q) meanSqError v <
          ENNReal.ofReal (n / 2 * log (Q / v) + 1) := by
        rw [rateAtFidelity_whiteNoise_meanSqError hn (by linarith) hv]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
      simp only [rateAtFidelity, iInf_lt_iff] at h1
      obtain ⟨κ, h2, h3, h4, h5⟩ := h1
      exact ⟨κ, h2, h3, h4, h5.le⟩
    obtain ⟨κ₁, hκ₁, hi₁, hv₁, h₁⟩ := hsys 1 le_rfl
    obtain ⟨κ₂, hκ₂, hi₂, hv₂, h₂⟩ := hsys 4 (by norm_num)
    have hl₁ : 0 ≤ log (1 / v) := log_nonneg ((one_le_div hv).2 hv1)
    have hl₂ : 0 ≤ log (4 / v) := log_nonneg ((one_le_div hv).2 (by linarith))
    obtain ⟨κ, hκ, hlaw, hI⟩ := exists_kernel_half (whiteNoise n 1) (whiteNoise n 4) κ₁ κ₂
      (by positivity) (by positivity) h₁ h₂
    have hS : (n / 2 * log (1 / v) + 1 + (n / 2 * log (4 / v) + 1)) / 2 + log 4 =
        n / 2 * log (2 / v) + (1 + log 4) := by
      have h4 : log 4 = 2 * log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
      rw [log_div one_ne_zero hv.ne', log_div four_ne_zero hv.ne', log_div two_ne_zero hv.ne',
        log_one, h4]
      ring
    rw [hS] at hI
    refine iInf_le_of_le κ (iInf_le_of_le hκ (iInf_le_of_le ?_ (iInf_le_of_le ?_ hI)))
    · rw [noiseMixture, hlaw]
      exact integrable_half_iff.2 ⟨hi₁, hi₂⟩
    · rw [noiseMixture, hlaw, integral_half hi₁ hi₂, hv₁, hv₂]
      ring

/-- The rate per unit of time of the mixture of the two noises, one sample per unit of time, for a
mean square error `v ≤ 1` is `(1/2) log (2 / v)`. -/
theorem hasRatePerTime_noiseMixture {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) :
    HasRatePerTime noiseMixture (fun _ ↦ meanSqError) (1 / 2) v (1 / 2 * log (2 / v)) := by
  have hl : 0 ≤ log (2 / v) := log_nonneg ((one_le_div hv).2 (by linarith))
  refine ⟨by positivity, ?_⟩
  have h1 : Tendsto (fun T : ℝ ↦ (⌊2 * (1 / 2) * T⌋₊ : ℝ) / T) atTop (𝓝 1) := by
    have := tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := 2 * (1 / 2)) (by norm_num)
    simpa using this
  have h2 : Tendsto (fun T : ℝ ↦ (⌊2 * (1 / 2) * T⌋₊ : ℝ) / T * (1 / 2 * log (2 / v))) atTop
      (𝓝 (1 / 2 * log (2 / v))) := by
    simpa using h1.mul_const (1 / 2 * log (2 / v))
  have h3 : Tendsto (fun T : ℝ ↦ (⌊2 * (1 / 2) * T⌋₊ : ℝ) / T * (1 / 2 * log (2 / v)) +
      (1 + log 4) / T) atTop (𝓝 (1 / 2 * log (2 / v))) := by
    simpa using h2.add (tendsto_const_nhds.div_atTop tendsto_id)
  have hT : ∀ᶠ T : ℝ in atTop, 0 < T ∧ 0 < ⌊2 * (1 / 2) * T⌋₊ := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    exact ⟨by linarith, Nat.floor_pos.2 (by linarith)⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (ENNReal.tendsto_ofReal h2)
    (ENNReal.tendsto_ofReal h3) ?_ ?_
  · filter_upwards [hT] with T hT
    have h4 := (rateAtFidelity_noiseMixture_mem_Icc hT.2 hv hv1).1
    refine le_trans (le_of_eq ?_) (ENNReal.div_le_div_right h4 _)
    rw [← ENNReal.ofReal_div_of_pos hT.1]
    congr 1
    ring
  · filter_upwards [hT] with T hT
    have h4 := (rateAtFidelity_noiseMixture_mem_Icc hT.2 hv hv1).2
    refine (ENNReal.div_le_div_right h4 _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_div_of_pos hT.1]
    congr 1
    ring

/-- **The codes for the mixture of the two noises.** For a mean square error `v > 0` and
`C < (1/2) log (5 / (2v))`, there is `δ > 0` such that, for all large `T`, every code of the samples
of the time `T`, one per unit of time, into at most `exp (CT)` messages has a mean square error
above `v + δ`: at the rate `C` the mean square error is at least `e^{-2C}` for the first noise and
`4 e^{-2C}` for the second. -/
theorem exists_pos_lt_integral_sourceCode_noiseMixture {v C : ℝ} (hv : 0 < v)
    (hC : C < 1 / 2 * log (5 / (2 * v))) :
    ∃ δ > 0, ∀ᶠ T : ℝ in atTop, ∀ (M : ℕ) (f : (Fin ⌊2 * (1 / 2) * T⌋₊ → ℝ) → Fin M)
      (g : Fin M → Fin ⌊2 * (1 / 2) * T⌋₊ → ℝ), (M : ℝ) ≤ exp (C * T) → Measurable f →
      Integrable (fun x ↦ meanSqError x (g (f x))) (noiseMixture ⌊2 * (1 / 2) * T⌋₊) →
      v + δ < ∫ x, meanSqError x (g (f x)) ∂(noiseMixture ⌊2 * (1 / 2) * T⌋₊) := by
  have hlim : v < 5 / 2 * exp (-(2 * C)) := by
    have h1 : 2 * C < log (5 / (2 * v)) := by linarith
    have h2 := (lt_log_iff_exp_lt (by positivity)).1 h1
    rw [lt_div_iff₀ (by positivity)] at h2
    rw [exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (exp_pos _)]
    linarith
  obtain ⟨δ, hδ, hδv⟩ : ∃ δ > 0, v + δ < 5 / 2 * exp (-(2 * C)) :=
    ⟨(5 / 2 * exp (-(2 * C)) - v) / 2, by linarith, by linarith⟩
  refine ⟨δ, hδ, ?_⟩
  have h1 : Tendsto (fun T : ℝ ↦ (⌊2 * (1 / 2) * T⌋₊ : ℝ) / T) atTop (𝓝 1) := by
    have := tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := 2 * (1 / 2)) (by norm_num)
    simpa using this
  have h2 : Tendsto (fun T : ℝ ↦ 5 / 2 * exp (-(2 * C * (T / (⌊2 * (1 / 2) * T⌋₊ : ℝ))))) atTop
      (𝓝 (5 / 2 * exp (-(2 * C)))) := by
    have h3 := h1.inv₀ one_ne_zero
    simp only [inv_div, inv_one] at h3
    have h4 := ((h3.const_mul (2 * C)).neg.rexp).const_mul (5 / 2)
    simpa using h4
  filter_upwards [h2.eventually (lt_mem_nhds hδv), eventually_ge_atTop 1] with T hT hT1
  set n := ⌊2 * (1 / 2) * T⌋₊ with hn
  intro M f g hM hf hi
  have hn0 : 0 < n := Nat.floor_pos.2 (by linarith)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hM0 : 0 < M := (f fun _ ↦ 0).pos
  have hlogM : log M ≤ C * T := (log_le_iff_le_exp (Nat.cast_pos.2 hM0)).2 hM
  obtain ⟨hi₁, hi₂⟩ := integrable_half_iff.1 hi
  have hcode : ∀ Q : ℝ, 0 < Q → Integrable (fun x ↦ meanSqError x (g (f x))) (whiteNoise n Q) →
      Q * exp (-(2 * C * (T / n))) ≤ ∫ x, meanSqError x (g (f x)) ∂(whiteNoise n Q) := by
    intro Q hQ hi
    refine le_trans ?_ (mul_exp_le_of_rateAtFidelity_whiteNoise_le hn0 hQ
      (integral_nonneg fun x ↦ meanSqError_nonneg _ _) (log_natCast_nonneg M)
      (rateAtFidelity_integral_sourceCode_le _ measurable_meanSqError hf g hi))
    gcongr
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hn']
    linarith
  rw [noiseMixture, integral_half hi₁ hi₂]
  linarith [hcode 1 one_pos hi₁, hcode 4 four_pos hi₂]

/-- The law of a sequence of samples that is, with probability `1/2` each, a white Gaussian noise of
power `1` or a white Gaussian noise of power `4`. -/
noncomputable def noiseMixtureSequence : Measure (ℤ → ℝ) :=
  (2⁻¹ : ℝ≥0∞) • Measure.infinitePi (fun _ : ℤ ↦ gaussianReal 0 1) +
    (2⁻¹ : ℝ≥0∞) • Measure.infinitePi (fun _ : ℤ ↦ gaussianReal 0 4)

instance : IsProbabilityMeasure noiseMixtureSequence := by
  unfold noiseMixtureSequence
  exact isProbabilityMeasure_half _ _

/-- The mixture of two white noises is stationary. -/
theorem isStationarySequence_noiseMixture :
    IsStationarySequence (fun (k : ℤ) (x : ℤ → ℝ) ↦ x k) noiseMixtureSequence := by
  have e : ∀ μ : Measure (ℤ → ℝ), sampleLaw (fun (k : ℤ) (x : ℤ → ℝ) ↦ x k) μ = μ := fun μ ↦
    Measure.map_id
  have h : ∀ ν : Measure ℝ, IsProbabilityMeasure ν →
      (Measure.infinitePi fun _ : ℤ ↦ ν).map sampleShift = Measure.infinitePi fun _ : ℤ ↦ ν :=
    fun ν _ ↦ by
      have := (isErgodicSequence_infinitePi ν).toMeasurePreserving.map_eq
      rwa [e] at this
  rw [IsStationarySequence, e]
  refine ⟨measurable_sampleShift, ?_⟩
  rw [noiseMixtureSequence, Measure.map_add _ _ measurable_sampleShift, Measure.map_smul,
    Measure.map_smul, h _ inferInstance, h _ inferInstance] <;>
    exact measurable_sampleShift.aemeasurable

/-- The blocks of the mixture of two white noises are mixtures of the blocks. -/
theorem map_sampleBlock_noiseMixtureSequence (n : ℕ) :
    noiseMixtureSequence.map (sampleBlock (fun (k : ℤ) (x : ℤ → ℝ) ↦ x k) n) = noiseMixture n := by
  have hm : Measurable (sampleBlock (fun (k : ℤ) (x : ℤ → ℝ) ↦ x k) n) :=
    measurable_sampleBlock (fun k ↦ measurable_pi_apply k) n
  rw [noiseMixtureSequence, Measure.map_add _ _ hm, Measure.map_smul, Measure.map_smul,
    map_sampleBlock_infinitePi, map_sampleBlock_infinitePi, noiseMixture, whiteNoise, whiteNoise,
    Real.toNNReal_one, Real.toNNReal_ofNat] <;> exact hm.aemeasurable

end WhiteNoise

end InformationTheory
