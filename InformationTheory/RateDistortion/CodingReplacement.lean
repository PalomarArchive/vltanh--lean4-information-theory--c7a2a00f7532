module

public import InformationTheory.RateDistortion.Divergence
public import Mathlib.Probability.Kernel.WithDensity

/-! # Replacing the recovered message by a fixed one

For a system of transmission `κ` and a fixed message `y₀`, the kernel `replaceKernel κ w y₀`
recovers `y₀` with the probability `w x`, which may depend on the message `x`, and otherwise what
`κ` recovers. Let `θ ∈ (0, 1)`. If `log (w / θ) ≤ g` and `log ((1 - w) / (1 - θ)) ≤ g` everywhere,
the mutual information increases by at most `∫ g dμ` (`mutualInfoMeasure_replaceKernel_le`).

Proof: let `u` be the indicator of the replacement. The law of `(x, y, u)` is compared with the one
in which `y` has its own law `q`, `u` is true with the probability `θ`, and the three are
independent. By the chain rule the divergence is the mutual information of `(x, y)` plus the average
divergence of the law of `u` given `x` from the law `(θ, 1 - θ)`, at most `∫ g dμ`. The recovered
message is a function of `(y, u)`; data processing, and the fact that the output law minimizes the
divergence from the products `μ × r`, give the bound.

Two cases are used. With `w` the indicator of a set of small probability, the messages of this set
are recovered as `y₀`, at a small cost in the rate. With `w` equal to `θ` on a set `B` and to `0`
elsewhere, the cost is at most `log (1 / (1 - θ))`.

## Main definitions

* `InformationTheory.replaceKernel`

## Main statements

* `InformationTheory.klDiv_withDensity_ofReal_le`
* `InformationTheory.mutualInfoMeasure_replaceKernel_le`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real

open scoped ENNReal

namespace InformationTheory

/-- If `P` has the bounded density `h` with respect to the probability measure `R` and
`log h ≤ g`, the divergence of `P` from `R` is at most `∫ g dP`. -/
theorem klDiv_withDensity_ofReal_le {γ : Type*} [MeasurableSpace γ] {P R : Measure γ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure R] {h g : γ → ℝ} (hh : Measurable h)
    (hh₀ : ∀ z, 0 ≤ h z) {c : ℝ} (hc : ∀ z, h z ≤ c)
    (hP : P = R.withDensity fun z ↦ ENNReal.ofReal (h z)) (hg : Integrable g P)
    (hhg : ∀ z, log (h z) ≤ g z) :
    klDiv P R ≤ ENNReal.ofReal (∫ z, g z ∂P) := by
  have hac : P ≪ R := hP ▸ withDensity_absolutelyContinuous _ _
  have h1 : (fun z ↦ (P.rnDeriv R z).toReal) =ᵐ[R] h := by
    have h2 : P.rnDeriv R =ᵐ[R] fun z ↦ ENNReal.ofReal (h z) := by
      conv_lhs => rw [hP]
      exact Measure.rnDeriv_withDensity _ hh.ennreal_ofReal
    filter_upwards [h2] with z hz
    rw [hz, ENNReal.toReal_ofReal (hh₀ z)]
  have hint : Integrable (llr P R) P := by
    rw [← integrable_rnDeriv_mul_log_iff hac]
    have h3 : Integrable (fun z ↦ h z * log (h z)) R := by
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := c)).exists_bound_of_continuousOn
        continuous_mul_log.continuousOn
      exact Integrable.of_bound (hh.mul (measurable_log.comp hh)).aestronglyMeasurable C
        (ae_of_all _ fun z ↦ hC _ ⟨hh₀ z, hc z⟩)
    refine h3.congr ?_
    filter_upwards [h1] with z hz
    rw [hz]
  rw [klDiv_of_ac_of_integrable hac hint]
  simp only [probReal_univ, add_sub_cancel_right]
  refine ENNReal.ofReal_le_ofReal (integral_mono_ae hint hg ?_)
  filter_upwards [hac.ae_le h1] with z hz
  rw [llr, hz]
  exact hhg z

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The kernel that recovers the fixed message `y₀` with the probability `w x`, and otherwise what
`κ` recovers, when `x` is sent. -/
noncomputable def replaceKernel (κ : Kernel α β) {w : α → ℝ} (hw : Measurable w) (y₀ : β) :
    Kernel α β where
  toFun x := ENNReal.ofReal (w x) • Measure.dirac y₀ + ENNReal.ofReal (1 - w x) • κ x
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (hw.ennreal_ofReal.mul_const _).add
      ((measurable_const.sub hw).ennreal_ofReal.mul (Kernel.measurable_coe κ hs))

theorem replaceKernel_apply (κ : Kernel α β) {w : α → ℝ} (hw : Measurable w) (y₀ : β) (x : α) :
    replaceKernel κ hw y₀ x =
      ENNReal.ofReal (w x) • Measure.dirac y₀ + ENNReal.ofReal (1 - w x) • κ x :=
  rfl

theorem isMarkovKernel_replaceKernel (κ : Kernel α β) [IsMarkovKernel κ] {w : α → ℝ}
    (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) (hw₁ : ∀ x, w x ≤ 1) (y₀ : β) :
    IsMarkovKernel (replaceKernel κ hw y₀) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [replaceKernel_apply]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (hw₀ x) (by linarith [hw₁ x])]
  simp

theorem lintegral_replaceKernel (κ : Kernel α β) {w : α → ℝ} (hw : Measurable w) (y₀ : β) (x : α)
    {F : β → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂(replaceKernel κ hw y₀ x) =
      ENNReal.ofReal (w x) * F y₀ + ENNReal.ofReal (1 - w x) * ∫⁻ y, F y ∂(κ x) := by
  rw [replaceKernel_apply, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ hF, smul_eq_mul, smul_eq_mul]

/-- Replacing the recovered message by `y₀` with the probability `w x` increases the mutual
information by at most `∫ g dμ`, if `log (w / θ) ≤ g` and `log ((1 - w) / (1 - θ)) ≤ g`. -/
theorem mutualInfoMeasure_replaceKernel_le (μ : Measure α) [IsProbabilityMeasure μ]
    (κ : Kernel α β) [IsMarkovKernel κ] {w : α → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x)
    (hw₁ : ∀ x, w x ≤ 1) (y₀ : β) {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {g : α → ℝ}
    (hg : Integrable g μ) (h1 : ∀ x, log (w x / θ) ≤ g x)
    (h2 : ∀ x, log ((1 - w x) / (1 - θ)) ≤ g x) :
    mutualInfoMeasure (μ ⊗ₘ replaceKernel κ hw y₀) ≤
      mutualInfoMeasure (μ ⊗ₘ κ) + ENNReal.ofReal (∫ x, g x ∂μ) := by
  have hθ' : 0 < 1 - θ := by linarith
  have := isMarkovKernel_replaceKernel κ hw hw₀ hw₁ y₀
  -- the law of the indicator given `x`, and its reference law
  let U : Kernel α Bool := replaceKernel (Kernel.const α (Measure.dirac false)) hw true
  have hU : IsMarkovKernel U := isMarkovKernel_replaceKernel _ hw hw₀ hw₁ _
  let b : Measure Bool :=
    ENNReal.ofReal θ • Measure.dirac true + ENNReal.ofReal (1 - θ) • Measure.dirac false
  have hb : IsProbabilityMeasure b := by
    refine ⟨?_⟩
    simp only [b, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hθ₀.le hθ'.le]
    simp
  have hbl : ∀ F : Bool → ℝ≥0∞, ∫⁻ u, F u ∂b =
      ENNReal.ofReal θ * F true + ENNReal.ofReal (1 - θ) * F false := fun F ↦ by
    simp [b, lintegral_add_measure, lintegral_smul_measure]
  set P := μ ⊗ₘ κ with hP
  have hPf : P.fst = μ := Measure.fst_compProd _ _
  let ψ : (α × β) × Bool → α × β := fun z ↦ (z.1.1, if z.2 then y₀ else z.1.2)
  have hφ : Measurable fun z : β × Bool ↦ if z.2 then y₀ else z.1 :=
    Measurable.ite (measurable_snd (measurableSet_singleton true)) measurable_const measurable_fst
  have hψ : Measurable ψ := by
    refine (measurable_fst.comp measurable_fst).prodMk ?_
    exact hφ.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  let V : Kernel (α × β) Bool := U.comap Prod.fst measurable_fst
  -- the recovered message is a function of `(y, u)`
  have e1 : μ ⊗ₘ replaceKernel κ hw y₀ = (P ⊗ₘ V).map ψ := by
    refine Measure.ext_of_lintegral _ fun F hF ↦ ?_
    have hFψ : Measurable fun z ↦ F (ψ z) := hF.comp hψ
    rw [lintegral_map hF hψ, Measure.lintegral_compProd hFψ, Measure.lintegral_compProd hF, hP,
      Measure.lintegral_compProd (hFψ.lintegral_kernel_prod_right' (κ := V))]
    refine lintegral_congr fun x ↦ ?_
    have hFx : Measurable fun y ↦ F (x, y) := hF.comp measurable_prodMk_left
    rw [lintegral_replaceKernel κ hw y₀ x hFx]
    have e : ∀ y, ∫⁻ u, F (ψ ((x, y), u)) ∂(V (x, y)) =
        ENNReal.ofReal (w x) * F (x, y₀) + ENNReal.ofReal (1 - w x) * F (x, y) := fun y ↦ by
      change ∫⁻ u, F (ψ ((x, y), u)) ∂(U x) = _
      rw [lintegral_replaceKernel _ hw true x (measurable_of_finite _)]
      simp [ψ]
    simp only [e]
    rw [lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul _ hFx]
    simp
  have e2 : μ.prod ((P.snd.prod b).map fun z ↦ if z.2 then y₀ else z.1) =
      ((μ.prod P.snd) ⊗ₘ Kernel.const _ b).map ψ := by
    rw [Measure.compProd_const]
    refine Measure.ext_of_lintegral _ fun F hF ↦ ?_
    have hFψ : Measurable fun z ↦ F (ψ z) := hF.comp hψ
    rw [lintegral_map hF hψ, lintegral_prod _ hF.aemeasurable, lintegral_prod _ hFψ.aemeasurable,
      lintegral_prod _ (Measurable.lintegral_prod_right' hFψ).aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    have hFx : Measurable fun y ↦ F (x, y) := hF.comp measurable_prodMk_left
    have hFφ : Measurable fun z : β × Bool ↦ F (x, if z.2 then y₀ else z.1) := hFx.comp hφ
    rw [lintegral_map hFx hφ, lintegral_prod _ hFφ.aemeasurable]
  have hr : IsProbabilityMeasure ((P.snd.prod b).map fun z ↦ if z.2 then y₀ else z.1) :=
    (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).2 inferInstance
  -- the divergence of the law of the indicator
  let h : (α × β) × Bool → ℝ := fun z ↦ if z.2 then w z.1.1 / θ else (1 - w z.1.1) / (1 - θ)
  have hhm : Measurable h := Measurable.ite (measurable_snd (measurableSet_singleton true))
    ((hw.comp (measurable_fst.comp measurable_fst)).div_const _)
    ((measurable_const.sub (hw.comp (measurable_fst.comp measurable_fst))).div_const _)
  have hhd : P ⊗ₘ V = (P ⊗ₘ Kernel.const _ b).withDensity fun z ↦ ENNReal.ofReal (h z) := by
    refine Measure.ext_of_lintegral _ fun F hF ↦ ?_
    rw [lintegral_withDensity_eq_lintegral_mul _ hhm.ennreal_ofReal hF,
      Measure.lintegral_compProd hF, Measure.lintegral_compProd (hhm.ennreal_ofReal.mul hF)]
    refine lintegral_congr fun z ↦ ?_
    change ∫⁻ u, F (z, u) ∂(U z.1) = ∫⁻ u, _ ∂b
    rw [lintegral_replaceKernel _ hw true z.1 (measurable_of_finite _), hbl]
    simp only [Kernel.const_apply, lintegral_dirac, Pi.mul_apply, h, ite_true, Bool.false_eq_true,
      ite_false]
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hθ₀.le, ← ENNReal.ofReal_mul hθ'.le,
      mul_div_cancel₀ _ hθ₀.ne', mul_div_cancel₀ _ hθ'.ne']
  have h3 : MeasurePreserving (fun z : (α × β) × Bool ↦ z.1.1) (P ⊗ₘ V) μ := by
    refine ⟨measurable_fst.comp measurable_fst, ?_⟩
    change (P ⊗ₘ V).map (Prod.fst ∘ Prod.fst) = μ
    rw [← Measure.map_map measurable_fst measurable_fst]
    change ((P ⊗ₘ V).fst).fst = μ
    rw [Measure.fst_compProd, hPf]
  have hgP : Integrable (fun z : (α × β) × Bool ↦ g z.1.1) (P ⊗ₘ V) :=
    h3.integrable_comp_of_integrable hg
  have hgi : ∫ z, g z.1.1 ∂(P ⊗ₘ V) = ∫ x, g x ∂μ := by
    have h4 : AEStronglyMeasurable g ((P ⊗ₘ V).map fun z : (α × β) × Bool ↦ z.1.1) := by
      rw [h3.map_eq]; exact hg.1
    rw [← integral_map h3.measurable.aemeasurable h4, h3.map_eq]
  have h5 : klDiv (P ⊗ₘ V) (P ⊗ₘ Kernel.const _ b) ≤ ENNReal.ofReal (∫ x, g x ∂μ) := by
    rw [← hgi]
    refine klDiv_withDensity_ofReal_le (c := max (1 / θ) (1 / (1 - θ))) hhm (fun z ↦ ?_)
      (fun z ↦ ?_) hhd hgP fun z ↦ ?_
    · have := hw₀ z.1.1
      have := hw₁ z.1.1
      simp only [h]
      split_ifs
      · positivity
      · exact div_nonneg (by linarith) hθ'.le
    · simp only [h]
      split_ifs
      · exact le_max_of_le_left (by gcongr; exact hw₁ _)
      · refine le_max_of_le_right ?_
        gcongr
        linarith [hw₀ z.1.1]
    · simp only [h]
      split_ifs
      · exact h1 _
      · exact h2 _
  calc mutualInfoMeasure (μ ⊗ₘ replaceKernel κ hw y₀)
      ≤ klDiv (μ ⊗ₘ replaceKernel κ hw y₀)
          (μ.prod ((P.snd.prod b).map fun z ↦ if z.2 then y₀ else z.1)) := by
        have := mutualInfoMeasure_le_klDiv_prod (μ ⊗ₘ replaceKernel κ hw y₀)
          ((P.snd.prod b).map fun z ↦ if z.2 then y₀ else z.1)
        rwa [Measure.fst_compProd] at this
    _ ≤ klDiv (P ⊗ₘ V) ((μ.prod P.snd) ⊗ₘ Kernel.const _ b) := by
        rw [e1, e2]
        exact klDiv_map_le _ _ hψ
    _ = klDiv P (μ.prod P.snd) + klDiv (P ⊗ₘ V) (P ⊗ₘ Kernel.const _ b) :=
        klDiv_compProd_eq_add _ _ _ _
    _ ≤ _ := by
        rw [mutualInfoMeasure, hPf]
        gcongr

end InformationTheory
