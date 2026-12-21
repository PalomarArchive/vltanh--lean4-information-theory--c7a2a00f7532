module

public import InformationTheory.RateDistortion.CodingSemicontinuity

/-! # The convexity of the rate in the fidelity

For a given source, the mutual information is convex in the system of transmission: when the system
is chosen at random between two systems, with probabilities `a` and `b`, the information is at most
the mean of the two informations. Proof by the variational formula of Donsker and Varadhan, whose
terms are linear in the joint law, the law of the message being given. The mean of the two
evaluations is the evaluation of the mixture, so the rate is a convex function of the fidelity
(`rateAtFidelity_add_le`).

A convex function that is finite at a point `v₀ < v` and does not increase below `v` is near its
value at `v` on the right of `v`. For the rates per unit of time this gives, for every `ε > 0`, a
`δ > 0` such that the rates of long blocks at the fidelities `v' ≤ v + δ` are at least `(R - ε) T`
(`eventually_ofReal_le_rateAtFidelity_of_antitone`).

## Main definitions

* `InformationTheory.mixKernel`

## Main statements

* `InformationTheory.mutualInfoMeasure_mixKernel_le`, `InformationTheory.rateAtFidelity_add_le`
* `InformationTheory.eventually_ofReal_le_rateAtFidelity_of_antitone`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal

namespace InformationTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The mixture of two systems: `κ₁` with the weight `a` and `κ₂` with the weight `b`. -/
noncomputable def mixKernel (a b : ℝ) (κ₁ κ₂ : Kernel α β) : Kernel α β where
  toFun x := ENNReal.ofReal a • κ₁ x + ENNReal.ofReal b • κ₂ x
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((Kernel.measurable_coe κ₁ hs).const_mul _).add
      ((Kernel.measurable_coe κ₂ hs).const_mul _)

variable {a b : ℝ} {κ₁ κ₂ : Kernel α β}

theorem isMarkovKernel_mixKernel (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) [IsMarkovKernel κ₁]
    [IsMarkovKernel κ₂] : IsMarkovKernel (mixKernel a b κ₁ κ₂) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  change (ENNReal.ofReal a • κ₁ x + ENNReal.ofReal b • κ₂ x) Set.univ = 1
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]

/-- The joint law of a mixture of two systems is the mixture of the joint laws. -/
theorem compProd_mixKernel (hab : IsMarkovKernel (mixKernel a b κ₁ κ₂)) (μ : Measure α)
    [IsProbabilityMeasure μ] [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    μ ⊗ₘ mixKernel a b κ₁ κ₂ =
      ENNReal.ofReal a • (μ ⊗ₘ κ₁) + ENNReal.ofReal b • (μ ⊗ₘ κ₂) := by
  refine Measure.ext_of_lintegral _ fun F hF ↦ ?_
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    Measure.lintegral_compProd hF, Measure.lintegral_compProd hF, Measure.lintegral_compProd hF,
    smul_eq_mul, smul_eq_mul, ← lintegral_const_mul _ hF.lintegral_kernel_prod_right',
    ← lintegral_const_mul _ hF.lintegral_kernel_prod_right',
    ← lintegral_add_left (hF.lintegral_kernel_prod_right'.const_mul _)]
  refine lintegral_congr fun x ↦ ?_
  change ∫⁻ y, F (x, y) ∂(ENNReal.ofReal a • κ₁ x + ENNReal.ofReal b • κ₂ x) = _
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul,
    smul_eq_mul]

private theorem integral_mix {γ : Type*} [MeasurableSpace γ] (ha : 0 ≤ a) (hb : 0 ≤ b)
    {P Q : Measure γ} {F : γ → ℝ} (hP : Integrable F P) (hQ : Integrable F Q) :
    ∫ z, F z ∂(ENNReal.ofReal a • P + ENNReal.ofReal b • Q) =
      a * ∫ z, F z ∂P + b * ∫ z, F z ∂Q := by
  rw [integral_add_measure (hP.smul_measure ENNReal.ofReal_ne_top)
    (hQ.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, smul_eq_mul, smul_eq_mul]

/-- **The mutual information is convex in the system**, for a given law of the message. -/
theorem mutualInfoMeasure_mixKernel_le (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (μ : Measure α) [IsProbabilityMeasure μ] [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] {S₁ S₂ : ℝ}
    (hS₁ : 0 ≤ S₁) (hS₂ : 0 ≤ S₂) (h₁ : mutualInfoMeasure (μ ⊗ₘ κ₁) ≤ ENNReal.ofReal S₁)
    (h₂ : mutualInfoMeasure (μ ⊗ₘ κ₂) ≤ ENNReal.ofReal S₂) :
    mutualInfoMeasure (μ ⊗ₘ mixKernel a b κ₁ κ₂) ≤ ENNReal.ofReal (a * S₁ + b * S₂) := by
  have hmk := isMarkovKernel_mixKernel (κ₁ := κ₁) (κ₂ := κ₂) ha hb hab
  set P₁ := μ ⊗ₘ κ₁ with hP₁
  set P₂ := μ ⊗ₘ κ₂ with hP₂
  have hP := compProd_mixKernel hmk μ
  set P := μ ⊗ₘ mixKernel a b κ₁ κ₂ with hPdef
  have hf : P.fst = μ := Measure.fst_compProd _ _
  have hf₁ : P₁.fst = μ := Measure.fst_compProd _ _
  have hf₂ : P₂.fst = μ := Measure.fst_compProd _ _
  have hprod : μ.prod P.snd =
      ENNReal.ofReal a • μ.prod P₁.snd + ENNReal.ofReal b • μ.prod P₂.snd := by
    have hsnd : P.snd = ENNReal.ofReal a • P₁.snd + ENNReal.ofReal b • P₂.snd := by
      rw [hP]
      simp only [Measure.snd]
      rw [Measure.map_add _ _ measurable_snd, Measure.map_smul, Measure.map_smul] <;>
        exact measurable_snd.aemeasurable
    refine Measure.ext_of_lintegral _ fun G hG ↦ ?_
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_prod _ hG.aemeasurable, lintegral_prod _ hG.aemeasurable,
      lintegral_prod _ hG.aemeasurable, hsnd, smul_eq_mul, smul_eq_mul,
      ← lintegral_const_mul _ hG.lintegral_prod_right',
      ← lintegral_const_mul _ hG.lintegral_prod_right',
      ← lintegral_add_left (hG.lintegral_prod_right'.const_mul _)]
    refine lintegral_congr fun x ↦ ?_
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul,
      smul_eq_mul]
  refine mutualInfoMeasure_le_of_forall_bounded fun F C hF hFC ↦ ?_
  have hFi : ∀ (Q : Measure (α × β)) [IsProbabilityMeasure Q], Integrable F Q := fun Q _ ↦
    Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ hFC)
  have hexp : ∀ (Q : Measure (α × β)) [IsProbabilityMeasure Q],
      Integrable (fun z ↦ exp (F z)) Q := fun Q _ ↦
    Integrable.of_bound (measurable_exp.comp hF).aestronglyMeasurable (exp C)
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (exp_pos _).le]
        exact exp_le_exp.2 ((le_abs_self _).trans (hFC z)))
  have k₁ := integral_add_one_sub_integral_exp_le hS₁ h₁ (hFi P₁) (hexp _)
  have k₂ := integral_add_one_sub_integral_exp_le hS₂ h₂ (hFi P₂) (hexp _)
  rw [hf₁] at k₁
  rw [hf₂] at k₂
  rw [hf, hprod, integral_mix ha hb (hexp _) (hexp _), hP, integral_mix ha hb (hFi _) (hFi _)]
  nlinarith [mul_le_mul_of_nonneg_left k₁ ha, mul_le_mul_of_nonneg_left k₂ hb]

/-- **The rate is a convex function of the fidelity.** -/
theorem rateAtFidelity_add_le (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (μ : Measure α)
    [IsProbabilityMeasure μ] (ρ : α → β → ℝ) {v₁ v₂ S₁ S₂ : ℝ} (hS₁ : 0 ≤ S₁) (hS₂ : 0 ≤ S₂)
    (h₁ : rateAtFidelity μ ρ v₁ < ENNReal.ofReal S₁)
    (h₂ : rateAtFidelity μ ρ v₂ < ENNReal.ofReal S₂) :
    rateAtFidelity μ ρ (a * v₁ + b * v₂) ≤ ENNReal.ofReal (a * S₁ + b * S₂) := by
  simp only [rateAtFidelity, iInf_lt_iff] at h₁ h₂
  obtain ⟨κ₁, hκ₁, hi₁, hv₁, h₁⟩ := h₁
  obtain ⟨κ₂, hκ₂, hi₂, hv₂, h₂⟩ := h₂
  have hmk := isMarkovKernel_mixKernel (κ₁ := κ₁) (κ₂ := κ₂) ha hb hab
  refine iInf_le_of_le _ (iInf_le_of_le hmk (iInf_le_of_le ?_ (iInf_le_of_le ?_
    (mutualInfoMeasure_mixKernel_le ha hb hab μ hS₁ hS₂ h₁.le h₂.le))))
  · rw [compProd_mixKernel hmk μ]
    exact (hi₁.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hi₂.smul_measure ENNReal.ofReal_ne_top)
  · rw [compProd_mixKernel hmk μ, integral_mix ha hb hi₁ hi₂, hv₁, hv₂]

/-- **The rates near a fidelity, by convexity.** For any laws `ν n` of the source blocks and any
block evaluations `ρ n`, of rate `R` per unit of time for the fidelity `v` and of finite rate `R₀`
for some fidelity `v₀ < v`, if the rate of every long block does not decrease when the fidelity is
lowered from `v`, then for every `ε > 0` there is `δ > 0` such that, for all large `T`, the rates of
the blocks at the fidelities `v' ≤ v + δ` are at least `(R - ε) T`. Proof: `v` is the mean of `v₀`,
with a small weight, and `v'`, and the rate is convex. -/
theorem eventually_ofReal_le_rateAtFidelity_of_antitone {ν : (n : ℕ) → Measure (Fin n → ℝ)}
    [∀ n, IsProbabilityMeasure (ν n)] {ρ : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    {W v₀ v R₀ R : ℝ} (hR : HasRatePerTime ν ρ W v R) (hv : v₀ < v)
    (hR₀ : HasRatePerTime ν ρ W v₀ R₀)
    (hanti : ∀ᶠ T : ℝ in atTop, ∀ v' ≤ v, rateAtFidelity (ν ⌊2 * W * T⌋₊) (ρ ⌊2 * W * T⌋₊) v ≤
      rateAtFidelity (ν ⌊2 * W * T⌋₊) (ρ ⌊2 * W * T⌋₊) v') :
    ∀ ε > 0, ∃ δ > 0, ∀ᶠ T : ℝ in atTop, ∀ v' ≤ v + δ,
      ENNReal.ofReal ((R - ε) * T) ≤
        rateAtFidelity (ν ⌊2 * W * T⌋₊) (ρ ⌊2 * W * T⌋₊) v' := by
  intro ε hε
  have hw : 0 < v - v₀ := sub_pos.2 hv
  have hR₀' : 0 < R₀ + 1 := by linarith [hR₀.1]
  refine ⟨min 1 (ε / 4 * (v - v₀) / (R₀ + 1)), by positivity, ?_⟩
  set δ := min 1 (ε / 4 * (v - v₀) / (R₀ + 1)) with hδ
  have hδ1 : δ * (R₀ + 1) ≤ ε / 4 * (v - v₀) := by
    have := min_le_right 1 (ε / 4 * (v - v₀) / (R₀ + 1))
    rwa [← hδ, le_div_iff₀ hR₀'] at this
  have hup : ∀ᶠ T : ℝ in atTop, rateAtFidelity (ν ⌊2 * W * T⌋₊) (ρ ⌊2 * W * T⌋₊) v₀ /
      ENNReal.ofReal T < ENNReal.ofReal (R₀ + 1) :=
    hR₀.2.eventually (gt_mem_nhds ((ENNReal.ofReal_lt_ofReal_iff hR₀').2 (by linarith)))
  by_cases hRε : R - ε ≤ 0
  · filter_upwards [eventually_ge_atTop 0] with T hT v' _
    rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hRε hT)]
    exact zero_le
  have hRε' : 0 < R - ε := not_le.1 hRε
  have hlow : ∀ᶠ T : ℝ in atTop, ENNReal.ofReal (R - ε / 4) <
      rateAtFidelity (ν ⌊2 * W * T⌋₊) (ρ ⌊2 * W * T⌋₊) v / ENNReal.ofReal T :=
    hR.2.eventually (lt_mem_nhds ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)))
  filter_upwards [hup, hlow, hanti, eventually_gt_atTop 0] with T hT₀ hT hTa hT0 v' hv'
  have hTne : ENNReal.ofReal T ≠ 0 := (ENNReal.ofReal_pos.2 hT0).ne'
  rw [ENNReal.div_lt_iff (Or.inl hTne) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul hR₀'.le] at hT₀
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl hTne) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul (by linarith)] at hT
  rcases le_or_gt v' v with hvv | hvv
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hT.le.trans (hTa v' hvv))
    nlinarith
  -- `v` is the mean of `v₀` and `v'`
  by_contra! hcon
  have hw' : 0 < v' - v₀ := by linarith
  set a := (v' - v) / (v' - v₀) with ha
  set b := (v - v₀) / (v' - v₀) with hb
  have ha0 : 0 ≤ a := div_nonneg (by linarith) hw'.le
  have hb0 : 0 ≤ b := div_nonneg hw.le hw'.le
  have hab : a + b = 1 := by
    rw [ha, hb, ← add_div, div_eq_one_iff_eq hw'.ne']; ring
  have hmean : a * v₀ + b * v' = v := by
    rw [ha, hb]; field_simp; ring
  have h1 := rateAtFidelity_add_le ha0 hb0 hab (ν ⌊2 * W * T⌋₊) (ρ ⌊2 * W * T⌋₊)
    (by positivity) (by positivity) hT₀ hcon
  rw [hmean] at h1
  have h2 := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    (mul_nonneg (by linarith : 0 ≤ R - ε / 4) hT0.le)).1 (hT.trans_le h1)
  have h3 : a * (R₀ + 1) ≤ ε / 4 := by
    have h4 : a ≤ δ / (v - v₀) := by
      rw [ha]
      exact div_le_div₀ (by positivity) (by linarith) hw (by linarith)
    calc a * (R₀ + 1) ≤ δ / (v - v₀) * (R₀ + 1) := mul_le_mul_of_nonneg_right h4 hR₀'.le
      _ ≤ ε / 4 := by rw [div_mul_eq_mul_div, div_le_iff₀ hw]; exact hδ1
  have h4 : b * ((R - ε) * T) ≤ (R - ε) * T :=
    mul_le_of_le_one_left (by positivity) (by linarith)
  have h5 : a * ((R₀ + 1) * T) ≤ ε / 4 * T := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h3 hT0.le
  nlinarith

end InformationTheory
