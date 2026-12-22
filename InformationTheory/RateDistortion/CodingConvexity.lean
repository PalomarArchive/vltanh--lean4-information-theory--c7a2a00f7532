module

public import InformationTheory.RateDistortion.CodingSemicontinuity

/-! # The convexity of the rate in the fidelity

For a given source, the mutual information is convex in the system of transmission: when the system
is chosen at random between two systems, with probabilities `a` and `b`, the information is at most
the mean of the two informations (`mutualInfoMeasure_add_smul_le`). The mean of the two evaluations
is the evaluation of the mixture, so the rate is a convex function of the fidelity
(`rateAtFidelity_add_mul_le`).

A convex function that is finite at a point `v₀ < v` and does not increase below `v` is near its
value at `v` on the right of `v`. For the rates per unit of time this gives, for every `ε > 0`, a
`δ > 0` such that the rates of long blocks at the fidelities `v' ≤ v + δ` are at least `(R - ε) T`
(`eventually_ofReal_le_rateAtFidelity_of_antitone`).

## Main definitions

* `InformationTheory.mixKernel`

## Main statements

* `InformationTheory.compProd_mixKernel`, `InformationTheory.rateAtFidelity_add_mul_le`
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

/-- For weights `a + b = 1`, `R(a v + b w) ≤ a R(v) + b R(w)` in `[0, ∞]`, by mixing a system of
fidelity `v` and a system of fidelity `w`, the mutual information being convex in the system
(`mutualInfoMeasure_add_smul_le`). -/
theorem rateAtFidelity_add_mul_le (μ : Measure α) [IsProbabilityMeasure μ] (ρ : α → β → ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (v w : ℝ) :
    rateAtFidelity μ ρ (a * v + b * w) ≤
      ENNReal.ofReal a * rateAtFidelity μ ρ v + ENNReal.ofReal b * rateAtFidelity μ ρ w := by
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_add] at hab
    simp [hab]
  rcases hb.eq_or_lt with rfl | hb'
  · rw [add_zero] at hab
    simp [hab]
  have hab' : ENNReal.ofReal a + ENNReal.ofReal b = 1 := by
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hlt ↦ ?_
  have hv : rateAtFidelity μ ρ v ≠ ⊤ := fun h ↦ by
    rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 ha').ne', top_add] at hlt
    exact lt_irrefl _ hlt
  have hw : rateAtFidelity μ ρ w ≠ ⊤ := fun h ↦ by
    rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 hb').ne', add_top] at hlt
    exact lt_irrefl _ hlt
  have hex : ∀ {u : ℝ}, rateAtFidelity μ ρ u ≠ ⊤ → ∃ κ : Kernel α β, IsMarkovKernel κ ∧
      Integrable (fun z ↦ ρ z.1 z.2) (μ ⊗ₘ κ) ∧ ∫ z, ρ z.1 z.2 ∂(μ ⊗ₘ κ) = u ∧
        mutualInfoMeasure (μ ⊗ₘ κ) < rateAtFidelity μ ρ u + ε := fun {u} hu ↦ by
    have h1 := ENNReal.lt_add_right hu (ENNReal.coe_pos.2 hε).ne'
    conv_lhs at h1 => rw [rateAtFidelity]
    simp only [iInf_lt_iff] at h1
    obtain ⟨κ, h2, h3, h4, h5⟩ := h1
    exact ⟨κ, h2, h3, h4, h5⟩
  obtain ⟨κ₁, hκ₁, hi₁, hv₁, hI₁⟩ := hex hv
  obtain ⟨κ₂, hκ₂, hi₂, hv₂, hI₂⟩ := hex hw
  have hκp := isMarkovKernel_mixKernel (κ₁ := κ₁) (κ₂ := κ₂) ha hb hab
  have hP := compProd_mixKernel hκp μ
  set κ := mixKernel a b κ₁ κ₂
  have hi1 : Integrable (fun z ↦ ρ z.1 z.2) (ENNReal.ofReal a • (μ ⊗ₘ κ₁)) :=
    hi₁.smul_measure ENNReal.ofReal_ne_top
  have hi2 : Integrable (fun z ↦ ρ z.1 z.2) (ENNReal.ofReal b • (μ ⊗ₘ κ₂)) :=
    hi₂.smul_measure ENNReal.ofReal_ne_top
  calc rateAtFidelity μ ρ (a * v + b * w) ≤ mutualInfoMeasure (μ ⊗ₘ κ) := by
        refine iInf_le_of_le κ <| iInf_le_of_le hκp <| iInf_le_of_le ?_ <| iInf_le_of_le ?_ le_rfl
        · rw [hP]
          exact hi1.add_measure hi2
        · rw [hP, integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure, hv₁,
            hv₂, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, smul_eq_mul, smul_eq_mul]
    _ ≤ ENNReal.ofReal a * mutualInfoMeasure (μ ⊗ₘ κ₁) +
          ENNReal.ofReal b * mutualInfoMeasure (μ ⊗ₘ κ₂) := by
        rw [hP]
        exact mutualInfoMeasure_add_smul_le (by rw [Measure.fst_compProd, Measure.fst_compProd])
          hab'
    _ ≤ ENNReal.ofReal a * (rateAtFidelity μ ρ v + ε) +
          ENNReal.ofReal b * (rateAtFidelity μ ρ w + ε) := by gcongr
    _ = ENNReal.ofReal a * rateAtFidelity μ ρ v + ENNReal.ofReal b * rateAtFidelity μ ρ w +
          (ENNReal.ofReal a + ENNReal.ofReal b) * ε := by ring
    _ = _ := by rw [hab', one_mul]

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
  have h1 : rateAtFidelity (ν ⌊2 * W * T⌋₊) (ρ ⌊2 * W * T⌋₊) v ≤
      ENNReal.ofReal (a * ((R₀ + 1) * T) + b * ((R - ε) * T)) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul ha0,
      ENNReal.ofReal_mul hb0, ← hmean]
    exact (rateAtFidelity_add_mul_le _ _ ha0 hb0 hab v₀ v').trans (by gcongr)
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
