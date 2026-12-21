module

public import InformationTheory.RateDistortion.FirstVariation
public import Mathlib.Analysis.Convex.Deriv

/-! # The rate for a given fidelity and its Lagrangian

Shannon (1948) solves in part the problem of the rate for a given fidelity: the conditional
probability of `x` for a system of least rate is `P_y(x) = B(x) e^{-λ ρ(x, y)}`, where `λ` is
determined to give the required fidelity and `B(x)` is chosen to satisfy
`∫ B(x) e^{-λ ρ(x, y)} dx = 1`. A minimizer of the Lagrangian `I + λ ∫ ρ` has this form
(`exists_exp_form_of_isMinOn`). This file relates the minimizers to the rate for a given fidelity.

* A minimizer of the Lagrangian attains the rate for its own fidelity, because the Lagrangians of
  two systems of the same fidelity differ by their rates.
* The partial solution is a solution: if the joint law of a system has the form
  `B(x) e^{-λ ρ(x, y)}` with `∫ B(x) e^{-λ ρ(x, y)} dx ≤ 1` for every `y`, the system minimizes the
  Lagrangian, so it attains the rate for its fidelity.
* The rate `R(v)` is a convex function of the fidelity `v`: of two systems, one chosen by a coin is
  used; the message received and the coin give the mean of the two rates, and forgetting the coin
  does not increase the rate.
* So the multiplier exists. If a system attains `R(v₁)`, `R` is finite at some `v₀ < v₁` and
  `R(v₂) < R(v₁)` for some `v₂ > v₁`, then a supporting line of `R` at `v₁` has a slope `-λ < 0`,
  and the system minimizes the Lagrangian for this `λ`. Both conditions are needed. For a fair bit
  and the frequency of errors, `R(0) = log 2` is attained by the exact transmission only, whose
  joint law has a density with zeros, not of the form `B(x) e^{-λ ρ(x, y)}`, and `R(1/2) = 0` is
  attained by an output independent of the bit, which minimizes the Lagrangian for no `λ > 0`.

## Main statements

* `InformationTheory.mutualInfoMeasure_eq_rateAtFidelity_of_isMinOn`
* `InformationTheory.rateLagrangian_le_of_exp_form`,
  `InformationTheory.isMinOn_rateLagrangian_iff_exists_exp_form`,
  `InformationTheory.mutualInfoMeasure_gibbsSystem_eq_rateAtFidelity`,
  `InformationTheory.mutualInfoMeasure_eq_rateAtFidelity_of_posterior_exp_form`: the partial
  solution.
* `InformationTheory.mutualInfoMeasure_add_smul_le`,
  `InformationTheory.convexOn_toReal_rateAtFidelity`: convexity.
* `InformationTheory.exists_multiplier_isMinOn_rateLagrangian`,
  `InformationTheory.exists_exp_form_of_mutualInfoMeasure_eq_rateAtFidelity`,
  `InformationTheory.exists_posterior_exp_form_of_mutualInfoMeasure_eq_rateAtFidelity`: the
  multiplier, and the form of the systems of least rate for a given fidelity.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal NNReal

namespace InformationTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

section Attains

/-- **A minimizer of the Lagrangian attains the rate for its own fidelity.** For a distance `ρ ≥ 0`
and any multiplier `s`, a system `κ` of integrable distance that minimizes `I + s ∫ ρ` has the least
rate among the systems of fidelity `∫ ρ d(μ ⊗ₘ κ)`. The term `s ∫ ρ` is the same for all of them.
For `s > 0` and a finite Lagrangian the distance is integrable
(`integrable_of_rateLagrangian_ne_top`). -/
theorem mutualInfoMeasure_eq_rateAtFidelity_of_isMinOn {μ : Measure α} {ρ : α → β → ℝ}
    (hρ₀ : ∀ x y, 0 ≤ ρ x y) {s : ℝ} {κ : Kernel α β} [IsMarkovKernel κ]
    (hmin : ∀ κ' : Kernel α β, IsMarkovKernel κ' → rateLagrangian μ ρ s κ ≤ rateLagrangian μ ρ s κ')
    (hi : Integrable (fun z ↦ ρ z.1 z.2) (μ ⊗ₘ κ)) :
    mutualInfoMeasure (μ ⊗ₘ κ) = rateAtFidelity μ ρ (∫ z, ρ z.1 z.2 ∂(μ ⊗ₘ κ)) := by
  refine le_antisymm ?_ (iInf_le_of_le κ <| iInf_le_of_le inferInstance <| iInf_le_of_le hi <|
    iInf_le_of_le rfl le_rfl)
  refine le_iInf fun κ' ↦ le_iInf fun hκ' ↦ le_iInf fun hi' ↦ le_iInf fun hv ↦ ?_
  have h1 := hmin κ' hκ'
  have h2 : ∀ P : Measure (α × β), Integrable (fun z ↦ ρ z.1 z.2) P →
      ∫⁻ z, ENNReal.ofReal (ρ z.1 z.2) ∂P = ENNReal.ofReal (∫ z, ρ z.1 z.2 ∂P) := fun P hP ↦
    (ofReal_integral_eq_lintegral_ofReal hP (Eventually.of_forall fun z ↦ hρ₀ _ _)).symm
  rw [rateLagrangian, rateLagrangian, h2 _ hi, h2 _ hi', hv] at h1
  exact ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top) h1

variable {μ : Measure α} [IsProbabilityMeasure μ] {ρ : α → β → ℝ} {s : ℝ}

/-- **The exponential form is sufficient.** Let the joint law of the system `κ` have the density
`B(x) e^{-s ρ(x, y)}` with respect to `μ × q`, for a probability measure `q` and `s > 0`, with
`∫ B(x) e^{-s ρ(x, y)} μ(dx) ≤ 1` for every `y`. Then `κ` minimizes the Lagrangian. Proof: the first
marginal gives `B(x) ∫ e^{-s ρ(x, y)} q(dy) = 1`, so the joint law is that of the system `κ_q` of
`rateLagrangian_gibbsSystem_le_of_dual`. -/
theorem rateLagrangian_le_of_exp_form (hρ : Measurable (Function.uncurry ρ))
    (hρ₀ : ∀ x y, 0 ≤ ρ x y) (hs : 0 < s) {q : Measure β} [IsProbabilityMeasure q]
    {κ : Kernel α β} [IsMarkovKernel κ] {B : α → ℝ} (hB : Measurable B) (hB0 : ∀ x, 0 ≤ B x)
    (hP : μ ⊗ₘ κ = (μ.prod q).withDensity fun z ↦ ENNReal.ofReal (B z.1 * exp (-s * ρ z.1 z.2)))
    (h₂ : ∀ y, ∫⁻ x, ENNReal.ofReal (B x * exp (-s * ρ x y)) ∂μ ≤ 1) (κ' : Kernel α β)
    [IsMarkovKernel κ'] : rateLagrangian μ ρ s κ ≤ rateLagrangian μ ρ s κ' := by
  have hZ := gibbsNorm_pos hρ hρ₀ hs q
  have hZm := measurable_gibbsNorm (s := s) hρ q
  -- `B` is the reciprocal of `Z_q`, by the first marginal
  have h1 := (normalization_of_compProd_eq_withDensity
    (j := fun z ↦ B z.1 * exp (-s * ρ z.1 z.2)) ((hB.comp measurable_fst).mul
      (measurable_exp_neg_mul hρ)) (fun z ↦ mul_nonneg (hB0 _) (exp_pos _).le) hP).1
  simp only [integral_const_mul] at h1
  have h3 : ∀ᵐ x ∂μ, B x = (gibbsNorm ρ s q x)⁻¹ :=
    h1.mono fun x hx ↦ eq_inv_of_mul_eq_one_left hx
  have h4 : μ ⊗ₘ κ = μ ⊗ₘ gibbsSystem ρ s q := by
    rw [hP, compProd_gibbsSystem hρ hρ₀ hs]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h3] with z hz
    rw [gibbsDensity, hz]
  have h5 : rateLagrangian μ ρ s κ = rateLagrangian μ ρ s (gibbsSystem ρ s q) := by
    rw [rateLagrangian, rateLagrangian, h4]
  rw [h5]
  refine rateLagrangian_gibbsSystem_le_of_dual hρ hρ₀ hs q (B := fun x ↦ (gibbsNorm ρ s q x)⁻¹)
    hZm.inv (fun x ↦ inv_pos.2 (hZ x))
    (Eventually.of_forall fun x ↦ inv_mul_cancel₀ (hZ x).ne') (fun y ↦ ?_) κ'
  refine le_of_eq_of_le (lintegral_congr_ae ?_) (h₂ y)
  filter_upwards [h3] with x hx
  rw [hx]

/-- **The minimizers of the Lagrangian.** A system `κ`, of output law `q`, with a finite Lagrangian
for `s > 0` minimizes it if and only if there is a `B(x) > 0` such that the joint law has the
density `B(x) e^{-s ρ(x, y)}` with respect to `μ × q` and `∫ B(x) e^{-s ρ(x, y)} μ(dx) ≤ 1` for
every `y`. The form is necessary by the first variation (`exists_exp_form_of_isMinOn`). -/
theorem isMinOn_rateLagrangian_iff_exists_exp_form (hρ : Measurable (Function.uncurry ρ))
    (hρ₀ : ∀ x y, 0 ≤ ρ x y) (hs : 0 < s) {κ : Kernel α β} [IsMarkovKernel κ]
    (hfin : rateLagrangian μ ρ s κ ≠ ⊤) :
    (∀ κ' : Kernel α β, IsMarkovKernel κ' → rateLagrangian μ ρ s κ ≤ rateLagrangian μ ρ s κ') ↔
      ∃ B : α → ℝ, Measurable B ∧ (∀ x, 0 < B x) ∧
        μ ⊗ₘ κ = (μ.prod (κ ∘ₘ μ)).withDensity
          (fun z ↦ ENNReal.ofReal (B z.1 * exp (-s * ρ z.1 z.2))) ∧
        ∀ y, ∫⁻ x, ENNReal.ofReal (B x * exp (-s * ρ x y)) ∂μ ≤ 1 := by
  constructor
  · intro hmin
    obtain ⟨B, hB, hB0, hP, -, -, h⟩ := exists_exp_form_of_isMinOn hρ hρ₀ hs hmin hfin
    exact ⟨B, hB, hB0, hP, h⟩
  · rintro ⟨B, hB, hB0, hP, h⟩ κ' hκ'
    exact rateLagrangian_le_of_exp_form hρ hρ₀ hs hB (fun x ↦ (hB0 x).le) hP h κ'

/-- **The partial solution gives the rate** (Shannon 1948), for any source law. Let `q` be a
probability measure on the outputs and let `B(x) > 0` satisfy the two normalizations
`B(x) ∫ e^{-s ρ(x, y)} q(dy) = 1` for `μ`-almost every `x` and `∫ B(x) e^{-s ρ(x, y)} μ(dx) ≤ 1` for
every `y`, `s > 0`. Then the system `κ_q(x, dy) = e^{-s ρ(x, y)} q(dy) / ∫ e^{-s ρ(x, y')} q(dy')`,
which is `B(x) e^{-s ρ(x, y)} q(dy)` for `μ`-almost every `x`, attains the rate for its fidelity, if
this is finite. -/
theorem mutualInfoMeasure_gibbsSystem_eq_rateAtFidelity (hρ : Measurable (Function.uncurry ρ))
    (hρ₀ : ∀ x y, 0 ≤ ρ x y) (hs : 0 < s) (q : Measure β) [IsProbabilityMeasure q] {B : α → ℝ}
    (hB : Measurable B) (hB0 : ∀ x, 0 < B x)
    (h₁ : ∀ᵐ x ∂μ, B x * ∫ y, exp (-s * ρ x y) ∂q = 1)
    (h₂ : ∀ y, ∫⁻ x, ENNReal.ofReal (B x * exp (-s * ρ x y)) ∂μ ≤ 1)
    (hi : Integrable (fun z ↦ ρ z.1 z.2) (μ ⊗ₘ gibbsSystem ρ s q)) :
    mutualInfoMeasure (μ ⊗ₘ gibbsSystem ρ s q) =
      rateAtFidelity μ ρ (∫ z, ρ z.1 z.2 ∂(μ ⊗ₘ gibbsSystem ρ s q)) := by
  have := isMarkovKernel_gibbsSystem hρ hρ₀ hs q
  exact mutualInfoMeasure_eq_rateAtFidelity_of_isMinOn hρ₀ (fun κ' _ ↦
    rateLagrangian_gibbsSystem_le_of_dual hρ hρ₀ hs q hB hB0 h₁ h₂ κ') hi

/-- **The exponential form is sufficient, for a source with a density.** Let the source have the
density `p` with respect to a σ-finite measure `ν`, and let the joint law of the system `κ` have the
density `B(x) e^{-s ρ(x, y)}` with respect to `ν(dx) q(dy)`, `s > 0`, with
`∫ B(x) e^{-s ρ(x, y)} ν(dx) ≤ 1` for every `y`. Then `κ` minimizes the Lagrangian. It follows from
`rateLagrangian_le_of_exp_form`, for the function `B / p`: by the first marginal,
`B(x) ∫ e^{-s ρ(x, y)} q(dy) = p(x)`. -/
theorem rateLagrangian_le_of_posterior_exp_form {ν : Measure α} [SigmaFinite ν] {p : α → ℝ}
    (hp : IsProbDensity p ν) (hρ : Measurable (Function.uncurry ρ)) (hρ₀ : ∀ x y, 0 ≤ ρ x y)
    (hs : 0 < s) {q : Measure β} [IsProbabilityMeasure q] {κ : Kernel α β} [IsMarkovKernel κ]
    {B : α → ℝ} (hB : Measurable B) (hB0 : ∀ x, 0 ≤ B x)
    (hP : (ν.withDensity fun x ↦ ENNReal.ofReal (p x)) ⊗ₘ κ =
      (ν.prod q).withDensity fun z ↦ ENNReal.ofReal (B z.1 * exp (-s * ρ z.1 z.2)))
    (h₂ : ∀ y, ∫⁻ x, ENNReal.ofReal (B x * exp (-s * ρ x y)) ∂ν ≤ 1) (κ' : Kernel α β)
    [IsMarkovKernel κ'] :
    rateLagrangian (ν.withDensity fun x ↦ ENNReal.ofReal (p x)) ρ s κ ≤
      rateLagrangian (ν.withDensity fun x ↦ ENNReal.ofReal (p x)) ρ s κ' := by
  obtain ⟨p₀, hp₀m, hp₀, hpp₀⟩ := hp.exists_measurable
  have hpp : ν.withDensity (fun x ↦ ENNReal.ofReal (p x)) =
      ν.withDensity fun x ↦ ENNReal.ofReal (p₀ x) :=
    withDensity_congr_ae (hpp₀.mono fun x hx ↦ by simp only [hx])
  rw [hpp] at hP ⊢
  set μ : Measure α := ν.withDensity fun x ↦ ENNReal.ofReal (p₀ x) with hμ
  have hμp : IsProbabilityMeasure μ := hp₀.isProbabilityMeasure_withDensity
  have hZ := gibbsNorm_pos hρ hρ₀ hs q
  have hZm := measurable_gibbsNorm (s := s) hρ q
  -- the first marginal: `B(x) Z_q(x) = p(x)`
  set j : α × β → ℝ := fun z ↦ B z.1 * exp (-s * ρ z.1 z.2) with hj
  have hjm : Measurable j := (hB.comp measurable_fst).mul (measurable_exp_neg_mul hρ)
  have hj0 : ∀ z, 0 ≤ j z := fun z ↦ mul_nonneg (hB0 _) (exp_pos _).le
  have h1 : ∫⁻ z, ENNReal.ofReal (j z) ∂(ν.prod q) = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hP, measure_univ]
  have hjd : IsProbDensity j (ν.prod q) := by
    refine ⟨hj0, (lintegral_ofReal_ne_top_iff_integrable hjm.aestronglyMeasurable
      (Eventually.of_forall hj0)).1 (by rw [h1]; exact ENNReal.one_ne_top), ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hj0) hjm.aestronglyMeasurable, h1,
      ENNReal.toReal_one]
  have h3 : ∀ᵐ x ∂ν, B x = p₀ x * (gibbsNorm ρ s q x)⁻¹ := by
    have h4 := fst_withDensity_ofReal hjd
    rw [← hP, Measure.fst_compProd, hμ, withDensity_eq_iff hp₀m.ennreal_ofReal.aemeasurable
      hjd.densityFst.2.1.aemeasurable.ennreal_ofReal
      (by rw [hp₀.lintegral_ofReal]; exact ENNReal.one_ne_top)] at h4
    filter_upwards [h4] with x hx
    have h5 : p₀ x = B x * gibbsNorm ρ s q x := by
      rw [← ENNReal.toReal_ofReal (hp₀.1 x), hx, ENNReal.toReal_ofReal (hjd.densityFst.1 x)]
      exact integral_const_mul (B x) fun y ↦ exp (-s * ρ x y)
    rw [h5, mul_assoc, mul_inv_cancel₀ (hZ x).ne', mul_one]
  have hB₁ : Measurable fun x ↦ (gibbsNorm ρ s q x)⁻¹ := hZm.inv
  refine rateLagrangian_le_of_exp_form hρ hρ₀ hs (q := q) hB₁ (fun x ↦ (inv_pos.2 (hZ x)).le) ?_
    (fun y ↦ ?_) κ'
  · have hm1 : Measurable fun z : α × β ↦ ENNReal.ofReal (p₀ z.1) :=
      (hp₀m.comp measurable_fst).ennreal_ofReal
    have hm2 : Measurable fun z : α × β ↦
        ENNReal.ofReal ((gibbsNorm ρ s q z.1)⁻¹ * exp (-s * ρ z.1 z.2)) :=
      ((hB₁.comp measurable_fst).mul (measurable_exp_neg_mul hρ)).ennreal_ofReal
    rw [hP, hμ, prod_withDensity_left hp₀m.ennreal_ofReal, ← withDensity_mul _ hm1 hm2]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h3] with z hz
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (hp₀.1 _), hz, mul_assoc]
  · have hm : Measurable fun x ↦ (gibbsNorm ρ s q x)⁻¹ * exp (-s * ρ x y) :=
      hB₁.mul ((measurable_exp_neg_mul hρ).comp measurable_prodMk_right)
    refine le_of_eq_of_le ?_ (h₂ y)
    rw [hμ, lintegral_withDensity_eq_lintegral_mul _ hp₀m.ennreal_ofReal hm.ennreal_ofReal]
    refine lintegral_congr_ae ?_
    filter_upwards [h3] with x hx
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hp₀.1 x), hx, mul_assoc]

/-- **The partial solution gives the rate, for a source with a density** (Shannon 1948). If the
conditional density of `x` given `y` is `P_y(x) = B(x) e^{-s ρ(x, y)}`, `s > 0`, for a system `κ` of
finite fidelity and a probability measure `q` on the outputs, and if
`∫ B(x) e^{-s ρ(x, y)} ν(dx) ≤ 1` for every `y`, then `κ` attains the rate for its fidelity. -/
theorem mutualInfoMeasure_eq_rateAtFidelity_of_posterior_exp_form {ν : Measure α} [SigmaFinite ν]
    {p : α → ℝ} (hp : IsProbDensity p ν) (hρ : Measurable (Function.uncurry ρ))
    (hρ₀ : ∀ x y, 0 ≤ ρ x y) (hs : 0 < s) {q : Measure β} [IsProbabilityMeasure q] {κ : Kernel α β}
    [IsMarkovKernel κ] {B : α → ℝ} (hB : Measurable B) (hB0 : ∀ x, 0 ≤ B x)
    (hP : (ν.withDensity fun x ↦ ENNReal.ofReal (p x)) ⊗ₘ κ =
      (ν.prod q).withDensity fun z ↦ ENNReal.ofReal (B z.1 * exp (-s * ρ z.1 z.2)))
    (h₂ : ∀ y, ∫⁻ x, ENNReal.ofReal (B x * exp (-s * ρ x y)) ∂ν ≤ 1)
    (hi : Integrable (fun z ↦ ρ z.1 z.2) ((ν.withDensity fun x ↦ ENNReal.ofReal (p x)) ⊗ₘ κ)) :
    mutualInfoMeasure ((ν.withDensity fun x ↦ ENNReal.ofReal (p x)) ⊗ₘ κ) =
      rateAtFidelity (ν.withDensity fun x ↦ ENNReal.ofReal (p x)) ρ
        (∫ z, ρ z.1 z.2 ∂((ν.withDensity fun x ↦ ENNReal.ofReal (p x)) ⊗ₘ κ)) :=
  mutualInfoMeasure_eq_rateAtFidelity_of_isMinOn hρ₀ (fun κ' _ ↦
    rateLagrangian_le_of_posterior_exp_form hp hρ hρ₀ hs hB hB0 hP h₂ κ') hi

end Attains

section Mixture

/-- The law of density `f` with respect to an image measure. -/
private theorem map_withDensity_comp {γ δ : Type*} [MeasurableSpace γ] [MeasurableSpace δ]
    (ν : Measure γ) {g : γ → δ} (hg : Measurable g) {f : δ → ℝ≥0∞} (hf : Measurable f) :
    (ν.map g).withDensity f = (ν.withDensity (f ∘ g)).map g := by
  ext t ht
  rw [withDensity_apply _ ht, Measure.map_apply hg ht, withDensity_apply _ (hg ht),
    setLIntegral_map ht hf hg]
  rfl

/-- The image of a mixture. -/
private theorem map_add_smul {γ δ : Type*} [MeasurableSpace γ] [MeasurableSpace δ]
    (R₁ R₂ : Measure γ) (a b : ℝ≥0∞) {g : γ → δ} (hg : Measurable g) :
    (a • R₁ + b • R₂).map g = a • R₁.map g + b • R₂.map g := by
  rw [Measure.map_add _ _ hg, Measure.map_smul, Measure.map_smul]
  all_goals exact hg.aemeasurable

/-- **The rate of a mixture of two systems.** For two joint laws `P₁`, `P₂` with the same first
marginal and weights `a + b = 1`, `I(a P₁ + b P₂) ≤ a I(P₁) + b I(P₂)`. Proof with a coin: let `c`
be a coin of probabilities `a` and `b`, independent of `x`, that chooses the system. The pair
`(y, c)` gives the information `a I(P₁) + b I(P₂)` on `x`, and forgetting `c` does not increase it.
-/
theorem mutualInfoMeasure_add_smul_le {P₁ P₂ : Measure (α × β)} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] (hfst : P₁.fst = P₂.fst) {a b : ℝ≥0∞} (hab : a + b = 1) :
    mutualInfoMeasure (a • P₁ + b • P₂) ≤ a * mutualInfoMeasure P₁ + b * mutualInfoMeasure P₂ := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [zero_add] at hab
    simp [hab]
  rcases eq_or_ne b 0 with rfl | hb
  · rw [add_zero] at hab
    simp [hab]
  by_cases h1 : P₁ ≪ P₁.fst.prod P₁.snd
  swap
  · rw [mutualInfoMeasure, mutualInfoMeasure, klDiv_of_not_ac h1, ENNReal.mul_top ha, top_add]
    exact le_top
  by_cases h2 : P₂ ≪ P₂.fst.prod P₂.snd
  swap
  · rw [mutualInfoMeasure, mutualInfoMeasure, mutualInfoMeasure, klDiv_of_not_ac h2,
      ENNReal.mul_top hb, add_top]
    exact le_top
  -- the pair `(y, c)`, with `c` the coin
  set i : Bool → α × β → α × (β × Bool) := fun c z ↦ (z.1, (z.2, c)) with hi
  have him : ∀ c, Measurable (i c) := fun c ↦
    measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  set M₁ := P₁.fst.prod P₁.snd with hM₁
  set M₂ := P₂.fst.prod P₂.snd with hM₂
  set P := a • P₁.map (i true) + b • P₂.map (i false) with hP
  set M := a • M₁.map (i true) + b • M₂.map (i false) with hM
  have hPp : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    rw [hP, add_apply, smul_apply, smul_apply, Measure.map_apply (him _) MeasurableSet.univ,
      Measure.map_apply (him _) MeasurableSet.univ]
    simp [hab]
  -- the product of its marginals
  have hPfst : P.fst = P₁.fst := by
    have h3 : ∀ (R : Measure (α × β)) (c : Bool), (R.map (i c)).fst = R.fst := fun R c ↦ by
      rw [Measure.fst, Measure.map_map measurable_fst (him c)]
      rfl
    rw [Measure.fst, hP, map_add_smul _ _ _ _ measurable_fst, ← Measure.fst, ← Measure.fst, h3, h3,
      ← hfst, ← add_smul, hab, one_smul]
  have hPsnd : P.snd =
      a • P₁.snd.map (fun y ↦ (y, true)) + b • P₂.snd.map (fun y ↦ (y, false)) := by
    have h3 : ∀ (R : Measure (α × β)) (c : Bool),
        (R.map (i c)).snd = R.snd.map (fun y ↦ (y, c)) := fun R c ↦ by
      have hc : Measurable fun y : β ↦ (y, c) := measurable_id.prodMk measurable_const
      rw [Measure.snd, Measure.map_map measurable_snd (him c), Measure.snd,
        Measure.map_map hc measurable_snd]
      rfl
    rw [Measure.snd, hP, map_add_smul _ _ _ _ measurable_snd, ← Measure.snd, ← Measure.snd, h3, h3]
  have hPM : P.fst.prod P.snd = M := by
    have h3 : ∀ (r : Measure β) [IsProbabilityMeasure r] (c : Bool),
        P₁.fst.prod (r.map fun y ↦ (y, c)) = (P₁.fst.prod r).map (i c) := fun r _ c ↦ by
      have h4 := Measure.map_prod_map P₁.fst r (f := id) (g := fun y : β ↦ (y, c)) measurable_id
        (measurable_id.prodMk measurable_const)
      rw [Measure.map_id] at h4
      exact h4
    have hf1 : IsFiniteMeasure (a • P₁.snd.map fun y ↦ (y, true)) :=
      Measure.smul_finite _ (ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_self_add))
    have hf2 : IsFiniteMeasure (b • P₂.snd.map fun y ↦ (y, false)) :=
      Measure.smul_finite _ (ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_add_self))
    rw [hPfst, hPsnd, Measure.prod_add, Measure.prod_smul_right, Measure.prod_smul_right, h3, h3,
      hM, hM₁, hM₂, ← hfst]
  -- its density
  set f : α × (β × Bool) → ℝ≥0∞ := fun z ↦
    if z.2.2 = true then P₁.rnDeriv M₁ (z.1, z.2.1) else P₂.rnDeriv M₂ (z.1, z.2.1) with hf
  have hproj : Measurable fun z : α × (β × Bool) ↦ (z.1, z.2.1) := by fun_prop
  have hfm : Measurable f :=
    Measurable.ite ((measurable_snd.comp measurable_snd) (measurableSet_singleton true))
      ((Measure.measurable_rnDeriv _ _).comp hproj) ((Measure.measurable_rnDeriv _ _).comp hproj)
  have hft : f ∘ i true = P₁.rnDeriv M₁ := by funext z; simp [hf, hi]
  have hff : f ∘ i false = P₂.rnDeriv M₂ := by funext z; simp [hf, hi]
  have hPf : P = M.withDensity f := by
    rw [hM, withDensity_add_measure, withDensity_smul_measure, withDensity_smul_measure,
      map_withDensity_comp _ (him _) hfm, map_withDensity_comp _ (him _) hfm, hft, hff,
      Measure.withDensity_rnDeriv_eq _ _ h1, Measure.withDensity_rnDeriv_eq _ _ h2]
  have hMp : IsProbabilityMeasure M := by rw [← hPM]; infer_instance
  have hac : P ≪ M := hPf ▸ withDensity_absolutelyContinuous _ _
  have hrn : P.rnDeriv M =ᵐ[M] f := by
    conv_lhs => rw [hPf]
    exact Measure.rnDeriv_withDensity _ hfm
  have hkm : Measurable fun z ↦ ENNReal.ofReal (klFun (f z).toReal) := by fun_prop
  -- the information that `x` gives on `(y, c)`
  have hI : mutualInfoMeasure P = a * mutualInfoMeasure P₁ + b * mutualInfoMeasure P₂ := by
    have h3 : ∫⁻ z, ENNReal.ofReal (klFun (P.rnDeriv M z).toReal) ∂M =
        ∫⁻ z, ENNReal.ofReal (klFun (f z).toReal) ∂M :=
      lintegral_congr_ae (hrn.mono fun z hz ↦ by simp only [hz])
    rw [mutualInfoMeasure, hPM, klDiv_eq_lintegral_klFun_of_ac hac, h3, hM, lintegral_add_measure,
      lintegral_smul_measure, lintegral_smul_measure, lintegral_map hkm (him _),
      lintegral_map hkm (him _), mutualInfoMeasure, mutualInfoMeasure,
      klDiv_eq_lintegral_klFun_of_ac h1, klDiv_eq_lintegral_klFun_of_ac h2, ← hft, ← hff]
    rfl
  -- the coin is forgotten
  have hforget : P.map (Prod.map id Prod.fst) = a • P₁ + b • P₂ := by
    have h3 : ∀ (R : Measure (α × β)) (c : Bool),
        (R.map (i c)).map (Prod.map id Prod.fst) = R := fun R c ↦ by
      rw [Measure.map_map (measurable_id.prodMap measurable_fst) (him c)]
      exact Measure.map_id
    rw [hP, map_add_smul _ _ _ _ (measurable_id.prodMap measurable_fst), h3, h3]
  rw [← hforget, ← hI]
  exact mutualInfoMeasure_map_prodMap_le P measurable_id measurable_fst

/-- For weights `a + b = 1`, `R(a v + b w) ≤ a R(v) + b R(w)` in `[0, ∞]`, by mixing a system of
fidelity `v` and a system of fidelity `w` (`mutualInfoMeasure_add_smul_le`). -/
theorem rateAtFidelity_add_mul_le (μ : Measure α) [IsProbabilityMeasure μ] (ρ : α → β → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (v w : ℝ) :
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
  have hs1 : IsSFiniteKernel (κ₁.withDensity fun _ _ ↦ ENNReal.ofReal a) :=
    Kernel.IsSFiniteKernel.withDensity _ fun _ _ ↦ ENNReal.ofReal_ne_top
  have hs2 : IsSFiniteKernel (κ₂.withDensity fun _ _ ↦ ENNReal.ofReal b) :=
    Kernel.IsSFiniteKernel.withDensity _ fun _ _ ↦ ENNReal.ofReal_ne_top
  set κ : Kernel α β := κ₁.withDensity (fun _ _ ↦ ENNReal.ofReal a) +
    κ₂.withDensity (fun _ _ ↦ ENNReal.ofReal b) with hκ
  have hκp : IsMarkovKernel κ := by
    refine ⟨fun x ↦ ⟨?_⟩⟩
    rw [hκ, add_apply, add_apply, Kernel.withDensity_apply' _ (by fun_prop),
      Kernel.withDensity_apply' _ (by fun_prop)]
    simp [hab']
  have hP : μ ⊗ₘ κ = ENNReal.ofReal a • (μ ⊗ₘ κ₁) + ENNReal.ofReal b • (μ ⊗ₘ κ₂) := by
    rw [hκ, Measure.compProd_add_right, Measure.compProd_withDensity (by fun_prop),
      Measure.compProd_withDensity (by fun_prop), withDensity_const, withDensity_const]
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

/-- **The rate is a convex function of the fidelity**, on the convex set of the fidelities `v` whose
rate is finite. -/
theorem convexOn_toReal_rateAtFidelity (μ : Measure α) [IsProbabilityMeasure μ] (ρ : α → β → ℝ) :
    ConvexOn ℝ {v | rateAtFidelity μ ρ v ≠ ⊤} fun v ↦ (rateAtFidelity μ ρ v).toReal := by
  have h1 : ∀ {v w a b : ℝ}, rateAtFidelity μ ρ v ≠ ⊤ → rateAtFidelity μ ρ w ≠ ⊤ →
      ENNReal.ofReal a * rateAtFidelity μ ρ v + ENNReal.ofReal b * rateAtFidelity μ ρ w ≠ ⊤ :=
    fun hv hw ↦ ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw⟩
  refine ⟨fun v hv w hw a b ha hb hab ↦ ?_, fun v hv w hw a b ha hb hab ↦ ?_⟩
  · exact ne_top_of_le_ne_top (h1 hv hw) (rateAtFidelity_add_mul_le μ ρ ha hb hab v w)
  · have h2 := ENNReal.toReal_mono (h1 hv hw) (rateAtFidelity_add_mul_le μ ρ ha hb hab v w)
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb] at h2
    exact h2

end Mixture

section Multiplier

variable {μ : Measure α} [IsProbabilityMeasure μ] {ρ : α → β → ℝ}

/-- **Existence of the multiplier** (stated by Shannon 1948: `λ` is determined to give the required
fidelity). Let the system `κ` attain the rate `R(v₁)`, let `R(v₀)` be finite for some `v₀ < v₁`, and
let `R(v₂) < R(v₁)` for some `v₂ > v₁`. Then `κ` minimizes the Lagrangian `I + s ∫ ρ`, with a finite
value, for some `s > 0`. Proof: `R` is convex and `v₁` is interior to the interval where it is
finite, so `R(v) ≥ R(v₁) - s (v - v₁)` for every `v`, with `s > 0` because `R(v₂) < R(v₁)`; at the
fidelity `v` of any system this is the inequality of the Lagrangians. -/
theorem exists_multiplier_isMinOn_rateLagrangian (hρ : Measurable (Function.uncurry ρ))
    (hρ₀ : ∀ x y, 0 ≤ ρ x y) {κ : Kernel α β} [IsMarkovKernel κ]
    (hi : Integrable (fun z ↦ ρ z.1 z.2) (μ ⊗ₘ κ)) {v₀ v₁ v₂ : ℝ}
    (hv : ∫ z, ρ z.1 z.2 ∂(μ ⊗ₘ κ) = v₁) (hR : mutualInfoMeasure (μ ⊗ₘ κ) = rateAtFidelity μ ρ v₁)
    (h₀ : v₀ < v₁) (hfin : rateAtFidelity μ ρ v₀ ≠ ⊤) (h₂ : v₁ < v₂)
    (hlt : rateAtFidelity μ ρ v₂ < rateAtFidelity μ ρ v₁) :
    ∃ s > 0, rateLagrangian μ ρ s κ ≠ ⊤ ∧
      ∀ κ' : Kernel α β, IsMarkovKernel κ' → rateLagrangian μ ρ s κ ≤ rateLagrangian μ ρ s κ' := by
  set D : Set ℝ := {v | rateAtFidelity μ ρ v ≠ ⊤} with hD
  set r : ℝ → ℝ := fun v ↦ (rateAtFidelity μ ρ v).toReal with hr
  have hconv : ConvexOn ℝ D r := convexOn_toReal_rateAtFidelity μ ρ
  have h2D : v₂ ∈ D := hlt.ne_top
  have hsub : Set.Icc v₀ v₂ ⊆ D := hconv.1.ordConnected.out hfin h2D
  have h1D : v₁ ∈ D := hsub ⟨h₀.le, h₂.le⟩
  have hint : v₁ ∈ interior D :=
    mem_interior_iff_mem_nhds.2 (mem_of_superset (Icc_mem_nhds h₀ h₂) hsub)
  -- the supporting line at `v₁`
  set c := derivWithin r (Set.Ioi v₁) v₁ with hc
  have hline : ∀ v ∈ D, r v₁ + c * (v - v₁) ≤ r v := fun v hvD ↦ by
    rcases lt_trichotomy v v₁ with h | rfl | h
    · have h1 := (hconv.slope_le_leftDeriv_of_mem_interior hvD hint h).trans
        (hconv.leftDeriv_le_rightDeriv_of_mem_interior hint)
      rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at h1
      linarith
    · simp
    · have h1 := hconv.rightDeriv_le_slope_of_mem_interior hint hvD h
      rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at h1
      linarith
  have hc0 : c < 0 := by
    have h1 := hline v₂ h2D
    have h3 : r v₂ < r v₁ := (ENNReal.toReal_lt_toReal h2D h1D).2 hlt
    by_contra h
    have := mul_nonneg (not_lt.1 h) (sub_pos.2 h₂).le
    linarith
  have hs : 0 < -c := neg_pos.2 hc0
  have hIfin : mutualInfoMeasure (μ ⊗ₘ κ) ≠ ⊤ := hR ▸ h1D
  obtain ⟨hL, hL'⟩ := toReal_rateLagrangian hρ₀ hs.le hIfin hi
  refine ⟨-c, hs, hL, fun κ' hκ' ↦ ?_⟩
  by_cases hfin' : rateLagrangian μ ρ (-c) κ' = ⊤
  · rw [hfin']; exact le_top
  obtain ⟨hI', hi'⟩ := integrable_of_rateLagrangian_ne_top hρ hρ₀ hs hfin'
  have h1 : rateAtFidelity μ ρ (∫ z, ρ z.1 z.2 ∂(μ ⊗ₘ κ')) ≤ mutualInfoMeasure (μ ⊗ₘ κ') :=
    iInf_le_of_le κ' <| iInf_le_of_le hκ' <| iInf_le_of_le hi' <| iInf_le_of_le rfl le_rfl
  have h3 := hline _ (show _ ∈ D from ne_top_of_le_ne_top hI' h1)
  have h4 := ENNReal.toReal_mono hI' h1
  rw [← ENNReal.toReal_le_toReal hL hfin', hL', (toReal_rateLagrangian hρ₀ hs.le hI' hi').2, hv, hR]
  simp only [hr] at h3
  linarith

/-- **The systems of least rate for a given fidelity** (Shannon 1948). Let the system `κ`, of output
law `q`, attain the rate `R(v₁)`, with `R(v₀)` finite for some `v₀ < v₁` and `R(v₂) < R(v₁)` for
some `v₂ > v₁`. Then there are a multiplier `s > 0` and a measurable `B > 0` such that the joint law
has the density `B(x) e^{-s ρ(x, y)}` with respect to `μ × q`, `B(x) ∫ e^{-s ρ(x, y)} q(dy) = 1` for
`μ`-almost every `x`, `∫ B(x) e^{-s ρ(x, y)} μ(dx) = 1` for `q`-almost every `y`, and the integral,
in `[0, ∞]`, is at most `1` for every `y`. It combines `exists_multiplier_isMinOn_rateLagrangian`
and `exists_exp_form_of_isMinOn`. -/
theorem exists_exp_form_of_mutualInfoMeasure_eq_rateAtFidelity
    (hρ : Measurable (Function.uncurry ρ)) (hρ₀ : ∀ x y, 0 ≤ ρ x y) {κ : Kernel α β}
    [IsMarkovKernel κ] (hi : Integrable (fun z ↦ ρ z.1 z.2) (μ ⊗ₘ κ)) {v₀ v₁ v₂ : ℝ}
    (hv : ∫ z, ρ z.1 z.2 ∂(μ ⊗ₘ κ) = v₁) (hR : mutualInfoMeasure (μ ⊗ₘ κ) = rateAtFidelity μ ρ v₁)
    (h₀ : v₀ < v₁) (hfin : rateAtFidelity μ ρ v₀ ≠ ⊤) (h₂ : v₁ < v₂)
    (hlt : rateAtFidelity μ ρ v₂ < rateAtFidelity μ ρ v₁) :
    ∃ s > 0, ∃ B : α → ℝ, Measurable B ∧ (∀ x, 0 < B x) ∧
      μ ⊗ₘ κ = (μ.prod (κ ∘ₘ μ)).withDensity
        (fun z ↦ ENNReal.ofReal (B z.1 * exp (-s * ρ z.1 z.2))) ∧
      (∀ᵐ x ∂μ, B x * ∫ y, exp (-s * ρ x y) ∂(κ ∘ₘ μ) = 1) ∧
      (∀ᵐ y ∂(κ ∘ₘ μ), ∫ x, B x * exp (-s * ρ x y) ∂μ = 1) ∧
      ∀ y, ∫⁻ x, ENNReal.ofReal (B x * exp (-s * ρ x y)) ∂μ ≤ 1 := by
  obtain ⟨s, hs, hL, hmin⟩ :=
    exists_multiplier_isMinOn_rateLagrangian hρ hρ₀ hi hv hR h₀ hfin h₂ hlt
  exact ⟨s, hs, exists_exp_form_of_isMinOn hρ hρ₀ hs hmin hL⟩

/-- **The systems of least rate for a given fidelity, for a source with a density** (Shannon 1948).
Under the conditions of `exists_exp_form_of_mutualInfoMeasure_eq_rateAtFidelity`, for a source of
density `p` with respect to a σ-finite measure `ν`: there are a multiplier `s > 0` and a measurable
`B ≥ 0` such that the conditional density of `x` given `y` is `P_y(x) = B(x) e^{-s ρ(x, y)}`, with
`B(x) ∫ e^{-s ρ(x, y)} q(dy) = p(x)` for `ν`-almost every `x`, `∫ B(x) e^{-s ρ(x, y)} ν(dx) = 1` for
`q`-almost every `y`, and the integral, in `[0, ∞]`, at most `1` for every `y`. -/
theorem exists_posterior_exp_form_of_mutualInfoMeasure_eq_rateAtFidelity {ν : Measure α}
    [SigmaFinite ν] {p : α → ℝ} (hp : IsProbDensity p ν) (hρ : Measurable (Function.uncurry ρ))
    (hρ₀ : ∀ x y, 0 ≤ ρ x y) {κ : Kernel α β} [IsMarkovKernel κ]
    (hi : Integrable (fun z ↦ ρ z.1 z.2) ((ν.withDensity fun x ↦ ENNReal.ofReal (p x)) ⊗ₘ κ))
    {v₀ v₁ v₂ : ℝ} (hv : ∫ z, ρ z.1 z.2 ∂((ν.withDensity fun x ↦ ENNReal.ofReal (p x)) ⊗ₘ κ) = v₁)
    (hR : mutualInfoMeasure ((ν.withDensity fun x ↦ ENNReal.ofReal (p x)) ⊗ₘ κ) =
      rateAtFidelity (ν.withDensity fun x ↦ ENNReal.ofReal (p x)) ρ v₁)
    (h₀ : v₀ < v₁) (hfin : rateAtFidelity (ν.withDensity fun x ↦ ENNReal.ofReal (p x)) ρ v₀ ≠ ⊤)
    (h₂ : v₁ < v₂) (hlt : rateAtFidelity (ν.withDensity fun x ↦ ENNReal.ofReal (p x)) ρ v₂ <
      rateAtFidelity (ν.withDensity fun x ↦ ENNReal.ofReal (p x)) ρ v₁) :
    ∃ s > 0, ∃ B : α → ℝ, Measurable B ∧ (∀ x, 0 ≤ B x) ∧
      (ν.withDensity fun x ↦ ENNReal.ofReal (p x)) ⊗ₘ κ =
        (ν.prod (κ ∘ₘ ν.withDensity fun x ↦ ENNReal.ofReal (p x))).withDensity
          (fun z ↦ ENNReal.ofReal (B z.1 * exp (-s * ρ z.1 z.2))) ∧
      (∀ᵐ x ∂ν, B x * ∫ y, exp (-s * ρ x y)
        ∂(κ ∘ₘ ν.withDensity fun x ↦ ENNReal.ofReal (p x)) = p x) ∧
      (∀ᵐ y ∂(κ ∘ₘ ν.withDensity fun x ↦ ENNReal.ofReal (p x)),
        ∫ x, B x * exp (-s * ρ x y) ∂ν = 1) ∧
      ∀ y, ∫⁻ x, ENNReal.ofReal (B x * exp (-s * ρ x y)) ∂ν ≤ 1 := by
  have hμp : IsProbabilityMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (p x)) :=
    hp.isProbabilityMeasure_withDensity
  obtain ⟨s, hs, hL, hmin⟩ :=
    exists_multiplier_isMinOn_rateLagrangian hρ hρ₀ hi hv hR h₀ hfin h₂ hlt
  exact ⟨s, hs, exists_posterior_exp_form_of_isMinOn hp hρ hρ₀ hs hmin hL⟩

end Multiplier

end InformationTheory
