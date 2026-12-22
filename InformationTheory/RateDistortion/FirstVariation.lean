module

public import InformationTheory.RateDistortion.Variational
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Probability.Kernel.Composition.WithDensity

/-! # The first variation of the rate

To find the systems of least rate for a given fidelity, Shannon (1948) applies Lagrange's method to
`∬ [P(x, y) log (P(x, y) / (P(x) P(y))) + μ P(x, y) ρ(x, y) + ν(x) P(x, y)] dx dy`, and the first
variation on `P(x, y)` leads to `P_y(x) = B(x) e^{-λ ρ(x, y)}`, where `λ` is the multiplier `μ` when
the logarithms are natural. This file carries out the variation, for any source law and any system
`κ`; in it the multiplier is `λ`, and `μ` is the law of the source.

**The variations.** The system `κ` is varied into `κ_t(x, dy) = (1 + t η(x, y)) κ(x, dy)`, for a
bounded `η` with `∫ η(x, y) κ(x, dy) = 0` for every `x` (`IsSystemVariation`, `variedSystem`). This
constraint keeps the total probability `1` at every `x`; it is the one of the multiplier `ν(x)`.

**The derivative.** Let `P = μ ⊗ₘ κ` have finite information, `q` be its output law and
`f = dP / d(μ × q)`, so that `f(x, y) = P(x, y) / (P(x) P(y))`. For `|η| ≤ 1`,

`I(κ) + ∫ η log f dP ≤ I((1 + η) κ) ≤ I(κ) + ∫ η log f dP + ∫ η² dP`

(`mutualInfoMeasure_variedSystem_bounds`). With `P'` the varied law and `q'` its output law,
`I(P') = D(P' ‖ μ × q) - D(q' ‖ q)` and `D(P' ‖ μ × q) = D(P' ‖ P) + ∫ (1 + η) log f dP`; the bounds
follow from `0 ≤ D(q' ‖ q) ≤ D(P' ‖ P) ≤ ∫ η² dP`, the last one by `log (1 + u) ≤ u`. So the
derivative of `I(κ_t)` at `t = 0` is `∫ η log f dP`, with no derivative taken under an integral.

**The variational equation.** The first variation of `I + λ ∫ ρ` is zero for every `η` exactly when
`f(x, y) = B(x) e^{-λ ρ(x, y)}` where `f > 0` (`forall_variation_iff_exists_exp_form`): a function
orthogonal to every `η` is a function of `x`, as one sees with `η` its sign less the mean of the
sign over `y`. This gives the form of a system that minimizes the Lagrangian, and that of a system
of least rate for its fidelity, where `-λ` is the ratio of the first variations of the rate and of
the fidelity. For a minimizer of the Lagrangian `f > 0` almost everywhere, because moving a mass `t`
onto the set where `f = 0` changes the rate by a term `t log t`. The normalizations
`∫ B(x) e^{-λ ρ(x, y)} μ(dx) = 1` and `B(x) ∫ e^{-λ ρ(x, y)} q(dy) = 1` are the two marginals of
`P`.

## Main definitions

* `InformationTheory.IsSystemVariation`, `InformationTheory.variedSystem`

## Main statements

* `InformationTheory.hasDerivAt_mutualInfoMeasure_variedSystem`,
  `InformationTheory.hasDerivAt_rateLagrangian_variedSystem`: the first variations.
* `InformationTheory.forall_variation_iff_exists_exp_form`: the variational equation.
* `InformationTheory.exists_ae_rnDeriv_eq_exp_of_isMinOn`,
  `InformationTheory.exists_ae_rnDeriv_eq_exp_of_mutualInfoMeasure_eq_rateAtFidelity`: its solutions
  for a minimizer of the Lagrangian, and for a system of least rate for its fidelity.
* `InformationTheory.ae_rnDeriv_ne_zero_of_isMinOn`: the density of a minimizer is positive.
* `InformationTheory.exists_exp_form_of_isMinOn`,
  `InformationTheory.exists_posterior_exp_form_of_isMinOn`: the form of a minimizer with its
  normalizations, for any source law and for a source with a density.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal

namespace InformationTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- A variation of the system `κ`: a bounded measurable function `η(x, y)` with
`∫ η(x, y) κ(x, dy) = 0` for every `x`. The system `(1 + t η(x, y)) κ(x, dy)` then has the total
probability `1` at every `x`. -/
structure IsSystemVariation (κ : Kernel α β) (η : α → β → ℝ) : Prop where
  /-- The variation is jointly measurable. -/
  measurable : Measurable (Function.uncurry η)
  /-- The variation is bounded. -/
  bounded : ∃ C, ∀ x y, |η x y| ≤ C
  /-- The variation keeps the total probability at every `x`. -/
  integral_eq_zero : ∀ x, ∫ y, η x y ∂κ x = 0

/-- The varied system `(1 + η(x, y)) κ(x, dy)`. -/
noncomputable def variedSystem (κ : Kernel α β) [IsSFiniteKernel κ] (η : α → β → ℝ) :
    Kernel α β :=
  κ.withDensity fun x y ↦ ENNReal.ofReal (1 + η x y)

namespace IsSystemVariation

variable {κ : Kernel α β} {η η' : α → β → ℝ}

/-- A variation is integrable in `y` at every `x`. -/
theorem integrable_right [IsFiniteKernel κ] (h : IsSystemVariation κ η) (x : α) :
    Integrable (η x) (κ x) := by
  obtain ⟨C, hC⟩ := h.bounded
  exact .of_bound (h.measurable.comp measurable_prodMk_left).aestronglyMeasurable C
    (Eventually.of_forall fun y ↦ hC x y)

/-- A multiple of a variation is a variation. -/
theorem const_mul (h : IsSystemVariation κ η) (c : ℝ) :
    IsSystemVariation κ fun x y ↦ c * η x y := by
  obtain ⟨C, hC⟩ := h.bounded
  refine ⟨h.measurable.const_mul c, ⟨|c| * C, fun x y ↦ ?_⟩, fun x ↦ ?_⟩
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hC x y) (abs_nonneg c)
  · rw [integral_const_mul, h.integral_eq_zero, mul_zero]

/-- The difference of two variations is a variation. -/
theorem sub [IsFiniteKernel κ] (h : IsSystemVariation κ η) (h' : IsSystemVariation κ η') :
    IsSystemVariation κ fun x y ↦ η x y - η' x y := by
  obtain ⟨C, hC⟩ := h.bounded
  obtain ⟨C', hC'⟩ := h'.bounded
  refine ⟨h.measurable.sub h'.measurable, ⟨C + C', fun x y ↦
    (abs_sub _ _).trans (add_le_add (hC x y) (hC' x y))⟩, fun x ↦ ?_⟩
  rw [integral_sub (h.integrable_right x) (h'.integrable_right x), h.integral_eq_zero,
    h'.integral_eq_zero, sub_zero]

/-- The product of a variation and of an integrable function is integrable. -/
theorem integrable_mul {μ : Measure α} [SFinite μ] [IsSFiniteKernel κ]
    (h : IsSystemVariation κ η) {Φ : α × β → ℝ} (hΦ : Integrable Φ (μ ⊗ₘ κ)) :
    Integrable (fun z ↦ η z.1 z.2 * Φ z) (μ ⊗ₘ κ) := by
  obtain ⟨C, hC⟩ := h.bounded
  exact hΦ.bdd_mul h.measurable.aestronglyMeasurable (Eventually.of_forall fun z ↦ hC z.1 z.2)

/-- A variation is orthogonal to the functions of `x`: `∫ η(x, y) G(x) d(μ ⊗ₘ κ) = 0`. -/
theorem integral_mul_fst {μ : Measure α} [SFinite μ] [IsSFiniteKernel κ]
    (h : IsSystemVariation κ η) (G : α → ℝ)
    (hi : Integrable (fun z ↦ η z.1 z.2 * G z.1) (μ ⊗ₘ κ)) :
    ∫ z, η z.1 z.2 * G z.1 ∂(μ ⊗ₘ κ) = 0 := by
  rw [Measure.integral_compProd hi]
  simp [integral_mul_const, h.integral_eq_zero]

/-- The integral of a variation is zero. -/
theorem integral_compProd_eq_zero {μ : Measure α} [IsFiniteMeasure μ] [IsFiniteKernel κ]
    (h : IsSystemVariation κ η) : ∫ z, η z.1 z.2 ∂(μ ⊗ₘ κ) = 0 := by
  have h1 := h.integral_mul_fst (μ := μ) (fun _ ↦ 1) (h.integrable_mul (integrable_const _))
  simpa using h1

end IsSystemVariation

section Varied

variable {κ : Kernel α β} [IsMarkovKernel κ] {η : α → β → ℝ}

omit [IsMarkovKernel κ] in
private theorem measurable_one_add (hη : Measurable (Function.uncurry η)) :
    Measurable (Function.uncurry fun x y ↦ ENNReal.ofReal (1 + η x y)) :=
  (hη.const_add 1).ennreal_ofReal

/-- For a variation `|η| ≤ 1`, the varied system is a Markov kernel. -/
theorem isMarkovKernel_variedSystem (hη : IsSystemVariation κ η) (h1 : ∀ x y, |η x y| ≤ 1) :
    IsMarkovKernel (variedSystem κ η) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [variedSystem, Kernel.withDensity_apply' _ (measurable_one_add hη.measurable),
    setLIntegral_univ]
  have hi : Integrable (fun y ↦ 1 + η x y) (κ x) :=
    (integrable_const 1).add (hη.integrable_right x)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun y ↦ by
      have := (abs_le.1 (h1 x y)).1
      simp only [Pi.zero_apply]
      linarith),
    integral_add (integrable_const 1) (hη.integrable_right x), hη.integral_eq_zero]
  simp

/-- The joint law of the varied system has the density `1 + η` with respect to that of `κ`. -/
theorem compProd_variedSystem (μ : Measure α) [SFinite μ]
    (hη : Measurable (Function.uncurry η)) :
    μ ⊗ₘ variedSystem κ η = (μ ⊗ₘ κ).withDensity fun z ↦ ENNReal.ofReal (1 + η z.1 z.2) := by
  have : IsSFiniteKernel (κ.withDensity fun x y ↦ ENNReal.ofReal (1 + η x y)) :=
    Kernel.IsSFiniteKernel.withDensity _ fun _ _ ↦ ENNReal.ofReal_ne_top
  exact Measure.compProd_withDensity (measurable_one_add hη)

end Varied

private theorem le_one_add_mul_log {u : ℝ} (hu : |u| ≤ 1) : u ≤ (1 + u) * log (1 + u) := by
  have h := klFun_nonneg (x := 1 + u) (by linarith [(abs_le.1 hu).1])
  rw [klFun_apply] at h
  linarith

private theorem one_add_mul_log_le {u : ℝ} (hu : |u| ≤ 1) :
    (1 + u) * log (1 + u) ≤ u + u ^ 2 := by
  rcases (show 0 ≤ 1 + u by linarith [(abs_le.1 hu).1]).eq_or_lt with h | h
  · have : u = -1 := by linarith
    subst this
    norm_num
  · have h1 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos h) h.le
    nlinarith

/-- For `P ≪ M` of finite divergence and `|u| ≤ 1` with `∫ u dP = 0`, the law `P' = (1 + u) P` has
`D(P' ‖ M) = ∫ (1 + u) log (1 + u) dP + ∫ (1 + u) log (dP/dM) dP`. -/
private theorem klDiv_withDensity_one_add {γ : Type*} [MeasurableSpace γ] {P M : Measure γ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure M] (hPM : P ≪ M)
    (hll : Integrable (llr P M) P) {u : γ → ℝ} (hu : Measurable u) (hu1 : ∀ z, |u z| ≤ 1)
    (hu0 : ∫ z, u z ∂P = 0) :
    IsProbabilityMeasure (P.withDensity fun z ↦ ENNReal.ofReal (1 + u z)) ∧
      klDiv (P.withDensity fun z ↦ ENNReal.ofReal (1 + u z)) M ≠ ⊤ ∧
      Integrable (fun z ↦ (1 + u z) * log (1 + u z)) P ∧
      (klDiv (P.withDensity fun z ↦ ENNReal.ofReal (1 + u z)) M).toReal =
        ∫ z, (1 + u z) * log (1 + u z) ∂P + (∫ z, llr P M z ∂P + ∫ z, u z * llr P M z ∂P) := by
  set P' := P.withDensity fun z ↦ ENNReal.ofReal (1 + u z) with hP'
  have h0 : ∀ z, 0 ≤ 1 + u z := fun z ↦ by linarith [(abs_le.1 (hu1 z)).1]
  have hm : Measurable fun z ↦ 1 + u z := hu.const_add 1
  have hui : Integrable u P := .of_bound hu.aestronglyMeasurable 1 (Eventually.of_forall hu1)
  have hP'p : IsProbabilityMeasure P' := by
    refine IsProbDensity.isProbabilityMeasure_withDensity (p := fun z ↦ 1 + u z)
      ⟨h0, (integrable_const 1).add hui, ?_⟩
    rw [integral_add (integrable_const 1) hui, hu0]
    simp
  have hP'P : P' ≪ P := withDensity_absolutelyContinuous _ _
  have hP'M : P' ≪ M := hP'P.trans hPM
  have hrn : P'.rnDeriv P =ᵐ[P] fun z ↦ ENNReal.ofReal (1 + u z) :=
    Measure.rnDeriv_withDensity _ hm.ennreal_ofReal
  have hl : llr P' M =ᵐ[P'] fun z ↦ log (1 + u z) + llr P M z := by
    filter_upwards [hP'M.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := M) hP'P), hP'P.ae_le hrn,
      ae_withDensity_ofReal_pos (μ := P) hm.aemeasurable, hP'P.ae_le (Measure.rnDeriv_pos hPM),
      hP'M.ae_le (Measure.rnDeriv_lt_top P M)] with z h1 h2 h3 h4 h5
    simp only [llr]
    rw [← h1, Pi.mul_apply, h2, ENNReal.toReal_mul, ENNReal.toReal_ofReal h3.le,
      log_mul h3.ne' (ENNReal.toReal_pos h4.ne' h5.ne).ne']
  have hi1 : Integrable (fun z ↦ (1 + u z) * log (1 + u z)) P := by
    refine .of_bound (hm.mul hm.log).aestronglyMeasurable 2 (Eventually.of_forall fun z ↦ ?_)
    have h1 := abs_le.1 (hu1 z)
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [le_one_add_mul_log (hu1 z)]
    · nlinarith [one_add_mul_log_le (hu1 z)]
  have hi2 : Integrable (fun z ↦ u z * llr P M z) P :=
    hll.bdd_mul hu.aestronglyMeasurable (Eventually.of_forall hu1)
  have hsplit : ∀ z, (1 + u z) * (log (1 + u z) + llr P M z) =
      (1 + u z) * log (1 + u z) + (llr P M z + u z * llr P M z) := fun z ↦ by ring
  have hi3 : Integrable (llr P' M) P' := by
    refine Integrable.congr ?_ hl.symm
    rw [hP', integrable_withDensity_ofReal_iff hm.aemeasurable h0]
    simp_rw [hsplit]
    exact hi1.add (hll.add hi2)
  refine ⟨hP'p, klDiv_ne_top hP'M hi3, hi1, ?_⟩
  rw [toReal_klDiv_of_measure_eq hP'M (by simp), integral_congr_ae hl, hP',
    integral_withDensity_ofReal hm.aemeasurable h0]
  simp_rw [hsplit]
  have h1 : Integrable (fun z ↦ llr P M z + u z * llr P M z) P := hll.add hi2
  rw [integral_add hi1 h1, integral_add hll hi2]

section Variation

variable {μ : Measure α} [IsProbabilityMeasure μ] {κ : Kernel α β} [IsMarkovKernel κ]
  {η : α → β → ℝ}

/-- When the information is finite, the joint law has a density with respect to `μ × q`, `q` the
output law, and the logarithm of the density is integrable. -/
theorem absolutelyContinuous_and_integrable_llr_of_mutualInfoMeasure_ne_top
    (hfin : mutualInfoMeasure (μ ⊗ₘ κ) ≠ ⊤) :
    μ ⊗ₘ κ ≪ μ.prod (κ ∘ₘ μ) ∧ Integrable (llr (μ ⊗ₘ κ) (μ.prod (κ ∘ₘ μ))) (μ ⊗ₘ κ) := by
  rw [mutualInfoMeasure, Measure.fst_compProd, Measure.snd_compProd] at hfin
  exact klDiv_ne_top_iff.1 hfin

/-- A finite information is `∫ log f dP`, with `f = dP / d(μ × q)`. -/
theorem toReal_mutualInfoMeasure_eq_integral_llr (hfin : mutualInfoMeasure (μ ⊗ₘ κ) ≠ ⊤) :
    (mutualInfoMeasure (μ ⊗ₘ κ)).toReal =
      ∫ z, llr (μ ⊗ₘ κ) (μ.prod (κ ∘ₘ μ)) z ∂(μ ⊗ₘ κ) := by
  obtain ⟨hac, -⟩ := absolutelyContinuous_and_integrable_llr_of_mutualInfoMeasure_ne_top hfin
  rw [mutualInfoMeasure, Measure.fst_compProd, Measure.snd_compProd,
    toReal_klDiv_of_measure_eq hac (by simp)]

/-- **The rate of a varied system.** Let `P = μ ⊗ₘ κ` have finite information, `q` be its output law
and `f = dP / d(μ × q)`. For a variation `|η| ≤ 1`, the rate of the system `(1 + η) κ` is finite and
lies between `I(κ) + ∫ η log f dP` and `I(κ) + ∫ η log f dP + ∫ η² dP`. Proof: for the varied law
`P'` of output law `q'`, `I(P') = D(P' ‖ μ × q) - D(q' ‖ q)`, with
`D(P' ‖ μ × q) = D(P' ‖ P) + ∫ (1 + η) log f dP`, and `D(q' ‖ q) ≤ D(P' ‖ P) ≤ ∫ η² dP`. -/
theorem mutualInfoMeasure_variedSystem_bounds (hfin : mutualInfoMeasure (μ ⊗ₘ κ) ≠ ⊤)
    (hη : IsSystemVariation κ η) (h1 : ∀ x y, |η x y| ≤ 1) :
    mutualInfoMeasure (μ ⊗ₘ variedSystem κ η) ≠ ⊤ ∧
      (mutualInfoMeasure (μ ⊗ₘ κ)).toReal +
          ∫ z, η z.1 z.2 * llr (μ ⊗ₘ κ) (μ.prod (κ ∘ₘ μ)) z ∂(μ ⊗ₘ κ) ≤
        (mutualInfoMeasure (μ ⊗ₘ variedSystem κ η)).toReal ∧
      (mutualInfoMeasure (μ ⊗ₘ variedSystem κ η)).toReal ≤
        (mutualInfoMeasure (μ ⊗ₘ κ)).toReal +
          ∫ z, η z.1 z.2 * llr (μ ⊗ₘ κ) (μ.prod (κ ∘ₘ μ)) z ∂(μ ⊗ₘ κ) +
          ∫ z, η z.1 z.2 ^ 2 ∂(μ ⊗ₘ κ) := by
  obtain ⟨hac, hll⟩ := absolutelyContinuous_and_integrable_llr_of_mutualInfoMeasure_ne_top hfin
  have hI := toReal_mutualInfoMeasure_eq_integral_llr hfin
  have hκ' := isMarkovKernel_variedSystem hη h1
  have hP' := compProd_variedSystem (κ := κ) μ hη.measurable
  set P := μ ⊗ₘ κ with hP
  set P' := μ ⊗ₘ variedSystem κ η with hP'def
  set M := μ.prod (κ ∘ₘ μ) with hM
  have hum : Measurable fun z : α × β ↦ η z.1 z.2 := hη.measurable
  have hu1 : ∀ z : α × β, |η z.1 z.2| ≤ 1 := fun z ↦ h1 _ _
  have hu0 : ∫ z, η z.1 z.2 ∂P = 0 := hη.integral_compProd_eq_zero
  -- the divergences from `μ × q` and from `P`
  obtain ⟨-, hD1, hi1, hD⟩ := klDiv_withDensity_one_add hac hll hum hu1 hu0
  obtain ⟨-, hD2, -, hD'⟩ := klDiv_withDensity_one_add (Measure.AbsolutelyContinuous.refl P)
    ((integrable_zero _ _ _).congr (llr_self P).symm) hum hu1 hu0
  rw [← hP'] at hD1 hD hD2 hD'
  have h2 : ∫ z, llr P P z ∂P = 0 := by rw [integral_congr_ae (llr_self P)]; simp
  have h3 : ∫ z, η z.1 z.2 * llr P P z ∂P = 0 := by
    rw [integral_congr_ae ((llr_self P).mono fun z hz ↦ show _ = (0 : ℝ) by rw [hz]; simp)]
    simp
  rw [h2, h3, add_zero, add_zero] at hD'
  -- `D(P' ‖ μ × q) = I(P') + D(q' ‖ q)`
  have hsum := klDiv_fst_prod_eq_add P' (κ ∘ₘ μ)
  rw [show P'.fst = μ from Measure.fst_compProd _ _, ← hM] at hsum
  have hq : klDiv P'.snd (κ ∘ₘ μ) ≤ klDiv P' P := by
    have h4 := klDiv_map_le P' P measurable_snd
    rwa [← Measure.snd, ← Measure.snd, show P.snd = κ ∘ₘ μ from Measure.snd_compProd _ _] at h4
  have hI' : mutualInfoMeasure P' ≠ ⊤ := ne_top_of_le_ne_top hD1 (by rw [hsum]; exact le_self_add)
  have hq' : klDiv P'.snd (κ ∘ₘ μ) ≠ ⊤ := ne_top_of_le_ne_top hD2 hq
  have hsum' := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add hI' hq'] at hsum'
  have hq'' := ENNReal.toReal_mono hD2 hq
  refine ⟨hI', ?_, ?_⟩
  · rw [hI]
    linarith
  · have hsq : Integrable (fun z : α × β ↦ η z.1 z.2 ^ 2) P :=
      .of_bound (hum.pow_const 2).aestronglyMeasurable 1 (Eventually.of_forall fun z ↦ by
        rw [norm_pow, Real.norm_eq_abs]
        exact pow_le_one₀ (abs_nonneg _) (hu1 z))
    have hui : Integrable (fun z : α × β ↦ η z.1 z.2) P :=
      .of_bound hum.aestronglyMeasurable 1 (Eventually.of_forall hu1)
    have h5 : ∫ z, (1 + η z.1 z.2) * log (1 + η z.1 z.2) ∂P ≤ ∫ z, η z.1 z.2 ^ 2 ∂P := by
      calc _ ≤ ∫ z, (η z.1 z.2 + η z.1 z.2 ^ 2) ∂P :=
            integral_mono hi1 (hui.add hsq) fun z ↦ one_add_mul_log_le (hu1 z)
        _ = _ := by rw [integral_add hui hsq, hu0, zero_add]
    have h6 : 0 ≤ (klDiv P'.snd (κ ∘ₘ μ)).toReal := ENNReal.toReal_nonneg
    rw [hI]
    linarith

private theorem hasDerivAt_zero_of_sq_bound {J : ℝ → ℝ} {a b δ : ℝ} (hδ : 0 < δ)
    (h : ∀ t, |t| ≤ δ → |J t - J 0 - t * a| ≤ t ^ 2 * b) : HasDerivAt J a 0 := by
  rw [hasDerivAt_iff_isLittleO]
  have h1 : (fun t ↦ J t - J 0 - (t - 0) • a) =O[𝓝 0] fun t : ℝ ↦ t ^ 2 := by
    refine Asymptotics.IsBigO.of_bound b ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hδ] with t ht
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at ht
    rw [sub_zero, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t),
      mul_comm b]
    exact h t ht
  refine h1.trans_isLittleO ?_
  simpa using Asymptotics.isLittleO_pow_id (𝕜 := ℝ) one_lt_two

omit [IsMarkovKernel κ] in
private theorem IsSystemVariation.exists_delta (hη : IsSystemVariation κ η) :
    ∃ δ > 0, ∀ t : ℝ, |t| ≤ δ → ∀ x y, |t * η x y| ≤ 1 := by
  obtain ⟨C, hC⟩ := hη.bounded
  refine ⟨(|C| + 1)⁻¹, by positivity, fun t ht x y ↦ ?_⟩
  rw [abs_mul]
  calc |t| * |η x y| ≤ (|C| + 1)⁻¹ * (|C| + 1) :=
        mul_le_mul ht ((hC x y).trans (by linarith [le_abs_self C])) (abs_nonneg _) (by positivity)
    _ = 1 := inv_mul_cancel₀ (by positivity)

private theorem variedSystem_zero_mul (κ : Kernel α β) [IsSFiniteKernel κ] (η : α → β → ℝ) :
    variedSystem κ (fun x y ↦ 0 * η x y) = κ := by
  simp only [variedSystem, zero_mul, add_zero, ENNReal.ofReal_one]
  exact Kernel.withDensity_one κ

/-- **The first variation of the rate** (Shannon 1948). For a system `κ` of finite information and a
variation `η`, the derivative at `t = 0` of the rate of the system `(1 + t η) κ` is `∫ η log f dP`,
with `P = μ ⊗ₘ κ` and `f = dP / d(μ × q)`, `q` the output law. It follows from the bounds of
`mutualInfoMeasure_variedSystem_bounds`, which differ by `t² ∫ η² dP`. -/
theorem hasDerivAt_mutualInfoMeasure_variedSystem (hfin : mutualInfoMeasure (μ ⊗ₘ κ) ≠ ⊤)
    (hη : IsSystemVariation κ η) :
    HasDerivAt (fun t : ℝ ↦
        (mutualInfoMeasure (μ ⊗ₘ variedSystem κ fun x y ↦ t * η x y)).toReal)
      (∫ z, η z.1 z.2 * llr (μ ⊗ₘ κ) (μ.prod (κ ∘ₘ μ)) z ∂(μ ⊗ₘ κ)) 0 := by
  obtain ⟨δ, hδ, h1⟩ := hη.exists_delta
  refine hasDerivAt_zero_of_sq_bound (b := ∫ z, η z.1 z.2 ^ 2 ∂(μ ⊗ₘ κ)) hδ fun t ht ↦ ?_
  obtain ⟨-, h2, h3⟩ := mutualInfoMeasure_variedSystem_bounds hfin (hη.const_mul t) (h1 t ht)
  simp_rw [mul_assoc, mul_pow] at h2 h3
  rw [integral_const_mul] at h2 h3
  rw [integral_const_mul] at h3
  have h4 : 0 ≤ t ^ 2 * ∫ z, η z.1 z.2 ^ 2 ∂(μ ⊗ₘ κ) :=
    mul_nonneg (sq_nonneg t) (integral_nonneg fun z ↦ sq_nonneg _)
  rw [variedSystem_zero_mul, abs_le]
  constructor <;> linarith

/-- The fidelity of the varied system `(1 + η) κ` is `∫ ρ dP + ∫ η ρ dP`, `P = μ ⊗ₘ κ`. -/
theorem integral_variedSystem {ρ : α → β → ℝ} (hη : IsSystemVariation κ η)
    (h1 : ∀ x y, |η x y| ≤ 1) (hi : Integrable (fun z ↦ ρ z.1 z.2) (μ ⊗ₘ κ)) :
    Integrable (fun z ↦ ρ z.1 z.2) (μ ⊗ₘ variedSystem κ η) ∧
      ∫ z, ρ z.1 z.2 ∂(μ ⊗ₘ variedSystem κ η) =
        ∫ z, ρ z.1 z.2 ∂(μ ⊗ₘ κ) + ∫ z, η z.1 z.2 * ρ z.1 z.2 ∂(μ ⊗ₘ κ) := by
  have hum : Measurable fun z : α × β ↦ 1 + η z.1 z.2 := hη.measurable.const_add 1
  have h0 : ∀ z : α × β, 0 ≤ 1 + η z.1 z.2 := fun z ↦ by linarith [(abs_le.1 (h1 z.1 z.2)).1]
  have hs : ∀ z : α × β, (1 + η z.1 z.2) * ρ z.1 z.2 = ρ z.1 z.2 + η z.1 z.2 * ρ z.1 z.2 :=
    fun z ↦ by ring
  have h2 := hη.integrable_mul hi
  rw [compProd_variedSystem μ hη.measurable, integrable_withDensity_ofReal_iff hum.aemeasurable h0,
    integral_withDensity_ofReal hum.aemeasurable h0]
  simp_rw [hs]
  exact ⟨hi.add h2, integral_add hi h2⟩

omit [IsProbabilityMeasure μ] in
/-- For a system of finite rate and an integrable distance, the Lagrangian is the real number
`I + s ∫ ρ`. -/
theorem toReal_rateLagrangian {ρ : α → β → ℝ} (hρ₀ : ∀ x y, 0 ≤ ρ x y) {s : ℝ} (hs : 0 ≤ s)
    {κ : Kernel α β} (hfin : mutualInfoMeasure (μ ⊗ₘ κ) ≠ ⊤)
    (hi : Integrable (fun z ↦ ρ z.1 z.2) (μ ⊗ₘ κ)) :
    rateLagrangian μ ρ s κ ≠ ⊤ ∧ (rateLagrangian μ ρ s κ).toReal =
      (mutualInfoMeasure (μ ⊗ₘ κ)).toReal + s * ∫ z, ρ z.1 z.2 ∂(μ ⊗ₘ κ) := by
  have h1 : ∫⁻ z, ENNReal.ofReal (ρ z.1 z.2) ∂(μ ⊗ₘ κ) =
      ENNReal.ofReal (∫ z, ρ z.1 z.2 ∂(μ ⊗ₘ κ)) :=
    (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun z ↦ hρ₀ _ _)).symm
  have h2 : 0 ≤ ∫ z, ρ z.1 z.2 ∂(μ ⊗ₘ κ) := integral_nonneg fun z ↦ hρ₀ _ _
  have h3 : ENNReal.ofReal s * ENNReal.ofReal (∫ z, ρ z.1 z.2 ∂(μ ⊗ₘ κ)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  rw [rateLagrangian, h1]
  refine ⟨ENNReal.add_ne_top.2 ⟨hfin, h3⟩, ?_⟩
  rw [ENNReal.toReal_add hfin h3, ENNReal.toReal_mul, ENNReal.toReal_ofReal hs,
    ENNReal.toReal_ofReal h2]

omit [IsProbabilityMeasure μ] in
/-- When the Lagrangian for a multiplier `s > 0` is finite, the rate is finite and the distance is
integrable. -/
theorem integrable_of_rateLagrangian_ne_top {ρ : α → β → ℝ} (hρ : Measurable (Function.uncurry ρ))
    (hρ₀ : ∀ x y, 0 ≤ ρ x y) {s : ℝ} (hs : 0 < s) {κ : Kernel α β}
    (hfin : rateLagrangian μ ρ s κ ≠ ⊤) :
    mutualInfoMeasure (μ ⊗ₘ κ) ≠ ⊤ ∧ Integrable (fun z ↦ ρ z.1 z.2) (μ ⊗ₘ κ) := by
  rw [rateLagrangian, ENNReal.add_ne_top] at hfin
  refine ⟨hfin.1, ?_⟩
  have h1 : ∫⁻ z, ENNReal.ofReal (ρ z.1 z.2) ∂(μ ⊗ₘ κ) ≠ ⊤ := fun h ↦ by
    rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 hs).ne'] at hfin
    exact hfin.2 rfl
  exact (lintegral_ofReal_ne_top_iff_integrable (f := fun z : α × β ↦ ρ z.1 z.2)
    hρ.aestronglyMeasurable (Eventually.of_forall fun z ↦ hρ₀ _ _)).1 h1

/-- **The first variation of the Lagrangian** (Shannon 1948). For a system `κ` of finite rate and
finite fidelity and a variation `η`, the derivative at `t = 0` of the Lagrangian `I + s ∫ ρ` of the
system `(1 + t η) κ` is `∫ η (log f + s ρ) dP`. -/
theorem hasDerivAt_rateLagrangian_variedSystem {ρ : α → β → ℝ} (hρ₀ : ∀ x y, 0 ≤ ρ x y) {s : ℝ}
    (hs : 0 ≤ s) (hfin : mutualInfoMeasure (μ ⊗ₘ κ) ≠ ⊤)
    (hi : Integrable (fun z ↦ ρ z.1 z.2) (μ ⊗ₘ κ)) (hη : IsSystemVariation κ η) :
    HasDerivAt (fun t : ℝ ↦ (rateLagrangian μ ρ s (variedSystem κ fun x y ↦ t * η x y)).toReal)
      (∫ z, η z.1 z.2 * (llr (μ ⊗ₘ κ) (μ.prod (κ ∘ₘ μ)) z + s * ρ z.1 z.2) ∂(μ ⊗ₘ κ)) 0 := by
  obtain ⟨-, hll⟩ := absolutelyContinuous_and_integrable_llr_of_mutualInfoMeasure_ne_top hfin
  obtain ⟨δ, hδ, h1⟩ := hη.exists_delta
  have h2 : ∫ z, η z.1 z.2 * (llr (μ ⊗ₘ κ) (μ.prod (κ ∘ₘ μ)) z + s * ρ z.1 z.2) ∂(μ ⊗ₘ κ) =
      ∫ z, η z.1 z.2 * llr (μ ⊗ₘ κ) (μ.prod (κ ∘ₘ μ)) z ∂(μ ⊗ₘ κ) +
        s * ∫ z, η z.1 z.2 * ρ z.1 z.2 ∂(μ ⊗ₘ κ) := by
    rw [← integral_const_mul, ← integral_add (hη.integrable_mul hll)
      ((hη.integrable_mul hi).const_mul s)]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by ring)
  rw [h2]
  have h3 : HasDerivAt (fun t : ℝ ↦ s * (∫ z, ρ z.1 z.2 ∂(μ ⊗ₘ κ) +
      t * ∫ z, η z.1 z.2 * ρ z.1 z.2 ∂(μ ⊗ₘ κ)))
      (s * ∫ z, η z.1 z.2 * ρ z.1 z.2 ∂(μ ⊗ₘ κ)) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const
      (∫ z, η z.1 z.2 * ρ z.1 z.2 ∂(μ ⊗ₘ κ))).const_add (∫ z, ρ z.1 z.2 ∂(μ ⊗ₘ κ))).const_mul s
  refine ((hasDerivAt_mutualInfoMeasure_variedSystem hfin hη).add h3).congr_of_eventuallyEq ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hδ] with t ht
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at ht
  obtain ⟨h4, -⟩ := mutualInfoMeasure_variedSystem_bounds hfin (hη.const_mul t) (h1 t ht)
  obtain ⟨h5, h6⟩ := integral_variedSystem (hη.const_mul t) (h1 t ht) hi
  simp only [Pi.add_apply]
  rw [(toReal_rateLagrangian hρ₀ hs h4 h5).2, h6]
  simp_rw [mul_assoc]
  rw [integral_const_mul]

/-- **A function orthogonal to every variation is a function of `x`.** If `∫ η Φ dP = 0` for every
variation `η` of `κ`, `P = μ ⊗ₘ κ`, then `Φ(x, y) = ∫ Φ(x, y') κ(x, dy')` for `P`-almost every
`(x, y)`. Proof: let `Ψ` be the difference of the two sides and `σ` its sign; for
`η(x, y) = σ(x, y) - ∫ σ(x, y') κ(x, dy')`, the integral `∫ η Φ dP` is `∫ |Ψ| dP`. -/
theorem ae_eq_integral_of_forall_variation {Φ : α × β → ℝ} (hΦm : Measurable Φ)
    (hΦ : Integrable Φ (μ ⊗ₘ κ))
    (h : ∀ η : α → β → ℝ, IsSystemVariation κ η → ∫ z, η z.1 z.2 * Φ z ∂(μ ⊗ₘ κ) = 0) :
    ∀ᵐ z ∂(μ ⊗ₘ κ), Φ z = ∫ y, Φ (z.1, y) ∂κ z.1 := by
  set G : α → ℝ := fun x ↦ ∫ y, Φ (x, y) ∂κ x with hG
  have hGm : Measurable G := (hΦm.stronglyMeasurable.integral_kernel_prod_right').measurable
  have hGi : Integrable (fun z : α × β ↦ G z.1) (μ ⊗ₘ κ) := by
    have h1 : Integrable G μ := Integrable.integral_compProd hΦ
    rw [← Measure.fst_compProd μ κ] at h1
    exact (integrable_map_measure h1.1 measurable_fst.aemeasurable).1 h1
  set Ψ : α × β → ℝ := fun z ↦ Φ z - G z.1 with hΨ
  have hΨm : Measurable Ψ := hΦm.sub (hGm.comp measurable_fst)
  have hΨi : Integrable Ψ (μ ⊗ₘ κ) := hΦ.sub hGi
  -- the sign `σ` of `Ψ`, less its mean over `y`
  set σ : α × β → ℝ := fun z ↦ if 0 ≤ Ψ z then 1 else -1 with hσ
  have hσm : Measurable σ :=
    Measurable.ite (measurableSet_le measurable_const hΨm) measurable_const measurable_const
  have hσ1 : ∀ z, |σ z| ≤ 1 := fun z ↦ by
    simp only [hσ]
    split_ifs <;> simp
  have hσΨ : ∀ z, σ z * Ψ z = |Ψ z| := fun z ↦ by
    simp only [hσ]
    split_ifs with h1
    · rw [one_mul, abs_of_nonneg h1]
    · rw [neg_one_mul, abs_of_neg (not_le.1 h1)]
  have hσi : ∀ x, Integrable (fun y ↦ σ (x, y)) (κ x) := fun x ↦
    .of_bound (hσm.comp measurable_prodMk_left).aestronglyMeasurable 1
      (Eventually.of_forall fun y ↦ hσ1 _)
  set m : α → ℝ := fun x ↦ ∫ y, σ (x, y) ∂κ x with hm
  have hmm : Measurable m := (hσm.stronglyMeasurable.integral_kernel_prod_right').measurable
  have hm1 : ∀ x, |m x| ≤ 1 := fun x ↦ by
    have h1 := norm_integral_le_of_norm_le_const (μ := κ x) (f := fun y ↦ σ (x, y)) (C := 1)
      (Eventually.of_forall fun y ↦ hσ1 _)
    simpa using h1
  have hη : IsSystemVariation κ fun x y ↦ σ (x, y) - m x := by
    refine ⟨hσm.sub (hmm.comp measurable_fst), ⟨2, fun x y ↦ ?_⟩, fun x ↦ ?_⟩
    · exact (abs_sub _ _).trans (by linarith [hσ1 (x, y), hm1 x])
    · rw [integral_sub (hσi x) (integrable_const _)]
      simp [hm]
  have h1 := h _ hη
  have h2 := hη.integral_mul_fst (μ := μ) G (hη.integrable_mul hGi)
  -- the mean over `y` of `Ψ` is zero
  have hi3 : Integrable (fun z : α × β ↦ m z.1 * Ψ z) (μ ⊗ₘ κ) :=
    hΨi.bdd_mul (hmm.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ hm1 z.1)
  have h3 : ∫ z, m z.1 * Ψ z ∂(μ ⊗ₘ κ) = 0 := by
    rw [Measure.integral_compProd hi3]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [((Measure.integrable_compProd_iff hΦm.aestronglyMeasurable).1 hΦ).1] with x hx
    simp only [Pi.zero_apply]
    rw [integral_const_mul]
    have h4 : ∫ y, Ψ (x, y) ∂κ x = 0 := by
      simp only [hΨ]
      rw [integral_sub hx (integrable_const _)]
      simp [hG]
    rw [h4, mul_zero]
  have h5 : ∫ z, |Ψ z| ∂(μ ⊗ₘ κ) = 0 := by
    have h6 : ∀ z : α × β, |Ψ z| =
        ((σ (z.1, z.2) - m z.1) * Φ z - (σ (z.1, z.2) - m z.1) * G z.1) + m z.1 * Ψ z := fun z ↦ by
      rw [← hσΨ]
      simp only [hΨ]
      ring
    have h7 : Integrable (fun z : α × β ↦
        (σ (z.1, z.2) - m z.1) * Φ z - (σ (z.1, z.2) - m z.1) * G z.1) (μ ⊗ₘ κ) :=
      (hη.integrable_mul hΦ).sub (hη.integrable_mul hGi)
    simp_rw [h6]
    rw [integral_add h7 hi3, integral_sub (hη.integrable_mul hΦ) (hη.integrable_mul hGi), h1, h2,
      h3]
    simp
  rw [integral_eq_zero_iff_of_nonneg (fun z ↦ abs_nonneg _) hΨi.abs] at h5
  filter_upwards [h5] with z hz
  exact sub_eq_zero.1 (abs_eq_zero.1 hz)

/-- **The variational equation** (Shannon 1948). For a system `κ` of finite rate and finite
fidelity, with `P = μ ⊗ₘ κ` and `f = dP / d(μ × q)`, `q` the output law, the first variation
`∫ η (log f + λ ρ) dP` is zero for every variation `η` if and only if there is a `B(x) > 0` with
`f(x, y) = B(x) e^{-λ ρ(x, y)}` almost everywhere on the set where `f > 0`. -/
theorem forall_variation_iff_exists_exp_form {ρ : α → β → ℝ} (hρ : Measurable (Function.uncurry ρ))
    (hfin : mutualInfoMeasure (μ ⊗ₘ κ) ≠ ⊤) (hi : Integrable (fun z ↦ ρ z.1 z.2) (μ ⊗ₘ κ))
    (lam : ℝ) :
    (∀ η : α → β → ℝ, IsSystemVariation κ η → ∫ z, η z.1 z.2 *
        (llr (μ ⊗ₘ κ) (μ.prod (κ ∘ₘ μ)) z + lam * ρ z.1 z.2) ∂(μ ⊗ₘ κ) = 0) ↔
      ∃ B : α → ℝ, Measurable B ∧ (∀ x, 0 < B x) ∧ ∀ᵐ z ∂(μ.prod (κ ∘ₘ μ)),
        (μ ⊗ₘ κ).rnDeriv (μ.prod (κ ∘ₘ μ)) z ≠ 0 →
          (μ ⊗ₘ κ).rnDeriv (μ.prod (κ ∘ₘ μ)) z =
            ENNReal.ofReal (B z.1 * exp (-lam * ρ z.1 z.2)) := by
  obtain ⟨hac, hll⟩ := absolutelyContinuous_and_integrable_llr_of_mutualInfoMeasure_ne_top hfin
  set P := μ ⊗ₘ κ with hP
  set M := μ.prod (κ ∘ₘ μ) with hM
  have hΦm : Measurable fun z : α × β ↦ llr P M z + lam * ρ z.1 z.2 :=
    (measurable_llr _ _).add (hρ.const_mul lam)
  have hΦi : Integrable (fun z : α × β ↦ llr P M z + lam * ρ z.1 z.2) P :=
    hll.add (hi.const_mul lam)
  -- a statement on the set where the density is positive is a statement almost everywhere for `P`
  have hae : ∀ p : α × β → Prop, (∀ᵐ z ∂P, p z) ↔ ∀ᵐ z ∂M, P.rnDeriv M z ≠ 0 → p z := fun p ↦ by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq _ _ hac]
    exact ae_withDensity_iff (Measure.measurable_rnDeriv _ _)
  constructor
  · intro h
    have h1 := ae_eq_integral_of_forall_variation hΦm hΦi h
    refine ⟨fun x ↦ exp (∫ y, (llr P M (x, y) + lam * ρ x y) ∂κ x),
      (hΦm.stronglyMeasurable.integral_kernel_prod_right').measurable.exp, fun x ↦ exp_pos _, ?_⟩
    rw [← hae]
    filter_upwards [h1, Measure.rnDeriv_pos hac, hac.ae_le (Measure.rnDeriv_lt_top P M)]
      with z h2 h3 h4
    rw [← ENNReal.ofReal_toReal h4.ne, ← exp_log (ENNReal.toReal_pos h3.ne' h4.ne), ← exp_add]
    congr 2
    rw [← h2, llr]
    ring
  · rintro ⟨B, hBm, hB0, hB⟩ η hη
    rw [← hae] at hB
    have h1 : (fun z : α × β ↦ η z.1 z.2 * (llr P M z + lam * ρ z.1 z.2)) =ᵐ[P]
        fun z ↦ η z.1 z.2 * log (B z.1) := by
      filter_upwards [hB] with z hz
      rw [llr, hz, ENNReal.toReal_ofReal (mul_pos (hB0 _) (exp_pos _)).le,
        log_mul (hB0 _).ne' (exp_pos _).ne', log_exp]
      ring
    rw [integral_congr_ae h1]
    exact hη.integral_mul_fst (fun x ↦ log (B x)) ((hη.integrable_mul hΦi).congr h1)

/-- **The variational equation for a minimizer of the Lagrangian** (Shannon 1948). If the system `κ`
minimizes the Lagrangian `I + s ∫ ρ`, `s > 0`, with a finite value, then the density `f` of its
joint law with respect to `μ × q`, `q` the output law, is `B(x) e^{-s ρ(x, y)}` almost everywhere on
the set where `f > 0`. Proof: the Lagrangian of `(1 + t η) κ` is least at `t = 0`, so its derivative
there, the first variation, is zero. -/
theorem exists_ae_rnDeriv_eq_exp_of_isMinOn {ρ : α → β → ℝ} (hρ : Measurable (Function.uncurry ρ))
    (hρ₀ : ∀ x y, 0 ≤ ρ x y) {s : ℝ} (hs : 0 < s)
    (hmin : ∀ κ' : Kernel α β, IsMarkovKernel κ' → rateLagrangian μ ρ s κ ≤ rateLagrangian μ ρ s κ')
    (hfin : rateLagrangian μ ρ s κ ≠ ⊤) :
    ∃ B : α → ℝ, Measurable B ∧ (∀ x, 0 < B x) ∧ ∀ᵐ z ∂(μ.prod (κ ∘ₘ μ)),
      (μ ⊗ₘ κ).rnDeriv (μ.prod (κ ∘ₘ μ)) z ≠ 0 →
        (μ ⊗ₘ κ).rnDeriv (μ.prod (κ ∘ₘ μ)) z = ENNReal.ofReal (B z.1 * exp (-s * ρ z.1 z.2)) := by
  obtain ⟨hI, hi⟩ := integrable_of_rateLagrangian_ne_top hρ hρ₀ hs hfin
  refine (forall_variation_iff_exists_exp_form hρ hI hi s).1 fun η hη ↦ ?_
  refine IsLocalMin.hasDerivAt_eq_zero ?_
    (hasDerivAt_rateLagrangian_variedSystem hρ₀ hs.le hI hi hη)
  obtain ⟨δ, hδ, h1⟩ := hη.exists_delta
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hδ] with t ht
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at ht
  obtain ⟨h4, -⟩ := mutualInfoMeasure_variedSystem_bounds hI (hη.const_mul t) (h1 t ht)
  obtain ⟨h5, -⟩ := integral_variedSystem (hη.const_mul t) (h1 t ht) hi
  rw [variedSystem_zero_mul]
  exact ENNReal.toReal_mono (toReal_rateLagrangian hρ₀ hs.le h4 h5).1
    (hmin _ (isMarkovKernel_variedSystem (hη.const_mul t) (h1 t ht)))

/-- **The variational equation for a system of least rate** (Shannon 1948). If the system `κ`, of
finite rate, has the least rate among the systems of its fidelity, there are a real number `λ` and a
function `B(x) > 0` such that the density `f` of the joint law with respect to `μ × q`, `q` the
output law, is `B(x) e^{-λ ρ(x, y)}` almost everywhere on the set where `f > 0`. Neither the sign of
`ρ` nor that of `λ` is restricted. Proof by Lagrange's method: a variation `η` with `∫ η ρ dP = 0`
keeps the fidelity, so `∫ η log f dP = 0`; hence the first variation of the rate is `-λ` times that
of the fidelity, for a constant `λ`. -/
theorem exists_ae_rnDeriv_eq_exp_of_mutualInfoMeasure_eq_rateAtFidelity {ρ : α → β → ℝ}
    (hρ : Measurable (Function.uncurry ρ)) (hi : Integrable (fun z ↦ ρ z.1 z.2) (μ ⊗ₘ κ))
    (hfin : mutualInfoMeasure (μ ⊗ₘ κ) ≠ ⊤)
    (hR : mutualInfoMeasure (μ ⊗ₘ κ) = rateAtFidelity μ ρ (∫ z, ρ z.1 z.2 ∂(μ ⊗ₘ κ))) :
    ∃ (lam : ℝ) (B : α → ℝ), Measurable B ∧ (∀ x, 0 < B x) ∧ ∀ᵐ z ∂(μ.prod (κ ∘ₘ μ)),
      (μ ⊗ₘ κ).rnDeriv (μ.prod (κ ∘ₘ μ)) z ≠ 0 →
        (μ ⊗ₘ κ).rnDeriv (μ.prod (κ ∘ₘ μ)) z =
          ENNReal.ofReal (B z.1 * exp (-lam * ρ z.1 z.2)) := by
  obtain ⟨-, hll⟩ := absolutelyContinuous_and_integrable_llr_of_mutualInfoMeasure_ne_top hfin
  set P := μ ⊗ₘ κ with hP
  set M := μ.prod (κ ∘ₘ μ) with hM
  -- the variations that keep the fidelity do not change the rate to first order
  have h0 : ∀ η : α → β → ℝ, IsSystemVariation κ η → ∫ z, η z.1 z.2 * ρ z.1 z.2 ∂P = 0 →
      ∫ z, η z.1 z.2 * llr P M z ∂P = 0 := fun η hη hv ↦ by
    refine IsLocalMin.hasDerivAt_eq_zero ?_ (hasDerivAt_mutualInfoMeasure_variedSystem hfin hη)
    obtain ⟨δ, hδ, h1⟩ := hη.exists_delta
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hδ] with t ht
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at ht
    obtain ⟨h4, -⟩ := mutualInfoMeasure_variedSystem_bounds hfin (hη.const_mul t) (h1 t ht)
    obtain ⟨h5, h6⟩ := integral_variedSystem (hη.const_mul t) (h1 t ht) hi
    simp_rw [mul_assoc] at h6
    rw [integral_const_mul, ← hP, hv, mul_zero, add_zero] at h6
    rw [variedSystem_zero_mul]
    refine ENNReal.toReal_mono h4 ?_
    rw [← hP, hR]
    exact iInf_le_of_le _ <| iInf_le_of_le (isMarkovKernel_variedSystem (hη.const_mul t) (h1 t ht))
      <| iInf_le_of_le h5 <| iInf_le_of_le h6 le_rfl
  -- so the first variation of the rate is a multiple of the first variation of the fidelity
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, ∀ η : α → β → ℝ, IsSystemVariation κ η →
      ∫ z, η z.1 z.2 * llr P M z ∂P + lam * ∫ z, η z.1 z.2 * ρ z.1 z.2 ∂P = 0 := by
    by_cases hex : ∃ η₀ : α → β → ℝ, IsSystemVariation κ η₀ ∧
        ∫ z, η₀ z.1 z.2 * ρ z.1 z.2 ∂P ≠ 0
    · obtain ⟨η₀, hη₀, hne⟩ := hex
      set c := ∫ z, η₀ z.1 z.2 * ρ z.1 z.2 ∂P with hc
      refine ⟨-(∫ z, η₀ z.1 z.2 * llr P M z ∂P) / c, fun η hη ↦ ?_⟩
      set r := (∫ z, η z.1 z.2 * ρ z.1 z.2 ∂P) / c with hr
      have h1 : ∀ Φ : α × β → ℝ, Integrable Φ P →
          ∫ z, (η z.1 z.2 - r * η₀ z.1 z.2) * Φ z ∂P =
            ∫ z, η z.1 z.2 * Φ z ∂P - r * ∫ z, η₀ z.1 z.2 * Φ z ∂P := fun Φ hΦ ↦ by
        rw [← integral_const_mul, ← integral_sub (hη.integrable_mul hΦ)
          ((hη₀.integrable_mul hΦ).const_mul r)]
        exact integral_congr_ae (Eventually.of_forall fun z ↦ by ring)
      have h2 := h0 _ (hη.sub (hη₀.const_mul r)) (by
        rw [h1 _ hi, ← hc, hr, div_mul_cancel₀ _ hne, sub_self])
      rw [h1 _ hll] at h2
      rw [sub_eq_zero.1 h2, hr]
      field_simp
      ring
    · push Not at hex
      exact ⟨0, fun η hη ↦ by rw [h0 η hη (hex η hη), zero_mul, add_zero]⟩
  refine ⟨lam, (forall_variation_iff_exists_exp_form hρ hfin hi lam).1 fun η hη ↦ ?_⟩
  rw [← hlam η hη, ← integral_const_mul, ← integral_add (hη.integrable_mul hll)
    ((hη.integrable_mul hi).const_mul lam)]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ by ring)

/-- **The density of a minimizer is positive.** If the system `κ` minimizes the Lagrangian
`I + s ∫ ρ`, `s > 0`, with a finite value, then the density `f` of its joint law with respect to
`μ × q`, `q` the output law, is positive almost everywhere. Proof: otherwise `f = 0` and `ρ ≤ K` on
a set `A` of measure `m > 0`. With `a(x) = q {y | (x, y) ∈ A}`, the system
`(1 - t a(x)) κ(x, dy) + t 1_A(x, y) q(dy)` has a Lagrangian larger by at most
`t (c + m log t)`, for a constant `c`, and this is negative for small `t`. -/
theorem ae_rnDeriv_ne_zero_of_isMinOn {ρ : α → β → ℝ} (hρ : Measurable (Function.uncurry ρ))
    (hρ₀ : ∀ x y, 0 ≤ ρ x y) {s : ℝ} (hs : 0 < s)
    (hmin : ∀ κ' : Kernel α β, IsMarkovKernel κ' → rateLagrangian μ ρ s κ ≤ rateLagrangian μ ρ s κ')
    (hfin : rateLagrangian μ ρ s κ ≠ ⊤) :
    ∀ᵐ z ∂(μ.prod (κ ∘ₘ μ)), (μ ⊗ₘ κ).rnDeriv (μ.prod (κ ∘ₘ μ)) z ≠ 0 := by
  obtain ⟨hI, hi⟩ := integrable_of_rateLagrangian_ne_top hρ hρ₀ hs hfin
  obtain ⟨hac, hll⟩ := absolutelyContinuous_and_integrable_llr_of_mutualInfoMeasure_ne_top hI
  have hIr := toReal_mutualInfoMeasure_eq_integral_llr hI
  set q := κ ∘ₘ μ with hq
  set P := μ ⊗ₘ κ with hP
  set M := μ.prod q with hM
  set f := P.rnDeriv M with hf
  have hfm : Measurable f := Measure.measurable_rnDeriv _ _
  have hPf : M.withDensity f = P := Measure.withDensity_rnDeriv_eq _ _ hac
  by_contra hcon
  -- a set of positive measure where the density is zero and the distance is bounded
  obtain ⟨K, hK⟩ : ∃ K : ℕ, M {z | f z = 0 ∧ ρ z.1 z.2 ≤ K} ≠ 0 := by
    by_contra hall
    push Not at hall
    refine hcon (measure_mono_null (fun z hz ↦ ?_) (measure_iUnion_null hall))
    obtain ⟨K, hK⟩ := exists_nat_ge (ρ z.1 z.2)
    exact Set.mem_iUnion.2 ⟨K, not_not.1 hz, hK⟩
  set A : Set (α × β) := {z | f z = 0 ∧ ρ z.1 z.2 ≤ K} with hA
  have hAm : MeasurableSet A :=
    (hfm (measurableSet_singleton 0)).inter (measurableSet_le hρ measurable_const)
  set m := M.real A with hm
  have hm0 : 0 < m := ENNReal.toReal_pos hK (measure_ne_top _ _)
  -- the output probability `a(x)` of the section at `x`
  set a : α → ℝ := fun x ↦ q.real (Prod.mk x ⁻¹' A) with ha
  have ham : Measurable a := (measurable_measure_prodMk_left hAm).ennreal_toReal
  have ha0 : ∀ x, 0 ≤ a x := fun x ↦ measureReal_nonneg
  have ha1 : ∀ x, a x ≤ 1 := fun x ↦ measureReal_le_one
  set g : α × β → ℝ := fun z ↦ (f z).toReal with hg
  have hgm : Measurable g := hfm.ennreal_toReal
  have hg0 : ∀ z, 0 ≤ g z := fun z ↦ ENNReal.toReal_nonneg
  have hgi : Integrable g M := Measure.integrable_toReal_rnDeriv
  have hgA : ∀ z ∈ A, g z = 0 := fun z hz ↦ by simp only [hg, hz.1, ENNReal.toReal_zero]
  have hφi : Integrable (fun z ↦ g z * log (g z)) M := (integrable_rnDeriv_mul_log_iff hac).2 hll
  have haφ : Integrable (fun z : α × β ↦ a z.1 * (g z * log (g z))) M :=
    hφi.bdd_mul (ham.comp measurable_fst).aestronglyMeasurable (c := 1)
      (Eventually.of_forall fun z ↦ by rw [Real.norm_of_nonneg (ha0 _)]; exact ha1 _)
  -- the inequality of minimality for the system that moves the mass `t` onto the set
  have key : ∀ t : ℝ, 0 < t → t < 1 →
      0 ≤ -(∫ z, a z.1 * (g z * log (g z)) ∂M) + s * K * m + m * log t := by
    intro t ht0 ht1
    have hb0 : ∀ x, 0 < 1 - t * a x := fun x ↦ by nlinarith [ha0 x, ha1 x]
    have hbm : Measurable fun x ↦ 1 - t * a x := (ham.const_mul t).const_sub 1
    have hd1 : Measurable (Function.uncurry fun (x : α) (_ : β) ↦ ENNReal.ofReal (1 - t * a x)) :=
      (hbm.comp measurable_fst).ennreal_ofReal
    have hd2 : Measurable (Function.uncurry fun (x : α) (y : β) ↦
        A.indicator (fun _ ↦ ENNReal.ofReal t) (x, y)) := measurable_const.indicator hAm
    have hs1 : IsSFiniteKernel (κ.withDensity fun x _ ↦ ENNReal.ofReal (1 - t * a x)) :=
      Kernel.IsSFiniteKernel.withDensity _ fun _ _ ↦ ENNReal.ofReal_ne_top
    have hs2 : IsSFiniteKernel ((Kernel.const α q).withDensity fun x y ↦
        A.indicator (fun _ ↦ ENNReal.ofReal t) (x, y)) :=
      Kernel.IsSFiniteKernel.withDensity _ fun x y ↦ by
        by_cases h : (x, y) ∈ A
        · rw [Set.indicator_of_mem h]; exact ENNReal.ofReal_ne_top
        · rw [Set.indicator_of_notMem h]; exact ENNReal.zero_ne_top
    set κt : Kernel α β := κ.withDensity (fun x _ ↦ ENNReal.ofReal (1 - t * a x)) +
      (Kernel.const α q).withDensity fun x y ↦ A.indicator (fun _ ↦ ENNReal.ofReal t) (x, y)
      with hκt
    have hκtp : IsMarkovKernel κt := by
      refine ⟨fun x ↦ ⟨?_⟩⟩
      have h1 : ∫⁻ y, A.indicator (fun _ ↦ ENNReal.ofReal t) (x, y) ∂q =
          ENNReal.ofReal t * ENNReal.ofReal (a x) := by
        have h2 : ∀ y, A.indicator (fun _ ↦ ENNReal.ofReal t) (x, y) =
            (Prod.mk x ⁻¹' A).indicator (fun _ ↦ ENNReal.ofReal t) y := fun y ↦ rfl
        simp_rw [h2]
        rw [lintegral_indicator (measurable_prodMk_left hAm), setLIntegral_const, ha,
          ofReal_measureReal]
      rw [hκt, add_apply, add_apply, Kernel.withDensity_apply' _ hd1,
        Kernel.withDensity_apply' _ hd2, setLIntegral_univ, setLIntegral_univ, Kernel.const_apply,
        h1, lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_mul ht0.le,
        ← ENNReal.ofReal_add (hb0 x).le (mul_nonneg ht0.le (ha0 x)), sub_add_cancel,
        ENNReal.ofReal_one]
    -- its joint law
    have hPt : μ ⊗ₘ κt = P.withDensity (fun z ↦ ENNReal.ofReal (1 - t * a z.1)) +
        M.withDensity (A.indicator fun _ ↦ ENNReal.ofReal t) := by
      rw [hκt, Measure.compProd_add_right, Measure.compProd_withDensity hd1,
        Measure.compProd_withDensity hd2, Measure.compProd_const]
    set gt : α × β → ℝ := fun z ↦ (1 - t * a z.1) * g z + A.indicator (fun _ ↦ t) z with hgt
    have hgt0 : ∀ z, 0 ≤ gt z := fun z ↦
      add_nonneg (mul_nonneg (hb0 _).le (hg0 z)) (Set.indicator_nonneg (fun _ _ ↦ ht0.le) z)
    have hgtm : Measurable gt :=
      ((hbm.comp measurable_fst).mul hgm).add (measurable_const.indicator hAm)
    have hPt' : μ ⊗ₘ κt = M.withDensity fun z ↦ ENNReal.ofReal (gt z) := by
      have h1 : Measurable fun z : α × β ↦ ENNReal.ofReal (1 - t * a z.1) := hd1
      rw [hPt, ← hPf, ← withDensity_mul _ hfm h1,
        ← withDensity_add_left (hfm.mul h1)]
      refine withDensity_congr_ae ?_
      filter_upwards [Measure.rnDeriv_lt_top P M] with z hz
      have h2 : A.indicator (fun _ ↦ ENNReal.ofReal t) z =
          ENNReal.ofReal (A.indicator (fun _ ↦ t) z) := by
        by_cases h : z ∈ A
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, ENNReal.ofReal_zero]
      rw [Pi.add_apply, Pi.mul_apply, h2, hgt,
        ENNReal.ofReal_add (mul_nonneg (hb0 _).le (hg0 z))
          (Set.indicator_nonneg (fun _ _ ↦ ht0.le) z), ENNReal.ofReal_mul (hb0 _).le, hg,
        ENNReal.ofReal_toReal hz.ne, mul_comm]
    -- its divergence from `μ × q`
    have hPtac : μ ⊗ₘ κt ≪ M := hPt' ▸ withDensity_absolutelyContinuous _ _
    have hrn : (fun z ↦ ((μ ⊗ₘ κt).rnDeriv M z).toReal * log ((μ ⊗ₘ κt).rnDeriv M z).toReal)
        =ᵐ[M] fun z ↦ gt z * log (gt z) := by
      have h1 : (μ ⊗ₘ κt).rnDeriv M =ᵐ[M] fun z ↦ ENNReal.ofReal (gt z) := by
        rw [hPt']
        exact Measure.rnDeriv_withDensity _ hgtm.ennreal_ofReal
      filter_upwards [h1] with z hz
      rw [hz, ENNReal.toReal_ofReal (hgt0 z)]
    have hform : ∀ z, gt z * log (gt z) = (g z * log (g z) - t * (a z.1 * (g z * log (g z)))) +
        ((1 - t * a z.1) * log (1 - t * a z.1)) * g z + A.indicator (fun _ ↦ t * log t) z := by
      intro z
      by_cases h : z ∈ A
      · simp only [hgt, hgA z h, Set.indicator_of_mem h]
        simp
      · simp only [hgt, Set.indicator_of_notMem h, add_zero]
        rcases (hg0 z).eq_or_lt with h1 | h1
        · rw [← h1]; simp
        · rw [log_mul (hb0 _).ne' h1.ne']
          ring
    have hlogb : ∀ x, (1 - t * a x) * log (1 - t * a x) ≤ 0 := fun x ↦
      mul_nonpos_of_nonneg_of_nonpos (hb0 x).le (log_nonpos (hb0 x).le (by
        have := mul_nonneg ht0.le (ha0 x); linarith))
    have hbi : Integrable (fun z : α × β ↦ ((1 - t * a z.1) * log (1 - t * a z.1)) * g z) M := by
      refine hgi.bdd_mul (c := 1) ((hbm.mul hbm.log).comp measurable_fst).aestronglyMeasurable
        (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonpos (hlogb _)]
      have h1 := klFun_nonneg (hb0 z.1).le
      rw [klFun_apply] at h1
      have h2 := hb0 z.1
      linarith
    have hAi : Integrable (A.indicator fun _ ↦ t * log t) M :=
      (integrable_const _).indicator hAm
    have h1i : Integrable (fun z : α × β ↦ g z * log (g z) - t * (a z.1 * (g z * log (g z)))) M :=
      hφi.sub (haφ.const_mul t)
    have hgti : Integrable (fun z ↦ gt z * log (gt z)) M := by
      simp_rw [hform]
      exact (h1i.add hbi).add hAi
    have hllt : Integrable (llr (μ ⊗ₘ κt) M) (μ ⊗ₘ κt) :=
      (integrable_rnDeriv_mul_log_iff hPtac).1 (hgti.congr hrn.symm)
    have hD : klDiv (μ ⊗ₘ κt) M ≠ ⊤ := klDiv_ne_top hPtac hllt
    have hD' : (klDiv (μ ⊗ₘ κt) M).toReal ≤ ∫ z, g z * log (g z) ∂M -
        t * ∫ z, a z.1 * (g z * log (g z)) ∂M + m * (t * log t) := by
      rw [toReal_klDiv_of_measure_eq hPtac (by simp), ← integral_rnDeriv_mul_log hPtac,
        integral_congr_ae hrn]
      simp_rw [hform]
      have h2 : Integrable (fun z : α × β ↦ g z * log (g z) - t * (a z.1 * (g z * log (g z))) +
          ((1 - t * a z.1) * log (1 - t * a z.1)) * g z) M := h1i.add hbi
      rw [integral_add h2 hAi, integral_add h1i hbi, integral_sub hφi (haφ.const_mul t),
        integral_const_mul, integral_indicator_const _ hAm, smul_eq_mul]
      have h3 : ∫ z : α × β, ((1 - t * a z.1) * log (1 - t * a z.1)) * g z ∂M ≤ 0 :=
        integral_nonpos fun z ↦ mul_nonpos_of_nonpos_of_nonneg (hlogb _) (hg0 z)
      linarith
    -- its fidelity
    have hρm : Measurable fun z : α × β ↦ ENNReal.ofReal (ρ z.1 z.2) := hρ.ennreal_ofReal
    have hE : ∫⁻ z, ENNReal.ofReal (ρ z.1 z.2) ∂(μ ⊗ₘ κt) ≤
        ∫⁻ z, ENNReal.ofReal (ρ z.1 z.2) ∂P + ENNReal.ofReal (t * K * m) := by
      have hd1' : Measurable fun z : α × β ↦ ENNReal.ofReal (1 - t * a z.1) := hd1
      have hd2' : Measurable (A.indicator fun _ ↦ ENNReal.ofReal t) := hd2
      rw [hPt, lintegral_add_measure]
      refine add_le_add ?_ ?_
      · rw [lintegral_withDensity_eq_lintegral_mul _ hd1' hρm]
        refine lintegral_mono fun z ↦ ?_
        rw [Pi.mul_apply]
        refine mul_le_of_le_one_left zero_le ?_
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by have := mul_nonneg ht0.le (ha0 z.1); linarith)
      · rw [lintegral_withDensity_eq_lintegral_mul _ hd2' hρm]
        calc _ ≤ ∫⁻ z, A.indicator (fun _ ↦ ENNReal.ofReal (t * K)) z ∂M := by
              refine lintegral_mono fun z ↦ ?_
              by_cases h : z ∈ A
              · rw [Pi.mul_apply, Set.indicator_of_mem h, Set.indicator_of_mem h,
                  ENNReal.ofReal_mul ht0.le]
                gcongr
                exact h.2
              · rw [Pi.mul_apply, Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]
          _ = ENNReal.ofReal (t * K * m) := by
              rw [lintegral_indicator hAm, setLIntegral_const,
                ENNReal.ofReal_mul (mul_nonneg ht0.le K.cast_nonneg), hm, ofReal_measureReal]
    -- minimality
    have hEP : ∫⁻ z, ENNReal.ofReal (ρ z.1 z.2) ∂P ≠ ⊤ := hi.lintegral_lt_top.ne
    have hle : mutualInfoMeasure P ≤ klDiv (μ ⊗ₘ κt) M + ENNReal.ofReal (s * (t * K * m)) := by
      have h1 := hmin κt hκtp
      rw [rateLagrangian, rateLagrangian] at h1
      have h2 : mutualInfoMeasure (μ ⊗ₘ κt) ≤ klDiv (μ ⊗ₘ κt) M := by
        have h3 := mutualInfoMeasure_le_klDiv_prod (μ ⊗ₘ κt) q
        rwa [Measure.fst_compProd] at h3
      have h4 : ENNReal.ofReal s * ∫⁻ z, ENNReal.ofReal (ρ z.1 z.2) ∂P ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEP
      refine ENNReal.le_of_add_le_add_right h4 ?_
      calc _ ≤ _ := h1
        _ ≤ klDiv (μ ⊗ₘ κt) M + ENNReal.ofReal s *
            (∫⁻ z, ENNReal.ofReal (ρ z.1 z.2) ∂P + ENNReal.ofReal (t * K * m)) := by gcongr
        _ = _ := by rw [mul_add, ← ENNReal.ofReal_mul hs.le]; ring
    have hle' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hD, ENNReal.ofReal_ne_top⟩) hle
    rw [ENNReal.toReal_add hD ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity), hIr,
      ← integral_rnDeriv_mul_log hac] at hle'
    have h5 : 0 ≤ t * (-(∫ z, a z.1 * (g z * log (g z)) ∂M) + s * K * m + m * log t) := by
      linarith
    exact nonneg_of_mul_nonneg_right h5 ht0
  -- a small `t` contradicts it
  set c := -(∫ z, a z.1 * (g z * log (g z)) ∂M) + s * K * m with hc
  have h1 : -((|c| + 1) / m) < 0 := neg_neg_of_pos (by positivity)
  have h2 := key (exp (-((|c| + 1) / m))) (exp_pos _) (exp_lt_one_iff.2 h1)
  rw [log_exp, mul_neg, mul_div_cancel₀ _ hm0.ne'] at h2
  linarith [le_abs_self c]

/-- A density of a probability measure with respect to itself is `1` almost everywhere. -/
private theorem ae_eq_one_of_withDensity_eq {γ : Type*} [MeasurableSpace γ] {ν : Measure γ}
    [IsProbabilityMeasure ν] {g : γ → ℝ} (hg : IsProbDensity g ν)
    (h : ν = ν.withDensity fun x ↦ ENNReal.ofReal (g x)) : ∀ᵐ x ∂ν, g x = 1 := by
  have h' : ν.withDensity (fun _ ↦ (1 : ℝ≥0∞)) = ν.withDensity fun x ↦ ENNReal.ofReal (g x) := by
    rw [← h]; exact withDensity_one
  have h1 := (withDensity_eq_iff aemeasurable_const hg.2.1.aemeasurable.ennreal_ofReal
    (by simp)).1 h'
  filter_upwards [h1] with x hx
  rw [← ENNReal.toReal_ofReal (hg.1 x), ← hx, ENNReal.toReal_one]

/-- **The two normalizations.** If the joint law of the system `κ` has the density `j(x, y)` with
respect to `μ × q`, then `∫ j(x, y) q(dy) = 1` for `μ`-almost every `x`; and if `q` is the output
law, `∫ j(x, y) μ(dx) = 1` for `q`-almost every `y`. These are the two marginals of the joint
law. -/
theorem normalization_of_compProd_eq_withDensity {q : Measure β} [IsProbabilityMeasure q]
    {j : α × β → ℝ} (hj : Measurable j) (hj0 : ∀ z, 0 ≤ j z)
    (h : μ ⊗ₘ κ = (μ.prod q).withDensity fun z ↦ ENNReal.ofReal (j z)) :
    (∀ᵐ x ∂μ, ∫ y, j (x, y) ∂q = 1) ∧ (κ ∘ₘ μ = q → ∀ᵐ y ∂q, ∫ x, j (x, y) ∂μ = 1) := by
  have h1 : ∫⁻ z, ENNReal.ofReal (j z) ∂(μ.prod q) = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← h, measure_univ]
  have hjd : IsProbDensity j (μ.prod q) := by
    refine ⟨hj0, (lintegral_ofReal_ne_top_iff_integrable hj.aestronglyMeasurable
      (Eventually.of_forall hj0)).1 (by rw [h1]; exact ENNReal.one_ne_top), ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hj0) hj.aestronglyMeasurable, h1,
      ENNReal.toReal_one]
  refine ⟨ae_eq_one_of_withDensity_eq hjd.densityFst ?_, fun hq ↦
    ae_eq_one_of_withDensity_eq hjd.densitySnd ?_⟩
  · have h2 := fst_withDensity_ofReal hjd
    rwa [← h, Measure.fst_compProd] at h2
  · have h2 := snd_withDensity_ofReal hjd
    rwa [← h, Measure.snd_compProd, hq] at h2

/-- **The form of the systems of least rate, by the first variation** (Shannon 1948). For a source
law `μ`, a measurable distance `ρ ≥ 0` and a multiplier `s > 0`, let the system `κ`, of output law
`q = κ ∘ₘ μ`, minimize the Lagrangian with a finite value. Then there is a measurable `B > 0` such
that the joint law has the density `B(x) e^{-s ρ(x, y)}` with respect to `μ × q`,
`B(x) ∫ e^{-s ρ(x, y)} q(dy) = 1` for `μ`-almost every `x`, `∫ B(x) e^{-s ρ(x, y)} μ(dx) = 1` for
`q`-almost every `y`, and the integral, in `[0, ∞]`, is at most `1` for every `y`. Proof: the first
variation gives the form where the density is positive (`exists_ae_rnDeriv_eq_exp_of_isMinOn`),
which is almost everywhere (`ae_rnDeriv_ne_zero_of_isMinOn`), and the marginals give the
normalizations. By the first of them `B = 1 / ∫ e^{-s ρ(x, y)} q(dy)`, and the bound for every `y`,
which the marginals do not give, is that of `compProd_eq_withDensity_gibbsDensity_of_isMinOn`: a
little of the output law is moved to `y`. -/
theorem exists_exp_form_of_isMinOn {ρ : α → β → ℝ} (hρ : Measurable (Function.uncurry ρ))
    (hρ₀ : ∀ x y, 0 ≤ ρ x y) {s : ℝ} (hs : 0 < s)
    (hmin : ∀ κ' : Kernel α β, IsMarkovKernel κ' → rateLagrangian μ ρ s κ ≤ rateLagrangian μ ρ s κ')
    (hfin : rateLagrangian μ ρ s κ ≠ ⊤) :
    ∃ B : α → ℝ, Measurable B ∧ (∀ x, 0 < B x) ∧
      μ ⊗ₘ κ = (μ.prod (κ ∘ₘ μ)).withDensity
        (fun z ↦ ENNReal.ofReal (B z.1 * exp (-s * ρ z.1 z.2))) ∧
      (∀ᵐ x ∂μ, B x * ∫ y, exp (-s * ρ x y) ∂(κ ∘ₘ μ) = 1) ∧
      (∀ᵐ y ∂(κ ∘ₘ μ), ∫ x, B x * exp (-s * ρ x y) ∂μ = 1) ∧
      ∀ y, ∫⁻ x, ENNReal.ofReal (B x * exp (-s * ρ x y)) ∂μ ≤ 1 := by
  obtain ⟨hI, -⟩ := integrable_of_rateLagrangian_ne_top hρ hρ₀ hs hfin
  obtain ⟨hac, -⟩ := absolutelyContinuous_and_integrable_llr_of_mutualInfoMeasure_ne_top hI
  obtain ⟨B, hBm, hB0, hB⟩ := exists_ae_rnDeriv_eq_exp_of_isMinOn hρ hρ₀ hs hmin hfin
  have hP : μ ⊗ₘ κ = (μ.prod (κ ∘ₘ μ)).withDensity
      (fun z ↦ ENNReal.ofReal (B z.1 * exp (-s * ρ z.1 z.2))) := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq _ _ hac]
    refine withDensity_congr_ae ?_
    filter_upwards [hB, ae_rnDeriv_ne_zero_of_isMinOn hρ hρ₀ hs hmin hfin] with z h1 h2
    exact h1 h2
  obtain ⟨h1, h2⟩ := normalization_of_compProd_eq_withDensity
    (j := fun z ↦ B z.1 * exp (-s * ρ z.1 z.2))
    ((hBm.comp measurable_fst).mul (measurable_exp_neg_mul hρ))
    (fun z ↦ (mul_pos (hB0 _) (exp_pos _)).le) hP
  simp only [integral_const_mul] at h1
  refine ⟨B, hBm, hB0, hP, h1, h2 rfl, fun y ↦ ?_⟩
  refine le_of_eq_of_le (lintegral_congr_ae ?_)
    ((compProd_eq_withDensity_gibbsDensity_of_isMinOn μ hρ hρ₀ hs hmin hfin).2.2 y)
  filter_upwards [h1] with x hx
  rw [gibbsDensity, gibbsNorm, eq_inv_of_mul_eq_one_left hx]

/-- **The form of the systems of least rate, by the first variation, for a source with a density**
(Shannon 1948). For a source of density `p` with respect to a σ-finite measure `ν`, a measurable
distance `ρ ≥ 0` and a multiplier `s > 0`, let the system `κ`, of output law `q`, minimize the
Lagrangian with a finite value. Then there is a measurable `B ≥ 0` such that the joint law has the
density `B(x) e^{-s ρ(x, y)}` with respect to `ν(dx) q(dy)`: the conditional density of `x` given
`y` is `P_y(x) = B(x) e^{-s ρ(x, y)}`. Moreover `B(x) ∫ e^{-s ρ(x, y)} q(dy) = p(x)` for `ν`-almost
every `x`, `∫ B(x) e^{-s ρ(x, y)} ν(dx) = 1` for `q`-almost every `y`, and the integral, in
`[0, ∞]`, is at most `1` for every `y`. This `B` is `p` times the function of
`exists_exp_form_of_isMinOn`. -/
theorem exists_posterior_exp_form_of_isMinOn {ν : Measure α} [SigmaFinite ν] {p : α → ℝ}
    (hp : IsProbDensity p ν) {ρ : α → β → ℝ} (hρ : Measurable (Function.uncurry ρ))
    (hρ₀ : ∀ x y, 0 ≤ ρ x y) {s : ℝ} (hs : 0 < s) {κ : Kernel α β} [IsMarkovKernel κ]
    (hmin : ∀ κ' : Kernel α β, IsMarkovKernel κ' →
      rateLagrangian (ν.withDensity fun x ↦ ENNReal.ofReal (p x)) ρ s κ ≤
        rateLagrangian (ν.withDensity fun x ↦ ENNReal.ofReal (p x)) ρ s κ')
    (hfin : rateLagrangian (ν.withDensity fun x ↦ ENNReal.ofReal (p x)) ρ s κ ≠ ⊤) :
    ∃ B : α → ℝ, Measurable B ∧ (∀ x, 0 ≤ B x) ∧
      (ν.withDensity fun x ↦ ENNReal.ofReal (p x)) ⊗ₘ κ =
        (ν.prod (κ ∘ₘ ν.withDensity fun x ↦ ENNReal.ofReal (p x))).withDensity
          (fun z ↦ ENNReal.ofReal (B z.1 * exp (-s * ρ z.1 z.2))) ∧
      (∀ᵐ x ∂ν, B x * ∫ y, exp (-s * ρ x y)
        ∂(κ ∘ₘ ν.withDensity fun x ↦ ENNReal.ofReal (p x)) = p x) ∧
      (∀ᵐ y ∂(κ ∘ₘ ν.withDensity fun x ↦ ENNReal.ofReal (p x)),
        ∫ x, B x * exp (-s * ρ x y) ∂ν = 1) ∧
      ∀ y, ∫⁻ x, ENNReal.ofReal (B x * exp (-s * ρ x y)) ∂ν ≤ 1 := by
  set μ : Measure α := ν.withDensity fun x ↦ ENNReal.ofReal (p x) with hμ
  have hμp : IsProbabilityMeasure μ := hp.isProbabilityMeasure_withDensity
  obtain ⟨B, hBm, hB0, hP, hBq, hBy, hBy'⟩ := exists_exp_form_of_isMinOn hρ hρ₀ hs hmin hfin
  obtain ⟨p₀, hp₀m, hp₀, hpp₀⟩ := hp.exists_measurable
  have hμ₀ : μ = ν.withDensity fun x ↦ ENNReal.ofReal (p₀ x) :=
    withDensity_congr_ae (hpp₀.mono fun x hx ↦ by simp only [hx])
  set q := κ ∘ₘ μ with hq
  have hjm : ∀ y, Measurable fun x ↦ B x * exp (-s * ρ x y) := fun y ↦
    hBm.mul ((measurable_exp_neg_mul hρ).comp measurable_prodMk_right)
  refine ⟨fun x ↦ p₀ x * B x, hp₀m.mul hBm, fun x ↦ mul_nonneg (hp₀.1 x) (hB0 x).le,
    ?_, ?_, ?_, fun y ↦ ?_⟩
  · have hm1 : Measurable fun z : α × β ↦ ENNReal.ofReal (p₀ z.1) :=
      (hp₀m.comp measurable_fst).ennreal_ofReal
    have hm2 : Measurable fun z : α × β ↦ ENNReal.ofReal (B z.1 * exp (-s * ρ z.1 z.2)) :=
      ((hBm.comp measurable_fst).mul (measurable_exp_neg_mul hρ)).ennreal_ofReal
    rw [hP, hμ₀, prod_withDensity_left hp₀m.ennreal_ofReal, ← withDensity_mul _ hm1 hm2]
    refine withDensity_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (hp₀.1 _), mul_assoc]
  · rw [hμ₀, ae_withDensity_iff hp₀m.ennreal_ofReal] at hBq
    filter_upwards [hBq, hpp₀] with x hx hx0
    rw [hx0, mul_assoc]
    rcases (hp₀.1 x).eq_or_lt with h | h
    · rw [← h, zero_mul]
    · rw [hx (ENNReal.ofReal_pos.2 h).ne', mul_one]
  · filter_upwards [hBy] with y hy
    rw [← hy, hμ₀, integral_withDensity_ofReal hp₀m.aemeasurable hp₀.1]
    simp only [mul_assoc]
  · refine le_of_eq_of_le ?_ (hBy' y)
    rw [hμ₀, lintegral_withDensity_eq_lintegral_mul _ hp₀m.ennreal_ofReal (hjm y).ennreal_ofReal]
    refine lintegral_congr fun x ↦ ?_
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hp₀.1 x), mul_assoc]

end Variation

end InformationTheory
