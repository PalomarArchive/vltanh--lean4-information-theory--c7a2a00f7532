module

public import InformationTheory.RateDistortion.Variational
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # Existence of a system of least Lagrangian

Let the outputs be reduced to a compact set `K` by a map that does not increase the distance to
almost every message, and let the distance be continuous in the output. Then the Lagrangian
`I(μ ⊗ₘ κ) + s ∫ ρ d(μ ⊗ₘ κ)` has a minimizer. Proof: the least Lagrangian is the least value of
`W(q) = ∫ -log Z_q dμ` over the output laws `q`, with `Z_q(x) = ∫ e^{-s ρ(x, y)} q(dy)`; reducing
the outputs to `K` does not increase `W`; and `W` is lower semicontinuous (Fatou's lemma) on the
compact space of the probability measures on `K`.

## Main statements

* `InformationTheory.exists_isMinOn_rateLagrangian`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal

namespace InformationTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- **Existence of a minimizer of the Lagrangian.** Let the distance `ρ` be continuous in the
output, and let the measurable map `c` send the outputs into a compact set `K` with
`ρ(x, c(y)) ≤ ρ(x, y)` for every `y` and `μ`-almost every `x`. Then, for every `s > 0`, some system
minimizes the Lagrangian `I + s ∫ ρ`. -/
theorem exists_isMinOn_rateLagrangian [TopologicalSpace β] [TopologicalSpace.MetrizableSpace β]
    [BorelSpace β] [Nonempty β] (μ : Measure α) [IsProbabilityMeasure μ] {ρ : α → β → ℝ}
    (hρ : Measurable (Function.uncurry ρ)) (hρ₀ : ∀ x y, 0 ≤ ρ x y)
    (hcont : ∀ x, Continuous (ρ x)) {s : ℝ} (hs : 0 < s) {K : Set β} (hK : IsCompact K) {c : β → β}
    (hc : Measurable c) (hcK : ∀ y, c y ∈ K) (hcρ : ∀ᵐ x ∂μ, ∀ y, ρ x (c y) ≤ ρ x y) :
    ∃ κ : Kernel α β, IsMarkovKernel κ ∧
      ∀ κ' : Kernel α β, IsMarkovKernel κ' → rateLagrangian μ ρ s κ ≤ rateLagrangian μ ρ s κ' := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : Nonempty K := ⟨⟨c (Classical.arbitrary β), hcK _⟩⟩
  have : Nonempty (ProbabilityMeasure K) :=
    ⟨⟨Measure.dirac (Classical.arbitrary K), inferInstance⟩⟩
  have : TopologicalSpace.SeparableSpace K := by
    let : MetricSpace K := TopologicalSpace.metrizableSpaceMetric K
    infer_instance
  have : FirstCountableTopology (ProbabilityMeasure K) := by
    let : MetricSpace (ProbabilityMeasure K) := TopologicalSpace.metrizableSpaceMetric _
    infer_instance
  set ρK : α → K → ℝ := fun x y ↦ ρ x y with hρK
  have hρKm : Measurable (Function.uncurry ρK) :=
    hρ.comp (measurable_fst.prodMk (measurable_subtypeVal.comp measurable_snd))
  have hρK₀ : ∀ x y, 0 ≤ ρK x y := fun x y ↦ hρ₀ _ _
  -- `W` is lower semicontinuous on the probability measures on `K`
  have hlsc : LowerSemicontinuous fun q : ProbabilityMeasure K ↦
      gibbsValue μ ρK s (q : Measure K) := by
    refine lowerSemicontinuous_iff_le_liminf.2 fun q ↦ ?_
    have hlim : ∀ x, Tendsto (fun q' : ProbabilityMeasure K ↦
        ENNReal.ofReal (-log (gibbsNorm ρK s (q' : Measure K) x))) (𝓝 q)
        (𝓝 (ENNReal.ofReal (-log (gibbsNorm ρK s (q : Measure K) x)))) := fun x ↦ by
      have hcx : Continuous fun y : K ↦ exp (-s * ρK x y) := by
        have : Continuous fun y : K ↦ ρ x y := (hcont x).comp continuous_subtypeVal
        exact continuous_exp.comp (continuous_const.mul this)
      have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
        (tendsto_id (α := ProbabilityMeasure K) (x := 𝓝 q)))
          (BoundedContinuousFunction.mkOfCompact ⟨_, hcx⟩)
      have h2 : Tendsto (fun q' : ProbabilityMeasure K ↦ gibbsNorm ρK s (q' : Measure K) x) (𝓝 q)
          (𝓝 (gibbsNorm ρK s (q : Measure K) x)) := h1
      exact ENNReal.tendsto_ofReal
        ((h2.log (gibbsNorm_pos hρKm hρK₀ hs (q : Measure K) x).ne').neg)
    calc gibbsValue μ ρK s (q : Measure K)
        = ∫⁻ x, liminf (fun q' : ProbabilityMeasure K ↦
            ENNReal.ofReal (-log (gibbsNorm ρK s (q' : Measure K) x))) (𝓝 q) ∂μ :=
          lintegral_congr fun x ↦ (hlim x).liminf_eq.symm
      _ ≤ _ := lintegral_liminf_le fun q' ↦
          (measurable_gibbsNorm hρKm (q' : Measure K)).log.neg.ennreal_ofReal
  obtain ⟨q, -, hq⟩ := (hlsc.lowerSemicontinuousOn Set.univ).exists_isMinOn Set.univ_nonempty
    isCompact_univ
  have hqmin : ∀ q' : ProbabilityMeasure K,
      gibbsValue μ ρK s (q : Measure K) ≤ gibbsValue μ ρK s (q' : Measure K) := fun q' ↦
    hq (Set.mem_univ q')
  -- the law on `β`
  have hexpm : ∀ x, Measurable fun y ↦ exp (-s * ρ x y) := fun x ↦
    (measurable_exp_neg_mul hρ).comp measurable_prodMk_left
  set r : Measure β := (q : Measure K).map Subtype.val with hr
  have hrp : IsProbabilityMeasure r := by rw [hr]; infer_instance
  have hWr : gibbsValue μ ρ s r = gibbsValue μ ρK s (q : Measure K) := by
    refine lintegral_congr fun x ↦ ?_
    have : gibbsNorm ρ s r x = gibbsNorm ρK s (q : Measure K) x :=
      integral_map measurable_subtypeVal.aemeasurable (hexpm x).aestronglyMeasurable
    rw [this]
  refine ⟨gibbsSystem ρ s r, isMarkovKernel_gibbsSystem hρ hρ₀ hs r, fun κ' hκ' ↦ ?_⟩
  set q' := κ' ∘ₘ μ with hq'
  have hq'p : IsProbabilityMeasure q' := by rw [hq']; infer_instance
  -- the reduction of the output law of `κ'` to `K`
  set cK : β → K := fun y ↦ ⟨c y, hcK y⟩ with hcKdef
  have hcKm : Measurable cK := hc.subtype_mk
  calc rateLagrangian μ ρ s (gibbsSystem ρ s r) ≤ gibbsValue μ ρ s r :=
        rateLagrangian_gibbsSystem_le hρ hρ₀ hs r
    _ = gibbsValue μ ρK s (q : Measure K) := hWr
    _ ≤ gibbsValue μ ρK s (q'.map cK) :=
        hqmin ⟨q'.map cK, inferInstance⟩
    _ ≤ gibbsValue μ ρ s q' := by
        refine lintegral_mono_ae (hcρ.mono fun x hx ↦ ENNReal.ofReal_le_ofReal ?_)
        refine neg_le_neg (log_le_log (gibbsNorm_pos hρ hρ₀ hs q' x) ?_)
        have h1 : gibbsNorm ρK s (q'.map cK) x = ∫ y, exp (-s * ρ x (c y)) ∂q' :=
          integral_map hcKm.aemeasurable
            ((hexpm x).comp measurable_subtypeVal).aestronglyMeasurable
        rw [h1]
        refine integral_mono (integrable_exp_neg_mul hρ hρ₀ hs q' x) ?_ fun y ↦ ?_
        · refine .of_bound ((hexpm x).comp hc).aestronglyMeasurable 1
            (Eventually.of_forall fun y ↦ ?_)
          rw [Real.norm_of_nonneg (exp_pos _).le]
          exact exp_neg_mul_le_one hρ₀ hs x (c y)
        · exact exp_le_exp.2 (by nlinarith [hx y])
    _ ≤ rateLagrangian μ ρ s κ' := by
        rw [rateLagrangian_eq_klDiv_add_gibbsValue hρ hρ₀ hs κ']
        exact le_add_self

end InformationTheory
