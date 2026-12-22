module

public import InformationTheory.MutualInfo.DataProcessing
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! # The mutual information of independent inputs

Let `x₁` and `x₂` be the inputs of a system and `y` its output. The divergence of the law of
`((x₁, x₂), y)` from the law in which the three are independent is `I(x₁; y) + I((x₁, y); x₂)`: the
chain rule for the divergence, the law of `((x₁, y), x₂)` being that of `(x₁, y)` followed by the
conditional law of `x₂`. When `x₁` and `x₂` are independent, this divergence is `I((x₁, x₂); y)`.
For an output `y = (y₁, y₂)`, dropping `y₂` from the first term and `(x₁, y₁)` from the second does
not increase them, so that `I(x₁; y₁) + I(x₂; y₂) ≤ I((x₁, x₂); (y₁, y₂))`. No density and no
finiteness is needed.

## Main statements

* `InformationTheory.klDiv_prod_prod_eq_mutualInfoMeasure_add`: the chain rule.
* `InformationTheory.mutualInfoMeasure_add_le_of_fst_eq_prod`: independent inputs.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace InformationTheory

variable {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [MeasurableSpace δ]

/-- The measurable bijection `((x₁, x₂), y) ↦ ((x₁, y), x₂)`. -/
private def prodRightComm : (α × β) × γ ≃ᵐ (α × γ) × β where
  toFun z := ((z.1.1, z.2), z.1.2)
  invFun z := ((z.1.1, z.2), z.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by dsimp; fun_prop
  measurable_invFun := by dsimp; fun_prop

private theorem map_prodRightComm_prod_prod (μ : Measure α) (ν : Measure β) (τ : Measure γ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure τ] :
    ((μ.prod ν).prod τ).map prodRightComm = (μ.prod τ).prod ν := by
  refine Measure.ext_prod₃' fun {s t u} hs ht hu ↦ ?_
  have h : (prodRightComm : (α × β) × γ ≃ᵐ (α × γ) × β) ⁻¹' ((s ×ˢ t) ×ˢ u) = (s ×ˢ u) ×ˢ t := by
    ext z
    simp only [prodRightComm, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Set.mem_preimage,
      Set.mem_prod]
    tauto
  rw [Measure.map_apply prodRightComm.measurable ((hs.prod ht).prod hu), h]
  simp only [Measure.prod_prod]
  ring

/-- **Chain rule.** The divergence of the law of `((x₁, x₂), y)` from the law in which `x₁`, `x₂`
and `y` are independent, with the same marginals, is `I(x₁; y) + I((x₁, y); x₂)`. -/
theorem klDiv_prod_prod_eq_mutualInfoMeasure_add [StandardBorelSpace β]
    (P : Measure ((α × β) × γ)) [IsProbabilityMeasure P] :
    klDiv P ((P.fst.fst.prod P.fst.snd).prod P.snd) =
      mutualInfoMeasure (P.map fun z ↦ (z.1.1, z.2)) +
        mutualInfoMeasure (P.map fun z ↦ ((z.1.1, z.2), z.1.2)) := by
  have : Nonempty β := (nonempty_of_isProbabilityMeasure P).map fun z ↦ z.1.2
  have hT : Measurable fun z : (α × β) × γ ↦ ((z.1.1, z.2), z.1.2) := by fun_prop
  have hU : Measurable fun z : (α × β) × γ ↦ (z.1.1, z.2) := by fun_prop
  set T := P.map fun z ↦ ((z.1.1, z.2), z.1.2) with hTdef
  have hTp : IsProbabilityMeasure T :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  have h1 : T.fst = P.map fun z ↦ (z.1.1, z.2) := by
    rw [Measure.fst, hTdef, Measure.map_map measurable_fst hT]; rfl
  have h2 : T.snd = P.fst.snd := by
    rw [Measure.snd, hTdef, Measure.map_map measurable_snd hT, Measure.snd, Measure.fst,
      Measure.map_map measurable_snd measurable_fst]
    rfl
  have h3 : (P.map fun z ↦ (z.1.1, z.2)).fst = P.fst.fst := by
    rw [Measure.fst, Measure.map_map measurable_fst hU, Measure.fst, Measure.fst,
      Measure.map_map measurable_fst measurable_fst]
    rfl
  have h4 : (P.map fun z ↦ (z.1.1, z.2)).snd = P.snd := by
    rw [Measure.snd, Measure.map_map measurable_snd hU]; rfl
  have h5 : P.map prodRightComm = T := rfl
  rw [← klDiv_map_measurableEquiv prodRightComm, map_prodRightComm_prod_prod, h5]
  calc klDiv T ((P.fst.fst.prod P.snd).prod P.fst.snd)
      = klDiv (T.fst ⊗ₘ T.condKernel)
          ((P.fst.fst.prod P.snd) ⊗ₘ Kernel.const _ P.fst.snd) := by
        rw [T.disintegrate T.condKernel, Measure.compProd_const]
    _ = klDiv T.fst (P.fst.fst.prod P.snd) + klDiv T (T.fst.prod T.snd) := by
        rw [klDiv_compProd_eq_add, T.disintegrate T.condKernel, Measure.compProd_const, h2]
    _ = _ := by rw [mutualInfoMeasure, mutualInfoMeasure, h3, h4, h1]

/-- **Independent inputs.** If the inputs `x₁` and `x₂` are independent, of laws `μ` and `ν`, then
`I(x₁; y₁) + I(x₂; y₂) ≤ I((x₁, x₂); (y₁, y₂))`, whatever the dependence of the outputs. Proof:
the right side is `I(x₁; (y₁, y₂)) + I((x₁, (y₁, y₂)); x₂)` by the chain rule, and dropping
variables does not increase the mutual information. -/
theorem mutualInfoMeasure_add_le_of_fst_eq_prod [StandardBorelSpace β]
    (P : Measure ((α × β) × (γ × δ))) [IsProbabilityMeasure P] {μ : Measure α} {ν : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : P.fst = μ.prod ν) :
    mutualInfoMeasure (P.map fun z ↦ (z.1.1, z.2.1)) +
        mutualInfoMeasure (P.map fun z ↦ (z.1.2, z.2.2)) ≤ mutualInfoMeasure P := by
  have hT : Measurable fun z : (α × β) × (γ × δ) ↦ ((z.1.1, z.2), z.1.2) := by fun_prop
  have hU : Measurable fun z : (α × β) × (γ × δ) ↦ (z.1.1, z.2) := by fun_prop
  have hTp : IsProbabilityMeasure (P.map fun z ↦ ((z.1.1, z.2), z.1.2)) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  have hUp : IsProbabilityMeasure (P.map fun z ↦ (z.1.1, z.2)) :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).2 inferInstance
  have hI : mutualInfoMeasure P = klDiv P ((P.fst.fst.prod P.fst.snd).prod P.snd) := by
    rw [mutualInfoMeasure, h, Measure.fst_prod, Measure.snd_prod]
  rw [hI, klDiv_prod_prod_eq_mutualInfoMeasure_add]
  refine add_le_add ?_ ?_
  · have h1 := mutualInfoMeasure_map_prodMap_le (P.map fun z ↦ (z.1.1, z.2))
      (measurable_id (α := α)) (measurable_fst (α := γ) (β := δ))
    rwa [Measure.map_map (measurable_id.prodMap measurable_fst) hU] at h1
  · have hs : Measurable fun w : α × (γ × δ) ↦ w.2.2 := by fun_prop
    have h1 := mutualInfoMeasure_map_prodMap_le (P.map fun z ↦ ((z.1.1, z.2), z.1.2))
      hs (measurable_id (α := β))
    rw [← mutualInfoMeasure_map_swap, Measure.map_map (hs.prodMap measurable_id) hT,
      Measure.map_map measurable_swap ((hs.prodMap measurable_id).comp hT)] at h1
    exact h1

end InformationTheory
