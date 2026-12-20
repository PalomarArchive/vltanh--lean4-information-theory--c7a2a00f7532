module

public import InformationTheory.MutualInfo.Basic
public import Mathlib.Probability.Kernel.Composition.CompNotation
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Composition.Comp

/-! # Data processing for the mutual information

Operations applied to `x` or to `y`, whether functional or statistical, do not increase the mutual
information. A statistical operation on `y` is a Markov kernel `η` from `y` to `v`: the law of
`((x, y), v)` is `P ⊗ₘ η'`, with `η'` the kernel `(x, y) ↦ η y`, and the law of `(x, v)` its image.
For a chain `u → x → y → v` in which `x` is obtained from `u` by a kernel `κ₁`, `y` from `x` by the
channel `κ` and `v` from `y` by a kernel `κ₂`, the information between the ends is at most the
information through the channel: `I(u; v) ≤ I(x; y)`.

## Main statements

* `InformationTheory.mutualInfoMeasure_map_prodMap_le`: measurable functions of `x` and of `y`.
* `InformationTheory.mutualInfoMeasure_map_compProd_prodMkLeft_le`: a kernel applied to `y`.
* `InformationTheory.mutualInfoMeasure_compProd_comp_le`: the chain `u → x → y → v`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace InformationTheory

variable {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [MeasurableSpace δ]

/-- Measurable functions of `x` and of `y` do not increase the mutual information. -/
theorem mutualInfoMeasure_map_prodMap_le (P : Measure (α × β)) [IsProbabilityMeasure P]
    {f : α → γ} {g : β → δ} (hf : Measurable f) (hg : Measurable g) :
    mutualInfoMeasure (P.map (Prod.map f g)) ≤ mutualInfoMeasure P := by
  sorry

/-- A Markov kernel `η` applied to `y` does not increase the mutual information: if `v` is drawn
from `η y`, then `I(x; v) ≤ I(x; y)`. -/
theorem mutualInfoMeasure_map_compProd_prodMkLeft_le (P : Measure (α × β))
    [IsProbabilityMeasure P] (η : Kernel β γ) [IsMarkovKernel η] :
    mutualInfoMeasure ((P ⊗ₘ Kernel.prodMkLeft α η).map fun q ↦ (q.1.1, q.2)) ≤
      mutualInfoMeasure P := by
  sorry

/-- **Data processing.** If `x` is obtained from `u` by the kernel `κ₁`, `y` from `x` by the
channel `κ`, and `v` from `y` by the kernel `κ₂`, then `I(u; v) ≤ I(x; y)`. -/
theorem mutualInfoMeasure_compProd_comp_le {U V X Y : Type*} [MeasurableSpace U]
    [MeasurableSpace V] [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure U)
    [IsProbabilityMeasure μ] (κ₁ : Kernel U X) (κ : Kernel X Y) (κ₂ : Kernel Y V)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ] [IsMarkovKernel κ₂] :
    mutualInfoMeasure (μ ⊗ₘ (κ₂ ∘ₖ (κ ∘ₖ κ₁))) ≤ mutualInfoMeasure ((κ₁ ∘ₘ μ) ⊗ₘ κ) := by
  sorry

end InformationTheory
