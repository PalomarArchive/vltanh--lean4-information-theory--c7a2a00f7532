module

public import InformationTheory.MutualInfo.Basic

/-! # Mutual information as a supremum over finite partitions

A finite measurable partition of `α` into `k` cells is a measurable map `f : α → Fin k`, the cell
of index `i` being `f⁻¹ {i}` (possibly empty). For partitions `f` of `α` and `g` of `β`, the joint
law `P` of `(x, y)` gives the cells `f⁻¹ {i} × g⁻¹ {j}` the probabilities `P(Xᵢ, Yⱼ)`, and the
mutual information of this finite distribution is
`∑ᵢⱼ P(Xᵢ, Yⱼ) log (P(Xᵢ, Yⱼ) / (P(Xᵢ) P(Yⱼ)))`.

Refining a partition does not decrease this sum: the step is the two-term log-sum inequality
`(d + e) log ((d + e) / (b + c)) ≤ d log (d / b) + e log (e / c)`. Any two partitions have a common
refinement, so the partitions form a directed set along which the sum increases, and its least
upper bound is the mutual information `D(P ‖ P_x × P_y)`: the theorem of Gelfand, Yaglom and Perez
(1957), and of Dobrushin (1959), on the divergence as a supremum over finite partitions, applied to
the products of partitions, which generate the product σ-algebra.

## Main definitions

* `InformationTheory.cellDist`, `InformationTheory.partitionMutualInfo`
* `InformationTheory.iSupPartitionMutualInfo`

## Main statements

* `InformationTheory.mul_log_add_div_add_le`: the two-term log-sum inequality.
* `InformationTheory.partitionMutualInfo_comp_le`: refinement does not decrease the sum.
* `InformationTheory.exists_common_refinement`
* `InformationTheory.iSupPartitionMutualInfo_eq`: the supremum is the mutual information.
-/

@[expose] public section

open MeasureTheory Real

open scoped ENNReal

namespace InformationTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The joint distribution of the cells of the partitions `f` of `α` and `g` of `β`:
`(i, j) ↦ P (f⁻¹ {i} × g⁻¹ {j})`. -/
noncomputable def cellDist (P : Measure (α × β)) {k l : ℕ} (f : α → Fin k) (g : β → Fin l) :
    Fin k × Fin l → ℝ :=
  fun ij ↦ P.real ((f ⁻¹' {ij.1}) ×ˢ (g ⁻¹' {ij.2}))

/-- The mutual information of the cells of the partitions `f` of `α` and `g` of `β`. -/
noncomputable def partitionMutualInfo (P : Measure (α × β)) {k l : ℕ} (f : α → Fin k)
    (g : β → Fin l) : ℝ :=
  mutualInfo (cellDist P f g)

/-- The least upper bound of the mutual information of the cells over all pairs of finite
measurable partitions. -/
noncomputable def iSupPartitionMutualInfo (P : Measure (α × β)) : ℝ≥0∞ :=
  ⨆ (k : ℕ) (l : ℕ) (f : α → Fin k) (g : β → Fin l) (_ : Measurable f) (_ : Measurable g),
    ENNReal.ofReal (partitionMutualInfo P f g)

/-- The mutual information of the cells is
`∑ᵢⱼ P(Xᵢ, Yⱼ) log (P(Xᵢ, Yⱼ) / (P(Xᵢ) P(Yⱼ)))`, with `P(Xᵢ)` and `P(Yⱼ)` the probabilities of
the strips `Xᵢ × β` and `α × Yⱼ`. -/
theorem partitionMutualInfo_eq_sum (P : Measure (α × β)) [IsProbabilityMeasure P] {k l : ℕ}
    {f : α → Fin k} {g : β → Fin l} (hf : Measurable f) (hg : Measurable g) :
    partitionMutualInfo P f g =
      ∑ ij, cellDist P f g ij *
        log (cellDist P f g ij / (P.real ((f ⁻¹' {ij.1}) ×ˢ Set.univ) *
          P.real (Set.univ ×ˢ (g ⁻¹' {ij.2})))) := by
  sorry

/-- The two-term log-sum inequality: for `b, c > 0` and `d, e ≥ 0`,
`(d + e) log ((d + e) / (b + c)) ≤ d log (d / b) + e log (e / c)`. -/
theorem mul_log_add_div_add_le {b c d e : ℝ} (hb : 0 < b) (hc : 0 < c) (hd : 0 ≤ d)
    (he : 0 ≤ e) :
    (d + e) * log ((d + e) / (b + c)) ≤ d * log (d / b) + e * log (e / c) := by
  sorry

/-- Refinement does not decrease the mutual information of the cells: if the partitions `f'`,
`g'` refine `φ ∘ f'`, `ψ ∘ g'`, the finer partitions give at least as large a value. -/
theorem partitionMutualInfo_comp_le (P : Measure (α × β)) [IsProbabilityMeasure P]
    {k l k' l' : ℕ} {f' : α → Fin k'} {g' : β → Fin l'} (hf' : Measurable f')
    (hg' : Measurable g') (φ : Fin k' → Fin k) (ψ : Fin l' → Fin l) :
    partitionMutualInfo P (φ ∘ f') (ψ ∘ g') ≤ partitionMutualInfo P f' g' := by
  sorry

/-- Any two finite measurable partitions have a common refinement. -/
theorem exists_common_refinement {k₁ k₂ : ℕ} {f₁ : α → Fin k₁} {f₂ : α → Fin k₂}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    ∃ (k : ℕ) (f : α → Fin k) (φ₁ : Fin k → Fin k₁) (φ₂ : Fin k → Fin k₂),
      Measurable f ∧ f₁ = φ₁ ∘ f ∧ f₂ = φ₂ ∘ f := by
  sorry

/-- **The mutual information as a supremum over partitions** (Gelfand, Yaglom and Perez 1957;
Dobrushin 1959). The least upper bound of the mutual information of the cells over all pairs of
finite measurable partitions is the mutual information of the joint law. -/
theorem iSupPartitionMutualInfo_eq (P : Measure (α × β)) [IsProbabilityMeasure P] :
    iSupPartitionMutualInfo P = mutualInfoMeasure P := by
  sorry

end InformationTheory
