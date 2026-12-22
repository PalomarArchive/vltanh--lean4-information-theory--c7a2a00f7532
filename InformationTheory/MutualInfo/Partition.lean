module

public import InformationTheory.MutualInfo.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # Mutual information as a supremum over finite partitions

A finite measurable partition of `α` into `k` cells is a measurable map `f : α → Fin k`, the cell
of index `i` being `f⁻¹ {i}` (possibly empty). For partitions `f` of `α` and `g` of `β`, the joint
law `P` of `(x, y)` gives the cells `f⁻¹ {i} × g⁻¹ {j}` the probabilities `P(Xᵢ, Yⱼ)`, and the
mutual information of this finite distribution is
`∑ᵢⱼ P(Xᵢ, Yⱼ) log (P(Xᵢ, Yⱼ) / (P(Xᵢ) P(Yⱼ)))`.

Refining a partition does not decrease this sum: the step is the two-term log-sum inequality
`(d + e) log ((d + e) / (b + c)) ≤ d log (d / b) + e log (e / c)`. Any two partitions have a common
refinement, so the partitions form a directed set along which the sum increases, and its least
upper bound is the mutual information `D(P ‖ P_x × P_y)`: the theorem of Gelfand and Yaglom (1957),
Perez (1959) and Dobrushin (1959) on the divergence as a supremum over finite partitions, applied to
the products of partitions, which generate the product σ-algebra.

## Main definitions

* `InformationTheory.cellDist`, `InformationTheory.partitionMutualInfo`
* `InformationTheory.iSupPartitionMutualInfo`

## Main statements

* `InformationTheory.mul_log_add_div_add_le`: the two-term log-sum inequality.
* `InformationTheory.partitionMutualInfo_comp_le`: refinement does not decrease the sum.
* `InformationTheory.exists_common_refinement`
* `InformationTheory.iSupPartitionMutualInfo_eq`: the supremum is the mutual information.

## Proof of the theorem on the supremum

The mutual information of the cells of `f` and `g` is that of the law of `(f(x), g(y))`, at most
that of `P` by data processing. Conversely, let `S` be the supremum, finite, and `Q = P_x × P_y`.
For every function `F` of the cells of a pair of partitions, `∫ F dP + 1 - ∫ exp F dQ ≤ S`, by
Gibbs's inequality on the cells. The finite unions of products of cells are an algebra that
generates the product σ-algebra, so that every bounded measurable `F` is a limit, almost everywhere
for `P + Q`, of uniformly bounded functions of cells, and has the same bound. For `F = n 1_A` with
`Q(A) = 0` this gives `P ≪ Q`; for `F = log r` truncated, with `r = dP/dQ`, and Fatou's lemma, it
gives `∫ (r log r + 1 - r) dQ ≤ S`.
-/

@[expose] public section

open MeasureTheory Real Filter Topology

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

/-- The integral of a function of finitely many cells is a finite sum. -/
theorem integral_comp_fintype {γ : Type*} [MeasurableSpace γ] (ν : Measure γ)
    [IsFiniteMeasure ν] {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {h : γ → ι} (hh : Measurable h) (H : ι → ℝ) :
    ∫ x, H (h x) ∂ν = ∑ i, ν.real (h ⁻¹' {i}) * H i := by
  rw [← integral_map (f := H) hh.aemeasurable (measurable_of_finite H).aestronglyMeasurable,
    integral_fintype .of_finite]
  simp only [map_measureReal_apply hh (measurableSet_singleton _), smul_eq_mul]

private theorem sum_filter_fst {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (a : ι × κ → ℝ) (i : ι) : ∑ z with z.1 = i, a z = ∑ j, a (i, j) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [hb]
  · simp

private theorem sum_filter_snd {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (a : ι × κ → ℝ) (j : κ) : ∑ z with z.2 = j, a z = ∑ i, a (i, j) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp

/-- The cells of a coarser partition `Φ ∘ h` are unions of cells of `h`. -/
private theorem measureReal_preimage_comp {Ω κ ι : Type*} [MeasurableSpace Ω] [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] [DecidableEq ι] (P : Measure Ω)
    [IsFiniteMeasure P] {h : Ω → κ} (hh : Measurable h) (Φ : κ → ι) (i : ι) :
    P.real (Φ ∘ h ⁻¹' {i}) = ∑ k with Φ k = i, P.real (h ⁻¹' {k}) := by
  rw [← measureReal_biUnion_finset]
  · congr 1
    ext x
    simp
  · intro a _ b _ hab
    exact Set.disjoint_left.2 fun x hx hx' ↦ hab (hx.symm.trans hx')
  · exact fun k _ ↦ hh (measurableSet_singleton k)

private theorem cellDist_eq (P : Measure (α × β)) {k l : ℕ} (f : α → Fin k) (g : β → Fin l)
    (z : Fin k × Fin l) : cellDist P f g z = P.real (Prod.map f g ⁻¹' {z}) := by
  rw [cellDist]
  congr 1
  ext
  simp [Prod.ext_iff]

private theorem mutualInfo_eq_sum {ι κ : Type*} [Fintype ι] [Fintype κ] {p : ι × κ → ℝ}
    (hp : ∀ z, 0 ≤ p z) :
    mutualInfo p =
      ∑ z, p z * log (p z / (marginalFst p z.1 * marginalFst (swapDist p) z.2)) := by
  have h1 : entropy (marginalFst p) = -∑ z, p z * log (marginalFst p z.1) := by
    rw [entropy, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [← Finset.sum_mul, negMulLog]
    rw [neg_mul]
    rfl
  have h2 : condEntropy (swapDist p) =
      -∑ z, p z * log (p z / marginalFst (swapDist p) z.2) := by
    rw [condEntropy, ← (Equiv.prodComm ι κ).sum_comp]
    rfl
  rw [mutualInfo, h1, h2, neg_sub_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases h0 : p z = 0
  · simp [h0]
  have h3 : marginalFst p z.1 ≠ 0 := fun h ↦
    h0 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hp (z.1, j)).1 h z.2 (Finset.mem_univ _))
  have h4 : marginalFst (swapDist p) z.2 ≠ 0 := fun h ↦
    h0 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hp (i, z.2)).1 h z.1 (Finset.mem_univ _))
  rw [log_div h0 h4, log_div h0 (mul_ne_zero h3 h4), log_mul h3 h4]
  ring

/-- The mutual information of the cells is
`∑ᵢⱼ P(Xᵢ, Yⱼ) log (P(Xᵢ, Yⱼ) / (P(Xᵢ) P(Yⱼ)))`, with `P(Xᵢ)` and `P(Yⱼ)` the probabilities of
the strips `Xᵢ × β` and `α × Yⱼ`. -/
theorem partitionMutualInfo_eq_sum (P : Measure (α × β)) [IsProbabilityMeasure P] {k l : ℕ}
    {f : α → Fin k} {g : β → Fin l} (hf : Measurable f) (hg : Measurable g) :
    partitionMutualInfo P f g =
      ∑ ij, cellDist P f g ij *
        log (cellDist P f g ij / (P.real ((f ⁻¹' {ij.1}) ×ˢ Set.univ) *
          P.real (Set.univ ×ˢ (g ⁻¹' {ij.2})))) := by
  have hh := hf.prodMap hg
  have h1 : ∀ i, marginalFst (cellDist P f g) i = P.real ((f ⁻¹' {i}) ×ˢ Set.univ) := fun i ↦ by
    have h : (f ⁻¹' {i}) ×ˢ (Set.univ : Set β) = Prod.fst ∘ Prod.map f g ⁻¹' {i} := by ext; simp
    rw [h, measureReal_preimage_comp P hh Prod.fst i]
    exact (Finset.sum_congr rfl fun j _ ↦ cellDist_eq P f g (i, j)).trans
      (sum_filter_fst (fun z ↦ P.real (Prod.map f g ⁻¹' {z})) i).symm
  have h2 : ∀ j, marginalFst (swapDist (cellDist P f g)) j =
      P.real (Set.univ ×ˢ (g ⁻¹' {j})) := fun j ↦ by
    have h : (Set.univ : Set α) ×ˢ (g ⁻¹' {j}) = Prod.snd ∘ Prod.map f g ⁻¹' {j} := by ext; simp
    rw [h, measureReal_preimage_comp P hh Prod.snd j]
    exact (Finset.sum_congr rfl fun i _ ↦ cellDist_eq P f g (i, j)).trans
      (sum_filter_snd (fun z ↦ P.real (Prod.map f g ⁻¹' {z})) j).symm
  rw [partitionMutualInfo, mutualInfo_eq_sum (p := cellDist P f g) fun _ ↦ measureReal_nonneg]
  simp only [h1, h2]

/-- The two-term log-sum inequality: for `b, c > 0` and `d, e ≥ 0`,
`(d + e) log ((d + e) / (b + c)) ≤ d log (d / b) + e log (e / c)`. -/
theorem mul_log_add_div_add_le {b c d e : ℝ} (hb : 0 < b) (hc : 0 < c) (hd : 0 ≤ d)
    (he : 0 ≤ e) :
    (d + e) * log ((d + e) / (b + c)) ≤ d * log (d / b) + e * log (e / c) := by
  have hbc : 0 < b + c := add_pos hb hc
  rcases hd.eq_or_lt with rfl | hd'
  · rcases he.eq_or_lt with rfl | he'
    · simp
    · have h : log ((0 + e) / (b + c)) ≤ log (e / c) :=
        log_le_log (by positivity) (by rw [zero_add]; gcongr; linarith)
      simpa using mul_le_mul_of_nonneg_left h he
  · have ht : 0 < (d + e) / (b + c) := by positivity
    have hs : (d + e) / (b + c) * b + (d + e) / (b + c) * c = d + e := by
      rw [← mul_add, div_mul_cancel₀ _ hbc.ne']
    -- `d log t + d - t b ≤ d log (d / b)` for every `t > 0`
    have key : ∀ x y : ℝ, 0 ≤ x → 0 < y → x * log ((d + e) / (b + c)) + x -
        (d + e) / (b + c) * y ≤ x * log (x / y) := fun x y hx hy ↦ by
      have h := negMulLog_add_mul_log_le hx (mul_pos ht hy).le
        fun h ↦ absurd h (mul_pos ht hy).ne'
      rcases hx.eq_or_lt with rfl | hx'
      · simpa using (mul_pos ht hy).le
      · rw [log_mul ht.ne' hy.ne', negMulLog] at h
        rw [log_div hx'.ne' hy.ne']
        linarith
    have h1 := key d b hd hb
    have h2 := key e c he hc
    linarith

/-- The log-sum inequality, by repeated use of its two-term case. -/
private theorem sum_mul_log_div_sum_le {ι : Type*} (t : Finset ι) {b d : ι → ℝ}
    (hb : ∀ i, 0 ≤ b i) (hd : ∀ i, 0 ≤ d i) (h : ∀ i, b i = 0 → d i = 0) :
    (∑ i ∈ t, d i) * log ((∑ i ∈ t, d i) / ∑ i ∈ t, b i) ≤
      ∑ i ∈ t, d i * log (d i / b i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    rcases (hb i).eq_or_lt with h0 | h0
    · simpa [← h0, h i h0.symm] using ih
    have hbt : 0 ≤ ∑ i ∈ t, b i := Finset.sum_nonneg fun i _ ↦ hb i
    rcases hbt.eq_or_lt with h1 | h1
    · have h2 : ∑ i ∈ t, d i = 0 := Finset.sum_eq_zero fun j hj ↦
        h j ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hb i).1 h1.symm j hj)
      rw [h2, zero_mul] at ih
      rw [h2, ← h1, add_zero, add_zero]
      linarith
    · exact (mul_log_add_div_add_le h0 h1 (hd i)
        (Finset.sum_nonneg fun i _ ↦ hd i)).trans (by gcongr)

private theorem cellDist_eq_zero (P : Measure (α × β)) [IsFiniteMeasure P] {k l : ℕ}
    (f : α → Fin k) (g : β → Fin l) (z : Fin k × Fin l)
    (hz : P.real ((f ⁻¹' {z.1}) ×ˢ (Set.univ : Set β)) *
      P.real ((Set.univ : Set α) ×ˢ (g ⁻¹' {z.2})) = 0) : cellDist P f g z = 0 := by
  refine le_antisymm ?_ measureReal_nonneg
  rcases mul_eq_zero.1 hz with h | h
  · exact h ▸ measureReal_mono (Set.prod_mono_right (Set.subset_univ _))
  · exact h ▸ measureReal_mono (Set.prod_mono_left (Set.subset_univ _))

/-- Refinement does not decrease the mutual information of the cells: if the partitions `f'`,
`g'` refine `φ ∘ f'`, `ψ ∘ g'`, the finer partitions give at least as large a value. -/
theorem partitionMutualInfo_comp_le (P : Measure (α × β)) [IsProbabilityMeasure P]
    {k l k' l' : ℕ} {f' : α → Fin k'} {g' : β → Fin l'} (hf' : Measurable f')
    (hg' : Measurable g') (φ : Fin k' → Fin k) (ψ : Fin l' → Fin l) :
    partitionMutualInfo P (φ ∘ f') (ψ ∘ g') ≤ partitionMutualInfo P f' g' := by
  have hh := hf'.prodMap hg'
  have hφ : Measurable (φ ∘ f') := (measurable_of_finite φ).comp hf'
  have hψ : Measurable (ψ ∘ g') := (measurable_of_finite ψ).comp hg'
  rw [partitionMutualInfo_eq_sum P hφ hψ, partitionMutualInfo_eq_sum P hf' hg',
    ← Finset.sum_fiberwise (s := Finset.univ) (g := Prod.map φ ψ)]
  refine Finset.sum_le_sum fun ij _ ↦ ?_
  have h1 : cellDist P (φ ∘ f') (ψ ∘ g') ij =
      ∑ z with Prod.map φ ψ z = ij, cellDist P f' g' z := by
    simp only [cellDist_eq]
    exact measureReal_preimage_comp P hh (Prod.map φ ψ) ij
  have h2 : ∀ i, P.real ((φ ∘ f' ⁻¹' {i}) ×ˢ (Set.univ : Set β)) =
      ∑ i' with φ i' = i, P.real ((f' ⁻¹' {i'}) ×ˢ (Set.univ : Set β)) := fun i ↦ by
    have h := measureReal_preimage_comp P (hf'.comp measurable_fst) φ i
    have h' : ∀ s : Set α, s ×ˢ (Set.univ : Set β) = Prod.fst ⁻¹' s := fun s ↦ by ext; simp
    simp only [h']
    exact h
  have h3 : ∀ j, P.real ((Set.univ : Set α) ×ˢ (ψ ∘ g' ⁻¹' {j})) =
      ∑ j' with ψ j' = j, P.real ((Set.univ : Set α) ×ˢ (g' ⁻¹' {j'})) := fun j ↦ by
    have h := measureReal_preimage_comp P (hg'.comp measurable_snd) ψ j
    have h' : ∀ s : Set β, (Set.univ : Set α) ×ˢ s = Prod.snd ⁻¹' s := fun s ↦ by ext; simp
    simp only [h']
    exact h
  have h4 : P.real ((φ ∘ f' ⁻¹' {ij.1}) ×ˢ (Set.univ : Set β)) *
      P.real ((Set.univ : Set α) ×ˢ (ψ ∘ g' ⁻¹' {ij.2})) =
      ∑ z with Prod.map φ ψ z = ij, P.real ((f' ⁻¹' {z.1}) ×ˢ (Set.univ : Set β)) *
        P.real ((Set.univ : Set α) ×ˢ (g' ⁻¹' {z.2})) := by
    rw [h2, h3, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext z
    simp [Prod.ext_iff]
  rw [h1, h4]
  exact sum_mul_log_div_sum_le _ (fun z ↦ mul_nonneg measureReal_nonneg measureReal_nonneg)
    (fun _ ↦ measureReal_nonneg) fun z hz ↦ cellDist_eq_zero P f' g' z hz

/-- Any two finite measurable partitions have a common refinement. -/
theorem exists_common_refinement {k₁ k₂ : ℕ} {f₁ : α → Fin k₁} {f₂ : α → Fin k₂}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    ∃ (k : ℕ) (f : α → Fin k) (φ₁ : Fin k → Fin k₁) (φ₂ : Fin k → Fin k₂),
      Measurable f ∧ f₁ = φ₁ ∘ f ∧ f₂ = φ₂ ∘ f := by
  refine ⟨k₁ * k₂, fun x ↦ finProdFinEquiv (f₁ x, f₂ x), fun k ↦ (finProdFinEquiv.symm k).1,
    fun k ↦ (finProdFinEquiv.symm k).2, (measurable_of_finite _).comp (hf₁.prodMk hf₂),
    funext fun x ↦ ?_, funext fun x ↦ ?_⟩
  · exact (congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (f₁ x, f₂ x))).symm
  · exact (congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (f₁ x, f₂ x))).symm

/-- The mutual information of the cells is at most that of the joint law. -/
theorem ofReal_partitionMutualInfo_le (P : Measure (α × β)) [IsProbabilityMeasure P] {k l : ℕ}
    {f : α → Fin k} {g : β → Fin l} (hf : Measurable f) (hg : Measurable g) :
    ENNReal.ofReal (partitionMutualInfo P f g) ≤ mutualInfoMeasure P := by
  have hh := hf.prodMap hg
  have h1 : cellDist P f g = fun z ↦ (P.map (Prod.map f g)).real {z} := by
    ext z
    rw [cellDist_eq, map_measureReal_apply hh (measurableSet_singleton z)]
  rw [partitionMutualInfo, h1, ← mutualInfoMeasure_eq_mutualInfo, mutualInfoMeasure,
    fst_map_prodMap P hf hg, snd_map_prodMap P hf hg, Measure.map_prod_map _ _ hf hg]
  exact klDiv_map_le _ _ hh

/-- The mutual information of the cells is at most the supremum over partitions. -/
theorem ofReal_partitionMutualInfo_le_iSup (P : Measure (α × β)) {k l : ℕ}
    {f : α → Fin k} {g : β → Fin l} (hf : Measurable f) (hg : Measurable g) :
    ENNReal.ofReal (partitionMutualInfo P f g) ≤ iSupPartitionMutualInfo P :=
  le_iSup_of_le k <| le_iSup_of_le l <| le_iSup_of_le f <| le_iSup_of_le g <|
    le_iSup_of_le hf <| le_iSup_of_le hg le_rfl

/-- The bound `∫ F dP + 1 - ∫ exp F d(P_x × P_y) ≤ sup`, for the supremum over partitions. -/
private def HasBound (P : Measure (α × β)) (F : α × β → ℝ) : Prop :=
  ∫ z, F z ∂P + 1 - ∫ z, exp (F z) ∂(P.fst.prod P.snd) ≤ (iSupPartitionMutualInfo P).toReal

/-- `F` is a function of the cells of a pair of finite measurable partitions. -/
private def IsCellFun (F : α × β → ℝ) : Prop :=
  ∃ (k l : ℕ) (f : α → Fin k) (g : β → Fin l) (H : Fin k × Fin l → ℝ),
    Measurable f ∧ Measurable g ∧ F = H ∘ Prod.map f g

private theorem IsCellFun.measurable {F : α × β → ℝ} (hF : IsCellFun F) : Measurable F := by
  obtain ⟨k, l, f, g, H, hf, hg, rfl⟩ := hF
  exact (measurable_of_finite H).comp (hf.prodMap hg)

private theorem IsCellFun.comp₂ {F₁ F₂ : α × β → ℝ} (h₁ : IsCellFun F₁) (h₂ : IsCellFun F₂)
    (Θ : ℝ → ℝ → ℝ) : IsCellFun fun z ↦ Θ (F₁ z) (F₂ z) := by
  obtain ⟨k₁, l₁, f₁, g₁, H₁, hf₁, hg₁, rfl⟩ := h₁
  obtain ⟨k₂, l₂, f₂, g₂, H₂, hf₂, hg₂, rfl⟩ := h₂
  obtain ⟨k, f, φ₁, φ₂, hf, rfl, rfl⟩ := exists_common_refinement hf₁ hf₂
  obtain ⟨l, g, ψ₁, ψ₂, hg, rfl, rfl⟩ := exists_common_refinement hg₁ hg₂
  exact ⟨k, l, f, g, fun z ↦ Θ (H₁ (Prod.map φ₁ ψ₁ z)) (H₂ (Prod.map φ₂ ψ₂ z)), hf, hg, rfl⟩

private theorem isCellFun_const (c : ℝ) : IsCellFun fun _ : α × β ↦ c :=
  ⟨1, 1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ c, measurable_const, measurable_const, rfl⟩

private theorem isCellFun_fst {s : Set α} (hs : MeasurableSet s) :
    IsCellFun fun z : α × β ↦ (Prod.fst ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) z := by
  classical
  refine ⟨2, 1, fun x ↦ if x ∈ s then 1 else 0, fun _ ↦ 0, fun z ↦ if z.1 = 1 then 1 else 0,
    Measurable.ite hs measurable_const measurable_const, measurable_const, ?_⟩
  ext z
  by_cases hz : z.1 ∈ s <;> simp [hz]

private theorem isCellFun_snd {s : Set β} (hs : MeasurableSet s) :
    IsCellFun fun z : α × β ↦ (Prod.snd ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) z := by
  classical
  refine ⟨1, 2, fun _ ↦ 0, fun x ↦ if x ∈ s then 1 else 0, fun z ↦ if z.2 = 1 then 1 else 0,
    measurable_const, Measurable.ite hs measurable_const measurable_const, ?_⟩
  ext z
  by_cases hz : z.2 ∈ s <;> simp [hz]

/-- The sets that are unions of cells of a pair of finite measurable partitions. -/
private def cellSets (α β : Type*) [MeasurableSpace α] [MeasurableSpace β] : Set (Set (α × β)) :=
  {A | IsCellFun (A.indicator fun _ ↦ (1 : ℝ))}

private theorem isSetAlgebra_cellSets : IsSetAlgebra (cellSets α β) where
  empty_mem := by simpa [cellSets] using isCellFun_const (α := α) (β := β) 0
  compl_mem A hA := by
    have h := IsCellFun.comp₂ hA hA fun x _ ↦ 1 - x
    have h1 : (Aᶜ.indicator fun _ ↦ (1 : ℝ)) =
        fun z ↦ 1 - A.indicator (fun _ ↦ (1 : ℝ)) z := by
      ext z; by_cases hz : z ∈ A <;> simp [hz]
    change IsCellFun _
    rw [h1]; exact h
  union_mem A B hA hB := by
    have h := IsCellFun.comp₂ hA hB max
    have h1 : ((A ∪ B).indicator fun _ ↦ (1 : ℝ)) =
        fun z ↦ max (A.indicator (fun _ ↦ (1 : ℝ)) z) (B.indicator (fun _ ↦ (1 : ℝ)) z) := by
      ext z; by_cases hz : z ∈ A <;> by_cases hz' : z ∈ B <;> simp [hz, hz']
    change IsCellFun _
    rw [h1]; exact h

private theorem generateFrom_cellSets :
    (inferInstance : MeasurableSpace (α × β)) = MeasurableSpace.generateFrom (cellSets α β) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun A hA ↦ ?_)
  · refine sup_le ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom (isCellFun_fst hs)
    · rintro _ ⟨s, hs, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom (isCellFun_snd hs)
  · have h := IsCellFun.measurable hA (measurableSet_singleton 1)
    have h1 : A.indicator (fun _ ↦ (1 : ℝ)) ⁻¹' {1} = A := by
      ext z; by_cases hz : z ∈ A <;> simp [hz]
    rwa [h1] at h

/-- Every simple function is the limit almost everywhere of uniformly bounded functions of the
cells. -/
private theorem exists_tendsto_cellFun (μ : Measure (α × β)) [IsFiniteMeasure μ]
    (F : SimpleFunc (α × β) ℝ) :
    ∃ (C : ℝ) (G : ℕ → α × β → ℝ), (∀ n, IsCellFun (G n)) ∧ (∀ n z, |G n z| ≤ C) ∧
      ∀ᵐ z ∂μ, Tendsto (fun n ↦ G n z) atTop (𝓝 (F z)) := by
  induction F using SimpleFunc.induction with
  | const c hs =>
    rename_i s
    have hd : μ.MeasureDense (cellSets α β) :=
      .of_generateFrom_isSetAlgebra_finite μ isSetAlgebra_cellSets generateFrom_cellSets
    choose t ht hts using fun n : ℕ ↦
      hd.approx s hs (measure_ne_top _ _) ((1 / 2 : ℝ) ^ n) (by positivity)
    have hsum : ∑' n, μ (symmDiff s (t n)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun n ↦ (hts n).le)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) summable_geometric_two]
      exact ENNReal.ofReal_ne_top
    refine ⟨|c|, fun n z ↦ c * (t n).indicator (fun _ ↦ (1 : ℝ)) z,
      fun n ↦ IsCellFun.comp₂ (ht n) (ht n) fun x _ ↦ c * x, fun n z ↦ ?_, ?_⟩
    · by_cases hz : z ∈ t n <;> simp [hz]
    · filter_upwards [ae_eventually_notMem hsum] with z hz
      refine tendsto_const_nhds.congr' (hz.mono fun n hn ↦ ?_)
      by_cases h1 : z ∈ s
      · have h2 : z ∈ t n := by
          by_contra h2
          exact hn (Or.inl ⟨h1, h2⟩)
        simp [h1, h2]
      · have h2 : z ∉ t n := fun h2 ↦ hn (Or.inr ⟨h2, h1⟩)
        simp [h1, h2]
  | add _ h1 h2 =>
    obtain ⟨C₁, G₁, hc₁, hb₁, hl₁⟩ := h1
    obtain ⟨C₂, G₂, hc₂, hb₂, hl₂⟩ := h2
    refine ⟨C₁ + C₂, fun n z ↦ G₁ n z + G₂ n z, fun n ↦ (hc₁ n).comp₂ (hc₂ n) (· + ·),
      fun n z ↦ (abs_add_le _ _).trans (add_le_add (hb₁ n z) (hb₂ n z)), ?_⟩
    filter_upwards [hl₁, hl₂] with z h1 h2
    exact h1.add h2

/-- The bound passes to the limits almost everywhere of uniformly bounded functions. -/
private theorem hasBound_of_tendsto (P : Measure (α × β)) [IsProbabilityMeasure P] {C : ℝ}
    {G : ℕ → α × β → ℝ} {F : α × β → ℝ} (hG : ∀ n, HasBound P (G n))
    (hm : ∀ n, Measurable (G n)) (hC : ∀ n z, |G n z| ≤ C)
    (hl : ∀ᵐ z ∂(P + P.fst.prod P.snd), Tendsto (fun n ↦ G n z) atTop (𝓝 (F z))) :
    HasBound P F := by
  rw [ae_add_measure_iff] at hl
  have h1 : Tendsto (fun n ↦ ∫ z, G n z ∂P) atTop (𝓝 (∫ z, F z ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ C)
      (fun n ↦ (hm n).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ Eventually.of_forall (hC n)) hl.1
  have h2 : Tendsto (fun n ↦ ∫ z, exp (G n z) ∂(P.fst.prod P.snd)) atTop
      (𝓝 (∫ z, exp (F z) ∂(P.fst.prod P.snd))) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ exp C)
      (fun n ↦ (measurable_exp.comp (hm n)).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (exp_pos _).le]
        exact exp_le_exp.2 ((le_abs_self _).trans (hC n z)))
      (hl.2.mono fun z hz ↦ (continuous_exp.tendsto _).comp hz)
  exact le_of_tendsto ((h1.add_const 1).sub h2) (Eventually.of_forall hG)

/-- The bound for the functions of the cells is Gibbs's inequality on the cells. -/
private theorem IsCellFun.hasBound (P : Measure (α × β)) [IsProbabilityMeasure P]
    (hS : iSupPartitionMutualInfo P ≠ ⊤) {F : α × β → ℝ} (hF : IsCellFun F) : HasBound P F := by
  obtain ⟨k, l, f, g, H, hf, hg, rfl⟩ := hF
  have hh := hf.prodMap hg
  have hI : partitionMutualInfo P f g ≤ (iSupPartitionMutualInfo P).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hS).1 (ofReal_partitionMutualInfo_le_iSup P hf hg)
  refine le_trans ?_ hI
  have key : ∀ (R : Measure (α × β)) [IsProbabilityMeasure R] (K : Fin k × Fin l → ℝ),
      ∫ z, K (Prod.map f g z) ∂R = ∑ z, R.real (Prod.map f g ⁻¹' {z}) * K z := fun R _ K ↦
    integral_comp_fintype R hh K
  have hq : ∀ z, (P.fst.prod P.snd).real (Prod.map f g ⁻¹' {z}) =
      P.real ((f ⁻¹' {z.1}) ×ˢ Set.univ) * P.real (Set.univ ×ˢ (g ⁻¹' {z.2})) := fun z ↦ by
    have h1 : Prod.map f g ⁻¹' {z} = (f ⁻¹' {z.1}) ×ˢ (g ⁻¹' {z.2}) := by
      ext; simp [Prod.ext_iff]
    have h2 : (f ⁻¹' {z.1}) ×ˢ (Set.univ : Set β) = Prod.fst ⁻¹' (f ⁻¹' {z.1}) := by ext; simp
    have h3 : (Set.univ : Set α) ×ˢ (g ⁻¹' {z.2}) = Prod.snd ⁻¹' (g ⁻¹' {z.2}) := by ext; simp
    rw [h1, measureReal_prod_prod, h2, h3, measureReal_def, measureReal_def,
      Measure.fst_apply (hf (measurableSet_singleton _)),
      Measure.snd_apply (hg (measurableSet_singleton _))]
    rfl
  have h1 : ∑ z, cellDist P f g z = 1 := by
    have h := key P fun _ ↦ 1
    simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h
    simp only [cellDist_eq, h]
  have h2 := key P H
  have h3 := key (P.fst.prod P.snd) fun z ↦ exp (H z)
  simp only [Function.comp_apply]
  rw [h2, h3, partitionMutualInfo_eq_sum P hf hg, ← h1, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  rw [hq, ← cellDist_eq]
  have hz := cellDist_eq_zero P f g z
  set p := cellDist P f g z
  set q := P.real ((f ⁻¹' {z.1}) ×ˢ (Set.univ : Set β)) *
    P.real ((Set.univ : Set α) ×ˢ (g ⁻¹' {z.2}))
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hq0 : 0 ≤ q := mul_nonneg measureReal_nonneg measureReal_nonneg
  have h4 := negMulLog_add_mul_log_le hp0 (mul_nonneg hq0 (exp_pos (H z)).le)
    fun h ↦ hz ((mul_eq_zero.1 h).resolve_right (exp_pos _).ne')
  by_cases h0 : p = 0
  · rw [h0] at h4 ⊢
    simpa using h4
  · rw [log_mul (mt hz h0) (exp_pos _).ne', log_exp, negMulLog] at h4
    rw [log_div h0 (mt hz h0)]
    linarith

/-- The bound holds for every bounded measurable function. -/
private theorem hasBound_of_bounded (P : Measure (α × β)) [IsProbabilityMeasure P]
    (hS : iSupPartitionMutualInfo P ≠ ⊤) {F : α × β → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ z, |F z| ≤ C) : HasBound P F := by
  have hsimple : ∀ G : SimpleFunc (α × β) ℝ, HasBound P G := fun G ↦ by
    obtain ⟨C, H, hc, hb, hl⟩ := exists_tendsto_cellFun (P + P.fst.prod P.snd) G
    exact hasBound_of_tendsto P (fun n ↦ (hc n).hasBound P hS) (fun n ↦ (hc n).measurable) hb hl
  have hs := hF.stronglyMeasurable
  have hC0 : 0 ≤ C := by
    obtain ⟨z⟩ : Nonempty (α × β) := P.nonempty_of_neZero
    exact (abs_nonneg _).trans (hC z)
  exact hasBound_of_tendsto P (fun n ↦ hsimple (hs.approxBounded C n))
    (fun n ↦ (hs.approxBounded C n).measurable) (hs.norm_approxBounded_le hC0)
    (hs.tendsto_approxBounded_ae (Eventually.of_forall hC))

/-- **The mutual information as a supremum over partitions** (Gelfand and Yaglom 1957; Perez 1959;
Dobrushin 1959). The least upper bound of the mutual information of the cells over all pairs of
finite measurable partitions is the mutual information of the joint law. -/
theorem iSupPartitionMutualInfo_eq (P : Measure (α × β)) [IsProbabilityMeasure P] :
    iSupPartitionMutualInfo P = mutualInfoMeasure P := by
  refine le_antisymm (iSup_le fun k ↦ iSup_le fun l ↦ iSup_le fun f ↦ iSup_le fun g ↦
    iSup_le fun hf ↦ iSup_le fun hg ↦ ofReal_partitionMutualInfo_le P hf hg) ?_
  by_cases hS : iSupPartitionMutualInfo P = ⊤
  · rw [hS]; exact le_top
  have hD := fun F hF C hC ↦ hasBound_of_bounded P hS (F := F) hF (C := C) hC
  set S := (iSupPartitionMutualInfo P).toReal with hSr
  set Q := P.fst.prod P.snd with hQ
  -- absolute continuity
  have hac : P ≪ Q := by
    refine Measure.AbsolutelyContinuous.mk fun A hA hQA ↦ ?_
    have h1 : ∀ n : ℕ, n * P.real A ≤ S := fun n ↦ by
      have h2 := hD (A.indicator fun _ ↦ (n : ℝ)) (measurable_const.indicator hA) n fun z ↦ by
        by_cases hz : z ∈ A <;> simp [hz]
      have h3 : ∫ z, exp (A.indicator (fun _ ↦ (n : ℝ)) z) ∂Q = 1 := by
        have h4 : (fun z ↦ exp (A.indicator (fun _ ↦ (n : ℝ)) z)) =ᵐ[Q] fun _ ↦ 1 := by
          filter_upwards [measure_eq_zero_iff_ae_notMem.1 hQA] with z hz
          simp [hz]
        rw [integral_congr_ae h4]
        simp
      rw [HasBound, h3, integral_indicator hA, setIntegral_const, smul_eq_mul] at h2
      linarith
    by_contra h0
    have hpos : 0 < P.real A := ENNReal.toReal_pos h0 (measure_ne_top _ _)
    obtain ⟨n, hn⟩ := exists_nat_gt (S / P.real A)
    rw [div_lt_iff₀ hpos] at hn
    exact absurd (h1 n) (not_le.2 hn)
  -- the truncated density
  let r : α × β → ℝ := fun z ↦ (P.rnDeriv Q z).toReal
  have hr : Measurable r := (Measure.measurable_rnDeriv P Q).ennreal_toReal
  have hr0 : ∀ z, 0 ≤ r z := fun z ↦ ENNReal.toReal_nonneg
  let c : ℕ → α × β → ℝ := fun n z ↦ max (exp (-n)) (min (r z) (exp n))
  have hc : ∀ n, Measurable (c n) := fun n ↦ measurable_const.max (hr.min measurable_const)
  have hc0 : ∀ n z, 0 < c n z := fun n z ↦ lt_max_of_lt_left (exp_pos _)
  have hcl : ∀ n z, |log (c n z)| ≤ n := fun n z ↦ by
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    rw [abs_le]
    constructor
    · rw [le_log_iff_exp_le (hc0 n z)]
      exact le_max_left _ _
    · rw [log_le_iff_le_exp (hc0 n z)]
      exact max_le (exp_le_exp.2 (by linarith)) (min_le_right _ _)
  let G : ℕ → α × β → ℝ := fun n z ↦ r z * log (c n z) + 1 - c n z
  have hG0 : ∀ n z, 0 ≤ G n z := fun n z ↦ by
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have h1 : c n z * log (c n z) ≤ r z * log (c n z) := by
      rcases le_total (r z) (c n z) with h | h
      · rcases h.eq_or_lt with h | h
        · rw [h]
        · have h2 : c n z = exp (-n) := by
            refine max_eq_left (le_of_not_gt fun h3 ↦ ?_)
            have h4 : c n z = min (r z) (exp n) := max_eq_right h3.le
            exact absurd (h4 ▸ min_le_left _ _) (not_le.2 h)
          refine mul_le_mul_of_nonpos_right h.le ?_
          rw [h2, log_exp]
          linarith
      · rcases h.eq_or_lt with h | h
        · rw [h]
        · have h2 : exp n ≤ c n z := by
            refine le_of_not_gt fun h3 ↦ ?_
            have h4 : min (r z) (exp n) < exp n := (le_max_right _ _).trans_lt h3
            have h5 : min (r z) (exp n) = r z :=
              min_eq_left ((min_lt_iff.1 h4).resolve_right (lt_irrefl _)).le
            exact absurd (h5 ▸ le_max_right (exp (-n)) (min (r z) (exp n))) (not_le.2 h)
          refine mul_le_mul_of_nonneg_right h.le (log_nonneg ?_)
          exact (one_le_exp hn).trans h2
    have h2 := klFun_nonneg (hc0 n z).le
    rw [klFun_apply] at h2
    simp only [G]
    linarith
  have hGm : ∀ n, Measurable (G n) := fun n ↦
    ((hr.mul (measurable_log.comp (hc n))).add_const 1).sub (hc n)
  have hGi : ∀ n, ∫⁻ z, ENNReal.ofReal (G n z) ∂Q ≤ ENNReal.ofReal S := fun n ↦ by
    have hri : Integrable r Q := Measure.integrable_toReal_rnDeriv
    have hi1 : Integrable (fun z ↦ r z * log (c n z)) Q :=
      hri.mul_bdd (c := n) (measurable_log.comp (hc n)).aestronglyMeasurable
        (Eventually.of_forall fun z ↦ hcl n z)
    have hi2 : Integrable (c n) Q := by
      refine Integrable.of_bound (hc n).aestronglyMeasurable (exp n)
        (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (hc0 n z).le, ← log_le_iff_le_exp (hc0 n z)]
      exact (le_abs_self _).trans (hcl n z)
    have hi3 : Integrable (G n) Q := (hi1.add (integrable_const 1)).sub hi2
    have h1 := hD (fun z ↦ log (c n z)) (measurable_log.comp (hc n)) n (hcl n)
    rw [HasBound] at h1
    simp only [exp_log (hc0 n _)] at h1
    rw [← ofReal_integral_eq_lintegral_ofReal hi3 (Eventually.of_forall (hG0 n))]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) h1)
    have h2 : ∫ z, r z * log (c n z) ∂Q = ∫ z, log (c n z) ∂P := integral_toReal_rnDeriv_mul hac
    have h3 : ∫ z, G n z ∂Q = ∫ z, r z * log (c n z) ∂Q + ∫ _, (1 : ℝ) ∂Q - ∫ z, c n z ∂Q := by
      rw [← integral_add hi1 (integrable_const 1)]
      exact integral_sub (hi1.add (integrable_const 1)) hi2
    rw [h3, h2]
    simp [hQ]
  have hlim : ∀ z, Tendsto (fun n ↦ ENNReal.ofReal (G n z)) atTop
      (𝓝 (ENNReal.ofReal (klFun (r z)))) := fun z ↦ by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have h1 : Tendsto (fun n ↦ c n z) atTop (𝓝 (r z)) := by
      have h2 : Tendsto (fun n : ℕ ↦ exp (-(n : ℝ))) atTop (𝓝 0) :=
        tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
      have h3 : Tendsto (fun n : ℕ ↦ min (r z) (exp n)) atTop (𝓝 (r z)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [(tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
          (r z)] with n hn
        exact (min_eq_left hn).symm
      simpa [max_eq_right (hr0 z)] using h2.max h3
    have h2 : Tendsto (fun n ↦ r z * log (c n z)) atTop (𝓝 (r z * log (r z))) := by
      rcases (hr0 z).eq_or_lt with h | h
      · simp [← h]
      · exact ((continuousAt_log h.ne').tendsto.comp h1).const_mul _
    rw [klFun_apply]
    exact (h2.add_const 1).sub h1
  rw [mutualInfoMeasure, klDiv_eq_lintegral_klFun_of_ac hac, ← ENNReal.ofReal_toReal hS]
  calc ∫⁻ z, ENNReal.ofReal (klFun (r z)) ∂Q
      = ∫⁻ z, liminf (fun n ↦ ENNReal.ofReal (G n z)) atTop ∂Q :=
        lintegral_congr fun z ↦ (hlim z).liminf_eq.symm
    _ ≤ liminf (fun n ↦ ∫⁻ z, ENNReal.ofReal (G n z) ∂Q) atTop :=
        lintegral_liminf_le fun n ↦ (hGm n).ennreal_ofReal
    _ ≤ ENNReal.ofReal S := by
        refine (liminf_le_liminf (Eventually.of_forall hGi)).trans ?_
        rw [liminf_const]

end InformationTheory
