module

public import InformationTheory.RateDistortion.CodingReplacement
public import Mathlib.MeasureTheory.Function.SimpleFuncDense
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Topology.MetricSpace.ProperSpace

/-! # Representing a system of transmission by a discrete one

Let `κ` be a system of transmission for messages of law `μ`, with a finite mutual information, and
`ρ` a continuous nonnegative distance function with a finite average, and with a reference message
`y₀` for which `∫ ρ(x, y₀) dμ` is finite. The space of the pairs `(x, y)` is divided into cells: a
large ball around `y₀` into small cells, and its complement. Inside a cell `ρ` changes little, by
its uniform continuity on compact sets. The recovered messages of a cell are represented by one of
them, and those outside the ball by `y₀`; a message `x` outside the ball is recovered as `y₀`, which
costs little in the rate since such `x` have a small probability. The result is a discrete system
`K i j`, the conditional probabilities of the cells of `y` given those of `x`, whose rate and whose
evaluation exceed those of `κ` by at most `ε` (`exists_discreteSystem`).

## Main definitions

* `InformationTheory.cellKernel`: the conditional probabilities of the cells.

## Main statements

* `InformationTheory.exists_cells_of_closedBall`
* `InformationTheory.exists_discreteSystem`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Metric

open scoped ENNReal

namespace InformationTheory

section CellKernel

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The conditional probability of the cell `j` of `y` given the cell `i` of `x`, for the joint
law `P` (`0` if the cell `i` has probability `0`). -/
noncomputable def cellKernel (P : Measure (α × β)) {k l : ℕ} (f : α → Fin k) (g : β → Fin l)
    (i : Fin k) (j : Fin l) : ℝ :=
  cellDist P f g (i, j) / P.fst.real (f ⁻¹' {i})

theorem cellKernel_nonneg (P : Measure (α × β)) {k l : ℕ} (f : α → Fin k) (g : β → Fin l)
    (i : Fin k) (j : Fin l) : 0 ≤ cellKernel P f g i j :=
  div_nonneg measureReal_nonneg measureReal_nonneg

variable (P : Measure (α × β)) [IsProbabilityMeasure P] {k l : ℕ} {f : α → Fin k} {g : β → Fin l}

theorem fst_measureReal_mul_cellKernel (hf : Measurable f) (i : Fin k) (j : Fin l) :
    P.fst.real (f ⁻¹' {i}) * cellKernel P f g i j = cellDist P f g (i, j) := by
  by_cases h : P.fst.real (f ⁻¹' {i}) = 0
  · rw [h, zero_mul]
    refine (le_antisymm ?_ measureReal_nonneg).symm
    rw [← h, measureReal_def P.fst, Measure.fst_apply (hf (measurableSet_singleton _))]
    exact measureReal_mono fun z hz ↦ hz.1
  · rw [cellKernel, mul_div_cancel₀ _ h]

/-- The integral of a function of finitely many cells is a finite sum. -/
theorem integral_comp_fintype {γ : Type*} [MeasurableSpace γ] (ν : Measure γ)
    [IsFiniteMeasure ν] {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {h : γ → ι} (hh : Measurable h) (H : ι → ℝ) :
    ∫ x, H (h x) ∂ν = ∑ i, ν.real (h ⁻¹' {i}) * H i := by
  rw [← integral_map (f := H) hh.aemeasurable (measurable_of_finite H).aestronglyMeasurable,
    integral_fintype .of_finite]
  simp only [map_measureReal_apply hh (measurableSet_singleton _), smul_eq_mul]

/-- The average over the discrete system is the average over the cells of the joint law. -/
theorem integral_sum_cellKernel_mul (hf : Measurable f) (hg : Measurable g)
    (H : Fin k → Fin l → ℝ) :
    ∫ x, ∑ j, cellKernel P f g (f x) j * H (f x) j ∂P.fst = ∫ z, H (f z.1) (g z.2) ∂P := by
  rw [integral_comp_fintype P.fst hf fun i ↦ ∑ j, cellKernel P f g i j * H i j]
  have h := integral_comp_fintype P (hf.prodMap hg) fun z ↦ H z.1 z.2
  simp only [Prod.map_fst, Prod.map_snd] at h
  rw [h, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_assoc, fst_measureReal_mul_cellKernel P hf, cellDist]
  congr 2
  ext
  simp [Prod.ext_iff]

/-- Almost every message is in a cell of positive probability. -/
theorem ae_fst_measureReal_ne_zero (f : α → Fin k) :
    ∀ᵐ x ∂P.fst, P.fst.real (f ⁻¹' {f x}) ≠ 0 := by
  have h : ∀ i, ∀ᵐ x ∂P.fst, f x = i → P.fst.real (f ⁻¹' {i}) ≠ 0 := fun i ↦ by
    by_cases hi : P.fst.real (f ⁻¹' {i}) = 0
    · have h1 : P.fst (f ⁻¹' {i}) = 0 := (measureReal_eq_zero_iff).1 hi
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with x hx h2
      exact absurd h2 hx
    · exact ae_of_all _ fun _ _ ↦ hi
  filter_upwards [ae_all_iff.2 h] with x hx
  exact hx _ rfl

theorem sum_cellKernel (hf : Measurable f) (hg : Measurable g) {i : Fin k}
    (hi : P.fst.real (f ⁻¹' {i}) ≠ 0) : ∑ j, cellKernel P f g i j = 1 := by
  simp only [cellKernel]
  rw [← Finset.sum_div, div_eq_one_iff_eq hi, measureReal_def P.fst,
    Measure.fst_apply (hf (measurableSet_singleton _)), ← measureReal_def]
  have h1 := measureReal_biUnion_finset (μ := P) (s := (Finset.univ : Finset (Fin l)))
    (f := fun j ↦ (f ⁻¹' {i}) ×ˢ (g ⁻¹' {j})) (fun a _ b _ hab ↦ by
      refine Set.disjoint_left.2 fun z hz hz' ↦ hab ?_
      exact hz.2.symm.trans hz'.2) fun j _ ↦
        (hf (measurableSet_singleton _)).prod (hg (measurableSet_singleton _))
  simp only [cellDist]
  rw [← h1]
  congr 1
  ext z
  simp

theorem snd_measureReal_ne_zero (hg : Measurable g) {i : Fin k} {j : Fin l}
    (h : cellKernel P f g i j ≠ 0) : P.snd.real (g ⁻¹' {j}) ≠ 0 := by
  intro h0
  refine h ?_
  have h1 : cellDist P f g (i, j) = 0 := by
    refine le_antisymm ?_ measureReal_nonneg
    rw [← h0, measureReal_def P.snd, Measure.snd_apply (hg (measurableSet_singleton _))]
    exact measureReal_mono fun z hz ↦ hz.2
  rw [cellKernel, h1, zero_div]

/-- The rate of the discrete system is the mutual information of the cells. -/
theorem integral_sum_cellKernel_mul_log (hf : Measurable f) (hg : Measurable g) :
    ∫ x, ∑ j, cellKernel P f g (f x) j *
      log (cellKernel P f g (f x) j / P.snd.real (g ⁻¹' {j})) ∂P.fst =
      partitionMutualInfo P f g := by
  rw [integral_comp_fintype P.fst hf fun i ↦ ∑ j, cellKernel P f g i j *
      log (cellKernel P f g i j / P.snd.real (g ⁻¹' {j})),
    partitionMutualInfo_eq_sum P hf hg, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_assoc, fst_measureReal_mul_cellKernel P hf, cellKernel]
  have h1 : P.real ((f ⁻¹' {i}) ×ˢ Set.univ) = P.fst.real (f ⁻¹' {i}) := by
    rw [measureReal_def P.fst, Measure.fst_apply (hf (measurableSet_singleton _)),
      ← measureReal_def, Set.prod_univ]
  have h2 : P.real (Set.univ ×ˢ (g ⁻¹' {j})) = P.snd.real (g ⁻¹' {j}) := by
    rw [measureReal_def P.snd, Measure.snd_apply (hg (measurableSet_singleton _)),
      ← measureReal_def, Set.univ_prod]
  rw [h1, h2, div_div]

end CellKernel

section Cells

variable {E : Type*} [MetricSpace E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]

/-- A closed ball is divided into finitely many small measurable cells, each represented by a
point. -/
theorem exists_cells_of_closedBall (o : E) (r : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (c : Fin m → E) (t : E → Fin m), Measurable t ∧
      ∀ x ∈ closedBall o r, dist x (c (t x)) ≤ δ := by
  have : Nonempty E := ⟨o⟩
  let e := TopologicalSpace.denseSeq E
  obtain ⟨s, hs⟩ := (isCompact_closedBall o r).elim_finite_subcover (fun n ↦ ball (e n) δ)
    (fun n ↦ isOpen_ball) fun x _ ↦ by
      obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq E).exists_dist_lt x hδ
      exact Set.mem_iUnion.2 ⟨n, hn⟩
  obtain ⟨N, hN⟩ := s.exists_le
  refine ⟨N + 1, fun i ↦ e i, fun x ↦ Fin.ofNat (N + 1) (SimpleFunc.nearestPtInd e N x),
    (measurable_of_countable fun n : ℕ ↦ Fin.ofNat (N + 1) n).comp
      (SimpleFunc.nearestPtInd e N).measurable, fun x hx ↦ ?_⟩
  · have hv : ((Fin.ofNat (N + 1) (SimpleFunc.nearestPtInd e N x) : Fin (N + 1)) : ℕ) =
        SimpleFunc.nearestPtInd e N x :=
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le (SimpleFunc.nearestPtInd_le e N x))
    dsimp only
    rw [hv]
    obtain ⟨n, hn, hxn⟩ := Set.mem_iUnion₂.1 (hs hx)
    have h := SimpleFunc.edist_nearestPt_le e x (hN n hn)
    rw [edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at h
    rw [dist_comm]
    refine h.trans ?_
    rw [dist_comm]
    exact (mem_ball.1 hxn).le

omit [ProperSpace E] in
/-- The part of an integral outside large balls is small. -/
theorem tendsto_setIntegral_compl_closedBall {γ : Type*} [MeasurableSpace γ] {ν : Measure γ}
    {h : γ → E} (hh : Measurable h) (o : E) {F : γ → ℝ} (hF : Integrable F ν) :
    Tendsto (fun n : ℕ ↦ ∫ z in h ⁻¹' (closedBall o n)ᶜ, F z ∂ν) atTop (𝓝 0) := by
  have h1 := tendsto_setIntegral_of_antitone (μ := ν) (f := F)
    (s := fun n : ℕ ↦ h ⁻¹' (closedBall o n)ᶜ)
    (fun n ↦ hh measurableSet_closedBall.compl) (fun m n hmn ↦ Set.preimage_mono
      (Set.compl_subset_compl.2 (closedBall_subset_closedBall (by exact_mod_cast hmn))))
    ⟨0, hF.integrableOn⟩
  have h2 : ⋂ n : ℕ, h ⁻¹' (closedBall o n)ᶜ = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun z hz ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (dist (h z) o)
    exact Set.mem_iInter.1 hz n (mem_closedBall.2 hn)
  rwa [h2, setIntegral_empty] at h1

/-- **A discrete representation of a system of transmission.** Let `κ` have a finite mutual
information for messages of law `μ`, and let the continuous nonnegative distance `ρ` have a finite
average for `κ` and for the reference message `y₀`. For every `ε > 0` there are finitely many cells
`f` of the messages `x`, finitely many recovered messages `y j`, conditional probabilities `K i j`
and a distribution `q` of the `j`, such that the rate `∑ⱼ K log (K / q)` and the evaluation
`∑ⱼ K ρ(x, y j)` exceed on average those of `κ` by at most `ε`; the evaluation of the recovered
messages of positive conditional probability is within a constant `B` of its average, for almost
every `x`. -/
theorem exists_discreteSystem {μ : Measure E} [IsProbabilityMeasure μ] {κ : Kernel E E}
    [IsMarkovKernel κ] {ρ : E → E → ℝ} (hρ : Continuous (Function.uncurry ρ))
    (hρ₀ : ∀ x y, 0 ≤ ρ x y) {y₀ : E} (href : Integrable (fun x ↦ ρ x y₀) μ)
    (hκ : Integrable (fun z ↦ ρ z.1 z.2) (μ ⊗ₘ κ)) (hI : mutualInfoMeasure (μ ⊗ₘ κ) ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (k l : ℕ) (f : E → Fin k) (y : Fin l → E) (K : Fin k → Fin l → ℝ) (q : Fin l → ℝ) (B : ℝ),
      Measurable f ∧ (∀ i j, 0 ≤ K i j) ∧ (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1 ∧
      (∀ᵐ x ∂μ, ∑ j, K (f x) j = 1 ∧ ∀ j, K (f x) j ≠ 0 →
        q j ≠ 0 ∧ |ρ x (y j) - ∑ j', K (f x) j' * ρ x (y j')| ≤ B) ∧
      ∫ x, ∑ j, K (f x) j * log (K (f x) j / q j) ∂μ ≤
        (mutualInfoMeasure (μ ⊗ₘ κ)).toReal + ε ∧
      Integrable (fun x ↦ ∑ j, K (f x) j * ρ x (y j)) μ ∧
      ∫ x, ∑ j, K (f x) j * ρ x (y j) ∂μ ≤ ∫ z, ρ z.1 z.2 ∂(μ ⊗ₘ κ) + ε := by
  classical
  -- the probability of a replacement
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ log (1 / (1 - θ)) ≤ ε / 2 := by
    refine ⟨1 - exp (-(ε / 2)), ?_, ?_, ?_⟩
    · have : exp (-(ε / 2)) < 1 := by rw [exp_lt_one_iff]; linarith
      linarith
    · linarith [exp_pos (-(ε / 2))]
    · rw [sub_sub_cancel, one_div, log_inv, log_exp, neg_neg]
  have hlθ : 0 ≤ log (1 / θ) := log_nonneg (by rw [le_div_iff₀ hθ₀]; linarith)
  have hlθ' : 0 ≤ log (1 / (1 - θ)) :=
    log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  set P := μ ⊗ₘ κ with hP
  have hPf : P.fst = μ := Measure.fst_compProd _ _
  have hreP : Integrable (fun z : E × E ↦ ρ z.1 y₀) P := by
    have h : MeasurePreserving Prod.fst P μ := ⟨measurable_fst, hPf⟩
    exact h.integrable_comp_of_integrable href
  -- the large ball
  obtain ⟨r, hr1, hr2, hr3⟩ : ∃ r : ℕ, ∫ x in (closedBall y₀ r)ᶜ, log (1 / θ) ∂μ ≤ ε / 2 ∧
      ∫ x in (closedBall y₀ r)ᶜ, ρ x y₀ ∂μ ≤ ε / 4 ∧
      ∫ z in Prod.snd ⁻¹' (closedBall y₀ r)ᶜ, ρ z.1 y₀ ∂P ≤ ε / 4 := by
    have h1 := tendsto_setIntegral_compl_closedBall (ν := μ) measurable_id y₀
      (integrable_const (log (1 / θ)))
    have h2 := tendsto_setIntegral_compl_closedBall (ν := μ) measurable_id y₀ href
    have h3 := tendsto_setIntegral_compl_closedBall (ν := P) measurable_snd y₀ hreP
    obtain ⟨r, hr⟩ := ((h1.eventually (ge_mem_nhds (by positivity : 0 < ε / 2))).and
      ((h2.eventually (ge_mem_nhds (by positivity : 0 < ε / 4))).and
        (h3.eventually (ge_mem_nhds (by positivity : 0 < ε / 4))))).exists
    exact ⟨r, hr⟩
  set S : Set E := closedBall y₀ r with hS
  have hSm : MeasurableSet S := measurableSet_closedBall
  have hy₀S : y₀ ∈ S := mem_closedBall_self (Nat.cast_nonneg r)
  -- messages outside the ball are recovered as `y₀`
  let w : E → ℝ := Sᶜ.indicator fun _ ↦ 1
  have hw : Measurable w := measurable_const.indicator hSm.compl
  have hw₀ : ∀ x, 0 ≤ w x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hw₁ : ∀ x, w x ≤ 1 := fun x ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) x
  let κ' := replaceKernel κ hw y₀
  have hκ' : IsMarkovKernel κ' := isMarkovKernel_replaceKernel κ hw hw₀ hw₁ y₀
  have hκin : ∀ x ∈ S, κ' x = κ x := fun x hx ↦ by
    simp [κ', replaceKernel_apply, w, hx]
  have hκout : ∀ x ∉ S, κ' x = Measure.dirac y₀ := fun x hx ↦ by
    simp [κ', replaceKernel_apply, w, hx]
  set P' := μ ⊗ₘ κ' with hP'
  have hP'f : P'.fst = μ := Measure.fst_compProd _ _
  have hIP : mutualInfoMeasure P' ≤ mutualInfoMeasure P + ENNReal.ofReal ε := by
    let G : E → ℝ := fun x ↦ log (1 / (1 - θ)) + Sᶜ.indicator (fun _ ↦ log (1 / θ)) x
    have hG1 : Integrable (Sᶜ.indicator fun _ ↦ log (1 / θ)) μ :=
      (integrable_const _).indicator hSm.compl
    refine (mutualInfoMeasure_replaceKernel_le μ κ hw hw₀ hw₁ y₀ hθ₀ hθ₁
      (g := G) ((integrable_const _).add hG1) (fun x ↦ ?_) fun x ↦ ?_).trans ?_
    · by_cases hx : x ∈ S
      · simp only [G, w, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hx), zero_div, log_zero]
        linarith
      · simp only [G, w, Set.indicator_of_mem (Set.mem_compl hx)]
        linarith
    · by_cases hx : x ∈ S
      · simp only [G, w, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hx), sub_zero]
        linarith
      · simp only [G, w, Set.indicator_of_mem (Set.mem_compl hx), sub_self, zero_div, log_zero]
        linarith
    · gcongr
      rw [integral_add (integrable_const _) hG1, integral_indicator hSm.compl]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      simp only [integral_const, smul_eq_mul] at hr1
      linarith
  -- the cells
  have hUC : UniformContinuousOn (Function.uncurry ρ)
      (closedBall y₀ (r + 1) ×ˢ closedBall y₀ (r + 1)) :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).uniformContinuousOn_of_continuous
      hρ.continuousOn
  obtain ⟨δ₀, hδ₀, hUC⟩ := Metric.uniformContinuousOn_iff_le.1 hUC (ε / 4) (by positivity)
  let δ := min δ₀ 1
  have hδ : 0 < δ := lt_min hδ₀ one_pos
  have hUC' : ∀ x x' y y', x ∈ S → dist x x' ≤ δ → y ∈ S → dist y y' ≤ δ →
      |ρ x y - ρ x' y'| ≤ ε / 4 := by
    have hb : ∀ x x', x ∈ S → dist x x' ≤ δ → x' ∈ closedBall y₀ ((r : ℝ) + 1) := fun x x' hx h ↦ by
      rw [mem_closedBall]
      have h1 := dist_triangle x' x y₀
      rw [dist_comm x' x] at h1
      have h2 := mem_closedBall.1 hx
      have h3 : δ ≤ 1 := min_le_right _ _
      linarith
    intro x x' y y' hx hxx hy hyy
    have h := hUC (x, y) ⟨hb x x hx (by simp [hδ.le]), hb y y hy (by simp [hδ.le])⟩ (x', y')
      ⟨hb x x' hx hxx, hb y y' hy hyy⟩
      (max_le (hxx.trans (min_le_left _ _)) (hyy.trans (min_le_left _ _)))
    rwa [Real.dist_eq] at h
  obtain ⟨m, c, t, ht, hct⟩ := exists_cells_of_closedBall y₀ r hδ
  let f : E → Fin (m + 1) := fun x ↦ if x ∈ S then (t x).succ else 0
  let g : E → Fin (m + 1) := fun y ↦ if y ∈ S \ {y₀} then (t y).succ else 0
  let pt : Fin (m + 1) → E := Fin.cons y₀ c
  have hts : Measurable fun x ↦ (t x).succ := (measurable_of_finite Fin.succ).comp ht
  have hf : Measurable f := Measurable.ite hSm hts measurable_const
  have hg : Measurable g :=
    Measurable.ite (hSm.diff (measurableSet_singleton _)) hts measurable_const
  have hfin : ∀ x ∈ S, dist x (pt (f x)) ≤ δ := fun x hx ↦ by
    simp only [f, hx, ite_true, pt, Fin.cons_succ]
    exact hct x hx
  have hf0 : ∀ x, f x = 0 ↔ x ∉ S := fun x ↦ by
    by_cases hx : x ∈ S <;> simp [f, hx]
  have hgin : ∀ y ∈ S, dist y (pt (g y)) ≤ δ := fun y hy ↦ by
    by_cases h : y = y₀
    · simp [g, h, pt, hδ.le]
    · simp only [g, Set.mem_sdiff, hy, Set.mem_singleton_iff, h, not_false_eq_true, and_self,
        ite_true, pt, Fin.cons_succ]
      exact hct y hy
  have hgout : ∀ y ∉ S, pt (g y) = y₀ := fun y hy ↦ by simp [g, hy, pt]
  let K := cellKernel P' f g
  let q : Fin (m + 1) → ℝ := fun j ↦ P'.snd.real (g ⁻¹' {j})
  have hK0 : ∀ i j, 0 ≤ K i j := cellKernel_nonneg P' f g
  -- the point of a cell of positive probability is near a point of the ball
  have hcell : ∀ i j, K i j ≠ 0 → pt j = y₀ ∨ ∃ y ∈ S, dist y (pt j) ≤ δ := fun i j hij ↦ by
    by_contra hcon
    rw [not_or] at hcon
    refine hij ?_
    have h1 : g ⁻¹' {j} = ∅ := Set.eq_empty_iff_forall_notMem.2 fun y hy ↦ by
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hy
      by_cases hyS : y ∈ S
      · exact hcon.2 ⟨y, hyS, hy ▸ hgin y hyS⟩
      · exact hcon.1 (hy ▸ hgout y hyS)
    simp only [K, cellKernel, cellDist, h1, Set.prod_empty, measureReal_empty, zero_div]
  -- outside the ball the recovered message is `y₀`
  have hK00 : ∀ j, j ≠ 0 → K 0 j = 0 := fun j hj ↦ by
    have h1 : P' ((f ⁻¹' {0}) ×ˢ (g ⁻¹' {j})) = 0 := by
      rw [hP', Measure.compProd_apply_prod (hf (measurableSet_singleton _))
        (hg (measurableSet_singleton _))]
      refine (setLIntegral_congr_fun (hf (measurableSet_singleton _)) (g := fun _ ↦ 0)
        fun x hx ↦ ?_).trans (by simp)
      have hx' : x ∉ S := (hf0 x).1 hx
      simp only [hκout x hx', Measure.dirac_apply' _ (hg (measurableSet_singleton _))]
      refine Set.indicator_of_notMem (fun h ↦ hj ?_) _
      rw [← Set.mem_singleton_iff.1 h]
      simp [g]
    simp only [K, cellKernel, cellDist, measureReal_def P', h1, ENNReal.toReal_zero, zero_div]
  -- the evaluation is bounded inside the ball
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ S, ∀ j, ρ x (pt j) ≤ B := by
    have h : ∀ j, ∃ C, ∀ x ∈ S, ρ x (pt j) ≤ C := fun j ↦ by
      obtain ⟨C, hC⟩ := (isCompact_closedBall y₀ (r : ℝ)).exists_bound_of_continuousOn
        (f := fun x ↦ ρ x (pt j)) (hρ.comp (Continuous.prodMk_left _)).continuousOn
      exact ⟨C, fun x hx ↦ (le_abs_self _).trans (hC x hx)⟩
    choose C hC using h
    refine ⟨∑ j, |C j|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun x hx j ↦ ?_⟩
    exact (hC j x hx).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun j ↦ |C j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)))
  have hpos : ∀ᵐ x ∂μ, ∑ j, K (f x) j = 1 := by
    have h := ae_fst_measureReal_ne_zero P' f
    rw [hP'f] at h
    filter_upwards [h] with x hx
    exact sum_cellKernel P' hf hg (by rwa [hP'f])
  have hout : ∀ x ∉ S, ∑ j, K (f x) j = 1 → K (f x) 0 = 1 := fun x hx h ↦ by
    rw [(hf0 x).2 hx] at h ⊢
    rwa [Finset.sum_eq_single 0 (fun j _ hj ↦ hK00 j hj) (by simp)] at h
  have houtF : ∀ x ∉ S, ∑ j, K (f x) j = 1 → ∑ j, K (f x) j * ρ x (pt j) = ρ x y₀ :=
    fun x hx h ↦ by
      rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by
        rw [(hf0 x).2 hx, hK00 j hj, zero_mul]) (by simp), hout x hx h, one_mul]
      rfl
  -- the evaluation of the discrete system on the cells
  let ρd : Fin (m + 1) → Fin (m + 1) → ℝ := fun i j ↦ if i = 0 then 0 else ρ (pt i) (pt j)
  have hF0 : ∀ x, 0 ≤ ∑ j, K (f x) j * ρ x (pt j) := fun x ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hK0 _ _) (hρ₀ _ _)
  have hFle : ∀ᵐ x ∂μ, ∑ j, K (f x) j * ρ x (pt j) ≤
      ∑ j, K (f x) j * ρd (f x) j + ε / 4 + Sᶜ.indicator (fun x ↦ ρ x y₀) x := by
    filter_upwards [hpos] with x hx
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hxS), add_zero]
      have h1 : ∑ j, K (f x) j * ρ x (pt j) ≤ ∑ j, K (f x) j * (ρd (f x) j + ε / 4) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hj : K (f x) j = 0
        · simp [hj]
        refine mul_le_mul_of_nonneg_left ?_ (hK0 _ _)
        have hfx : f x ≠ 0 := fun h ↦ (hf0 x).1 h hxS
        simp only [ρd, hfx, ite_false]
        have hyS : pt j ∈ closedBall y₀ ((r : ℝ) + 1) := by
          rcases hcell _ _ hj with h | ⟨y, hyS, hy⟩
          · rw [h]; exact mem_closedBall_self (by positivity)
          · rw [mem_closedBall]
            have h1 := dist_triangle (pt j) y y₀
            rw [dist_comm (pt j) y] at h1
            have h2 := mem_closedBall.1 hyS
            have h3 : δ ≤ 1 := min_le_right _ _
            linarith
        have hb : ∀ x', dist x x' ≤ δ → x' ∈ closedBall y₀ ((r : ℝ) + 1) := fun x' h ↦ by
          rw [mem_closedBall]
          have h1 := dist_triangle x' x y₀
          rw [dist_comm x' x] at h1
          have h2 := mem_closedBall.1 hxS
          have h3 : δ ≤ 1 := min_le_right _ _
          linarith
        have h := hUC (x, pt j) ⟨hb x (by simp [hδ.le]), hyS⟩ (pt (f x), pt j)
          ⟨hb _ (hfin x hxS), hyS⟩
          (max_le ((hfin x hxS).trans (min_le_left _ _)) (by simp [hδ₀.le]))
        rw [Real.dist_eq] at h
        have := (abs_le.1 h).2
        simp only [Function.uncurry_apply_pair] at this
        linarith
      refine h1.trans_eq ?_
      simp only [mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, hx, one_mul]
    · rw [Set.indicator_of_mem (Set.mem_compl hxS), houtF x hxS hx]
      have h1 : ∑ j, K (f x) j * ρd (f x) j = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [ρd, (hf0 x).2 hxS]
      rw [h1]
      linarith
  have hFm : Measurable fun x ↦ ∑ j, K (f x) j * ρ x (pt j) :=
    Finset.measurable_sum _ fun j _ ↦ ((measurable_of_finite fun i ↦ K i j).comp hf).mul
      (hρ.comp (Continuous.prodMk_left _)).measurable
  have hDi : Integrable (fun x ↦ ∑ j, K (f x) j * ρd (f x) j) μ := by
    have h : Measurable fun x ↦ ∑ j, K (f x) j * ρd (f x) j :=
      (measurable_of_finite fun i ↦ ∑ j, K i j * ρd i j).comp hf
    refine Integrable.of_bound h.aestronglyMeasurable (∑ i, ‖∑ j, K i j * ρd i j‖)
      (ae_of_all _ fun x ↦ ?_)
    exact Finset.single_le_sum (f := fun i ↦ ‖∑ j, K i j * ρd i j‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ (f x))
  have hRi : Integrable (Sᶜ.indicator fun x ↦ ρ x y₀) μ := href.indicator hSm.compl
  have hbound : Integrable (fun x ↦ ∑ j, K (f x) j * ρd (f x) j + ε / 4 +
      Sᶜ.indicator (fun x ↦ ρ x y₀) x) μ := (hDi.add (integrable_const _)).add hRi
  have hFi : Integrable (fun x ↦ ∑ j, K (f x) j * ρ x (pt j)) μ := by
    refine hbound.mono' hFm.aestronglyMeasurable ?_
    filter_upwards [hFle] with x hx
    rwa [Real.norm_of_nonneg (hF0 x)]
  refine ⟨m + 1, m + 1, f, pt, K, q, B, hf, hK0, fun j ↦ measureReal_nonneg, ?_, ?_, ?_, hFi, ?_⟩
  · have h := integral_comp_fintype P'.snd hg fun _ ↦ 1
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h
    exact h.symm
  · filter_upwards [hpos] with x hx
    refine ⟨hx, fun j hj ↦ ⟨snd_measureReal_ne_zero P' hg hj, ?_⟩⟩
    by_cases hxS : x ∈ S
    · have h1 : ∑ j', K (f x) j' * ρ x (pt j') ≤ B := by
        calc ∑ j', K (f x) j' * ρ x (pt j') ≤ ∑ j', K (f x) j' * B :=
              Finset.sum_le_sum fun j' _ ↦ mul_le_mul_of_nonneg_left (hB x hxS j') (hK0 _ _)
          _ = B := by rw [← Finset.sum_mul, hx, one_mul]
      have h2 := hF0 x
      have h3 := hρ₀ x (pt j)
      have h4 := hB x hxS j
      rw [abs_le]
      constructor <;> linarith
    · have h1 : j = 0 := by
        by_contra h
        rw [(hf0 x).2 hxS] at hj
        exact hj (hK00 j h)
      rw [houtF x hxS hx, h1]
      simpa [pt] using hB0
  · have h := integral_sum_cellKernel_mul_log P' hf hg
    rw [hP'f] at h
    change ∫ x, ∑ j, cellKernel P' f g (f x) j *
      log (cellKernel P' f g (f x) j / P'.snd.real (g ⁻¹' {j})) ∂μ ≤ _
    rw [h]
    have h1 := (ofReal_partitionMutualInfo_le P' hf hg).trans hIP
    have h2 : mutualInfoMeasure P + ENNReal.ofReal ε ≠ ⊤ := by simp [hI]
    have h3 := (ENNReal.ofReal_le_iff_le_toReal h2).1 h1
    rwa [ENNReal.toReal_add hI ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le] at h3
  · have h1 : ∫ x, ∑ j, K (f x) j * ρ x (pt j) ∂μ ≤
        ∫ x, ∑ j, K (f x) j * ρd (f x) j ∂μ + ε / 4 + ∫ x in Sᶜ, ρ x y₀ ∂μ := by
      refine (integral_mono_ae hFi hbound hFle).trans_eq ?_
      have e1 := integral_add (hDi.add (integrable_const (ε / 4))) hRi
      have e2 := integral_add hDi (integrable_const (μ := μ) (ε / 4))
      simp only [Pi.add_apply] at e1
      rw [e1, e2, integral_indicator hSm.compl]
      simp
    have h2 : ∫ x, ∑ j, K (f x) j * ρd (f x) j ∂μ = ∫ z, ρd (f z.1) (g z.2) ∂P' := by
      have h := integral_sum_cellKernel_mul P' hf hg ρd
      rwa [hP'f] at h
    -- the two systems agree on the messages of the ball
    have hrest : P'.restrict (Prod.fst ⁻¹' S) = P.restrict (Prod.fst ⁻¹' S) := by
      refine Measure.ext_of_lintegral _ fun F hF ↦ ?_
      have e : (Prod.fst ⁻¹' S : Set (E × E)) = S ×ˢ Set.univ := by ext; simp
      rw [e, hP', hP, Measure.setLIntegral_compProd hF hSm .univ,
        Measure.setLIntegral_compProd hF hSm .univ]
      refine setLIntegral_congr_fun hSm fun x hx ↦ ?_
      simp only [hκin x hx]
    have hSm' : MeasurableSet (Prod.fst ⁻¹' S : Set (E × E)) := measurable_fst hSm
    have h3 : ∫ z, ρd (f z.1) (g z.2) ∂P' = ∫ z in Prod.fst ⁻¹' S, ρd (f z.1) (g z.2) ∂P := by
      rw [← hrest, ← integral_indicator hSm']
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      by_cases hz : z.1 ∈ S
      · rw [Set.indicator_of_mem (s := Prod.fst ⁻¹' S) hz]
      · rw [Set.indicator_of_notMem (s := Prod.fst ⁻¹' S) hz]
        simp [ρd, (hf0 z.1).2 hz]
    have hTm : MeasurableSet (Prod.snd ⁻¹' Sᶜ : Set (E × E)) := measurable_snd hSm.compl
    have hTi : Integrable ((Prod.snd ⁻¹' Sᶜ).indicator fun z : E × E ↦ ρ z.1 y₀) P :=
      hreP.indicator hTm
    have hHi : Integrable (fun z ↦ ρ z.1 z.2 +
        (Prod.snd ⁻¹' Sᶜ).indicator (fun z : E × E ↦ ρ z.1 y₀) z + ε / 4) P :=
      (hκ.add hTi).add (integrable_const _)
    have hH0 : ∀ z, 0 ≤ ρ z.1 z.2 +
        (Prod.snd ⁻¹' Sᶜ).indicator (fun z : E × E ↦ ρ z.1 y₀) z + ε / 4 := fun z ↦ by
      have h1 := hρ₀ z.1 z.2
      have h2 := Set.indicator_nonneg (s := Prod.snd ⁻¹' Sᶜ) (f := fun z : E × E ↦ ρ z.1 y₀)
        (fun z _ ↦ hρ₀ z.1 y₀) z
      linarith
    have hdm : Measurable fun z : E × E ↦ ρd (f z.1) (g z.2) :=
      (measurable_of_finite fun p : Fin (m + 1) × Fin (m + 1) ↦ ρd p.1 p.2).comp
        (hf.prodMap hg)
    have hle : ∀ z : E × E, z.1 ∈ S → ρd (f z.1) (g z.2) ≤ ρ z.1 z.2 +
        (Prod.snd ⁻¹' Sᶜ).indicator (fun z : E × E ↦ ρ z.1 y₀) z + ε / 4 := fun z hz ↦ by
      have hfz : f z.1 ≠ 0 := fun h ↦ (hf0 _).1 h hz
      simp only [ρd, hfz, ite_false]
      by_cases hz2 : z.2 ∈ S
      · rw [Set.indicator_of_notMem (s := Prod.snd ⁻¹' Sᶜ) (Set.notMem_compl_iff.2 hz2)]
        have := (abs_le.1 (hUC' _ _ _ _ hz (hfin _ hz) hz2 (hgin _ hz2))).1
        linarith
      · rw [Set.indicator_of_mem (s := Prod.snd ⁻¹' Sᶜ) (Set.mem_compl hz2), hgout _ hz2]
        have h1 := (abs_le.1 (hUC' _ _ _ _ hz (hfin _ hz) hy₀S
          (by simp [hδ.le] : dist y₀ y₀ ≤ δ))).1
        have h2 := hρ₀ z.1 z.2
        linarith
    have hρd0 : ∀ i j, 0 ≤ ρd i j := fun i j ↦ by
      simp only [ρd]; split_ifs
      · exact le_rfl
      · exact hρ₀ _ _
    have h4 : ∫ z in Prod.fst ⁻¹' S, ρd (f z.1) (g z.2) ∂P ≤
        ∫ z, ρ z.1 z.2 ∂P + ε / 4 + ε / 4 := by
      calc ∫ z in Prod.fst ⁻¹' S, ρd (f z.1) (g z.2) ∂P
          ≤ ∫ z in Prod.fst ⁻¹' S, (ρ z.1 z.2 +
            (Prod.snd ⁻¹' Sᶜ).indicator (fun z : E × E ↦ ρ z.1 y₀) z + ε / 4) ∂P := by
            refine setIntegral_mono_on ?_ hHi.integrableOn hSm' hle
            refine hHi.integrableOn.mono' hdm.aestronglyMeasurable ?_
            filter_upwards [ae_restrict_mem hSm'] with z hz
            rw [Real.norm_of_nonneg (hρd0 _ _)]
            exact hle z hz
        _ ≤ ∫ z, (ρ z.1 z.2 +
            (Prod.snd ⁻¹' Sᶜ).indicator (fun z : E × E ↦ ρ z.1 y₀) z + ε / 4) ∂P :=
            setIntegral_le_integral hHi (ae_of_all _ hH0)
        _ ≤ _ := by
            have e1 := integral_add (hκ.add hTi) (integrable_const (μ := P) (ε / 4))
            have e2 := integral_add hκ hTi
            simp only [Pi.add_apply] at e1
            rw [e1, e2, integral_indicator hTm]
            simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
            linarith
    rw [h2, h3] at h1
    linarith

end Cells

end InformationTheory
