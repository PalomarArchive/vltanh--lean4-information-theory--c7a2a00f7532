module

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.MeasureTheory.Function.SimpleFuncDense
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Order.Antisymmetrization
public import Mathlib.Topology.UrysohnsLemma

/-! # Numerical representation of an ordering of systems

A criterion of fidelity orders the systems of transmission: of two systems, either the first has
higher fidelity, or the second, or they have equal fidelity, a total preorder on the joint laws. A
total preorder need not be represented by a real function: the lexicographic order of the plane is
not, since a representation would give each first coordinate a nonempty open interval of values,
the intervals pairwise disjoint, and the reals contain no uncountable family of disjoint nonempty
open intervals. A total preorder on a second countable space whose upper and lower sets are closed
has a continuous real representation (Debreu 1954, 1964). The joint laws carry the topology of
convergence in distribution, which is second countable when the signals take values in a second
countable metrizable space (the Lévy–Prokhorov metric is separable).

## Main statements

* `InformationTheory.not_exists_lex_representation`
* `InformationTheory.exists_continuous_representation`: Debreu's theorem.
* `InformationTheory.secondCountableTopology_probabilityMeasure`
-/

@[expose] public section

open MeasureTheory Topology

namespace InformationTheory

/-- The lexicographic order of the plane has no representation by a real function. -/
theorem not_exists_lex_representation :
    ¬ ∃ v : ℝ × ℝ → ℝ, ∀ a b : ℝ × ℝ, (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)) ↔ v a ≤ v b := by
  rintro ⟨v, hv⟩
  have h1 : ∀ x : ℝ, v (x, 0) < v (x, 1) := fun x ↦ by
    rw [← not_le, ← hv]
    norm_num
  have h2 : ∀ x y : ℝ, x < y → v (x, 1) < v (y, 0) := fun x y hxy ↦ by
    rw [← not_le, ← hv]
    simp [hxy.not_gt, hxy.ne']
  choose q hq1 hq2 using fun x ↦ exists_rat_btwn (h1 x)
  have hq : StrictMono q := fun x y hxy ↦ by
    have := (hq2 x).trans ((h2 x y hxy).trans (hq1 y))
    exact_mod_cast this
  exact not_countable (hq.injective.countable (α := ℝ))

/-- In a linear order with the order topology, two points `a < b` are separated by a continuous
monotone function with values in `[0, 1]`: the construction of Urysohn's lemma carried out with
lower sets. -/
theorem exists_continuous_monotone_of_lt {L : Type*} [LinearOrder L] [TopologicalSpace L]
    [OrderTopology L] {a b : L} (hab : a < b) :
    ∃ f : L → ℝ, Continuous f ∧ Monotone f ∧ f a = 0 ∧ f b = 1 ∧ ∀ x, f x ∈ Set.Icc (0 : ℝ) 1 := by
  let P : Set L → Set L → Prop := fun c u ↦ IsLowerSet c ∧ IsLowerSet u
  let c₀ : Urysohns.CU P :=
    { C := Set.Iic a
      U := Set.Iio b
      P_C_U := ⟨IsLowerSet.Iic a, IsLowerSet.Iio b⟩
      closed_C := isClosed_Iic
      open_U := isOpen_Iio
      subset := fun x hx ↦ lt_of_le_of_lt hx hab
      hP := by
        intro c u hc hP hu hcu
        by_cases h : c = u
        · subst h
          exact ⟨c, hu, subset_rfl, by rw [hc.closure_eq], hP, by rw [hc.closure_eq]; exact hP⟩
        · obtain ⟨d, hdu, hdc⟩ : ∃ d ∈ u, d ∉ c := by
            by_contra! h'
            exact h (hcu.antisymm h')
          have hcl : closure (Set.Iio d) ⊆ Set.Iic d :=
            closure_minimal (fun x hx ↦ le_of_lt hx) isClosed_Iic
          refine ⟨Set.Iio d, isOpen_Iio, fun x hx ↦ ?_, fun x hx ↦ hP.2 (hcl hx) hdu,
            ⟨hP.1, IsLowerSet.Iio d⟩, fun x y hyx hx ↦ ?_, hP.2⟩
          · exact lt_of_not_ge fun hdx ↦ hdc (hP.1 hdx hx)
          · rcases hyx.eq_or_lt with rfl | hyx
            · exact hx
            · exact subset_closure (hyx.trans_le (hcl hx)) }
  have hmono : ∀ (n : ℕ) (c : Urysohns.CU P), Monotone (c.approx n) := by
    intro n
    induction n with
    | zero =>
      intro c x y hxy
      simp only [Urysohns.CU.approx]
      by_cases hy : y ∈ c.U
      · rw [Set.indicator_of_notMem (by simpa using c.P_C_U.2 hxy hy),
          Set.indicator_of_notMem (by simpa using hy)]
      · rw [Set.indicator_of_mem (by simpa using hy : y ∈ c.Uᶜ)]
        exact Set.indicator_le_self' (fun _ _ ↦ zero_le_one) x
    | succ n ih =>
      intro c x y hxy
      simp only [Urysohns.CU.approx]
      exact midpoint_le_midpoint (ih _ hxy) (ih _ hxy)
  refine ⟨c₀.lim, c₀.continuous_lim, fun x y hxy ↦ ?_, c₀.lim_of_mem_C a (Set.self_mem_Iic),
    c₀.lim_of_notMem_U b (by exact lt_irrefl b), c₀.lim_mem_Icc⟩
  exact le_of_tendsto_of_tendsto' (c₀.tendsto_approx_atTop x) (c₀.tendsto_approx_atTop y)
    fun n ↦ hmono n c₀ hxy

/-- **Debreu's theorem** (Debreu 1954, 1964). On a second countable topological space, a total
preorder whose upper and lower sets are closed is represented by a continuous real function. Proof:
for each pair `a < b`, Urysohn's construction with lower sets gives a continuous monotone function
`f` with `f a < f b`; the open sets `{(x, y) | f x < f y}` cover the set of the pairs `x < y`, so a
countable family `fₖ` of these functions suffices, and `∑ₖ 2⁻ᵏ fₖ` represents the order. -/
theorem exists_continuous_representation {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] (r : X → X → Prop) (htot : ∀ a b, r a b ∨ r b a)
    (htrans : ∀ a b c, r a b → r b c → r a c)
    (hclosed : ∀ a, IsClosed {b | r b a} ∧ IsClosed {b | r a b}) :
    ∃ v : X → ℝ, Continuous v ∧ ∀ a b, r a b ↔ v a ≤ v b := by
  classical
  let : Preorder X :=
    { le := r
      le_refl := fun a ↦ (htot a a).elim id id
      le_trans := htrans }
  have : Std.Total (α := X) (· ≤ ·) := ⟨htot⟩
  let L := Antisymmetrization X (· ≤ ·)
  let π : X → L := toAntisymmetrization (· ≤ ·)
  let : TopologicalSpace L := Preorder.topology L
  have : OrderTopology L := ⟨rfl⟩
  have hπle : ∀ a b, π a ≤ π b ↔ r a b := fun a b ↦ toAntisymmetrization_le_toAntisymmetrization_iff
  have hπ : Continuous π := by
    refine continuous_generateFrom_iff.2 ?_
    rintro _ ⟨a, rfl | rfl⟩
    · induction a using Quotient.inductionOn with | _ a => ?_
      have : π ⁻¹' Set.Ioi (π a) = {b | r b a}ᶜ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_compl_iff, Set.mem_ofPred_eq, ← hπle,
          not_le]
      exact this ▸ (hclosed a).1.isOpen_compl
    · induction a using Quotient.inductionOn with | _ a => ?_
      have : π ⁻¹' Set.Iio (π a) = {b | r a b}ᶜ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_compl_iff, Set.mem_ofPred_eq, ← hπle,
          not_le]
      exact this ▸ (hclosed a).2.isOpen_compl
  -- a continuous monotone function for each pair
  have hsep : ∀ p : {p : X × X // π p.1 < π p.2}, ∃ f : X → ℝ, Continuous f ∧
      (∀ x y, r x y → f x ≤ f y) ∧ f p.1.1 < f p.1.2 ∧ ∀ x, f x ∈ Set.Icc (0 : ℝ) 1 := fun p ↦ by
    obtain ⟨f, hf, hm, h0, h1, h01⟩ := exists_continuous_monotone_of_lt p.2
    refine ⟨f ∘ π, hf.comp hπ, fun x y hxy ↦ hm ((hπle x y).2 hxy), ?_, fun x ↦ h01 _⟩
    simp only [Function.comp, h0, h1, zero_lt_one]
  choose f hfc hfm hflt hf01 using hsep
  -- countably many of them suffice
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun p : {p : X × X // π p.1 < π p.2} ↦ {q : X × X | f p q.1 < f p q.2})
    fun p ↦ isOpen_lt ((hfc p).comp continuous_fst) ((hfc p).comp continuous_snd)
  have hcov : ∀ x y, π x < π y → ∃ p ∈ T, f p x < f p y := fun x y hxy ↦ by
    have h : (x, y) ∈ ⋃ p, {q : X × X | f p q.1 < f p q.2} :=
      Set.mem_iUnion.2 ⟨⟨(x, y), hxy⟩, hflt _⟩
    rw [← hTU] at h
    simpa using h
  have := hT.to_subtype
  let : Encodable T := Encodable.ofCountable T
  obtain ⟨w, hw0, c, hw, -⟩ := posSumOfEncodable (show (0 : ℝ) < 1 from one_pos) T
  have hle : ∀ (p : T) (x : X), ‖w p * f p x‖ ≤ w p := fun p x ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (hw0 p).le (hf01 p x).1)]
    exact mul_le_of_le_one_right (hw0 p).le (hf01 p x).2
  have hs : ∀ x, Summable fun p : T ↦ w p * f p x := fun x ↦
    Summable.of_norm_bounded hw.summable (hle · x)
  refine ⟨fun x ↦ ∑' p : T, w p * f p x,
    continuous_tsum (fun p ↦ continuous_const.mul (hfc p)) hw.summable hle, fun a b ↦ ?_⟩
  constructor
  · intro h
    exact (hs a).tsum_le_tsum (fun p ↦ mul_le_mul_of_nonneg_left (hfm p a b h) (hw0 p).le) (hs b)
  · intro h
    by_contra hn
    have hba : π b < π a := lt_of_not_ge fun h' ↦ hn ((hπle a b).1 h')
    obtain ⟨p, hpT, hp⟩ := hcov b a hba
    refine absurd h (not_le.2 ?_)
    refine Summable.tsum_lt_tsum (i := (⟨p, hpT⟩ : T)) (fun p ↦ mul_le_mul_of_nonneg_left
      (hfm p b a ((hπle b a).1 hba.le)) (hw0 p).le) ?_ (hs b) (hs a)
    exact mul_lt_mul_of_pos_left hp (hw0 _)

/-- The topology of convergence in distribution on the probability measures of a second countable
metrizable Borel space is second countable. Proof: the Lévy–Prokhorov metric makes it a metric
space, so separability suffices. The finite combinations of Dirac masses at the points of a dense
sequence are the union of the continuous images of the standard simplices, and they are dense: `P`
is the limit of its images by the maps to a nearest point among the first terms of the sequence. -/
theorem secondCountableTopology_probabilityMeasure (X : Type*) [TopologicalSpace X]
    [SecondCountableTopology X] [TopologicalSpace.PseudoMetrizableSpace X] [MeasurableSpace X]
    [BorelSpace X] : SecondCountableTopology (ProbabilityMeasure X) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · have : IsEmpty (ProbabilityMeasure X) := ⟨fun P ↦ by
      have h : (P : Measure X) Set.univ = 1 := measure_univ
      rw [Set.eq_empty_of_isEmpty (Set.univ : Set X), measure_empty] at h
      exact zero_ne_one h⟩
    infer_instance
  let : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  let e := TopologicalSpace.denseSeq X
  -- the finite combinations of Dirac masses
  let S : ℕ → Set (ℕ → ℝ) := fun N ↦ {w | (∀ i, 0 ≤ w i) ∧ ∑ i ∈ Finset.range (N + 1), w i = 1}
  have hprob : ∀ (N : ℕ) (w : S N), IsProbabilityMeasure
      (∑ i ∈ Finset.range (N + 1), ENNReal.ofReal (w.1 i) • Measure.dirac (e i)) := fun N w ↦ ⟨by
    simp only [sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ w.2.1 i, w.2.2, ENNReal.ofReal_one]⟩
  let Φ : (N : ℕ) → S N → ProbabilityMeasure X := fun N w ↦ ⟨_, hprob N w⟩
  have hΦint : ∀ N w (f : BoundedContinuousFunction X ℝ),
      ∫ x, f x ∂(Φ N w : Measure X) = ∑ i ∈ Finset.range (N + 1), w.1 i * f (e i) := fun N w f ↦ by
    change ∫ x, f x ∂(∑ i ∈ Finset.range (N + 1), ENNReal.ofReal (w.1 i) • Measure.dirac (e i)) = _
    rw [integral_finsetSum_measure (f := fun x ↦ f x) fun i _ ↦
      (f.integrable (Measure.dirac (e i))).smul_measure ENNReal.ofReal_ne_top]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_smul_measure, integral_dirac' _ _ f.continuous.stronglyMeasurable,
      ENNReal.toReal_ofReal (w.2.1 i), smul_eq_mul]
  have hΦ : ∀ N, Continuous (Φ N) := fun N ↦ by
    rw [continuous_iff_continuousAt]
    intro w
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f ↦ ?_
    simp only [hΦint]
    have : Continuous fun w : S N ↦ ∑ i ∈ Finset.range (N + 1), w.1 i * f (e i) :=
      continuous_finsetSum _ fun i _ ↦
        ((continuous_apply i).comp continuous_subtypeVal).mul continuous_const
    exact this.tendsto w
  have hsep : TopologicalSpace.IsSeparable (⋃ N, Set.range (Φ N)) :=
    .iUnion fun N ↦ TopologicalSpace.isSeparable_range (hΦ N)
  have hdense : Dense (⋃ N, Set.range (Φ N)) := fun P ↦ by
    let s : ℕ → SimpleFunc X X := fun N ↦ SimpleFunc.nearestPt e N
    let Q : ℕ → ProbabilityMeasure X := fun N ↦ P.map (s N)
    have hQ : Filter.Tendsto Q Filter.atTop (𝓝 P) := by
      refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f ↦ ?_
      have h1 : ∀ N, ∫ x, f x ∂(Q N : Measure X) = ∫ x, f (s N x) ∂(P : Measure X) := fun N ↦
        integral_map (s N).measurable.aemeasurable f.continuous.aestronglyMeasurable
      simp_rw [h1]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
        (fun N ↦ (f.continuous.measurable.comp (s N).measurable).aestronglyMeasurable)
        (integrable_const _) (fun N ↦ Filter.Eventually.of_forall fun x ↦ f.norm_coe_le_norm _)
        (Filter.Eventually.of_forall fun x ↦ (f.continuous.tendsto x).comp ?_)
      exact SimpleFunc.tendsto_nearestPt (TopologicalSpace.denseRange_denseSeq X x)
    refine mem_closure_of_tendsto hQ (Filter.Eventually.of_forall fun N ↦ Set.mem_iUnion.2 ⟨N, ?_⟩)
    let I := SimpleFunc.nearestPtInd e N
    have hI : ∀ x, I x ∈ Finset.range (N + 1) := fun x ↦
      Finset.mem_range_succ_iff.2 (SimpleFunc.nearestPtInd_le e N x)
    have hsum : ∑ i ∈ Finset.range (N + 1), (P : Measure X).real (I ⁻¹' {i}) = 1 := by
      rw [sum_measureReal_preimage_singleton _ fun i _ ↦ I.measurableSet_fiber i,
        Set.preimage_eq_univ_iff.2 (by rintro _ ⟨x, rfl⟩; exact hI x), probReal_univ]
    refine ⟨⟨fun i ↦ (P : Measure X).real (I ⁻¹' {i}), fun i ↦ measureReal_nonneg, hsum⟩, ?_⟩
    refine Subtype.ext (Measure.ext fun A hA ↦ ?_)
    change (∑ i ∈ Finset.range (N + 1), ENNReal.ofReal ((P : Measure X).real (I ⁻¹' {i})) •
      Measure.dirac (e i)) A = (P : Measure X).map (s N) A
    rw [Measure.map_apply (s N).measurable hA, sum_apply]
    have h2 : (s N) ⁻¹' A = ⋃ i ∈ Finset.range (N + 1), (I ⁻¹' {i}) ∩ {_x | e i ∈ A} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff,
        Set.mem_ofPred_eq, exists_prop]
      exact ⟨fun h ↦ ⟨I x, hI x, rfl, h⟩, fun ⟨i, _, hi, h⟩ ↦ by
        change e (I x) ∈ A
        rwa [hi]⟩
    rw [h2, measure_biUnion_finset]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_apply, ofReal_measureReal, Measure.dirac_apply' _ hA, smul_eq_mul]
      by_cases h : e i ∈ A <;> simp [h]
    · intro i _ j _ hij
      refine Set.disjoint_left.2 fun x hx hx' ↦ hij ?_
      exact (Set.mem_singleton_iff.1 hx.1).symm.trans (Set.mem_singleton_iff.1 hx'.1)
    · exact fun i _ ↦ (I.measurableSet_fiber i).inter (MeasurableSet.const _)
  have : TopologicalSpace.SeparableSpace (ProbabilityMeasure X) := by
    rw [← TopologicalSpace.isSeparable_univ_iff, ← hdense.closure_eq]
    exact hsep.closure
  let : PseudoMetricSpace (ProbabilityMeasure X) :=
    TopologicalSpace.pseudoMetrizableSpacePseudoMetric _
  exact UniformSpace.secondCountable_of_separable _

end InformationTheory
