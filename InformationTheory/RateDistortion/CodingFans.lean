module

public import InformationTheory.RateDistortion.Basic
public import InformationTheory.RateDistortion.CodingBlocks
public import InformationTheory.RateDistortion.CodingCells
public import InformationTheory.RateDistortion.CodingCovering
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Moments.Variance

/-! # The systems of a stationary ergodic source are concentrated

A system of transmission for the blocks of `n` samples of a stationary ergodic source, of mutual
information `I` and evaluation `v` for an average distance, gives systems for the messages of `N`
samples, for all large `N`, whose information density per sample is near `I / n` at most, and whose
evaluation is near `v` at most, with a probability near `1`
(`eventually_exists_concentrated_system`). This is what the coding theorem for concentrated systems
asks (`eventually_exists_sourceCode_of_concentrated`).

The system of the blocks is first replaced by a discrete one. A message is divided into blocks of
`n` samples taken in every phase (`messageBlock`), for the shift by `n` samples need not be ergodic;
the blocks are recovered independently by the discrete system, and the samples in no block as a
reference letter (`blockwiseSystem`). Given the message, the likelihood ratios and the evaluations
of the blocks are independent and bounded, and their sums are near their conditional averages
(Chebyshev's inequality, `pi_massMeasure_lt_sum_le`); the conditional averages are functions of the
blocks of the message, and their mean over the blocks converges by the ergodic theorem
(`tendsto_integral_abs_blockAverage_sub`). The likelihood ratio is that of the system and of words
whose blocks are drawn independently, not of the recovered messages themselves, whose blocks are
dependent; `measureReal_lt_llr_le` passes from one to the other.

## Main definitions

* `InformationTheory.messageBlock`, `InformationTheory.recoveredWord`
* `InformationTheory.massMeasure`: the measure on a finite type with given masses.
* `InformationTheory.blockwiseSystem`

## Main statements

* `InformationTheory.sum_recoveredWord`
* `InformationTheory.pi_massMeasure_lt_sum_le`, `InformationTheory.pi_massMeasure_le`
* `InformationTheory.absolutelyContinuous_compProd_of_finite`
* `InformationTheory.eventually_exists_concentrated_system`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal

namespace InformationTheory

section Vector

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- The measure on a finite type with the masses `p`. -/
noncomputable def massMeasure (p : ι → ℝ) : Measure ι :=
  ∑ j, ENNReal.ofReal (p j) • Measure.dirac j

theorem massMeasure_singleton {p : ι → ℝ} (j : ι) :
    massMeasure p {j} = ENNReal.ofReal (p j) := by
  classical
  simp only [massMeasure, sum_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton j), Set.indicator, Set.mem_singleton_iff,
    Pi.one_apply, mul_ite, mul_one, mul_zero]
  simp

private theorem massMeasure_real_singleton {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j) (j : ι) :
    (massMeasure p).real {j} = p j := by
  rw [measureReal_def, massMeasure_singleton, ENNReal.toReal_ofReal (hp j)]

omit [MeasurableSingletonClass ι] in
theorem isProbabilityMeasure_massMeasure {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j)
    (h1 : ∑ j, p j = 1) : IsProbabilityMeasure (massMeasure p) := by
  refine ⟨?_⟩
  simp only [massMeasure, sum_apply, smul_apply, smul_eq_mul, measure_univ,
    mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hp j, h1, ENNReal.ofReal_one]

private theorem integral_massMeasure {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j) (h1 : ∑ j, p j = 1)
    (F : ι → ℝ) : ∫ j, F j ∂(massMeasure p) = ∑ j, p j * F j := by
  have := isProbabilityMeasure_massMeasure hp h1
  rw [integral_fintype .of_finite]
  simp only [massMeasure_real_singleton hp, smul_eq_mul]

private theorem ae_massMeasure {p : ι → ℝ} : ∀ᵐ j ∂(massMeasure p), p j ≠ 0 := by
  rw [ae_iff, ← Set.biUnion_of_singleton {j | ¬ p j ≠ 0}]
  refine (measure_biUnion_null_iff (Set.to_countable _)).2 fun j hj ↦ ?_
  rw [massMeasure_singleton, not_not.1 hj, ENNReal.ofReal_zero]

variable {Λ : Type*} [Fintype Λ]

/-- **The law of large numbers for the letters of a word**, in the form of Chebyshev's inequality:
for independent letters `w λ` of laws `K λ`, let the quantities `b λ j` be within `B` of their
averages. Their sum exceeds its average by more than `ε` per letter with a probability at most
`B² / (ε² L)`, `L` being the number of letters. -/
theorem pi_massMeasure_lt_sum_le {K : Λ → ι → ℝ} (hK : ∀ i j, 0 ≤ K i j)
    (hK1 : ∀ i, ∑ j, K i j = 1) (b : Λ → ι → ℝ) {B : ℝ}
    (hb : ∀ i j, K i j ≠ 0 → |b i j - ∑ j', K i j' * b i j'| ≤ B) {ε : ℝ} (hε : 0 < ε)
    (hcard : 0 < Fintype.card Λ) :
    (Measure.pi fun i ↦ massMeasure (K i)).real
        {w | ∑ i, ∑ j, K i j * b i j + ε * Fintype.card Λ < ∑ i, b i (w i)} ≤
      B ^ 2 / (ε ^ 2 * Fintype.card Λ) := by
  have hprob : ∀ i, IsProbabilityMeasure (massMeasure (K i)) := fun i ↦
    isProbabilityMeasure_massMeasure (hK i) (hK1 i)
  let ν : Measure (Λ → ι) := Measure.pi fun i ↦ massMeasure (K i)
  set L : ℝ := (Fintype.card Λ : ℝ) with hLdef
  have hL0 : 0 < L := Nat.cast_pos.2 hcard
  have hmem : ∀ i, MemLp (b i) 2 (massMeasure (K i)) := fun i ↦ .of_discrete
  have hvar : Var[∑ i, fun w : Λ → ι ↦ b i (w i); ν] ≤ L * B ^ 2 := by
    rw [variance_sum_pi hmem]
    calc ∑ i, Var[b i; massMeasure (K i)] ≤ ∑ _i : Λ, B ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [variance_eq_integral (measurable_of_finite _).aemeasurable,
            integral_massMeasure (hK i) (hK1 i) (b i)]
          have h1 : ∀ᵐ j ∂(massMeasure (K i)), (b i j - ∑ j', K i j' * b i j') ^ 2 ≤ B ^ 2 := by
            filter_upwards [ae_massMeasure] with j hj
            exact sq_le_sq' (abs_le.1 (hb i j hj)).1 (abs_le.1 (hb i j hj)).2
          refine (integral_mono_ae .of_finite (integrable_const _) h1).trans_eq (by simp)
      _ = L * B ^ 2 := by simp [hLdef]
  have hmean : ∫ w, (∑ i, fun w : Λ → ι ↦ b i (w i)) w ∂ν = ∑ i, ∑ j, K i j * b i j := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ ↦ .of_finite]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← integral_massMeasure (hK i) (hK1 i)]
    exact integral_comp_eval (μ := fun i ↦ massMeasure (K i)) (i := i) (f := b i)
      (measurable_of_finite _).aestronglyMeasurable
  have hc := meas_ge_le_variance_div_sq (μ := ν) (X := ∑ i, fun w : Λ → ι ↦ b i (w i))
    .of_discrete (c := ε * L) (by positivity)
  rw [hmean] at hc
  have h2 : ν.real {w | ∑ i, ∑ j, K i j * b i j + ε * L < ∑ i, b i (w i)} ≤
      Var[∑ i, fun w : Λ → ι ↦ b i (w i); ν] / (ε * L) ^ 2 := by
    refine ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (by positivity))
      (le_trans (measure_mono fun w hw ↦ ?_) hc)
    simp only [Set.mem_ofPred_eq, Finset.sum_apply] at hw ⊢
    exact le_trans (by linarith) (le_abs_self _)
  refine h2.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 := mul_le_mul_of_nonneg_right hvar (by positivity : 0 ≤ ε ^ 2 * L)
  nlinarith

/-- **The likelihood ratio of two laws of words.** The words `w` of independent letters whose
likelihood ratio `∑ log (K λ (w λ) / q (w λ))` is at most `t` have, for the laws `K λ`, at most
`exp t` times their probability for the law `q`. -/
theorem pi_massMeasure_le {K : Λ → ι → ℝ} (hK : ∀ i j, 0 ≤ K i j) (hK1 : ∀ i, ∑ j, K i j = 1)
    {q : ι → ℝ} (hq : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1) (hKq : ∀ i j, K i j ≠ 0 → q j ≠ 0)
    (t : ℝ) (E : Set (Λ → ι)) :
    (Measure.pi fun i ↦ massMeasure (K i)) E ≤
      (Measure.pi fun i ↦ massMeasure (K i)) {w | t < ∑ i, log (K i (w i) / q (w i))} +
        ENNReal.ofReal (exp t) * (Measure.pi fun _ : Λ ↦ massMeasure q) E := by
  classical
  have hprob : ∀ i, IsProbabilityMeasure (massMeasure (K i)) := fun i ↦
    isProbabilityMeasure_massMeasure (hK i) (hK1 i)
  have hprobq := isProbabilityMeasure_massMeasure hq hq1
  let A' : Set (Λ → ι) := {w | ∑ i, log (K i (w i) / q (w i)) ≤ t}
  have hword : ∀ w ∈ A', ∏ i, K i (w i) ≤ exp t * ∏ i, q (w i) := fun w hw ↦ by
    by_cases h0 : ∃ i, K i (w i) = 0
    · obtain ⟨i, hi⟩ := h0
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hi]
      exact mul_nonneg (exp_pos _).le (Finset.prod_nonneg fun _ _ ↦ hq _)
    · push Not at h0
      have h1 : ∏ i, K i (w i) = exp (∑ i, log (K i (w i) / q (w i))) * ∏ i, q (w i) := by
        rw [exp_sum, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hqi := hKq i _ (h0 i)
        rw [exp_log (div_pos ((hK _ _).lt_of_ne' (h0 i)) ((hq _).lt_of_ne' hqi)),
          div_mul_cancel₀ _ hqi]
      rw [h1]
      exact mul_le_mul_of_nonneg_right (exp_le_exp.2 hw) (Finset.prod_nonneg fun _ _ ↦ hq _)
  have hsing : ∀ w ∈ A', (Measure.pi fun i ↦ massMeasure (K i)) {w} ≤
      ENNReal.ofReal (exp t) * (Measure.pi fun _ : Λ ↦ massMeasure q) {w} := fun w hw ↦ by
    rw [Measure.pi_singleton, Measure.pi_singleton]
    simp only [massMeasure_singleton]
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hK i _,
      ← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hq _, ← ENNReal.ofReal_mul (exp_pos t).le]
    exact ENNReal.ofReal_le_ofReal (hword w hw)
  have hsum : ∀ (m : Measure (Λ → ι)) (D : Set (Λ → ι)), m D = ∑ w with w ∈ D, m {w} :=
    fun m D ↦ by
      rw [sum_measure_singleton]
      congr 1
      ext; simp
  have h1 : (Measure.pi fun i ↦ massMeasure (K i)) (E ∩ A') ≤
      ENNReal.ofReal (exp t) * (Measure.pi fun _ : Λ ↦ massMeasure q) (E ∩ A') := by
    rw [hsum, hsum, Finset.mul_sum]
    refine Finset.sum_le_sum fun w hw ↦ hsing w ?_
    have hw' : w ∈ E ∩ A' := by simpa using hw
    exact hw'.2
  calc (Measure.pi fun i ↦ massMeasure (K i)) E
      ≤ (Measure.pi fun i ↦ massMeasure (K i)) ({w | t < ∑ i, log (K i (w i) / q (w i))} ∪
          (E ∩ A')) := measure_mono fun w hw ↦ by
        by_cases h : t < ∑ i, log (K i (w i) / q (w i))
        · exact Or.inl h
        · exact Or.inr ⟨hw, not_lt.1 h⟩
    _ ≤ _ := (measure_union_le _ _).trans
        (add_le_add_right (h1.trans (by gcongr; exact Set.inter_subset_left)) _)

end Vector

/-- A system whose recovered messages belong to a finite set has a joint law with a density for the
product of its marginals. -/
theorem absolutelyContinuous_compProd_of_finite {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass β] (μ : Measure α) [IsProbabilityMeasure μ]
    (κ : Kernel α β) [IsMarkovKernel κ] {S : Set β} (hS : S.Finite) (h : ∀ x, κ x Sᶜ = 0) :
    μ ⊗ₘ κ ≪ μ.prod (κ ∘ₘ μ) := by
  have hq : IsProbabilityMeasure (κ ∘ₘ μ) := by rw [← Measure.snd_compProd]; infer_instance
  rw [← Measure.compProd_const]
  refine Measure.AbsolutelyContinuous.compProd_right ?_
  have h1 : ∀ y ∈ S, ∀ᵐ x ∂μ, (κ ∘ₘ μ) {y} = 0 → κ x {y} = 0 := fun y _ ↦ by
    by_cases h0 : (κ ∘ₘ μ) {y} = 0
    · have h2 := h0
      rw [Measure.bind_apply (measurableSet_singleton y) κ.measurable.aemeasurable,
        lintegral_eq_zero_iff (κ.measurable_coe (measurableSet_singleton y))] at h2
      filter_upwards [h2] with x hx _ using hx
    · exact ae_of_all _ fun x hx ↦ absurd hx h0
  filter_upwards [(ae_ball_iff hS.countable).2 h1] with x hx
  refine Measure.AbsolutelyContinuous.mk fun D _ hD ↦ ?_
  rw [Kernel.const_apply] at hD
  have h3 : κ x (D ∩ S) = 0 := by
    rw [← Set.biUnion_of_singleton (D ∩ S)]
    refine (measure_biUnion_null_iff (hS.subset Set.inter_subset_right).countable).2 fun y hy ↦ ?_
    exact hx y hy.2 (measure_mono_null (Set.singleton_subset_iff.2 hy.1) hD)
  refine le_antisymm ?_ zero_le
  calc κ x D ≤ κ x ((D ∩ S) ∪ Sᶜ) := measure_mono fun y hy ↦ by
        by_cases hyS : y ∈ S
        · exact Or.inl ⟨hy, hyS⟩
        · exact Or.inr hyS
    _ ≤ _ := measure_union_le _ _
    _ = 0 := by rw [h3, h x, add_zero]

section Words

variable {n K N : ℕ}

/-- The position in the message of the sample `j` of the block `a`. -/
def blockIndex (h : n * (n * (K + 1)) ≤ N) (z : (Fin n × Fin K) × Fin n) : Fin N :=
  ⟨blockStart n K z.1 + z.2, (blockStart_add_lt z.1 z.2).trans_le h⟩

theorem blockIndex_injective (h : n * (n * (K + 1)) ≤ N) : Function.Injective (blockIndex h) :=
  fun _ _ hz ↦ blockStart_add_injective n K (congrArg Fin.val hz)

/-- The block `a` of the message `x`. -/
def messageBlock (h : n * (n * (K + 1)) ≤ N) (a : Fin n × Fin K) (x : Fin N → ℝ) : Fin n → ℝ :=
  fun j ↦ x (blockIndex h (a, j))

theorem measurable_messageBlock (h : n * (n * (K + 1)) ≤ N) (a : Fin n × Fin K) :
    Measurable (messageBlock h a) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

/-- The recovered word made of the blocks `u a`, and of the reference letter `y₀` at the samples
that are in no block. -/
noncomputable def recoveredWord (h : n * (n * (K + 1)) ≤ N) (y₀ : ℝ)
    (u : Fin n × Fin K → Fin n → ℝ) : Fin N → ℝ :=
  Function.extend (blockIndex h) (fun z ↦ u z.1 z.2) fun _ ↦ y₀

/-- The distance of a message from a recovered word is the sum over the blocks and over the samples
that are in no block. -/
theorem sum_recoveredWord (h : n * (n * (K + 1)) ≤ N) (hn : 0 < n) (d : ℝ → ℝ → ℝ) (y₀ : ℝ)
    (u : Fin n × Fin K → Fin n → ℝ) (x : Fin N → ℝ) :
    ∑ i, d (x i) (recoveredWord h y₀ u i) =
      n * ∑ a, blockDistortion d (messageBlock h a x) (u a) +
        ∑ i ∈ (Finset.univ.map ⟨blockIndex h, blockIndex_injective h⟩)ᶜ, d (x i) y₀ := by
  classical
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← Finset.sum_add_sum_compl (Finset.univ.map ⟨blockIndex h, blockIndex_injective h⟩)]
  congr 1
  · rw [Finset.sum_map, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [blockDistortion, mul_div_cancel₀ _ hn']
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Function.Embedding.coeFn_mk, recoveredWord,
      (blockIndex_injective h).extend_apply, messageBlock]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [recoveredWord, Function.extend_apply']
    rintro ⟨z, hz⟩
    simp only [Finset.mem_compl, Finset.mem_map, Finset.mem_univ, true_and, not_exists] at hi
    exact hi z hz

end Words

section Blockwise

variable {n K N : ℕ}

/-- The system that recovers the blocks of a message independently, each by a system for the blocks
of `n` samples given by the laws `Q i` of the recovered blocks `y j` for the cells `f x = i`, and
the samples in no block as the reference letter `y₀`. -/
noncomputable def blockwiseSystem {k l : ℕ} (h : n * (n * (K + 1)) ≤ N) (y₀ : ℝ)
    {f : (Fin n → ℝ) → Fin k} (hf : Measurable f) (y : Fin l → Fin n → ℝ)
    (Q : Fin k → Fin l → ℝ) : Kernel (Fin N → ℝ) (Fin N → ℝ) :=
  ((Kernel.ofFunOfCountable fun u : Fin n × Fin K → Fin k ↦
      Measure.pi fun a ↦ massMeasure (Q (u a))).comap (fun x a ↦ f (messageBlock h a x))
    (Measurable.of_eval fun a ↦ hf.comp (measurable_messageBlock h a))).map
      fun w ↦ recoveredWord h y₀ fun a ↦ y (w a)

variable {k l : ℕ} (h : n * (n * (K + 1)) ≤ N) (y₀ : ℝ) {f : (Fin n → ℝ) → Fin k}
  (hf : Measurable f) (y : Fin l → Fin n → ℝ) {Q : Fin k → Fin l → ℝ}

theorem blockwiseSystem_apply (x : Fin N → ℝ) {D : Set (Fin N → ℝ)} (hD : MeasurableSet D) :
    blockwiseSystem h y₀ hf y Q x D =
      (Measure.pi fun a ↦ massMeasure (Q (f (messageBlock h a x))))
        {w | (recoveredWord h y₀ fun a ↦ y (w a)) ∈ D} := by
  rw [blockwiseSystem, Kernel.map_apply' _ (measurable_of_finite _) _ hD, Kernel.comap_apply]
  rfl

theorem isMarkovKernel_blockwiseSystem (hQ : ∀ i j, 0 ≤ Q i j) (hQ1 : ∀ i, ∑ j, Q i j = 1) :
    IsMarkovKernel (blockwiseSystem h y₀ hf y Q) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  have := fun a : Fin n × Fin K ↦ isProbabilityMeasure_massMeasure
    (hQ (f (messageBlock h a x))) (hQ1 _)
  rw [blockwiseSystem_apply h y₀ hf y x .univ]
  simp

/-- The recovered letters are those of the blocks `y j` and the reference letter. -/
theorem recoveredWord_mem (u : Fin n × Fin K → Fin l) (i : Fin N) :
    recoveredWord h y₀ (fun a ↦ y (u a)) i ∈
      insert y₀ (Finset.univ.image fun p : Fin l × Fin n ↦ y p.1 p.2) := by
  classical
  by_cases hi : ∃ z, blockIndex h z = i
  · obtain ⟨z, rfl⟩ := hi
    rw [recoveredWord, (blockIndex_injective h).extend_apply]
    exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(u z.1, z.2), Finset.mem_univ _, rfl⟩)
  · rw [recoveredWord, Function.extend_apply' _ _ _ hi]
    exact Finset.mem_insert_self _ _

theorem blockwiseSystem_compl_range (x : Fin N → ℝ) :
    blockwiseSystem h y₀ hf y Q x
      (Set.range fun u : Fin n × Fin K → Fin l ↦ recoveredWord h y₀ fun a ↦ y (u a))ᶜ = 0 := by
  rw [blockwiseSystem_apply h y₀ hf y x (Set.finite_range _).measurableSet.compl]
  have h1 : {w : Fin n × Fin K → Fin l | (recoveredWord h y₀ fun a ↦ y (w a)) ∈ (Set.range
      fun u : Fin n × Fin K → Fin l ↦ recoveredWord h y₀ fun a ↦ y (u a))ᶜ} = ∅ :=
    Set.eq_empty_of_forall_notMem fun w hw ↦ hw ⟨w, rfl⟩
  rw [h1, measure_empty]

end Blockwise

variable {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
  {X : ℤ → Ω → ℝ}

theorem isProbabilityMeasure_map_sampleBlock (hX : ∀ k, Measurable (X k)) (n : ℕ) :
    IsProbabilityMeasure (prob.map (sampleBlock X n)) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_sampleBlock hX n).aemeasurable).2
    inferInstance

omit [IsProbabilityMeasure prob] in
/-- Any `n` successive samples of a stationary source have the law of the first `n`. -/
theorem measurePreserving_successive (hX : ∀ k, Measurable (X k))
    (hstat : IsStationarySequence X prob) (n m : ℕ) :
    MeasurePreserving (fun ω (j : Fin n) ↦ X ((m + (j : ℕ) : ℕ) : ℤ) ω) prob
      (prob.map (sampleBlock X n)) := by
  refine ⟨Measurable.of_eval fun _ ↦ hX _, ?_⟩
  have h := (IsStationarySequence.identDistrib hX hstat m).comp
    (u := fun (x : ℤ → ℝ) (j : Fin n) ↦ x ((j : ℕ) : ℤ))
    (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
  refine Eq.trans ?_ h.map_eq
  congr 1
  ext ω j
  simp only [Function.comp_apply]
  congr 1
  push_cast
  ring

omit [IsProbabilityMeasure prob] in
/-- The blocks of a message have the law of the first `n` samples. -/
theorem measurePreserving_messageBlock (hX : ∀ k, Measurable (X k))
    (hstat : IsStationarySequence X prob) {n K N : ℕ} (h : n * (n * (K + 1)) ≤ N)
    (a : Fin n × Fin K) :
    MeasurePreserving (messageBlock h a) (prob.map (sampleBlock X N))
      (prob.map (sampleBlock X n)) := by
  refine ⟨measurable_messageBlock h a, ?_⟩
  rw [Measure.map_map (measurable_messageBlock h a) (measurable_sampleBlock hX N)]
  exact (measurePreserving_successive hX hstat n (blockStart n K a)).map_eq

omit [IsProbabilityMeasure prob] in
/-- Each sample of a message has the law of the first one. -/
theorem measurePreserving_sample (hX : ∀ k, Measurable (X k))
    (hstat : IsStationarySequence X prob) {N : ℕ} (i : Fin N) :
    MeasurePreserving (fun x : Fin N → ℝ ↦ x i) (prob.map (sampleBlock X N))
      (prob.map (X 0)) := by
  refine ⟨measurable_pi_apply _, ?_⟩
  rw [Measure.map_map (measurable_pi_apply _) (measurable_sampleBlock hX N)]
  exact (IsStationarySequence.identDistrib_apply hX hstat i).map_eq

/-- **Concentrated systems.** Let `κ` be a system of transmission for the blocks of `n` samples of a
stationary ergodic source, of finite mutual information `I` and of finite evaluation `v` for a
continuous nonnegative distance `d`, with a reference letter `y₀`. For every `ε₁ > 0` there is a
finite set `F` of letters such that, for every `ε > 0` and all large `N`, there is a system for the
messages of `N` samples whose recovered letters are in `F`, whose information density exceeds
`(I / n + ε₁ + ε) N` with a probability at most `ε`, and whose evaluation exceeds `v + ε₁ + ε` with
a probability at most `ε`. The set `F` is that of the letters of the recovered blocks of one
discrete system, with `y₀`. -/
theorem eventually_exists_concentrated_system (hX : ∀ k, Measurable (X k))
    (herg : IsErgodicSequence X prob)
    {d : ℝ → ℝ → ℝ} (hd : Continuous (Function.uncurry d)) (hd₀ : ∀ x y, 0 ≤ d x y) {y₀ : ℝ}
    (href : Integrable (fun ω ↦ d (X 0 ω) y₀) prob) {n : ℕ} (hn : 0 < n)
    {κ : Kernel (Fin n → ℝ) (Fin n → ℝ)} [IsMarkovKernel κ]
    (hκ : Integrable (fun z ↦ blockDistortion d z.1 z.2) (prob.map (sampleBlock X n) ⊗ₘ κ))
    (hI : mutualInfoMeasure (prob.map (sampleBlock X n) ⊗ₘ κ) ≠ ⊤) {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ F : Finset ℝ, y₀ ∈ F ∧ ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∃ κN : Kernel (Fin N → ℝ) (Fin N → ℝ),
      IsMarkovKernel κN ∧ prob.map (sampleBlock X N) ⊗ₘ κN ≪
        (prob.map (sampleBlock X N)).prod (κN ∘ₘ prob.map (sampleBlock X N)) ∧
      (prob.map (sampleBlock X N) ⊗ₘ κN).real {z | ¬ ∀ i, z.2 i ∈ F} ≤ ε ∧
      (prob.map (sampleBlock X N) ⊗ₘ κN).real {z |
        ((mutualInfoMeasure (prob.map (sampleBlock X n) ⊗ₘ κ)).toReal / n + ε₁ + ε) * N <
          llr (prob.map (sampleBlock X N) ⊗ₘ κN)
            ((prob.map (sampleBlock X N)).prod (κN ∘ₘ prob.map (sampleBlock X N))) z} ≤ ε ∧
      (prob.map (sampleBlock X N) ⊗ₘ κN).real {z |
        ∫ z, blockDistortion d z.1 z.2 ∂(prob.map (sampleBlock X n) ⊗ₘ κ) + ε₁ + ε <
          blockDistortion d z.1 z.2} ≤ ε := by
  classical
  have hprobN := isProbabilityMeasure_map_sampleBlock (prob := prob) hX
  have hstat : IsStationarySequence X prob := herg.toMeasurePreserving
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set ν := prob.map (sampleBlock X n) with hν
  set I := (mutualInfoMeasure (ν ⊗ₘ κ)).toReal with hIdef
  set v := ∫ z, blockDistortion d z.1 z.2 ∂(ν ⊗ₘ κ) with hv
  have hI0 : 0 ≤ I := ENNReal.toReal_nonneg
  have hv0 : 0 ≤ v := integral_nonneg fun z ↦
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ hd₀ _ _) hn'.le
  -- the distance from the reference letter
  let a₀ : ℝ → ℝ := fun t ↦ d t y₀
  have ha₀ : ∀ t, 0 ≤ a₀ t := fun t ↦ hd₀ t y₀
  have ham : Measurable a₀ := (hd.comp (Continuous.prodMk_left y₀)).measurable
  have hai : Integrable a₀ (prob.map (X 0)) :=
    (integrable_map_measure ham.aestronglyMeasurable (hX 0).aemeasurable).2 href
  set A := ∫ t, a₀ t ∂(prob.map (X 0)) with hA
  have hA0 : 0 ≤ A := integral_nonneg ha₀
  have hxi : ∀ (N : ℕ) (i : Fin N), Integrable (fun x : Fin N → ℝ ↦ a₀ (x i))
      (prob.map (sampleBlock X N)) := fun N i ↦
    (measurePreserving_sample hX hstat i).integrable_comp_of_integrable hai
  have hxA : ∀ (N : ℕ) (i : Fin N), ∫ x, a₀ (x i) ∂(prob.map (sampleBlock X N)) = A :=
    fun N i ↦ integral_comp_of_preserving (measurePreserving_sample hX hstat i) hai.1
  have href' : Integrable (fun x : Fin n → ℝ ↦ blockDistortion d x fun _ ↦ y₀)
      (prob.map (sampleBlock X n)) :=
    (integrable_finsetSum _ fun i _ ↦ hxi n i).div_const _
  have hρc : Continuous (Function.uncurry (blockDistortion (n := n) d)) := by
    unfold blockDistortion
    refine Continuous.div_const (continuous_finsetSum _ fun i _ ↦ ?_) _
    exact hd.comp (((continuous_apply i).comp continuous_fst).prodMk
      ((continuous_apply i).comp continuous_snd) : Continuous fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦
        (z.1 i, z.2 i))
  have hρ₀ : ∀ x y : Fin n → ℝ, 0 ≤ blockDistortion d x y := fun x y ↦
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ hd₀ _ _) hn'.le
  -- the discrete representation of the system
  obtain ⟨k, l, f, y, Q₀, q, B, hf, hQ₀, hq, hq1, hae₀, hG₀, hFi₀, hF₀⟩ :=
    exists_discreteSystem hρc hρ₀ href' hκ hI hε₁
  let Q : Fin k → Fin l → ℝ := fun i ↦ if ∑ j, Q₀ i j = 1 then Q₀ i else q
  have hQ : ∀ i j, 0 ≤ Q i j := fun i j ↦ by
    simp only [Q]; split_ifs
    · exact hQ₀ i j
    · exact hq j
  have hQ1 : ∀ i, ∑ j, Q i j = 1 := fun i ↦ by
    simp only [Q]; split_ifs with h
    · exact h
    · exact hq1
  have hQQ : ∀ᵐ x ∂ν, Q₀ (f x) = Q (f x) := by
    filter_upwards [hae₀] with x hx
    simp only [Q, hx.1, ite_true]
  let G : (Fin n → ℝ) → ℝ := fun x ↦ ∑ j, Q (f x) j * log (Q (f x) j / q j)
  let F : (Fin n → ℝ) → ℝ := fun x ↦ ∑ j, Q (f x) j * blockDistortion d x (y j)
  have hG : ∫ x, G x ∂ν ≤ I + ε₁ := by
    refine (integral_congr_ae ?_).trans_le hG₀
    filter_upwards [hQQ] with x hx
    simp only [G, hx]
  have hFe : (fun x ↦ ∑ j, Q₀ (f x) j * blockDistortion d x (y j)) =ᵐ[ν] F := by
    filter_upwards [hQQ] with x hx
    simp only [F, hx]
  have hFi : Integrable F ν := hFi₀.congr hFe
  have hF : ∫ x, F x ∂ν ≤ v + ε₁ := (integral_congr_ae hFe).symm.trans_le hF₀
  have hae : ∀ᵐ x ∂ν, ∀ j, Q (f x) j ≠ 0 → q j ≠ 0 ∧
      |blockDistortion d x (y j) - ∑ j', Q (f x) j' * blockDistortion d x (y j')| ≤ B := by
    filter_upwards [hae₀, hQQ] with x hx hx'
    rw [← hx']; exact hx.2
  have hGm : Measurable G :=
    (measurable_of_finite fun i ↦ ∑ j, Q i j * log (Q i j / q j)).comp hf
  have hρy : ∀ j, Measurable fun x ↦ blockDistortion d x (y j) := fun j ↦
    (hρc.comp (Continuous.prodMk_left (y j))).measurable
  have hFm : Measurable F := Finset.measurable_sum _ fun j _ ↦
    ((measurable_of_finite fun i ↦ Q i j).comp hf).mul (hρy j)
  have hGi : Integrable G ν := by
    refine Integrable.of_bound hGm.aestronglyMeasurable
      (∑ i, ‖∑ j, Q i j * log (Q i j / q j)‖) (ae_of_all _ fun x ↦ ?_)
    exact Finset.single_le_sum (f := fun i ↦ ‖∑ j, Q i j * log (Q i j / q j)‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ (f x))
  obtain ⟨S, hSν, hSm, hSsub⟩ := hae.exists_measurable_mem
  -- a common bound of the deviations
  let R : ℝ := ∑ i, ∑ j, |log (Q i j / q j)|
  have hR : ∀ i j, |log (Q i j / q j)| ≤ R := fun i j ↦
    (Finset.single_le_sum (f := fun j ↦ |log (Q i j / q j)|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum
        (f := fun i ↦ ∑ j, |log (Q i j / q j)|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
  let B' : ℝ := max B (2 * R)
  have hb1 : ∀ i j, |log (Q i j / q j) - ∑ j', Q i j' * log (Q i j' / q j')| ≤ B' := fun i j ↦ by
    have h1 : |∑ j', Q i j' * log (Q i j' / q j')| ≤ R := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j', |Q i j' * log (Q i j' / q j')| ≤ ∑ j', Q i j' * R := by
            refine Finset.sum_le_sum fun j' _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (hQ _ _)]
            exact mul_le_mul_of_nonneg_left (hR _ _) (hQ _ _)
        _ = R := by rw [← Finset.sum_mul, hQ1, one_mul]
    refine le_trans ?_ (le_max_right _ _)
    exact (abs_sub _ _).trans (by linarith [hR i j])
  refine ⟨insert y₀ (Finset.univ.image fun p : Fin l × Fin n ↦ y p.1 p.2),
    Finset.mem_insert_self _ _, fun ε hε ↦ ?_⟩
  set η := ε / 5 with hη'
  have hη : 0 < η := by positivity
  have hKN : Tendsto (fun N : ℕ ↦ N / (n * n) - 1) atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp (Nat.tendsto_div_const_atTop (by positivity))
  -- the exceptional messages and words
  have hlim : Tendsto (fun K : ℕ ↦
      (∫ ω, |(∑ a : Fin n × Fin K, G fun j ↦ X ((blockStart n K a + (j : ℕ) : ℕ) : ℤ) ω) /
          (n * K) - ∫ x, G x ∂ν| ∂prob) / η +
      (∫ ω, |(∑ a : Fin n × Fin K, F fun j ↦ X ((blockStart n K a + (j : ℕ) : ℕ) : ℤ) ω) /
          (n * K) - ∫ x, F x ∂ν| ∂prob) / η +
      B' ^ 2 / (η ^ 2 * (n * K)) + 2 * exp (-(η * (n * K)))) atTop (𝓝 0) := by
    have h1 := (tendsto_integral_abs_blockAverage_sub hX herg hn hGm hGi).div_const η
    have h2 := (tendsto_integral_abs_blockAverage_sub hX herg hn hFm hFi).div_const η
    have h3 : Tendsto (fun K : ℕ ↦ (n : ℝ) * K) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hn'
    have h4 : Tendsto (fun K : ℕ ↦ B' ^ 2 / (η ^ 2 * (n * K))) atTop (𝓝 0) :=
      (h3.const_mul_atTop (by positivity)).const_div_atTop _
    have h5 : Tendsto (fun K : ℕ ↦ 2 * exp (-(η * (n * K)))) atTop (𝓝 (2 * 0)) :=
      (tendsto_exp_neg_atTop_nhds_zero.comp (h3.const_mul_atTop hη)).const_mul 2
    simpa using ((h1.add h2).add h4).add h5
  have hlarge : ∀ᶠ N : ℕ in atTop, 2 * (n : ℝ) ^ 2 * A / η / N ≤ ε / 2 :=
    (tendsto_const_div_atTop_nhds_zero_nat _).eventually (ge_mem_nhds (by positivity))
  filter_upwards [hKN.eventually (hlim.eventually (ge_mem_nhds (by positivity : 0 < ε / 2))),
    hKN.eventually (eventually_gt_atTop 0), hlarge, eventually_ge_atTop (n * n),
    eventually_gt_atTop 0] with N h1 hK h2 h3 hN0
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  set K := N / (n * n) - 1 with hKdef
  have hnn : 0 < n * n := by positivity
  have hdiv : 1 ≤ N / (n * n) := (Nat.one_le_div_iff hnn).2 h3
  have hK1 : K + 1 = N / (n * n) := Nat.sub_add_cancel hdiv
  have hN : n * (n * (K + 1)) ≤ N := by
    rw [← mul_assoc, hK1]
    exact Nat.mul_div_le N _
  have hN2 : N < n * n * (K + 2) := by
    have := Nat.lt_mul_div_succ N hnn
    rwa [← hK1] at this
  have hK' : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hL : (0 : ℝ) < n * K := mul_pos hn' hK'
  have hcard : (Fintype.card (Fin n × Fin K) : ℝ) = n * K := by simp
  set νN := prob.map (sampleBlock X N) with hνN
  let avg : ((Fin n → ℝ) → ℝ) → (Fin N → ℝ) → ℝ := fun φ x ↦
    (∑ a : Fin n × Fin K, φ (messageBlock hN a x)) / (n * K)
  have havgm : ∀ φ, Measurable φ → Measurable (avg φ) := fun φ hφ ↦
    (Finset.measurable_sum _ fun a _ ↦ hφ.comp (measurable_messageBlock hN a)).div_const _
  have havgi : ∀ φ, Integrable φ ν → Integrable (avg φ) νN := fun φ hφ ↦
    (integrable_finsetSum _ fun a _ ↦
      (measurePreserving_messageBlock hX hstat hN a).integrable_comp_of_integrable hφ).div_const _
  -- the ergodic theorem, by Markov's inequality
  have hmarkov : ∀ φ, Measurable φ → Integrable φ ν →
      νN.real {x | η < |avg φ x - ∫ x, φ x ∂ν|} ≤
        (∫ ω, |(∑ a : Fin n × Fin K, φ fun j ↦ X ((blockStart n K a + (j : ℕ) : ℕ) : ℤ) ω) /
          (n * K) - ∫ x, φ x ∂ν| ∂prob) / η := by
    intro φ hφ hφi
    have h1 : Integrable (fun x ↦ |avg φ x - ∫ x, φ x ∂ν|) νN :=
      ((havgi φ hφi).sub (integrable_const _)).abs
    have h2 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x ↦ abs_nonneg _) h1 η
    have h3 : ∫ x, |avg φ x - ∫ x, φ x ∂ν| ∂νN =
        ∫ ω, |(∑ a : Fin n × Fin K, φ fun j ↦ X ((blockStart n K a + (j : ℕ) : ℕ) : ℤ) ω) /
          (n * K) - ∫ x, φ x ∂ν| ∂prob := by
      have h4 : Measurable fun x ↦ |avg φ x - ∫ x, φ x ∂ν| :=
        continuous_abs.measurable.comp ((havgm φ hφ).sub_const _)
      rw [hνN, integral_map (measurable_sampleBlock hX N).aemeasurable h4.aestronglyMeasurable]
      rfl
    rw [← h3, le_div_iff₀ hη, mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun x hx ↦ ?_) hη.le) h2
    rw [Set.mem_ofPred_eq] at hx ⊢
    exact hx.le
  -- the samples in no block
  let J₀ : Finset (Fin N) := (Finset.univ.map ⟨blockIndex hN, blockIndex_injective hN⟩)ᶜ
  have hJ₀ : (J₀.card : ℝ) ≤ 2 * n ^ 2 := by
    have h4 : J₀.card + n * K * n = N := by
      have := Finset.card_add_card_compl
        (Finset.univ.map ⟨blockIndex hN, blockIndex_injective hN⟩)
      simp only [Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at this
      simp only [J₀]
      omega
    have h5 : J₀.card ≤ 2 * n ^ 2 := by nlinarith
    exact_mod_cast h5
  have hsm : Measurable fun x : Fin N → ℝ ↦ ∑ i ∈ J₀, a₀ (x i) :=
    Finset.measurable_sum _ fun i _ ↦ ham.comp (measurable_pi_apply i)
  have hJ₀m : νN.real {x | N * η < ∑ i ∈ J₀, a₀ (x i)} ≤ 2 * (n : ℝ) ^ 2 * A / η / N := by
    have h4 : Integrable (fun x : Fin N → ℝ ↦ ∑ i ∈ J₀, a₀ (x i)) νN :=
      integrable_finsetSum _ fun i _ ↦ hxi N i
    have h5 := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun x ↦ Finset.sum_nonneg fun i _ ↦ ha₀ _) h4 (N * η)
    have h6 : ∫ x, ∑ i ∈ J₀, a₀ (x i) ∂νN = J₀.card * A := by
      rw [integral_finsetSum _ fun i _ ↦ hxi N i, Finset.sum_congr rfl fun i _ ↦ hxA N i]
      simp
    rw [h6] at h5
    have h7 : νN.real {x | N * η < ∑ i ∈ J₀, a₀ (x i)} ≤ νN.real {x | N * η ≤ ∑ i ∈ J₀, a₀ (x i)} :=
      measureReal_mono fun x hx ↦ by
        rw [Set.mem_ofPred_eq] at hx ⊢
        exact hx.le
    rw [div_div, le_div_iff₀ (by positivity)]
    calc _ ≤ (N * η) * νN.real {x | N * η ≤ ∑ i ∈ J₀, a₀ (x i)} := by
          rw [mul_comm, mul_comm η]; exact mul_le_mul_of_nonneg_left h7 (by positivity)
      _ ≤ _ := h5.trans (mul_le_mul_of_nonneg_right hJ₀ hA0)
  -- the typical messages
  let G₁ : Set (Fin N → ℝ) := ((⋂ a, messageBlock hN a ⁻¹' S) ∩
    ({x | |avg G x - ∫ x, G x ∂ν| ≤ η} ∩ {x | |avg F x - ∫ x, F x ∂ν| ≤ η})) ∩
      {x | ∑ i ∈ J₀, a₀ (x i) ≤ N * η}
  have hmset : ∀ φ, Measurable φ → MeasurableSet {x | |avg φ x - ∫ x, φ x ∂ν| ≤ η} :=
    fun φ hφ ↦ measurableSet_le (continuous_abs.measurable.comp ((havgm φ hφ).sub_const _))
      measurable_const
  have hG₁m : MeasurableSet G₁ :=
    ((MeasurableSet.iInter fun a ↦ measurable_messageBlock hN a hSm).inter
      ((hmset G hGm).inter (hmset F hFm))).inter (measurableSet_le hsm measurable_const)
  let c : ℝ := B' ^ 2 / (η ^ 2 * (n * K))
  have hc0 : 0 ≤ c := by positivity
  let s : ℝ := η * (n * K)
  have hδ₁ : νN.real G₁ᶜ + c + 2 * exp (-s) ≤ ε := by
    have h4 : νN.real (⋃ a, messageBlock hN a ⁻¹' Sᶜ) = 0 := by
      rw [measureReal_eq_zero_iff]
      refine measure_iUnion_null fun a ↦ ?_
      rw [(measurePreserving_messageBlock hX hstat hN a).measure_preimage
        hSm.compl.nullMeasurableSet]
      exact hSν
    have h5 : G₁ᶜ ⊆ ((⋃ a, messageBlock hN a ⁻¹' Sᶜ) ∪
        ({x | η < |avg G x - ∫ x, G x ∂ν|} ∪ {x | η < |avg F x - ∫ x, F x ∂ν|})) ∪
          {x | N * η < ∑ i ∈ J₀, a₀ (x i)} := fun x hx ↦ by
      by_contra h
      simp only [Set.mem_union, not_or, Set.mem_iUnion, not_exists, Set.mem_preimage,
        Set.mem_compl_iff, not_not, Set.mem_ofPred_eq, not_lt] at h
      exact hx ⟨⟨Set.mem_iInter.2 h.1.1, h.1.2⟩, h.2⟩
    have h6 := (measureReal_mono (μ := νN) h5).trans (measureReal_union_le _ _)
    have h7 := measureReal_union_le (μ := νN) (⋃ a, messageBlock hN a ⁻¹' Sᶜ)
      ({x | η < |avg G x - ∫ x, G x ∂ν|} ∪ {x | η < |avg F x - ∫ x, F x ∂ν|})
    have h8 := measureReal_union_le (μ := νN) {x | η < |avg G x - ∫ x, G x ∂ν|}
      {x | η < |avg F x - ∫ x, F x ∂ν|}
    have h9 := hmarkov G hGm hGi
    have h10 := hmarkov F hFm hFi
    simp only [c, s]
    linarith
  -- the words of a typical message
  have hprobP : ∀ x : Fin N → ℝ, ∀ a : Fin n × Fin K,
      IsProbabilityMeasure (massMeasure (Q (f (messageBlock hN a x)))) := fun x a ↦
    isProbabilityMeasure_massMeasure (hQ _) (hQ1 _)
  let P : (Fin N → ℝ) → Measure (Fin n × Fin K → Fin l) := fun x ↦
    Measure.pi fun a ↦ massMeasure (Q (f (messageBlock hN a x)))
  have hprobP' : ∀ x, IsProbabilityMeasure (P x) := fun x ↦ by
    simp only [P]; infer_instance
  let t : ℝ := n * K * (I + ε₁ + 2 * η)
  have ht0 : 0 ≤ t := by positivity
  have hcI : ∀ x ∈ G₁, P x {w | t < ∑ a, log (Q (f (messageBlock hN a x)) (w a) / q (w a))} ≤
      ENNReal.ofReal c := by
    rintro x ⟨⟨hxS, hxG, hxF⟩, hxJ⟩
    rw [Set.mem_ofPred_eq] at hxG hxF hxJ
    have h4 := pi_massMeasure_lt_sum_le (Λ := Fin n × Fin K)
      (K := fun a j ↦ Q (f (messageBlock hN a x)) j) (fun a j ↦ hQ _ _) (fun a ↦ hQ1 _)
      (fun a j ↦ log (Q (f (messageBlock hN a x)) j / q j)) (B := B') (fun a j _ ↦ hb1 _ _) hη
      (by exact_mod_cast hcard ▸ hL)
    rw [hcard] at h4
    have h5 : ∑ a : Fin n × Fin K, G (messageBlock hN a x) ≤ n * K * (I + ε₁ + η) := by
      have h6 := (abs_le.1 hxG).2
      have h7 : avg G x ≤ I + ε₁ + η := by linarith
      rwa [div_le_iff₀ hL, mul_comm] at h7
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal (le_trans (measureReal_mono fun w hw ↦ ?_) h4)
    rw [Set.mem_ofPred_eq] at hw
    refine lt_of_le_of_lt ?_ hw
    change ∑ a : Fin n × Fin K, G (messageBlock hN a x) + η * (n * K) ≤ _
    simp only [t]
    linarith
  have hcE : ∀ x ∈ G₁, P x {w | v + ε₁ + ε <
      blockDistortion d x (recoveredWord hN y₀ fun a ↦ y (w a))} ≤ ENNReal.ofReal c := by
    rintro x ⟨⟨hxS, hxG, hxF⟩, hxJ⟩
    rw [Set.mem_ofPred_eq] at hxG hxF hxJ
    have hx := fun a ↦ hSsub _ (Set.mem_iInter.1 hxS a)
    have h4 := pi_massMeasure_lt_sum_le (Λ := Fin n × Fin K)
      (K := fun a j ↦ Q (f (messageBlock hN a x)) j) (fun a j ↦ hQ _ _) (fun a ↦ hQ1 _)
      (fun a j ↦ blockDistortion d (messageBlock hN a x) (y j)) (B := B')
      (fun a j hj ↦ (hx a j hj).2.trans (le_max_left _ _)) hη (by exact_mod_cast hcard ▸ hL)
    rw [hcard] at h4
    have h5 : ∑ a : Fin n × Fin K, F (messageBlock hN a x) ≤ n * K * (v + ε₁ + η) := by
      have h6 := (abs_le.1 hxF).2
      have h7 : avg F x ≤ v + ε₁ + η := by linarith
      rwa [div_le_iff₀ hL, mul_comm] at h7
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal (le_trans (measureReal_mono fun w hw ↦ ?_) h4)
    by_contra hcon
    rw [Set.mem_ofPred_eq, not_lt] at hcon
    have h6 : ∑ a : Fin n × Fin K, blockDistortion d (messageBlock hN a x) (y (w a)) ≤
        n * K * (v + ε₁ + 2 * η) := by
      refine hcon.trans ?_
      change ∑ a : Fin n × Fin K, F (messageBlock hN a x) + η * (n * K) ≤ _
      linarith
    have h7 : blockDistortion d x (recoveredWord hN y₀ fun a ↦ y (w a)) ≤ v + ε₁ + 3 * η := by
      rw [blockDistortion, sum_recoveredWord hN hn, div_le_iff₀ hN']
      have h8 : (n : ℝ) * (n * K) ≤ N := by
        have h9 : n * (n * K) ≤ N := by nlinarith
        exact_mod_cast h9
      have h10 : (n : ℝ) * ∑ a, blockDistortion d (messageBlock hN a x) (y (w a)) ≤
          N * (v + ε₁ + 2 * η) := by
        refine (mul_le_mul_of_nonneg_left h6 hn'.le).trans ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h8 (by positivity)
      have h11 : ∑ i ∈ J₀, a₀ (x i) ≤ N * η := hxJ
      simp only [J₀, a₀] at h11
      linarith
    rw [Set.mem_ofPred_eq] at hw
    linarith
  -- the system for the messages of `N` samples
  set κN := blockwiseSystem hN y₀ hf y Q with hκN
  have hκM : IsMarkovKernel κN := isMarkovKernel_blockwiseSystem hN y₀ hf y hQ hQ1
  set JN := νN ⊗ₘ κN with hJN
  have hfst : JN.fst = νN := Measure.fst_compProd _ _
  have hsnd : JN.snd = κN ∘ₘ νN := Measure.snd_compProd _ _
  have hJD : ∀ D, MeasurableSet D → JN D =
      ∫⁻ x, P x {w | (x, recoveredWord hN y₀ fun a ↦ y (w a)) ∈ D} ∂νN := fun D hD ↦ by
    rw [hJN, Measure.compProd_apply hD]
    refine lintegral_congr fun x ↦ ?_
    rw [hκN, blockwiseSystem_apply hN y₀ hf y x (measurable_prodMk_left hD)]
    rfl
  have hac : JN ≪ νN.prod (κN ∘ₘ νN) :=
    absolutelyContinuous_compProd_of_finite νN κN (Set.finite_range _)
      (blockwiseSystem_compl_range hN y₀ hf y)
  have hGc : ∫⁻ x, (G₁ᶜ.indicator (fun _ ↦ 1) x + ENNReal.ofReal c) ∂νN =
      ENNReal.ofReal (νN.real G₁ᶜ + c) := by
    rw [lintegral_add_right _ measurable_const, lintegral_indicator_const hG₁m.compl,
      ENNReal.ofReal_add measureReal_nonneg hc0, ofReal_measureReal]
    simp
  refine ⟨κN, hκM, hac, ?_, ?_, ?_⟩
  · have h4 : JN {z | ¬ ∀ i, z.2 i ∈
        insert y₀ (Finset.univ.image fun p : Fin l × Fin n ↦ y p.1 p.2)} = 0 := by
      have h5 : MeasurableSet {z : (Fin N → ℝ) × (Fin N → ℝ) | ¬ ∀ i, z.2 i ∈
          insert y₀ (Finset.univ.image fun p : Fin l × Fin n ↦ y p.1 p.2)} := by
        have h6 : MeasurableSet {z : (Fin N → ℝ) × (Fin N → ℝ) | ∀ i, z.2 i ∈
            insert y₀ (Finset.univ.image fun p : Fin l × Fin n ↦ y p.1 p.2)} := by
          rw [Set.ofPred_forall]
          exact MeasurableSet.iInter fun i ↦ (Finset.measurableSet _).preimage
            ((measurable_pi_apply i).comp measurable_snd)
        exact h6.compl
      rw [hJD _ h5]
      refine (lintegral_congr fun x ↦ ?_).trans lintegral_zero
      have h6 : {w : Fin n × Fin K → Fin l | (x, recoveredWord hN y₀ fun a ↦ y (w a)) ∈
          {z : (Fin N → ℝ) × (Fin N → ℝ) | ¬ ∀ i, z.2 i ∈
            insert y₀ (Finset.univ.image fun p : Fin l × Fin n ↦ y p.1 p.2)}} = ∅ :=
        Set.eq_empty_of_forall_notMem fun w hw ↦ hw fun i ↦ recoveredWord_mem hN y₀ y w i
      rw [h6, measure_empty]
    rw [measureReal_def, h4]
    exact hε.le
  · -- the information density
    have hr : Measurable fun w : Fin n × Fin K → Fin l ↦ recoveredWord hN y₀ fun a ↦ y (w a) :=
      measurable_of_finite _
    have hprobq := isProbabilityMeasure_massMeasure hq hq1
    let q' : Measure (Fin N → ℝ) := (Measure.pi fun _ : Fin n × Fin K ↦ massMeasure q).map
      fun w ↦ recoveredWord hN y₀ fun a ↦ y (w a)
    have hq' : IsProbabilityMeasure q' :=
      (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 inferInstance
    have h4 := measureReal_lt_llr_le JN q' (by rwa [hfst, hsnd])
      (add_nonneg measureReal_nonneg hc0 : 0 ≤ νN.real G₁ᶜ + c) ht0 (by positivity : 0 ≤ s) ?_
    · rw [hfst, hsnd] at h4
      refine le_trans (measureReal_mono fun z hz ↦ ?_) (h4.trans hδ₁)
      rw [Set.mem_ofPred_eq] at hz ⊢
      refine lt_of_le_of_lt ?_ hz
      have h5 : (n : ℝ) * K ≤ N / n := by
        rw [le_div_iff₀ hn']
        have h6 : n * K * n ≤ N := by nlinarith
        exact_mod_cast h6
      have h7 : (N : ℝ) / n * (ε₁ + 4 * η) ≤ N * (ε₁ + 4 * η) := by
        refine mul_le_mul_of_nonneg_right (div_le_self hN'.le ?_) (by positivity)
        exact_mod_cast hn
      calc t + 2 * s = n * K * (I + (ε₁ + 4 * η)) := by simp only [t, s]; ring
        _ ≤ N / n * (I + (ε₁ + 4 * η)) := mul_le_mul_of_nonneg_right h5 (by positivity)
        _ ≤ (I / n + ε₁ + 4 * η) * N := by
            have h8 : (N : ℝ) / n * I = I / n * N := by ring
            linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hN'.le
    · intro D hD
      have h5 : (νN.prod q') D = ∫⁻ x, (Measure.pi fun _ : Fin n × Fin K ↦ massMeasure q)
          {w | (x, recoveredWord hN y₀ fun a ↦ y (w a)) ∈ D} ∂νN := by
        rw [Measure.prod_apply hD]
        refine lintegral_congr fun x ↦ ?_
        rw [Measure.map_apply hr (measurable_prodMk_left hD)]
        rfl
      have h6 : Measurable fun x ↦ G₁ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) x + ENNReal.ofReal c :=
        (measurable_const.indicator hG₁m.compl).add measurable_const
      rw [hfst, h5, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hGc,
        ← lintegral_add_left h6, hJD D hD]
      refine lintegral_mono fun x ↦ ?_
      by_cases hx : x ∈ G₁
      · have hxS := fun a ↦ hSsub _ (Set.mem_iInter.1 hx.1.1 a)
        refine (pi_massMeasure_le (K := fun a j ↦ Q (f (messageBlock hN a x)) j)
          (fun a j ↦ hQ _ _) (fun a ↦ hQ1 _) hq hq1 (fun a j hj ↦ (hxS a j hj).1) t _).trans ?_
        exact add_le_add ((hcI x hx).trans le_add_self) le_rfl
      · rw [Set.indicator_of_mem (Set.mem_compl hx), add_assoc]
        exact (prob_le_one (μ := P x)).trans le_self_add
  · -- the evaluation
    have h4 : MeasurableSet {z : (Fin N → ℝ) × (Fin N → ℝ) |
        v + ε₁ + ε < blockDistortion d z.1 z.2} :=
      measurableSet_lt measurable_const (measurable_uncurry_blockDistortion hd N)
    have h5 : JN {z | v + ε₁ + ε < blockDistortion d z.1 z.2} ≤
        ENNReal.ofReal (νN.real G₁ᶜ + c) := by
      rw [hJD _ h4, ← hGc]
      refine lintegral_mono fun x ↦ ?_
      by_cases hx : x ∈ G₁
      · exact (hcE x hx).trans le_add_self
      · rw [Set.indicator_of_mem (Set.mem_compl hx)]
        exact (prob_le_one (μ := P x)).trans le_self_add
    refine (ENNReal.toReal_le_of_le_ofReal (add_nonneg measureReal_nonneg hc0) h5).trans ?_
    linarith [exp_pos (-s)]

end InformationTheory
