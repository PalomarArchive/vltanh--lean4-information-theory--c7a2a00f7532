module

public import InformationTheory.RateDistortion.Basic
public import InformationTheory.RateDistortion.CodingBlocks
public import InformationTheory.RateDistortion.CodingCells
public import InformationTheory.RateDistortion.CodingCovering

/-! # Almost all messages are covered by the fans of the chosen points

A long message `x` of a stationary ergodic source, of `N` samples, is divided into blocks of `n`
samples taken in every phase (`messageBlock`), and a recovered word is made of one recovered block
for each of them, completed by a reference letter (`recoveredWord`). Let `κ` be a system of
transmission for the blocks of `n` samples, of mutual information `I` and evaluation `v`, and take
its discrete representation. By the law of large numbers the likelihood ratios and the evaluations
of almost every message are near `I` and `v` per block, so that a word of blocks drawn at random is
connected to the message with a probability at least `(1/2) exp (-L (I + 3η))`, for `L` blocks. With
`exp (L (I + 4η))` words drawn at random, all the messages but a set of small probability are
connected to one of the words, with an evaluation at most `v + 3η` per block
(`eventually_exists_words`).

## Main definitions

* `InformationTheory.messageBlock`, `InformationTheory.recoveredWord`

## Main statements

* `InformationTheory.sum_recoveredWord`
* `InformationTheory.eventually_exists_words`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal

namespace InformationTheory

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

/-- **Almost all messages are covered.** Let `κ` be a system of transmission for the blocks of `n`
samples of a stationary ergodic source, of finite mutual information `I` and of finite evaluation
`v` for a continuous nonnegative distance `d`, with a reference letter. For all `η, ξ > 0` and all
large `K`, and for every length `N ≥ n² (K + 1)`, there are `⌊exp (n K (I + 4η))⌋` words of `n K`
blocks such that the messages whose evaluation with each of the words exceeds `v + 3η` per block
have a probability at most `ξ`. The letters of the words lie in a finite set `F` that depends on
neither `K` nor `N`: the words are made of the recovered blocks of one discrete system. -/
theorem eventually_exists_words (hX : ∀ k, Measurable (X k)) (herg : IsErgodicSequence X prob)
    {d : ℝ → ℝ → ℝ} (hd : Continuous (Function.uncurry d)) (hd₀ : ∀ x y, 0 ≤ d x y) {n : ℕ}
    (hn : 0 < n) {y₀ : Fin n → ℝ}
    (href : Integrable (fun x ↦ blockDistortion d x y₀) (prob.map (sampleBlock X n)))
    {κ : Kernel (Fin n → ℝ) (Fin n → ℝ)} [IsMarkovKernel κ]
    (hκ : Integrable (fun z ↦ blockDistortion d z.1 z.2) (prob.map (sampleBlock X n) ⊗ₘ κ))
    (hI : mutualInfoMeasure (prob.map (sampleBlock X n) ⊗ₘ κ) ≠ ⊤) {η ξ : ℝ} (hη : 0 < η)
    (hξ : 0 < ξ) :
    ∃ F : Finset ℝ, ∀ᶠ K : ℕ in atTop, ∀ (N : ℕ) (h : n * (n * (K + 1)) ≤ N),
      ∃ c : Fin ⌊exp (n * K * ((mutualInfoMeasure (prob.map (sampleBlock X n) ⊗ₘ κ)).toReal +
          4 * η))⌋₊ → Fin n × Fin K → Fin n → ℝ, (∀ m a j, c m a j ∈ F) ∧
        (prob.map (sampleBlock X N)).real {x | ∀ m, ¬ ∑ a, blockDistortion d (messageBlock h a x)
          (c m a) ≤ n * K * (∫ z, blockDistortion d z.1 z.2 ∂(prob.map (sampleBlock X n) ⊗ₘ κ) +
            3 * η)} ≤ ξ := by
  classical
  have := isProbabilityMeasure_map_sampleBlock (prob := prob) hX
  have hstat : IsStationarySequence X prob := herg.toMeasurePreserving
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set ν := prob.map (sampleBlock X n) with hν
  set I := (mutualInfoMeasure (ν ⊗ₘ κ)).toReal with hIdef
  set v := ∫ z, blockDistortion d z.1 z.2 ∂(ν ⊗ₘ κ) with hv
  have hρc : Continuous (Function.uncurry (blockDistortion (n := n) d)) := by
    unfold blockDistortion
    refine Continuous.div_const (continuous_finsetSum _ fun i _ ↦ ?_) _
    exact hd.comp (((continuous_apply i).comp continuous_fst).prodMk
      ((continuous_apply i).comp continuous_snd) : Continuous fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦
        (z.1 i, z.2 i))
  have hρ₀ : ∀ x y : Fin n → ℝ, 0 ≤ blockDistortion d x y := fun x y ↦
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ hd₀ _ _) hn'.le
  -- the discrete representation of the system
  obtain ⟨k, l, f, y, Q, q, B, hf, hQ, hq, hq1, hae, hG, hFi, hF⟩ :=
    exists_discreteSystem hρc hρ₀ href hκ hI hη
  let G : (Fin n → ℝ) → ℝ := fun x ↦ ∑ j, Q (f x) j * log (Q (f x) j / q j)
  let F : (Fin n → ℝ) → ℝ := fun x ↦ ∑ j, Q (f x) j * blockDistortion d x (y j)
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
  -- the exceptional messages
  have hlim : Tendsto (fun K : ℕ ↦
      (∫ ω, |(∑ a : Fin n × Fin K, G fun j ↦ X ((blockStart n K a + (j : ℕ) : ℕ) : ℤ) ω) /
          (n * K) - ∫ x, G x ∂ν| ∂prob) / η +
      (∫ ω, |(∑ a : Fin n × Fin K, F fun j ↦ X ((blockStart n K a + (j : ℕ) : ℕ) : ℤ) ω) /
          (n * K) - ∫ x, F x ∂ν| ∂prob) / η +
      exp (-(1 / 2 * exp (n * K * η) - 1 / 2))) atTop (𝓝 0) := by
    have h1 := (tendsto_integral_abs_blockAverage_sub hX herg hn hGm hGi).div_const η
    have h2 := (tendsto_integral_abs_blockAverage_sub hX herg hn hFm hFi).div_const η
    have h3 : Tendsto (fun K : ℕ ↦ (n : ℝ) * K * η) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop hn').atTop_mul_const hη
    have h4 : Tendsto (fun K : ℕ ↦ exp (-(1 / 2 * exp (n * K * η) - 1 / 2))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_atTop_add_const_right _ _
        ((tendsto_exp_atTop.comp h3).const_mul_atTop (by norm_num)))
    simpa using (h1.add h2).add h4
  have hKlarge : Tendsto (fun K : ℕ ↦ (n : ℝ) * K) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hn'
  refine ⟨Finset.univ.image fun p : Fin l × Fin n ↦ y p.1 p.2, ?_⟩
  filter_upwards [hlim.eventually (ge_mem_nhds hξ), eventually_gt_atTop 0,
    hKlarge.eventually_ge_atTop (8 * B' ^ 2 / η ^ 2)] with K hKlim hK hKB N hN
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
  -- the law of large numbers, by Markov's inequality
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
  let G₀ : Set (Fin N → ℝ) := (⋂ a, messageBlock hN a ⁻¹' S) ∩
    ({x | |avg G x - ∫ x, G x ∂ν| ≤ η} ∩ {x | |avg F x - ∫ x, F x ∂ν| ≤ η})
  have hmset : ∀ φ, Measurable φ → MeasurableSet {x | |avg φ x - ∫ x, φ x ∂ν| ≤ η} :=
    fun φ hφ ↦ measurableSet_le (continuous_abs.measurable.comp ((havgm φ hφ).sub_const _))
      measurable_const
  have hG₀m : MeasurableSet G₀ :=
    (MeasurableSet.iInter fun a ↦ measurable_messageBlock hN a hSm).inter
      ((hmset G hGm).inter (hmset F hFm))
  have hG₀ : νN.real G₀ᶜ ≤
      (∫ ω, |(∑ a : Fin n × Fin K, G fun j ↦ X ((blockStart n K a + (j : ℕ) : ℕ) : ℤ) ω) /
          (n * K) - ∫ x, G x ∂ν| ∂prob) / η +
      (∫ ω, |(∑ a : Fin n × Fin K, F fun j ↦ X ((blockStart n K a + (j : ℕ) : ℕ) : ℤ) ω) /
          (n * K) - ∫ x, F x ∂ν| ∂prob) / η := by
    have h1 : νN.real (⋃ a, messageBlock hN a ⁻¹' Sᶜ) = 0 := by
      rw [measureReal_eq_zero_iff]
      refine measure_iUnion_null fun a ↦ ?_
      rw [(measurePreserving_messageBlock hX hstat hN a).measure_preimage
        hSm.compl.nullMeasurableSet]
      exact hSν
    have h2 : G₀ᶜ ⊆ (⋃ a, messageBlock hN a ⁻¹' Sᶜ) ∪
        ({x | η < |avg G x - ∫ x, G x ∂ν|} ∪ {x | η < |avg F x - ∫ x, F x ∂ν|}) := fun x hx ↦ by
      by_contra h
      simp only [Set.mem_union, not_or, Set.mem_iUnion, not_exists, Set.mem_preimage,
        Set.mem_compl_iff, not_not, Set.mem_ofPred_eq, not_lt] at h
      exact hx ⟨Set.mem_iInter.2 h.1, h.2⟩
    calc νN.real G₀ᶜ ≤ _ := measureReal_mono h2
      _ ≤ 0 + (νN.real {x | η < |avg G x - ∫ x, G x ∂ν|} +
          νN.real {x | η < |avg F x - ∫ x, F x ∂ν|}) := by
          refine (measureReal_union_le _ _).trans ?_
          rw [h1]
          gcongr
          exact measureReal_union_le _ _
      _ ≤ _ := by
          rw [zero_add]
          exact add_le_add (hmarkov G hGm hGi) (hmarkov F hFm hFi)
  -- the fans
  let Rel : (Fin N → ℝ) → (Fin n × Fin K → Fin l) → Prop := fun x w ↦
    ∑ a, blockDistortion d (messageBlock hN a x) (y (w a)) ≤ n * K * (v + 3 * η)
  have hRel : ∀ w, MeasurableSet {x | Rel x w} := fun w ↦
    measurableSet_le (Finset.measurable_sum _ fun a _ ↦
      (hρy (w a)).comp (measurable_messageBlock hN a)) measurable_const
  let s : ℝ := 1 / 2 * exp (-(n * K * (I + 3 * η)))
  have hs : ∀ x ∈ G₀, s ≤ ∑ w with Rel x w, ∏ a, q (w a) := by
    rintro x ⟨hxS, hxG, hxF⟩
    rw [Set.mem_ofPred_eq] at hxG hxF
    have hx := fun a ↦ hSsub _ (Set.mem_iInter.1 hxS a)
    have hx1 : ∀ a, ∑ j, Q (f (messageBlock hN a x)) j = 1 := fun a ↦ (hx a).1
    have hb1 : ∀ (a : Fin n × Fin K) j, Q (f (messageBlock hN a x)) j ≠ 0 →
        |log (Q (f (messageBlock hN a x)) j / q j) - ∑ j', Q (f (messageBlock hN a x)) j' *
          log (Q (f (messageBlock hN a x)) j' / q j')| ≤ B' := fun a j _ ↦ by
      have h1 : |∑ j', Q (f (messageBlock hN a x)) j' *
          log (Q (f (messageBlock hN a x)) j' / q j')| ≤ R := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ j', |Q (f (messageBlock hN a x)) j' * log (Q (f (messageBlock hN a x)) j' / q j')|
            ≤ ∑ j', Q (f (messageBlock hN a x)) j' * R := by
              refine Finset.sum_le_sum fun j' _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (hQ _ _)]
              exact mul_le_mul_of_nonneg_left (hR _ _) (hQ _ _)
          _ = R := by rw [← Finset.sum_mul, hx1, one_mul]
      refine le_trans ?_ (le_max_right _ _)
      refine (abs_sub _ _).trans ?_
      linarith [hR (f (messageBlock hN a x)) j]
    have h := half_mul_exp_neg_le_sum_prod (Λ := Fin n × Fin K)
      (K := fun a j ↦ Q (f (messageBlock hN a x)) j) (fun a j ↦ hQ _ _) hx1 hq
      (fun a j hj ↦ ((hx a).2 j hj).1) (fun a j ↦ blockDistortion d (messageBlock hN a x) (y j))
      (B := B') (fun a j hj ↦ ((hx a).2 j hj).2.trans (le_max_left _ _)) hb1 hη
      (by exact_mod_cast hcard ▸ hL) (by rw [hcard]; exact hKB)
    rw [hcard] at h
    have hsumG : ∑ a : Fin n × Fin K, G (messageBlock hN a x) ≤ n * K * (I + 2 * η) := by
      have h1 := (abs_le.1 hxG).2
      have h2 : avg G x ≤ I + 2 * η := by linarith
      rwa [div_le_iff₀ hL, mul_comm] at h2
    have hsumF : ∑ a : Fin n × Fin K, F (messageBlock hN a x) ≤ n * K * (v + 2 * η) := by
      have h1 := (abs_le.1 hxF).2
      have h2 : avg F x ≤ v + 2 * η := by linarith
      rwa [div_le_iff₀ hL, mul_comm] at h2
    refine le_trans ?_ (h.trans ?_)
    · refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg ?_)) (by norm_num)
      change ∑ a : Fin n × Fin K, G (messageBlock hN a x) + η * (n * K) ≤ _
      linarith
    · refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw ↦ ?_)
        fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hq _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      refine hw.trans ?_
      change ∑ a : Fin n × Fin K, F (messageBlock hN a x) + η * (n * K) ≤ _
      linarith
  have hI0 : 0 ≤ I := ENNReal.toReal_nonneg
  have hs1 : s ≤ 1 := by
    have h1 : exp (-(n * K * (I + 3 * η))) ≤ 1 := by
      rw [exp_le_one_iff]
      have : 0 ≤ n * K * (I + 3 * η) := by positivity
      linarith
    simp only [s]
    linarith
  have hQ1 : ∑ w : Fin n × Fin K → Fin l, ∏ a, q (w a) = 1 := by
    have h := Finset.prod_univ_sum (fun _ : Fin n × Fin K ↦ (Finset.univ : Finset (Fin l)))
      fun _ j ↦ q j
    rw [Fintype.piFinset_univ] at h
    rw [← h]
    simp [hq1]
  obtain ⟨c, hc⟩ := exists_code_uncovered_le νN (Q := fun w : Fin n × Fin K → Fin l ↦ ∏ a, q (w a))
    (fun w ↦ Finset.prod_nonneg fun _ _ ↦ hq _) hQ1 Rel hRel hG₀m hs hs1
    ⌊exp (n * K * (I + 4 * η))⌋₊
  refine ⟨fun m a ↦ y (c m a), fun m a j ↦ Finset.mem_image.2 ⟨(c m a, j), Finset.mem_univ _, rfl⟩,
    hc.trans (le_trans ?_ hKlim)⟩
  refine add_le_add hG₀ ?_
  -- the number of words is large enough
  set M := ⌊exp (n * K * (I + 4 * η))⌋₊ with hM
  have h1 : (1 - s) ^ M ≤ exp (-(s * M)) := by
    calc (1 - s) ^ M ≤ exp (-s) ^ M :=
          pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (-s)]) M
      _ = exp (-(s * M)) := by rw [← exp_natCast_mul]; congr 1; ring
  refine h1.trans (exp_le_exp.2 (neg_le_neg ?_))
  have h2 : exp (n * K * (I + 4 * η)) - 1 ≤ M := (Nat.sub_one_lt_floor _).le
  have h3 : exp (-(n * K * (I + 3 * η))) * exp (n * K * (I + 4 * η)) = exp (n * K * η) := by
    rw [← exp_add]; congr 1; ring
  have h4 : exp (-(n * K * (I + 3 * η))) ≤ 1 := by
    rw [exp_le_one_iff]
    have : 0 ≤ n * K * (I + 3 * η) := by positivity
    linarith
  calc 1 / 2 * exp (n * K * η) - 1 / 2
      ≤ s * (exp (n * K * (I + 4 * η)) - 1) := by
        simp only [s]
        nlinarith
    _ ≤ s * M := mul_le_mul_of_nonneg_left h2 (by positivity)

end InformationTheory
