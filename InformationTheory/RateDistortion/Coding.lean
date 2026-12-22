module

public import InformationTheory.RateDistortion.Basic
public import InformationTheory.ContinuousChannel.Coding
public import InformationTheory.RateDistortion.CodingConverse
public import InformationTheory.RateDistortion.CodingConvexity
public import InformationTheory.RateDistortion.CodingErgodic
public import InformationTheory.RateDistortion.CodingSemicontinuity

/-! # Coding a source for a fidelity criterion

A source of real samples, `2W` per unit of time, is coded in blocks of `n = ⌊2WT⌋` samples: an
encoder `f` maps each block to one of `M` messages, and a decoder `g` maps each message to a
recovered block. The fidelity of the code is the average of the block evaluation `ρ n (x, g(f x))`;
for a fidelity given by a distance `d` on single samples it is `(1/n) ∑ᵢ d(xᵢ, g(f x)ᵢ)`. A channel
of capacity `C` per unit of time carries one of `exp (CT)` messages in the time `T`.

**Coding theorem.** For a stationary ergodic source with a continuous nonnegative distance `d` and a
reference letter `y₀`, `∫ d(x₀, y₀) < ∞`, of rate `R` per unit of time for the fidelity `v`, and
`0 < C` with `R ≤ C`: codes of every large duration with at most `exp (CT)` messages reach a
fidelity at most `v + δ`, for every `δ > 0` (Shannon 1959 and Gallager 1968, Section 9.8, for finite
alphabets; Berger 1971, with the correction of Dunham 1978, and Gray and Davisson 1974 for abstract
ones). When `R = C` the rate is first lowered below `C` by mixing the system of fidelity `v` with
the reference letter. The same holds through noisy channels, for which codes with an arbitrarily
small probability of error exist at every rate below `C`, when the distance `∫ d(x₀, y)` from every
letter `y` is finite: the recovered letters of the source codes lie in a finite set that does not
depend on the duration, and the errors of the channel, of probability at most `ε` whatever the
message, add at most `ε ∫ ∑_y d(x₀, y)` to the fidelity, `y` running over this set. One reference
letter is not enough: through a channel all of whose outputs have a positive probability whatever is
sent, every word that the decoder can give is recovered with a positive probability for every
message (`InformationTheory.exists_channel_lt_integral`).

**Converse.** For any laws of the messages, in any spaces, and any evaluations, a system of
transmission of mutual information `I` has a fidelity `v'` with `R_n(v') ≤ I`, by the definition of
the rate. Hence, if the rates at the fidelities near `v` stay near `R` (for every `ε` a `δ` with
`R_n(v') ≥ (R - ε) T` for all `v' ≤ v + δ` and large `T`), and `C < R`, the fidelity of every system
of information at most `C T` stays above `v + δ`. The information of a code with `M` messages is at
most `log M`, and that of a system through a channel is at most the capacity of the channel block
(data processing). The rates near `v` stay near `R` in two cases:

* the rate is finite at some fidelity below `v` and does not decrease when the fidelity is lowered
  from `v`, since the rate is a convex function of the fidelity
  (`InformationTheory.eventually_ofReal_le_rateAtFidelity_of_antitone`);
* the samples are independent, and `d` is continuous and grows without bound in `y` uniformly for
  bounded `x`: the joint laws of bounded fidelity are then tight, and the mutual information is
  lower semicontinuous. White Gaussian noise with the mean square error is an example.

## Proof of the coding theorem

The theorem holds at every rate above `R` for any family of messages and any nonnegative evaluations
with systems of transmission that are concentrated, the information density being at most
`(R + ε) T`, and the evaluation at most `v + ε`, with a probability near `1`, and with reference
messages whose evaluation has a small integral over the sets of small probability. About
`exp ((R + 2ε) T)` points are chosen at random from the law of the recovered messages; almost all
the messages are in the fan of one of the points. The encoder transmits the number of such a point,
and the decoder reconstructs the point (`eventually_exists_sourceCode_of_concentrated`).

A stationary ergodic source has such systems (`eventually_exists_concentrated_system`). Take, for
one long block of `n` samples, a system of evaluation `v` whose rate is near the greatest lower
bound. Its space of pairs `(x, y)` is divided into small cells, which changes the evaluation little
by the continuity of `d` and gives a discrete system (`exists_discreteSystem`). This system is used
on the successive blocks of a long message. Three points need care:

* the shift by `n` samples of an ergodic source need not be ergodic, so the blocks of a message are
  taken in every phase (`tendsto_integral_abs_blockAverage_sub`);
* the distance is not bounded: the messages that are not covered, and the blocks outside a large
  ball, are recovered as the reference letter, whose distance is integrable;
* when `R = C`, a small proportion of the samples is recovered as the reference letter, without
  being transmitted (`exists_lt_eventually_exists_sourceCode`).

## Main statements

* `InformationTheory.eventually_exists_sourceCode_of_le`: stationary ergodic sources; the general
  form is `InformationTheory.eventually_exists_sourceCode_of_concentrated`.
* `InformationTheory.eventually_exists_system_of_le`: transmission through noisy channels.
* `InformationTheory.exists_pos_lt_integral_of_mutualInfoMeasure_le`: the converse for any system,
  with `InformationTheory.exists_pos_lt_integral_sourceCode_of_lt` for codes and
  `InformationTheory.exists_pos_lt_integral_system_of_lt` through any channel.
* `InformationTheory.eventually_ofReal_le_rateAtFidelity_of_coercive`,
  `InformationTheory.eventually_ofReal_le_rateAtFidelity_whiteNoise`: the rates near a fidelity
  for independent samples and a coercive distance, and for white Gaussian noise.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

namespace InformationTheory

section Ergodic

variable {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
  {X : ℤ → Ω → ℝ} {d : ℝ → ℝ → ℝ} {W v R C : ℝ}

/-- **The coding theorem for a source and a fidelity criterion** (Shannon 1959; Gallager 1968,
Section 9.8; Berger 1971, with the correction of Dunham 1978; Gray and Davisson 1974). For a
stationary ergodic sequence of samples with a continuous nonnegative distance `d` and a reference
letter `y₀` of finite average distance, of rate `R` per unit of time for the fidelity `v`, and a
capacity `C ≥ R` with `C > 0`: for every `δ > 0`, for all large `T`, there is a code of the blocks
of `⌊2WT⌋` samples into at most `exp (CT)` messages whose fidelity is at most `v + δ`. -/
theorem eventually_exists_sourceCode_of_le (hX : ∀ k, Measurable (X k))
    (herg : IsErgodicSequence X prob) (hd : Continuous (Function.uncurry d))
    (hd₀ : ∀ x y, 0 ≤ d x y) (href : ∃ y₀, Integrable (fun ω ↦ d (X 0 ω) y₀) prob) (hW : 0 < W)
    (hR : HasRatePerTime (fun n ↦ prob.map (sampleBlock X n)) (fun _ ↦ blockDistortion d) W v
      R)
    (hC : 0 < C) (hRC : R ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T in atTop, ∃ (M : ℕ) (f : (Fin ⌊2 * W * T⌋₊ → ℝ) → Fin M)
      (g : Fin M → Fin ⌊2 * W * T⌋₊ → ℝ),
      (M : ℝ) ≤ exp (C * T) ∧ Measurable f ∧
      Integrable (fun x ↦ blockDistortion d x (g (f x))) (prob.map (sampleBlock X ⌊2 * W * T⌋₊)) ∧
      ∫ x, blockDistortion d x (g (f x)) ∂(prob.map (sampleBlock X ⌊2 * W * T⌋₊)) ≤ v + δ := by
  obtain ⟨C', hC', _, h⟩ :=
    exists_lt_eventually_exists_sourceCode hX herg hd hd₀ href hW hR hC hRC hδ
  filter_upwards [h, eventually_ge_atTop 0] with T hT hT0
  obtain ⟨M, f, g, hM, h1, -, h2, h3⟩ := hT
  exact ⟨M, f, g, hM.trans (exp_le_exp.2 (mul_le_mul_of_nonneg_right hC'.le hT0)), h1, h2, h3⟩

/-- **Transmission of a source over a noisy channel** (Shannon 1948, 1959). Let `K T` be channels,
between any spaces, for which codes with an arbitrarily small maximal probability of error exist at
every rate below `C > 0`: for `R' < C`, `ε > 0` and all large `T`, a code of at least `exp (R' T)`
messages whose probabilities of error are at most `ε`. For a stationary ergodic sequence of samples,
`2W` per unit of time, with a continuous nonnegative distance `d` whose average `∫ d(x₀, y)` is
finite for every letter `y`, of rate `R ≤ C` per unit of time for the fidelity `v`: for every
`δ > 0`, for all large `T`, there are a measurable encoder `f` of the source blocks into the inputs
of `K T` and a measurable decoder `g` of its outputs such that the average distance of the source
block from the decoded block is finite and at most `v + δ`.

The messages of a source code at a rate below `C` are sent by a channel code. The letters recovered
by the source codes lie in a finite set `F` that does not depend on `T`, so that the errors, of
probability at most `ε` whatever the message, add at most `ε ∑_{y ∈ F} ∫ d(x₀, y)`. -/
theorem eventually_exists_system_of_le (hX : ∀ k, Measurable (X k))
    (herg : IsErgodicSequence X prob) (hd : Continuous (Function.uncurry d))
    (hd₀ : ∀ x y, 0 ≤ d x y) (hdi : ∀ y, Integrable (fun ω ↦ d (X 0 ω) y) prob) (hW : 0 < W)
    (hR : HasRatePerTime (fun n ↦ prob.map (sampleBlock X n)) (fun _ ↦ blockDistortion d) W v
      R)
    (hC : 0 < C) (hRC : R ≤ C) {U V : ℝ → Type*} [∀ T, MeasurableSpace (U T)]
    [∀ T, MeasurableSpace (V T)] (K : (T : ℝ) → Kernel (U T) (V T)) [∀ T, IsMarkovKernel (K T)]
    (hcode : ∀ R' < C, ∀ ε > 0, ∀ᶠ T : ℝ in atTop,
      ∃ (M : ℕ) (c : Fin M → U T) (g : V T → Fin M),
        exp (R' * T) ≤ M ∧ Measurable g ∧ ∀ m, (K T (c m)).real {y | g y ≠ m} ≤ ε)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, ∃ (f : (Fin ⌊2 * W * T⌋₊ → ℝ) → U T) (hf : Measurable f)
      (g : V T → Fin ⌊2 * W * T⌋₊ → ℝ), Measurable g ∧
      Integrable (fun z ↦ blockDistortion d z.1 (g z.2))
        (prob.map (sampleBlock X ⌊2 * W * T⌋₊) ⊗ₘ (K T).comap f hf) ∧
      ∫ z, blockDistortion d z.1 (g z.2)
        ∂(prob.map (sampleBlock X ⌊2 * W * T⌋₊) ⊗ₘ (K T).comap f hf) ≤ v + δ := by
  classical
  have hprob := isProbabilityMeasure_map_sampleBlock (prob := prob) hX
  have hstat : IsStationarySequence X prob := herg.toMeasurePreserving
  -- a source code at a rate below the capacity, whose letters lie in a finite set
  obtain ⟨C', hC', F, hsource⟩ :=
    exists_lt_eventually_exists_sourceCode hX herg hd hd₀ ⟨0, hdi 0⟩ hW hR hC hRC (half_pos hδ)
  -- the distance of a sample from the letters of this set
  let h : ℝ → ℝ := fun t ↦ ∑ y ∈ F, d t y
  have hh₀ : ∀ t, 0 ≤ h t := fun t ↦ Finset.sum_nonneg fun _ _ ↦ hd₀ _ _
  have hdm : ∀ y, Measurable fun t ↦ d t y := fun y ↦
    (hd.comp (Continuous.prodMk_left y)).measurable
  have hhi : Integrable h (prob.map (X 0)) := integrable_finsetSum _ fun y _ ↦
    (integrable_map_measure (hdm y).aestronglyMeasurable (hX 0).aemeasurable).2 (hdi y)
  have hdh : ∀ t, ∀ y ∈ F, d t y ≤ h t := fun t y hy ↦
    Finset.single_le_sum (f := fun y ↦ d t y) (fun _ _ ↦ hd₀ _ _) hy
  set D := ∫ t, h t ∂(prob.map (X 0)) with hDdef
  have hD : 0 ≤ D := integral_nonneg hh₀
  -- a channel code at the same rate
  have hε : 0 < δ / (2 * (D + 1)) := by positivity
  filter_upwards [hsource, hcode C' hC' _ hε] with T hT₁ hT₂
  set n := ⌊2 * W * T⌋₊ with hn
  set ν := prob.map (sampleBlock X n) with hν
  obtain ⟨M, f, g, hM, hf, hgF, hint, hval⟩ := hT₁
  obtain ⟨M', c, γ, hM', hγ, herr⟩ := hT₂
  have hMM : M ≤ M' := by exact_mod_cast hM.trans hM'
  have hM0 : 0 < M := (f fun _ ↦ 0).pos
  have hblock : ∀ x y : Fin n → ℝ, 0 ≤ blockDistortion d x y := fun x y ↦
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ hd₀ _ _) (Nat.cast_nonneg _)
  let H : (Fin n → ℝ) → ℝ := fun x ↦ (∑ i, h (x i)) / n
  have hH₀ : ∀ x, 0 ≤ H x := fun x ↦
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ hh₀ _) (Nat.cast_nonneg _)
  have hxi : ∀ i : Fin n, Integrable (fun x : Fin n → ℝ ↦ h (x i)) ν := fun i ↦
    (measurePreserving_sample hX hstat i).integrable_comp_of_integrable hhi
  have hHi : Integrable H ν := (integrable_finsetSum _ fun i _ ↦ hxi i).div_const _
  have hHD : ∫ x, H x ∂ν ≤ D := by
    have h1 : ∀ i : Fin n, ∫ x, h (x i) ∂ν = D := fun i ↦
      integral_comp_of_preserving (measurePreserving_sample hX hstat i) hhi.1
    rw [integral_div, integral_finsetSum _ fun i _ ↦ hxi i, Finset.sum_congr rfl fun i _ ↦ h1 i]
    refine div_le_of_le_mul₀ (Nat.cast_nonneg _) hD (le_of_eq ?_)
    simp [mul_comm]
  -- the words of the source code, numbered by the messages of the channel code
  let e : Fin M → Fin M' := Fin.castLE hMM
  let g' : Fin M' → Fin n → ℝ := fun m ↦ if h : (m : ℕ) < M then g ⟨m, h⟩ else g ⟨0, hM0⟩
  have hge : ∀ m, g' (e m) = g m := fun m ↦ by simp [g', e]
  have hg'F : ∀ m i, g' m i ∈ F := fun m i ↦ by
    simp only [g']
    split_ifs <;> exact hgF _ _
  have hg'H : ∀ x m, blockDistortion d x (g' m) ≤ H x := fun x m ↦
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ hdh _ _ (hg'F m i))
      (Nat.cast_nonneg _)
  have hfm : Measurable fun x ↦ c (e (f x)) :=
    (measurable_of_finite fun m : Fin M ↦ c (e m)).comp hf
  have hgm : Measurable fun y ↦ g' (γ y) := (measurable_of_finite g').comp hγ
  let κ := (K T).comap (fun x ↦ c (e (f x))) hfm
  have hκ : ∀ x, κ x = K T (c (e (f x))) := fun x ↦ Kernel.comap_apply _ _ _
  have hjoint : Measurable fun z : (Fin n → ℝ) × V T ↦ blockDistortion d z.1 (g' (γ z.2)) :=
    (measurable_uncurry_blockDistortion hd _).comp
      (measurable_fst.prodMk (hgm.comp measurable_snd))
  have hfst : MeasurePreserving Prod.fst (ν ⊗ₘ κ) ν := ⟨measurable_fst, Measure.fst_compProd _ _⟩
  have hzi : Integrable (fun z : (Fin n → ℝ) × V T ↦ blockDistortion d z.1 (g' (γ z.2)))
      (ν ⊗ₘ κ) :=
    (hfst.integrable_comp_of_integrable hHi).mono' hjoint.aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (hblock _ _)]; exact hg'H z.1 (γ z.2))
  refine ⟨fun x ↦ c (e (f x)), hfm, fun y ↦ g' (γ y), hgm, hzi, ?_⟩
  -- the errors of the channel add at most `ε H x`
  have hinner : ∀ x, ∫ y, blockDistortion d x (g' (γ y)) ∂(κ x) ≤
      blockDistortion d x (g (f x)) + δ / (2 * (D + 1)) * H x := fun x ↦ by
    set A := {y | γ y ≠ e (f x)} with hA
    have hAm : MeasurableSet A := (hγ (measurableSet_singleton (e (f x)))).compl
    have h1 : (κ x).real A ≤ δ / (2 * (D + 1)) := by rw [hκ]; exact herr _
    have h2 : ∀ y, blockDistortion d x (g' (γ y)) ≤
        blockDistortion d x (g (f x)) + A.indicator (fun _ ↦ H x) y := fun y ↦ by
      by_cases hy : y ∈ A
      · rw [Set.indicator_of_mem hy]
        linarith [hg'H x (γ y), hblock x (g (f x))]
      · rw [Set.indicator_of_notMem hy, add_zero, not_not.1 hy, hge]
    have h3 : Integrable (A.indicator fun _ ↦ H x) (κ x) := (integrable_const _).indicator hAm
    have h4 : Integrable (fun y ↦ blockDistortion d x (g' (γ y))) (κ x) :=
      Integrable.of_bound (hjoint.comp measurable_prodMk_left).aestronglyMeasurable (H x)
        (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (hblock _ _)]; exact hg'H x _)
    refine (integral_mono h4 ((integrable_const _).add h3) h2).trans ?_
    refine (integral_add (integrable_const (μ := κ x) (blockDistortion d x (g (f x)))) h3).le.trans
      ?_
    rw [integral_indicator_const _ hAm]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    gcongr
    exact hH₀ x
  have hxx : Integrable (fun x ↦ ∫ y, blockDistortion d x (g' (γ y)) ∂(κ x)) ν :=
    ((Measure.integrable_compProd_iff hzi.1).1 hzi).2.congr (ae_of_all _ fun x ↦
      integral_congr_ae (ae_of_all _ fun y ↦ Real.norm_of_nonneg (hblock _ _)))
  calc _ = ∫ x, ∫ y, blockDistortion d x (g' (γ y)) ∂(κ x) ∂ν := Measure.integral_compProd hzi
    _ ≤ ∫ x, (blockDistortion d x (g (f x)) + δ / (2 * (D + 1)) * H x) ∂ν :=
        integral_mono hxx (hint.add (hHi.const_mul _)) hinner
    _ = ∫ x, blockDistortion d x (g (f x)) ∂ν + δ / (2 * (D + 1)) * ∫ x, H x ∂ν := by
        rw [integral_add hint (hHi.const_mul _), integral_const_mul]
    _ ≤ (v + δ / 2) + δ / (2 * (D + 1)) * (D + 1) := by
        gcongr
        linarith
    _ = v + δ := by field_simp; ring

/-- A code with decoding sets has a decoder defined for every received signal: the received signals
that are in no decoding set are decoded as a fixed message. Its probabilities of error are at most
those of the code. -/
theorem ChannelCode.exists_decoder {U V : Type*} [MeasurableSpace U] [MeasurableSpace V] {M : ℕ}
    (hM : 0 < M) (c : ChannelCode U V M) (hc : ∀ m, MeasurableSet (c.decodingSet m))
    (κ : Kernel U V) [IsMarkovKernel κ] :
    ∃ g : V → Fin M, Measurable g ∧
      ∀ m, (κ (c.codeword m)).real {y | g y ≠ m} ≤ (c.maxErrorProb κ).toReal := by
  classical
  let g : V → Fin M := fun y ↦ if h : ∃ m, y ∈ c.decodingSet m then h.choose else ⟨0, hM⟩
  have hg : ∀ m, ∀ y ∈ c.decodingSet m, g y = m := fun m y hy ↦ by
    have h : ∃ m, y ∈ c.decodingSet m := ⟨m, hy⟩
    simp only [g, dite_eq_left h]
    by_contra hne
    exact Set.disjoint_left.1 (c.pairwise_disjoint hne) h.choose_spec hy
  refine ⟨g, measurable_to_countable' fun m ↦ ?_, fun m ↦ ?_⟩
  · have hU : MeasurableSet (⋃ m, c.decodingSet m) := MeasurableSet.iUnion hc
    by_cases hm : m = ⟨0, hM⟩
    · have : g ⁻¹' {m} = c.decodingSet m ∪ (⋃ m, c.decodingSet m)ᶜ := by
        ext y
        by_cases h : ∃ m, y ∈ c.decodingSet m
        · obtain ⟨m', hm'⟩ := h
          have h1 : y ∈ ⋃ m, c.decodingSet m := Set.mem_iUnion.2 ⟨m', hm'⟩
          simp only [Set.mem_preimage, hg m' y hm', Set.mem_singleton_iff, Set.mem_union,
            Set.mem_compl_iff, h1, not_true, or_false]
          refine ⟨fun h2 ↦ h2 ▸ hm', fun h2 ↦ ?_⟩
          by_contra hne
          exact Set.disjoint_left.1 (c.pairwise_disjoint hne) hm' h2
        · have h1 : y ∉ ⋃ m, c.decodingSet m := fun h2 ↦ h (Set.mem_iUnion.1 h2)
          exact ⟨fun _ ↦ Or.inr h1, fun _ ↦ by simp [g, h, hm]⟩
      rw [this]
      exact (hc m).union hU.compl
    · have : g ⁻¹' {m} = c.decodingSet m := by
        ext y
        refine ⟨fun hy ↦ ?_, fun hy ↦ hg m y hy⟩
        by_cases h : ∃ m, y ∈ c.decodingSet m
        · obtain ⟨m', hm'⟩ := h
          have h1 : g y = m := hy
          rw [hg m' y hm'] at h1
          exact h1 ▸ hm'
        · have h1 : g y = m := hy
          simp only [g, dite_eq_right h] at h1
          exact absurd h1.symm hm
      rw [this]
      exact hc m
  · have hne : c.maxErrorProb κ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
      (iSup_le fun m ↦ prob_le_one)
    refine ENNReal.toReal_mono hne (le_trans (measure_mono fun y hy ↦ ?_)
      (le_iSup (fun m ↦ c.errorProb κ m) m))
    exact fun h ↦ hy (hg m y h)

end Ergodic

section Converse

variable {ν : (n : ℕ) → Measure (Fin n → ℝ)} [∀ n, IsProbabilityMeasure (ν n)]
  {ρ : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ} {W v R C : ℝ}

/-- **The converse for any system of transmission.** For any laws `μ T` of the messages of duration
`T`, in any spaces, and any evaluations `ρ T` whose rates at the fidelities near `v` stay near `R`,
and `0 ≤ C < R`: there is `δ > 0` such that, for all large `T`, every system of transmission of the
messages of duration `T` whose mutual information is at most `C T` has a fidelity above `v + δ`.
This is the definition of the rate: a system of fidelity `v'` has at least the information of the
rate at `v'`. -/
theorem exists_pos_lt_integral_of_mutualInfoMeasure_le {α β : ℝ → Type*}
    [∀ T, MeasurableSpace (α T)] [∀ T, MeasurableSpace (β T)] {μ : (T : ℝ) → Measure (α T)}
    {ρ : (T : ℝ) → α T → β T → ℝ}
    (hcont : ∀ ε > 0, ∃ δ > 0, ∀ᶠ T in atTop, ∀ v' ≤ v + δ,
      ENNReal.ofReal ((R - ε) * T) ≤ rateAtFidelity (μ T) (ρ T) v')
    (hC : 0 ≤ C) (hRC : C < R) :
    ∃ δ > 0, ∀ᶠ T in atTop, ∀ κ : Kernel (α T) (β T), IsMarkovKernel κ →
      mutualInfoMeasure (μ T ⊗ₘ κ) ≤ ENNReal.ofReal (C * T) →
      Integrable (fun z ↦ ρ T z.1 z.2) (μ T ⊗ₘ κ) → v + δ < ∫ z, ρ T z.1 z.2 ∂(μ T ⊗ₘ κ) := by
  obtain ⟨δ, hδ, h⟩ := hcont ((R - C) / 2) (by linarith)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with T hT hT0 κ hκ hI hint
  by_contra hcon
  have h1 := (hT _ (not_lt.1 hcon)).trans ((iInf_le_of_le κ (iInf_le_of_le hκ
    (iInf_le_of_le hint (iInf_le_of_le rfl le_rfl)))).trans hI)
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  nlinarith

/-- **The converse for a source and a fidelity criterion.** For any laws `μ T` of the messages of
duration `T`, in any spaces, and any measurable evaluations `ρ T` whose rates at the fidelities near
`v` stay near `R`, and `C < R`: there is `δ > 0` such that, for all large `T`, every code of the
messages of duration `T` into at most `exp (CT)` numbers has a fidelity above `v + δ`. A code is a
system of transmission whose mutual information is at most the logarithm of the number of its
messages. -/
theorem exists_pos_lt_integral_sourceCode_of_lt {α β : ℝ → Type*} [∀ T, MeasurableSpace (α T)]
    [∀ T, MeasurableSpace (β T)] {μ : (T : ℝ) → Measure (α T)} [∀ T, IsProbabilityMeasure (μ T)]
    {ρ : (T : ℝ) → α T → β T → ℝ} (hρ : ∀ T, Measurable (Function.uncurry (ρ T)))
    (hcont : ∀ ε > 0, ∃ δ > 0, ∀ᶠ T in atTop, ∀ v' ≤ v + δ,
      ENNReal.ofReal ((R - ε) * T) ≤ rateAtFidelity (μ T) (ρ T) v')
    (hRC : C < R) :
    ∃ δ > 0, ∀ᶠ T in atTop, ∀ (M : ℕ) (f : α T → Fin M) (g : Fin M → β T),
      (M : ℝ) ≤ exp (C * T) → Measurable f → Integrable (fun x ↦ ρ T x (g (f x))) (μ T) →
      v + δ < ∫ x, ρ T x (g (f x)) ∂(μ T) := by
  rcases lt_or_ge C 0 with hC | hC
  · -- a code has at least one message
    refine ⟨1, one_pos, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with T hT0 M f g hM hf hint
    have hM0 : 0 < M := (f (nonempty_of_isProbabilityMeasure (μ T)).some).pos
    have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM0
    have h2 : exp (C * T) < 1 := exp_lt_one_iff.2 (mul_neg_of_neg_of_pos hC hT0)
    linarith
  obtain ⟨δ, hδ, h⟩ := exists_pos_lt_integral_of_mutualInfoMeasure_le hcont hC hRC
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h] with T hT M f g hM hf hint
  obtain ⟨κ, hκ, hI, hκi, hκv⟩ := exists_kernel_of_sourceCode (μ T) (hρ T) hf g hint
  have hM0 : 0 < M := (f (nonempty_of_isProbabilityMeasure (μ T)).some).pos
  have h2 : log M ≤ C * T := (log_le_iff_le_exp (Nat.cast_pos.2 hM0)).2 hM
  exact hκv ▸ hT κ hκ (hI.trans (ENNReal.ofReal_le_ofReal h2)) hκi

/-- **The converse through any channel** (data processing). For any laws `ν n` of the source
blocks, `2W₁` samples per unit of time, and any block evaluations `ρ n` whose rates at the
fidelities near `v` stay near `R`, and a family of channels on the blocks of `⌊2WT⌋` samples of
capacity `C < R` per unit of time under the constraints `S n`: there is `δ > 0` such that, for all
large `T`, every system made of an encoder `enc` whose input law satisfies the constraint, the
channel, and a decoder `dec` has a fidelity above `v + δ`. -/
theorem exists_pos_lt_integral_system_of_lt {W₁ : ℝ}
    (hcont : ∀ ε > 0, ∃ δ > 0, ∀ᶠ T in atTop, ∀ v' ≤ v + δ,
      ENNReal.ofReal ((R - ε) * T) ≤ rateAtFidelity (ν ⌊2 * W₁ * T⌋₊) (ρ ⌊2 * W₁ * T⌋₊) v')
    {κ : (n : ℕ) → Kernel (Fin n → ℝ) (Fin n → ℝ)} [∀ n, IsMarkovKernel (κ n)]
    {S : (n : ℕ) → Set (Measure (Fin n → ℝ))} (hC : HasCapacityPerTime κ S W C) (hRC : C < R) :
    ∃ δ > 0, ∀ᶠ T in atTop, ∀ (enc : Kernel (Fin ⌊2 * W₁ * T⌋₊ → ℝ) (Fin ⌊2 * W * T⌋₊ → ℝ))
      (dec : Kernel (Fin ⌊2 * W * T⌋₊ → ℝ) (Fin ⌊2 * W₁ * T⌋₊ → ℝ)),
      IsMarkovKernel enc → IsMarkovKernel dec → enc ∘ₘ ν ⌊2 * W₁ * T⌋₊ ∈ S ⌊2 * W * T⌋₊ →
      Integrable (fun z ↦ ρ ⌊2 * W₁ * T⌋₊ z.1 z.2)
        (ν ⌊2 * W₁ * T⌋₊ ⊗ₘ (dec ∘ₖ (κ ⌊2 * W * T⌋₊ ∘ₖ enc))) →
      v + δ < ∫ z, ρ ⌊2 * W₁ * T⌋₊ z.1 z.2
        ∂(ν ⌊2 * W₁ * T⌋₊ ⊗ₘ (dec ∘ₖ (κ ⌊2 * W * T⌋₊ ∘ₖ enc))) := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_lt_integral_of_mutualInfoMeasure_le
    (μ := fun T ↦ ν ⌊2 * W₁ * T⌋₊) (ρ := fun T ↦ ρ ⌊2 * W₁ * T⌋₊) hcont
    (C := (C + R) / 2) (by linarith [hC.1]) (by linarith)
  refine ⟨δ, hδ, ?_⟩
  have hlt : ENNReal.ofReal C < ENNReal.ofReal ((C + R) / 2) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith [hC.1])).2 (by linarith)
  filter_upwards [h, eventually_gt_atTop 0, hC.2.eventually (gt_mem_nhds hlt)]
    with T hT hT0 hTC enc dec _ _ hS hint
  refine hT _ inferInstance ?_ hint
  rw [ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.2 hT0).ne')
    (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul (by linarith [hC.1])] at hTC
  exact ((mutualInfoMeasure_compProd_comp_le _ _ _ _).trans
    (le_iSup₂ (f := fun μ (_ : μ ∈ S ⌊2 * W * T⌋₊) ↦
      mutualInfoMeasure (μ ⊗ₘ κ ⌊2 * W * T⌋₊)) _ hS)).trans hTC.le

end Converse

/-- **The rates near a fidelity, for a coercive distance.** For independent samples of law `μ₀` and
a continuous nonnegative distance `d` that grows without bound in `y` uniformly for bounded `x`, of
rate `R` per unit of time for the fidelity `v`: for every `ε > 0` there is `δ > 0` such that, for
all large `T`, the rates of the blocks at the fidelities `v' ≤ v + δ` are at least `(R - ε) T`.
Proof: the rate of the blocks is `n` times the rate of one sample; the rate of one sample at the
fidelities at most `v'` is nonincreasing in `v'`, equal to the rate at the fidelity `v` itself (a
recovered letter far away has a large distance), and right continuous at `v`, since the joint laws
of bounded fidelity are tight and the mutual information is lower semicontinuous for the weak
convergence. -/
theorem eventually_ofReal_le_rateAtFidelity_of_coercive {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    {d : ℝ → ℝ → ℝ} (hd : Continuous (Function.uncurry d)) (hd₀ : ∀ x y, 0 ≤ d x y)
    (hcoer : ∀ B K : ℝ, ∃ r, ∀ x y, |x| ≤ B → r ≤ |y| → K ≤ d x y) {W v R : ℝ} (hW : 0 < W)
    (hR : HasRatePerTime (fun n ↦ Measure.pi fun _ : Fin n ↦ μ₀) (fun _ ↦ blockDistortion d) W v
      R) :
    ∀ ε > 0, ∃ δ > 0, ∀ᶠ T in atTop, ∀ v' ≤ v + δ,
      ENNReal.ofReal ((R - ε) * T) ≤
        rateAtFidelity (Measure.pi fun _ : Fin ⌊2 * W * T⌋₊ ↦ μ₀) (blockDistortion d) v' := by
  intro ε hε
  have h2W : 0 < 2 * W := by positivity
  have hpi : ∀ {n : ℕ}, 0 < n → ∀ v', rateAtFidelity (Measure.pi fun _ : Fin n ↦ μ₀)
      (blockDistortion d) v' = n * rateAtFidelity μ₀ d v' := fun hn v' ↦
    rateAtFidelity_pi hn μ₀ hd.measurable hd₀ v'
  have hNT : Tendsto (fun T : ℝ ↦ ⌊2 * W * T⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop h2W)
  -- the rate of one sample
  have hr : ENNReal.ofReal (R / (2 * W)) ≤ rateAtFidelity μ₀ d v := by
    have h1 : ENNReal.ofReal R ≤ ENNReal.ofReal (2 * W) * rateAtFidelity μ₀ d v := by
      refine le_of_tendsto hR.2 ?_
      filter_upwards [hNT.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with T hT hT0
      rw [hpi hT]
      refine ENNReal.div_le_of_le_mul ?_
      rw [mul_right_comm (ENNReal.ofReal (2 * W)), ← ENNReal.ofReal_mul h2W.le]
      gcongr
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (Nat.floor_le (by positivity))
    rw [ENNReal.ofReal_div_of_pos h2W]
    exact ENNReal.div_le_of_le_mul' h1
  obtain ⟨δ, hδ, h⟩ := exists_pos_le_rateAtFidelity_of_coercive hd hd₀ hcoer hr
    (ε := ε / (2 * (2 * W))) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hNT.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0,
    eventually_ge_atTop (2 * (R / (2 * W)) / ε)] with T hT hT0 hTR v' hv'
  rw [hpi hT]
  refine le_trans ?_ (mul_le_mul_right (h v' hv') _)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal_iff'.2 ?_
  have h1 : 2 * W * T - 1 < ⌊2 * W * T⌋₊ := Nat.sub_one_lt_floor _
  have h2 : (⌊2 * W * T⌋₊ : ℝ) ≤ 2 * W * T := Nat.floor_le (by positivity)
  have h3 : 2 * W * T * (R / (2 * W) - ε / (2 * (2 * W))) = (R - ε / 2) * T := by field_simp
  rcases le_or_gt (R / (2 * W) - ε / (2 * (2 * W))) 0 with h4 | h4
  · right
    have h5 : (R - ε / 2) * T ≤ 0 := h3 ▸ mul_nonpos_of_nonneg_of_nonpos (by positivity) h4
    nlinarith
  · left
    have h5 : (2 * W * T - 1) * (R / (2 * W) - ε / (2 * (2 * W))) ≤
        ⌊2 * W * T⌋₊ * (R / (2 * W) - ε / (2 * (2 * W))) := mul_le_mul_of_nonneg_right h1.le h4.le
    have h6 : 2 * (R / (2 * W)) ≤ T * ε := (div_le_iff₀ hε).1 hTR
    have h7 : 0 < ε / (2 * (2 * W)) := by positivity
    nlinarith

/-- The rate per unit of time of independent samples of law `μ₀`, `2W` per unit of time, is `2W`
times the rate `r` of one sample. -/
theorem hasRatePerTime_pi (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] {d : ℝ → ℝ → ℝ}
    (hd : Measurable (Function.uncurry d)) (hd₀ : ∀ x y, 0 ≤ d x y) {W v r : ℝ} (hW : 0 < W)
    (hr₀ : 0 ≤ r) (hr : rateAtFidelity μ₀ d v = ENNReal.ofReal r) :
    HasRatePerTime (fun n ↦ Measure.pi fun _ : Fin n ↦ μ₀) (fun _ ↦ blockDistortion d) W v
      (2 * W * r) := by
  have h2W : 0 < 2 * W := by positivity
  refine ⟨by positivity, ?_⟩
  have h1 : Tendsto (fun T : ℝ ↦ (⌊2 * W * T⌋₊ : ℝ) / T * r) atTop (𝓝 (2 * W * r)) :=
    (tendsto_nat_floor_mul_div_atTop h2W.le).mul_const r
  refine (ENNReal.tendsto_ofReal h1).congr' ?_
  have hNT : Tendsto (fun T : ℝ ↦ ⌊2 * W * T⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop h2W)
  filter_upwards [hNT.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with T hT hT0
  rw [rateAtFidelity_pi hT μ₀ hd hd₀ v, hr, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_div_of_pos hT0]
  congr 1
  ring

/-- **The rates near a mean square error, for white Gaussian noise.** For white Gaussian noise of
power `Q`, `2W` samples per unit of time, the rate for the mean square error `N ≤ Q` is
`W log (Q / N)` per unit of time, and for every `ε > 0` there is `δ > 0` such that, for all large
`T`, the rates of the blocks at the mean square errors `v' ≤ N + δ` are at least
`(W log (Q / N) - ε) T`. -/
theorem eventually_ofReal_le_rateAtFidelity_whiteNoise {Q N W : ℝ} (hN : 0 < N) (hNQ : N ≤ Q)
    (hW : 0 < W) :
    ∀ ε > 0, ∃ δ > 0, ∀ᶠ T in atTop, ∀ v' ≤ N + δ,
      ENNReal.ofReal ((W * log (Q / N) - ε) * T) ≤
        rateAtFidelity (whiteNoise ⌊2 * W * T⌋₊ Q) meanSqError v' := by
  have hQ : 0 < Q := hN.trans_le hNQ
  let d : ℝ → ℝ → ℝ := fun x y ↦ (x - y) ^ 2
  have hd : Continuous (Function.uncurry d) := by
    unfold d Function.uncurry; fun_prop
  have hd₀ : ∀ x y, 0 ≤ d x y := fun _ _ ↦ sq_nonneg _
  have hlog : 0 ≤ log (Q / N) := log_nonneg ((one_le_div hN).2 hNQ)
  -- the rate of one sample
  have h1 : rateAtFidelity (gaussianReal 0 Q.toNNReal) d N =
      ENNReal.ofReal (1 / 2 * log (Q / N)) := by
    have h2 := rateAtFidelity_whiteNoise_meanSqError one_pos hQ hN
    have h3 := rateAtFidelity_pi one_pos (gaussianReal 0 Q.toNNReal) hd.measurable hd₀ N
    rw [Nat.cast_one, one_mul] at h3
    rw [← h3]
    exact_mod_cast h2
  have hR := hasRatePerTime_pi (gaussianReal 0 Q.toNNReal) hd.measurable hd₀ hW (by positivity) h1
  have e : 2 * W * (1 / 2 * log (Q / N)) = W * log (Q / N) := by ring
  rw [e] at hR
  refine eventually_ofReal_le_rateAtFidelity_of_coercive hd hd₀ (fun B K ↦ ?_) hW hR
  refine ⟨|B| + |K| + 1, fun x y hx hy ↦ ?_⟩
  have h2 : |K| + 1 ≤ |x - y| := by
    have h3 := abs_sub_abs_le_abs_sub y x
    rw [abs_sub_comm] at h3
    linarith [le_abs_self B]
  have h3 : (|K| + 1) ^ 2 ≤ |x - y| ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  rw [sq_abs] at h3
  change K ≤ (x - y) ^ 2
  nlinarith [abs_nonneg K, le_abs_self K]

end InformationTheory
