module

public import InformationTheory.RateDistortion.Basic
public import InformationTheory.ContinuousChannel.Coding
public import InformationTheory.RateDistortion.CodingConverse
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
fidelity at most `v + δ`, for every `δ > 0` (Shannon 1959; Berger 1971, Chapter 7; Gray and
Davisson 1974). When `R = C` the rate is first lowered below `C` by mixing the system of fidelity
`v` with the reference letter. Through a noisy channel that is information stable up to `C`, and
for a bounded distance, the same holds for the composition of a source code and a channel code,
the channel errors adding at most `ε sup d` to the fidelity.

**Converse.** For any laws of the source blocks and any block evaluations, a code with `M`
messages is a system of transmission whose mutual information is at most `log M`, so its fidelity
`v'` satisfies `R_n(v') ≤ log M`. Through any channel of capacity `C`, the information between the
source block and its reproduction is at most the capacity of the channel block (data processing).
Hence, if the rates at the fidelities near `v` stay near `R` (for every `ε` a `δ` with
`R_n(v') ≥ (R - ε) T` for all `v' ≤ v + δ` and large `T`), and `C < R`, the fidelity of every code
stays above `v + δ`. This lower semicontinuity holds for independent samples when `d` is continuous
and grows without bound in `y` uniformly for bounded `x`: the joint laws of bounded fidelity are
then tight, and the mutual information is lower semicontinuous.

## Proof of the coding theorem

Take, for one long block of `n` samples, a system of transmission of evaluation `v` whose rate is
near the greatest lower bound. Its space of pairs `(x, y)` is divided into small cells, which
changes the evaluation little by the continuity of `d` and gives a discrete system
(`exists_discreteSystem`). For `L` blocks, about `exp (L (I + ε))` words are chosen at random, their
blocks being drawn from the law of the recovered blocks of the discrete system; almost all the
messages are in the fan of one of the words (`eventually_exists_words`). The encoder transmits the
number of such a word, and the decoder reconstructs the word
(`eventually_exists_code_of_kernel`). Three points need care:

* the shift by `n` samples of an ergodic source need not be ergodic, so the blocks of a message are
  taken in every phase (`tendsto_integral_abs_blockAverage_sub`);
* the distance is not bounded: the messages that are not covered, and the blocks outside a large
  ball, are recovered as the reference letter, whose distance is integrable;
* when `R = C`, a small proportion of the samples is recovered as the reference letter, without
  being transmitted (`exists_lt_eventually_exists_sourceCode`).

## Main statements

* `InformationTheory.eventually_exists_sourceCode_of_le`: stationary ergodic sources.
* `InformationTheory.exists_pos_lt_integral_sourceCode_of_lt`: the converse for any source.
* `InformationTheory.exists_pos_lt_integral_system_of_lt`: the converse through any channel.
* `InformationTheory.eventually_exists_system_of_le`: the composition with a channel code.
* `InformationTheory.eventually_ofReal_le_rateAtFidelity_of_coercive`: the lower semicontinuity
  for independent samples and a coercive distance.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

namespace InformationTheory

section Ergodic

variable {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
  {X : ℤ → Ω → ℝ} {d : ℝ → ℝ → ℝ} {W v R C : ℝ}

/-- **The coding theorem for a source and a fidelity criterion** (Shannon 1959; Berger 1971,
Chapter 7; Gray and Davisson 1974). For a stationary ergodic sequence of samples with a continuous
nonnegative distance `d` and a reference letter `y₀` of finite average distance, of rate `R` per
unit of time for the fidelity `v`, and a capacity `C ≥ R` with `C > 0`: for every `δ > 0`, for all
large `T`, there is a code of the blocks of `⌊2WT⌋` samples into at most `exp (CT)` messages whose
fidelity is at most `v + δ`. -/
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
  obtain ⟨C', hC', h⟩ :=
    exists_lt_eventually_exists_sourceCode hX herg hd hd₀ href hW hR hC hRC hδ
  filter_upwards [h, eventually_ge_atTop 0] with T hT hT0
  obtain ⟨M, f, g, hM, h1, h2, h3⟩ := hT
  exact ⟨M, f, g, hM.trans (exp_le_exp.2 (mul_le_mul_of_nonneg_right hC'.le hT0)), h1, h2, h3⟩

/-- **Transmission of a source over a noisy channel** (Shannon 1948, 1959). For a stationary ergodic
sequence of samples, `2W₁` per unit of time, with a continuous bounded nonnegative distance `d`, of
rate `R` per unit of time for the fidelity `v`, and a family of channels on the blocks of
`⌊2WT⌋` samples of capacity `C > 0` per unit of time with the codewords in `A n`, information stable
up to `C`, with `R ≤ C`: for every `δ > 0`, for all large `T`, there are a measurable encoder `f` of
the source blocks into the codewords and a measurable decoder `g` of the received blocks such that
the fidelity `∫∫ (1/n) ∑ᵢ d(xᵢ, g(y)ᵢ) κ(f x)(dy) dP(x)` is at most `v + δ`. -/
theorem eventually_exists_system_of_le (hX : ∀ k, Measurable (X k))
    (herg : IsErgodicSequence X prob) (hd : Continuous (Function.uncurry d))
    (hd₀ : ∀ x y, 0 ≤ d x y) {D : ℝ} (hdD : ∀ x y, d x y ≤ D) {W₁ : ℝ} (hW₁ : 0 < W₁)
    (hR : HasRatePerTime (fun n ↦ prob.map (sampleBlock X n)) (fun _ ↦ blockDistortion d) W₁ v
      R)
    {κ : (n : ℕ) → Kernel (Fin n → ℝ) (Fin n → ℝ)} [∀ n, IsMarkovKernel (κ n)]
    {A : (n : ℕ) → Set (Fin n → ℝ)} (hW : 0 < W)
    (hcap : HasCapacityPerTime κ (fun n ↦ {μ | IsProbabilityMeasure μ ∧ μ (A n)ᶜ = 0}) W C)
    (hstab : ∀ R' < C, ∃ μ : (n : ℕ) → Measure (Fin n → ℝ), (∀ n, IsProbabilityMeasure (μ n)) ∧
      Tendsto (fun n : ℕ ↦ μ n (A n)ᶜ) atTop (𝓝 0) ∧
      (∀ n, μ n ⊗ₘ κ n ≪ (μ n).prod (κ n ∘ₘ μ n)) ∧
      Tendsto (fun n : ℕ ↦ (μ n ⊗ₘ κ n)
        {z | llr (μ n ⊗ₘ κ n) ((μ n).prod (κ n ∘ₘ μ n)) z ≤ R' / (2 * W) * n}) atTop (𝓝 0))
    (hC : 0 < C) (hRC : R ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T in atTop, ∃ (f : (Fin ⌊2 * W₁ * T⌋₊ → ℝ) → (Fin ⌊2 * W * T⌋₊ → ℝ))
      (g : (Fin ⌊2 * W * T⌋₊ → ℝ) → (Fin ⌊2 * W₁ * T⌋₊ → ℝ)),
      Measurable f ∧ Measurable g ∧ (∀ x, f x ∈ A ⌊2 * W * T⌋₊) ∧
      ∫ x, ∫ y, blockDistortion d x (g y) ∂(κ ⌊2 * W * T⌋₊ (f x))
        ∂(prob.map (sampleBlock X ⌊2 * W₁ * T⌋₊)) ≤ v + δ := by
  classical
  have hprob := isProbabilityMeasure_map_sampleBlock (prob := prob) hX
  have hD : 0 ≤ D := (hd₀ 0 0).trans (hdD 0 0)
  have href : ∃ y₀, Integrable (fun ω ↦ d (X 0 ω) y₀) prob :=
    ⟨0, Integrable.of_bound (((hd.comp (Continuous.prodMk_left 0)).measurable.comp
      (hX 0)).aestronglyMeasurable) D (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (hd₀ _ _)]; exact hdD _ _)⟩
  have hblock : ∀ {n : ℕ} (x y : Fin n → ℝ), 0 ≤ blockDistortion d x y ∧
      blockDistortion d x y ≤ D := fun {n} x y ↦ by
    refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ ↦ hd₀ _ _) (Nat.cast_nonneg _), ?_⟩
    refine div_le_of_le_mul₀ (Nat.cast_nonneg _) hD ?_
    refine (Finset.sum_le_sum fun i _ ↦ hdD (x i) (y i)).trans_eq ?_
    simp [mul_comm]
  -- a source code at a rate below the capacity, and a channel code at a rate between the two
  obtain ⟨C', hC', hsource⟩ :=
    exists_lt_eventually_exists_sourceCode hX herg hd hd₀ href hW₁ hR hC hRC (half_pos hδ)
  have hε : 0 < δ / (2 * (D + 1)) := by positivity
  have hchannel := eventually_exists_channelCode_of_informationStable (κ := κ) hW hstab hC' hε
  filter_upwards [hsource, hchannel] with T hT₁ hT₂
  obtain ⟨M, f, g, hM, hf, hint, hval⟩ := hT₁
  obtain ⟨M', code, hM', hdec, hcw, herr⟩ := hT₂
  have hMM : M ≤ M' := by exact_mod_cast hM.trans hM'
  set ν := prob.map (sampleBlock X ⌊2 * W₁ * T⌋₊) with hν
  let e : Fin M → Fin M' := Fin.castLE hMM
  have he : Function.Injective e := Fin.castLE_injective hMM
  -- the received signal is decoded as the message whose decoding set contains it
  let g' : (Fin ⌊2 * W * T⌋₊ → ℝ) → (Fin ⌊2 * W₁ * T⌋₊ → ℝ) := fun y ↦
    ∑ m, (code.decodingSet (e m)).indicator (fun _ ↦ g m) y
  have hg' : Measurable g' := Finset.measurable_sum _ fun m _ ↦
    measurable_const.indicator (hdec (e m))
  have hgin : ∀ m, ∀ y ∈ code.decodingSet (e m), g' y = g m := fun m y hy ↦ by
    simp only [g']
    rw [Finset.sum_eq_single m (fun m' _ hm' ↦ ?_) (by simp), Set.indicator_of_mem hy]
    refine Set.indicator_of_notMem (fun hy' ↦ ?_) _
    exact Set.disjoint_left.1 (code.pairwise_disjoint (he.ne hm')) hy' hy
  have hcwm : Measurable fun m : Fin M ↦ code.codeword (e m) := measurable_of_finite _
  refine ⟨fun x ↦ code.codeword (e (f x)), g', hcwm.comp hf, hg', fun x ↦ hcw _, ?_⟩
  -- the errors of the channel add at most `ε D`
  have hinner : ∀ x, ∫ y, blockDistortion d x (g' y) ∂(κ ⌊2 * W * T⌋₊ (code.codeword (e (f x)))) ≤
      blockDistortion d x (g (f x)) + δ / 2 := fun x ↦ by
    set η := κ ⌊2 * W * T⌋₊ (code.codeword (e (f x))) with hη
    set A := code.decodingSet (e (f x)) with hA
    have hAm : MeasurableSet A := hdec _
    have h1 : η.real Aᶜ ≤ δ / (2 * (D + 1)) := by
      refine ENNReal.toReal_le_of_le_ofReal hε.le (le_trans ?_ herr)
      exact le_iSup (fun m ↦ code.errorProb (κ ⌊2 * W * T⌋₊) m) (e (f x))
    have h2 : ∀ y, blockDistortion d x (g' y) ≤
        blockDistortion d x (g (f x)) + Aᶜ.indicator (fun _ ↦ D) y := fun y ↦ by
      by_cases hy : y ∈ A
      · rw [hgin _ y hy, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hy), add_zero]
      · rw [Set.indicator_of_mem (Set.mem_compl hy)]
        linarith [(hblock x (g' y)).2, (hblock x (g (f x))).1]
    have h3 : Integrable (Aᶜ.indicator fun _ ↦ D) η := (integrable_const _).indicator hAm.compl
    have h4 : Integrable (fun y ↦ blockDistortion d x (g' y)) η := by
      refine Integrable.of_bound (((measurable_uncurry_blockDistortion hd _).comp
        (measurable_const.prodMk hg')).aestronglyMeasurable) D (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_of_nonneg (hblock _ _).1]
      exact (hblock _ _).2
    refine (integral_mono h4 ((integrable_const _).add h3) h2).trans ?_
    have h5 := integral_add (integrable_const (μ := η) (blockDistortion d x (g (f x)))) h3
    refine h5.le.trans ?_
    rw [integral_indicator_const _ hAm.compl]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have h6 : η.real Aᶜ * D ≤ δ / (2 * (D + 1)) * (D + 1) :=
      mul_le_mul h1 (by linarith) hD hε.le
    have h7 : δ / (2 * (D + 1)) * (D + 1) = δ / 2 := by field_simp
    linarith
  have hbound : Integrable (fun x ↦ blockDistortion d x (g (f x)) + δ / 2) ν :=
    hint.add (integrable_const _)
  calc _ ≤ ∫ x, (blockDistortion d x (g (f x)) + δ / 2) ∂ν :=
        integral_mono_of_nonneg (ae_of_all _ fun x ↦ integral_nonneg fun y ↦ (hblock _ _).1)
          hbound (ae_of_all _ hinner)
    _ = ∫ x, blockDistortion d x (g (f x)) ∂ν + δ / 2 := by
        rw [integral_add hint (integrable_const _)]; simp
    _ ≤ v + δ := by linarith

end Ergodic

section Converse

variable {ν : (n : ℕ) → Measure (Fin n → ℝ)} [∀ n, IsProbabilityMeasure (ν n)]
  {ρ : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ} {W v R C : ℝ}

/-- **The converse for a source and a fidelity criterion.** For any laws `ν n` of the source blocks
and any measurable block evaluations `ρ n`, of rate `R` per unit of time for the fidelity `v`, whose
rates at the fidelities near `v` stay near `R`, and `C < R`: there is `δ > 0` such that, for all
large `T`, every code of the blocks of `⌊2WT⌋` samples into at most `exp (CT)` messages has a
fidelity above `v + δ`. -/
theorem exists_pos_lt_integral_sourceCode_of_lt (hρ : ∀ n, Measurable (Function.uncurry (ρ n)))
    (hR : HasRatePerTime ν ρ W v R)
    (hcont : ∀ ε > 0, ∃ δ > 0, ∀ᶠ T in atTop, ∀ v' ≤ v + δ,
      ENNReal.ofReal ((R - ε) * T) ≤ rateAtFidelity (ν ⌊2 * W * T⌋₊) (ρ ⌊2 * W * T⌋₊) v')
    (hRC : C < R) :
    ∃ δ > 0, ∀ᶠ T in atTop, ∀ (M : ℕ) (f : (Fin ⌊2 * W * T⌋₊ → ℝ) → Fin M)
      (g : Fin M → Fin ⌊2 * W * T⌋₊ → ℝ),
      (M : ℝ) ≤ exp (C * T) → Measurable f →
      Integrable (fun x ↦ ρ ⌊2 * W * T⌋₊ x (g (f x))) (ν ⌊2 * W * T⌋₊) →
      v + δ < ∫ x, ρ ⌊2 * W * T⌋₊ x (g (f x)) ∂(ν ⌊2 * W * T⌋₊) := by
  obtain ⟨δ, hδ, h⟩ := hcont ((R - C) / 2) (by linarith)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with T hT hT0 M f g hM hf hint
  by_contra hcon
  have h1 := (hT _ (not_lt.1 hcon)).trans
    (rateAtFidelity_integral_sourceCode_le _ (hρ _) hf g hint)
  have hM0 : 0 < M := (f fun _ ↦ 0).pos
  have h2 : log M ≤ C * T := (log_le_iff_le_exp (Nat.cast_pos.2 hM0)).2 hM
  have h3 : 0 ≤ log M := log_natCast_nonneg M
  have h4 : R - (R - C) / 2 = C + (R - C) / 2 := by ring
  rw [ENNReal.ofReal_le_ofReal_iff h3, h4] at h1
  nlinarith

/-- **The converse through any channel** (data processing). For any laws `ν n` of the source
blocks, `2W₁` samples per unit of time, and measurable block evaluations `ρ n`, of rate `R` per unit
of time for the fidelity `v`, whose rates at the fidelities near `v` stay near `R`, and a family of
channels on the blocks of `⌊2WT⌋` samples of capacity `C < R` per unit of time under the constraints
`S n`: there is `δ > 0` such that, for all large `T`, every system made of an encoder `enc` whose
input law satisfies the constraint, the channel, and a decoder `dec` has a fidelity above
`v + δ`. -/
theorem exists_pos_lt_integral_system_of_lt (hρ : ∀ n, Measurable (Function.uncurry (ρ n)))
    {W₁ : ℝ} (hR : HasRatePerTime ν ρ W₁ v R)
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
  obtain ⟨δ, hδ, h⟩ := hcont ((R - C) / 2) (by linarith)
  refine ⟨δ, hδ, ?_⟩
  have hlt : ENNReal.ofReal C < ENNReal.ofReal (R - (R - C) / 2) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith [hC.1])).2 (by linarith)
  filter_upwards [h, eventually_gt_atTop 0, hC.2.eventually (gt_mem_nhds hlt)]
    with T hT hT0 hTC enc dec _ _ hS hint
  by_contra hcon
  have h1 : rateAtFidelity (ν ⌊2 * W₁ * T⌋₊) (ρ ⌊2 * W₁ * T⌋₊)
      (∫ z, ρ ⌊2 * W₁ * T⌋₊ z.1 z.2
        ∂(ν ⌊2 * W₁ * T⌋₊ ⊗ₘ (dec ∘ₖ (κ ⌊2 * W * T⌋₊ ∘ₖ enc)))) ≤
      mutualInfoMeasure (ν ⌊2 * W₁ * T⌋₊ ⊗ₘ (dec ∘ₖ (κ ⌊2 * W * T⌋₊ ∘ₖ enc))) :=
    iInf_le_of_le _ (iInf_le_of_le inferInstance (iInf_le_of_le hint (iInf_le_of_le rfl le_rfl)))
  have h2 : mutualInfoMeasure (ν ⌊2 * W₁ * T⌋₊ ⊗ₘ (dec ∘ₖ (κ ⌊2 * W * T⌋₊ ∘ₖ enc))) ≤
      channelCapacity (κ ⌊2 * W * T⌋₊) (S ⌊2 * W * T⌋₊) :=
    (mutualInfoMeasure_compProd_comp_le _ _ _ _).trans
      (le_iSup₂ (f := fun μ (_ : μ ∈ S ⌊2 * W * T⌋₊) ↦
        mutualInfoMeasure (μ ⊗ₘ κ ⌊2 * W * T⌋₊)) _ hS)
  have h3 := (hT _ (not_lt.1 hcon)).trans (h1.trans h2)
  rw [ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.2 hT0).ne')
    (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul (by linarith [hC.1])] at hTC
  exact absurd h3 (not_le.2 hTC)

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

end InformationTheory
