module

public import InformationTheory.ContinuousChannel.AdditiveNoise
public import InformationTheory.ContinuousChannel.CodingCells
public import InformationTheory.ContinuousChannel.CodingConverse
public import InformationTheory.ContinuousChannel.CodingFeinstein
public import InformationTheory.ContinuousChannel.CodingMemoryless
public import InformationTheory.ContinuousChannel.CodingRandom
public import InformationTheory.ContinuousChannel.CodingRandomAssociation
public import InformationTheory.ContinuousChannel.CodingSpectral
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-! # Codes for channels with a continuous alphabet

A code of `M` messages for a channel from `X` to `Y` assigns a codeword to each message and a
decoding set to each message, the decoding sets being disjoint; the message `m` is received
correctly when the received signal falls in its decoding set. Its error probabilities are those
of the complements of the decoding sets; the frequency of errors for equally likely messages is
their average.

For any family of channels on the blocks of `n = ⌊2WT⌋` samples whose capacity per unit of time
under the constraints `S n` on the input laws is `C`, a rate `R > C` keeps the frequency of errors
above a positive constant: when the uniform law on the codewords of a code of `M` equally likely
messages satisfies the constraint, the information between the message and the received signal is at
most the capacity of the block by data processing, and Fano's inequality bounds the frequency of
errors below by `1 - (C_n + log 2) / log M`. The constraint may be on the average cost of the
codewords, or on each codeword, as for a peak power.

Rates below `C` are attainable when the channel is information stable from below: for every `R < C`
there are input laws `μ n`, concentrated on the signals `A n` allowed as codewords, for which the
information density `log d(μ ⊗ₘ κ) / d(μ × (κ ∘ₘ μ))` exceeds `(R / 2W) n` with probability tending
to `1`. The codewords are associated at random with the messages, drawn independently from `μ n`,
and a received signal is decoded as the only message whose information density with it exceeds a
threshold (Shannon 1948, 1957). This gives codes of `exp (RT)` codewords in `A n` with maximal error
probability tending to `0`. Feinstein's lemma (Feinstein 1954), which chooses the codewords one
after the other, is `InformationTheory.exists_codewords_of_testSet`. Memoryless channels with an
additive cost on the codewords (Shannon 1948; Gallager 1968, Chapter 7) and channels adding a
stationary Gaussian noise with a spectral density, under the power `∑ᵢ xᵢ² ≤ n P`, are information
stable at their capacity. For memoryless channels the codes are obtained from those of a discrete
channel, by the division of the samples into cells (Shannon 1948).

The minimum distance decoder chooses the codeword nearest to the received signal in Euclidean
distance; for white Gaussian noise it chooses the most probable codeword a posteriori, the
messages being equally likely. A code chosen at random, with codewords drawn independently from
white Gaussian noise of power `P`, and decoded by minimum distance, transmits through white
Gaussian noise of power `N` at rates approaching `W log ((P + N) / N)` per unit of time for almost
every choice of the codewords: if `M(ε, T)` is the largest number of the codewords drawn that keeps
the frequency of errors at most `ε`, then `lim_{ε → 0} lim_{T → ∞} log M(ε, T) / T` is
`W log ((P + N) / N)` almost surely.

## Main definitions

* `InformationTheory.ChannelCode`, `InformationTheory.ChannelCode.errorProb`,
  `InformationTheory.ChannelCode.avgErrorProb`, `InformationTheory.ChannelCode.maxErrorProb`
* `InformationTheory.minDistanceCode`, `InformationTheory.maxGoodPrefix`

## Main statements

* `InformationTheory.exists_pos_le_avgErrorProb_of_hasCapacityPerTime`: the converse for any
  family of channels and any constraint; `InformationTheory.exists_pos_le_avgErrorProb_of_cost` and
  `InformationTheory.exists_pos_le_avgErrorProb_of_mem` for an average cost and for a set of
  signals.
* `InformationTheory.eventually_exists_channelCode_of_informationStable`: reliable codes below
  the capacity under information stability.
* `InformationTheory.eventually_exists_channelCode_of_lt`,
  `InformationTheory.exists_pos_le_avgErrorProb_of_lt`: memoryless channels.
* `InformationTheory.eventually_exists_channelCode_spectralGaussian`: stationary Gaussian noise
  with a spectral density.
* `InformationTheory.sum_sq_lt_iff_prod_gaussianPDFReal_lt`: minimum distance is maximum
  likelihood for white Gaussian noise.
* `InformationTheory.eventually_le_avgErrorProb_whiteNoise`: the strong converse for white
  Gaussian noise.
* `InformationTheory.ae_tendsto_log_maxGoodPrefix`: random codes.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal

namespace InformationTheory

/-- A code of `M` messages for a channel from `X` to `Y`: a codeword for each message, and
pairwise disjoint decoding sets. -/
structure ChannelCode (X Y : Type*) (M : ℕ) where
  /-- The signal sent for the message `m`. -/
  codeword : Fin M → X
  /-- The received signals decoded as the message `m`. -/
  decodingSet : Fin M → Set Y
  pairwise_disjoint : Pairwise (Function.onFun Disjoint decodingSet)

namespace ChannelCode

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {M : ℕ}

/-- The probability that the message `m` is not decoded correctly through the channel `κ`. -/
noncomputable def errorProb (c : ChannelCode X Y M) (κ : Kernel X Y) (m : Fin M) : ℝ≥0∞ :=
  κ (c.codeword m) (c.decodingSet m)ᶜ

/-- The frequency of errors for equally likely messages: the average of the error
probabilities. -/
noncomputable def avgErrorProb (c : ChannelCode X Y M) (κ : Kernel X Y) : ℝ≥0∞ :=
  (∑ m, c.errorProb κ m) / M

/-- The largest error probability of the messages. -/
noncomputable def maxErrorProb (c : ChannelCode X Y M) (κ : Kernel X Y) : ℝ≥0∞ :=
  ⨆ m, c.errorProb κ m

end ChannelCode

section General

variable {κ : (n : ℕ) → Kernel (Fin n → ℝ) (Fin n → ℝ)} [∀ n, IsMarkovKernel (κ n)] {W C : ℝ}

/-- **The converse of the coding theorem for any channel** (Fano's inequality and data
processing). For a family of channels on the blocks of `n = ⌊2WT⌋` samples with capacity `C` per
unit of time under the constraints `S n` on the input laws, at a rate `R > C` the frequency of
errors stays above a positive constant: for all large `T`, every code with at least `exp (RT)`
codewords, measurable decoding sets and a uniform law on the codewords that satisfies the constraint
has a frequency of errors at least `δ`. -/
theorem exists_pos_le_avgErrorProb_of_hasCapacityPerTime
    {S : (n : ℕ) → Set (Measure (Fin n → ℝ))} (hC : HasCapacityPerTime κ S W C) {R : ℝ}
    (hR : C < R) :
    ∃ δ > 0, ∀ᶠ T in atTop, ∀ (M : ℕ)
      (code : ChannelCode (Fin ⌊2 * W * T⌋₊ → ℝ) (Fin ⌊2 * W * T⌋₊ → ℝ) M),
      exp (R * T) ≤ M → (∀ m, MeasurableSet (code.decodingSet m)) →
      (uniformMessage M).map code.codeword ∈ S ⌊2 * W * T⌋₊ →
      ENNReal.ofReal δ ≤ code.avgErrorProb (κ ⌊2 * W * T⌋₊) := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_le_error_of_hasCapacityPerTime hC hR
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h] with T hT M code hM hD hS
  exact hT M code.codeword code.decodingSet hM hD code.pairwise_disjoint hS

/-- The converse of the coding theorem for any channel under the average cost `∑ᵢ b(xᵢ) ≤ n β`, for
codes whose codewords have an average cost at most `n β`. -/
theorem exists_pos_le_avgErrorProb_of_cost {b : ℝ → ℝ} (hb : Measurable b) {β : ℝ}
    (hC : HasCapacityPerTime κ (fun n ↦ costConstraint (fun x ↦ ∑ i, b (x i)) (n * β)) W C)
    {R : ℝ} (hR : C < R) :
    ∃ δ > 0, ∀ᶠ T in atTop, ∀ (M : ℕ)
      (code : ChannelCode (Fin ⌊2 * W * T⌋₊ → ℝ) (Fin ⌊2 * W * T⌋₊ → ℝ) M),
      exp (R * T) ≤ M → (∀ m, MeasurableSet (code.decodingSet m)) →
      ∑ m, ∑ i, b (code.codeword m i) ≤ M * (⌊2 * W * T⌋₊ * β) →
      ENNReal.ofReal δ ≤ code.avgErrorProb (κ ⌊2 * W * T⌋₊) := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_le_avgErrorProb_of_hasCapacityPerTime hC hR
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h] with T hT M code hM hD hcost
  have hM0 : 0 < M := by exact_mod_cast (exp_pos _).trans_le hM
  have hu := isProbabilityMeasure_uniformMessage hM0
  have hc : Measurable code.codeword := measurable_of_countable _
  have hb' : Measurable fun x : Fin ⌊2 * W * T⌋₊ → ℝ ↦ ∑ i, b (x i) :=
    Finset.measurable_sum _ fun i _ ↦ hb.comp (measurable_pi_apply i)
  refine hT M code hM hD ⟨inferInstance, ?_, ?_⟩
  · rw [integrable_map_measure hb'.aestronglyMeasurable hc.aemeasurable]
    exact .of_finite
  · rw [integral_map hc.aemeasurable hb'.aestronglyMeasurable, integral_uniformMessage,
      div_le_iff₀ (by exact_mod_cast hM0)]
    exact hcost.trans_eq (mul_comm _ _)

/-- The converse of the coding theorem for any channel whose input laws are those carried by the
sets `A n` of signals, for codes whose codewords are in `A n`. -/
theorem exists_pos_le_avgErrorProb_of_mem {A : (n : ℕ) → Set (Fin n → ℝ)}
    (hC : HasCapacityPerTime κ (fun n ↦ {μ | IsProbabilityMeasure μ ∧ μ (A n)ᶜ = 0}) W C) {R : ℝ}
    (hR : C < R) :
    ∃ δ > 0, ∀ᶠ T in atTop, ∀ (M : ℕ)
      (code : ChannelCode (Fin ⌊2 * W * T⌋₊ → ℝ) (Fin ⌊2 * W * T⌋₊ → ℝ) M),
      exp (R * T) ≤ M → (∀ m, MeasurableSet (code.decodingSet m)) →
      (∀ m, code.codeword m ∈ A ⌊2 * W * T⌋₊) →
      ENNReal.ofReal δ ≤ code.avgErrorProb (κ ⌊2 * W * T⌋₊) := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_le_avgErrorProb_of_hasCapacityPerTime hC hR
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h] with T hT M code hM hD hA
  have hu := isProbabilityMeasure_uniformMessage (M := M) (by
    exact_mod_cast (exp_pos _).trans_le hM)
  have hc : Measurable code.codeword := measurable_of_countable _
  refine hT M code hM hD ⟨inferInstance, measure_mono_null
    (Set.compl_subset_compl.2 (Set.range_subset_iff.2 hA)) ?_⟩
  rw [Measure.map_apply hc (Set.finite_range _).measurableSet.compl]
  have : code.codeword ⁻¹' (Set.range code.codeword)ᶜ = ∅ := by ext m; simp
  rw [this, measure_empty]

/-- **The coding theorem under information stability** (Shannon 1948; for channels with memory
Dobrushin 1959, Verdú and Han 1994). Let the signals `A n` be allowed as codewords, and let the
channels be information stable from below up to `C`: for every `R < C` there are input laws `μ n`,
with `μ n (A n)ᶜ → 0`, under which the information density
`log d(μ n ⊗ₘ κ n) / d(μ n × (κ n ∘ₘ μ n))` is at most `(R / 2W) n` with probability tending to `0`.
Then for every `R < C` and `ε > 0`, for all large `T`, there is a code of the `⌊2WT⌋` samples of the
time `T` with at least `exp (RT)` codewords in `A ⌊2WT⌋`, measurable decoding sets and maximal error
probability at most `ε`.

Proof by random association (Shannon 1948, 1957). For `R < R' < C` and `γ = (R' / 2W) n`, the
codewords of `M = 2 ⌈exp (RT)⌉` messages are drawn independently from `μ n`, and a received signal
`y` is decoded as the only message whose information density with `y` exceeds `γ`. The mean over the
codes of the frequency of errors plus the proportion of codewords outside `A n` is at most
`P(density ≤ γ) + μ n (A n)ᶜ + M exp (-γ)`, which tends to `0`; some code does as well as the mean,
and the better half of its messages is kept. -/
theorem eventually_exists_channelCode_of_informationStable {A : (n : ℕ) → Set (Fin n → ℝ)}
    (hW : 0 < W)
    (hstab : ∀ R < C, ∃ μ : (n : ℕ) → Measure (Fin n → ℝ), (∀ n, IsProbabilityMeasure (μ n)) ∧
      Tendsto (fun n : ℕ ↦ μ n (A n)ᶜ) atTop (𝓝 0) ∧
      (∀ n, μ n ⊗ₘ κ n ≪ (μ n).prod (κ n ∘ₘ μ n)) ∧
      Tendsto (fun n : ℕ ↦ (μ n ⊗ₘ κ n)
        {z | llr (μ n ⊗ₘ κ n) ((μ n).prod (κ n ∘ₘ μ n)) z ≤ R / (2 * W) * n}) atTop (𝓝 0))
    {R : ℝ} (hR : R < C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∃ (M : ℕ) (code : ChannelCode (Fin ⌊2 * W * T⌋₊ → ℝ) (Fin ⌊2 * W * T⌋₊ → ℝ) M),
      exp (R * T) ≤ M ∧ (∀ m, MeasurableSet (code.decodingSet m)) ∧
      (∀ m, code.codeword m ∈ A ⌊2 * W * T⌋₊) ∧
      code.maxErrorProb (κ ⌊2 * W * T⌋₊) ≤ ENNReal.ofReal ε := by
  have hne : ∀ᶠ n in atTop, (A n).Nonempty := by
    obtain ⟨μ, hμ, hμA, -⟩ := hstab (C - 1) (by linarith)
    filter_upwards [hμA.eventually_lt_const one_pos] with n hn
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.1 hemp, Set.compl_empty, measure_univ] at hn
    exact lt_irrefl _ hn
  have h := eventually_exists_codewords_of_testSet (κ := κ) hW hne (fun R' hR0 hR' ↦ by
    obtain ⟨μ, hμ, hμA, hac, hlim⟩ := hstab R' hR'
    refine ⟨μ, hμ, hμA, fun n ↦ {z | R' / (2 * W) * n <
      llr (μ n ⊗ₘ κ n) ((μ n).prod (κ n ∘ₘ μ n)) z}, fun n ↦ ?_, fun n ↦ ?_, ?_⟩
    · exact measurableSet_lt measurable_const (measurable_llr _ _)
    · exact ae_comp_section_llr_le _ (μ n) (Measure.fst_compProd _ _) _ (hac n) (by positivity)
    · refine hlim.congr fun n ↦ ?_
      congr 1
      ext z
      simp [not_lt]) hR hε
  filter_upwards [h] with T ⟨M, c, D, h1, h2, h3, h4, h5⟩
  exact ⟨M, ⟨c, D, h3⟩, h1, h2, h4, iSup_le h5⟩

end General

section Memoryless

variable {κ₁ : Kernel ℝ ℝ} [IsMarkovKernel κ₁] {κ : (n : ℕ) → Kernel (Fin n → ℝ) (Fin n → ℝ)}
  {b : ℝ → ℝ} {β c W : ℝ}

/-- **The coding theorem for memoryless channels.** For a memoryless channel whose capacity per
sample under the cost `b(x) ≤ β` is `c`, with `2W` samples per unit of time, every rate `R < 2Wc`
is attainable with arbitrarily small error probability: for each `ε > 0`, for all large `T`, there
is a code of `⌊2WT⌋` samples with at least `exp (RT)` codewords, each of cost at most `⌊2WT⌋ β`,
measurable decoding sets, and maximal error probability at most `ε`. Proof by the division into
cells (Shannon 1948): the samples sent and received are divided into finitely many cells with a rate
near the capacity, and the random association of messages with blocks of cells of the discrete
memoryless channel gives the codes. -/
theorem eventually_exists_channelCode_of_lt (hκ : ∀ n, IsMemorylessKernel κ₁ (κ n))
    (hb : Measurable b) (hβ : ∃ x, b x ≤ β)
    (hc : channelCapacity κ₁ (costConstraint b β) = ENNReal.ofReal c) (hc₀ : 0 ≤ c) (hW : 0 < W)
    {R : ℝ} (hR : R < 2 * W * c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∃ (M : ℕ) (code : ChannelCode (Fin ⌊2 * W * T⌋₊ → ℝ) (Fin ⌊2 * W * T⌋₊ → ℝ) M),
      exp (R * T) ≤ M ∧ (∀ m, MeasurableSet (code.decodingSet m)) ∧
      (∀ m, ∑ i, b (code.codeword m i) ≤ ⌊2 * W * T⌋₊ * β) ∧
      code.maxErrorProb (κ ⌊2 * W * T⌋₊) ≤ ENNReal.ofReal ε := by
  have hmk : ∀ n, IsMarkovKernel (κ n) := fun n ↦ ⟨fun x ↦ by rw [hκ n x]; infer_instance⟩
  have h2W : 0 < 2 * W := by positivity
  rcases le_or_gt R 0 with hR0 | hR0
  · -- one message is enough
    obtain ⟨x₀, hx₀⟩ := hβ
    filter_upwards [eventually_ge_atTop 0] with T hT
    refine ⟨1, ⟨fun _ _ ↦ x₀, fun _ ↦ Set.univ, fun m m' h ↦
      absurd (Subsingleton.elim m m') h⟩, ?_, fun _ ↦ .univ, fun _ ↦ ?_, ?_⟩
    · simpa using mul_nonpos_of_nonpos_of_nonneg hR0 hT
    · change ∑ _i : Fin ⌊2 * W * T⌋₊, b x₀ ≤ _
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      gcongr
    · simp [ChannelCode.maxErrorProb, ChannelCode.errorProb]
  · obtain ⟨r, hr1, hr2⟩ := exists_between (show R / (2 * W) < c by
      rw [div_lt_iff₀ h2W]; linarith)
    have hr0 : 0 < r := (by positivity : 0 < R / (2 * W)).trans hr1
    have hgap : 0 < 2 * W * r - R := by
      rw [div_lt_iff₀ h2W] at hr1; linarith
    have hlim : Tendsto (fun T : ℝ ↦ (2 * W * r - R) * T) atTop atTop :=
      tendsto_id.const_mul_atTop hgap
    filter_upwards [(tendsto_floor_two_mul_mul_atTop hW).eventually
      (eventually_exists_codewords_of_cells hκ hb hr0.le
        (hc ▸ (ENNReal.ofReal_lt_ofReal_iff (hr0.trans hr2)).2 hr2) hε),
      hlim.eventually_ge_atTop (r + log 2)] with T ⟨M, x, D, h1, h2, h3, h4, h5⟩ hT
    refine ⟨M, ⟨x, D, h3⟩, le_trans ?_ h1, h2, h4, iSup_le h5⟩
    rw [le_div_iff₀ two_pos]
    have hn : 2 * W * T - 1 ≤ ⌊2 * W * T⌋₊ := (Nat.sub_one_lt_floor _).le
    calc exp (R * T) * 2 = exp (R * T + log 2) := by rw [exp_add, exp_log two_pos]
      _ ≤ exp ((2 * W * T - 1) * r) := exp_le_exp.2 (by linarith)
      _ ≤ _ := exp_le_exp.2 (by gcongr)

/-- **The converse of the coding theorem for memoryless channels.** For a memoryless channel whose
capacity per sample under the cost `b(x) ≤ β` is `c`, at a rate `R > 2Wc` the frequency of errors
stays above a positive constant: for all large `T`, every code of `⌊2WT⌋` samples with at least
`exp (RT)` codewords, measurable decoding sets, and average cost of the codewords at most
`⌊2WT⌋ β`, has a frequency of errors at least `δ`. -/
theorem exists_pos_le_avgErrorProb_of_lt (hκ : ∀ n, IsMemorylessKernel κ₁ (κ n))
    (hb : Measurable b) (hc : channelCapacity κ₁ (costConstraint b β) = ENNReal.ofReal c)
    (hc₀ : 0 ≤ c) (hW : 0 < W) {R : ℝ} (hR : 2 * W * c < R) :
    ∃ δ > 0, ∀ᶠ T in atTop, ∀ (M : ℕ)
      (code : ChannelCode (Fin ⌊2 * W * T⌋₊ → ℝ) (Fin ⌊2 * W * T⌋₊ → ℝ) M),
      exp (R * T) ≤ M → (∀ m, MeasurableSet (code.decodingSet m)) →
      ∑ m, ∑ i, b (code.codeword m i) ≤ M * (⌊2 * W * T⌋₊ * β) →
      ENNReal.ofReal δ ≤ code.avgErrorProb (κ ⌊2 * W * T⌋₊) := by
  have hmk : ∀ n, IsMarkovKernel (κ n) := fun n ↦ ⟨fun x ↦ by rw [hκ n x]; infer_instance⟩
  by_cases hβ : ∃ x, b x ≤ β
  · exact exists_pos_le_avgErrorProb_of_cost hb
      (hasCapacityPerTime_of_isMemorylessKernel hκ hb hβ hc hc₀ hW) hR
  · push Not at hβ
    refine ⟨1, one_pos, ?_⟩
    filter_upwards [(tendsto_floor_two_mul_mul_atTop hW).eventually_gt_atTop 0] with T hT M code hM
      _ hcost
    have hM0 : 0 < M := by exact_mod_cast (exp_pos _).trans_le hM
    refine absurd hcost (not_le.2 ?_)
    have : Nonempty (Fin M) := ⟨⟨0, hM0⟩⟩
    have : Nonempty (Fin ⌊2 * W * T⌋₊) := ⟨⟨0, hT⟩⟩
    calc (M : ℝ) * (⌊2 * W * T⌋₊ * β) = ∑ _m : Fin M, ∑ _i : Fin ⌊2 * W * T⌋₊, β := by simp
      _ < _ := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun m _ ↦
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hβ _

end Memoryless

section Spectral

variable {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]

/-- **Coding for stationary Gaussian noise with a spectral density.** For a channel adding a
stationary Gaussian noise whose samples have a spectral density `S` (nonnegative, positive almost
everywhere, integrable, with `log S` integrable), of capacity `C` per unit of time under the average
power `P`: for every rate `R < C` and `ε > 0`, for all large `T`, there is a code of the `⌊2WT⌋`
samples of the time `T` with at least `exp (RT)` codewords, each of mean squared sample at most
`P`, measurable decoding sets and maximal error probability at most `ε`. Proof: Gaussian inputs
with the water-filling spectrum for a power `P' < P` are information stable, the information
density being, in the coordinates of the eigenvectors of the covariance of the noise, a sum of `n`
independent terms of bounded variance; its mean is within `n (P - P') / 2P'` of the capacity of the
block for the power `P`. The codewords are drawn from these inputs by random association
(`InformationTheory.eventually_exists_codewords_of_testSet`). -/
theorem eventually_exists_channelCode_spectralGaussian {Z : ℤ → Ω → ℝ} {S : ℝ → ℝ}
    (hS₀ : ∀ ν, 0 ≤ S ν) (hSpos : ∀ᵐ ν ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))), 0 < S ν)
    (hS : IntervalIntegrable S volume (-1 / 2) (1 / 2))
    (hlog : IntervalIntegrable (fun ν ↦ log (S ν)) volume (-1 / 2) (1 / 2))
    (hq : HasBlockDensities Z prob fun n ↦ gaussianDensity (spectralToeplitz S n)⁻¹)
    {P W C : ℝ} (hP : 0 < P) (hW : 0 < W)
    (hC : HasCapacityPerTime (fun n ↦ additiveNoiseKernel (prob.map (sampleBlock Z n)))
      (fun n ↦ powerConstraint n P) W C)
    {R : ℝ} (hR : R < C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∃ (M : ℕ) (code : ChannelCode (Fin ⌊2 * W * T⌋₊ → ℝ) (Fin ⌊2 * W * T⌋₊ → ℝ) M),
      exp (R * T) ≤ M ∧ (∀ m, MeasurableSet (code.decodingSet m)) ∧
      (∀ m, ∑ i, code.codeword m i ^ 2 ≤ ⌊2 * W * T⌋₊ * P) ∧
      code.maxErrorProb (additiveNoiseKernel (prob.map (sampleBlock Z ⌊2 * W * T⌋₊))) ≤
        ENNReal.ofReal ε := by
  set A : (n : ℕ) → Set (Fin n → ℝ) := fun n ↦ {x | ∑ i, x i ^ 2 ≤ n * P} with hA
  have h2W : 0 < 2 * W := by positivity
  have h := eventually_exists_codewords_of_testSet
    (κ := fun n ↦ additiveNoiseKernel (prob.map (sampleBlock Z n))) (C := C) (A := A) hW
    (Eventually.of_forall fun n ↦ ⟨0, by
      change ∑ i : Fin n, (0 : Fin n → ℝ) i ^ 2 ≤ n * P
      simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero]
      positivity⟩)
    (fun R' hR0 hR' ↦ by
      set r := R' / (2 * W) with hr
      set ρ := (C / (2 * W) - r) / 4 with hρ
      have hr0 : 0 < r := by positivity
      have hρ0 : 0 < ρ := by
        have : r < C / (2 * W) := (div_lt_div_iff_of_pos_right h2W).2 hR'
        simp only [hρ]; linarith
      set P' := P / (1 + 2 * ρ) with hP'
      have hP'0 : 0 < P' := by positivity
      have hPP' : P = P' * (1 + 2 * ρ) := by simp only [hP']; field_simp
      have hP'P : P' < P := by rw [hPP']; nlinarith
      have hgap : (P - P') / (2 * P') = ρ := by
        rw [div_eq_iff (by positivity)]
        linarith
      set K₂ := (P' + spectralCovariance S 0) * P' * gaussianFourthMoment with hK₂
      -- the input laws and the test sets, block by block
      have hblock : ∀ n : ℕ, ∃ (μ : Measure (Fin n → ℝ))
          (B : Set ((Fin n → ℝ) × (Fin n → ℝ))), IsProbabilityMeasure μ ∧ MeasurableSet B ∧
          (∀ x, (additiveNoiseKernel (prob.map (sampleBlock Z n)) ∘ₘ μ) (Prod.mk x ⁻¹' B) ≤
            ENNReal.ofReal (exp (-(r * n)))) ∧
          (0 < n → μ (A n)ᶜ ≤ ENNReal.ofReal (n * K₂ / (n * (P - P')) ^ 2) ∧
            (ENNReal.ofReal (n * (C / (2 * W) - ρ)) ≤
              channelCapacity (additiveNoiseKernel (prob.map (sampleBlock Z n)))
                (powerConstraint n P) →
              (μ ⊗ₘ additiveNoiseKernel (prob.map (sampleBlock Z n))) Bᶜ ≤
                ENNReal.ofReal (n * gaussianFourthMoment / (n * ρ) ^ 2))) := by
        intro n
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · exact ⟨Measure.dirac 0, ∅, inferInstance, .empty, by simp, fun h ↦ absurd h (lt_irrefl _)⟩
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        obtain ⟨μ, L, hμ, hcap, hpow, htest⟩ := exists_testSet_gaussian hn
          (posDef_spectralToeplitz hS₀ hSpos hS n) (hq n).2.2 hP'0 hP'P
        obtain ⟨B, hB, hsec, hjoint⟩ := htest (r * n)
        have htr : (spectralToeplitz S n).trace / n = spectralCovariance S 0 := by
          simp only [Matrix.trace, Matrix.diag, spectralToeplitz, sub_self, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
        rw [htr] at hpow
        refine ⟨μ, B, hμ, hB, hsec, fun _ ↦ ⟨hpow, fun hlow ↦ hjoint (n * ρ) (by positivity) ?_⟩⟩
        have h1 := hlow.trans hcap
        rw [hgap] at h1
        have h2 : 0 < n * (C / (2 * W) - ρ) := by
          refine mul_pos hn' ?_
          have : C / (2 * W) = r + 4 * ρ := by simp only [hρ]; ring
          rw [this]; linarith
        have h3 := (ENNReal.ofReal_le_ofReal_iff'.1 h1).resolve_right (not_le.2 h2)
        have h4 : C / (2 * W) = r + 4 * ρ := by simp only [hρ]; ring
        rw [h4] at h3
        nlinarith
      choose μ B hμ hB hsec hrest using hblock
      refine ⟨μ, hμ, ?_, B, hB, fun n ↦ Eventually.of_forall (hsec n), ?_⟩
      · have hlim := ENNReal.tendsto_ofReal
          (tendsto_natCast_mul_div_sq K₂ (sub_pos.2 hP'P))
        rw [ENNReal.ofReal_zero] at hlim
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
          (Eventually.of_forall fun _ ↦ zero_le) ?_
        filter_upwards [eventually_gt_atTop 0] with n hn
        exact (hrest n hn).1
      · have hlim := ENNReal.tendsto_ofReal
          (tendsto_natCast_mul_div_sq gaussianFourthMoment hρ0)
        rw [ENNReal.ofReal_zero] at hlim
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
          (Eventually.of_forall fun _ ↦ zero_le) ?_
        -- the capacity of `n` samples is at least `n (C / 2W - ρ)` for large `n`
        have hT : Tendsto (fun n : ℕ ↦ (n : ℝ) / (2 * W)) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_div_const h2W
        have hC0 : 0 < C := hR0.trans hR'
        have hlt : ENNReal.ofReal (C - 2 * W * ρ) < ENNReal.ofReal C :=
          (ENNReal.ofReal_lt_ofReal_iff hC0).2 (by have := mul_pos h2W hρ0; linarith)
        filter_upwards [eventually_gt_atTop 0, (hC.2.comp hT).eventually_const_lt hlt] with n hn h1
        refine (hrest n hn).2 ?_
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        have hfl : ⌊2 * W * ((n : ℝ) / (2 * W))⌋₊ = n := by
          rw [mul_div_cancel₀ _ h2W.ne', Nat.floor_natCast]
        simp only [Function.comp_apply] at h1
        rw [hfl] at h1
        have hT0 : 0 < (n : ℝ) / (2 * W) := by positivity
        have h2 := (ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_pos.2 hT0).ne')
          (Or.inl ENNReal.ofReal_ne_top)).1 h1
        rw [← ENNReal.ofReal_mul' hT0.le] at h2
        refine le_trans (le_of_eq ?_) h2.le
        congr 1
        field_simp) hR hε
  filter_upwards [h] with T ⟨M, c, D, h1, h2, h3, h4, h5⟩
  exact ⟨M, ⟨c, D, h3⟩, h1, h2, h4, iSup_le h5⟩

end Spectral

section MinimumDistance

variable {n : ℕ}

/-- The code with the codewords `cw` and minimum distance decoding: a received signal is decoded
as the message whose codeword is strictly nearest in Euclidean distance (ties are errors). -/
def minDistanceCode {M : ℕ} (cw : Fin M → Fin n → ℝ) : ChannelCode (Fin n → ℝ) (Fin n → ℝ) M where
  codeword := cw
  decodingSet m := {y | ∀ m', m' ≠ m → ∑ i, (y i - cw m i) ^ 2 < ∑ i, (y i - cw m' i) ^ 2}
  pairwise_disjoint := by
    intro m m' hmm'
    rw [Function.onFun, Set.disjoint_left]
    intro y hy hy'
    exact lt_asymm (hy m' (Ne.symm hmm')) (hy' m hmm')

/-- For white Gaussian noise of power `N`, a codeword nearer to the received signal `y` is more
probable a posteriori: its likelihood `∏ᵢ φ_N(yᵢ - cᵢ)` is larger. -/
theorem sum_sq_lt_iff_prod_gaussianPDFReal_lt {N : ℝ} (hN : 0 < N) (y c c' : Fin n → ℝ) :
    ∑ i, (y i - c i) ^ 2 < ∑ i, (y i - c' i) ^ 2 ↔
      ∏ i, gaussianPDFReal 0 N.toNNReal (y i - c' i) <
        ∏ i, gaussianPDFReal 0 N.toNNReal (y i - c i) := by
  have hv : (0 : ℝ) < (N.toNNReal : ℝ) := by rwa [Real.coe_toNNReal _ hN.le]
  have h : ∀ c : Fin n → ℝ, ∏ i, gaussianPDFReal 0 N.toNNReal (y i - c i) =
      (√(2 * π * N.toNNReal))⁻¹ ^ n * exp (-(1 / (2 * N.toNNReal)) * ∑ i, (y i - c i) ^ 2) := by
    intro c
    simp only [gaussianPDFReal, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← exp_sum, Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hK : 0 < (√(2 * π * N.toNNReal))⁻¹ ^ n := by positivity
  rw [h, h, mul_lt_mul_iff_right₀ hK, exp_lt_exp, neg_mul, neg_mul, neg_lt_neg_iff,
    mul_lt_mul_iff_right₀ (by positivity)]

/-- **The strong converse for white Gaussian noise**, a theorem of Shannon (1959): at a rate `R`
above `W log ((P + N) / N)` the frequency of errors tends to `1`, uniformly over the codes of
`⌊2WT⌋` samples with at least `exp (RT)` codewords, each of mean squared sample at most `P`.

Shannon bounds the error probability by the solid angles of the decoding sets, compared with
circular cones. The proof here is by comparison of likelihoods. The probabilities of correct
decoding are compared with those of the same decoding sets under white Gaussian noise of power
`P + N`, whose sum is at most `1`. The logarithm of the likelihood ratio at the codeword sent has a
mean at most `(n/2) log ((P + N) / N)` and a variance `O(n)`, so by Chebyshev's inequality it
exceeds this value by a multiple of `n` with a probability `O(1 / n)`. -/
theorem eventually_le_avgErrorProb_whiteNoise {P N W : ℝ} (hP : 0 ≤ P) (hN : 0 < N) (hW : 0 < W)
    {R : ℝ} (hR : W * log ((P + N) / N) < R) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ T in atTop, ∀ (M : ℕ)
      (code : ChannelCode (Fin ⌊2 * W * T⌋₊ → ℝ) (Fin ⌊2 * W * T⌋₊ → ℝ) M),
      exp (R * T) ≤ M → (∀ m, MeasurableSet (code.decodingSet m)) →
      (∀ m, ∑ i, code.codeword m i ^ 2 ≤ ⌊2 * W * T⌋₊ * P) →
      ENNReal.ofReal (1 - η) ≤
        code.avgErrorProb (additiveNoiseKernel (whiteNoise ⌊2 * W * T⌋₊ N)) := by
  have h2W : 0 < 2 * W := by positivity
  set c := 1 / 2 * log ((P + N) / N) with hc
  have hlog : 0 ≤ log ((P + N) / N) := log_nonneg (by rw [le_div_iff₀ hN]; linarith)
  have hR0 : 0 < R := (mul_nonneg hW.le hlog).trans_lt hR
  set δ := (R / (2 * W) - c) / 2 with hδ
  have hδ0 : 0 < δ := by
    have : c < R / (2 * W) := by
      rw [lt_div_iff₀ h2W]; simp only [hc]; linarith
    simp only [hδ]; linarith
  have hfl := tendsto_floor_two_mul_mul_atTop hW
  have hlim1 := (tendsto_natCast_mul_div_sq (2 + gaussianFourthMoment) hδ0).comp hfl
  have hlim2 : Tendsto (fun n : ℕ ↦ exp (-(δ * n))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hδ0)
  filter_upwards [hlim1.eventually_lt_const (half_pos hη),
    (hlim2.comp hfl).eventually_lt_const (half_pos hη), hfl.eventually_gt_atTop 0,
    eventually_ge_atTop 0] with T h1 h2 hn hT M code hM hD hpow
  simp only [Function.comp_apply] at h1 h2
  have hn' : (0 : ℝ) < ⌊2 * W * T⌋₊ := by exact_mod_cast hn
  have hM0' : (0 : ℝ) < M := (exp_pos _).trans_le hM
  have hM0 : 0 < M := by exact_mod_cast hM0'
  have hnT : (⌊2 * W * T⌋₊ : ℝ) ≤ 2 * W * T := Nat.floor_le (by positivity)
  set γ := (⌊2 * W * T⌋₊ : ℝ) / 2 * log ((P + N) / N) + ⌊2 * W * T⌋₊ * δ with hγ
  refine ofReal_one_sub_le_error_of_sum_correct_le _ hM0 hD hη.le ?_
  refine (whiteNoise_sum_correct_le hP hN code.codeword hD code.pairwise_disjoint γ).trans ?_
  have h3 : ∑ m, additiveNoiseKernel (whiteNoise ⌊2 * W * T⌋₊ N) (code.codeword m)
      {y | γ ≤ whiteInfo P N (code.codeword m) y} ≤ ENNReal.ofReal (η / 2 * M) := by
    calc _ ≤ ∑ _m : Fin M, ENNReal.ofReal (η / 2) := Finset.sum_le_sum fun m _ ↦
          (whiteNoise_gaussianInfo_ge_le hP hN (hpow m) (mul_pos hn' hδ0)).trans
            (ENNReal.ofReal_le_ofReal h1.le)
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
          simp [mul_comm]
  have h4 : exp γ ≤ η / 2 * M := by
    have h5 : γ + δ * ⌊2 * W * T⌋₊ ≤ R * T := by
      calc γ + δ * ⌊2 * W * T⌋₊ = R / (2 * W) * ⌊2 * W * T⌋₊ := by
            simp only [hγ, hδ, hc]; ring
        _ ≤ R / (2 * W) * (2 * W * T) := by gcongr
        _ = R * T := by field_simp
    calc exp γ = exp (-(δ * ⌊2 * W * T⌋₊)) * exp (γ + δ * ⌊2 * W * T⌋₊) := by
          rw [← exp_add]; congr 1; ring
      _ ≤ η / 2 * M := by
          gcongr
          exact (exp_le_exp.2 h5).trans hM
  calc _ ≤ ENNReal.ofReal (η / 2 * M) + ENNReal.ofReal (η / 2 * M) :=
        add_le_add h3 (ENNReal.ofReal_le_ofReal h4)
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- The largest number `M ≥ 1` such that the first `M` terms of the sequence of codewords `s`,
decoded by minimum distance, have a frequency of errors at most `ε` through the channel `κ`. -/
noncomputable def maxGoodPrefix (κ : Kernel (Fin n → ℝ) (Fin n → ℝ)) (s : ℕ → Fin n → ℝ)
    (ε : ℝ) : ℕ :=
  sSup {M | 1 ≤ M ∧
    (minDistanceCode fun m : Fin M ↦ s m).avgErrorProb κ ≤ ENNReal.ofReal ε}

/-- **Random codes for white Gaussian noise.** Draw, for each number of samples `n`, a sequence of
codewords `cw n 0, cw n 1, …`, independent, each white Gaussian noise of power `P`, and decode by
minimum distance through white Gaussian noise of power `N`, with `n = ⌊2WT⌋` samples in the time
`T`. If `M(ε, T)` is the largest number of the first codewords keeping the frequency of errors at
most `ε`, then for almost every choice of the codewords
`lim_{ε → 0} lim_{T → ∞} log M(ε, T) / T = W log ((P + N) / N)`. -/
theorem ae_tendsto_log_maxGoodPrefix {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω}
    [IsProbabilityMeasure prob] {P N W : ℝ} (hP : 0 < P) (hN : 0 < N) (hW : 0 < W)
    {cw : (n : ℕ) → ℕ → Ω → Fin n → ℝ} (hcw : ∀ n k, Measurable (cw n k))
    (hind : ∀ n, iIndepFun (cw n) prob) (hlaw : ∀ n k, HasLaw (cw n k) (whiteNoise n P) prob) :
    ∀ᵐ ω ∂prob, ∃ g : ℝ → ℝ,
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1, Tendsto (fun T : ℝ ↦
        log (maxGoodPrefix (additiveNoiseKernel (whiteNoise ⌊2 * W * T⌋₊ N))
          (fun k ↦ cw ⌊2 * W * T⌋₊ k ω) ε) / T) atTop (𝓝 (g ε))) ∧
      Tendsto g (𝓝[>] 0) (𝓝 (W * log ((P + N) / N))) := by
  set c := 1 / 2 * log ((P + N) / N) with hc
  have hc0 : 0 < c := by
    refine mul_pos (by norm_num) (log_pos ?_)
    rw [lt_div_iff₀ hN]; linarith
  have hlaw' : ∀ n k, prob.map (cw n k) = whiteNoise n P := fun n k ↦ (hlaw n k).map_eq
  have h1 : ∀ᵐ ω ∂prob, ∀ j k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ M : ℕ,
      M = ⌈exp (n * (c - c / (j + 2)))⌉₊ →
      (∑ m : Fin M, additiveNoiseKernel (whiteNoise n N) (cw n m ω)
        (nearestSet (fun k : Fin M ↦ cw n k ω) m)ᶜ) / M ≤ ENNReal.ofReal (1 / (k + 1)) := by
    refine ae_all_iff.2 fun j ↦ ae_all_iff.2 fun k ↦ ?_
    refine ae_eventually_random_error_le hP.le hN hcw hind hlaw' (by positivity) ?_ (by positivity)
    exact div_lt_self hc0 (by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith)
  have h2 : ∀ᵐ ω ∂prob, ∀ j k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ M : ℕ,
      exp (n * (c + c / (j + 2))) ≤ M →
      ENNReal.ofReal (1 - 1 / (k + 1)) ≤
        (∑ m : Fin M, additiveNoiseKernel (whiteNoise n N) (cw n m ω)
          (nearestSet (fun k : Fin M ↦ cw n k ω) m)ᶜ) / M :=
    ae_all_iff.2 fun j ↦ ae_all_iff.2 fun k ↦ ae_eventually_forall_le_random_error hP.le hN hcw
      hind hlaw' (by positivity) (by positivity)
  filter_upwards [h1, h2] with ω hω1 hω2
  refine ⟨fun _ ↦ W * log ((P + N) / N), fun ε hε ↦ ?_, tendsto_const_nhds⟩
  set L : ℕ → ℝ := fun n ↦
    log (maxGoodPrefix (additiveNoiseKernel (whiteNoise n N)) (fun k ↦ cw n k ω) ε) with hL
  -- the exponent of the largest good prefix, per sample
  have hbounds : ∀ j : ℕ, ∀ᶠ n : ℕ in atTop,
      n * (c - c / (j + 2)) ≤ L n ∧ L n ≤ n * (c + c / (j + 2)) := by
    intro j
    obtain ⟨k₁, hk₁⟩ := exists_nat_one_div_lt hε.1
    obtain ⟨k₂, hk₂⟩ := exists_nat_one_div_lt (sub_pos.2 hε.2)
    filter_upwards [hω1 j k₁, hω2 j k₂] with n h3 h4
    set G := {M : ℕ | 1 ≤ M ∧ (minDistanceCode fun m : Fin M ↦ cw n m ω).avgErrorProb
      (additiveNoiseKernel (whiteNoise n N)) ≤ ENNReal.ofReal ε} with hG
    have hub : ∀ M ∈ G, (M : ℝ) < exp (n * (c + c / (j + 2))) := by
      intro M hM
      by_contra hcon
      have h5 : ENNReal.ofReal (1 - 1 / (k₂ + 1)) ≤ ENNReal.ofReal ε :=
        (h4 M (not_lt.1 hcon)).trans hM.2
      rcases ENNReal.ofReal_le_ofReal_iff'.1 h5 with h6 | h6 <;> linarith [hε.1, hε.2]
    have hbdd : BddAbove G := ⟨⌈exp (n * (c + c / (j + 2)))⌉₊, fun M hM ↦ by
      have := (hub M hM).le.trans (Nat.le_ceil _)
      exact_mod_cast this⟩
    set M₀ := ⌈exp (n * (c - c / (j + 2)))⌉₊ with hM₀
    have hM₀G : M₀ ∈ G := ⟨Nat.ceil_pos.2 (exp_pos _),
      (h3 M₀ rfl).trans (ENNReal.ofReal_le_ofReal hk₁.le)⟩
    have hmem : sSup G ∈ G := Nat.sSup_mem ⟨M₀, hM₀G⟩ hbdd
    have hpos : (0 : ℝ) < (sSup G : ℕ) := by exact_mod_cast hmem.1
    change _ ≤ log ((sSup G : ℕ) : ℝ) ∧ log ((sSup G : ℕ) : ℝ) ≤ _
    refine ⟨(le_log_iff_exp_le hpos).2 ?_, (log_le_iff_le_exp hpos).2 (hub _ hmem).le⟩
    calc exp (n * (c - c / (j + 2))) ≤ M₀ := Nat.le_ceil _
      _ ≤ _ := by exact_mod_cast le_csSup hbdd hM₀G
  have hLlim : Tendsto (fun n : ℕ ↦ L n / n) atTop (𝓝 c) := by
    rw [Metric.tendsto_atTop']
    intro η hη
    obtain ⟨j, hj⟩ := exists_nat_gt (c / η)
    have hj' : c / (j + 2) < η := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hη] at hj
      nlinarith
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hbounds j)
    refine ⟨n₀, fun n hn ↦ ?_⟩
    have hn' : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt hn
    obtain ⟨h5, h6⟩ := hn₀ n hn.le
    rw [Real.dist_eq, abs_lt]
    constructor
    · have : c - c / (j + 2) ≤ L n / n := by rw [le_div_iff₀ hn']; linarith
      linarith
    · have : L n / n ≤ c + c / (j + 2) := by rw [div_le_iff₀ hn']; linarith
      linarith
  have hfl := tendsto_floor_two_mul_mul_atTop hW
  have h3 := (hLlim.comp hfl).mul (tendsto_floor_two_mul_mul_div hW)
  rw [show c * (2 * W) = W * log ((P + N) / N) by simp only [hc]; ring] at h3
  refine h3.congr' ?_
  filter_upwards [hfl.eventually_gt_atTop 0] with T hT
  have hT' : (⌊2 * W * T⌋₊ : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  simp only [Function.comp_apply]
  change L ⌊2 * W * T⌋₊ / _ * _ = L ⌊2 * W * T⌋₊ / T
  rw [div_mul_div_cancel₀ hT']

end MinimumDistance

end InformationTheory
