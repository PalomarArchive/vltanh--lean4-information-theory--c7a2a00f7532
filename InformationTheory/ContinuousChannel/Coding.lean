module

public import InformationTheory.ContinuousChannel.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-! # Codes for channels with a continuous alphabet

A code of `M` messages for a channel from `X` to `Y` assigns a codeword to each message and a
decoding set to each message, the decoding sets being disjoint; the message `m` is received
correctly when the received signal falls in its decoding set. Its error probabilities are those
of the complements of the decoding sets; the frequency of errors for equally likely messages is
their average.

For a memoryless channel on the real line, with an additive cost on the codewords (for example the
power `∑ᵢ xᵢ² ≤ n P`), the capacity `c` per sample under the cost is the limit of the rates of
reliable codes: for each rate `R < 2Wc` per unit of time and each `ε > 0`, codes of duration `T`
with `exp (RT)` codewords of cost at most `n β` and maximal error probability at most `ε` exist for
all large `T` (Shannon 1948; Feinstein 1954; Gallager 1968, Chapter 7, for continuous alphabets
with input constraints); for each rate `R > 2Wc`, the frequency of errors of codes with `exp (RT)` codewords whose
average cost is at most `n β` stays above a positive constant (the converse, through Fano's
inequality).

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

* `InformationTheory.eventually_exists_channelCode_of_lt`: reliable codes below the capacity.
* `InformationTheory.exists_pos_le_avgErrorProb_of_lt`: the converse above the capacity.
* `InformationTheory.sum_sq_lt_iff_prod_gaussianPDFReal_lt`: minimum distance is maximum
  likelihood for white Gaussian noise.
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

section Memoryless

variable {κ₁ : Kernel ℝ ℝ} [IsMarkovKernel κ₁] {κ : (n : ℕ) → Kernel (Fin n → ℝ) (Fin n → ℝ)}
  {b : ℝ → ℝ} {β c W : ℝ}

/-- **The coding theorem for memoryless channels.** For a memoryless channel whose capacity per
sample under the cost `b(x) ≤ β` is `c`, with `2W` samples per unit of time, every rate `R < 2Wc`
is attainable with arbitrarily small error probability: for each `ε > 0`, for all large `T`, there
is a code of `⌊2WT⌋` samples with at least `exp (RT)` codewords, each of cost at most `⌊2WT⌋ β`,
measurable decoding sets, and maximal error probability at most `ε`. -/
theorem eventually_exists_channelCode_of_lt (hκ : ∀ n, IsMemorylessKernel κ₁ (κ n))
    (hb : Measurable b) (hβ : ∃ x, b x ≤ β)
    (hc : channelCapacity κ₁ (costConstraint b β) = ENNReal.ofReal c) (hc₀ : 0 ≤ c) (hW : 0 < W)
    {R : ℝ} (hR : R < 2 * W * c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∃ (M : ℕ) (code : ChannelCode (Fin ⌊2 * W * T⌋₊ → ℝ) (Fin ⌊2 * W * T⌋₊ → ℝ) M),
      exp (R * T) ≤ M ∧ (∀ m, MeasurableSet (code.decodingSet m)) ∧
      (∀ m, ∑ i, b (code.codeword m i) ≤ ⌊2 * W * T⌋₊ * β) ∧
      code.maxErrorProb (κ ⌊2 * W * T⌋₊) ≤ ENNReal.ofReal ε := by
  sorry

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
  sorry

end Memoryless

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
  sorry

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
  sorry

end MinimumDistance

end InformationTheory
