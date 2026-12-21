module

public import InformationTheory.Channels.SourceChannel
public import InformationTheory.Channels.MemorylessRandomCode
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Coding for a noisy channel

A finite-state source of letters `A`, with letters on its lines, is sent over a finite-state channel
with inputs `X` and outputs `Y`. The channel sends one symbol per unit of time and the source
produces `r > 0` letters per unit of time, so that a source of entropy `H` per letter has the
entropy `r H` per unit of time. A block code sends each block of `k` letters as a block of `n`
inputs (`enc`) and decodes each block of `n` outputs into a block of `k` letters (`dec`); it keeps
up with the source when `r n ≤ k`. The message is sent as `b` successive blocks, the source starting
with the law `μ` of its state and the channel in the state `α`, or with the law `ρ` of its state.
The frequency of errors is the expected fraction of the `b k` letters decoded wrongly; the
equivocation is the conditional entropy of the `b k` letters of the message when the received signal
is known, per letter, and `r` times it per unit of time.

The capacity `C` of the channel from the law `ρ` of its initial state is the maximum of the rate of
transmission over all sources (`FiniteStateChannel.IsCapacityFromAll`). When it is approached by
sources whose joint process with the channel is ergodic
(`FiniteStateChannel.HasNearCapacitySources`), an ergodic source of entropy `H` per letter is sent,
by block codes of long duration, with a frequency of errors and an equivocation as small as desired
if `r H ≤ C`, and with an equivocation per unit of time below `r H - C + ε` if `r H > C`. For every
channel and every block code, the equivocation per unit of time of a long message is at least
`r H - C`: the code applied to the source makes a finite-state source, whose rate of transmission is
at most `C`. These are Shannon's fundamental theorem for a discrete channel with noise (1948). For
an indecomposable channel the capacity over all sources is that over the stationary unifilar
sources, it is approached by ergodic sources, and the codes can be taken good from every initial
state and for every number of blocks (Blackwell, Breiman and Thomasian 1958; Gallager, *Information
Theory and Reliable Communication*, 1968, Sections 4.6 and 5.9). For a memoryless channel the
equivocation per unit of time is at least `r H - C` for every number of blocks, since `n` uses of
the channel carry at most `n C`.

The codes of the proof associate the messages at random with input blocks chosen independently with
the law of a source of rate close to `C`; the receiver selects the message of largest probability of
having produced the received block (`FiniteStateChannel.codebookErrorProbFrom`). Almost all such
associations have a small probability of error. The largest number `N(n, q)` of input blocks that
can be used with equal probabilities and a probability of error at most `q` satisfies
`liminf log N(n, q) / n ≥ C`.

A correction scheme serves an observer who sees both the inputs `x` and the outputs `y` of the
first `n` symbols of a source feeding a channel, and sends one of the `N(n)` signals of a noiseless
correction channel, `log N(n) / n → C'`, to a device that sees `y` and outputs the corrected input.
When the joint process is ergodic, the frequency of the remaining errors can be made as small as
desired if `0 < C'` and `C' ≥ H_y(x)`; for every channel, it cannot if `C' < H_y(x)` (Shannon
1948).

## Main definitions

* `InformationTheory.BlockCode A X Y k n`
* `InformationTheory.flattenBlocks`: `b` blocks of `n` symbols as one sequence of `b n` symbols.
* `BlockCode.messageLaw`, `BlockCode.errorFreq`, `BlockCode.equivocation`,
  `BlockCode.errorFreqFrom`, `BlockCode.equivocationFrom`
* `FiniteStateChannel.mixBlockProb`, `FiniteStateChannel.codebookErrorProbFrom`,
  `FiniteStateChannel.maxReliableSignalsFrom`
* `FiniteStateChannel.correctionErrorFreq`

## Main results

* `BlockCode.eventually_exists_errorFreqFrom_lt`, `BlockCode.eventually_exists_equivocationFrom_lt`,
  `BlockCode.le_liminf_equivocationFrom`: the fundamental theorem.
* `BlockCode.exists_errorFreq_lt`, `BlockCode.exists_equivocation_lt`,
  `BlockCode.le_liminf_equivocation`: the fundamental theorem for indecomposable channels.
* `BlockCode.le_equivocation_of_memoryless`: the converse for memoryless channels.
* `FiniteStateChannel.tendsto_sum_codebookErrorProbFrom`: almost all random codes are good.
* `FiniteStateChannel.le_liminf_log_maxReliableSignalsFrom`
* `FiniteStateChannel.exists_correctionErrorFreq_lt`,
  `FiniteStateChannel.le_correctionErrorFreq`: correction of the errors.
-/

@[expose] public section

open Filter Topology Finset

namespace InformationTheory

/-- A block code from `k` letters to `n` symbols: a block of `k` letters of the source is sent as
the block `enc` of `n` inputs of the channel, and a block of `n` outputs is decoded as the block
`dec` of `k` letters. -/
structure BlockCode (A X Y : Type*) (k n : ℕ) where
  /-- The encoder. -/
  enc : (Fin k → A) → Fin n → X
  /-- The decoder. -/
  dec : (Fin n → Y) → Fin k → A

/-- `b` blocks of `n` symbols as one sequence of `b n` symbols, block after block. -/
def flattenBlocks {α : Type*} {b n : ℕ} (w : Fin b → Fin n → α) : Fin (b * n) → α :=
  fun i ↦ w (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

namespace FiniteStateChannel

variable {Q X Y : Type*} [Fintype Q] [Fintype X] [Fintype Y]

/-- The probability that the channel, its initial state having the law `ρ`, receives the block `x`
as the block `y`. -/
noncomputable def mixBlockProb (ch : FiniteStateChannel Q X Y) (ρ : Q → ℝ) {n : ℕ}
    (x : Fin n → X) (y : Fin n → Y) : ℝ :=
  ∑ α, ρ α * ch.blockProb α x y

/-- The probability that the receiver that selects the most probable cause errs, the `M` messages
of the code `c` being sent with equal probabilities and the initial state of the channel having the
law `ρ`. -/
noncomputable def codebookErrorProbFrom (ch : FiniteStateChannel Q X Y) (ρ : Q → ℝ) {M n : ℕ}
    (c : Fin M → Fin n → X) : ℝ :=
  codeError (fun x y ↦ ch.mixBlockProb ρ x y) c

variable [DecidableEq X]

/-- `g` decodes the set `S` of input blocks by maximum likelihood, the initial state of the channel
having the law `ρ`: from the received block `y` it selects a block of `S` of largest probability of
producing `y`, the most probable cause when the blocks of `S` are equally probable. -/
def IsMLDecoderFrom (ch : FiniteStateChannel Q X Y) (ρ : Q → ℝ) {n : ℕ}
    (S : Finset (Fin n → X)) (g : (Fin n → Y) → Fin n → X) : Prop :=
  ∀ y, g y ∈ S ∧ ∀ x ∈ S, ch.mixBlockProb ρ x y ≤ ch.mixBlockProb ρ (g y) y

/-- The probability that `g` decodes wrongly, the blocks of `S` being sent with equal probabilities
and the initial state of the channel having the law `ρ`. -/
noncomputable def decodingErrorProbFrom (ch : FiniteStateChannel Q X Y) (ρ : Q → ℝ) {n : ℕ}
    (S : Finset (Fin n → X)) (g : (Fin n → Y) → Fin n → X) : ℝ :=
  1 - (∑ x ∈ S, ∑ y with g y = x, ch.mixBlockProb ρ x y) / S.card

/-- `N(n, q)`: the largest number of input blocks of length `n` that can be used with equal
probabilities, decoded by maximum likelihood, with a probability of incorrect decoding at most
`q`, the initial state of the channel having the law `ρ`. -/
noncomputable def maxReliableSignalsFrom (ch : FiniteStateChannel Q X Y) (ρ : Q → ℝ) (n : ℕ)
    (q : ℝ) : ℕ :=
  sSup {m | ∃ (S : Finset (Fin n → X)) (g : (Fin n → Y) → Fin n → X),
    S.card = m ∧ ch.IsMLDecoderFrom ρ S g ∧ ch.decodingErrorProbFrom ρ S g ≤ q}

end FiniteStateChannel

namespace BlockCode

variable {S E Q A X Y : Type*} [Fintype S] [Fintype E] [Fintype Q] [Fintype A] [Fintype X]
  [Fintype Y] [DecidableEq S] [DecidableEq A] {k n : ℕ}

/-- The joint law of the message (`b` blocks of `k` letters) and of the received signal (`b` blocks
of `n` symbols), when the finite-state source `F` starts with the law `μ` of its state, each block
is sent by `c` and the channel starts in the state `α`. -/
noncomputable def messageLaw (c : BlockCode A X Y k n) (ch : FiniteStateChannel Q X Y)
    (F : FiniteStateSource S E A) (μ : S → ℝ) (α : Q) (b : ℕ) :
    (Fin b → Fin k → A) × (Fin b → Fin n → Y) → ℝ :=
  fun wy ↦ F.letterLaw μ (flattenBlocks wy.1) *
    ch.blockProb α (flattenBlocks fun j ↦ c.enc (wy.1 j)) (flattenBlocks wy.2)

/-- The frequency of errors of the code over `b` blocks: the expected fraction of the `b k` letters
of the message that are decoded wrongly. -/
noncomputable def errorFreq (c : BlockCode A X Y k n) (ch : FiniteStateChannel Q X Y)
    (F : FiniteStateSource S E A) (μ : S → ℝ) (α : Q) (b : ℕ) : ℝ :=
  ∑ wy, c.messageLaw ch F μ α b wy *
    ((#{p : Fin b × Fin k | c.dec (wy.2 p.1) p.2 ≠ wy.1 p.1 p.2} : ℕ) : ℝ) / (b * k)

/-- The equivocation of the code over `b` blocks: the conditional entropy of the message when the
received signal is known, per letter. -/
noncomputable def equivocation (c : BlockCode A X Y k n) (ch : FiniteStateChannel Q X Y)
    (F : FiniteStateSource S E A) (μ : S → ℝ) (α : Q) (b : ℕ) : ℝ :=
  condEntropy (swapDist (c.messageLaw ch F μ α b)) / (b * k)

/-- The frequency of errors of the code over `b` blocks, the initial state of the channel having
the law `ρ`. -/
noncomputable def errorFreqFrom (c : BlockCode A X Y k n) (ch : FiniteStateChannel Q X Y)
    (F : FiniteStateSource S E A) (μ : S → ℝ) (ρ : Q → ℝ) (b : ℕ) : ℝ :=
  ∑ α, ρ α * c.errorFreq ch F μ α b

/-- The equivocation of the code over `b` blocks, per letter, the initial state of the channel
having the law `ρ`. -/
noncomputable def equivocationFrom (c : BlockCode A X Y k n) (ch : FiniteStateChannel Q X Y)
    (F : FiniteStateSource S E A) (μ : S → ℝ) (ρ : Q → ℝ) (b : ℕ) : ℝ :=
  condEntropy (swapDist fun wy ↦ ∑ α, ρ α * c.messageLaw ch F μ α b wy) / (b * k)

variable [DecidableEq Q] [DecidableEq X] (ch : FiniteStateChannel Q X Y)
  (F : FiniteStateSource S E A)

/-- **The fundamental theorem, `r H ≤ C`.** Let the capacity `C` of the channel from the law `ρ` of
its initial state be approached by sources whose joint process with the channel is ergodic. For an
ergodic finite-state source of entropy `H` per letter, with stationary law `μ`, producing `r > 0`
letters per symbol of the channel, if `r H ≤ C` then for every `ε > 0` and every long enough
duration `n` there is a block code from `k` letters to `n` symbols, `r n ≤ k < r n + 1`, whose
frequency of errors and equivocation per unit of time are below `ε`. -/
theorem eventually_exists_errorFreqFrom_lt {ρ : Q → ℝ} (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1)
    {C : ℝ} (hC : ch.IsCapacityFromAll ρ C) (hgood : ch.HasNearCapacitySources ρ C)
    (hF : F.stateMatrix.IsIrreducible ∧ F.stateMatrix.IsCircuitGcd 1) {μ : S → ℝ}
    (hμ : MarkovChain.IsStationary F.stateMatrix μ) {H : ℝ}
    (hH : Tendsto (F.blockEntropy μ) atTop (𝓝 H)) {r : ℝ} (hr : 0 < r) (hrH : r * H ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, r * n ≤ k ∧ (k : ℝ) < r * n + 1 ∧ ∃ c : BlockCode A X Y k n,
      c.errorFreqFrom ch F μ ρ 1 < ε ∧ r * c.equivocationFrom ch F μ ρ 1 < ε := by
  sorry

/-- **The fundamental theorem, `r H > C`.** Under the hypotheses of
`eventually_exists_errorFreqFrom_lt`, if `r H > C`, then for every `ε > 0` and every long enough
duration `n` there is a block code from `k` letters to `n` symbols, `r n ≤ k < r n + 1`, whose
equivocation per unit of time is below `r H - C + ε`. -/
theorem eventually_exists_equivocationFrom_lt {ρ : Q → ℝ} (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1)
    {C : ℝ} (hC : ch.IsCapacityFromAll ρ C) (hgood : ch.HasNearCapacitySources ρ C)
    (hF : F.stateMatrix.IsIrreducible ∧ F.stateMatrix.IsCircuitGcd 1) {μ : S → ℝ}
    (hμ : MarkovChain.IsStationary F.stateMatrix μ) {H : ℝ}
    (hH : Tendsto (F.blockEntropy μ) atTop (𝓝 H)) {r : ℝ} (hr : 0 < r) (hrH : C < r * H)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, r * n ≤ k ∧ (k : ℝ) < r * n + 1 ∧ ∃ c : BlockCode A X Y k n,
      r * c.equivocationFrom ch F μ ρ 1 < r * H - C + ε := by
  sorry

/-- **The converse.** For every channel of capacity `C` from the law `ρ` of its initial state, every
source of entropy `H` per letter with stationary law `μ`, producing `r > 0` letters per symbol, and
every block code from `k` letters to `n ≥ 1` symbols with `r n ≤ k`, the equivocation per unit of
time of the code over `b` blocks is, in the limit of long messages, at least `r H - C`. -/
theorem le_liminf_equivocationFrom {ρ : Q → ℝ} (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) {C : ℝ}
    (hC : ch.IsCapacityFromAll ρ C) {μ : S → ℝ} (hμ : MarkovChain.IsStationary F.stateMatrix μ)
    {H : ℝ} (hH : Tendsto (F.blockEntropy μ) atTop (𝓝 H)) {r : ℝ} (hr : 0 < r) {k n : ℕ}
    (c : BlockCode A X Y k n) (hn : 0 < n) (hkn : r * n ≤ k) :
    r * H - C ≤ r * liminf (fun b : ℕ ↦ c.equivocationFrom ch F μ ρ b) atTop := by
  sorry

/-- **The fundamental theorem for an indecomposable channel, `r H ≤ C`.** For an indecomposable
channel of capacity `C` over the stationary unifilar sources, and an ergodic finite-state source of
entropy `H` per letter producing `r > 0` letters per symbol, if `r H ≤ C` then for every `ε > 0`
there is a block code from `k` letters to `n ≥ 1` symbols, `r n ≤ k < r n + 1`, whose frequency of
errors and equivocation per unit of time are below `ε`, whatever the initial state of the channel
and the number of blocks. -/
theorem exists_errorFreq_lt (hch : ch.IsIndecomposable) {ρ : Q → ℝ}
    (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) {C : ℝ} (hC : ch.IsCapacityFrom ρ C)
    (hF : F.stateMatrix.IsIrreducible ∧ F.stateMatrix.IsCircuitGcd 1) {μ : S → ℝ}
    (hμ : MarkovChain.IsStationary F.stateMatrix μ) {H : ℝ}
    (hH : Tendsto (F.blockEntropy μ) atTop (𝓝 H)) {r : ℝ} (hr : 0 < r) (hrH : r * H ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k n : ℕ, 0 < n ∧ r * n ≤ k ∧ (k : ℝ) < r * n + 1 ∧ ∃ c : BlockCode A X Y k n,
      ∀ (α : Q) (b : ℕ), c.errorFreq ch F μ α b < ε ∧ r * c.equivocation ch F μ α b < ε := by
  sorry

/-- **The fundamental theorem for an indecomposable channel, `r H > C`.** Under the hypotheses of
`exists_errorFreq_lt`, if `r H > C`, then for every `ε > 0` there is a block code from `k` letters
to `n ≥ 1` symbols, `r n ≤ k < r n + 1`, whose equivocation per unit of time is below
`r H - C + ε`, whatever the initial state of the channel and the number of blocks. -/
theorem exists_equivocation_lt (hch : ch.IsIndecomposable) {ρ : Q → ℝ}
    (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) {C : ℝ} (hC : ch.IsCapacityFrom ρ C)
    (hF : F.stateMatrix.IsIrreducible ∧ F.stateMatrix.IsCircuitGcd 1) {μ : S → ℝ}
    (hμ : MarkovChain.IsStationary F.stateMatrix μ) {H : ℝ}
    (hH : Tendsto (F.blockEntropy μ) atTop (𝓝 H)) {r : ℝ} (hr : 0 < r) (hrH : C < r * H)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k n : ℕ, 0 < n ∧ r * n ≤ k ∧ (k : ℝ) < r * n + 1 ∧ ∃ c : BlockCode A X Y k n,
      ∀ (α : Q) (b : ℕ), r * c.equivocation ch F μ α b < r * H - C + ε := by
  sorry

/-- **The converse for an indecomposable channel.** For an indecomposable channel of capacity `C`
over the stationary unifilar sources, every block code from `k` letters to `n ≥ 1` symbols with
`r n ≤ k` has, from every initial state of the channel, an equivocation per unit of time at least
`r H - C` in the limit of long messages. -/
theorem le_liminf_equivocation (hch : ch.IsIndecomposable) {ρ : Q → ℝ}
    (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) {C : ℝ} (hC : ch.IsCapacityFrom ρ C) {μ : S → ℝ}
    (hμ : MarkovChain.IsStationary F.stateMatrix μ) {H : ℝ}
    (hH : Tendsto (F.blockEntropy μ) atTop (𝓝 H)) {r : ℝ} (hr : 0 < r) {k n : ℕ}
    (c : BlockCode A X Y k n) (hn : 0 < n) (hkn : r * n ≤ k) (α : Q) :
    r * H - C ≤ r * liminf (fun b : ℕ ↦ c.equivocation ch F μ α b) atTop := by
  sorry

/-- **The converse for a memoryless channel.** For a memoryless channel of capacity `C` and a source
of entropy `H` per letter with stationary law `μ`, producing `r > 0` letters per symbol, every block
code from `k` letters to `n ≥ 1` symbols with `r n ≤ k` has an equivocation per unit of time at
least `r H - C`, over any number `b ≥ 1` of blocks: `b n` uses of the channel carry at most
`b n C`. -/
theorem le_equivocation_of_memoryless (ch : MemorylessChannel X Y) {C : ℝ}
    (hC : ch.toFiniteStateChannel.IsCapacityFrom (fun _ ↦ 1) C) {μ : S → ℝ}
    (hμ : MarkovChain.IsStationary F.stateMatrix μ) {H : ℝ}
    (hH : Tendsto (F.blockEntropy μ) atTop (𝓝 H)) {r : ℝ} (hr : 0 < r) {k n : ℕ}
    (c : BlockCode A X Y k n) (hkn : r * n ≤ k) (hn : 0 < n) {b : ℕ} (hb : 0 < b) :
    r * H - C ≤ r * c.equivocation ch.toFiniteStateChannel F μ () b := by
  sorry

end BlockCode

namespace FiniteStateChannel

variable {S E Q X Y : Type*} [Fintype S] [Fintype E] [Fintype Q] [Fintype X] [Fintype Y]
  [DecidableEq S] [DecidableEq Q] [DecidableEq X]

/-- **Almost all codes are good.** Let the finite-state source `F`, with the law `μ` of its initial
state, feed the channel, whose initial state has the law `ρ`, with a joint process that is ergodic
(one reachable closed class) and a rate of transmission that tends to `I₀`. For `R < I₀` and
`δ > 0`, the probability that a code of `⌈e^{n R}⌉` codewords of length `n`, chosen independently
with the law of the first `n` letters of `F`, has a probability of error above `δ` tends to zero. -/
theorem tendsto_sum_codebookErrorProbFrom (ch : FiniteStateChannel Q X Y) {ρ : Q → ℝ}
    (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) (F : FiniteStateSource S E X) {μ : S → ℝ}
    (hμ : (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1)
    (herg : MarkovChain.HasOneReachableClass (ch.jointMatrixFS F) (indepLaw μ ρ)) {I₀ : ℝ}
    (hI₀ : Tendsto (fun N : ℕ ↦ mutualInfo (ch.jointLawFS F μ ρ N) / N) atTop (𝓝 I₀)) {R : ℝ}
    (hR : R < I₀) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ ∑ c : Fin ⌈Real.exp (n * R)⌉₊ → Fin n → X
      with δ < ch.codebookErrorProbFrom ρ c, ∏ m, F.letterLaw μ (c m)) atTop (𝓝 0) := by
  sorry

/-- **The number of reliably distinguishable signals, the direct half.** Let the capacity `C` of the
channel from the law `ρ` of its initial state be approached by sources whose joint process with the
channel is ergodic. For `0 < q < 1`, `liminf log N(n, q) / n ≥ C`. -/
theorem le_liminf_log_maxReliableSignalsFrom (ch : FiniteStateChannel Q X Y) {ρ : Q → ℝ}
    (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) {C : ℝ} (hC : ch.IsCapacityFromAll ρ C)
    (hgood : ch.HasNearCapacitySources ρ C) {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    C ≤ liminf (fun n : ℕ ↦ Real.log (ch.maxReliableSignalsFrom ρ n q) / n) atTop := by
  sorry

/-- The frequency of the errors that remain after correction: the source `src` feeds the channel
`ch` from the law `ν` of the pair of states; an observer who sees the first `n` inputs `x` and
outputs `y` sends the correction message `f (x, y)` among `K`; the correcting device outputs
`g y (f (x, y))`. The frequency is the expected fraction of the `n` symbols where this differs from
`x`. -/
noncomputable def correctionErrorFreq (ch : FiniteStateChannel Q X Y) (src : UnifilarSource S X)
    (ν : S × Q → ℝ) {n K : ℕ} (f : (Fin n → X) × (Fin n → Y) → Fin K)
    (g : (Fin n → Y) → Fin K → Fin n → X) : ℝ :=
  ∑ xy, ch.jointLaw src ν n xy * ((#{k | g xy.2 (f xy) k ≠ xy.1 k} : ℕ) : ℝ) / n

variable (ch : FiniteStateChannel Q X Y) (src : UnifilarSource S X)

/-- **Correction of the errors, `C' ≥ H_y(x)`.** Let the source have a stationary law `π`, the
channel the initial law `ρ`, and the chain of pairs (state of the source, state of the channel),
started with the law `π ⊗ ρ`, one reachable closed class. Let the correction channel have the
`N(n)` signals of duration `n`, with `log N(n) / n → C'`. If `0 < C'` and `C' ≥ H_y(x)`, for every
`ε > 0` and every long enough duration `n` there is a correction scheme with the signals of duration
`n` leaving a frequency of errors below `ε` on the first `n` symbols. -/
theorem exists_correctionErrorFreq_lt {π : S → ℝ}
    (hπ : MarkovChain.IsStationary src.stateMatrix π) {ρ : Q → ℝ}
    (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1)
    (herg : MarkovChain.HasOneReachableClass (ch.jointMatrix src) (indepLaw π ρ)) {C' : ℝ}
    (N : ℕ → ℕ) (hN : Tendsto (fun n : ℕ ↦ Real.log (N n) / n) atTop (𝓝 C'))
    (hC' : ch.equivocationRate src (indepLaw π ρ) ≤ C') (hC'pos : 0 < C') {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ (f : (Fin n → X) × (Fin n → Y) → Fin (N n))
      (g : (Fin n → Y) → Fin (N n) → Fin n → X),
      ch.correctionErrorFreq src (indepLaw π ρ) f g < ε := by
  sorry

/-- **Correction of the errors, `C' < H_y(x)`.** For every channel, a source with a stationary law
`π`, the channel with the initial law `ρ`, and a correction channel with `N(n)` signals of duration
`n`, `log N(n) / n → C'`: if `C' < H_y(x)`, there is `ε₀ > 0` such that, for all large `n`, every
correction scheme with the signals of duration `n` leaves a frequency of errors at least `ε₀`. -/
theorem le_correctionErrorFreq {π : S → ℝ} (hπ : MarkovChain.IsStationary src.stateMatrix π)
    {ρ : Q → ℝ} (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) {C' : ℝ} (N : ℕ → ℕ)
    (hN : Tendsto (fun n : ℕ ↦ Real.log (N n) / n) atTop (𝓝 C'))
    (hC' : C' < ch.equivocationRate src (indepLaw π ρ)) :
    ∃ ε₀ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (f : (Fin n → X) × (Fin n → Y) → Fin (N n))
      (g : (Fin n → Y) → Fin (N n) → Fin n → X),
        ε₀ ≤ ch.correctionErrorFreq src (indepLaw π ρ) f g := by
  sorry

end FiniteStateChannel

end InformationTheory
