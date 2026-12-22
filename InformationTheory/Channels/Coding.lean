module

public import InformationTheory.Channels.BlockSource
public import InformationTheory.Channels.CodingBlockCode
public import InformationTheory.Channels.CodingCorrection
public import InformationTheory.Channels.CodingRandomSource
public import InformationTheory.Channels.CodingTransducer
public import InformationTheory.Channels.Fano
public import InformationTheory.Channels.MemoryCodeConverse
public import InformationTheory.Channels.MemoryCodeIndecomposable
public import InformationTheory.Channels.SourceChannel
public import InformationTheory.Channels.Memoryless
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
at most `C`. The converse holds also for the transmitters of finite memory whose outputs have
variable lengths and that have no circuit of states with only empty outputs
(`Transducer.le_liminf_equivocation`). These are Shannon's fundamental theorem for a discrete
channel with noise (1948). For an indecomposable channel the capacity over all sources is that over
the stationary unifilar sources, it is approached by ergodic sources, and the codes can be taken
good from every initial state (Blackwell, Breiman and Thomasian 1958; Gallager, *Information Theory
and Reliable Communication*, 1968, Sections 4.6 and 5.9), and so for every number of blocks.
For a memoryless channel the equivocation per unit of time is at least `r H - C` for every number of
blocks, since `n` uses of the channel carry at most `n C`
(`MemoryCode.le_equivocation_of_memoryless`).

The proof of the direct half follows Shannon (1948, pp. 411-413). A source `S₀` whose rate is close
to `C` is used as input. For long blocks the inputs, the outputs and the pairs fall into groups of
high probability, and each probable output has a fan of about `e^{n H_y(x)}` reasonable causes. The
probable messages are associated at random with equally likely members of a high probability group
of the inputs, and an output is decoded as the message whose input lies in its fan. The probability
that no other message lies in the fan is a product, bounded below by Bernoulli's inequality, so that
the error is small on average over the associations, and for some association. If `r H > C`, only a
part of the letters is sent. Shannon considers the sequences of one long duration `T`, and does not
say in which state the channel starts, nor what happens in the next period. What is added:

* the group leaves out the inputs whose output is outside its fan with a probability that is not
  small, since the total probability of such cases is small, and not their probability for each
  input (`exists_codebook_groupError_le`);
* the codes are used block after block: their memory is the state of `S₀`, and the associations are
  good from each of the finitely many pairs of states in which a block can start
  (`MemoryCode.exists_sendsFraction`); an indecomposable channel needs no memory
  (`MemoryCode.sendsFraction_of_isIndecomposable`);
* a small fraction of the letters is left out when `r H = C`, since the average over the
  associations needs a rate below that of `S₀`;
* a source of zero entropy with cycles of greatest common divisor 1 repeats one letter, and needs
  nothing sent, which covers a channel of capacity zero.

The class of all associations of `⌈e^{n R}⌉` messages with inputs of such a group, for a source of
rate above `R`, has a probability of error that is small on average, so that almost all of them are
good, all counted alike; here the receiver selects the message of largest probability of having
produced the received block (`FiniteStateChannel.codebookErrorProbFrom`). The largest number
`N(n, q)` of input blocks that can be used with equal probabilities and a probability of error at
most `q` therefore satisfies `liminf log N(n, q) / n ≥ C`.

A correction scheme serves an observer who sees both the inputs `x` and the outputs `y` of the
first `n` symbols of a source feeding a channel, and sends one of the `N(n)` signals of a noiseless
correction channel, `log N(n) / n → C'`, to a device that sees `y` and outputs the corrected input.
When the joint process is ergodic, the frequency of the remaining errors can be made as small as
desired if `0 < C'` and `C' ≥ H_y(x)`: the signal is the number of the input in the fan of its
output. For every channel and every source, it cannot if `C' < H_y(x)` (Shannon 1948, pp. 408-409).

## Main definitions

* `FiniteStateChannel.mixBlockProb`, `FiniteStateChannel.codebookErrorProbFrom`,
  `FiniteStateChannel.maxReliableSignalsFrom`
* `FiniteStateChannel.correctionErrorFreq`

## Main results

* `BlockCode.eventually_exists_errorFreqFrom_lt`, `BlockCode.eventually_exists_equivocationFrom_lt`,
  `BlockCode.le_liminf_equivocationFrom`: the fundamental theorem.
* `BlockCode.exists_errorFreq_lt`, `BlockCode.exists_equivocation_lt`,
  `BlockCode.le_liminf_equivocation`: the fundamental theorem for indecomposable channels.
* `BlockCode.le_equivocation_of_memoryless`: the converse for memoryless channels.
* `FiniteStateChannel.exists_group_tendsto_codebookErrorProbFrom`: almost all codes with codewords
  in a group of high probability are good.
* `FiniteStateChannel.le_liminf_log_maxReliableSignalsFrom`: the number of signals that can be used
  with a probability of error at most `q`.
* `FiniteStateChannel.exists_tendsto_condEntropy_swapDist_jointLawFS`,
  `FiniteStateChannel.tendsto_equivocationRate_toFiniteStateSource`: the equivocation per symbol.
* `FiniteStateChannel.exists_correctionErrorFreq_lt`,
  `FiniteStateChannel.le_correctionErrorFreq`: correction of the errors.
-/

@[expose] public section

open Filter Topology Finset

namespace InformationTheory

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

variable [DecidableEq Q] [DecidableEq X] (ch : FiniteStateChannel Q X Y)
  (F : FiniteStateSource S E A)

/-- **The fundamental theorem, `r H ≤ C`.** Let the capacity `C` of the channel from the law `ρ` of
its initial state be approached by sources whose joint process with the channel is ergodic. For an
ergodic finite-state source of entropy `H` per letter, with stationary law `μ`, producing `r > 0`
letters per symbol of the channel, if `r H ≤ C` then for every `ε > 0` and every long enough
duration `n` there is a block code from `k` letters to `n` symbols, `r n ≤ k < r n + 1`, whose
frequency of errors and equivocation per unit of time are below `ε`. It is the first block of the
code with a finite memory of `MemoryCode.eventually_exists_errorFreqFrom_lt`, which has the same
bounds for every number of blocks. -/
theorem eventually_exists_errorFreqFrom_lt {ρ : Q → ℝ} (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1)
    {C : ℝ} (hgood : ch.HasNearCapacitySources ρ C)
    (hF : F.stateMatrix.IsIrreducible ∧ F.stateMatrix.IsCircuitGcd 1) {μ : S → ℝ}
    (hμ : MarkovChain.IsStationary F.stateMatrix μ) {H : ℝ}
    (hH : Tendsto (F.blockEntropy μ) atTop (𝓝 H)) {r : ℝ} (hr : 0 < r) (hrH : r * H ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, r * n ≤ k ∧ (k : ℝ) < r * n + 1 ∧ ∃ c : BlockCode A X Y k n,
      c.errorFreqFrom ch F μ ρ 1 < ε ∧ r * c.equivocationFrom ch F μ ρ 1 < ε := by
  obtain ⟨m, hm⟩ :=
    MemoryCode.eventually_exists_errorFreqFrom_lt ch F hρ hgood hF hμ hH hr hrH hε
  filter_upwards [hm] with n ⟨k, hk, hk', c, hc⟩
  refine ⟨k, hk, hk', c.firstCode, ?_⟩
  rw [c.errorFreqFrom_firstCode, c.equivocationFrom_firstCode]
  exact hc 1

/-- **The fundamental theorem, `r H > C`.** Under the hypotheses of
`eventually_exists_errorFreqFrom_lt`, without the condition on the greatest common divisor of the
circuits of the source, if `r H > C`, then for every `ε > 0` and every long enough duration `n`
there is a block code from `k` letters to `n` symbols, `r n ≤ k < r n + 1`, whose equivocation per
unit of time is below `r H - C + ε`. It is the first block of the code with a finite memory of
`MemoryCode.eventually_exists_equivocationFrom_lt`. -/
theorem eventually_exists_equivocationFrom_lt {ρ : Q → ℝ} (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1)
    {C : ℝ} (hgood : ch.HasNearCapacitySources ρ C) (hF : F.stateMatrix.IsIrreducible)
    {μ : S → ℝ} (hμ : MarkovChain.IsStationary F.stateMatrix μ) {H : ℝ}
    (hH : Tendsto (F.blockEntropy μ) atTop (𝓝 H)) {r : ℝ} (hr : 0 < r) (hrH : C < r * H)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, r * n ≤ k ∧ (k : ℝ) < r * n + 1 ∧ ∃ c : BlockCode A X Y k n,
      r * c.equivocationFrom ch F μ ρ 1 < r * H - C + ε := by
  obtain ⟨m, hm⟩ :=
    MemoryCode.eventually_exists_equivocationFrom_lt ch F hρ hgood hF hμ hH hr hrH hε
  filter_upwards [hm] with n ⟨k, hk, hk', c, hc⟩
  refine ⟨k, hk, hk', c.firstCode, ?_⟩
  rw [c.equivocationFrom_firstCode]
  exact hc 1

omit [DecidableEq Q] in
/-- **The converse.** For every channel of capacity `C` from the law `ρ` of its initial state, every
source of entropy `H` per letter with stationary law `μ`, producing `r > 0` letters per symbol, and
every block code from `k` letters to `n ≥ 1` symbols with `r n ≤ k`, the equivocation per unit of
time of the code over `b` blocks is, in the limit of long messages, at least `r H - C`. This is the
case of one state of the memory in `MemoryCode.le_liminf_equivocationFrom`. -/
theorem le_liminf_equivocationFrom {ρ : Q → ℝ} (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) {C : ℝ}
    (hC : ch.IsCapacityFromAll ρ C) {μ : S → ℝ} (hμ : MarkovChain.IsStationary F.stateMatrix μ)
    {H : ℝ} (hH : Tendsto (F.blockEntropy μ) atTop (𝓝 H)) {r : ℝ} (hr : 0 < r) {k n : ℕ}
    (c : BlockCode A X Y k n) (hn : 0 < n) (hkn : r * n ≤ k) :
    r * H - C ≤ r * liminf (fun b : ℕ ↦ c.equivocationFrom ch F μ ρ b) atTop :=
  MemoryCode.le_liminf_equivocationFrom ch F hρ hC hμ hH hr c.toMemoryCode hn hkn

omit [Fintype X] [DecidableEq X] in
/-- Block codes that send the fraction `θ` of the letters from every initial state of the
channel. -/
private theorem eventually_exists_of_sendsFraction {μ : S → ℝ} {r θ : ℝ}
    (h : MemoryCode.SendsFraction Unit ch F μ r θ {ρ | (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1})
    (hμ : MarkovChain.IsStationary F.stateMatrix μ) {H : ℝ}
    (hH : Tendsto (F.blockEntropy μ) atTop (𝓝 H)) (hr : 0 < r) (hθ₁ : θ ≤ 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, r * n ≤ k ∧ (k : ℝ) < r * n + 1 ∧ ∃ c : BlockCode A X Y k n,
      ∀ (α : Q) (b : ℕ), c.errorFreq ch F μ α b < 1 - θ + ε ∧
        r * c.equivocation ch F μ α b < (1 - θ) * (r * H) + ε := by
  filter_upwards [h.eventually_exists_lt (fun _ hρ ↦ hρ) hμ hH hr hθ₁ hε] with n ⟨c, hc⟩
  refine ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity), c.firstCode, fun α b ↦ ?_⟩
  set δ : Q → ℝ := fun β ↦ if β = α then 1 else 0 with hδdef
  have hδ : (∀ β, 0 ≤ δ β) ∧ ∑ β, δ β = 1 :=
    ⟨fun β ↦ by simp only [hδdef]; split_ifs <;> norm_num, by simp [hδdef]⟩
  have h1 : c.firstCode.errorFreq ch F μ α b = c.errorFreqFrom ch F μ δ b := by
    rw [← c.toMemoryCode_firstCode, errorFreqFrom_toMemoryCode]
    simp [errorFreqFrom, hδdef, MemoryCode.toMemoryCode_firstCode]
  have h2 : c.firstCode.equivocation ch F μ α b = c.equivocationFrom ch F μ δ b := by
    rw [← c.toMemoryCode_firstCode, equivocationFrom_toMemoryCode]
    simp [equivocation, equivocationFrom, hδdef, MemoryCode.toMemoryCode_firstCode]
  rw [h1, h2]
  exact hc δ hδ b

/-- **The fundamental theorem for an indecomposable channel, `r H ≤ C`.** For an indecomposable
channel of capacity `C` over the stationary unifilar sources, and an ergodic finite-state source of
entropy `H` per letter producing `r > 0` letters per symbol, if `r H ≤ C` then for every `ε > 0` and
every long enough duration `n` there is a block code from `k` letters to `n` symbols,
`r n ≤ k < r n + 1`, whose frequency of errors and equivocation per unit of time are below `ε`,
whatever the initial state of the channel and the number of blocks. -/
theorem exists_errorFreq_lt (hch : ch.IsIndecomposable) {ρ : Q → ℝ}
    (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) {C : ℝ} (hC : ch.IsCapacityFrom ρ C)
    (hF : F.stateMatrix.IsIrreducible ∧ F.stateMatrix.IsCircuitGcd 1) {μ : S → ℝ}
    (hμ : MarkovChain.IsStationary F.stateMatrix μ) {H : ℝ}
    (hH : Tendsto (F.blockEntropy μ) atTop (𝓝 H)) {r : ℝ} (hr : 0 < r) (hrH : r * H ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, r * n ≤ k ∧ (k : ℝ) < r * n + 1 ∧ ∃ c : BlockCode A X Y k n,
      ∀ (α : Q) (b : ℕ), c.errorFreq ch F μ α b < ε ∧ r * c.equivocation ch F μ α b < ε := by
  have hgood := hch.hasNearCapacitySources ch hρ ((hch.isCapacityFromAll_iff ch hρ).2 hC)
  have hH0 : 0 ≤ H := F.entropy_nonneg_of_tendsto ⟨hμ.1, hμ.2.1⟩ hH
  obtain ⟨θ, hθ₀, hθ₁, hθ, hθε, hθε'⟩ := MemoryCode.exists_fraction_of_le hr hH0 hrH hε
  have hsend : MemoryCode.SendsFraction Unit ch F μ r θ
      {ρ | (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1} := by
    rcases hθ with ⟨rfl, rfl⟩ | ⟨hθ, hθC⟩
    · obtain ⟨a, ha⟩ := F.exists_letter_of_entropy_eq_zero hF hμ hH
      obtain ⟨m, m', F₀, μ₀, -, hμ₀, -⟩ := hgood 1 one_pos
      obtain ⟨v₀, -, -⟩ := exists_ne_zero_of_sum_ne_zero (hμ₀.2.trans_ne one_ne_zero)
      have := F₀.hmmKernel.nonempty_letters v₀
      exact MemoryCode.sendsFraction_one_of_letter ha
    · exact MemoryCode.sendsFraction_of_isIndecomposable ch F hch hρ hgood hF.1 hμ hH hr hθ hθ₁ hθC
  filter_upwards [eventually_exists_of_sendsFraction ch F hsend hμ hH hr hθ₁ (half_pos hε)]
    with n ⟨k, hk, hk', c, hc⟩
  refine ⟨k, hk, hk', c, fun α b ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hc α b
  exact ⟨by linarith, by linarith⟩

/-- **The fundamental theorem for an indecomposable channel, `r H > C`.** Under the hypotheses of
`exists_errorFreq_lt`, without the condition on the greatest common divisor of the circuits of the
source, if `r H > C`, then for every `ε > 0` and every long enough duration `n` there is a block
code from `k` letters to `n` symbols, `r n ≤ k < r n + 1`, whose equivocation per unit of time is
below `r H - C + ε`, whatever the initial state of the channel and the number of blocks. -/
theorem exists_equivocation_lt (hch : ch.IsIndecomposable) {ρ : Q → ℝ}
    (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) {C : ℝ} (hC : ch.IsCapacityFrom ρ C)
    (hF : F.stateMatrix.IsIrreducible) {μ : S → ℝ}
    (hμ : MarkovChain.IsStationary F.stateMatrix μ) {H : ℝ}
    (hH : Tendsto (F.blockEntropy μ) atTop (𝓝 H)) {r : ℝ} (hr : 0 < r) (hrH : C < r * H)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, r * n ≤ k ∧ (k : ℝ) < r * n + 1 ∧ ∃ c : BlockCode A X Y k n,
      ∀ (α : Q) (b : ℕ), r * c.equivocation ch F μ α b < r * H - C + ε := by
  have hgood := hch.hasNearCapacitySources ch hρ ((hch.isCapacityFromAll_iff ch hρ).2 hC)
  obtain ⟨θ, hθ₀, hθ₁, hθ, hθε⟩ := MemoryCode.exists_fraction_of_lt hrH hε
  have hsend : MemoryCode.SendsFraction Unit ch F μ r θ
      {ρ | (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1} := by
    rcases hθ with rfl | ⟨hθ, hθC⟩
    · obtain ⟨m, m', F₀, μ₀, -, hμ₀, -⟩ := hgood 1 one_pos
      obtain ⟨v₀, -, -⟩ := exists_ne_zero_of_sum_ne_zero (hμ₀.2.trans_ne one_ne_zero)
      obtain ⟨s₁, -, -⟩ := exists_ne_zero_of_sum_ne_zero (hμ.2.1.trans_ne one_ne_zero)
      have := F₀.hmmKernel.nonempty_letters v₀
      have := F.hmmKernel.nonempty_letters s₁
      exact MemoryCode.sendsFraction_zero
    · exact MemoryCode.sendsFraction_of_isIndecomposable ch F hch hρ hgood hF hμ hH hr hθ hθ₁ hθC
  filter_upwards [eventually_exists_of_sendsFraction ch F hsend hμ hH hr hθ₁ (half_pos hε)]
    with n ⟨k, hk, hk', c, hc⟩
  refine ⟨k, hk, hk', c, fun α b ↦ ?_⟩
  have h2 := (hc α b).2
  linarith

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
  set δ : Q → ℝ := fun β ↦ if β = α then 1 else 0 with hδdef
  have hδ : (∀ β, 0 ≤ δ β) ∧ ∑ β, δ β = 1 :=
    ⟨fun β ↦ by simp only [hδdef]; split_ifs <;> norm_num, by simp [hδdef]⟩
  have hCδ := (FiniteStateChannel.IsIndecomposable.isCapacityFrom_iff ch hch hρ hδ).1 hC
  have hCA := (FiniteStateChannel.IsIndecomposable.isCapacityFromAll_iff ch hch hδ).2 hCδ
  have heq : ∀ b, c.equivocation ch F μ α b = c.equivocationFrom ch F μ δ b := fun b ↦ by
    simp [equivocation, equivocationFrom, hδdef]
  simp_rw [heq]
  exact le_liminf_equivocationFrom ch F hδ hCA hμ hH hr c hn hkn

omit [DecidableEq Q] [DecidableEq X] in
/-- **The converse for a memoryless channel.** For a memoryless channel of capacity `C` and a source
of entropy `H` per letter with stationary law `μ`, producing `r > 0` letters per symbol, every block
code from `k` letters to `n ≥ 1` symbols with `r n ≤ k` has an equivocation per unit of time at
least `r H - C`, over any number `b ≥ 1` of blocks. This is the case of one state of the memory in
`MemoryCode.le_equivocation_of_memoryless`. -/
theorem le_equivocation_of_memoryless (ch : MemorylessChannel X Y) {C : ℝ}
    (hC : ch.toFiniteStateChannel.IsCapacityFrom (fun _ ↦ 1) C) {μ : S → ℝ}
    (hμ : MarkovChain.IsStationary F.stateMatrix μ) {H : ℝ}
    (hH : Tendsto (F.blockEntropy μ) atTop (𝓝 H)) {r : ℝ} (hr : 0 < r) {k n : ℕ}
    (c : BlockCode A X Y k n) (hkn : r * n ≤ k) (hn : 0 < n) {b : ℕ} (hb : 0 < b) :
    r * H - C ≤ r * c.equivocation ch.toFiniteStateChannel F μ () b :=
  MemoryCode.le_equivocation_of_memoryless F ch hC hμ hH hr c.toMemoryCode hkn hn hb

end BlockCode

namespace FiniteStateChannel

variable {S E Q X Y : Type*} [Fintype S] [Fintype E] [Fintype Q] [Fintype X] [Fintype Y]
  [DecidableEq S] [DecidableEq Q] [DecidableEq X]

omit [Fintype X] [DecidableEq Q] [DecidableEq X] in
private theorem mixBlockProb_nonneg (ch : FiniteStateChannel Q X Y) {ρ : Q → ℝ}
    (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) {n : ℕ} (x : Fin n → X) (y : Fin n → Y) :
    0 ≤ ch.mixBlockProb ρ x y :=
  sum_nonneg fun α _ ↦ mul_nonneg (hρ.1 α) (ch.blockProb_nonneg _ _ _)

omit [Fintype X] [DecidableEq Q] [DecidableEq X] in
private theorem sum_mixBlockProb (ch : FiniteStateChannel Q X Y) {ρ : Q → ℝ}
    (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) {n : ℕ} (x : Fin n → X) :
    ∑ y, ch.mixBlockProb ρ x y = 1 := by
  simp only [mixBlockProb]
  rw [Finset.sum_comm]
  simp only [← mul_sum, ch.sum_blockProb, mul_one, hρ.2]

omit [Fintype X] [DecidableEq Q] in
private theorem sum_decoded_eq (ch : FiniteStateChannel Q X Y) {ρ : Q → ℝ} {n : ℕ}
    {S : Finset (Fin n → X)} {g : (Fin n → Y) → Fin n → X} (hg : ch.IsMLDecoderFrom ρ S g) :
    ∑ x ∈ S, ∑ y with g y = x, ch.mixBlockProb ρ x y = ∑ y, ch.mixBlockProb ρ (g y) y := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := S) (g := g) fun y _ ↦ (hg y).1]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y hy ↦ ?_
  rw [(mem_filter.1 hy).2]

omit [DecidableEq Q] in
private theorem bddAbove_reliable (ch : FiniteStateChannel Q X Y) (ρ : Q → ℝ) (n : ℕ) (q : ℝ) :
    Fintype.card (Fin n → X) ∈ upperBounds {m | ∃ (S : Finset (Fin n → X))
      (g : (Fin n → Y) → Fin n → X), S.card = m ∧ ch.IsMLDecoderFrom ρ S g ∧
        ch.decodingErrorProbFrom ρ S g ≤ q} := by
  rintro m ⟨S, g, rfl, -⟩
  exact card_le_univ S

omit [DecidableEq Q] in
/-- A code of `M` messages with a probability of error at most `q` gives a set of at least
`(1 - q) M` inputs that can be used with a probability of error at most `q`. The code uses at least
the fraction `1 - q` of its messages with different inputs. -/
private theorem mul_le_maxReliableSignalsFrom (ch : FiniteStateChannel Q X Y) {ρ : Q → ℝ}
    (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) {n M : ℕ} (hM : 0 < M) (c : Fin M → Fin n → X) {q : ℝ}
    (hq₁ : q < 1) (hc : ch.codebookErrorProbFrom ρ c ≤ q) :
    (1 - q) * M ≤ ch.maxReliableSignalsFrom ρ n q := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  set S : Finset (Fin n → X) := univ.image c with hS
  have hSne : S.Nonempty := univ_nonempty.image c
  choose g hgS hgmax using
    fun y : Fin n → Y ↦ S.exists_max_image (fun x ↦ ch.mixBlockProb ρ x y) hSne
  have hg : ch.IsMLDecoderFrom ρ S g := fun y ↦ ⟨hgS y, hgmax y⟩
  set T₀ := ∑ y, ch.mixBlockProb ρ (g y) y with hT
  have hK : (0 : ℝ) < #S := by exact_mod_cast hSne.card_pos
  have hKM : (#S : ℝ) ≤ M := by
    have : #S ≤ M := card_image_le.trans_eq (by simp)
    exact_mod_cast this
  have hsup : ∑ y, ⨆ m, ch.mixBlockProb ρ (c m) y ≤ T₀ :=
    sum_le_sum fun y _ ↦ ciSup_le fun m ↦ hgmax y _ (mem_image_of_mem c (mem_univ m))
  have hTM : (1 - q) * M ≤ T₀ := by
    rw [codebookErrorProbFrom, codeError, sub_le_comm, le_div_iff₀ hM'] at hc
    exact hc.trans hsup
  have hTK : T₀ ≤ #S := by
    rw [hT, ← ch.sum_decoded_eq hg]
    calc _ ≤ ∑ _x ∈ S, (1 : ℝ) := sum_le_sum fun x _ ↦ by
          rw [← ch.sum_mixBlockProb hρ x]
          exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun y _ _ ↦ ch.mixBlockProb_nonneg hρ x y
      _ = _ := by simp
  have herr : ch.decodingErrorProbFrom ρ S g ≤ q := by
    rw [decodingErrorProbFrom, ch.sum_decoded_eq hg, sub_le_comm, le_div_iff₀ hK]
    exact (mul_le_mul_of_nonneg_left hKM (by linarith)).trans hTM
  have hle : #S ≤ ch.maxReliableSignalsFrom ρ n q :=
    le_csSup ⟨_, ch.bddAbove_reliable ρ n q⟩ ⟨S, g, rfl, hg, herr⟩
  calc _ ≤ (#S : ℝ) := hTM.trans hTK
    _ ≤ _ := by exact_mod_cast hle

/-- **Almost all codes are good.** Let the finite-state source `F`, with the law `μ` of its initial
state and the entropy `Hx` per letter, feed the channel, whose initial state has the law `ρ`, with a
joint process that is ergodic (one reachable closed class) and a rate of transmission that tends to
`I₀`. For `0 < δ` and `R + 4 δ ≤ I₀` there is a group `G n` of the inputs of `n` letters of
probability between `e^{-n (Hx + δ)}` and `e^{-n (Hx - δ)}`, whose probability tends to one, such
that for the class of all codes of `⌈e^{n R}⌉` codewords in `G n`, all counted alike, the average of
the probability of error tends to zero, and so does, for every `η > 0`, the fraction of the codes
whose probability of error is above `η` (Shannon 1948, p. 413). -/
theorem exists_group_tendsto_codebookErrorProbFrom (ch : FiniteStateChannel Q X Y) {ρ : Q → ℝ}
    (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) (F : FiniteStateSource S E X) {μ : S → ℝ}
    (hμ : (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1)
    (herg : MarkovChain.HasOneReachableClass (ch.jointMatrixFS F) (indepLaw μ ρ)) {Hx I₀ : ℝ}
    (hHx : Tendsto (F.blockEntropy μ) atTop (𝓝 Hx))
    (hI₀ : Tendsto (fun N : ℕ ↦ mutualInfo (ch.jointLawFS F μ ρ N) / N) atTop (𝓝 I₀)) {R δ : ℝ}
    (hδ : 0 < δ) (hR : R + 4 * δ ≤ I₀) :
    ∃ G : (n : ℕ) → Finset (Fin n → X),
      (∀ n, G n ⊆ typicalSet (fun _ x ↦ F.letterLaw μ x) Hx δ n) ∧
      Tendsto (fun n ↦ ∑ x ∈ G n, F.letterLaw μ x) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ (∑ c ∈ Fintype.piFinset fun _ : Fin ⌈Real.exp (n * R)⌉₊ ↦ G n,
        ch.codebookErrorProbFrom ρ c) /
          #(Fintype.piFinset fun _ : Fin ⌈Real.exp (n * R)⌉₊ ↦ G n)) atTop (𝓝 0) ∧
      ∀ η > 0, Tendsto (fun n : ℕ ↦
        (#{c ∈ Fintype.piFinset fun _ : Fin ⌈Real.exp (n * R)⌉₊ ↦ G n |
          η < ch.codebookErrorProbFrom ρ c} : ℝ) /
            #(Fintype.piFinset fun _ : Fin ⌈Real.exp (n * R)⌉₊ ↦ G n)) atTop (𝓝 0) := by
  obtain ⟨G, hG, hG1, hmean⟩ := ch.exists_group_tendsto_codeError hρ F hμ herg hHx hI₀ hδ hR
  refine ⟨G, hG, hG1, hmean, fun η hη ↦ ?_⟩
  -- the codes far above the average are few
  have h0 := hmean.div_const η
  rw [zero_div] at h0
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) h0
  rw [div_right_comm]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [le_div_iff₀ hη, ← nsmul_eq_mul]
  refine (card_nsmul_le_sum _ (fun c ↦ ch.codebookErrorProbFrom ρ c) η
    fun c hc ↦ (mem_filter.1 hc).2.le).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun c _ _ ↦
    codeError_nonneg (ch.mixBlockProb_nonneg hρ) (ch.sum_mixBlockProb hρ) c

/-- **The number of reliably distinguishable signals, the direct half.** Let the capacity `C` of the
channel from the law `ρ` of its initial state be approached by sources whose joint process with the
channel is ergodic. For `0 < q < 1`, `liminf log N(n, q) / n ≥ C`. Some code of `⌈e^{n R}⌉`
messages, `R < C`, has a probability of error at most `q`, and uses at least the fraction `1 - q` of
its messages with different inputs. -/
theorem le_liminf_log_maxReliableSignalsFrom (ch : FiniteStateChannel Q X Y) {ρ : Q → ℝ}
    (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) {C : ℝ} (hgood : ch.HasNearCapacitySources ρ C)
    {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    C ≤ liminf (fun n : ℕ ↦ Real.log (ch.maxReliableSignalsFrom ρ n q) / n) atTop := by
  have hlogX : ∀ n : ℕ, Real.log (ch.maxReliableSignalsFrom ρ n q) / n ≤
      Real.log (Fintype.card X) := fun n ↦ by
    have hN : (ch.maxReliableSignalsFrom ρ n q : ℝ) ≤ (Fintype.card X : ℝ) ^ n := by
      have h := csSup_le' (ch.bddAbove_reliable ρ n q)
      rw [Fintype.card_fun, Fintype.card_fin] at h
      exact_mod_cast h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using Real.log_natCast_nonneg _
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ hn', mul_comm, ← Real.log_pow]
    rcases (Nat.cast_nonneg (α := ℝ) (ch.maxReliableSignalsFrom ρ n q)).eq_or_lt with h | h
    · rw [← h, Real.log_zero, ← Nat.cast_pow]
      exact Real.log_natCast_nonneg _
    · exact Real.log_le_log h hN
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  -- a source of rate above `R = C - ε / 2`, and the codebooks of rate `R` in its group
  obtain ⟨m, m', F, μ, I₀, hμ, herg, hI₀, hCI⟩ := hgood (ε / 2) (half_pos hε)
  obtain ⟨Hx, hHx⟩ := F.exists_tendsto_blockEntropy_of_isProb hμ
  obtain ⟨G, -, hG1, hmean⟩ := ch.exists_group_tendsto_codeError hρ F hμ herg hHx hI₀
    (R := C - ε / 2) (δ := (I₀ - (C - ε / 2)) / 4) (by linarith) (by linarith)
  have hlogq : Tendsto (fun n : ℕ ↦ Real.log (1 - q) * ((1 : ℝ) / n)) atTop (𝓝 0) := by
    simpa using tendsto_one_div_atTop_nhds_zero_nat.const_mul (Real.log (1 - q))
  have hev : ∀ᶠ n : ℕ in atTop,
      C - ε ≤ Real.log (ch.maxReliableSignalsFrom ρ n q) / n := by
    filter_upwards [hmean.eventually (gt_mem_nhds hq₀), hG1.eventually (lt_mem_nhds one_pos),
      hlogq.eventually (lt_mem_nhds (by linarith : -(ε / 2) < 0)), eventually_gt_atTop 0]
      with n hn hGn hn1 hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    -- some codebook is not worse than the average
    obtain ⟨c, hc⟩ : ∃ c : Fin ⌈Real.exp (n * (C - ε / 2))⌉₊ → Fin n → X,
        ch.codebookErrorProbFrom ρ c ≤ q := by
      have hGne : (G n).Nonempty := by
        by_contra h
        rw [not_nonempty_iff_eq_empty.1 h, sum_empty] at hGn
        exact lt_irrefl _ hGn
      have hne : (Fintype.piFinset fun _ : Fin ⌈Real.exp (n * (C - ε / 2))⌉₊ ↦ G n).Nonempty :=
        Fintype.piFinset_nonempty.2 fun _ ↦ hGne
      rw [div_lt_iff₀ (by exact_mod_cast hne.card_pos)] at hn
      obtain ⟨c, -, hc⟩ := exists_lt_of_sum_lt (g := fun _ ↦ q) (hn.trans_eq (by simp [mul_comm]))
      exact ⟨c, hc.le⟩
    have h1 := ch.mul_le_maxReliableSignalsFrom hρ (Nat.ceil_pos.2 (Real.exp_pos _)) c hq₁ hc
    have h2 : (1 - q) * Real.exp (n * (C - ε / 2)) ≤ ch.maxReliableSignalsFrom ρ n q :=
      (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by linarith)).trans h1
    have h1q : 0 < 1 - q := by linarith
    have h3 := Real.log_le_log (mul_pos h1q (Real.exp_pos _)) h2
    rw [Real.log_mul h1q.ne' (Real.exp_pos _).ne', Real.log_exp] at h3
    rw [le_div_iff₀ hn']
    have h4 : Real.log (1 - q) = Real.log (1 - q) * (1 / n) * n := by field_simp
    rw [h4] at h3
    nlinarith
  have := le_liminf_of_le (isCoboundedUnder_ge_of_le atTop hlogX) hev
  linarith

/-- The frequency of the errors that remain after correction: the source `F`, with the law `μ` of
its initial state, feeds the channel `ch`, whose initial state has the law `ρ`; an observer who sees
the first `n` inputs `x` and outputs `y` sends the correction message `f (x, y)` among `K`; the
correcting device outputs `g y (f (x, y))`. The frequency is the expected fraction of the `n`
symbols where this differs from `x`. -/
noncomputable def correctionErrorFreq (ch : FiniteStateChannel Q X Y) (F : FiniteStateSource S E X)
    (μ : S → ℝ) (ρ : Q → ℝ) {n K : ℕ} (f : (Fin n → X) × (Fin n → Y) → Fin K)
    (g : (Fin n → Y) → Fin K → Fin n → X) : ℝ :=
  ∑ xy, ch.jointLawFS F μ ρ n xy * ((#{k | g xy.2 (f xy) k ≠ xy.1 k} : ℕ) : ℝ) / n

variable (ch : FiniteStateChannel Q X Y) (F : FiniteStateSource S E X)

omit [DecidableEq Q] in
/-- The equivocation per symbol `H_y(x)` of a finite-state source feeding a channel exists from
every law of the initial states. -/
theorem exists_tendsto_condEntropy_swapDist_jointLawFS {μ : S → ℝ}
    (hμ : (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1) {ρ : Q → ℝ} (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) :
    ∃ H : ℝ, Tendsto (fun n : ℕ ↦ condEntropy (swapDist (ch.jointLawFS F μ ρ n)) / n) atTop
      (𝓝 H) := by
  classical
  have hν : (∀ z, 0 ≤ indepLaw μ ρ z) ∧ ∑ z, indepLaw μ ρ z = 1 := by
    refine ⟨fun z ↦ mul_nonneg (hμ.1 _) (hρ.1 _), ?_⟩
    simp [indepLaw, Fintype.sum_prod_type, ← mul_sum, hρ.2, hμ.2]
  set K := ch.feedKernel F.hmmKernel
  obtain ⟨-, -, a, -, ha⟩ := K.exists_tendsto_entropy_law hν
  obtain ⟨-, -, b, -, hb⟩ := (K.map Prod.snd).exists_tendsto_entropy_law hν
  refine ⟨a - b, (ha.sub hb).congr fun n ↦ ?_⟩
  rw [jointLawFS_eq_pairLaw, condEntropy_eq_entropy_sub (p := swapDist (K.pairLaw _ n))
    fun yx ↦ (K.pairLaw_isProb hν n).1 yx.swap, entropy_swapDist, marginalFst_swapDist,
    K.entropy_pairLaw, K.marginalSnd_pairLaw, sub_div]

omit [DecidableEq Q] in
/-- For a unifilar source the equivocation per symbol is `FiniteStateChannel.equivocationRate`. -/
theorem tendsto_equivocationRate_toFiniteStateSource (src : UnifilarSource S X) {μ : S → ℝ}
    (hμ : (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1) {ρ : Q → ℝ} (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) :
    Tendsto (fun n : ℕ ↦ condEntropy (swapDist (ch.jointLawFS src.toFiniteStateSource μ ρ n)) / n)
      atTop (𝓝 (ch.equivocationRate src (indepLaw μ ρ))) := by
  classical
  have hν : (∀ z, 0 ≤ indepLaw μ ρ z) ∧ ∑ z, indepLaw μ ρ z = 1 := by
    refine ⟨fun z ↦ mul_nonneg (hμ.1 _) (hρ.1 _), ?_⟩
    simp [indepLaw, Fintype.sum_prod_type, ← mul_sum, hρ.2, hμ.2]
  simpa only [jointLawFS_toFiniteStateSource] using (ch.tendsto_of_isProb src hν).2.2.2.2.1

/-- **Correction of the errors, `C' ≥ H_y(x)`.** Let the initial states of the source and of the
channel have the laws `μ` and `ρ`, let the chain of pairs (state of the source, state of the
channel), started with the law `μ ⊗ ρ`, have one reachable closed class, and let `H` be the
equivocation `H_y(x)` per symbol, which exists
(`FiniteStateChannel.exists_tendsto_condEntropy_swapDist_jointLawFS`). Let the correction channel
have the `N(n)` signals of duration `n`, with `log N(n) / n → C'`. If `0 < C'` and `H ≤ C'`, for
every `ε > 0` and every long enough duration `n` there is a correction scheme with the signals of
duration `n` leaving a frequency of errors below `ε` on the first `n` symbols. As in Shannon (1948,
p. 408), the signal is the number of the input among the reasonable causes of its output, about
`e^{n H_y(x)}` in number. When `C' = H_y(x)` their number may exceed `N(n)` by a factor `e^{o(n)}`:
the scheme then corrects the first `(1 - θ) n` symbols only, for a small `θ`, and the errors among
the others are part of the errors allowed. -/
theorem exists_correctionErrorFreq_lt {μ : S → ℝ} (hμ : (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1)
    {ρ : Q → ℝ} (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1)
    (herg : MarkovChain.HasOneReachableClass (ch.jointMatrixFS F) (indepLaw μ ρ)) {H C' : ℝ}
    (hH : Tendsto (fun n : ℕ ↦ condEntropy (swapDist (ch.jointLawFS F μ ρ n)) / n) atTop (𝓝 H))
    (N : ℕ → ℕ) (hN : Tendsto (fun n : ℕ ↦ Real.log (N n) / n) atTop (𝓝 C')) (hC' : H ≤ C')
    (hC'pos : 0 < C') {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ (f : (Fin n → X) × (Fin n → Y) → Fin (N n))
      (g : (Fin n → Y) → Fin (N n) → Fin n → X), ch.correctionErrorFreq F μ ρ f g < ε := by
  classical
  have hν : (∀ z, 0 ≤ indepLaw μ ρ z) ∧ ∑ z, indepLaw μ ρ z = 1 := by
    refine ⟨fun z ↦ mul_nonneg (hμ.1 _) (hρ.1 _), ?_⟩
    simp [indepLaw, Fintype.sum_prod_type, ← mul_sum, hρ.2, hμ.2]
  simp only [jointLawFS_eq_pairLaw] at hH
  rw [← ch.feedKernel_hmmKernel_stateMatrix F] at herg
  simpa only [correctionErrorFreq, jointLawFS_eq_pairLaw] using
    (ch.feedKernel F.hmmKernel).eventually_exists_correction hν herg hH N hN hC' hC'pos hε

omit [DecidableEq Q] in
/-- **Correction of the errors, `C' < H_y(x)`.** For every channel and every source, their initial
states having the laws `ρ` and `μ`, with the equivocation `H = H_y(x)` per symbol, and a correction
channel with `N(n)` signals of duration `n`, `log N(n) / n → C'`: if `C' < H`, there is `ε₀ > 0`
such that, for all large `n`, every correction scheme with the signals of duration `n` leaves a
frequency of errors at least `ε₀`. -/
theorem le_correctionErrorFreq {μ : S → ℝ} (hμ : (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1) {ρ : Q → ℝ}
    (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) {H C' : ℝ}
    (hH : Tendsto (fun n : ℕ ↦ condEntropy (swapDist (ch.jointLawFS F μ ρ n)) / n) atTop (𝓝 H))
    (N : ℕ → ℕ) (hN : Tendsto (fun n : ℕ ↦ Real.log (N n) / n) atTop (𝓝 C')) (hC' : C' < H) :
    ∃ ε₀ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (f : (Fin n → X) × (Fin n → Y) → Fin (N n))
      (g : (Fin n → Y) → Fin (N n) → Fin n → X), ε₀ ≤ ch.correctionErrorFreq F μ ρ f g := by
  -- the uncertainty of `x` given `y`, per symbol, tends to `H = H_y(x)`
  set c := (H - C') / 2 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  have hlim : Tendsto (fun n : ℕ ↦ condEntropy (swapDist (ch.jointLawFS F μ ρ n)) / n -
      Real.log (N n) / n) atTop (𝓝 (H - C')) := hH.sub hN
  have hev : ∀ᶠ n : ℕ in atTop, c < condEntropy (swapDist (ch.jointLawFS F μ ρ n)) / n -
      Real.log (N n) / n := hlim.eventually (lt_mem_nhds (by rw [hc]; linarith))
  -- Fano's bound is small for a small frequency of errors
  set φ : ℝ → ℝ := fun p ↦ Real.binEntropy p + p * Real.log (Fintype.card X - 1) with hφ
  have hφc : Continuous φ := by fun_prop
  have hφ0 : φ 0 = 0 := by simp [hφ]
  obtain ⟨ε₀, hε₀, hεφ⟩ : ∃ ε₀ > 0, ∀ p : ℝ, |p| < ε₀ → φ p < c := by
    have := (hφc.tendsto 0).eventually (gt_mem_nhds (show φ 0 < c by rw [hφ0]; exact hc0))
    rw [Metric.eventually_nhds_iff] at this
    obtain ⟨ε, hε, h⟩ := this
    exact ⟨ε, hε, fun p hp ↦ h (by rwa [Real.dist_eq, sub_zero])⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hev.and (eventually_gt_atTop 0))
  refine ⟨ε₀, hε₀, n₀, fun n hn f g ↦ ?_⟩
  obtain ⟨hcn, hn0⟩ := hn₀ n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  set J := ch.jointLawFS F μ ρ n with hJ
  have hJp := ch.jointLawFS_isProb F hμ hρ n
  -- the joint law of the received block `y`, the block `x` and the correction message `z`
  set t : (Fin n → Y) × (Fin n → X) × Fin (N n) → ℝ :=
    fun w ↦ if w.2.2 = f (w.2.1, w.1) then J (w.2.1, w.1) else 0 with ht
  have ht0 : ∀ w, 0 ≤ t w := fun w ↦ by
    simp only [ht]; split_ifs
    · exact hJp.1 _
    · exact le_rfl
  have hts : ∀ y x, ∑ z, t (y, x, z) = J (x, y) := fun y x ↦ by
    simp only [ht]
    rw [sum_ite_eq']
    simp
  have ht1 : ∑ w, t w = 1 := by
    rw [← hJp.2, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ hts y x
  -- Shannon's inequality `H_yz(x) ≥ H_y(x) - H(z)`
  have hsh := condEntropy_sub_entropy_le (p := t) ⟨ht0, ht1⟩
  have hfirst : (fun w : (Fin n → Y) × (Fin n → X) ↦ ∑ z, t (w.1, w.2, z)) = swapDist J :=
    funext fun w ↦ hts w.1 w.2
  rw [hfirst] at hsh
  have hz : entropy (fun z : Fin (N n) ↦ ∑ a, ∑ b, t (a, b, z)) ≤ Real.log (N n) := by
    have hzp : (∀ z, 0 ≤ ∑ a, ∑ b, t (a, b, z)) ∧ ∑ z, ∑ a, ∑ b, t (a, b, z) = 1 := by
      refine ⟨fun z ↦ sum_nonneg fun a _ ↦ sum_nonneg fun b _ ↦ ht0 _, ?_⟩
      rw [← ht1, Finset.sum_comm, Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm, Fintype.sum_prod_type]
    simpa using (entropy_le_log_card hzp).1
  -- Fano's inequality for the corrected block
  set e := ch.correctionErrorFreq F μ ρ f g with he
  set eqv : ((Fin n → Y) × Fin (N n)) × (Fin n → X) ≃ (Fin n → Y) × (Fin n → X) × Fin (N n) :=
    (Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (Equiv.prodComm _ _)) with heqv
  have hsum1 : ∑ w : ((Fin n → Y) × Fin (N n)) × (Fin n → X), t (w.1.1, w.2, w.1.2) = 1 := by
    rw [← ht1]
    exact eqv.sum_comp t
  have hcount : ∑ w : ((Fin n → Y) × Fin (N n)) × (Fin n → X),
      t (w.1.1, w.2, w.1.2) * (#{k | g w.1.1 w.1.2 k ≠ w.2 k} : ℝ) = n * e := by
    rw [show (∑ w : ((Fin n → Y) × Fin (N n)) × (Fin n → X),
        t (w.1.1, w.2, w.1.2) * (#{k | g w.1.1 w.1.2 k ≠ w.2 k} : ℝ)) =
        ∑ w : (Fin n → Y) × (Fin n → X) × Fin (N n),
          t w * (#{k | g w.1 w.2.2 k ≠ w.2.1 k} : ℝ) from
        eqv.sum_comp (fun w ↦ t w * (#{k | g w.1 w.2.2 k ≠ w.2.1 k} : ℝ))]
    rw [he, correctionErrorFreq, mul_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
    conv_rhs => rw [Finset.sum_comm]
    refine sum_congr rfl fun yb _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun xb _ ↦ ?_
    simp only [ht, ite_mul, zero_mul]
    rw [sum_ite_eq']
    simp only [mem_univ, ite_true]
    field_simp
    rw [hJ]
    ring
  have hfano := condEntropy_le_fano (p := fun w : ((Fin n → Y) × Fin (N n)) × (Fin n → X) ↦
      t (w.1.1, w.2, w.1.2)) ⟨fun w ↦ ht0 _, hsum1⟩ (fun w ↦ g w.1 w.2) (e := e) hcount
  have hφe : c ≤ φ e := by
    have h1 : condEntropy (swapDist J) / n - Real.log (N n) / n ≤ φ e := by
      rw [div_sub_div_same, div_le_iff₀ hn']
      have := hsh.trans hfano
      rw [hφ]
      simp only at this ⊢
      linarith
    linarith
  have he0 : 0 ≤ e := sum_nonneg fun xy _ ↦ div_nonneg (mul_nonneg (hJp.1 _)
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  by_contra hlt
  push Not at hlt
  have := hεφ e (by rw [abs_of_nonneg he0]; exact hlt)
  linarith

end FiniteStateChannel

end InformationTheory
