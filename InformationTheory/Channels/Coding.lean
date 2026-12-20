module

public import InformationTheory.Channels.SourceChannel
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Coding for a noisy channel

A source of letters `A` is sent over a finite-state channel with inputs `X` and outputs `Y`, one
letter of the source per symbol of the channel, so that the entropy `H` of the source per letter is
its entropy per unit of time. A block code of length `n` sends each block of `n` letters as a block
of `n` inputs (`enc`) and decodes each block of `n` outputs into a block of `n` letters (`dec`); its
delay is `n`. The message is sent as `k` successive blocks, the source starting with the law `μ` of
its state and the channel in the state `α`. The frequency of errors is the expected fraction of the
`k n` letters decoded wrongly; the equivocation is the conditional entropy of the `k n` letters of
the message when the received signal is known, per letter.

For an indecomposable channel of capacity `C` and an ergodic source of entropy `H`: if `H ≤ C`,
block codes reach frequencies of errors and equivocations as small as desired, whatever the initial
state of the channel and the number of blocks; if `H > C`, they reach equivocations below
`H - C + ε`; and for long messages no block code has an equivocation below `H - C - ε`. These are
Shannon's fundamental theorem for a discrete channel with noise (1948), proved for indecomposable
finite-state channels by Blackwell, Breiman and Thomasian (1958); see Gallager, *Information Theory
and Reliable Communication* (1968), Section 4.6 (the upper and lower capacities of an
indecomposable channel agree, Theorem 4.6.4) and Section 5.9 (codes whose error probabilities are
small uniformly in the initial state). Below capacity a fraction of the letters may be dropped,
which is how the frequency of errors stays small when `H = C`.

A correction scheme serves an observer who sees both the inputs `x` and the outputs `y` of the
first `n` symbols of a source feeding a channel, and sends one of `K` correction messages `f(x, y)`
to a device that sees `y` and outputs `g(y, f(x, y))` as the corrected input. When the pair (state
of the source, state of the channel) has a unique stationary law, correction messages numbering
`e^{n C'}` suffice to make the frequency of remaining errors as small as desired if
`C' ≥ H_y(x)`, and do not if `C' < H_y(x)` (Shannon 1948).

## Main definitions

* `InformationTheory.BlockCode A X Y n`
* `InformationTheory.flattenBlocks`: `k` blocks of `n` symbols as one sequence of `k n` symbols.
* `BlockCode.messageLaw`, `BlockCode.errorFreq`, `BlockCode.equivocation`
* `FiniteStateChannel.correctionErrorFreq`

## Main results

* `BlockCode.exists_errorFreq_lt`, `BlockCode.exists_equivocation_lt`,
  `BlockCode.le_equivocation`: the fundamental theorem for indecomposable channels.
* `FiniteStateChannel.exists_correctionErrorFreq_lt`,
  `FiniteStateChannel.le_correctionErrorFreq`: correction of the errors.
-/

@[expose] public section

open Filter Topology Finset

namespace InformationTheory

/-- A block code of length `n`: a block of `n` letters of the source is sent as the block `enc` of
`n` inputs of the channel, and a block of `n` outputs is decoded as the block `dec` of `n`
letters. -/
structure BlockCode (A X Y : Type*) (n : ℕ) where
  /-- The encoder. -/
  enc : (Fin n → A) → Fin n → X
  /-- The decoder. -/
  dec : (Fin n → Y) → Fin n → A

/-- `k` blocks of `n` symbols as one sequence of `k n` symbols, block after block. -/
def flattenBlocks {α : Type*} {k n : ℕ} (w : Fin k → Fin n → α) : Fin (k * n) → α :=
  fun i ↦ w (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

namespace BlockCode

variable {S Q A X Y : Type*} [Fintype S] [Fintype Q] [Fintype A] [Fintype X] [Fintype Y]
  {n : ℕ}

/-- The joint law of the message (`k` blocks of `n` letters) and of the received signal, when the
source `src` starts with the law `μ` of its state, each block is sent by `c` and the channel starts
in the state `α`. -/
noncomputable def messageLaw (c : BlockCode A X Y n) (ch : FiniteStateChannel Q X Y)
    (src : UnifilarSource S A) (μ : S → ℝ) (α : Q) (k : ℕ) :
    (Fin k → Fin n → A) × (Fin k → Fin n → Y) → ℝ :=
  fun wy ↦ src.wordProb μ (flattenBlocks wy.1) *
    ch.blockProb α (flattenBlocks fun b ↦ c.enc (wy.1 b)) (flattenBlocks wy.2)

/-- The frequency of errors of the code over `k` blocks: the expected fraction of the `k n` letters
of the message that are decoded wrongly. -/
noncomputable def errorFreq [DecidableEq A] (c : BlockCode A X Y n)
    (ch : FiniteStateChannel Q X Y) (src : UnifilarSource S A) (μ : S → ℝ) (α : Q) (k : ℕ) : ℝ :=
  ∑ wy, c.messageLaw ch src μ α k wy *
    ((#{p : Fin k × Fin n | c.dec (wy.2 p.1) p.2 ≠ wy.1 p.1 p.2} : ℕ) : ℝ) / (k * n)

/-- The equivocation of the code over `k` blocks: the conditional entropy of the message when the
received signal is known, per letter. -/
noncomputable def equivocation (c : BlockCode A X Y n) (ch : FiniteStateChannel Q X Y)
    (src : UnifilarSource S A) (μ : S → ℝ) (α : Q) (k : ℕ) : ℝ :=
  condEntropy (swapDist (c.messageLaw ch src μ α k)) / (k * n)

variable [DecidableEq S] [DecidableEq Q] (ch : FiniteStateChannel Q X Y)
  (src : UnifilarSource S A)

/-- **The fundamental theorem, `H ≤ C`.** For an indecomposable channel of capacity `C` and an
ergodic source of entropy `H ≤ C` per letter, with stationary law `π`, for every `ε > 0` there is a
block code, of length at least one, whose frequency of errors and equivocation are below `ε`,
whatever the initial state of the channel and the number of blocks. -/
theorem exists_errorFreq_lt [DecidableEq A] (hch : ch.IsIndecomposable) {ρ : Q → ℝ}
    (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) {C : ℝ} (hC : ch.IsCapacityFrom ρ C)
    (hsrc : src.IsErgodic) {π : S → ℝ} (hπ : MarkovChain.IsStationary src.stateMatrix π)
    (hH : src.entropy π ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (_ : 0 < m) (c : BlockCode A X Y m), ∀ (α : Q) (k : ℕ),
      c.errorFreq ch src π α k < ε ∧ c.equivocation ch src π α k < ε := by
  sorry

/-- **The fundamental theorem, `H > C`.** For an indecomposable channel of capacity `C` and an
ergodic source of entropy `H > C` per letter, for every `ε > 0` there is a block code, of length at
least one, whose equivocation is below `H - C + ε`, whatever the initial state of the channel and
the number of blocks. -/
theorem exists_equivocation_lt (hch : ch.IsIndecomposable) {ρ : Q → ℝ}
    (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) {C : ℝ} (hC : ch.IsCapacityFrom ρ C)
    (hsrc : src.IsErgodic) {π : S → ℝ} (hπ : MarkovChain.IsStationary src.stateMatrix π)
    (hH : C < src.entropy π) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (_ : 0 < m) (c : BlockCode A X Y m), ∀ (α : Q) (k : ℕ),
      c.equivocation ch src π α k < src.entropy π - C + ε := by
  sorry

/-- **The converse.** For an indecomposable channel of capacity `C` and a source of entropy `H` per
letter with stationary law `π`, for every `ε > 0`, every block code has an equivocation at least
`H - C - ε` on every message of at least `L₀` letters, whatever the initial state of the
channel. -/
theorem le_equivocation (hch : ch.IsIndecomposable) {ρ : Q → ℝ}
    (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) {C : ℝ} (hC : ch.IsCapacityFrom ρ C) {π : S → ℝ}
    (hπ : MarkovChain.IsStationary src.stateMatrix π) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ (m : ℕ) (c : BlockCode A X Y m) (α : Q) (k : ℕ), L₀ ≤ k * m →
      src.entropy π - C - ε ≤ c.equivocation ch src π α k := by
  sorry

end BlockCode

namespace FiniteStateChannel

variable {S Q X Y : Type*} [Fintype S] [Fintype Q] [Fintype X] [Fintype Y] [DecidableEq X]

/-- The frequency of the errors that remain after correction: the source `src` feeds the channel
`ch` from the law `ν` of the pair of states; an observer who sees the first `n` inputs `x` and
outputs `y` sends the correction message `f (x, y)` among `K`; the correcting device outputs
`g y (f (x, y))`. The frequency is the expected fraction of the `n` symbols where this differs from
`x`. -/
noncomputable def correctionErrorFreq (ch : FiniteStateChannel Q X Y) (src : UnifilarSource S X)
    (ν : S × Q → ℝ) {n K : ℕ} (f : (Fin n → X) × (Fin n → Y) → Fin K)
    (g : (Fin n → Y) → Fin K → Fin n → X) : ℝ :=
  ∑ xy, ch.jointLaw src ν n xy * ((#{k | g xy.2 (f xy) k ≠ xy.1 k} : ℕ) : ℝ) / n

variable [DecidableEq S] [DecidableEq Q] (ch : FiniteStateChannel Q X Y)
  (src : UnifilarSource S X)

/-- **Correction of the errors, `C' ≥ H_y(x)`.** Let the pair (state of the source, state of the
channel) have a unique stationary law, the source a stationary law `π`, and the channel the initial
law `ρ`. If `C' ≥ H_y(x)`, for every `ε > 0` there are a block length `n ≥ 1` and a correction
scheme with at most `e^{n C'}` messages for the first `n` symbols leaving a frequency of errors
below `ε`. -/
theorem exists_correctionErrorFreq_lt
    (hjoint : ∃! ν, MarkovChain.IsStationary (ch.jointMatrix src) ν) {π : S → ℝ}
    (hπ : MarkovChain.IsStationary src.stateMatrix π) {ρ : Q → ℝ}
    (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) {C' : ℝ}
    (hC' : ch.equivocationRate src (indepLaw π ρ) ≤ C') {ε : ℝ} (hε : 0 < ε) :
    ∃ (n K : ℕ) (_ : 0 < n) (f : (Fin n → X) × (Fin n → Y) → Fin K)
      (g : (Fin n → Y) → Fin K → Fin n → X),
      (K : ℝ) ≤ Real.exp (n * C') ∧ ch.correctionErrorFreq src (indepLaw π ρ) f g < ε := by
  sorry

/-- **Correction of the errors, `C' < H_y(x)`.** Under the same hypotheses, if `C' < H_y(x)`, there
is `ε₀ > 0` such that, for all large `n`, every correction scheme with at most `e^{n C'}` messages
leaves a frequency of errors at least `ε₀`. -/
theorem le_correctionErrorFreq
    (hjoint : ∃! ν, MarkovChain.IsStationary (ch.jointMatrix src) ν) {π : S → ℝ}
    (hπ : MarkovChain.IsStationary src.stateMatrix π) {ρ : Q → ℝ}
    (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) {C' : ℝ}
    (hC' : C' < ch.equivocationRate src (indepLaw π ρ)) :
    ∃ ε₀ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (K : ℕ) (f : (Fin n → X) × (Fin n → Y) → Fin K)
      (g : (Fin n → Y) → Fin K → Fin n → X), (K : ℝ) ≤ Real.exp (n * C') →
        ε₀ ≤ ch.correctionErrorFreq src (indepLaw π ρ) f g := by
  sorry

end FiniteStateChannel

end InformationTheory
