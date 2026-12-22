module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Challenge: noiseless channels with constraints

A noiseless channel transmits sequences of symbols, each symbol with a duration of its own, subject
to constraints on the sequences that a machine with finitely many states can check: in the telegraph
code, for example, two spaces may not follow each other. How much information can such a channel
carry per unit of time, and which source uses it best? The sources of the results are

* C. E. Shannon, *A mathematical theory of communication*, Bell System Tech. J. 27 (1948), 379–423:
  the capacity by the determinant equation, and the source of greatest entropy;
* W. Parry, *Intrinsic Markov chains*, Trans. Amer. Math. Soc. 112 (1964), 55–66: the uniqueness of
  that source, for symbols of equal duration and among all stationary processes.

## Conventions

* `Q` is the finite set of states and `A` the finite alphabet. `Channel Q A` holds the durations
  `dur a > 0`, any positive real numbers, and the transitions: `next i a = some j` if the symbol `a`
  may be sent in the state `i` and leads to `j`, and `next i a = none` if it may not be sent.
* A signal is a list of symbols. `ch.signals T` is the set of the signals of duration at most `T`
  that may be sent from at least one state, each signal counted once, whatever the states from which
  it may be sent. `ch.signalsFrom i T` has those that may be sent from the state `i`.
* `ch.HasCapacity C` says that `log N(T) / T → C` for the number `N(T)` of the signals of duration
  at most `T`. Logarithms are natural: the capacity is in nats per unit of time.
* `ch.durationMatrix x` is the matrix `D(x)` with the entries `∑ x ^ (-dur a)`, the sum over the
  symbols `a` that lead from `i` to `j`; a symbol leads from a state to one state only.
* A stationary source on the channel (`ch.IsSource p P`) is a Markov source on its states: in the
  state `i` it chooses the symbol `a` with probability `p i a`, whatever happened before, and `P` is
  a stationary law of the states. `ch.entropyPerTime p P` is its entropy per symbol divided by the
  mean duration of a symbol.

## Statements

* `finite_signals`: the numbers of signals are finite, so that `HasCapacity` counts them.
* `exists_hasCapacity`, `hasCapacity_log_isGreatest`, `hasCapacity_zero`: the capacity exists. If
  the graph of the constraints has a cycle, it is `log W` for the largest positive root `W` of
  `det (D(x) - 1) = 0`, and otherwise it is zero.
* `tendsto_log_ncard_signalsFrom`: the signals sent from a fixed state that leads to all the others
  grow at the same rate.
* `hasCapacity_unconstrained`, `hasCapacity_goldenRatio`: known cases, which test the
  definitions. Without constraints the capacity is `log X`, `∑ a, X ^ (-dur a) = 1`; for the binary
  sequences without two successive ones it is the logarithm of the golden ratio.
* `isGreatest_entropyPerTime`: the capacity is the greatest entropy per unit of time of a stationary
  source on the channel. The graph need not be connected.
* `exists_pos_eigenvectors`, `maximal_source_unique`: for a strongly connected graph, the source
  that attains the capacity, in terms of the eigenvectors of `D(W)`, and its uniqueness for symbols
  of any durations.

The definitions are those of `palomar/ConstrainedChannels/Defs.lean`, copied by
`scripts/sync_challenge_defs.py`; the theorems are proved in
`palomar/ConstrainedChannels/Solution.lean`.
-/

@[expose] public section

open Filter Topology

-- BEGIN SHARED DEFINITIONS: channels

namespace ConstrainedChannels

/-- A noiseless channel with finite-state constraints, with the states `Q` and the symbols `A`: the
symbol `a` lasts `dur a > 0`; in the state `i` it may be sent if `next i a = some j`, and the
channel is then in the state `j`; `next i a = none` says that it may not be sent in the state `i`.
-/
structure Channel (Q A : Type*) where
  /-- The duration of a symbol. -/
  dur : A → ℝ
  dur_pos : ∀ a, 0 < dur a
  /-- The state that follows a symbol sent in a state, or `none` if it may not be sent there. -/
  next : Q → A → Option Q

namespace Channel

variable {Q A : Type*} (ch : Channel Q A)

/-- The state reached from `i` after the symbols of `w`, or `none` if one of them may not be sent
when its turn comes. -/
def run (i : Q) (w : List A) : Option Q := w.foldlM ch.next i

/-- The duration of a signal: the sum of the durations of its symbols. -/
def duration (w : List A) : ℝ := (w.map ch.dur).sum

/-- The signals of duration at most `T` that may be sent from the state `i`. -/
def signalsFrom (i : Q) (T : ℝ) : Set (List A) := {w | (ch.run i w).isSome ∧ ch.duration w ≤ T}

/-- The signals of duration at most `T` that may be sent from some state. -/
def signals (T : ℝ) : Set (List A) := ⋃ i, ch.signalsFrom i T

/-- The channel has the capacity `C`: `log N(T) / T → C` as `T → ∞`, where `N(T)` is the number of
signals of duration at most `T`. -/
def HasCapacity (C : ℝ) : Prop :=
  Tendsto (fun T : ℝ ↦ Real.log (ch.signals T).ncard / T) atTop (𝓝 C)

/-- The graph of the constraints has a cycle: some nonempty signal leads from a state back to it. -/
def HasCycle : Prop := ∃ (i : Q) (w : List A), w ≠ [] ∧ ch.run i w = some i

/-- The graph of the constraints is strongly connected: from every state a nonempty signal leads to
every state. -/
def IsStronglyConnected : Prop := ∀ i j : Q, ∃ w : List A, w ≠ [] ∧ ch.run i w = some j

variable [Fintype Q] [DecidableEq Q] [Fintype A]

/-- The matrix whose entry `(i, j)` is the sum of `x ^ (-dur a)` over the symbols `a` that may be
sent in the state `i` and lead to the state `j`. -/
noncomputable def durationMatrix (x : ℝ) : Matrix Q Q ℝ :=
  fun i j ↦ ∑ a with ch.next i a = some j, x ^ (-ch.dur a)

/-- `p` and `P` describe a stationary source on the channel: in the state `i` the symbol `a` is sent
with probability `p i a`, which is zero when `a` may not be sent there, and `P` is a stationary law
of the Markov chain of the states. -/
structure IsSource (p : Q → A → ℝ) (P : Q → ℝ) : Prop where
  nonneg : ∀ i a, 0 ≤ p i a
  eq_zero : ∀ i a, ch.next i a = none → p i a = 0
  sum_eq_one : ∀ i, ∑ a, p i a = 1
  law_nonneg : ∀ i, 0 ≤ P i
  law_sum_eq_one : ∑ i, P i = 1
  stationary : ∀ j, ∑ i, ∑ a with ch.next i a = some j, P i * p i a = P j

/-- The entropy per unit of time of the source given by `p` and `P`: the mean entropy
`∑ i, P i * H (p i)` of a symbol, given the state in which it is sent, divided by the mean duration
of a symbol. -/
noncomputable def entropyPerTime (p : Q → A → ℝ) (P : Q → ℝ) : ℝ :=
  (∑ i, P i * ∑ a, Real.negMulLog (p i a)) / ∑ i, P i * ∑ a, p i a * ch.dur a

end Channel

end ConstrainedChannels

-- END SHARED DEFINITIONS: channels

namespace ConstrainedChannelsChallenge

open ConstrainedChannels
open scoped Matrix

/-- **The counts are finite.** Only finitely many signals have a duration at most `T`, so that
`(ch.signals T).ncard` is their number (`Set.ncard` of an infinite set would be zero). -/
theorem finite_signals {Q A : Type*} [Finite A] (ch : Channel Q A) (T : ℝ) :
    (ch.signals T).Finite := by
  sorry

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] [Fintype A]

/-- **The capacity exists**, for every channel with finitely many states and symbols, and it is
nonnegative. -/
theorem exists_hasCapacity (ch : Channel Q A) : ∃ C, 0 ≤ C ∧ ch.HasCapacity C := by
  sorry

/-- **The capacity is the logarithm of the largest root of the determinant equation.** When the
graph of the constraints has a cycle, the equation `det (D(x) - 1) = 0`, `D(x)` the matrix of the
sums of `x ^ (-dur a)`, has a largest positive root `W`; it is at least one, and the capacity is
`log W`. -/
theorem hasCapacity_log_isGreatest (ch : Channel Q A) (hcyc : ch.HasCycle) :
    ∃ W : ℝ, 1 ≤ W ∧ IsGreatest {x : ℝ | 0 < x ∧ (ch.durationMatrix x - 1).det = 0} W ∧
      ch.HasCapacity (Real.log W) := by
  sorry

/-- Without a cycle the capacity is zero: the channel has then only finitely many signals. -/
theorem hasCapacity_zero (ch : Channel Q A) (hcyc : ¬ ch.HasCycle) : ch.HasCapacity 0 := by
  sorry

/-- **The growth from a fixed state.** From a state from which every state can be reached, the
number of signals grows at the rate of the capacity. -/
theorem tendsto_log_ncard_signalsFrom (ch : Channel Q A) {C : ℝ} (hC : ch.HasCapacity C) {i : Q}
    (hi : ∀ j, ∃ w, ch.run i w = some j) :
    Tendsto (fun T : ℝ ↦ Real.log (ch.signalsFrom i T).ncard / T) atTop (𝓝 C) := by
  sorry

/-- **A known case: no constraint.** If every symbol may be sent in every state, the capacity is
`log X`, where `X > 0` is the solution of `∑ a, X ^ (-dur a) = 1`. For `n` symbols of duration one
it is `log n`. -/
theorem hasCapacity_unconstrained {Q A : Type*} [Nonempty Q] [Fintype A] (ch : Channel Q A)
    (hch : ∀ i a, ch.next i a ≠ none) {X : ℝ} (hX : 0 < X) (hsum : ∑ a, X ^ (-ch.dur a) = 1) :
    ch.HasCapacity (Real.log X) := by
  sorry

/-- **A known case: no two successive ones.** The binary sequences without two successive ones, the
state being the last symbol, are counted by the Fibonacci numbers: the capacity is the logarithm of
the golden ratio. -/
theorem hasCapacity_goldenRatio (ch : Channel Bool Bool) (hdur : ∀ a, ch.dur a = 1)
    (h0 : ∀ i, ch.next i false = some false) (h1 : ch.next false true = some true)
    (h11 : ch.next true true = none) : ch.HasCapacity (Real.log Real.goldenRatio) := by
  sorry

/-- **The capacity is the greatest entropy per unit of time.** If in every state some symbol may be
sent, no stationary source on the channel has an entropy per unit of time above the capacity, and
some stationary source attains it. -/
theorem isGreatest_entropyPerTime (ch : Channel Q A) [Nonempty Q]
    (hout : ∀ i, ∃ a, ch.next i a ≠ none) {C : ℝ} (hC : ch.HasCapacity C) :
    IsGreatest {h : ℝ | ∃ p P, ch.IsSource p P ∧ ch.entropyPerTime p P = h} C := by
  sorry

/-- For a strongly connected graph of capacity `log W`, the matrix `D(W)` has positive right and
left eigenvectors `B` and `γ` for the eigenvalue one, which can be normalized by
`∑ i, B i * γ i = 1`. -/
theorem exists_pos_eigenvectors (ch : Channel Q A) [Nonempty Q] (hsc : ch.IsStronglyConnected)
    {W : ℝ} (hW : 0 < W) (hC : ch.HasCapacity (Real.log W)) :
    ∃ B γ : Q → ℝ, (∀ i, 0 < B i) ∧ (∀ i, 0 < γ i) ∧ ch.durationMatrix W *ᵥ B = B ∧
      γ ᵥ* ch.durationMatrix W = γ ∧ ∑ i, B i * γ i = 1 := by
  sorry

/-- **The source of greatest entropy per unit of time, and its uniqueness.** Let the graph be
strongly connected, and let `D(W)` have positive right and left eigenvectors `B` and `γ` for the
eigenvalue one, with `∑ i, B i * γ i = 1` (`exists_pos_eigenvectors`). Then the capacity is `log W`.
The source that sends in the state `i` the symbol `a` leading to `j` with probability
`W ^ (-dur a) * B j / B i` has the stationary law `B i * γ i` and attains the capacity, and it is
the only stationary source on the channel that does. -/
theorem maximal_source_unique (ch : Channel Q A) (hsc : ch.IsStronglyConnected)
    {W : ℝ} (hW : 0 < W) {B γ : Q → ℝ} (hB : ∀ i, 0 < B i) (hγ : ∀ i, 0 < γ i)
    (hBW : ch.durationMatrix W *ᵥ B = B) (hγW : γ ᵥ* ch.durationMatrix W = γ)
    (hBγ : ∑ i, B i * γ i = 1) :
    ch.HasCapacity (Real.log W) ∧
      ∃ p : Q → A → ℝ, (∀ i a j, ch.next i a = some j → p i a = W ^ (-ch.dur a) * B j / B i) ∧
        ch.IsSource p (fun i ↦ B i * γ i) ∧
        ch.entropyPerTime p (fun i ↦ B i * γ i) = Real.log W ∧
        ∀ p' P', ch.IsSource p' P' → ch.entropyPerTime p' P' = Real.log W →
          p' = p ∧ P' = fun i ↦ B i * γ i := by
  sorry

end ConstrainedChannelsChallenge
