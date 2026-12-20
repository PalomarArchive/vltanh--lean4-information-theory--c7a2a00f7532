module

public import MarkovChains.PerronFrobenius.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Discrete noiseless channels with constraints

A discrete noiseless channel transmits sequences of symbols from a finite alphabet `A`; each symbol
has a positive duration. Its constraints are of finite-state type: the channel has a finite set of
states `Q`, and in each state only some symbols may be sent, each leading to a new state determined
by the old state and the symbol. An allowed signal is a sequence of symbols that can be sent from
some state.

The capacity of the channel is `C = lim log N(T) / T`, where `N(T)` is the number of allowed signals
of duration at most `T`. When the graph of the constraints has a cycle, `C = log W`, where `W` is
the largest real root of `det (∑ W^{-b} - I) = 0`, the matrix having in place `(i, j)` the sum of
`W^{-b}` over the durations `b` of the symbols allowed in the state `i` and leading to the state `j`
(Shannon 1948). The same growth holds for the signals sent from a fixed state from which every state
can be reached.

## Main definitions

* `InformationTheory.ConstrainedChannel Q A`
* `ConstrainedChannel.runFrom q w`: the state reached from `q` after sending `w`, if `w` is allowed
  from `q`.
* `ConstrainedChannel.numSignals T`, `ConstrainedChannel.numSignalsFrom q T`: the number of allowed
  signals (from `q`) of duration at most `T`.
* `ConstrainedChannel.numSignalsExact T`, `ConstrainedChannel.numSignalsExactFrom q T`: the number
  of allowed signals (from `q`) of duration exactly `T`.
* `ConstrainedChannel.numBlocksEndingIn j L`: the number of pairs (starting state, signal) of
  duration exactly `L` that end in the state `j`.
* `ConstrainedChannel.HasCapacity C`: `log N(T) / T` tends to `C`.
* `ConstrainedChannel.HasCycle`, `ConstrainedChannel.IsStronglyConnected`,
  `ConstrainedChannel.durationMatrix`.
* `ConstrainedChannel.unconstrained`: the channel in which every sequence is allowed.

## Main results

* `ConstrainedChannel.isStronglyConnected_iff_isIrreducible`
* `ConstrainedChannel.exists_hasCapacity`: the capacity exists.
* `ConstrainedChannel.exists_isGreatest_det`: when there is a cycle, the determinant equation has a
  largest positive root.
* `ConstrainedChannel.hasCapacity_log`: the capacity is the logarithm of that root.
* `ConstrainedChannel.tendsto_log_numSignalsFrom`: the growth from a fixed state.
* `ConstrainedChannel.numBlocksEndingIn_eq_sum`: the difference equations of the counts.
-/

@[expose] public section

open Filter Topology Finset

namespace InformationTheory

/-- A discrete noiseless channel with finite-state constraints: each symbol `a` has the duration
`dur a > 0`; in the state `q`, the symbol `a` may be sent if `next q a ≠ none`, and then the channel
moves to the state `next q a`. -/
structure ConstrainedChannel (Q A : Type*) where
  /-- The duration of a symbol. -/
  dur : A → ℝ
  dur_pos : ∀ a, 0 < dur a
  /-- The state that follows a symbol sent in a state, or `none` if it may not be sent there. -/
  next : Q → A → Option Q

namespace ConstrainedChannel

variable {Q A : Type*}

/-- The state reached from `q` after sending the symbols of `w`, or `none` if `w` may not be sent
from `q`. -/
def runFrom (ch : ConstrainedChannel Q A) : Q → List A → Option Q
  | q, [] => some q
  | q, a :: w => (ch.next q a).bind fun q' ↦ ch.runFrom q' w

/-- The signal `w` may be sent from the state `q`. -/
def IsAllowedFrom (ch : ConstrainedChannel Q A) (q : Q) (w : List A) : Prop :=
  (ch.runFrom q w).isSome

/-- The signal `w` is allowed: it may be sent from some state. -/
def IsAllowed (ch : ConstrainedChannel Q A) (w : List A) : Prop :=
  ∃ q, ch.IsAllowedFrom q w

/-- The duration of a signal: the sum of the durations of its symbols. -/
def duration (ch : ConstrainedChannel Q A) (w : List A) : ℝ :=
  (w.map ch.dur).sum

/-- `N(T)`: the number of allowed signals of duration at most `T`. -/
noncomputable def numSignals (ch : ConstrainedChannel Q A) (T : ℝ) : ℕ :=
  {w : List A | ch.IsAllowed w ∧ ch.duration w ≤ T}.ncard

/-- The number of signals of duration at most `T` that may be sent from the state `q`. -/
noncomputable def numSignalsFrom (ch : ConstrainedChannel Q A) (q : Q) (T : ℝ) : ℕ :=
  {w : List A | ch.IsAllowedFrom q w ∧ ch.duration w ≤ T}.ncard

/-- The number of allowed signals of duration exactly `T`. -/
noncomputable def numSignalsExact (ch : ConstrainedChannel Q A) (T : ℝ) : ℕ :=
  {w : List A | ch.IsAllowed w ∧ ch.duration w = T}.ncard

/-- The number of signals of duration exactly `T` that may be sent from the state `q`. -/
noncomputable def numSignalsExactFrom (ch : ConstrainedChannel Q A) (q : Q) (T : ℝ) : ℕ :=
  {w : List A | ch.IsAllowedFrom q w ∧ ch.duration w = T}.ncard

/-- The number of blocks of symbols of duration exactly `L` ending in the state `j`: the pairs
`(q, w)` of a starting state and a signal sent from it that leads to `j`. -/
noncomputable def numBlocksEndingIn (ch : ConstrainedChannel Q A) (j : Q) (L : ℝ) : ℕ :=
  {qw : Q × List A | ch.runFrom qw.1 qw.2 = some j ∧ ch.duration qw.2 = L}.ncard

/-- The channel has the capacity `C`: `log N(T) / T` tends to `C` as `T → ∞`. -/
def HasCapacity (ch : ConstrainedChannel Q A) (C : ℝ) : Prop :=
  Tendsto (fun T : ℝ ↦ Real.log (ch.numSignals T) / T) atTop (𝓝 C)

/-- The graph of the constraints has a cycle: some nonempty signal leads from a state back to it. -/
def HasCycle (ch : ConstrainedChannel Q A) : Prop :=
  ∃ (q : Q) (w : List A), w ≠ [] ∧ ch.runFrom q w = some q

/-- The graph of the constraints is strongly connected: from every state a nonempty signal leads to
every state. -/
def IsStronglyConnected (ch : ConstrainedChannel Q A) : Prop :=
  ∀ q q' : Q, ∃ w : List A, w ≠ [] ∧ ch.runFrom q w = some q'

/-- The channel in which every sequence of symbols is allowed: one state, every symbol allowed. -/
def unconstrained (dur : A → ℝ) (hdur : ∀ a, 0 < dur a) : ConstrainedChannel Unit A where
  dur := dur
  dur_pos := hdur
  next _ _ := some ()

variable [Fintype Q] [Fintype A] [DecidableEq Q]

/-- The matrix whose entry `(i, j)` is `∑ x^{-b}` over the durations `b` of the symbols allowed in
the state `i` and leading to the state `j`. -/
noncomputable def durationMatrix (ch : ConstrainedChannel Q A) (x : ℝ) : Matrix Q Q ℝ :=
  fun i j ↦ ∑ a with ch.next i a = some j, x ^ (-ch.dur a)

variable (ch : ConstrainedChannel Q A)

/-- The graph of the constraints is strongly connected exactly when `durationMatrix x` is
irreducible, for any `x > 0`. -/
theorem isStronglyConnected_iff_isIrreducible {x : ℝ} (hx : 0 < x) :
    ch.IsStronglyConnected ↔ (ch.durationMatrix x).IsIrreducible := by
  sorry

/-- The capacity of a channel with finite-state constraints exists. -/
theorem exists_hasCapacity : ∃ C, ch.HasCapacity C := by
  sorry

/-- When the graph of the constraints has a cycle, the equation `det (durationMatrix x - I) = 0` has
a largest positive root, and it is at least one. -/
theorem exists_isGreatest_det (hcyc : ch.HasCycle) :
    ∃ W, IsGreatest {x : ℝ | 0 < x ∧ (ch.durationMatrix x - 1).det = 0} W ∧ 1 ≤ W := by
  sorry

/-- The largest positive root `W` of the determinant equation is the value of `x` at which the
spectral radius of `durationMatrix x` is one. -/
theorem perronRoot_durationMatrix (hcyc : ch.HasCycle) {W : ℝ}
    (hW : IsGreatest {x : ℝ | 0 < x ∧ (ch.durationMatrix x - 1).det = 0} W) :
    Matrix.perronRoot (ch.durationMatrix W) = 1 := by
  sorry

/-- **The capacity of a channel with constraints.** When the graph of the constraints has a cycle,
the capacity is `log W`, where `W` is the largest real root of `det (durationMatrix W - I) = 0`. -/
theorem hasCapacity_log (hcyc : ch.HasCycle) {W : ℝ}
    (hW : IsGreatest {x : ℝ | 0 < x ∧ (ch.durationMatrix x - 1).det = 0} W) :
    ch.HasCapacity (Real.log W) := by
  sorry

/-- **The growth from a fixed state.** From a state `q` from which every state can be reached, the
number of signals of duration at most `T` grows at the same rate `log W`. -/
theorem tendsto_log_numSignalsFrom (hcyc : ch.HasCycle) {W : ℝ}
    (hW : IsGreatest {x : ℝ | 0 < x ∧ (ch.durationMatrix x - 1).det = 0} W) {q : Q}
    (hq : ∀ q', ∃ w, ch.runFrom q w = some q') :
    Tendsto (fun T : ℝ ↦ Real.log (ch.numSignalsFrom q T) / T) atTop (𝓝 (Real.log W)) := by
  sorry

/-- **The difference equations of the counts.** For `L > 0`, the number of blocks of duration `L`
ending in the state `j` is the sum, over the states `i` and the symbols `a` allowed in `i` and
leading to `j`, of the number of blocks of duration `L - dur a` ending in `i`. -/
theorem numBlocksEndingIn_eq_sum (j : Q) {L : ℝ} (hL : 0 < L) :
    ch.numBlocksEndingIn j L =
      ∑ i, ∑ a with ch.next i a = some j, ch.numBlocksEndingIn i (L - ch.dur a) := by
  sorry

end ConstrainedChannel

end InformationTheory
