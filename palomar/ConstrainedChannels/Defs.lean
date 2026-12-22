module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# The definitions of the entry `ConstrainedChannels`

Noiseless channels with constraints, the number of their signals, their capacity, and the sources
on them, stated with Mathlib alone. `palomar/ConstrainedChannels/Challenge.lean` holds a copy of
the marked block, kept in sync by `scripts/sync_challenge_defs.py`;
`palomar/ConstrainedChannels/Solution.lean` relates these definitions to those of the library.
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
