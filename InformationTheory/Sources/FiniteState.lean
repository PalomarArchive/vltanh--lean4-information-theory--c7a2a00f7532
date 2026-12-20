module

public import InformationTheory.Entropy.Properties
public import MarkovChains.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Finite-state sources with letters on the transitions

A finite-state source is a Markov chain on a finite set of states in which every transition
produces a letter. It is given by its lines: each line goes from a state to a state, carries a
probability and is labelled by a letter, and the probabilities of the lines out of each state sum
to one. Several lines may join the same two states, and lines out of one state may carry the same
letter; the letter sequence then does not determine the states. The entropy of such a source is its
entropy rate, the limit of `G_N`, the entropy of the first `N` letters divided by `N`.

## Main definitions

* `InformationTheory.FiniteStateSource S E L`: states `S`, lines `E`, letters `L`.
* `FiniteStateSource.stateMatrix`: the transition matrix of the states.
* `FiniteStateSource.letterLaw μ w`: the probability that the first letters are `w`, with the law
  `μ` of the initial state.
* `FiniteStateSource.blockEntropy μ N`: `G_N`, the entropy of the first `N` letters divided by `N`.

## Main results

* `FiniteStateSource.exists_tendsto_blockEntropy`: for a stationary law of the states, `G_N`
  converges.
-/

@[expose] public section

open Filter Topology Finset

namespace InformationTheory

/-- A finite-state source with letters on its transitions: lines `e : E`, each from the state
`fromState e` to the state `toState e`, labelled by the letter `label e` and carrying the
probability `prob e`; the probabilities of the lines out of each state sum to one. -/
structure FiniteStateSource (S E L : Type*) [Fintype E] [DecidableEq S] where
  /-- The state a line starts from. -/
  fromState : E → S
  /-- The state a line leads to. -/
  toState : E → S
  /-- The letter produced along a line. -/
  label : E → L
  /-- The probability of a line, given its starting state. -/
  prob : E → ℝ
  prob_nonneg : ∀ e, 0 ≤ prob e
  sum_prob : ∀ s, ∑ e with fromState e = s, prob e = 1

namespace FiniteStateSource

variable {S E L : Type*} [Fintype S] [Fintype E] [DecidableEq S]

/-- The transition matrix of the states: `P s t` is the total probability of the lines from `s` to
`t`. -/
noncomputable def stateMatrix (F : FiniteStateSource S E L) : Matrix S S ℝ :=
  fun s t ↦ ∑ e with F.fromState e = s ∧ F.toState e = t, F.prob e

/-- The probability that the source, started in the state `s`, follows the lines of `l` in order:
zero unless each line starts where the previous one ends. -/
noncomputable def pathProbFrom (F : FiniteStateSource S E L) : S → List E → ℝ
  | _, [] => 1
  | s, e :: l => if F.fromState e = s then F.prob e * F.pathProbFrom (F.toState e) l else 0

/-- The probability that the first `N` lines are `l 0, …, l (N - 1)`, with the law `μ` of the
initial state. -/
noncomputable def lineLaw (F : FiniteStateSource S E L) (μ : S → ℝ) {N : ℕ} (l : Fin N → E) : ℝ :=
  ∑ s, μ s * F.pathProbFrom s (List.ofFn l)

variable [DecidableEq L]

/-- The probability that the first `N` letters are `w 0, …, w (N - 1)`, with the law `μ` of the
initial state. -/
noncomputable def letterLaw (F : FiniteStateSource S E L) (μ : S → ℝ) {N : ℕ} (w : Fin N → L) :
    ℝ :=
  ∑ l : Fin N → E with F.label ∘ l = w, F.lineLaw μ l

/-- `G_N`: the entropy of the first `N` letters, divided by `N`. -/
noncomputable def blockEntropy (F : FiniteStateSource S E L) (μ : S → ℝ) (N : ℕ) : ℝ :=
  entropyMap (fun l : Fin N → E ↦ F.lineLaw μ l) (fun l ↦ F.label ∘ l) / N

/-- For a stationary law of the states, `G_N` converges: the entropy rate of the source. -/
theorem exists_tendsto_blockEntropy (F : FiniteStateSource S E L) {μ : S → ℝ}
    (hμ : MarkovChain.IsStationary F.stateMatrix μ) :
    ∃ H : ℝ, Tendsto (F.blockEntropy μ) atTop (𝓝 H) := by
  sorry

end FiniteStateSource

end InformationTheory
