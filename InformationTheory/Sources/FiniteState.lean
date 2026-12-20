module

public import InformationTheory.Entropy.Properties
public import InformationTheory.Sources.Unifilar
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
* `UnifilarSource.toFiniteStateSource`, `UnifilarSource.toFiniteStateSource_letterLaw`,
  `UnifilarSource.tendsto_toFiniteStateSource_blockEntropy`: a unifilar source is a finite-state
  source with the same law of letters, and its entropy is the entropy rate.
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

namespace UnifilarSource

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]

/-- A unifilar source as a finite-state source: its lines are the pairs `(s, a)` of a state and a
letter, from `s` to `next s a`, labelled `a`, with probability `pₛ(a)`. -/
noncomputable def toFiniteStateSource (src : UnifilarSource S A) :
    FiniteStateSource S (S × A) A where
  fromState e := e.1
  toState e := src.next e.1 e.2
  label e := e.2
  prob e := src.prob e.1 e.2
  prob_nonneg e := src.prob_nonneg e.1 e.2
  sum_prob s := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp [Finset.sum_ite_eq', src.sum_prob]

theorem toFiniteStateSource_stateMatrix (src : UnifilarSource S A) :
    src.toFiniteStateSource.stateMatrix = src.stateMatrix := by
  sorry

/-- The law of the letters of a unifilar source, seen as a finite-state source, is `wordProb`. -/
theorem toFiniteStateSource_letterLaw [DecidableEq A] (src : UnifilarSource S A) (μ : S → ℝ)
    {N : ℕ} (w : Fin N → A) : src.toFiniteStateSource.letterLaw μ w = src.wordProb μ w := by
  sorry

/-- The entropy rate of a unifilar source with a stationary law `π`, seen as a finite-state source,
is its entropy `∑ πₛ H(pₛ)`. -/
theorem tendsto_toFiniteStateSource_blockEntropy [DecidableEq A] (src : UnifilarSource S A)
    {π : S → ℝ} (hπ : MarkovChain.IsStationary src.stateMatrix π) :
    Tendsto (src.toFiniteStateSource.blockEntropy π) atTop (𝓝 (src.entropy π)) := by
  sorry

end UnifilarSource

end InformationTheory
