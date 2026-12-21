module

public import InformationTheory.Channels.Basic
public import InformationTheory.Entropy.Properties
public import InformationTheory.Sources.FiniteState
public import InformationTheory.Sources.Unifilar

/-! # A source feeding a noisy channel

A unifilar source with states `S` and letters `X` feeds a finite-state channel with states `Q`,
inputs `X` and outputs `Y`: each letter of the source is sent as one symbol of the channel, one
symbol per unit of time. There are two statistical processes at work, the source and the noise.
The pair (state of the source, state of the channel) is a Markov chain, with transition matrix
`jointMatrix`; started with the law `ν` of the pair, the first `N` inputs `x` and outputs `y` have
the joint law `jointLaw ν N`. The source and the channel do not influence each other's choices
beyond this: the probability of `(x, y)` from the pair of states `(s, α)` is the probability that
the source produces `x` from `s` times the probability that the channel receives `x` as `y` from
`α`.

From the joint law of the blocks come the entropies of the input `H(x)`, of the output `H(y)`, of
the pair `H(x, y)`, the conditional entropy of the output when the input is known `H_x(y)`, the
equivocation `H_y(x)` (the conditional entropy of the input when the output is known), and the
rate of transmission `R = H(x) - H_y(x)`. Their values per symbol are the limits of the block
values divided by `N`; they exist when `ν` is a stationary law of the pair, and do not depend on
`ν` when the pair has a unique stationary law.

The capacity of the channel, its initial state having the law `ρ`, is the least upper bound of the
rates of transmission of all unifilar sources, each started with a stationary law of its states
independent of the state of the channel (Shannon 1948). The states of a source are
taken in `Fin n`, which loses no source. When the channel is indecomposable, the pair has a unique
stationary law for every irreducible source, and the capacity does not depend on `ρ`.

## Main definitions

* `FiniteStateChannel.jointMatrix ch src`, `FiniteStateChannel.jointLaw ch src ν N`
* `FiniteStateChannel.indepLaw π ρ`: the law of a pair of independent states.
* `FiniteStateChannel.inputEntropyRate`, `outputEntropyRate`, `jointEntropyRate`,
  `condOutputEntropyRate` (`H_x(y)`), `equivocationRate` (`H_y(x)`), `transmissionRate` (`R`): the
  values per symbol.
* `FiniteStateChannel.IsCapacityFrom ch ρ C`

## Main results

* `FiniteStateChannel.marginalFst_jointLaw`: the inputs have the law of the source.
* `FiniteStateChannel.tendsto_of_isStationary`: the block values divided by `N` converge for a
  stationary law of the pair.
* `FiniteStateChannel.tendsto_of_existsUnique_isStationary`: when the pair has a unique stationary
  law, the limits do not depend on the initial law.
* `FiniteStateChannel.inputEntropyRate_eq`: `H(x)` is the entropy of the source.
* `FiniteStateChannel.rates_eq_of_isStationary`: `H(x, y) = H(x) + H_x(y) = H(y) + H_y(x)` and
  `R = H(x) - H_y(x) = H(y) - H_x(y) = H(x) + H(y) - H(x, y)` per symbol.
* `FiniteStateChannel.IsIndecomposable.existsUnique_isStationary`
* `FiniteStateChannel.exists_isCapacityFrom`,
  `FiniteStateChannel.IsIndecomposable.isCapacityFrom_iff`
-/

@[expose] public section

open Filter Topology Finset

namespace MarkovChain

variable {T : Type*} [Fintype T] [DecidableEq T]

/-- The chain with transition matrix `P`, started with the law `ν₀`, has one reachable closed class:
exactly one stationary law is carried by the states that can be reached from a state of positive
initial probability. The process of the chain is then asymptotically mean stationary and ergodic. -/
def HasOneReachableClass (P : Matrix T T ℝ) (ν₀ : T → ℝ) : Prop :=
  ∃! ν, IsStationary P ν ∧ ∀ z, 0 < ν z → ∃ z₀ k, 0 < ν₀ z₀ ∧ 0 < (P ^ k) z₀ z

end MarkovChain

namespace InformationTheory

namespace FiniteStateChannel

variable {S Q X Y : Type*} [Fintype S] [Fintype Q] [Fintype X] [Fintype Y]

/-- The law of a pair of independent states with laws `π` and `ρ`. -/
def indepLaw (π : S → ℝ) (ρ : Q → ℝ) : S × Q → ℝ :=
  fun z ↦ π z.1 * ρ z.2

/-- The joint law of the first `N` inputs and outputs when the source `src` feeds the channel `ch`,
the pair (state of the source, state of the channel) having the initial law `ν`. -/
noncomputable def jointLaw (ch : FiniteStateChannel Q X Y) (src : UnifilarSource S X)
    (ν : S × Q → ℝ) (N : ℕ) : (Fin N → X) × (Fin N → Y) → ℝ :=
  fun xy ↦ ∑ z, ν z * src.probFrom z.1 (List.ofFn xy.1) * ch.blockProb z.2 xy.1 xy.2

/-- `H(x)` per symbol: the limit of the entropy of the first `N` inputs divided by `N`. -/
noncomputable def inputEntropyRate (ch : FiniteStateChannel Q X Y) (src : UnifilarSource S X)
    (ν : S × Q → ℝ) : ℝ :=
  limUnder atTop fun N : ℕ ↦ entropy (marginalFst (ch.jointLaw src ν N)) / N

/-- `H(y)` per symbol: the limit of the entropy of the first `N` outputs divided by `N`. -/
noncomputable def outputEntropyRate (ch : FiniteStateChannel Q X Y) (src : UnifilarSource S X)
    (ν : S × Q → ℝ) : ℝ :=
  limUnder atTop fun N : ℕ ↦ entropy (marginalSnd (ch.jointLaw src ν N)) / N

/-- `H(x, y)` per symbol. -/
noncomputable def jointEntropyRate (ch : FiniteStateChannel Q X Y) (src : UnifilarSource S X)
    (ν : S × Q → ℝ) : ℝ :=
  limUnder atTop fun N : ℕ ↦ entropy (ch.jointLaw src ν N) / N

/-- `H_x(y)` per symbol: the conditional entropy of the output when the input is known. -/
noncomputable def condOutputEntropyRate (ch : FiniteStateChannel Q X Y)
    (src : UnifilarSource S X) (ν : S × Q → ℝ) : ℝ :=
  limUnder atTop fun N : ℕ ↦ condEntropy (ch.jointLaw src ν N) / N

/-- The equivocation `H_y(x)` per symbol: the conditional entropy of the input when the output is
known. -/
noncomputable def equivocationRate (ch : FiniteStateChannel Q X Y) (src : UnifilarSource S X)
    (ν : S × Q → ℝ) : ℝ :=
  limUnder atTop fun N : ℕ ↦ condEntropy (swapDist (ch.jointLaw src ν N)) / N

/-- The rate of transmission `R = H(x) - H_y(x)` per symbol: the limit of the mutual information
of the first `N` inputs and outputs divided by `N`. -/
noncomputable def transmissionRate (ch : FiniteStateChannel Q X Y) (src : UnifilarSource S X)
    (ν : S × Q → ℝ) : ℝ :=
  limUnder atTop fun N : ℕ ↦ mutualInfo (ch.jointLaw src ν N) / N

/-- The channel has the capacity `C` from the initial law `ρ` of its state: `C` is the least upper
bound of the rates of transmission `lim (1/N) (H(x^N) - H_{y^N}(x^N))` of the unifilar sources,
each started with a stationary law `π` of its states independent of the state of the channel. -/
def IsCapacityFrom (ch : FiniteStateChannel Q X Y) (ρ : Q → ℝ) (C : ℝ) : Prop :=
  IsLUB {R | ∃ (n : ℕ) (src : UnifilarSource (Fin n) X) (π : Fin n → ℝ),
      MarkovChain.IsStationary src.stateMatrix π ∧
        Tendsto (fun N : ℕ ↦ mutualInfo (ch.jointLaw src (indepLaw π ρ) N) / N) atTop (𝓝 R)} C

variable (ch : FiniteStateChannel Q X Y) (src : UnifilarSource S X)

/-- The joint law of the blocks is a probability law when `ν` is one. -/
theorem jointLaw_nonneg_sum {ν : S × Q → ℝ} (hν : (∀ z, 0 ≤ ν z) ∧ ∑ z, ν z = 1) (N : ℕ) :
    (∀ xy, 0 ≤ ch.jointLaw src ν N xy) ∧ ∑ xy, ch.jointLaw src ν N xy = 1 := by
  sorry

/-- The inputs have the law of the words of the source, with the law of its initial state. -/
theorem marginalFst_jointLaw {ν : S × Q → ℝ} (N : ℕ) (x : Fin N → X) :
    marginalFst (ch.jointLaw src ν N) x = src.wordProb (fun s ↦ ∑ α, ν (s, α)) x := by
  sorry

/-- The capacity exists, from every initial law of the state of the channel. -/
theorem exists_isCapacityFrom [Nonempty X] {ρ : Q → ℝ} (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) :
    ∃ C, ch.IsCapacityFrom ρ C := by
  sorry

variable [DecidableEq S] [DecidableEq Q]

/-- The transition matrix of the pair (state of the source, state of the channel): from `(s, α)`
to `(s', β)` with probability `∑ pₛ(i) ∑ⱼ p_{α,i}(β, j)` over the letters `i` that lead the source
from `s` to `s'`. -/
noncomputable def jointMatrix (ch : FiniteStateChannel Q X Y) (src : UnifilarSource S X) :
    Matrix (S × Q) (S × Q) ℝ :=
  fun z z' ↦ ∑ i with src.next z.1 i = z'.1, src.prob z.1 i * ∑ j, ch.prob z.2 i z'.2 j

omit [DecidableEq S] [DecidableEq Q] in
/-- **The values per symbol exist from every initial law.** For every law `ν` of the pair
(state of the source, state of the channel), the entropies of the blocks divided by `N` converge to
the values per symbol: `H(x)`, `H(y)`, `H(x, y)`, `H_x(y)`, `H_y(x)` and `R`. The process of the
symbols is asymptotically mean stationary: its limits are those of the stationary law reached by
averaging the laws of the pair over time. -/
theorem tendsto_of_isProb {ν : S × Q → ℝ} (hν : (∀ z, 0 ≤ ν z) ∧ ∑ z, ν z = 1) :
    Tendsto (fun N : ℕ ↦ entropy (marginalFst (ch.jointLaw src ν N)) / N) atTop
        (𝓝 (ch.inputEntropyRate src ν)) ∧
      Tendsto (fun N : ℕ ↦ entropy (marginalSnd (ch.jointLaw src ν N)) / N) atTop
        (𝓝 (ch.outputEntropyRate src ν)) ∧
      Tendsto (fun N : ℕ ↦ entropy (ch.jointLaw src ν N) / N) atTop
        (𝓝 (ch.jointEntropyRate src ν)) ∧
      Tendsto (fun N : ℕ ↦ condEntropy (ch.jointLaw src ν N) / N) atTop
        (𝓝 (ch.condOutputEntropyRate src ν)) ∧
      Tendsto (fun N : ℕ ↦ condEntropy (swapDist (ch.jointLaw src ν N)) / N) atTop
        (𝓝 (ch.equivocationRate src ν)) ∧
      Tendsto (fun N : ℕ ↦ mutualInfo (ch.jointLaw src ν N) / N) atTop
        (𝓝 (ch.transmissionRate src ν)) := by
  sorry

/-- When the pair (state of the source, state of the channel) has a unique stationary law `ν₀` (its
chain has one closed class), the block values divided by `N` converge, from every initial law `ν`,
to the values per symbol of `ν₀`. -/
theorem tendsto_of_existsUnique_isStationary {ν₀ : S × Q → ℝ}
    (hν₀ : MarkovChain.IsStationary (ch.jointMatrix src) ν₀)
    (huniq : ∀ ν', MarkovChain.IsStationary (ch.jointMatrix src) ν' → ν' = ν₀) {ν : S × Q → ℝ}
    (hν : (∀ z, 0 ≤ ν z) ∧ ∑ z, ν z = 1) :
    Tendsto (fun N : ℕ ↦ entropy (marginalFst (ch.jointLaw src ν N)) / N) atTop
        (𝓝 (ch.inputEntropyRate src ν₀)) ∧
      Tendsto (fun N : ℕ ↦ entropy (marginalSnd (ch.jointLaw src ν N)) / N) atTop
        (𝓝 (ch.outputEntropyRate src ν₀)) ∧
      Tendsto (fun N : ℕ ↦ entropy (ch.jointLaw src ν N) / N) atTop
        (𝓝 (ch.jointEntropyRate src ν₀)) ∧
      Tendsto (fun N : ℕ ↦ condEntropy (ch.jointLaw src ν N) / N) atTop
        (𝓝 (ch.condOutputEntropyRate src ν₀)) ∧
      Tendsto (fun N : ℕ ↦ condEntropy (swapDist (ch.jointLaw src ν N)) / N) atTop
        (𝓝 (ch.equivocationRate src ν₀)) ∧
      Tendsto (fun N : ℕ ↦ mutualInfo (ch.jointLaw src ν N) / N) atTop
        (𝓝 (ch.transmissionRate src ν₀)) := by
  sorry

/-- When the source has the stationary law `π` and the state of the source has the law `π` under
`ν`, `H(x)` per symbol is the entropy of the source. -/
theorem inputEntropyRate_eq {π : S → ℝ} (hπ : MarkovChain.IsStationary src.stateMatrix π)
    {ν : S × Q → ℝ} (hνπ : ∀ s, ∑ α, ν (s, α) = π s) :
    ch.inputEntropyRate src ν = src.entropy π := by
  sorry

omit [DecidableEq S] [DecidableEq Q] in
/-- For every law `ν` of the pair, the values per symbol satisfy
`H(x, y) = H(x) + H_x(y) = H(y) + H_y(x)` and `R = H(x) - H_y(x) = H(y) - H_x(y)
= H(x) + H(y) - H(x, y)`. -/
theorem rates_eq {ν : S × Q → ℝ} (hν : (∀ z, 0 ≤ ν z) ∧ ∑ z, ν z = 1) :
    ch.jointEntropyRate src ν = ch.inputEntropyRate src ν + ch.condOutputEntropyRate src ν ∧
      ch.jointEntropyRate src ν = ch.outputEntropyRate src ν + ch.equivocationRate src ν ∧
      ch.transmissionRate src ν = ch.inputEntropyRate src ν - ch.equivocationRate src ν ∧
      ch.transmissionRate src ν = ch.outputEntropyRate src ν - ch.condOutputEntropyRate src ν ∧
      ch.transmissionRate src ν =
        ch.inputEntropyRate src ν + ch.outputEntropyRate src ν - ch.jointEntropyRate src ν := by
  sorry

/-- When the channel is indecomposable, the pair (state of the source, state of the channel) has a
unique stationary law for every irreducible source: from two states of the channel, the same
inputs lead to laws of the state that merge, so the chain of pairs has one closed class. -/
theorem IsIndecomposable.existsUnique_isStationary [Nonempty S] [Nonempty Q]
    (hch : ch.IsIndecomposable) (hirr : src.stateMatrix.IsIrreducible) :
    ∃! ν, MarkovChain.IsStationary (ch.jointMatrix src) ν := by
  sorry

/-- The capacity of an indecomposable channel does not depend on the initial law of its state. -/
theorem IsIndecomposable.isCapacityFrom_iff (hch : ch.IsIndecomposable) {ρ ρ' : Q → ℝ}
    (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) (hρ' : (∀ α, 0 ≤ ρ' α) ∧ ∑ α, ρ' α = 1) {C : ℝ} :
    ch.IsCapacityFrom ρ C ↔ ch.IsCapacityFrom ρ' C := by
  sorry

section FiniteStateSource

variable {S E Q X Y : Type*} [Fintype S] [Fintype E] [Fintype Q] [Fintype X] [Fintype Y]
  [DecidableEq S] [DecidableEq X]

/-- The transition matrix of the pair (state of the source, state of the channel) when the
finite-state source `F`, with letters on its lines, feeds the channel: from `(s, α)` to `(s', β)`
with probability `∑ p(e) ∑ⱼ p_{α,i}(β, j)` over the lines `e` from `s` to `s'`, `i` the letter of
`e`. -/
noncomputable def jointMatrixFS (ch : FiniteStateChannel Q X Y) (F : FiniteStateSource S E X) :
    Matrix (S × Q) (S × Q) ℝ :=
  fun z z' ↦ ∑ e with F.fromState e = z.1 ∧ F.toState e = z'.1,
    F.prob e * ∑ j, ch.prob z.2 (F.label e) z'.2 j

/-- The joint law of the first `N` inputs and outputs when the finite-state source `F`, with the law
`μ` of its initial state, feeds the channel, whose initial state has the law `ρ`. -/
noncomputable def jointLawFS (ch : FiniteStateChannel Q X Y) (F : FiniteStateSource S E X)
    (μ : S → ℝ) (ρ : Q → ℝ) (N : ℕ) : (Fin N → X) × (Fin N → Y) → ℝ :=
  fun xy ↦ F.letterLaw μ xy.1 * ∑ α, ρ α * ch.blockProb α xy.1 xy.2

end FiniteStateSource

variable {Q X Y : Type*} [Fintype Q] [Fintype X] [Fintype Y] [DecidableEq X]

/-- The channel has the capacity `C` from the initial law `ρ` of its state, the maximum being taken
over all possible sources: `C` is the least upper bound, over the finite-state sources with letters
on their lines and every law of their initial state, of the rates of transmission
`limsup (1/N) (H(x^N) - H_{y^N}(x^N))`. The states and the lines of a source are taken in `Fin n` and
`Fin m`, which loses no source. -/
def IsCapacityFromAll (ch : FiniteStateChannel Q X Y) (ρ : Q → ℝ) (C : ℝ) : Prop :=
  IsLUB {R | ∃ (n m : ℕ) (F : FiniteStateSource (Fin n) (Fin m) X) (μ : Fin n → ℝ),
      ((∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1) ∧
        R = limsup (fun N : ℕ ↦ mutualInfo (ch.jointLawFS F μ ρ N) / N) atTop} C

variable [DecidableEq Q]

/-- The capacity `C` of the channel from the initial law `ρ` is approached by sources whose joint
process with the channel is ergodic: for every `δ > 0` there is a finite-state source, with a law
`μ` of its initial state, whose chain of pairs (state of the source, state of the channel), started
with the law `μ ⊗ ρ`, has one reachable closed class, and whose rate of transmission converges to a
limit above `C - δ`. -/
def HasNearCapacitySources (ch : FiniteStateChannel Q X Y) (ρ : Q → ℝ) (C : ℝ) : Prop :=
  ∀ δ > 0, ∃ (n m : ℕ) (F : FiniteStateSource (Fin n) (Fin m) X) (μ : Fin n → ℝ) (R : ℝ),
    ((∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1) ∧
      MarkovChain.HasOneReachableClass (ch.jointMatrixFS F) (indepLaw μ ρ) ∧
      Tendsto (fun N : ℕ ↦ mutualInfo (ch.jointLawFS F μ ρ N) / N) atTop (𝓝 R) ∧ C - δ < R

variable (ch : FiniteStateChannel Q X Y)

/-- The capacity over all sources exists, from every initial law of the state of the channel. -/
theorem exists_isCapacityFromAll [Nonempty X] {ρ : Q → ℝ} (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) :
    ∃ C, ch.IsCapacityFromAll ρ C := by
  sorry

/-- **The two capacities of an indecomposable channel agree**: the maximum of the rate over all
finite-state sources from any initial law is the maximum over the unifilar sources started with a
stationary law. -/
theorem IsIndecomposable.isCapacityFromAll_iff (hch : ch.IsIndecomposable) {ρ : Q → ℝ}
    (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) {C : ℝ} :
    ch.IsCapacityFromAll ρ C ↔ ch.IsCapacityFrom ρ C := by
  sorry

/-- **The capacity of an indecomposable channel is approached by ergodic sources.** -/
theorem IsIndecomposable.hasNearCapacitySources (hch : ch.IsIndecomposable) {ρ : Q → ℝ}
    (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) {C : ℝ} (hC : ch.IsCapacityFromAll ρ C) :
    ch.HasNearCapacitySources ρ C := by
  sorry

end FiniteStateChannel

end InformationTheory
