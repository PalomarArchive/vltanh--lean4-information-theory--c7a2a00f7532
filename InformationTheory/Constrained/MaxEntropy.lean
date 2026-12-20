module

public import InformationTheory.Constrained.Basic
public import InformationTheory.Entropy.Basic
public import MarkovChains.Basic

/-! # The sources of maximal entropy on a channel with constraints

Assigning to the lines of a channel with constraints probabilities `p q a` (in the state `q`, a
probability on the symbols allowed there) makes it a source; with a stationary law `P` of its
states, its entropy per unit time is the entropy per symbol `∑ Pᵢ H(pᵢ)` divided by the mean
duration of a symbol `∑ Pᵢ ∑ₐ pᵢ(a) dur a`. This entropy is at most the capacity `C`. With `W = e^C`
and a positive vector `B` with `Bᵢ = ∑ Bⱼ W^{-dur a}` (over the symbols `a` allowed in `i`, leading
to `j`), the assignment `pᵢ(a) = (Bⱼ / Bᵢ) W^{-dur a}` attains it (Shannon 1948).

## Main definitions

* `ConstrainedChannel.IsLineProb p`: `p` is an assignment of probabilities to the lines.
* `ConstrainedChannel.lineStateMatrix p`: the transition matrix of the states under `p`.
* `ConstrainedChannel.entropyPerTime p P`: the entropy per unit time.
* `ConstrainedChannel.maxEntropicProb W B`: the assignment `(Bⱼ / Bᵢ) W^{-dur a}`.

## Main results

* `ConstrainedChannel.isLineProb_maxEntropicProb`,
  `ConstrainedChannel.entropyPerTime_maxEntropicProb`: the assignment is a source of entropy `C` per
  unit time.
* `ConstrainedChannel.entropyPerTime_le`: no source on the channel exceeds `C`.
* `ConstrainedChannel.isGreatest_entropyPerTime`: `C` is the largest entropy per unit time of a
  source on the channel.
-/

@[expose] public section

open Finset

namespace InformationTheory

namespace ConstrainedChannel

variable {Q A : Type*} [Fintype Q] [Fintype A] [DecidableEq Q] (ch : ConstrainedChannel Q A)

/-- `p` assigns probabilities to the lines of the channel: in each state, a probability on the
symbols, zero on those not allowed there. -/
def IsLineProb (p : Q → A → ℝ) : Prop :=
  (∀ q a, 0 ≤ p q a) ∧ (∀ q a, ch.next q a = none → p q a = 0) ∧ ∀ q, ∑ a, p q a = 1

/-- The transition matrix of the states of the channel when the symbols are chosen with the
probabilities `p`. -/
noncomputable def lineStateMatrix (p : Q → A → ℝ) : Matrix Q Q ℝ :=
  fun i j ↦ ∑ a with ch.next i a = some j, p i a

/-- The entropy per unit time of the source given by `p`, with the law `P` of its states: the
entropy per symbol `∑ Pᵢ H(pᵢ)` divided by the mean duration of a symbol `∑ Pᵢ ∑ₐ pᵢ(a) dur a`. -/
noncomputable def entropyPerTime (p : Q → A → ℝ) (P : Q → ℝ) : ℝ :=
  (∑ i, P i * entropy (p i)) / ∑ i, P i * ∑ a, p i a * ch.dur a

/-- The assignment `pᵢ(a) = (Bⱼ / Bᵢ) W^{-dur a}` for a symbol `a` allowed in `i` and leading to
`j`, and zero for a symbol not allowed in `i`. -/
noncomputable def maxEntropicProb (W : ℝ) (B : Q → ℝ) (i : Q) (a : A) : ℝ :=
  ∑ j with ch.next i a = some j, B j / B i * W ^ (-ch.dur a)

/-- With `W = e^C` for the capacity `C`, and `B` positive with `Bᵢ = ∑ Bⱼ W^{-dur a}`, the
assignment `(Bⱼ / Bᵢ) W^{-dur a}` is an assignment of probabilities to the lines. -/
theorem isLineProb_maxEntropicProb {C : ℝ} {B : Q → ℝ} (hB : ∀ i, 0 < B i)
    (hBeq : ∀ i, B i = ∑ a, ∑ j with ch.next i a = some j, B j * Real.exp C ^ (-ch.dur a)) :
    ch.IsLineProb (ch.maxEntropicProb (Real.exp C) B) := by
  sorry

/-- With the capacity `C`, `W = e^C`, and `B` positive with `Bᵢ = ∑ Bⱼ W^{-dur a}`, the source
`(Bⱼ / Bᵢ) W^{-dur a}` has entropy `C` per unit time, for every stationary law of its states. -/
theorem entropyPerTime_maxEntropicProb {C : ℝ} (hC : ch.HasCapacity C) {B : Q → ℝ}
    (hB : ∀ i, 0 < B i)
    (hBeq : ∀ i, B i = ∑ a, ∑ j with ch.next i a = some j, B j * Real.exp C ^ (-ch.dur a))
    {P : Q → ℝ}
    (hP : MarkovChain.IsStationary (ch.lineStateMatrix (ch.maxEntropicProb (Real.exp C) B)) P) :
    ch.entropyPerTime (ch.maxEntropicProb (Real.exp C) B) P = C := by
  sorry

/-- No source on the channel has an entropy per unit time above the capacity. -/
theorem entropyPerTime_le {C : ℝ} (hC : ch.HasCapacity C) {p : Q → A → ℝ}
    (hp : ch.IsLineProb p) {P : Q → ℝ} (hP : MarkovChain.IsStationary (ch.lineStateMatrix p) P) :
    ch.entropyPerTime p P ≤ C := by
  sorry

/-- If some symbol is allowed in every state, the capacity is the largest entropy per unit time of a
source on the channel. -/
theorem isGreatest_entropyPerTime {C : ℝ} (hC : ch.HasCapacity C)
    (hout : ∀ q, ∃ a, (ch.next q a).isSome) :
    IsGreatest {h | ∃ (p : Q → A → ℝ) (P : Q → ℝ), ch.IsLineProb p ∧
      MarkovChain.IsStationary (ch.lineStateMatrix p) P ∧ h = ch.entropyPerTime p P} C := by
  sorry

end ConstrainedChannel

end InformationTheory
