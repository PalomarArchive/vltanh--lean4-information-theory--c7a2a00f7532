module

public import InformationTheory.Coding.Transducer
public import InformationTheory.Constrained.Basic

/-! # Transmitters into a channel with constraints

A transmitter is a finite-state transducer from the letters of a source to the symbols of a channel
with constraints, started in a state `σ₀`, whose output may always be sent from a state `q₀` of the
channel. For the first `N` letters of the source it sends a signal of mean duration `d_N`
(`ConstrainedChannel.meanOutputDuration`), so that it transmits at the average rate `N / d_N`
letters per unit of time.

If the transmitter is non-singular, its rate cannot exceed `C / H` in the limit: for every `ε > 0`,
`N / d_N ≤ C / H + ε` for all large `N`. The output of `N` letters determines all but a bounded
number of them, so its entropy is at least `(N - D) H`; and a signal of mean duration `d` from a
channel of capacity `C` has an entropy at most `C d + o(d)` (Shannon 1948).

## Main definitions

* `ConstrainedChannel.meanOutputDuration`

## Main results

* `ConstrainedChannel.eventually_div_meanOutputDuration_le`
-/

@[expose] public section

open Filter Topology Finset

namespace InformationTheory

namespace ConstrainedChannel

variable {Q A α S Qt : Type*}

/-- The mean duration of the signal that the transducer `T`, started in `σ₀`, sends for the first
`N` letters of the source `src`, with the law `π` of the initial state of the source. -/
noncomputable def meanOutputDuration [Fintype α] [Fintype S] (ch : ConstrainedChannel Q A)
    (src : UnifilarSource S α) (π : S → ℝ) (T : Transducer α A Qt) (σ₀ : Qt) (N : ℕ) : ℝ :=
  ∑ w : Fin N → α, src.wordProb π w * ch.duration (T.outputFrom σ₀ (List.ofFn w))

/-- **Converse of the coding theorem, for transmitters.** For a unifilar source with stationary law
`π` and entropy `H > 0`, a channel of capacity `C`, and a non-singular finite-state transmitter
whose output may always be sent from the state `q₀`, the average rate `N / d_N` is eventually at
most `C / H + ε`, for every `ε > 0`. -/
theorem eventually_div_meanOutputDuration_le [Fintype Q] [Fintype A] [DecidableEq Q] [Fintype α]
    [Fintype S] [DecidableEq S] [Fintype Qt] (ch : ConstrainedChannel Q A) {C : ℝ}
    (hC : ch.HasCapacity C) (src : UnifilarSource S α) {π : S → ℝ}
    (hπ : MarkovChain.IsStationary src.stateMatrix π) (hH : 0 < src.entropy π)
    (T : Transducer α A Qt) (hT : T.IsNonsingular) (σ₀ : Qt) (q₀ : Q)
    (hallowed : ∀ w : List α, ch.IsAllowedFrom q₀ (T.outputFrom σ₀ w)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) / ch.meanOutputDuration src π T σ₀ N ≤ C / src.entropy π + ε := by
  sorry

end ConstrainedChannel

end InformationTheory
