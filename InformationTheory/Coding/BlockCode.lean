module

public import InformationTheory.Constrained.Basic
public import InformationTheory.Entropy.Properties
public import InformationTheory.Sources.Unifilar

/-! # Block codes into a channel with constraints

A block code of length `N` sends each block of `N` letters of a source as a signal of a channel with
constraints. The blocks of the source are sent one after another, so the code must make every
concatenation of codewords an allowed signal (from a fixed state of the channel, `start`) and must
let the receiver recover the sequence of blocks from the concatenated signal: the code is uniquely
decodable. Its rate is `N` divided by the mean duration of a codeword, in letters of the source per
unit of time.

For a source of entropy `H` per letter and a channel of capacity `C` per unit of time, no block code
has a rate above `C / H`, and block codes of rates arbitrarily close to `C / H` exist (Shannon's
fundamental theorem for a noiseless channel, 1948). The converse rests on the inequality
`∑_b e^{-C d(b)} ≤ 1` for the durations `d(b)` of the codewords of a uniquely decodable code
(McMillan 1956, for channels with constraints Csiszár 1969).

## Main definitions

* `ConstrainedChannel.BlockCode ch α N`
* `BlockCode.meanDuration c p`, `BlockCode.rate c p`

## Main results

* `BlockCode.entropyMap_enc`: the signal of a block has the entropy of the block.
* `BlockCode.sum_exp_neg_mul_duration_le_one`: the Kraft-McMillan inequality for the channel.
* `BlockCode.entropy_le_mul_meanDuration`: the entropy of the blocks is at most `C` times the mean
  duration.
* `BlockCode.rate_le`: no block code exceeds `C / H`.
* `BlockCode.exists_rate_ge`: block codes reach rates arbitrarily close to `C / H`.
-/

@[expose] public section

open Filter Topology Finset

namespace InformationTheory

namespace ConstrainedChannel

variable {Q A : Type*}

/-- A uniquely decodable block code of length `N`, from the letters `α` into the channel `ch`: each
block `b` of `N` letters is sent as the signal `enc b`; every concatenation of codewords may be sent
from the state `start`; and distinct sequences of blocks give distinct concatenations. -/
structure BlockCode (ch : ConstrainedChannel Q A) (α : Type*) (N : ℕ) where
  /-- The codeword of a block. -/
  enc : (Fin N → α) → List A
  /-- The state of the channel in which transmission starts. -/
  start : Q
  isAllowedFrom_flatMap : ∀ L : List (Fin N → α), ch.IsAllowedFrom start (L.flatMap enc)
  injective_flatMap : Function.Injective fun L : List (Fin N → α) ↦ L.flatMap enc

namespace BlockCode

variable {ch : ConstrainedChannel Q A} {α : Type*} [Fintype α] {N : ℕ}

/-- The mean duration of a codeword when the blocks have the law `p`. -/
noncomputable def meanDuration (c : ch.BlockCode α N) (p : (Fin N → α) → ℝ) : ℝ :=
  ∑ b, p b * ch.duration (c.enc b)

/-- The rate of the code when the blocks have the law `p`: `N` letters per mean duration of a
codeword, in letters per unit of time. -/
noncomputable def rate (c : ch.BlockCode α N) (p : (Fin N → α) → ℝ) : ℝ :=
  N / c.meanDuration p

/-- The codewords of a block code are distinct, so the signal of a block has the entropy of the
block, for every law `p` of the blocks. -/
theorem entropyMap_enc [DecidableEq A] (c : ch.BlockCode α N) (p : (Fin N → α) → ℝ) :
    entropyMap p c.enc = entropy p := by
  sorry

variable [Fintype Q] [Fintype A] [DecidableEq Q]

/-- **Kraft-McMillan inequality for a channel with constraints.** If the channel has capacity `C`,
the durations `d(b)` of the codewords of a uniquely decodable code satisfy `∑_b e^{-C d(b)} ≤ 1`. -/
theorem sum_exp_neg_mul_duration_le_one {C : ℝ} (hC : ch.HasCapacity C) (c : ch.BlockCode α N) :
    ∑ b, Real.exp (-(C * ch.duration (c.enc b))) ≤ 1 := by
  sorry

/-- The entropy of the blocks is at most `C` times the mean duration of a codeword, for every law
`p` of the blocks. -/
theorem entropy_le_mul_meanDuration {C : ℝ} (hC : ch.HasCapacity C) (c : ch.BlockCode α N)
    {p : (Fin N → α) → ℝ} (hp : (∀ b, 0 ≤ p b) ∧ ∑ b, p b = 1) :
    entropy p ≤ C * c.meanDuration p := by
  sorry

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **Converse of the coding theorem.** For a unifilar source with stationary law `π` and entropy
`H > 0` per letter, and a channel of capacity `C`, every block code of length `N ≥ 1` has a rate at
most `C / H`. -/
theorem rate_le (src : UnifilarSource S α) {π : S → ℝ}
    (hπ : MarkovChain.IsStationary src.stateMatrix π) (hH : 0 < src.entropy π) {C : ℝ}
    (hC : ch.HasCapacity C) (hN : 1 ≤ N) (c : ch.BlockCode α N) :
    c.rate (src.wordProb π) ≤ C / src.entropy π := by
  sorry

/-- **The coding theorem for a noiseless channel.** For an irreducible unifilar source with
stationary law `π` and entropy `H > 0` per letter, and a channel of capacity `C > 0`, block codes
reach every rate below `C / H`. -/
theorem exists_rate_ge (src : UnifilarSource S α) (hirr : src.stateMatrix.IsIrreducible)
    {π : S → ℝ} (hπ : MarkovChain.IsStationary src.stateMatrix π) (hH : 0 < src.entropy π)
    {C : ℝ} (hC : ch.HasCapacity C) (hCpos : 0 < C) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (c : ch.BlockCode α M), C / src.entropy π - ε ≤ c.rate (src.wordProb π) := by
  sorry

end BlockCode

end ConstrainedChannel

end InformationTheory
