module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.InformationTheory.Coding.PrefixFree

/-! # The Shannon code

Arrange `n` messages in order of decreasing probability, `p₀ ≥ p₁ ≥ ⋯ ≥ pₙ₋₁ > 0`, and let
`Pₛ = ∑_{i < s} pᵢ` be the cumulative probability up to, but not including, `pₛ`. The codeword of
the message `s` is the expansion of `Pₛ` as a binary number, carried out to `mₛ` places, where `mₛ`
is the integer with `log₂ (1/pₛ) ≤ mₛ < 1 + log₂ (1/pₛ)`. Since `2^{-mₛ} ≤ pₛ`, the codeword of `s`
differs from the first `mₛ` binary digits of every `Pₜ` with `t > s`, and the code is prefix-free;
its mean length lies between the entropy in bits and the entropy plus one (Shannon 1948).

## Main definitions

* `InformationTheory.cumProb p s`: `Pₛ`.
* `InformationTheory.shannonLength p s`: `mₛ`.
* `InformationTheory.shannonCodeword p s`: the first `mₛ` binary digits of `Pₛ`.

## Main results

* `InformationTheory.shannonLength_spec`, `InformationTheory.two_pow_le_and_lt`
* `InformationTheory.not_isPrefix_shannonCodeword`, `InformationTheory.isPrefixFree_shannonCodeword`
* `InformationTheory.sum_shannonLength_mul_le`: the mean length.
-/

@[expose] public section

open Finset

namespace InformationTheory

variable {n : ℕ}

/-- The cumulative probability `Pₛ = ∑_{i < s} pᵢ`, up to but not including `pₛ`. -/
def cumProb (p : Fin n → ℝ) (s : Fin n) : ℝ :=
  ∑ i with i < s, p i

/-- `mₛ = ⌈log₂ (1/pₛ)⌉`, the integer with `log₂ (1/pₛ) ≤ mₛ < 1 + log₂ (1/pₛ)` when
`0 < pₛ ≤ 1`. -/
noncomputable def shannonLength (p : Fin n → ℝ) (s : Fin n) : ℕ :=
  ⌈Real.logb 2 (1 / p s)⌉₊

/-- The codeword of the message `s`: the first `mₛ` binary digits of `Pₛ`, the `k`-th of them
(from `0`) being the digit of weight `2^{-(k+1)}` in the binary expansion of `Pₛ`, that is the bit
of weight `2^{mₛ - 1 - k}` of `⌊Pₛ 2^{mₛ}⌋`. -/
noncomputable def shannonCodeword (p : Fin n → ℝ) (s : Fin n) : List Bool :=
  List.ofFn fun k : Fin (shannonLength p s) ↦
    Nat.testBit ⌊cumProb p s * 2 ^ shannonLength p s⌋₊ (shannonLength p s - 1 - k)

/-- `log₂ (1/pₛ) ≤ mₛ < 1 + log₂ (1/pₛ)`. -/
theorem shannonLength_spec {p : Fin n → ℝ} {s : Fin n} (hp₀ : 0 < p s) (hp₁ : p s ≤ 1) :
    Real.logb 2 (1 / p s) ≤ shannonLength p s ∧
      (shannonLength p s : ℝ) < 1 + Real.logb 2 (1 / p s) := by
  sorry

/-- `1 / 2^{mₛ} ≤ pₛ < 1 / 2^{mₛ - 1}`. -/
theorem two_pow_le_and_lt {p : Fin n → ℝ} {s : Fin n} (hp₀ : 0 < p s) (hp₁ : p s ≤ 1) :
    1 / (2 : ℝ) ^ shannonLength p s ≤ p s ∧
      p s < 1 / (2 : ℝ) ^ ((shannonLength p s : ℤ) - 1) := by
  sorry

/-- For messages in order of decreasing positive probability, of total probability one, the
codeword of `s` differs from that of every later message `t` in one or more of its `mₛ` places:
it is not a prefix of it. -/
theorem not_isPrefix_shannonCodeword {p : Fin n → ℝ} (hp : ∀ s, 0 < p s) (hsum : ∑ s, p s = 1)
    (hanti : Antitone p) {s t : Fin n} (hst : s < t) :
    ¬ shannonCodeword p s <+: shannonCodeword p t := by
  sorry

/-- The Shannon code is injective and prefix-free, so the message can be recovered from its code,
and a sequence of messages from the concatenation of their codes. -/
theorem isPrefixFree_shannonCodeword {p : Fin n → ℝ} (hp : ∀ s, 0 < p s) (hsum : ∑ s, p s = 1)
    (hanti : Antitone p) :
    Function.Injective (shannonCodeword p) ∧ IsPrefixFree (Set.range (shannonCodeword p)) := by
  sorry

/-- **The mean length of the Shannon code.** `∑ pₛ log₂ (1/pₛ) ≤ ∑ mₛ pₛ < 1 + ∑ pₛ log₂ (1/pₛ)`. -/
theorem sum_shannonLength_mul_le {p : Fin n → ℝ} (hp : ∀ s, 0 < p s) (hsum : ∑ s, p s = 1) :
    ∑ s, p s * Real.logb 2 (1 / p s) ≤ ∑ s, (shannonLength p s : ℝ) * p s ∧
      ∑ s, (shannonLength p s : ℝ) * p s < 1 + ∑ s, p s * Real.logb 2 (1 / p s) := by
  sorry

end InformationTheory
