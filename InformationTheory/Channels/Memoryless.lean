module

public import InformationTheory.Channels.SourceChannel
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Memoryless channels

A memoryless channel is given by the probabilities `p_i(j)` that the input `i` is received as the
output `j`. With the law `P` of a single input, the input and the output have the joint law
`Pᵢ pᵢ(j)` (`jointOf P`), the output has the law `qⱼ = ∑ᵢ Pᵢ pᵢ(j)` (`outputLaw P`), and the rate of
transmission is the mutual information `I(P) = H(x) - H_y(x)` (`mutualInfoOf P`). The capacity of
the channel, the least upper bound of the rates of transmission of all sources
(`FiniteStateChannel.IsCapacityFrom`), is the largest value of `I(P)` (Shannon 1948; Cover and
Thomas, *Elements of Information Theory*, 2nd ed., Lemma 7.9.2 for the bound `I(Xⁿ; Yⁿ) ≤ n C`).

The laws `P` of largest `I(P)` are characterized by the conditions of Kuhn and Tucker:
`∑ⱼ pₛ(j) log (pₛ(j) / qⱼ)` equals the capacity when `Pₛ > 0` and is at most the capacity when
`Pₛ = 0` (Gallager, *Information Theory and Reliable Communication*, 1968, Theorem 4.5.1). When
the matrix `p` is square and invertible and all `Pₛ > 0`, these equations can be solved for `P`
(Shannon 1948): with `h` the matrix such that `∑ₛ hₛₜ pₛⱼ = δₜⱼ`,
`Pᵢ = ∑ₜ hᵢₜ exp (-C ∑ₛ hₛₜ + ∑ₛⱼ hₛₜ pₛⱼ log pₛⱼ)`.

A channel whose rows are rearrangements of one another, and whose columns are rearrangements of one
another, has capacity `log m - H(p_{i₀})`, `m` the number of outputs. A channel whose inputs and
outputs fall into groups such that no input of one group is received as an output of another has
capacity `log ∑ₙ e^{Cₙ}`, `Cₙ` the capacity of the `n`-th group, used with total probability
`e^{Cₙ} / ∑ₘ e^{Cₘ}` (Shannon 1948).

A set `S` of input blocks of length `n`, used with equal probabilities, is decoded by maximum
likelihood: the receiver selects, from the received block, the most probable cause in `S`. The
largest number of blocks for which the probability of an incorrect decoding is at most `q`,
`N(n, q)`, satisfies `log N(n, q) / n → C` for `0 < q < 1`: the coding theorem and the strong
converse (Shannon 1948; Wolfowitz 1957 for the maximal probability of error; for the
average probability of error the strong converse follows from Arimoto's bound, 1973). Random codes
whose codewords have independent letters with a law of largest `I(P)` are almost all good: below
capacity, the probability that such a code has a probability of error above `δ` tends to zero.

## Main definitions

* `MemorylessChannel.binarySymmetric p`: the binary symmetric channel.
* `MemorylessChannel.jointOf`, `MemorylessChannel.outputLaw`, `MemorylessChannel.mutualInfoOf`
* `MemorylessChannel.inputRates`: the values of `I(P)` over the laws `P` of the input.
* `MemorylessChannel.IsMLDecoder`, `MemorylessChannel.decodingErrorProb`,
  `MemorylessChannel.maxReliableSignals` (`N(n, q)`)
* `MemorylessChannel.codebookErrorProb`, `MemorylessChannel.randomCodebookProb`

## Main results

* `MemorylessChannel.isCapacityFrom_iff_isGreatest`: the capacity is the largest `I(P)`.
* `MemorylessChannel.exists_isGreatest_inputRates`
* `MemorylessChannel.mutualInfoOf_eq`: `I(P) = ∑ Pᵢ pᵢⱼ log pᵢⱼ - ∑ Pᵢ pᵢⱼ log qⱼ`.
* `MemorylessChannel.isGreatest_iff_kkt`: the conditions of Kuhn and Tucker.
* `MemorylessChannel.isGreatest_of_eq_inverse_formula`,
  `MemorylessChannel.eq_inverse_formula_of_isGreatest`: the solution with the inverse matrix.
* `MemorylessChannel.isGreatest_of_symmetric`
* `MemorylessChannel.isGreatest_of_groups`
* `MemorylessChannel.tendsto_log_maxReliableSignals`
* `MemorylessChannel.tendsto_randomCodebook_errorProb`
-/

@[expose] public section

open Filter Topology Finset Real

namespace InformationTheory

namespace MemorylessChannel

/-- The binary symmetric channel: each binary digit is received wrongly with probability `p`. -/
noncomputable def binarySymmetric (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    MemorylessChannel Bool Bool where
  prob i j := if i = j then 1 - p else p
  prob_nonneg i j := by split_ifs <;> linarith
  sum_prob i := by cases i <;> simp

variable {X Y : Type*} [Fintype X] [Fintype Y] (ch : MemorylessChannel X Y)

/-- The joint law `Pᵢ pᵢ(j)` of the input and the output, the input having the law `P`. -/
def jointOf (P : X → ℝ) : X × Y → ℝ :=
  fun ij ↦ P ij.1 * ch.prob ij.1 ij.2

/-- The law `qⱼ = ∑ᵢ Pᵢ pᵢ(j)` of the output, the input having the law `P`. -/
def outputLaw (P : X → ℝ) : Y → ℝ :=
  fun j ↦ ∑ i, P i * ch.prob i j

/-- The rate of transmission `H(x) - H_y(x)` of a single symbol whose input has the law `P`. -/
noncomputable def mutualInfoOf (P : X → ℝ) : ℝ :=
  mutualInfo (ch.jointOf P)

/-- The values of `I(P)` over the laws `P` of the input. -/
def inputRates : Set ℝ :=
  {r | ∃ P : X → ℝ, (∀ i, 0 ≤ P i) ∧ ∑ i, P i = 1 ∧ r = ch.mutualInfoOf P}

/-- `I(P)` has a largest value. -/
theorem exists_isGreatest_inputRates [Nonempty X] : ∃ C, IsGreatest ch.inputRates C := by
  sorry

/-- **The capacity of a memoryless channel** is the largest value of `I(P)` over the laws of a
single input (Shannon 1948; Cover and Thomas, Lemma 7.9.2). -/
theorem isCapacityFrom_iff_isGreatest [Nonempty X] {C : ℝ} :
    ch.toFiniteStateChannel.IsCapacityFrom (fun _ ↦ 1) C ↔ IsGreatest ch.inputRates C := by
  sorry

/-- `I(P) = ∑ᵢⱼ Pᵢ pᵢⱼ log pᵢⱼ - ∑ᵢⱼ Pᵢ pᵢⱼ log ∑ₖ Pₖ pₖⱼ = H(y) - H_x(y)` for a law `P`. -/
theorem mutualInfoOf_eq {P : X → ℝ} (hP : (∀ i, 0 ≤ P i) ∧ ∑ i, P i = 1) :
    ch.mutualInfoOf P =
      ∑ i, ∑ j, P i * ch.prob i j * log (ch.prob i j) -
        ∑ i, ∑ j, P i * ch.prob i j * log (ch.outputLaw P j) := by
  sorry

/-- **The conditions of Kuhn and Tucker** (Gallager 1968, Theorem 4.5.1). A law `P` has the largest
value `C` of `I(P)` if and only if, for every input `s`, `∑ⱼ pₛ(j) log (pₛ(j) / qⱼ) = C` when
`Pₛ > 0`, and, when `Pₛ = 0`, every output of `s` has `qⱼ > 0` and
`∑ⱼ pₛ(j) log (pₛ(j) / qⱼ) ≤ C`. -/
theorem isGreatest_iff_kkt {P : X → ℝ} (hP : (∀ i, 0 ≤ P i) ∧ ∑ i, P i = 1) {C : ℝ} :
    (IsGreatest ch.inputRates C ∧ ch.mutualInfoOf P = C) ↔
      ∀ s, (0 < P s → ∑ j, ch.prob s j * log (ch.prob s j / ch.outputLaw P j) = C) ∧
        (P s = 0 → (∀ j, 0 < ch.prob s j → 0 < ch.outputLaw P j) ∧
          ∑ j, ch.prob s j * log (ch.prob s j / ch.outputLaw P j) ≤ C) := by
  sorry

section Square

variable [DecidableEq X]

/-- **The solution with the inverse matrix.** Let `h` satisfy `∑ₛ hₛₜ pₛⱼ = δₜⱼ`. If
`Pᵢ = ∑ₜ hᵢₜ exp (-C ∑ₛ hₛₜ + ∑ₛⱼ hₛₜ pₛⱼ log pₛⱼ)` is a law (nonnegative, of sum one), then `C` is
the largest value of `I`, attained at `P`. -/
theorem isGreatest_of_eq_inverse_formula (ch : MemorylessChannel X X) {h : Matrix X X ℝ}
    (hh : ∀ t j, ∑ s, h s t * ch.prob s j = if t = j then 1 else 0) {C : ℝ} {P : X → ℝ}
    (hPeq : ∀ i, P i = ∑ t, h i t *
      exp (-C * ∑ s, h s t + ∑ s, ∑ j, h s t * ch.prob s j * log (ch.prob s j)))
    (hP : (∀ i, 0 ≤ P i) ∧ ∑ i, P i = 1) :
    IsGreatest ch.inputRates C ∧ ch.mutualInfoOf P = C := by
  sorry

/-- Conversely, let `h` satisfy `∑ₛ hₛₜ pₛⱼ = δₜⱼ`. A positive law `P` of largest value `C` of `I`
is `Pᵢ = ∑ₜ hᵢₜ exp (-C ∑ₛ hₛₜ + ∑ₛⱼ hₛₜ pₛⱼ log pₛⱼ)`. -/
theorem eq_inverse_formula_of_isGreatest (ch : MemorylessChannel X X) {h : Matrix X X ℝ}
    (hh : ∀ t j, ∑ s, h s t * ch.prob s j = if t = j then 1 else 0) {P : X → ℝ}
    (hP : (∀ i, 0 < P i) ∧ ∑ i, P i = 1) {C : ℝ} (hC : IsGreatest ch.inputRates C)
    (hPC : ch.mutualInfoOf P = C) :
    ∀ i, P i = ∑ t, h i t *
      exp (-C * ∑ s, h s t + ∑ s, ∑ j, h s t * ch.prob s j * log (ch.prob s j)) := by
  sorry

end Square

/-- **Channels with the same probabilities for each input and each output.** If the rows of the
matrix are rearrangements of one another, `H_x(y)` is the entropy of the row of `i₀` for every law
of the input; if moreover the columns are rearrangements of one another, the equally probable
inputs make the outputs equally probable, and the capacity is `log m - H(p_{i₀})`, `m` the number
of outputs. -/
theorem isGreatest_of_symmetric [Nonempty X] (i₀ : X)
    (hrow : ∀ i i', ∃ σ : Equiv.Perm Y, ∀ j, ch.prob i' j = ch.prob i (σ j))
    (hcol : ∀ j j', ∃ τ : Equiv.Perm X, ∀ i, ch.prob i j' = ch.prob (τ i) j) :
    (∀ P : X → ℝ, (∀ i, 0 ≤ P i) → ∑ i, P i = 1 →
        condEntropy (ch.jointOf P) = entropy (ch.prob i₀)) ∧
      entropy (ch.outputLaw fun _ ↦ 1 / (Fintype.card X : ℝ)) = log (Fintype.card Y) ∧
      IsGreatest ch.inputRates (log (Fintype.card Y) - entropy (ch.prob i₀)) := by
  sorry

/-- **Channels with separated groups.** Let the inputs and outputs fall into groups `g i`, `g' j`,
no input being received as an output of another group, and let `Cₙ` be the capacity of the group
`n`, the largest `I(P)` over the laws `P` carried by its inputs. Then the capacity is
`C = log ∑ₙ e^{Cₙ}`, and a law `P` attains it if and only if the total probability of each group `n`
is `e^{Cₙ} / ∑ₘ e^{Cₘ}` and the law within each group, normalized, attains `Cₙ`. -/
theorem isGreatest_of_groups {G : Type*} [Fintype G] [DecidableEq G] (g : X → G) (g' : Y → G)
    (hsep : ∀ i j, g i ≠ g' j → ch.prob i j = 0) (Cg : G → ℝ)
    (hCg : ∀ n, IsGreatest {r | ∃ P : X → ℝ, (∀ i, 0 ≤ P i) ∧ ∑ i, P i = 1 ∧
      (∀ i, g i ≠ n → P i = 0) ∧ r = ch.mutualInfoOf P} (Cg n)) :
    IsGreatest ch.inputRates (log (∑ n, exp (Cg n))) ∧
      ∀ P : X → ℝ, (∀ i, 0 ≤ P i) → ∑ i, P i = 1 →
        (ch.mutualInfoOf P = log (∑ n, exp (Cg n)) ↔
          (∀ n, ∑ i with g i = n, P i = exp (Cg n) / ∑ m, exp (Cg m)) ∧
            ∀ n, ch.mutualInfoOf (fun i ↦ if g i = n then P i / ∑ i' with g i' = n, P i' else 0) =
              Cg n) := by
  sorry

section Decoding

variable [DecidableEq X]

/-- `g` decodes the set `S` of input blocks by maximum likelihood: from the received block `y` it
selects a block of `S` of largest probability of producing `y`, the most probable cause when the
blocks of `S` are equally probable. -/
def IsMLDecoder {n : ℕ} (S : Finset (Fin n → X)) (g : (Fin n → Y) → Fin n → X) : Prop :=
  ∀ y, g y ∈ S ∧ ∀ x ∈ S, ch.blockProb x y ≤ ch.blockProb (g y) y

/-- The probability that `g` decodes wrongly, the blocks of `S` being sent with equal
probabilities. -/
noncomputable def decodingErrorProb {n : ℕ} (S : Finset (Fin n → X))
    (g : (Fin n → Y) → Fin n → X) : ℝ :=
  1 - (∑ x ∈ S, ∑ y with g y = x, ch.blockProb x y) / S.card

/-- `N(n, q)`: the largest number of input blocks of length `n` that can be used with equal
probabilities, decoded by maximum likelihood, with a probability of incorrect decoding at most
`q`. -/
noncomputable def maxReliableSignals (n : ℕ) (q : ℝ) : ℕ :=
  sSup {m | ∃ (S : Finset (Fin n → X)) (g : (Fin n → Y) → Fin n → X),
    S.card = m ∧ ch.IsMLDecoder S g ∧ ch.decodingErrorProb S g ≤ q}

/-- **The coding theorem and the strong converse.** For `0 < q < 1`, `log N(n, q) / n` tends to the
capacity. -/
theorem tendsto_log_maxReliableSignals [Nonempty X] {C : ℝ} (hC : IsGreatest ch.inputRates C)
    {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    Tendsto (fun n : ℕ ↦ log (ch.maxReliableSignals n q) / n) atTop (𝓝 C) := by
  sorry

end Decoding

/-- The probability that the code `c` of `M` codewords of length `n`, decoded by maximum
likelihood, decodes wrongly, the codewords being sent with equal probabilities:
`1 - (1/M) ∑_y maxₘ p(y | c m)`. -/
noncomputable def codebookErrorProb {M n : ℕ} (c : Fin M → Fin n → X) : ℝ :=
  1 - (∑ y : Fin n → Y, ⨆ m, ch.blockProb (c m) y) / M

/-- The probability of the code `c` when its letters are chosen independently with the law `P`. -/
noncomputable def randomCodebookProb (P : X → ℝ) {M n : ℕ} (c : Fin M → Fin n → X) : ℝ :=
  ∏ m, ∏ k, P (c m k)

/-- **Almost all codes are good.** Let `P` attain the capacity `C`, and `R < C`. For codes of
`⌈e^{n R}⌉` codewords of length `n` whose letters are chosen independently with the law `P`, the
probability that the code has a probability of error above `δ` tends to zero. -/
theorem tendsto_randomCodebook_errorProb {C : ℝ} (hC : IsGreatest ch.inputRates C) {P : X → ℝ}
    (hP : (∀ i, 0 ≤ P i) ∧ ∑ i, P i = 1) (hPC : ch.mutualInfoOf P = C) {R : ℝ} (hR : R < C)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ ∑ c : Fin ⌈exp (n * R)⌉₊ → Fin n → X with δ < ch.codebookErrorProb c,
      randomCodebookProb P c) atTop (𝓝 0) := by
  sorry

end MemorylessChannel

end InformationTheory
