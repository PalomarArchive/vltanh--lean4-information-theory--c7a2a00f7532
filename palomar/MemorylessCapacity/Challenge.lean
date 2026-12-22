module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Matrix.Block

/-!
# Challenge: the capacity of a memoryless channel

A channel receives a letter `x` of a finite alphabet and delivers a letter `y` of another one, with
the probability `W x y`; successive letters are received independently. Its capacity is the greatest
mutual information of the input and the output. The entry characterizes the laws of the input that
attain it, computes it for symmetric channels and for sums of channels, and shows that it is the
rate at which messages can be sent, with a sharp threshold: below the capacity the probability of
error can be made as small as one likes, and above it the probability tends to one for every code.
The sources of the results are

* C. E. Shannon, *A mathematical theory of communication*, Bell System Tech. J. 27 (1948), 379–423:
  the capacity, the sum of channels, symmetric channels, coding by random codes;
* R. G. Gallager, *Information Theory and Reliable Communication*, Wiley, 1968: the conditions of
  optimality (Theorem 4.5.1) and the bound behind the strong converse (Theorem 5.8.5);
* J. Wolfowitz, *The coding of messages subject to chance errors*, Illinois J. Math. 1 (1957),
  591–606: the strong converse.

## Conventions

* `X` and `Y` are finite sets, the inputs and the outputs. `IsChannel W` says that each row `W x` of
  the matrix `W` is a law, that is, a vector of nonnegative numbers of sum one (`IsLaw`).
* For a law `P` of the input, `P ᵥ* W` is the law of the output, `y ↦ ∑ x, P x * W x y`, in
  Mathlib's notation for the product of a row and a matrix.
* Logarithms are natural, so that the capacity is in nats for each letter, and `exp (n * R)` is the
  number of messages of a code of rate `R`. In a sum, a term with `W x y = 0` or `P x = 0` is zero.
* A code for `M` messages on blocks of `n` letters consists of the input blocks `c m` and a decoder
  `g`, any function from the output blocks to the messages. `errorProb (block W n) c g m` is the
  probability that the message `m` is decoded wrongly. The input blocks need not be distinct.

## Statements

* `mutualInfo_eq_sub`, `isGreatest_capacity`: the mutual information as a difference of entropies,
  and the existence of a law that attains the capacity. They test the definitions.
* `capacity_iff_kkt`: the conditions of optimality, necessary and sufficient, for any law, also one
  that does not use all the inputs.
* `capacity_of_symmetric`, `capacity_binarySymmetric`: symmetric channels, among them the binary
  symmetric channel of capacity `log 2 - H(p)`.
* `exp_capacity_blockDiagonal`: the exponential of the capacity is additive over the sum of finitely
  many channels.
* `capacity_block`: the capacity of blocks of `n` letters is `n` times that of a letter.
* `exists_code`, `strong_converse`: the coding theorem, with a small probability of error for each
  message, and its strong converse, for the average probability of error.
* `tendsto_random_code`: below the capacity almost all random codes are good.

The definitions are those of `palomar/MemorylessCapacity/Defs.lean`, copied by
`scripts/sync_challenge_defs.py`; the theorems are proved in
`palomar/MemorylessCapacity/Solution.lean`.
-/

@[expose] public section

open Filter Topology
open scoped Matrix

-- BEGIN SHARED DEFINITIONS: capacity

namespace MemorylessCapacity

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- `p` is a law on a finite set: a vector of nonnegative numbers of sum one. -/
def IsLaw (p : X → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

/-- The matrix `W` is a channel with the inputs `X` and the outputs `Y`: the input `x` is received
as the output `y` with probability `W x y`, so that each row `W x` is a law. -/
def IsChannel (W : Matrix X Y ℝ) : Prop := ∀ x, IsLaw (W x)

/-- The mutual information of the input and the output of the channel `W`, the input having the law
`P`: `∑ P x * W x y * log (W x y / q y)`, where `q = P ᵥ* W`, `q y = ∑ x, P x * W x y`, is the law
of the output. -/
noncomputable def mutualInfo (P : X → ℝ) (W : Matrix X Y ℝ) : ℝ :=
  ∑ x, ∑ y, P x * W x y * Real.log (W x y / (P ᵥ* W) y)

/-- The capacity of the channel `W`: the least upper bound of the mutual information over the laws
of the input. -/
noncomputable def capacity (W : Matrix X Y ℝ) : ℝ := sSup {r | ∃ P, IsLaw P ∧ mutualInfo P W = r}

/-- The channel `W` used `n` times, without memory: the letters of a block are received
independently of one another. -/
def block (W : Matrix X Y ℝ) (n : ℕ) : Matrix (Fin n → X) (Fin n → Y) ℝ :=
  fun x y ↦ ∏ k, W (x k) (y k)

/-- The probability that the message `m` is decoded wrongly, when it is sent through the channel `W`
as the input `c m` and the output `y` is decoded as the message `g y`. -/
def errorProb (W : Matrix X Y ℝ) {M : ℕ} (c : Fin M → X) (g : Y → Fin M) (m : Fin M) : ℝ :=
  ∑ y with g y ≠ m, W (c m) y

end MemorylessCapacity

-- END SHARED DEFINITIONS: capacity

namespace MemorylessCapacityChallenge

open MemorylessCapacity

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- **A check of the definition.** The mutual information is the entropy of the output minus the
mean entropy of the output given the input, `H(q) - ∑ P x * H(W x)`. -/
theorem mutualInfo_eq_sub {W : Matrix X Y ℝ} (hW : IsChannel W) {P : X → ℝ} (hP : IsLaw P) :
    mutualInfo P W =
      ∑ y, Real.negMulLog ((P ᵥ* W) y) - ∑ x, P x * ∑ y, Real.negMulLog (W x y) := by
  sorry

/-- **The capacity is attained**: some law of the input has the greatest mutual information. -/
theorem isGreatest_capacity [Nonempty X] {W : Matrix X Y ℝ} (hW : IsChannel W) :
    IsGreatest {r | ∃ P, IsLaw P ∧ mutualInfo P W = r} (capacity W) := by
  sorry

/-- **The conditions of optimality** (Kuhn and Tucker). Let `D x = ∑ W x y * log (W x y / q y)` be
the relative entropy of the output law of the input `x` with respect to the law `q = P ᵥ* W` of the
output. The law `P` attains the capacity, and the capacity is `C`, if and only if `D x = C` for
every input `x` that `P` uses, and `D x ≤ C` for the others, with `q y > 0` wherever `W x y > 0` (so
that `D x` is finite). -/
theorem capacity_iff_kkt {W : Matrix X Y ℝ} (hW : IsChannel W) {P : X → ℝ} (hP : IsLaw P)
    {C : ℝ} :
    (mutualInfo P W = C ∧ capacity W = C) ↔
      ∀ x, (0 < P x → ∑ y, W x y * Real.log (W x y / (P ᵥ* W) y) = C) ∧
        (P x = 0 → (∀ y, 0 < W x y → 0 < (P ᵥ* W) y) ∧
          ∑ y, W x y * Real.log (W x y / (P ᵥ* W) y) ≤ C) := by
  sorry

/-- **Symmetric channels.** If the rows of `W` are rearrangements of one another, and so are its
columns, the capacity is the logarithm of the number of outputs minus the entropy of a row. -/
theorem capacity_of_symmetric {W : Matrix X Y ℝ} (hW : IsChannel W)
    (hrow : ∀ x x', ∃ σ : Equiv.Perm Y, ∀ y, W x' y = W x (σ y))
    (hcol : ∀ y y', ∃ τ : Equiv.Perm X, ∀ x, W x y' = W (τ x) y) (x₀ : X) :
    capacity W = Real.log (Fintype.card Y) - ∑ y, Real.negMulLog (W x₀ y) := by
  sorry

/-- **A known case: the binary symmetric channel.** If each binary digit is received wrongly with
probability `p`, the capacity is `log 2 - H(p)`, `H` the binary entropy. -/
theorem capacity_binarySymmetric {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    capacity (fun x y : Bool ↦ if x = y then 1 - p else p) = Real.log 2 - Real.binEntropy p := by
  sorry

/-- **The sum of channels.** The channel that uses one of the channels `W i` at each time, the
receiver recognizing which one, has the capacity `log ∑ i, exp (C i)`, `C i` the capacity of `W i`.
Its matrix is block diagonal. -/
theorem exp_capacity_blockDiagonal {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Nonempty (X i)]
    {W : ∀ i, Matrix (X i) (Y i) ℝ} (hW : ∀ i, IsChannel (W i)) :
    Real.exp (capacity (Matrix.blockDiagonal' W)) = ∑ i, Real.exp (capacity (W i)) := by
  sorry

/-- **The capacity of blocks.** The channel used `n` times has `n` times the capacity: dependence
between the letters of the input block does not help. -/
theorem capacity_block [Nonempty X] {W : Matrix X Y ℝ} (hW : IsChannel W) (n : ℕ) :
    capacity (block W n) = n * capacity W := by
  sorry

/-- **The coding theorem.** Below the capacity one can transmit reliably: for `R < C` and `δ > 0`,
for all large `n` there is a code of at least `exp (n * R)` messages, sent as blocks of `n` letters,
in which every message is decoded wrongly with probability at most `δ`. -/
theorem exists_code [Nonempty X] {W : Matrix X Y ℝ} (hW : IsChannel W) {R : ℝ}
    (hR : R < capacity W) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ (M : ℕ) (c : Fin M → Fin n → X) (g : (Fin n → Y) → Fin M),
      Real.exp (n * R) ≤ M ∧ ∀ m, errorProb (block W n) c g m ≤ δ := by
  sorry

/-- **The strong converse.** Above the capacity the probability of error tends to one: for `R > C`
and `δ > 0`, for all large `n`, in every code of at least `exp (n * R)` messages, sent as blocks of
`n` letters, the average probability of a wrong decoding is at least `1 - δ`. With `exists_code`,
for every `0 < ε < 1` the greatest number of messages of an average probability of error at most `ε`
is `exp (n * (C + o(1)))`. -/
theorem strong_converse [Nonempty X] {W : Matrix X Y ℝ} (hW : IsChannel W) {R : ℝ}
    (hR : capacity W < R) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (M : ℕ) (c : Fin M → Fin n → X) (g : (Fin n → Y) → Fin M),
      Real.exp (n * R) ≤ M → 1 - δ ≤ (∑ m, errorProb (block W n) c g m) / M := by
  sorry

open Classical in
/-- **Almost all codes are good.** Let the law `P` of the input attain the capacity `C`, and let
`R < C`. Choose the letters of a code of `⌈exp (n * R)⌉` blocks of length `n` independently with the
law `P`. The probability that no decoder has an average probability of error at most `δ` tends to
zero. -/
theorem tendsto_random_code {W : Matrix X Y ℝ} (hW : IsChannel W) {P : X → ℝ} (hP : IsLaw P)
    (hPC : mutualInfo P W = capacity W) {R : ℝ} (hR : R < capacity W) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ ∑ c : Fin ⌈Real.exp (n * R)⌉₊ → Fin n → X with
      ∀ g : (Fin n → Y) → Fin ⌈Real.exp (n * R)⌉₊,
        δ < (∑ m, errorProb (block W n) c g m) / ⌈Real.exp (n * R)⌉₊,
      ∏ m, ∏ k, P (c m k)) atTop (𝓝 0) := by
  sorry

end MemorylessCapacityChallenge
