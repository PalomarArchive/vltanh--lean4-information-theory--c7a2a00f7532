module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import InformationTheory.Sources.StationaryLaw

/-! # Discrete noisy channels

A discrete channel with a finite number of states has a finite set of states `Q`, an input alphabet
`X` and an output alphabet `Y`. When it is in the state `α` and the symbol `i` is sent, the symbol
`j` is received and the channel is left in the state `β` with probability `p_{α,i}(β, j)`. The
noise acts on successive symbols independently when there is one state only: the channel is then
memoryless, and it is described by the probabilities `p_i(j)` that the symbol `i` is received as
`j`, a row-stochastic matrix.

Blocks of `N` symbols are maps `Fin N → X`. The probability that the channel, started in the
state `α`, receives the block `x` as the block `y` is the sum over the sequences of states
`α = α₀, α₁, …, α_N` of `∏ₖ p_{αₖ, xₖ}(αₖ₊₁, yₖ)`. The part of the sequences with `α_N = β` is the
probability that the channel receives `x` as `y` and is left in the state `β`, in which it receives
the next block.

A finite-state channel is indecomposable when the influence of its initial state on its present
state dies out, uniformly in the inputs: for every `ε > 0` there is `N₀` such that for every block
`x` of `N ≥ N₀` inputs, the probabilities of the state reached after `x` from two initial states
differ by at most `ε` (Gallager, *Information Theory and Reliable Communication*, 1968,
Section 4.6; the notion is due to Blackwell, Breiman and Thomasian 1958).

## Main definitions

* `InformationTheory.FiniteStateChannel Q X Y`
* `FiniteStateChannel.outputProbFrom`, `FiniteStateChannel.blockProb`: the probability of a
  received block given a sent block and the initial state.
* `FiniteStateChannel.outputProbTo`: the probability of a received block and of the state after it.
* `FiniteStateChannel.stateProbFrom`: the law of the state reached after a block of inputs.
* `FiniteStateChannel.IsIndecomposable`
* `FiniteStateChannel.IsNoiseless`: the received symbol is the sent symbol.
* `InformationTheory.MemorylessChannel X Y`, `MemorylessChannel.toFiniteStateChannel`,
  `MemorylessChannel.blockProb`.

## Main results

* `FiniteStateChannel.sum_blockProb`: the probabilities of the received blocks sum to one.
* `FiniteStateChannel.outputProbFrom_append`: the channel on two successive blocks.
* `MemorylessChannel.blockProb_toFiniteStateChannel`: a memoryless channel acts on blocks by the
  product of the probabilities of its symbols.
-/

@[expose] public section

open Finset

namespace InformationTheory

/-- A discrete channel with a finite number of states: in the state `α`, the input symbol `i` is
received as the output symbol `j`, and leaves the channel in the state `β`, with probability
`prob α i β j`. -/
structure FiniteStateChannel (Q X Y : Type*) [Fintype Q] [Fintype Y] where
  /-- The probability `p_{α,i}(β, j)`: in the state `α`, the input `i` is received as `j` and the
  channel moves to the state `β`. -/
  prob : Q → X → Q → Y → ℝ
  prob_nonneg : ∀ α i β j, 0 ≤ prob α i β j
  sum_prob : ∀ α i, ∑ β, ∑ j, prob α i β j = 1

/-- A memoryless channel: the input symbol `i` is received as the output symbol `j` with
probability `prob i j`, independently of the other symbols. -/
structure MemorylessChannel (X Y : Type*) [Fintype Y] where
  /-- The probability `p_i(j)` that the input `i` is received as `j`. -/
  prob : X → Y → ℝ
  prob_nonneg : ∀ i j, 0 ≤ prob i j
  sum_prob : ∀ i, ∑ j, prob i j = 1

namespace FiniteStateChannel

variable {Q X Y : Type*} [Fintype Q] [Fintype Y]

/-- The probability that the channel, started in the state `α`, receives the inputs `x` as the
outputs `y`; zero if the lengths differ. -/
noncomputable def outputProbFrom (ch : FiniteStateChannel Q X Y) : Q → List X → List Y → ℝ
  | _, [], [] => 1
  | α, i :: x, j :: y => ∑ β, ch.prob α i β j * ch.outputProbFrom β x y
  | _, [], _ :: _ => 0
  | _, _ :: _, [] => 0

/-- The probability that the channel, started in the state `α`, receives the block `x` of `N`
inputs as the block `y` of `N` outputs. -/
noncomputable def blockProb (ch : FiniteStateChannel Q X Y) (α : Q) {N : ℕ} (x : Fin N → X)
    (y : Fin N → Y) : ℝ :=
  ch.outputProbFrom α (List.ofFn x) (List.ofFn y)

theorem outputProbFrom_nonneg (ch : FiniteStateChannel Q X Y) (α : Q) (x : List X)
    (y : List Y) : 0 ≤ ch.outputProbFrom α x y := by
  induction x generalizing α y with
  | nil => cases y <;> simp [outputProbFrom]
  | cons i x ih =>
    cases y with
    | nil => simp [outputProbFrom]
    | cons j y =>
      simp only [outputProbFrom]
      exact Finset.sum_nonneg fun β _ ↦ mul_nonneg (ch.prob_nonneg _ _ _ _) (ih _ _)

theorem blockProb_nonneg (ch : FiniteStateChannel Q X Y) (α : Q) {N : ℕ} (x : Fin N → X)
    (y : Fin N → Y) : 0 ≤ ch.blockProb α x y :=
  ch.outputProbFrom_nonneg α _ _

theorem blockProb_cons (ch : FiniteStateChannel Q X Y) (α : Q) {N : ℕ} (i : X) (x : Fin N → X)
    (j : Y) (y : Fin N → Y) :
    ch.blockProb α (Fin.cons i x : Fin (N + 1) → X) (Fin.cons j y : Fin (N + 1) → Y) =
      ∑ β, ch.prob α i β j * ch.blockProb β x y := by
  simp [blockProb, List.ofFn_succ, outputProbFrom]

/-- The probabilities of the blocks received for a given block sent sum to one. -/
theorem sum_blockProb (ch : FiniteStateChannel Q X Y) (α : Q) {N : ℕ} (x : Fin N → X) :
    ∑ y, ch.blockProb α x y = 1 := by
  induction N generalizing α with
  | zero => simp [blockProb, outputProbFrom]
  | succ N ih =>
    rw [sum_block_cons]
    have hx : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
    rw [hx]
    simp only [blockProb_cons]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (γ := Fin N → Y), ← Finset.mul_sum, ih, mul_one]
    rw [Finset.sum_comm]
    exact ch.sum_prob α (x 0)

variable [DecidableEq Q]

/-- The probability that the channel, started in the state `α`, receives the inputs `x` as the
outputs `y` and is then in the state `β`; zero if the lengths differ. -/
noncomputable def outputProbTo (ch : FiniteStateChannel Q X Y) : Q → List X → List Y → Q → ℝ
  | α, [], [], β => if α = β then 1 else 0
  | α, i :: x, j :: y, β => ∑ γ, ch.prob α i γ j * ch.outputProbTo γ x y β
  | _, [], _ :: _, _ => 0
  | _, _ :: _, [], _ => 0

theorem outputProbTo_nonneg (ch : FiniteStateChannel Q X Y) (α : Q) (x : List X) (y : List Y)
    (β : Q) : 0 ≤ ch.outputProbTo α x y β := by
  induction x generalizing α y with
  | nil =>
    cases y with
    | nil => simp only [outputProbTo]; split_ifs <;> norm_num
    | cons j y => simp [outputProbTo]
  | cons i x ih =>
    cases y with
    | nil => simp [outputProbTo]
    | cons j y => exact sum_nonneg fun γ _ ↦ mul_nonneg (ch.prob_nonneg _ _ _ _) (ih _ _)

/-- The channel on two successive blocks: the second starts in the state where the first ends. -/
theorem outputProbFrom_append (ch : FiniteStateChannel Q X Y) (α : Q) (x x' : List X)
    (y y' : List Y) (h : x.length = y.length) :
    ch.outputProbFrom α (x ++ x') (y ++ y') =
      ∑ β, ch.outputProbTo α x y β * ch.outputProbFrom β x' y' := by
  induction x generalizing α y with
  | nil =>
    cases y with
    | nil => simp [outputProbTo]
    | cons j y => simp at h
  | cons i x ih =>
    cases y with
    | nil => simp at h
    | cons j y =>
      simp only [List.length_cons, add_left_inj] at h
      simp only [List.cons_append, outputProbFrom, outputProbTo, ih _ _ h, mul_sum, sum_mul]
      rw [Finset.sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-- The probability of the outputs `y` is the sum over the states in which they can leave the
channel. -/
theorem outputProbFrom_eq_sum_outputProbTo (ch : FiniteStateChannel Q X Y) (α : Q) (x : List X)
    (y : List Y) (h : x.length = y.length) :
    ch.outputProbFrom α x y = ∑ β, ch.outputProbTo α x y β := by
  simpa [outputProbFrom] using ch.outputProbFrom_append α x [] y [] h

/-- The probability that the channel, started in the state `α`, is in the state `β` after the
inputs `x`, whatever the outputs. -/
noncomputable def stateProbFrom (ch : FiniteStateChannel Q X Y) : Q → List X → Q → ℝ
  | α, [], β => if α = β then 1 else 0
  | α, i :: x, β => ∑ α', (∑ j, ch.prob α i α' j) * ch.stateProbFrom α' x β

/-- The channel is indecomposable: for every `ε > 0` there is `N₀` such that, for every block `x`
of `N ≥ N₀` inputs and all states `α, α', β`, the probabilities of being in `β` after `x` from the
initial states `α` and `α'` differ by at most `ε` (Gallager 1968, (4.6.26)). -/
def IsIndecomposable (ch : FiniteStateChannel Q X Y) : Prop :=
  ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (x : Fin N → X) (α α' β : Q),
    |ch.stateProbFrom α (List.ofFn x) β - ch.stateProbFrom α' (List.ofFn x) β| ≤ ε

end FiniteStateChannel

/-- A channel whose output alphabet is its input alphabet is noiseless if every symbol is received
as it is sent, in every state. -/
def FiniteStateChannel.IsNoiseless {Q X : Type*} [Fintype Q] [Fintype X]
    (ch : FiniteStateChannel Q X X) : Prop :=
  ∀ α i β j, j ≠ i → ch.prob α i β j = 0

/-- A noiseless channel receives every block as it is sent. -/
theorem FiniteStateChannel.IsNoiseless.blockProb_eq_zero {Q X : Type*} [Fintype Q] [Fintype X]
    {ch : FiniteStateChannel Q X X} (hch : ch.IsNoiseless) (α : Q) {N : ℕ} {x y : Fin N → X}
    (hxy : y ≠ x) : ch.blockProb α x y = 0 := by
  induction N generalizing α with
  | zero => exact absurd (Subsingleton.elim y x) hxy
  | succ N ih =>
    rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, blockProb_cons]
    by_cases h0 : y 0 = x 0
    · have ht : Fin.tail y ≠ Fin.tail x := fun ht ↦ hxy (by
        rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, h0, ht])
      simp [ih _ ht]
    · simp [hch α (x 0) _ (y 0) h0]

namespace MemorylessChannel

variable {X Y : Type*} [Fintype Y]

/-- A memoryless channel as a finite-state channel with one state. -/
def toFiniteStateChannel (ch : MemorylessChannel X Y) : FiniteStateChannel Unit X Y where
  prob _ i _ j := ch.prob i j
  prob_nonneg _ i _ j := ch.prob_nonneg i j
  sum_prob _ i := by simpa using ch.sum_prob i

/-- The probability that the block `x` is received as the block `y`: `∏ₖ p_{xₖ}(yₖ)`. -/
def blockProb (ch : MemorylessChannel X Y) {N : ℕ} (x : Fin N → X) (y : Fin N → Y) : ℝ :=
  ∏ k, ch.prob (x k) (y k)

/-- The memoryless channel, seen as a finite-state channel, acts on blocks by the product of the
probabilities of its symbols. -/
theorem blockProb_toFiniteStateChannel (ch : MemorylessChannel X Y) {N : ℕ} (x : Fin N → X)
    (y : Fin N → Y) : ch.toFiniteStateChannel.blockProb () x y = ch.blockProb x y := by
  induction N with
  | zero => simp [FiniteStateChannel.blockProb, FiniteStateChannel.outputProbFrom, blockProb]
  | succ N ih =>
    have hx : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
    have hy : y = Fin.cons (y 0) (Fin.tail y) := (Fin.cons_self_tail y).symm
    rw [hx, hy, FiniteStateChannel.blockProb_cons]
    simp only [Fintype.univ_unit, Finset.sum_singleton, ih]
    simp [blockProb, Fin.prod_univ_succ, toFiniteStateChannel, Fin.tail]

end MemorylessChannel

end InformationTheory
