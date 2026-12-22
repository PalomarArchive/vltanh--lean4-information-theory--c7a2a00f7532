module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Matrix.Block

/-!
# The definitions of the entry `MemorylessCapacity`

The mutual information of the input and the output of a memoryless channel, its capacity, the
channel on blocks and the probability of error of a code, stated with Mathlib alone.
`palomar/MemorylessCapacity/Challenge.lean` holds a copy of the marked block, kept in sync by
`scripts/sync_challenge_defs.py`; `palomar/MemorylessCapacity/Solution.lean` relates these
definitions to those of the library.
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
