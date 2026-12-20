module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # The entropy of a finite distribution

For a vector of probabilities `p : α → ℝ` on a finite type, the entropy is
`H(p) = -∑ pᵢ log pᵢ = ∑ negMulLog (pᵢ)`, in natural units; dividing by `log b` gives the units of
base `b` (bits for `b = 2`). For a joint distribution `p : α × β → ℝ` of two chance variables `x`
and `y`:

* `marginalFst p`, `marginalSnd p`: the distributions of `x` and of `y`;
* `condEntropy p = -∑ p(i, j) log (p(i, j) / ∑ⱼ' p(i, j'))`: the entropy of `y` when `x` is known,
  the average over `i` of the entropy of the conditional law of `y` given `x = i`;
* `mutualInfo p = H(x) - H_y(x)`: the rate of transmission when `x` is sent and `y` received.

## Main definitions

* `InformationTheory.entropy`
* `InformationTheory.marginalFst`, `InformationTheory.marginalSnd`
* `InformationTheory.condEntropy`
* `InformationTheory.mutualInfo`
-/

@[expose] public section

open Real Finset

namespace InformationTheory

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The entropy `-∑ pᵢ log pᵢ` of a vector of probabilities, in natural units. -/
noncomputable def entropy (p : α → ℝ) : ℝ :=
  ∑ a, negMulLog (p a)

/-- The distribution of the first coordinate of a joint distribution. -/
def marginalFst (p : α × β → ℝ) : α → ℝ :=
  fun a ↦ ∑ b, p (a, b)

/-- The distribution of the second coordinate of a joint distribution. -/
def marginalSnd (p : α × β → ℝ) : β → ℝ :=
  fun b ↦ ∑ a, p (a, b)

/-- The conditional entropy of the second coordinate given the first,
`-∑ p(i, j) log pᵢ(j)` with `pᵢ(j) = p(i, j) / ∑ⱼ' p(i, j')`. -/
noncomputable def condEntropy (p : α × β → ℝ) : ℝ :=
  -∑ ab, p ab * log (p ab / marginalFst p ab.1)

/-- The joint distribution with its coordinates exchanged. -/
def swapDist (p : α × β → ℝ) : β × α → ℝ :=
  fun ba ↦ p ba.swap

/-- The mutual information of a joint distribution of `(x, y)`: `H(x) - H_y(x)`, the entropy of
`x` less its conditional entropy when `y` is known. -/
noncomputable def mutualInfo (p : α × β → ℝ) : ℝ :=
  entropy (marginalFst p) - condEntropy (swapDist p)

end InformationTheory
