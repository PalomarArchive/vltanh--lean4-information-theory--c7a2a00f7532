module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Lattice.Nat

/-! # The number of most probable outcomes that accumulate a given probability

Arrange the outcomes of a finite law `p` in order of decreasing probability, by an enumeration
`e : Fin |α| ≃ α` with `p ∘ e` antitone. `numToAccumulate p e q` is the number of outcomes that must
be taken, starting with the most probable, to accumulate a total probability `q`. It does not
depend on how outcomes of equal probability are ordered: it is the least size of a set of outcomes
of total probability at least `q` (`numToAccumulate_eq_sInf_card`).

## Main definitions

* `InformationTheory.numToAccumulate p e q`
-/

@[expose] public section

open Finset

namespace InformationTheory

variable {α : Type*} [Fintype α]

/-- With the outcomes arranged by `e` (in order of decreasing probability when `p ∘ e` is
antitone), the number of them that must be taken, starting with the first, to accumulate a total
probability at least `q`: the least `k` with `q ≤ ∑_{m < k} p (e m)` (zero if there is none). -/
noncomputable def numToAccumulate (p : α → ℝ) (e : Fin (Fintype.card α) ≃ α) (q : ℝ) : ℕ :=
  sInf {k : ℕ | q ≤ ∑ m : Fin (Fintype.card α) with m.val < k, p (e m)}

/-- The outcomes can be arranged in order of decreasing probability. -/
theorem exists_antitone_equiv (p : α → ℝ) : ∃ e : Fin (Fintype.card α) ≃ α, Antitone (p ∘ e) := by
  sorry

/-- The number of most probable outcomes needed to accumulate the probability `q` is the least size
of a set of outcomes of total probability at least `q`. -/
theorem numToAccumulate_eq_sInf_card (p : α → ℝ) {e : Fin (Fintype.card α) ≃ α}
    (he : Antitone (p ∘ e)) (q : ℝ) :
    numToAccumulate p e q = sInf {k : ℕ | ∃ s : Finset α, s.card = k ∧ q ≤ ∑ a ∈ s, p a} := by
  sorry

end InformationTheory
