module

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! # Numerical representation of an ordering of systems

A criterion of fidelity orders the systems of transmission: of two systems, either the first has
higher fidelity, or the second, or they have equal fidelity, a total preorder on the joint laws. A
total preorder need not be represented by a real function: the lexicographic order of the plane is
not, since a representation would give each first coordinate a nonempty open interval of values,
the intervals pairwise disjoint, and the reals contain no uncountable family of disjoint nonempty
open intervals. A total preorder on a second countable space whose upper and lower sets are closed
has a continuous real representation (Debreu 1954, 1964). The joint laws carry the topology of
convergence in distribution, which is second countable when the signals take values in a second
countable metrizable space (the Lévy–Prokhorov metric is separable).

## Main statements

* `InformationTheory.not_exists_lex_representation`
* `InformationTheory.exists_continuous_representation`: Debreu's theorem.
* `InformationTheory.secondCountableTopology_probabilityMeasure`
-/

@[expose] public section

open MeasureTheory Topology

namespace InformationTheory

/-- The lexicographic order of the plane has no representation by a real function. -/
theorem not_exists_lex_representation :
    ¬ ∃ v : ℝ × ℝ → ℝ, ∀ a b : ℝ × ℝ, (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)) ↔ v a ≤ v b := by
  sorry

/-- **Debreu's theorem** (Debreu 1954, 1964). On a second countable topological space, a total
preorder whose upper and lower sets are closed is represented by a continuous real function. Proof:
Debreu's open gap lemma applied to the values of a representation on a countable dense family of
the order. -/
theorem exists_continuous_representation {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] (r : X → X → Prop) (htot : ∀ a b, r a b ∨ r b a)
    (htrans : ∀ a b c, r a b → r b c → r a c)
    (hclosed : ∀ a, IsClosed {b | r b a} ∧ IsClosed {b | r a b}) :
    ∃ v : X → ℝ, Continuous v ∧ ∀ a b, r a b ↔ v a ≤ v b := by
  sorry

/-- The topology of convergence in distribution on the probability measures of a second countable
metrizable Borel space is second countable. Proof: the Lévy–Prokhorov metric makes it a separable
metric space, the finite combinations with rational weights of Dirac masses at the points of a
countable dense set being dense. -/
theorem secondCountableTopology_probabilityMeasure (X : Type*) [TopologicalSpace X]
    [SecondCountableTopology X] [TopologicalSpace.PseudoMetrizableSpace X] [MeasurableSpace X]
    [BorelSpace X] : SecondCountableTopology (ProbabilityMeasure X) := by
  sorry

end InformationTheory
