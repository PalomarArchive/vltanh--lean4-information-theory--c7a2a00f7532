module

public import InformationTheory.Entropy.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Shannon's characterization of the entropy

A measure of choice is a family `H n : (Fin n → ℝ) → ℝ` of functions of the probability vectors of
each length. Shannon (1948) asks of it three properties:

1. `H n` is continuous on the probability vectors;
2. `A(n) = H(1/n, …, 1/n)` is an increasing function of `n`;
3. if a choice is broken down into two successive choices, the original `H` is the weighted sum of
   the individual values of `H` (`InformationTheory.SatisfiesGrouping`);

and proves that the only such `H` are `H = -K ∑ pᵢ log pᵢ` with a constant `K > 0`.

The grouping property is stated for a first choice among `n` possibilities with probabilities
`pᵢ`, followed, when the `i`-th occurs, by a choice among `mᵢ` possibilities with probabilities
`qᵢⱼ`; the `∑ mᵢ` outcomes are listed group by group (`finSigmaFinEquiv`). The property says
nothing about other orderings of the outcomes: invariance under relabelling is not assumed.

## Main definitions

* `InformationTheory.SatisfiesGrouping H`

## Main results

* `InformationTheory.eq_neg_mul_sum_log_of_satisfiesGrouping`: the characterization.
* `InformationTheory.satisfiesGrouping_neg_mul_sum_log`: the converse, that `-K ∑ pᵢ log pᵢ` has
  the three properties.
-/

@[expose] public section

open Real Finset

namespace InformationTheory

/-- The grouping property of a measure of choice `H`: a choice among `n` possibilities with
probabilities `pᵢ`, followed, when the `i`-th occurs, by a choice among `mᵢ` possibilities with
probabilities `qᵢⱼ`, is a choice among `∑ mᵢ` possibilities with probabilities `pᵢ qᵢⱼ`, listed
group by group, and its `H` is `H(p) + ∑ᵢ pᵢ H(qᵢ)`. -/
def SatisfiesGrouping (H : (n : ℕ) → (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℕ) (p : Fin n → ℝ) (q : (i : Fin n) → Fin (m i) → ℝ),
    (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → (∀ i j, 0 ≤ q i j) → (∀ i, ∑ j, q i j = 1) →
      H (∑ i, m i) (fun k ↦ p (finSigmaFinEquiv.symm k).1 *
          q (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2) =
        H n p + ∑ i, p i * H (m i) (q i)

/-- **Shannon's characterization of the entropy.** If `H` is continuous on the probability vectors,
`A(n) = H(1/n, …, 1/n)` is strictly increasing in `n ≥ 1`, and `H` has the grouping property, then
`H = -K ∑ pᵢ log pᵢ` on the probability vectors of every length, for a constant `K > 0`
(Shannon 1948). -/
theorem eq_neg_mul_sum_log_of_satisfiesGrouping (H : (n : ℕ) → (Fin n → ℝ) → ℝ)
    (hcont : ∀ n, ContinuousOn (H n) {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1})
    (hmono : StrictMono fun n : ℕ ↦ H (n + 1) fun _ ↦ 1 / ((n : ℝ) + 1))
    (hgroup : SatisfiesGrouping H) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (p : Fin n → ℝ), (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
      H n p = -K * ∑ i, p i * log (p i) := by
  sorry

/-- For every `K > 0`, `H = -K ∑ pᵢ log pᵢ` is continuous, increasing on the uniform laws, and has
the grouping property. -/
theorem satisfiesGrouping_neg_mul_sum_log {K : ℝ} (hK : 0 < K) :
    (∀ n, ContinuousOn (fun p : Fin n → ℝ ↦ -K * ∑ i, p i * log (p i))
        {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}) ∧
      StrictMono (fun n : ℕ ↦
        -K * ∑ _i : Fin (n + 1), 1 / ((n : ℝ) + 1) * log (1 / ((n : ℝ) + 1))) ∧
      SatisfiesGrouping fun _ p ↦ -K * ∑ i, p i * log (p i) := by
  sorry

end InformationTheory
