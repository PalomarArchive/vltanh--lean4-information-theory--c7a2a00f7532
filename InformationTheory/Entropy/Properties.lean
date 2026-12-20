module

public import InformationTheory.Entropy.Basic
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix

/-! # Properties of the entropy of a finite distribution

For a probability vector `p` on a finite type `α`:

* `H(p) = 0` exactly when one outcome has probability one, and `H(p) > 0` otherwise;
* `H(p) ≤ log |α|`, with equality exactly for the uniform law;
* any change toward equalization of two probabilities increases `H`, and so does any doubly
  stochastic averaging `p' = A p`, unless `p'` is a rearrangement of `p`.

For a joint distribution `p` of two chance variables `x` and `y`:

* `H(x, y) ≤ H(x) + H(y)`, with equality exactly when `x` and `y` are independent;
* `H_x(y) = H(x, y) - H(x)`;
* `H_x(y) ≤ H(y)`, with equality exactly when `x` and `y` are independent.

These properties are due to Shannon (1948); see Cover and Thomas, *Elements of Information Theory*,
Chapter 2.

## Main definitions

* `InformationTheory.entropyMap p f`: the entropy of `f(x)` when `x` has the law `p`.
-/

@[expose] public section

open Real Finset

namespace InformationTheory

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The entropy of the chance variable `f x` when `x` has the law `p`: the entropy of the law
`b ↦ ∑_{f a = b} p a` on the finite set of values of `f`. -/
noncomputable def entropyMap {γ : Type*} [DecidableEq γ] (p : α → ℝ) (f : α → γ) : ℝ :=
  ∑ c ∈ univ.image f, negMulLog (∑ a with f a = c, p a)

/-- `H = 0` if and only if all the probabilities but one are zero, this one having the value
unity. -/
theorem entropy_eq_zero_iff {p : α → ℝ} (hp : (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1) :
    entropy p = 0 ↔ ∃ a, p a = 1 ∧ ∀ b, b ≠ a → p b = 0 := by
  sorry

/-- If no outcome is certain, the entropy is positive. -/
theorem entropy_pos {p : α → ℝ} (hp : (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1)
    (h : ¬ ∃ a, p a = 1 ∧ ∀ b, b ≠ a → p b = 0) : 0 < entropy p := by
  sorry

/-- The entropy is at most `log |α|`, with equality exactly for the uniform law. -/
theorem entropy_le_log_card {p : α → ℝ} (hp : (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1) :
    entropy p ≤ log (Fintype.card α) ∧
      (entropy p = log (Fintype.card α) ↔ ∀ a, p a = 1 / Fintype.card α) := by
  sorry

/-- The entropy of the uniform law on `α` is `log |α|`. -/
theorem entropy_uniform [Nonempty α] :
    entropy (fun _ : α ↦ 1 / (Fintype.card α : ℝ)) = log (Fintype.card α) := by
  sorry

/-- **Subadditivity.** `H(x, y) ≤ H(x) + H(y)`, with equality exactly when `x` and `y` are
independent. -/
theorem entropy_le_entropy_marginalFst_add {p : α × β → ℝ}
    (hp : (∀ ab, 0 ≤ p ab) ∧ ∑ ab, p ab = 1) :
    entropy p ≤ entropy (marginalFst p) + entropy (marginalSnd p) ∧
      (entropy p = entropy (marginalFst p) + entropy (marginalSnd p) ↔
        ∀ a b, p (a, b) = marginalFst p a * marginalSnd p b) := by
  sorry

/-- Moving an amount `δ` of probability from `b` to `a`, where `p a < p b` and `0 < δ < p b - p a`,
so that the two probabilities become more nearly equal, strictly increases the entropy. -/
theorem entropy_lt_entropy_update [DecidableEq α] {p : α → ℝ}
    (hp : (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1) {a b : α} (hab : a ≠ b) (hlt : p a < p b) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ < p b - p a) :
    entropy p < entropy (Function.update (Function.update p a (p a + δ)) b (p b - δ)) := by
  sorry

/-- A doubly stochastic averaging `p'ᵢ = ∑ⱼ aᵢⱼ pⱼ` does not decrease the entropy, and leaves it
unchanged exactly when `p'` is a rearrangement of `p`. -/
theorem entropy_le_entropy_mulVec [DecidableEq α] {p : α → ℝ}
    (hp : (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1) {A : Matrix α α ℝ}
    (hA : A ∈ doublyStochastic ℝ α) :
    entropy p ≤ entropy (A.mulVec p) ∧
      (entropy (A.mulVec p) = entropy p ↔ ∃ σ : Equiv.Perm α, A.mulVec p = p ∘ σ) := by
  sorry

/-- **Chain rule.** `H_x(y) = H(x, y) - H(x)`. -/
theorem condEntropy_eq_entropy_sub {p : α × β → ℝ} (hp : ∀ ab, 0 ≤ p ab) :
    condEntropy p = entropy p - entropy (marginalFst p) := by
  sorry

/-- **Conditioning does not increase entropy.** `H_x(y) ≤ H(y)`, with equality exactly when `x`
and `y` are independent. -/
theorem condEntropy_le_entropy_marginalSnd {p : α × β → ℝ}
    (hp : (∀ ab, 0 ≤ p ab) ∧ ∑ ab, p ab = 1) :
    condEntropy p ≤ entropy (marginalSnd p) ∧
      (condEntropy p = entropy (marginalSnd p) ↔
        ∀ a b, p (a, b) = marginalFst p a * marginalSnd p b) := by
  sorry

end InformationTheory
