module

public import InformationTheory.Sources.StationaryLaw
public import InformationTheory.Sources.Unifilar

/-! # Sums over the words of a unifilar source

Means of functions of the first `N` letters of a unifilar source: they are computed letter by
letter, by conditioning on the first letter, and for a stationary law `π` of the states the mean of
a sum of functions of the successive states and letters is `N` times the mean for one letter.

## Main results

* `InformationTheory.WordSum.sum_probFrom_mul_succ`: conditioning on the first letter.
* `InformationTheory.WordSum.isProb_wordProb`: the words of `N` letters have total probability one.
* `InformationTheory.WordSum.sum_mul_next`: the state after a letter has the stationary law.
* `InformationTheory.WordSum.sum_wordProb_mul_sum`: the mean of a sum over the letters.
-/

@[expose] public section

open Finset

namespace InformationTheory

namespace WordSum

variable {S A : Type*} [Fintype S] [Fintype A] (src : UnifilarSource S A)

omit [Fintype S] in
theorem probFrom_nonneg (s : S) (w : List A) : 0 ≤ src.probFrom s w := by
  induction w generalizing s with
  | nil => exact zero_le_one
  | cons a w ih => exact mul_nonneg (src.prob_nonneg s a) (ih _)

omit [Fintype S] in
/-- A mean over the first `N + 1` letters, by conditioning on the first letter. -/
theorem sum_probFrom_mul_succ (s : S) {N : ℕ} (F : List A → ℝ) :
    ∑ w : Fin (N + 1) → A, src.probFrom s (List.ofFn w) * F (List.ofFn w) =
      ∑ a, src.prob s a *
        ∑ w : Fin N → A, src.probFrom (src.next s a) (List.ofFn w) * F (a :: List.ofFn w) := by
  rw [sum_block_cons]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun w _ ↦ ?_
  simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, UnifilarSource.probFrom, mul_assoc]

omit [Fintype S] in
theorem sum_probFrom (s : S) (N : ℕ) : ∑ w : Fin N → A, src.probFrom s (List.ofFn w) = 1 := by
  induction N generalizing s with
  | zero => simp [UnifilarSource.probFrom]
  | succ N ih =>
    have h := sum_probFrom_mul_succ src s (N := N) fun _ ↦ 1
    simp only [mul_one, ih, src.sum_prob] at h
    exact h

theorem sum_wordProb_mul (μ : S → ℝ) {N : ℕ} (F : (Fin N → A) → ℝ) :
    ∑ w, src.wordProb μ w * F w = ∑ s, μ s * ∑ w, src.probFrom s (List.ofFn w) * F w := by
  simp only [UnifilarSource.wordProb, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-- The words of `N` letters have nonnegative probabilities of sum one. -/
theorem isProb_wordProb {μ : S → ℝ} (hμ : (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1) (N : ℕ) :
    (∀ w : Fin N → A, 0 ≤ src.wordProb μ w) ∧ ∑ w : Fin N → A, src.wordProb μ w = 1 := by
  refine ⟨fun w ↦ sum_nonneg fun s _ ↦ mul_nonneg (hμ.1 s) (probFrom_nonneg src s _), ?_⟩
  have h := sum_wordProb_mul src μ (N := N) fun _ ↦ 1
  simpa [sum_probFrom, hμ.2] using h

theorem exists_ne_zero_of_wordProb_ne_zero {μ : S → ℝ} {N : ℕ} {w : Fin N → A}
    (h : src.wordProb μ w ≠ 0) : ∃ s, μ s ≠ 0 ∧ src.probFrom s (List.ofFn w) ≠ 0 := by
  obtain ⟨s, -, hs⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨s, left_ne_zero_of_mul hs, right_ne_zero_of_mul hs⟩

/-- `N G_N` is the entropy of the words of `N` letters. -/
theorem entropy_wordProb {μ : S → ℝ} (hμ : (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1) (N : ℕ) :
    entropy (fun w : Fin N → A ↦ src.wordProb μ w) = N * src.blockEntropy μ N := by
  rcases N.eq_zero_or_pos with rfl | hN
  · have h := (isProb_wordProb src hμ 0).2
    rw [Fintype.sum_unique] at h
    simp [entropy, h]
  · rw [UnifilarSource.blockEntropy, mul_div_cancel₀]
    positivity

variable [DecidableEq S]

/-- With a stationary law of the states, the state after a letter has the same law. -/
theorem sum_mul_next {π : S → ℝ} (hπ : MarkovChain.IsStationary src.stateMatrix π) (f : S → ℝ) :
    ∑ s, π s * ∑ a, src.prob s a * f (src.next s a) = ∑ s, π s * f s := by
  have h1 : ∀ t, ∑ s, π s * src.stateMatrix s t = π t := fun t ↦ by
    simpa [Matrix.vecMul, dotProduct] using congrFun hπ.2.2 t
  have h2 : ∀ s, ∑ a, src.prob s a * f (src.next s a) = ∑ t, src.stateMatrix s t * f t := by
    intro s
    simp only [UnifilarSource.stateMatrix, sum_mul, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun a _ ↦ ?_
    simp [ite_mul]
  simp only [h2, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [← h1 t, sum_mul]
  exact sum_congr rfl fun s _ ↦ by ring

/-- With a stationary law, the mean of an additive function of the letters is `N` times its mean for
one letter. -/
theorem sum_wordProb_mul_sum {π : S → ℝ} (hπ : MarkovChain.IsStationary src.stateMatrix π)
    (d : A → ℝ) (N : ℕ) :
    ∑ w : Fin N → A, src.wordProb π w * ((List.ofFn w).map d).sum =
      N * ∑ s, π s * ∑ a, src.prob s a * d a := by
  simp only [sum_wordProb_mul src π fun w : Fin N → A ↦ ((List.ofFn w).map d).sum]
  induction N with
  | zero => simp
  | succ N ih =>
    have h : ∀ s, ∑ w : Fin (N + 1) → A, src.probFrom s (List.ofFn w) * ((List.ofFn w).map d).sum =
        ∑ a, src.prob s a * d a + ∑ a, src.prob s a *
          ∑ w : Fin N → A, src.probFrom (src.next s a) (List.ofFn w) *
            ((List.ofFn w).map d).sum := fun s ↦ by
      rw [sum_probFrom_mul_succ src s fun l ↦ (l.map d).sum, ← sum_add_distrib]
      refine sum_congr rfl fun a _ ↦ ?_
      simp only [List.map_cons, List.sum_cons, mul_add, sum_add_distrib, ← sum_mul, sum_probFrom,
        one_mul]
    simp only [h, mul_add, sum_add_distrib]
    rw [sum_mul_next src hπ fun t ↦ ∑ w : Fin N → A, src.probFrom t (List.ofFn w) *
      ((List.ofFn w).map d).sum, ih]
    push_cast
    ring

end WordSum

end InformationTheory
