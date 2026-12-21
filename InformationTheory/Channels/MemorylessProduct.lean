module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-! # Independent letters

A block `w : ι → α` whose letters are independent, the letter `w k` having the law `p k`, has the
probability `∏ₖ pₖ(wₖ)`. This file has the means of functions of one or two letters, of a sum
`∑ₖ fₖ(wₖ)`, and the weak law of large numbers for such sums in the form of Chebyshev's inequality:
if each `fₖ` has a variance at most `V`, the sum differs from its mean by `|ι| ε` or more with
probability at most `V / (|ι| ε²)`. The letters need not have the same law.

## Main results

* `InformationTheory.sum_prod_apply`, `InformationTheory.sum_prod_law`,
  `InformationTheory.sum_prod_law_mul_apply`, `InformationTheory.sum_prod_law_mul_apply_apply`,
  `InformationTheory.sum_prod_law_mul_sum`
* `InformationTheory.sum_prod_law_deviation_le`: Chebyshev's inequality.
-/

@[expose] public section

open Finset

namespace InformationTheory

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- The sum over the blocks of a product over the letters is the product of the sums. -/
theorem sum_prod_apply (f : ι → α → ℝ) : ∑ w : ι → α, ∏ k, f k (w k) = ∏ k, ∑ a, f k a := by
  have h := (Finset.prod_univ_sum (fun _ : ι ↦ (univ : Finset α)) f).symm
  rwa [Fintype.piFinset_univ] at h

/-- The probabilities of the blocks of independent letters sum to one. -/
theorem sum_prod_law {p : ι → α → ℝ} (hp : ∀ k, ∑ a, p k a = 1) :
    ∑ w : ι → α, ∏ k, p k (w k) = 1 := by
  simp [sum_prod_apply, hp]

/-- The mean of a function of the letter `k`. -/
theorem sum_prod_law_mul_apply {p : ι → α → ℝ} (hp : ∀ k, ∑ a, p k a = 1) (k : ι) (f : α → ℝ) :
    ∑ w : ι → α, (∏ j, p j (w j)) * f (w k) = ∑ a, p k a * f a := by
  have h := sum_prod_apply (fun j a ↦ p j a * if j = k then f a else 1)
  simp only [prod_mul_distrib, prod_ite_eq', mem_univ, ite_true] at h
  rw [h, ← mul_prod_erase univ _ (mem_univ k), prod_eq_one, mul_one]
  · simp
  · intro j hj
    simp [ne_of_mem_erase hj, hp]

/-- The mean of a product of functions of two different letters is the product of the means. -/
theorem sum_prod_law_mul_apply_apply {p : ι → α → ℝ} (hp : ∀ k, ∑ a, p k a = 1) {k l : ι}
    (hkl : k ≠ l) (f g : α → ℝ) :
    ∑ w : ι → α, (∏ j, p j (w j)) * (f (w k) * g (w l)) =
      (∑ a, p k a * f a) * ∑ a, p l a * g a := by
  have h := sum_prod_apply
    (fun j a ↦ p j a * ((if j = k then f a else 1) * if j = l then g a else 1))
  simp only [prod_mul_distrib, prod_ite_eq', mem_univ, ite_true] at h
  rw [h, ← mul_prod_erase univ _ (mem_univ k),
    ← mul_prod_erase (univ.erase k) _ (mem_erase.2 ⟨hkl.symm, mem_univ l⟩), prod_eq_one, mul_one]
  · simp [hkl, hkl.symm]
  · intro j hj
    simp only [mem_erase, mem_univ, and_true] at hj
    simp [hj.1, hj.2, hp]

/-- The mean of the sum `∑ₖ fₖ(wₖ)` is the sum of the means. -/
theorem sum_prod_law_mul_sum {p : ι → α → ℝ} (hp : ∀ k, ∑ a, p k a = 1) (f : ι → α → ℝ) :
    ∑ w : ι → α, (∏ j, p j (w j)) * ∑ k, f k (w k) = ∑ k, ∑ a, p k a * f k a := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ ↦ sum_prod_law_mul_apply hp k (f k)

/-- **The weak law of large numbers** for independent letters, not necessarily of the same law, by
Chebyshev's inequality: if each `fₖ` has the mean `mₖ` and a variance at most `V`, then
`∑ₖ fₖ(wₖ)` differs from `∑ₖ mₖ` by at least `|ι| ε` with probability at most `V / (|ι| ε²)`. -/
theorem sum_prod_law_deviation_le [Nonempty ι] {p : ι → α → ℝ} (hp₀ : ∀ k a, 0 ≤ p k a)
    (hp : ∀ k, ∑ a, p k a = 1) (f : ι → α → ℝ) {m : ι → ℝ} (hm : ∀ k, ∑ a, p k a * f k a = m k)
    {V : ℝ} (hV : ∀ k, ∑ a, p k a * (f k a - m k) ^ 2 ≤ V) {ε : ℝ} (hε : 0 < ε) :
    ∑ w : ι → α with Fintype.card ι * ε ≤ |∑ k, f k (w k) - ∑ k, m k|, ∏ k, p k (w k) ≤
      V / (Fintype.card ι * ε ^ 2) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h0 : ∀ k, ∑ a, p k a * (f k a - m k) = 0 := fun k ↦ by
    simp [mul_sub, sum_sub_distrib, hm, ← sum_mul, hp]
  have hsq : ∑ w : ι → α, (∏ j, p j (w j)) * (∑ k, f k (w k) - ∑ k, m k) ^ 2 ≤
      Fintype.card ι * V := by
    have h1 : ∀ w : ι → α, (∏ j, p j (w j)) * (∑ k, f k (w k) - ∑ k, m k) ^ 2 =
        ∑ k, ∑ l, (∏ j, p j (w j)) * ((f k (w k) - m k) * (f l (w l) - m l)) := fun w ↦ by
      rw [← sum_sub_distrib, sq, sum_mul_sum, mul_sum]
      exact sum_congr rfl fun k _ ↦ mul_sum _ _ _
    simp only [h1]
    rw [sum_comm]
    calc _ ≤ ∑ _k : ι, V := by
          refine sum_le_sum fun k _ ↦ ?_
          rw [sum_comm, ← add_sum_erase univ _ (mem_univ k),
            sum_eq_zero (s := univ.erase k), add_zero]
          · have := sum_prod_law_mul_apply hp k fun a ↦ (f k a - m k) * (f k a - m k)
            rw [this]
            simpa only [sq] using hV k
          · intro l hl
            rw [sum_prod_law_mul_apply_apply hp (ne_of_mem_erase hl).symm
              (fun a ↦ f k a - m k) (fun a ↦ f l a - m l), h0, zero_mul]
      _ = _ := by simp
  have hP : ∀ w : ι → α, 0 ≤ ∏ j, p j (w j) := fun w ↦ prod_nonneg fun j _ ↦ hp₀ j _
  rw [le_div_iff₀ (by positivity)]
  have h2 : ∑ w : ι → α with Fintype.card ι * ε ≤ |∑ k, f k (w k) - ∑ k, m k|,
      (∏ k, p k (w k)) * (Fintype.card ι * ε) ^ 2 ≤ Fintype.card ι * V := by
    refine le_trans (sum_le_sum fun w hw ↦ ?_) ((sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) fun w _ _ ↦ mul_nonneg (hP w) (sq_nonneg _)).trans hsq)
    refine mul_le_mul_of_nonneg_left ?_ (hP w)
    rw [← sq_abs (∑ k, f k (w k) - ∑ k, m k)]
    exact pow_le_pow_left₀ (by positivity) (mem_filter.1 hw).2 2
  rw [← sum_mul] at h2
  refine le_of_mul_le_mul_left (le_of_eq_of_le ?_ h2) hn
  ring

end InformationTheory
