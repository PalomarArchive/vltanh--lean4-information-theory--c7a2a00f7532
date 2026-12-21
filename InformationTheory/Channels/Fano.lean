module

public import InformationTheory.Channels.HiddenMarkov
public import InformationTheory.Channels.MemorylessProduct
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! # Fano's inequality, letter by letter

Let a block `x` of `n` letters of an alphabet of `m` letters be estimated by `g(w)` from a chance
variable `w`, with `n e` letters wrong on average. Then the conditional entropy of `x` given `w` is
at most `n (h(e) + e log (m - 1))`, `h` the binary entropy (Fano 1952; Cover and Thomas, *Elements
of Information Theory*, Section 2.10). Proof by Gibbs' inequality against the law under which, given
the estimate, each letter is right with probability `1 - e` and each of the `m - 1` wrong letters
has probability `e / (m - 1)`, independently.

## Main results

* `InformationTheory.condEntropy_le_fano`
-/

@[expose] public section

open Finset Real

namespace InformationTheory

variable {W X : Type*} [Fintype W] [Fintype X] [DecidableEq X]

/-- The reference law of a letter given its estimate `b`: `1 - e` for `b`, `e / (m - 1)` for each
other letter. -/
private noncomputable def fanoLetter (e : ℝ) (b a : X) : ℝ :=
  if a = b then 1 - e else e / (Fintype.card X - 1)

private theorem fanoLetter_nonneg {e : ℝ} (he₀ : 0 ≤ e) (he₁ : e ≤ 1) (b a : X) :
    0 ≤ fanoLetter e b a := by
  unfold fanoLetter
  split_ifs
  · linarith
  · rcases Nat.lt_or_ge (Fintype.card X) 1 with h | h
    · have : Fintype.card X = 0 := by omega
      exact ((Fintype.card_eq_zero_iff.mp this).false b).elim
    · have : (1 : ℝ) ≤ Fintype.card X := by exact_mod_cast h
      exact div_nonneg he₀ (by linarith)

private theorem sum_fanoLetter {e : ℝ} (hm : 2 ≤ Fintype.card X ∨ e = 0) (b : X) :
    ∑ a, fanoLetter e b a = 1 := by
  unfold fanoLetter
  rw [sum_ite, filter_eq' univ b, ite_eq_left (mem_univ b), sum_singleton, sum_const]
  have hc : (univ.filter fun a ↦ ¬ a = b).card = Fintype.card X - 1 := by
    rw [filter_ne' univ b, card_erase_of_mem (mem_univ b), card_univ]
  rw [hc, nsmul_eq_mul]
  rcases hm with hm | rfl
  · have h1 : (1 : ℕ) ≤ Fintype.card X := by omega
    rw [Nat.cast_sub h1, Nat.cast_one]
    have : (Fintype.card X : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ Fintype.card X := by exact_mod_cast hm
      linarith
    field_simp
    ring
  · simp

/-- **Fano's inequality, letter by letter.** For a joint law `p` of a chance variable `w` and a block
`x` of `n` letters, and an estimate `g w` of `x` that has `n e` wrong letters on average, the
conditional entropy of `x` given `w` is at most `n (h(e) + e log (m - 1))`, `m` the number of
letters. -/
theorem condEntropy_le_fano {n : ℕ} {p : W × (Fin n → X) → ℝ}
    (hp : (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1) (g : W → Fin n → X) {e : ℝ}
    (he : ∑ a, p a * (#{k | g a.1 k ≠ a.2 k} : ℝ) = n * e) :
    condEntropy p ≤ n * (binEntropy e + e * Real.log (Fintype.card X - 1)) := by
  sorry

end InformationTheory
