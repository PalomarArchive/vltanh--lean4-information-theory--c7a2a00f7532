module

public import InformationTheory.Channels.Basic
public import InformationTheory.Channels.BlockSource

/-! # Block codes for a noisy channel

A finite-state source `F` of letters `A` is sent over a finite-state channel with inputs `X` and
outputs `Y`. A block code sends each block of `k` letters as a block of `n` inputs (`enc`) and
decodes each block of `n` outputs into a block of `k` letters (`dec`). The message is sent as `b`
successive blocks, the source starting with the law `μ` of its state and the channel in the state
`α`, or with the law `ρ` of its state. The frequency of errors is the expected fraction of the `b k`
letters decoded wrongly; the equivocation is the conditional entropy of the `b k` letters of the
message when the received signal is known, per letter.

## Main definitions

* `InformationTheory.BlockCode A X Y k n`
* `BlockCode.messageLaw`, `BlockCode.errorFreq`, `BlockCode.equivocation`,
  `BlockCode.errorFreqFrom`, `BlockCode.equivocationFrom`

## Main results

* `BlockCode.messageLaw_isProb`, `BlockCode.equivocationFrom_le_log_card`
-/

@[expose] public section

open Finset

namespace InformationTheory

/-- A block code from `k` letters to `n` symbols: a block of `k` letters of the source is sent as
the block `enc` of `n` inputs of the channel, and a block of `n` outputs is decoded as the block
`dec` of `k` letters. -/
structure BlockCode (A X Y : Type*) (k n : ℕ) where
  /-- The encoder. -/
  enc : (Fin k → A) → Fin n → X
  /-- The decoder. -/
  dec : (Fin n → Y) → Fin k → A

namespace BlockCode

variable {S E Q A X Y : Type*} [Fintype S] [Fintype E] [Fintype Q] [Fintype A] [Fintype X]
  [Fintype Y] [DecidableEq S] [DecidableEq A] {k n : ℕ}

/-- The joint law of the message (`b` blocks of `k` letters) and of the received signal (`b` blocks
of `n` symbols), when the finite-state source `F` starts with the law `μ` of its state, each block
is sent by `c` and the channel starts in the state `α`. -/
noncomputable def messageLaw (c : BlockCode A X Y k n) (ch : FiniteStateChannel Q X Y)
    (F : FiniteStateSource S E A) (μ : S → ℝ) (α : Q) (b : ℕ) :
    (Fin b → Fin k → A) × (Fin b → Fin n → Y) → ℝ :=
  fun wy ↦ F.letterLaw μ (flattenBlocks wy.1) *
    ch.blockProb α (flattenBlocks fun j ↦ c.enc (wy.1 j)) (flattenBlocks wy.2)

/-- The frequency of errors of the code over `b` blocks: the expected fraction of the `b k` letters
of the message that are decoded wrongly. -/
noncomputable def errorFreq (c : BlockCode A X Y k n) (ch : FiniteStateChannel Q X Y)
    (F : FiniteStateSource S E A) (μ : S → ℝ) (α : Q) (b : ℕ) : ℝ :=
  ∑ wy, c.messageLaw ch F μ α b wy *
    ((#{p : Fin b × Fin k | c.dec (wy.2 p.1) p.2 ≠ wy.1 p.1 p.2} : ℕ) : ℝ) / (b * k)

/-- The equivocation of the code over `b` blocks: the conditional entropy of the message when the
received signal is known, per letter. -/
noncomputable def equivocation (c : BlockCode A X Y k n) (ch : FiniteStateChannel Q X Y)
    (F : FiniteStateSource S E A) (μ : S → ℝ) (α : Q) (b : ℕ) : ℝ :=
  condEntropy (swapDist (c.messageLaw ch F μ α b)) / (b * k)

/-- The frequency of errors of the code over `b` blocks, the initial state of the channel having
the law `ρ`. -/
noncomputable def errorFreqFrom (c : BlockCode A X Y k n) (ch : FiniteStateChannel Q X Y)
    (F : FiniteStateSource S E A) (μ : S → ℝ) (ρ : Q → ℝ) (b : ℕ) : ℝ :=
  ∑ α, ρ α * c.errorFreq ch F μ α b

/-- The equivocation of the code over `b` blocks, per letter, the initial state of the channel
having the law `ρ`. -/
noncomputable def equivocationFrom (c : BlockCode A X Y k n) (ch : FiniteStateChannel Q X Y)
    (F : FiniteStateSource S E A) (μ : S → ℝ) (ρ : Q → ℝ) (b : ℕ) : ℝ :=
  condEntropy (swapDist fun wy ↦ ∑ α, ρ α * c.messageLaw ch F μ α b wy) / (b * k)

omit [Fintype X] in
/-- The message and the received signal have a probability law. -/
theorem messageLaw_isProb (c : BlockCode A X Y k n) (ch : FiniteStateChannel Q X Y)
    (F : FiniteStateSource S E A) {μ : S → ℝ} (hμ : (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1) (α : Q)
    (b : ℕ) :
    (∀ wy, 0 ≤ c.messageLaw ch F μ α b wy) ∧ ∑ wy, c.messageLaw ch F μ α b wy = 1 := by
  have hlaw := fun N ↦ F.hmmKernel.law_isProb hμ N
  simp_rw [← F.letterLaw_eq_law] at hlaw
  refine ⟨fun wy ↦ mul_nonneg ((hlaw _).1 _) (ch.blockProb_nonneg _ _ _), ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [messageLaw, ← mul_sum]
  calc ∑ w : Fin b → Fin k → A, F.letterLaw μ (flattenBlocks w) *
        ∑ y : Fin b → Fin n → Y,
          ch.blockProb α (flattenBlocks fun j ↦ c.enc (w j)) (flattenBlocks y)
      = ∑ w : Fin b → Fin k → A, F.letterLaw μ (flattenBlocks w) := sum_congr rfl fun w _ ↦ by
        rw [sum_comp_flattenBlocks (fun y ↦ ch.blockProb α (flattenBlocks fun j ↦ c.enc (w j)) y),
          ch.sum_blockProb, mul_one]
    _ = 1 := by rw [sum_comp_flattenBlocks (fun x ↦ F.letterLaw μ x)]; exact (hlaw _).2

omit [Fintype X] in
/-- The equivocation per letter is at most `log |A|`. -/
theorem equivocationFrom_le_log_card (c : BlockCode A X Y k n) (ch : FiniteStateChannel Q X Y)
    (F : FiniteStateSource S E A) {μ : S → ℝ} (hμ : (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1) {ρ : Q → ℝ}
    (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) (b : ℕ) :
    c.equivocationFrom ch F μ ρ b ≤ Real.log (Fintype.card A) := by
  have hm := fun α ↦ c.messageLaw_isProb ch F hμ α b
  have hq : (∀ wy, 0 ≤ ∑ α, ρ α * c.messageLaw ch F μ α b wy) ∧
      ∑ wy, ∑ α, ρ α * c.messageLaw ch F μ α b wy = 1 := by
    refine ⟨fun wy ↦ sum_nonneg fun α _ ↦ mul_nonneg (hρ.1 α) ((hm α).1 wy), ?_⟩
    rw [Finset.sum_comm]
    simp_rw [← mul_sum, (hm _).2, mul_one]
    exact hρ.2
  have h1 := mutualInfo_nonneg hq
  have h2 := (entropy_le_log_card (marginalFst_isProb hq)).1
  rw [mutualInfo] at h1
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h2
  have hA : 0 ≤ Real.log (Fintype.card A) := Real.log_natCast_nonneg _
  rw [equivocationFrom]
  rcases Nat.eq_zero_or_pos (b * k) with h0 | h0
  · have : (b : ℝ) * k = 0 := by exact_mod_cast h0
    rw [this, div_zero]
    exact hA
  · have h0' : (0 : ℝ) < b * k := by exact_mod_cast h0
    rw [div_le_iff₀ h0']
    nlinarith

end BlockCode

end InformationTheory
