module

public import InformationTheory.Channels.MemorylessProduct

/-! # Random association of messages and channel inputs

A channel receives the input `x : U` as the output `y : V` with probability `W x y`. A code
associates with each of `M` equally probable messages an input, `c : Fin M → U`. A receiver that
selects the most probable cause decodes correctly with probability `(1/M) ∑_y maxₘ W(c m, y)`.

With each output `y` goes a set `F y` of inputs, the fan of its reasonable causes. The receiver can
only gain on the rule that decodes `y` as the message `m` when `c m` is in the fan of `y` and no
other message is. When the inputs of the messages are chosen at random, independently, with the law
`μ`, the average of the probability of error over all codes is therefore at most the probability
that an input is not among the reasonable causes of its output, plus the probability that another
message lies in the fan, at most `(M - 1) β` if every fan has probability at most `β`. This is the
average over a random association of messages and inputs of Shannon (1948).

## Main definitions

* `InformationTheory.codeError W c`

## Main results

* `InformationTheory.codeError_le_of_fan`
* `InformationTheory.sum_law_mul_codeError_le`
-/

@[expose] public section

open Finset

namespace InformationTheory

variable {U V : Type*} [Fintype U] [Fintype V]

/-- The probability that the receiver that selects the most probable cause errs, the messages
`m : Fin M` being equally probable and sent as the inputs `c m`. -/
noncomputable def codeError (W : U → V → ℝ) {M : ℕ} (c : Fin M → U) : ℝ :=
  1 - (∑ y, ⨆ m, W (c m) y) / M

omit [Fintype U] in
/-- The probability of error of a code is nonnegative. -/
theorem codeError_nonneg {W : U → V → ℝ} (hW₀ : ∀ x y, 0 ≤ W x y) (hW : ∀ x, ∑ y, W x y = 1)
    {M : ℕ} (c : Fin M → U) : 0 ≤ codeError W c := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [codeError]
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  rw [codeError, sub_nonneg, div_le_one hM']
  calc _ ≤ ∑ y, ∑ m, W (c m) y := sum_le_sum fun y _ ↦ ciSup_le fun m ↦
        single_le_sum (f := fun m ↦ W (c m) y) (fun m _ ↦ hW₀ _ _) (mem_univ m)
    _ = M := by
        rw [sum_comm]
        simp [hW]

omit [Fintype U] in
open Classical in
/-- The probability of error of a code is at most the mean over the messages of the probability that
the input is not in the fan of the output, or that the input of another message is. -/
theorem codeError_le_of_fan {W : U → V → ℝ} (hW₀ : ∀ x y, 0 ≤ W x y) (hW : ∀ x, ∑ y, W x y = 1)
    (F : V → Finset U) {M : ℕ} (hM : 0 < M) (c : Fin M → U) :
    codeError W c ≤ (∑ m, (∑ y with c m ∉ F y, W (c m) y +
      ∑ m' ∈ univ.erase m, ∑ y, W (c m) y * if c m' ∈ F y then 1 else 0)) / M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  -- the messages decoded by the rule of the fan
  let good : Fin M → V → Prop := fun m y ↦ c m ∈ F y ∧ ∀ m' ≠ m, c m' ∉ F y
  have h1 : ∀ y, ∑ m, (if good m y then W (c m) y else 0) ≤ ⨆ m, W (c m) y := fun y ↦ by
    by_cases h : ∃ m, good m y
    · obtain ⟨m, hm⟩ := h
      rw [sum_eq_single m]
      · rw [ite_eq_left hm]
        exact le_ciSup (f := fun m ↦ W (c m) y) (Set.finite_range _).bddAbove m
      · intro m' _ hne
        exact ite_eq_right fun h ↦ hm.2 m' hne h.1
      · simp
    · rw [sum_eq_zero fun m _ ↦ ite_eq_right fun hm ↦ h ⟨m, hm⟩]
      exact Real.iSup_nonneg fun m ↦ hW₀ _ _
  have h2 : ∀ m, 1 - ∑ y, (if good m y then W (c m) y else 0) ≤ ∑ y with c m ∉ F y, W (c m) y +
      ∑ m' ∈ univ.erase m, ∑ y, W (c m) y * if c m' ∈ F y then 1 else 0 := fun m ↦ by
    conv_lhs => rw [← hW (c m), ← sum_sub_distrib]
    rw [sum_filter, sum_comm, ← sum_add_distrib]
    refine sum_le_sum fun y _ ↦ ?_
    have hnn : ∀ m' ∈ univ.erase m, 0 ≤ W (c m) y * if c m' ∈ F y then (1 : ℝ) else 0 :=
      fun m' _ ↦ mul_nonneg (hW₀ _ _) (by split_ifs <;> simp)
    have hs := sum_nonneg hnn
    by_cases hF : c m ∈ F y
    · by_cases hg : good m y
      · simpa [hg, hF] using hs
      · obtain ⟨m', hm', hF'⟩ : ∃ m' ≠ m, c m' ∈ F y := by
          by_contra! hne
          exact hg ⟨hF, hne⟩
        have := single_le_sum hnn (mem_erase.2 ⟨hm', mem_univ m'⟩)
        simp only [hF', ite_true, mul_one] at this
        simpa [hg, hF] using this
    · have hg : ¬ good m y := fun h ↦ hF h.1
      simpa [hg, hF] using hs
  have h3 : (M : ℝ) - ∑ y, ⨆ m, W (c m) y ≤ ∑ m, (1 - ∑ y, if good m y then W (c m) y else 0) := by
    rw [sum_sub_distrib, sum_comm]
    have := sum_le_sum fun y (_ : y ∈ univ) ↦ h1 y
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    linarith
  rw [codeError, le_div_iff₀ hM', sub_mul, div_mul_cancel₀ _ hM'.ne', one_mul]
  exact h3.trans (sum_le_sum fun m _ ↦ h2 m)

open Classical in
/-- **The average over a random association of messages and inputs** (Shannon 1948). If the inputs
of the `M` messages are chosen independently with the law `μ`, and the fan `F y` of every output has
probability at most `β` under `μ`, the average of the probability of error is at most the
probability that an input is not in the fan of its output, plus `(M - 1) β`. -/
theorem sum_law_mul_codeError_le {W : U → V → ℝ} (hW₀ : ∀ x y, 0 ≤ W x y)
    (hW : ∀ x, ∑ y, W x y = 1) {μ : U → ℝ} (hμ₀ : ∀ x, 0 ≤ μ x) (hμ : ∑ x, μ x = 1)
    (F : V → Finset U) {β : ℝ} (hβ : ∀ y, ∑ x ∈ F y, μ x ≤ β) {M : ℕ} (hM : 0 < M) :
    ∑ c : Fin M → U, (∏ m, μ (c m)) * codeError W c ≤
      ∑ x, μ x * ∑ y with x ∉ F y, W x y + (M - 1) * β := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hμ' : ∀ _ : Fin M, ∑ x, μ x = 1 := fun _ ↦ hμ
  calc _ ≤ ∑ c : Fin M → U, (∏ m, μ (c m)) * ((∑ m, (∑ y with c m ∉ F y, W (c m) y +
        ∑ m' ∈ univ.erase m, ∑ y, W (c m) y * if c m' ∈ F y then 1 else 0)) / M) :=
        sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (codeError_le_of_fan hW₀ hW F hM c)
          (prod_nonneg fun m _ ↦ hμ₀ _)
    _ = (∑ m : Fin M, (∑ c : Fin M → U, (∏ m, μ (c m)) * ∑ y with c m ∉ F y, W (c m) y +
        ∑ m' ∈ univ.erase m, ∑ y, ∑ c : Fin M → U, (∏ m, μ (c m)) *
          (W (c m) y * if c m' ∈ F y then 1 else 0))) / M := by
        simp only [mul_div_assoc', ← sum_div]
        congr 1
        simp only [mul_sum, mul_add]
        rw [sum_comm]
        refine sum_congr rfl fun m _ ↦ ?_
        rw [sum_add_distrib]
        congr 1
        rw [sum_comm]
        exact sum_congr rfl fun m' _ ↦ sum_comm
    _ ≤ (∑ _m : Fin M, (∑ x, μ x * ∑ y with x ∉ F y, W x y + (M - 1) * β)) / M := by
        refine div_le_div_of_nonneg_right (sum_le_sum fun m _ ↦ ?_) hM'.le
        refine add_le_add (sum_prod_law_mul_apply hμ' m
          fun x ↦ ∑ y with x ∉ F y, W x y).le ?_
        have hb : ∀ m' ∈ univ.erase m, ∑ y, ∑ c : Fin M → U, (∏ m, μ (c m)) *
            (W (c m) y * if c m' ∈ F y then 1 else 0) ≤ β := fun m' hm' ↦ by
          calc _ = ∑ y, (∑ x, μ x * W x y) * ∑ x ∈ F y, μ x := by
                refine sum_congr rfl fun y _ ↦ ?_
                rw [sum_prod_law_mul_apply_apply hμ' (ne_of_mem_erase hm').symm
                  (fun x ↦ W x y) (fun x ↦ if x ∈ F y then 1 else 0)]
                simp
            _ ≤ ∑ y, (∑ x, μ x * W x y) * β := sum_le_sum fun y _ ↦
                mul_le_mul_of_nonneg_left (hβ y)
                  (sum_nonneg fun x _ ↦ mul_nonneg (hμ₀ x) (hW₀ x y))
            _ = β := by
                rw [← sum_mul, sum_comm]
                simp [← mul_sum, hW, hμ]
        refine (sum_le_sum hb).trans ?_
        rw [sum_const, card_erase_of_mem (mem_univ m), card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_sub hM, Nat.cast_one]
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ hM'.ne']

end InformationTheory
