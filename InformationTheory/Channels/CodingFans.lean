module

public import InformationTheory.Channels.HiddenMarkov
public import InformationTheory.Sources.TypicalSet

/-! # The fans of the reasonable causes

Let `J N` be the joint law of `N` inputs `x` and `N` outputs `y` of a channel, and let the inputs,
the outputs and the pairs be equipartitioned, at the entropies `Hx`, `Hy` and `Hxy` per symbol. For
large `N` (Shannon 1948, Section 13, items 1 to 3):

1. the inputs fall into a high probability group, of about `e^{N Hx}` members, each of probability
   about `e^{-N Hx}`, and a rest of small total probability;
2. so do the outputs, with `e^{N Hy}` members in the high probability group;
3. each high probability output `y` could be produced by at most about `e^{N (Hxy - Hy)}` high
   probability inputs, its reasonable causes (`causeFan`); the probability of all other cases is
   small. The exponent `Hxy - Hy` is the equivocation `H_y(x)`.

A fan has therefore a probability of at most about `e^{-N (Hx + Hy - Hxy)}` among the inputs, where
`Hx + Hy - Hxy` is the rate of transmission.

## Main definitions

* `InformationTheory.causeFan J Hx Hy Hxy δ N y`

## Main results

* `InformationTheory.card_causeFan_le`, `InformationTheory.sum_causeFan_le`
* `InformationTheory.tendsto_sum_notMem_causeFan`
-/

@[expose] public section

open Filter Topology Finset

namespace InformationTheory

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The joint law of the blocks as a law of the sequences of pairs of letters. -/
def jointWordLaw (J : (N : ℕ) → (Fin N → X) × (Fin N → Y) → ℝ) (N : ℕ) (w : Fin N → X × Y) : ℝ :=
  J N (fun k ↦ (w k).1, fun k ↦ (w k).2)

open Classical in
/-- The reasonable causes of the output `y`: the high probability inputs `x` such that `y` is a high
probability output and `(x, y)` a high probability pair. -/
noncomputable def causeFan (J : (N : ℕ) → (Fin N → X) × (Fin N → Y) → ℝ) (Hx Hy Hxy δ : ℝ) (N : ℕ)
    (y : Fin N → Y) : Finset (Fin N → X) :=
  {x | x ∈ typicalSet (fun N ↦ marginalFst (J N)) Hx δ N ∧
    y ∈ typicalSet (fun N ↦ marginalSnd (J N)) Hy δ N ∧
      (fun k ↦ (x k, y k)) ∈ typicalSet (jointWordLaw J) Hxy δ N}

variable {J : (N : ℕ) → (Fin N → X) × (Fin N → Y) → ℝ} {Hx Hy Hxy δ : ℝ} {N : ℕ}

theorem mem_causeFan {x : Fin N → X} {y : Fin N → Y} :
    x ∈ causeFan J Hx Hy Hxy δ N y ↔ x ∈ typicalSet (fun N ↦ marginalFst (J N)) Hx δ N ∧
      y ∈ typicalSet (fun N ↦ marginalSnd (J N)) Hy δ N ∧
        (fun k ↦ (x k, y k)) ∈ typicalSet (jointWordLaw J) Hxy δ N := by
  simp [causeFan]

theorem causeFan_subset (y : Fin N → Y) :
    causeFan J Hx Hy Hxy δ N y ⊆ typicalSet (fun N ↦ marginalFst (J N)) Hx δ N :=
  fun _ hx ↦ (mem_causeFan.1 hx).1

/-- **Each output has at most `e^{N (Hxy - Hy + 2δ)}` reasonable causes**: their probabilities
together with `y` are at least `e^{-N (Hxy + δ)}` each, and sum to the probability of `y`, at most
`e^{-N (Hy - δ)}` for a high probability output. -/
theorem card_causeFan_le (hJ : ∀ xy, 0 ≤ J N xy) (hN : 0 < N) (y : Fin N → Y) :
    (#(causeFan J Hx Hy Hxy δ N y) : ℝ) ≤ Real.exp (N * (Hxy - Hy + 2 * δ)) := by
  rcases (causeFan J Hx Hy Hxy δ N y).eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
  · rw [h0]
    simp only [card_empty, Nat.cast_zero]
    exact (Real.exp_pos _).le
  have hy := (mem_causeFan.1 hx₀).2.1
  have h1 := card_nsmul_le_sum (causeFan J Hx Hy Hxy δ N y) (fun x ↦ J N (x, y))
    (Real.exp (-(N * (Hxy + δ)))) fun x hx ↦
      (exp_lt_of_mem_typicalSet hN (mem_causeFan.1 hx).2.2).1.le
  have h2 : ∑ x ∈ causeFan J Hx Hy Hxy δ N y, J N (x, y) ≤ marginalSnd (J N) y :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ ↦ hJ _
  have h3 := (exp_lt_of_mem_typicalSet hN hy).2.le
  rw [nsmul_eq_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h1
  calc _ ≤ marginalSnd (J N) y * Real.exp (N * (Hxy + δ)) :=
        h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
    _ ≤ Real.exp (-(N * (Hy - δ))) * Real.exp (N * (Hxy + δ)) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- **The probability of a fan among the inputs** is at most `e^{-N (Hx + Hy - Hxy - 3δ)}`. -/
theorem sum_causeFan_le (hJ : ∀ xy, 0 ≤ J N xy) (hN : 0 < N) (y : Fin N → Y) :
    ∑ x ∈ causeFan J Hx Hy Hxy δ N y, marginalFst (J N) x ≤
      Real.exp (-(N * (Hx + Hy - Hxy - 3 * δ))) := by
  calc _ ≤ #(causeFan J Hx Hy Hxy δ N y) • Real.exp (-(N * (Hx - δ))) :=
        sum_le_card_nsmul _ _ _ fun x hx ↦
          (exp_lt_of_mem_typicalSet hN (causeFan_subset y hx)).2.le
    _ ≤ Real.exp (N * (Hxy - Hy + 2 * δ)) * Real.exp (-(N * (Hx - δ))) := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (card_causeFan_le hJ hN y) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

open Classical in
/-- **The probability of all other cases is small**: the probability that the input is not among the
reasonable causes of its output tends to zero, when the inputs, the outputs and the pairs are
equipartitioned. -/
theorem tendsto_sum_notMem_causeFan (hJ : ∀ N xy, 0 ≤ J N xy)
    (h1 : IsEquipartitioned (fun N ↦ marginalFst (J N)) Hx)
    (h2 : IsEquipartitioned (fun N ↦ marginalSnd (J N)) Hy)
    (h3 : IsEquipartitioned (jointWordLaw J) Hxy) (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ ∑ xy with xy.1 ∉ causeFan J Hx Hy Hxy δ N xy.2, J N xy) atTop (𝓝 0) := by
  have hsum := ((h1 δ hδ).add (h2 δ hδ)).add (h3 δ hδ)
  rw [add_zero, add_zero] at hsum
  refine squeeze_zero (fun N ↦ sum_nonneg fun xy _ ↦ hJ N xy) (fun N ↦ ?_) hsum
  have e1 : ∑ x with x ∉ typicalSet (fun N ↦ marginalFst (J N)) Hx δ N, marginalFst (J N) x =
      ∑ xy : (Fin N → X) × (Fin N → Y),
        if xy.1 ∉ typicalSet (fun N ↦ marginalFst (J N)) Hx δ N then J N xy else 0 := by
    rw [sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp [marginalFst]
  have e2 : ∑ y with y ∉ typicalSet (fun N ↦ marginalSnd (J N)) Hy δ N, marginalSnd (J N) y =
      ∑ xy : (Fin N → X) × (Fin N → Y),
        if xy.2 ∉ typicalSet (fun N ↦ marginalSnd (J N)) Hy δ N then J N xy else 0 := by
    rw [sum_filter, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun y _ ↦ ?_
    split_ifs <;> simp [marginalSnd]
  have e3 : ∑ w with w ∉ typicalSet (jointWordLaw J) Hxy δ N, jointWordLaw J N w =
      ∑ xy : (Fin N → X) × (Fin N → Y),
        if (fun k ↦ (xy.1 k, xy.2 k)) ∉ typicalSet (jointWordLaw J) Hxy δ N then J N xy else 0 := by
    rw [sum_filter, ← (Equiv.arrowProdEquivProdArrow (Fin N) (fun _ ↦ X) (fun _ ↦ Y)).symm.sum_comp]
    rfl
  refine le_trans ?_ (add_le_add (add_le_add e1.ge e2.ge) (le_of_eq (e3.symm.trans (by congr!))))
  rw [sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun xy _ ↦ ?_
  have h0 := hJ N xy
  by_cases hF : xy.1 ∈ causeFan J Hx Hy Hxy δ N xy.2
  · rw [ite_eq_right (not_not.2 hF)]
    split_ifs <;> linarith
  · rw [ite_eq_left hF]
    rw [mem_causeFan] at hF
    by_cases a1 : xy.1 ∈ typicalSet (fun N ↦ marginalFst (J N)) Hx δ N
    · by_cases a2 : xy.2 ∈ typicalSet (fun N ↦ marginalSnd (J N)) Hy δ N
      · have a3 : (fun k ↦ (xy.1 k, xy.2 k)) ∉ typicalSet (jointWordLaw J) Hxy δ N :=
          fun h ↦ hF ⟨a1, a2, h⟩
        rw [ite_eq_left a3]
        split_ifs
        linarith
      · rw [ite_eq_left a2]
        split_ifs <;> linarith
    · rw [ite_eq_left a1]
      split_ifs <;> linarith

end InformationTheory
