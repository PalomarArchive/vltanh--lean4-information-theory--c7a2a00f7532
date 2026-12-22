module

public import InformationTheory.Coding.BlockCode

/-! # Codes of short blocks into a channel without noise

Let `C` be the capacity of a channel with constraints, and let a uniquely decodable code send a
block `b` of probability `p b` as a signal of duration `T b`. The entropy of the blocks is at most
`C` times the mean duration, and there is equality exactly when the probabilities match the
durations, `p b = e ^ (-C T b)` for all the blocks that can occur
(`ConstrainedChannel.BlockCode.entropy_eq_mul_meanDuration_iff`).

The durations of the signals of a channel are a discrete set, so a probability `p₀` that is not
`e ^ (-C T)` for the duration `T` of any signal cannot be matched, nor nearly: there is a constant
`δ > 0` such that every code in which a block of probability `p₀` occurs loses at least `δ`
(`ConstrainedChannel.BlockCode.exists_pos_entropy_add_le`). When every length `N` has a block with
such a probability, the codes of the blocks of at most `N₀` letters have rates bounded away from the
largest rate `C / H` that the codes of all lengths approach
(`ConstrainedChannel.BlockCode.exists_pos_rate_le`).

The proof is by Gibbs's inequality against the weights `e ^ (-C T b)`, whose sum is at most one by
the Kraft-McMillan inequality. The term of the block of probability `p₀` alone gives a loss
`x - p₀ - p₀ log (x / p₀)`, `x = e ^ (-C T b)`, which is positive for `x ≠ p₀` and grows without
bound with the duration, and only finitely many signals have a duration below a given one.

## Main results

* `ConstrainedChannel.BlockCode.entropy_eq_mul_meanDuration_iff`
* `ConstrainedChannel.BlockCode.exists_pos_entropy_add_le`
* `ConstrainedChannel.BlockCode.exists_pos_rate_le`
-/

@[expose] public section

open Filter Topology Finset

namespace InformationTheory

namespace ConstrainedChannel

variable {Q A : Type*} {ch : ConstrainedChannel Q A} {C : ℝ}

/-- The loss `x - p₀ - p₀ log (x / p₀)` of a block of probability `p₀` sent as a signal of duration
`T`, `x = e ^ (-C T)`. -/
private noncomputable def blockLoss (p₀ x : ℝ) : ℝ :=
  x - p₀ - p₀ * Real.log (x / p₀)

private theorem blockLoss_nonneg {p₀ x : ℝ} (hp₀ : 0 < p₀) (hx : 0 < x) : 0 ≤ blockLoss p₀ x := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx hp₀)) hp₀.le
  have h2 : p₀ * (x / p₀ - 1) = x - p₀ := by field_simp
  rw [blockLoss]
  linarith

private theorem blockLoss_pos {p₀ x : ℝ} (hp₀ : 0 < p₀) (hx : 0 < x) (hne : p₀ ≠ x) :
    0 < blockLoss p₀ x := by
  have h1 : x / p₀ ≠ 1 := fun h ↦ hne ((div_eq_one_iff_eq hp₀.ne').1 h).symm
  have h := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hx hp₀) h1) hp₀
  have h2 : p₀ * (x / p₀ - 1) = x - p₀ := by field_simp
  rw [blockLoss]
  linarith

/-- A probability that is not `e ^ (-C T)` for the duration `T` of any signal has a loss bounded
below, the same for all signals. -/
private theorem exists_pos_le_blockLoss [Finite A] (ch : ConstrainedChannel Q A) (hC₀ : 0 < C)
    {p₀ : ℝ} (hp₀ : 0 < p₀) (hne : ∀ w : List A, p₀ ≠ Real.exp (-(C * ch.duration w))) :
    ∃ δ > 0, ∀ w : List A, δ ≤ blockLoss p₀ (Real.exp (-(C * ch.duration w))) := by
  set T₀ : ℝ := (1 + p₀ - p₀ * Real.log p₀) / (p₀ * C) with hT₀
  have hlong : ∀ w : List A, T₀ < ch.duration w →
      1 ≤ blockLoss p₀ (Real.exp (-(C * ch.duration w))) := fun w hw ↦ by
    rw [hT₀, div_lt_iff₀ (mul_pos hp₀ hC₀)] at hw
    have := Real.exp_pos (-(C * ch.duration w))
    rw [blockLoss, Real.log_div this.ne' hp₀.ne', Real.log_exp]
    nlinarith
  rcases {w : List A | ch.duration w ≤ T₀}.eq_empty_or_nonempty with he | he
  · refine ⟨1, one_pos, fun w ↦ hlong w (not_le.1 fun h ↦ ?_)⟩
    exact Set.notMem_empty w (he ▸ h)
  · obtain ⟨w₀, -, hmin⟩ := Set.exists_min_image _
      (fun w ↦ blockLoss p₀ (Real.exp (-(C * ch.duration w)))) (ch.finite_setOf_duration_le T₀) he
    refine ⟨min 1 (blockLoss p₀ (Real.exp (-(C * ch.duration w₀)))),
      lt_min one_pos (blockLoss_pos hp₀ (Real.exp_pos _) (hne w₀)), fun w ↦ ?_⟩
    rcases le_or_gt (ch.duration w) T₀ with h | h
    · exact (min_le_right _ _).trans (hmin w h)
    · exact (min_le_left _ _).trans (hlong w h)

namespace BlockCode

variable [Finite A] [Fintype Q] [DecidableEq Q] {α : Type*} [Fintype α]

section Loss

variable {N : ℕ} {p : (Fin N → α) → ℝ}

/-- The sum of the losses of the blocks is at most `C` times the mean duration less the entropy. -/
private theorem sum_blockLoss_le (hC : ch.HasCapacity C) (hp : (∀ b, 0 ≤ p b) ∧ ∑ b, p b = 1)
    (c : ch.BlockCode p) :
    ∑ b with 0 < p b, blockLoss (p b) (Real.exp (-(C * ch.duration (c.enc b)))) ≤
      C * c.meanDuration - entropy p := by
  cases nonempty_fintype A
  have hK := c.sum_exp_neg_mul_duration_le_one hC
  have hsupp : ∀ f : (Fin N → α) → ℝ, (∀ b, p b = 0 → f b = 0) →
      ∑ b with 0 < p b, f b = ∑ b, f b := fun f hf ↦ by
    refine sum_subset (filter_subset _ _) fun b _ hb ↦ hf b ?_
    simp only [mem_filter, mem_univ, true_and, not_lt] at hb
    exact hb.antisymm (hp.1 b)
  have h1 : ∑ b with 0 < p b, p b = 1 := (hsupp p fun _ h ↦ h).trans hp.2
  have h2 : ∑ b with 0 < p b, (C * (p b * ch.duration (c.enc b)) - Real.negMulLog (p b)) =
      C * c.meanDuration - entropy p := by
    rw [hsupp _ fun b hb ↦ by simp [hb], sum_sub_distrib, ← mul_sum, meanDuration, entropy]
  have h3 : ∀ b ∈ ({b | 0 < p b} : Finset (Fin N → α)),
      blockLoss (p b) (Real.exp (-(C * ch.duration (c.enc b)))) =
        Real.exp (-(C * ch.duration (c.enc b))) - p b +
          (C * (p b * ch.duration (c.enc b)) - Real.negMulLog (p b)) := fun b hb ↦ by
    have hb : 0 < p b := (mem_filter.1 hb).2
    rw [blockLoss, Real.log_div (Real.exp_pos _).ne' hb.ne', Real.log_exp, Real.negMulLog]
    ring
  rw [sum_congr rfl h3, sum_add_distrib, sum_sub_distrib, h1, h2]
  linarith

/-- **Matching of probabilities to durations.** The entropy of the blocks is `C` times the mean
duration of their signals if and only if each block that can occur has the probability
`e ^ (-C T)`, `T` the duration of its signal. -/
theorem entropy_eq_mul_meanDuration_iff (hC : ch.HasCapacity C)
    (hp : (∀ b, 0 ≤ p b) ∧ ∑ b, p b = 1) (c : ch.BlockCode p) :
    entropy p = C * c.meanDuration ↔
      ∀ b, 0 < p b → p b = Real.exp (-(C * ch.duration (c.enc b))) := by
  constructor
  · intro h b hb
    by_contra hne
    have h1 := c.sum_blockLoss_le hC hp
    rw [h, sub_self] at h1
    have h2 := single_le_sum (s := ({b | 0 < p b} : Finset (Fin N → α)))
      (f := fun b ↦ blockLoss (p b) (Real.exp (-(C * ch.duration (c.enc b)))))
      (fun b hb ↦ blockLoss_nonneg (mem_filter.1 hb).2 (Real.exp_pos _))
      (mem_filter.2 ⟨mem_univ b, hb⟩)
    exact absurd (h2.trans h1) (blockLoss_pos hb (Real.exp_pos _) hne).not_ge
  · intro h
    rw [entropy, meanDuration, mul_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    rcases (hp.1 b).eq_or_lt with h0 | h0
    · simp [← h0]
    · rw [Real.negMulLog]
      nth_rw 2 [h b h0]
      rw [Real.log_exp]
      ring

/-- **A probability without a matching duration.** Let `p₀ > 0` be a number that is not
`e ^ (-C T)` for the duration `T` of any signal. There is a constant `δ > 0` such that, whatever the
number of letters of a block and the law of the blocks, for every uniquely decodable code in which
some block has the probability `p₀`, the entropy of the blocks is less than `C` times the mean
duration by at least `δ`. -/
theorem exists_pos_entropy_add_le (hC : ch.HasCapacity C) (hC₀ : 0 < C) {p₀ : ℝ} (hp₀ : 0 < p₀)
    (hne : ∀ w : List A, p₀ ≠ Real.exp (-(C * ch.duration w))) :
    ∃ δ > 0, ∀ {N : ℕ} {p : (Fin N → α) → ℝ}, (∀ b, 0 ≤ p b) ∧ ∑ b, p b = 1 →
      ∀ c : ch.BlockCode p, (∃ b, p b = p₀) → entropy p + δ ≤ C * c.meanDuration := by
  obtain ⟨δ, hδ, h⟩ := ch.exists_pos_le_blockLoss hC₀ hp₀ hne
  refine ⟨δ, hδ, fun {N p} hp c ⟨b, hb⟩ ↦ ?_⟩
  have h2 := single_le_sum (s := ({b | 0 < p b} : Finset (Fin N → α)))
    (f := fun b ↦ blockLoss (p b) (Real.exp (-(C * ch.duration (c.enc b)))))
    (fun b hb ↦ blockLoss_nonneg (mem_filter.1 hb).2 (Real.exp_pos _))
    (mem_filter.2 ⟨mem_univ b, hb ▸ hp₀⟩)
  have h3 := h (c.enc b)
  rw [← hb] at h3
  linarith [c.sum_blockLoss_le hC hp]

end Loss

/-- **Codes of short blocks lose a part of the capacity.** For a stationary family of laws of the
blocks whose entropy per letter tends to `H > 0`, and a channel of capacity `C > 0`, let each length
`N` with `1 ≤ N ≤ N₀` have a block that can occur and whose probability is not `e ^ (-C T)` for the
duration `T` of any signal. Then the rates of the uniquely decodable codes of blocks of at most `N₀`
letters are at most `(1 - δ) C / H`, for a constant `δ > 0`. -/
theorem exists_pos_rate_le {p : (N : ℕ) → (Fin N → α) → ℝ} (hp : IsStationaryLaw p) {H : ℝ}
    (hH : Tendsto (lawBlockEntropy p) atTop (𝓝 H)) (hH₀ : 0 < H) (hC : ch.HasCapacity C)
    (hC₀ : 0 < C) {N₀ : ℕ}
    (hne : ∀ N, 1 ≤ N → N ≤ N₀ →
      ∃ b, 0 < p N b ∧ ∀ w : List A, p N b ≠ Real.exp (-(C * ch.duration w))) :
    ∃ δ > 0, ∀ N ≤ N₀, ∀ c : ch.BlockCode (p N), c.rate ≤ (1 - δ) * (C / H) := by
  -- a constant for each length
  have hone : ∀ N, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ (N ≤ N₀ →
      ∀ c : ch.BlockCode (p N), c.rate ≤ (1 - δ) * (C / H)) := fun N ↦ by
    rcases N.eq_zero_or_pos with rfl | hN
    · refine ⟨1, one_pos, le_rfl, fun _ c ↦ ?_⟩
      simp [rate]
    by_cases hN₀ : N ≤ N₀
    · obtain ⟨b, hb, hw⟩ := hne N hN hN₀
      obtain ⟨δ, hδ, h⟩ := exists_pos_entropy_add_le (α := α) hC hC₀ hb hw
      have hN' : (0 : ℝ) < N := by positivity
      have hNH : 0 < N * H + δ := by positivity
      refine ⟨δ / (N * H + δ), div_pos hδ hNH, ?_, fun _ c ↦ ?_⟩
      · rw [div_le_one hNH]
        nlinarith [mul_pos hN' hH₀]
      have h1 := h ⟨hp.nonneg N, hp.sum_eq_one N⟩ c ⟨b, rfl⟩
      have h2 := mul_le_mul_of_nonneg_left (hp.le_lawBlockEntropy hH hN) hN'.le
      rw [hp.mul_lawBlockEntropy] at h2
      have h3 : N * H + δ ≤ C * c.meanDuration := by linarith
      have hd : 0 < c.meanDuration := pos_of_mul_pos_right (hNH.trans_le h3) hC₀.le
      have h4 : (1 - δ / (N * H + δ)) * (C / H) = N * C / (N * H + δ) := by
        field_simp
        ring
      rw [rate, h4, div_le_div_iff₀ hd hNH]
      nlinarith
    · exact ⟨1, one_pos, le_rfl, fun h ↦ absurd h hN₀⟩
  choose δ hδ hδ1 h using hone
  obtain ⟨N₁, -, hmin⟩ := exists_min_image (range (N₀ + 1)) δ ⟨0, by simp⟩
  refine ⟨δ N₁, hδ N₁, fun N hN c ↦ (h N hN c).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith [hmin N (by simpa [Nat.lt_succ_iff] using hN)])
    (div_pos hC₀ hH₀).le

end BlockCode

end ConstrainedChannel

end InformationTheory
