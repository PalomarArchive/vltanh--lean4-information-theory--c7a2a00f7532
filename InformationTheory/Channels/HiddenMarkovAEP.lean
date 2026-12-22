module

public import InformationTheory.Channels.Windows
public import InformationTheory.Sources.TypicalSet

/-! # The asymptotic equipartition property for a hidden Markov kernel

Let the chain of a hidden Markov kernel `K`, started with the law `ν₀`, have one reachable closed
class, with stationary law `π`, and let `H` be the entropy per letter from `π`. Then the sequences
of `N` letters are equipartitioned at `H` (Shannon 1948, Theorem 3; McMillan 1953): for every
`δ > 0`, the probability of the sequences `w` with `|log (p w)⁻¹ / N - H| ≥ δ` tends to zero.

The probability of a long sequence is compared with the product, along the sequence, of the
conditional laws of each letter given the `k` letters before it, from `π`, mixed with the uniform
law: the product is a probability, so by Markov's inequality it is rarely much larger than the
probability of the sequence; and its logarithm is a sum over the windows of `k + 1` letters, to
which the law of large numbers applies, with the mean `F_{k+1} = H(k + 1 letters) - H(k letters)`,
which tends to `H`. This bounds `log (p w)⁻¹ / N` from above. The bound from below follows, since
the mean of `log (p w)⁻¹ / N` tends to `H` and its tail above any level has a small contribution.

## Main definitions

* `HMMKernel.wordProb`, `HMMKernel.smoothCond`, `HMMKernel.chainProb`

## Main results

* `HMMKernel.sum_chainProb`: the product of the conditional laws is a probability.
* `HMMKernel.mean_neg_log_smoothCond_le`: the mean of its logarithm.
* `HMMKernel.tendsto_sum_law_upper`, `HMMKernel.tendsto_sum_law_lower`: the two tails.
* `HMMKernel.isEquipartitioned_law`: the asymptotic equipartition property.
* `HMMKernel.exists_isEquipartitioned_law`, `HMMKernel.exists_isEquipartitioned_law_map`: the
  same from one reachable closed class, for the letters and for the letters relabelled (such as
  the inputs or the outputs of a source feeding a channel).
-/

@[expose] public section

open Filter Topology Finset

namespace InformationTheory

namespace HMMKernel

variable {V L : Type*} [Fintype V] [Fintype L] (K : HMMKernel V L)

section Smoothing

variable (π : V → ℝ) (η : ℝ) {k : ℕ}

/-- The probability of the letters `w`, the state having the law `π`. -/
noncomputable def wordProb (w : List L) : ℝ := ∑ v, π v * K.emitFrom v w

/-- The conditional law of the letter that follows the window `u`, the state having the law `π`,
mixed with the uniform law with the weight `η`. -/
noncomputable def smoothCond (u : List.Vector L k) (l : L) : ℝ :=
  if 0 < K.wordProb π u.toList then
    (1 - η) * (K.wordProb π (u.toList ++ [l]) / K.wordProb π u.toList) + η / Fintype.card L
  else 1 / Fintype.card L

variable {π} {η}

theorem wordProb_nonneg (hπ : ∀ v, 0 ≤ π v) (w : List L) : 0 ≤ K.wordProb π w :=
  sum_nonneg fun v _ ↦ mul_nonneg (hπ v) (K.emitFrom_nonneg v w)

theorem sum_wordProb_append (w : List L) : ∑ l, K.wordProb π (w ++ [l]) = K.wordProb π w := by
  simp only [wordProb]
  rw [Finset.sum_comm]
  simp_rw [← mul_sum, K.sum_emitFrom_append]

theorem wordProb_append_le (hπ : ∀ v, 0 ≤ π v) (w : List L) (l : L) :
    K.wordProb π (w ++ [l]) ≤ K.wordProb π w := by
  rw [← K.sum_wordProb_append w]
  exact single_le_sum (f := fun l ↦ K.wordProb π (w ++ [l])) (fun l _ ↦ K.wordProb_nonneg hπ _)
    (mem_univ l)

variable [Nonempty L]

theorem smoothCond_ge (hπ : ∀ v, 0 ≤ π v) (hη1 : η ≤ 1) (u : List.Vector L k)
    (l : L) : η / Fintype.card L ≤ K.smoothCond π η u l := by
  have hL : (0 : ℝ) < Fintype.card L := by exact_mod_cast Fintype.card_pos
  simp only [smoothCond]
  split_ifs with h
  · have : 0 ≤ (1 - η) * (K.wordProb π (u.toList ++ [l]) / K.wordProb π u.toList) :=
      mul_nonneg (by linarith) (div_nonneg (K.wordProb_nonneg hπ _) h.le)
    linarith
  · rw [div_le_div_iff_of_pos_right hL]
    exact hη1

theorem smoothCond_pos (hπ : ∀ v, 0 ≤ π v) (hη : 0 < η) (hη1 : η ≤ 1) (u : List.Vector L k)
    (l : L) : 0 < K.smoothCond π η u l :=
  lt_of_lt_of_le (div_pos hη (by exact_mod_cast Fintype.card_pos))
    (K.smoothCond_ge hπ hη1 u l)

theorem sum_smoothCond (u : List.Vector L k) : ∑ l, K.smoothCond π η u l = 1 := by
  have hL : (0 : ℝ) < Fintype.card L := by exact_mod_cast Fintype.card_pos
  simp only [smoothCond]
  split_ifs with h
  · rw [sum_add_distrib, ← mul_sum, ← sum_div, K.sum_wordProb_append, div_self h.ne', sum_const,
      card_univ, nsmul_eq_mul]
    field_simp
    ring
  · rw [sum_const, card_univ, nsmul_eq_mul]
    field_simp

theorem smoothCond_le_one (hπ : ∀ v, 0 ≤ π v) (hη : 0 ≤ η) (hη1 : η ≤ 1) (u : List.Vector L k)
    (l : L) : K.smoothCond π η u l ≤ 1 := by
  rw [← K.sum_smoothCond (η := η) u]
  exact single_le_sum (fun l _ ↦ le_trans (div_nonneg hη (Nat.cast_nonneg _))
    (K.smoothCond_ge hπ hη1 u l)) (mem_univ l)

end Smoothing

section Chain

variable (π : V → ℝ) (η : ℝ) {k : ℕ}

/-- The product of the smoothed conditional laws along the windows of the letters `w`, from the
window `u`. -/
noncomputable def chainProb (u : List.Vector L k) (w : List L) : ℝ :=
  ((windowsFrom u w).map fun W ↦ K.smoothCond π η W.1 W.2).prod

variable {π} {η}

theorem chainProb_cons (u : List.Vector L k) (l : L) (w : List L) :
    K.chainProb π η u (l :: w) = K.smoothCond π η u l * K.chainProb π η (shiftIn u l) w := by
  simp [chainProb, windowsFrom]

theorem chainProb_ofFn {N : ℕ} (u : List.Vector L k) (w : Fin N → L) :
    K.chainProb π η u (List.ofFn w) =
      ∏ i, K.smoothCond π η (windowSeq u w i).1 (windowSeq u w i).2 := by
  rw [chainProb, ← ofFn_windowSeq, List.map_ofFn, List.prod_ofFn]
  rfl

variable [Nonempty L]

/-- **The product of the conditional laws is a probability.** -/
theorem sum_chainProb (u : List.Vector L k) (N : ℕ) :
    ∑ w : Fin N → L, K.chainProb π η u (List.ofFn w) = 1 := by
  induction N generalizing u with
  | zero => simp [chainProb, windowsFrom]
  | succ N ih =>
    rw [sum_block_cons]
    have h : ∀ (l : L) (w : Fin N → L), List.ofFn (Fin.cons l w : Fin (N + 1) → L) =
        l :: List.ofFn w := fun l w ↦ by simp [List.ofFn_succ]
    simp only [h, chainProb_cons, ← mul_sum, ih, mul_one]
    exact K.sum_smoothCond u

theorem chainProb_pos (hπ : ∀ v, 0 ≤ π v) (hη : 0 < η) (hη1 : η ≤ 1) (u : List.Vector L k)
    (w : List L) : 0 < K.chainProb π η u w := by
  induction w generalizing u with
  | nil => simp [chainProb, windowsFrom]
  | cons l w ih =>
    rw [chainProb_cons]
    exact mul_pos (K.smoothCond_pos hπ hη hη1 u l) (ih _)

end Chain

section Mean

variable {π : V → ℝ} {η : ℝ} {k : ℕ}

omit [Fintype V] in
theorem sum_vector_toList {M : Type*} [AddCommMonoid M] (k : ℕ) (F : List L → M) :
    ∑ u : List.Vector L k, F u.toList = ∑ w : Fin k → L, F (List.ofFn w) := by
  rw [← (Equiv.vectorEquivFin L k).symm.sum_comp]
  refine sum_congr rfl fun w _ ↦ ?_
  congr 1
  exact List.Vector.toList_ofFn w

theorem law_eq_wordProb (N : ℕ) (w : Fin N → L) : K.law π N w = K.wordProb π (List.ofFn w) :=
  rfl

/-- **The mean of the logarithm of the smoothed conditional law.** From a stationary law `π`, the
mean of `-log` of the smoothed conditional law of a letter given the `k` letters before it is at
most `F_{k+1} - log (1 - η)`, where `F_{k+1}` is the entropy of a letter given the `k` before it. -/
theorem mean_neg_log_smoothCond_le (hπ : MarkovChain.IsStationary K.stateMatrix π) (hη : 0 < η)
    (hη1 : η < 1) :
    ∑ u : List.Vector L k, ∑ l, -Real.log (K.smoothCond π η u l) *
        K.wordProb π (u.toList ++ [l]) ≤
      lawCondEntropy (K.law π) (k + 1) - Real.log (1 - η) := by
  have hπ0 := hπ.1
  have hpt : ∀ (u : List.Vector L k) (l : L), -Real.log (K.smoothCond π η u l) *
      K.wordProb π (u.toList ++ [l]) ≤
        K.wordProb π (u.toList ++ [l]) * -Real.log (1 - η) +
          Real.negMulLog (K.wordProb π (u.toList ++ [l])) +
            K.wordProb π (u.toList ++ [l]) * Real.log (K.wordProb π u.toList) := by
    intro u l
    set a := K.wordProb π (u.toList ++ [l]) with ha
    set b := K.wordProb π u.toList with hb
    rcases eq_or_lt_of_le (K.wordProb_nonneg hπ0 (u.toList ++ [l])) with h0 | h0
    · have ha0 : a = 0 := by rw [ha]; exact h0.symm
      rw [ha0]
      simp
    · have hb0 : 0 < b := lt_of_lt_of_le h0 (K.wordProb_append_le hπ0 _ _)
      have hL : (0 : ℝ) ≤ η / Fintype.card L := div_nonneg hη.le (Nat.cast_nonneg _)
      have hq : (1 - η) * (a / b) ≤ K.smoothCond π η u l := by
        simp only [smoothCond, ← hb, ite_eq_left hb0, ← ha]
        linarith
      have h1η : 0 < 1 - η := by linarith
      have hpos : 0 < (1 - η) * (a / b) := mul_pos h1η (div_pos h0 hb0)
      have hlog := Real.log_le_log hpos hq
      rw [Real.log_mul h1η.ne' (div_pos h0 hb0).ne', Real.log_div h0.ne' hb0.ne'] at hlog
      rw [Real.negMulLog]
      nlinarith
  have hcons := (K.isStationaryLaw_law hπ).toIsConsistentLaw
  have hsum1 : ∑ u : List.Vector L k, ∑ l, K.wordProb π (u.toList ++ [l]) = 1 := by
    simp_rw [K.sum_wordProb_append]
    rw [sum_vector_toList k (fun w ↦ K.wordProb π w)]
    exact hcons.sum_eq_one k
  have hsum2 : ∑ u : List.Vector L k, ∑ l, Real.negMulLog (K.wordProb π (u.toList ++ [l])) =
      entropy (K.law π (k + 1)) := by
    rw [sum_vector_toList k (fun w ↦ ∑ l, Real.negMulLog (K.wordProb π (w ++ [l]))), entropy,
      sum_block_snoc]
    simp only [law_eq_wordProb, UnifilarSource.ofFn_block_snoc]
  have hsum3 : ∑ u : List.Vector L k, ∑ l, K.wordProb π (u.toList ++ [l]) *
      Real.log (K.wordProb π u.toList) = -entropy (K.law π k) := by
    simp_rw [← sum_mul, K.sum_wordProb_append]
    rw [sum_vector_toList k (fun w ↦ K.wordProb π w * Real.log (K.wordProb π w)), entropy,
      ← sum_neg_distrib]
    simp only [law_eq_wordProb, Real.negMulLog, neg_mul, neg_neg]
  calc _ ≤ ∑ u : List.Vector L k, ∑ l, (K.wordProb π (u.toList ++ [l]) * -Real.log (1 - η) +
          Real.negMulLog (K.wordProb π (u.toList ++ [l])) +
            K.wordProb π (u.toList ++ [l]) * Real.log (K.wordProb π u.toList)) :=
        sum_le_sum fun u _ ↦ sum_le_sum fun l _ ↦ hpt u l
    _ = -Real.log (1 - η) + entropy (K.law π (k + 1)) - entropy (K.law π k) := by
        simp only [sum_add_distrib]
        rw [hsum2, hsum3, show (∑ u : List.Vector L k, ∑ l, K.wordProb π (u.toList ++ [l]) *
          -Real.log (1 - η)) = -Real.log (1 - η) by simp_rw [← sum_mul]; rw [hsum1, one_mul]]
        ring
    _ = _ := by rw [hcons.lawCondEntropy_succ]; ring

end Mean

section Tails

variable [DecidableEq V] [DecidableEq L] {ν₀ π : V → ℝ} [Nonempty L]

/-- **The upper tail.** The probability of the sequences `w` of `N` letters with
`log (p w)⁻¹ ≥ N (H + δ)` tends to zero. -/
theorem tendsto_sum_law_upper (hν₀ : (∀ v, 0 ≤ ν₀ v) ∧ ∑ v, ν₀ v = 1)
    (hπ : MarkovChain.IsStationary K.stateMatrix π)
    (hone : ∀ ν, MarkovChain.IsStationary K.stateMatrix ν ∧
      (∀ v, 0 < ν v → ∃ v₀ t, 0 < ν₀ v₀ ∧ 0 < (K.stateMatrix ^ t) v₀ v) → ν = π)
    {H : ℝ} (hH : Tendsto (fun N : ℕ ↦ entropy (K.law π N) / N) atTop (𝓝 H)) {δ : ℝ}
    (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ ∑ w : Fin N → L with
      0 < K.law ν₀ N w ∧ N * (H + δ) ≤ Real.log (K.law ν₀ N w)⁻¹, K.law ν₀ N w) atTop (𝓝 0) := by
  have hlaw0 : ∀ N w, 0 ≤ K.law ν₀ N w := fun N w ↦ K.law_nonneg hν₀.1 N w
  -- a window length `k` with `F_{k+1} < H + δ/4`
  obtain ⟨H', hF, hG⟩ := (K.isStationaryLaw_law hπ).exists_tendsto
  have hHH : H' = H := tendsto_nhds_unique hG hH
  rw [hHH] at hF
  obtain ⟨k, hk⟩ := ((hF.comp (tendsto_add_atTop_nat 1)).eventually
    (gt_mem_nhds (show H < H + δ / 4 by linarith))).exists
  simp only [Function.comp] at hk
  -- the weight `η` of the uniform law, with `-log (1 - η) = δ / 4`
  set η := 1 - Real.exp (-(δ / 4)) with hηdef
  have hη : 0 < η := by
    rw [hηdef, sub_pos]
    exact Real.exp_lt_one_iff.2 (by linarith)
  have hη1 : η < 1 := by rw [hηdef]; linarith [Real.exp_pos (-(δ / 4))]
  have hlogη : -Real.log (1 - η) = δ / 4 := by
    rw [hηdef, sub_sub_cancel, Real.log_exp, neg_neg]
  -- the mean of the window functional
  set g : List.Vector L k × L → ℝ := fun W ↦ -Real.log (K.smoothCond π η W.1 W.2) with hg
  set m := ∑ u : List.Vector L k, ∑ l, g (u, l) * K.wordProb π (u.toList ++ [l]) with hm
  have hm_le : m < H + δ / 2 := by
    have := K.mean_neg_log_smoothCond_le (k := k) hπ hη hη1
    simp only [hm, hg]
    linarith
  -- the law of large numbers for the windows
  set u₀ : List.Vector L k := List.Vector.replicate k (Classical.arbitrary L)
  have hLLN := (K.window k).tendsto_sum_law_deviation (windowInit_isProb k hν₀ u₀)
    (fun ν hν ↦ K.window_eq_of_isStationary k hone u₀ ν hν) g (show 0 < δ / 4 by linarith)
  have hmean : ∑ z, (∑ v, π v * K.emitTo v z.2.toList z.1) * (K.window k).nextMean g z = m := by
    rw [K.window_mean]
    rfl
  rw [hmean] at hLLN
  have hLLN' : Tendsto (fun N : ℕ ↦ ∑ w : Fin N → L with
      δ / 4 ≤ |(∑ i, g (windowSeq u₀ w i)) / N - m|, K.law ν₀ N w) atTop (𝓝 0) := by
    refine hLLN.congr fun N ↦ ?_
    have h := K.sum_window_law k ν₀ u₀ (N := N)
      (fun W ↦ if δ / 4 ≤ |(∑ i, g (W i)) / N - m| then 1 else 0)
    simp only [ite_mul, one_mul, zero_mul] at h
    rw [sum_filter, sum_filter, h]
  -- Markov's inequality for the product of the conditional laws
  have hMarkov : ∀ N : ℕ, ∑ w : Fin N → L with 0 < K.law ν₀ N w ∧
      Real.exp (N * (δ / 4)) * K.law ν₀ N w ≤ K.chainProb π η u₀ (List.ofFn w), K.law ν₀ N w ≤
        Real.exp (-(N * (δ / 4))) := by
    intro N
    calc _ ≤ ∑ w : Fin N → L with 0 < K.law ν₀ N w ∧
          Real.exp (N * (δ / 4)) * K.law ν₀ N w ≤ K.chainProb π η u₀ (List.ofFn w),
          Real.exp (-(N * (δ / 4))) * K.chainProb π η u₀ (List.ofFn w) := by
          refine sum_le_sum fun w hw ↦ ?_
          have h := (mem_filter.1 hw).2.2
          rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _), mul_comm]
          exact h
      _ ≤ ∑ w : Fin N → L, Real.exp (-(N * (δ / 4))) * K.chainProb π η u₀ (List.ofFn w) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun w _ _ ↦
            mul_nonneg (Real.exp_pos _).le (K.chainProb_pos hπ.1 hη hη1.le _ _).le
      _ = Real.exp (-(N * (δ / 4))) := by rw [← mul_sum, K.sum_chainProb, mul_one]
  have hexp : Tendsto (fun N : ℕ ↦ Real.exp (-(N * (δ / 4)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by linarith : (0 : ℝ) < δ / 4))
  -- the sequences of the upper tail are atypical for one of the two reasons
  have hsub : ∀ N : ℕ, 0 < N → ∑ w : Fin N → L with
      0 < K.law ν₀ N w ∧ N * (H + δ) ≤ Real.log (K.law ν₀ N w)⁻¹, K.law ν₀ N w ≤
        (∑ w : Fin N → L with 0 < K.law ν₀ N w ∧
          Real.exp (N * (δ / 4)) * K.law ν₀ N w ≤ K.chainProb π η u₀ (List.ofFn w),
            K.law ν₀ N w) +
        ∑ w : Fin N → L with δ / 4 ≤ |(∑ i, g (windowSeq u₀ w i)) / N - m|, K.law ν₀ N w := by
    intro N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    set B := univ.filter fun w : Fin N → L ↦ 0 < K.law ν₀ N w ∧
      Real.exp (N * (δ / 4)) * K.law ν₀ N w ≤ K.chainProb π η u₀ (List.ofFn w) with hB
    set C := univ.filter fun w : Fin N → L ↦ δ / 4 ≤ |(∑ i, g (windowSeq u₀ w i)) / N - m|
      with hC
    have hsubset : (univ.filter fun w : Fin N → L ↦
        0 < K.law ν₀ N w ∧ N * (H + δ) ≤ Real.log (K.law ν₀ N w)⁻¹) ⊆ B ∪ C := by
      intro w hw
      obtain ⟨hw0, hwH⟩ := (mem_filter.1 hw).2
      rw [mem_union, hB, hC, mem_filter, mem_filter]
      by_contra hcon
      push Not at hcon
      obtain ⟨h1, h2⟩ := hcon
      have h1' := h1 (mem_univ w) hw0
      have hc0 := K.chainProb_pos hπ.1 hη hη1.le u₀ (List.ofFn w)
      have hlog1 : Real.log (K.chainProb π η u₀ (List.ofFn w)) <
          N * (δ / 4) + Real.log (K.law ν₀ N w) := by
        have := Real.log_lt_log hc0 h1'
        rwa [Real.log_mul (Real.exp_pos _).ne' hw0.ne', Real.log_exp] at this
      have hlog2 : Real.log (K.chainProb π η u₀ (List.ofFn w)) = -∑ i, g (windowSeq u₀ w i) := by
        rw [K.chainProb_ofFn, Real.log_prod (fun i _ ↦ (K.smoothCond_pos hπ.1 hη hη1.le _ _).ne')]
        simp [hg]
      have h2' : (∑ i, g (windowSeq u₀ w i)) / N < m + δ / 4 := by
        have := (abs_lt.1 (h2 (mem_univ w))).2
        linarith
      rw [div_lt_iff₀ hN'] at h2'
      rw [Real.log_inv] at hwH
      nlinarith
    have hBC := sum_union_inter (s₁ := B) (s₂ := C) (f := fun w ↦ K.law ν₀ N w)
    have hBC0 : 0 ≤ ∑ w ∈ B ∩ C, K.law ν₀ N w := sum_nonneg fun w _ ↦ hlaw0 N w
    calc _ ≤ ∑ w ∈ B ∪ C, K.law ν₀ N w :=
          sum_le_sum_of_subset_of_nonneg hsubset fun w _ _ ↦ hlaw0 N w
      _ ≤ _ := by linarith
  have hsum := hexp.add hLLN'
  rw [zero_add] at hsum
  refine squeeze_zero' (Eventually.of_forall fun N ↦ sum_nonneg fun w _ ↦ hlaw0 N w) ?_ hsum
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact (hsub N hN).trans (add_le_add_left (hMarkov N) _)

omit [Fintype V] [DecidableEq V] [DecidableEq L] [Nonempty L] in
/-- The part of the entropy carried by a set `B` of sequences is at most `P(B) log |B| + 1`. -/
theorem sum_negMulLog_le {ι : Type*} (B : Finset ι) {p : ι → ℝ} (hp : ∀ i ∈ B, 0 ≤ p i)
    (hp1 : ∑ i ∈ B, p i ≤ 1) :
    ∑ i ∈ B, Real.negMulLog (p i) ≤ (∑ i ∈ B, p i) * Real.log B.card + 1 := by
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp
  have hc : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  set P := ∑ i ∈ B, p i with hP
  have hP0 : 0 ≤ P := sum_nonneg hp
  have hJ := Real.concaveOn_negMulLog.le_map_sum (t := B) (w := fun _ ↦ 1 / (B.card : ℝ))
    (p := p) (fun _ _ ↦ by positivity) (by rw [sum_const, nsmul_eq_mul]; field_simp)
    (fun i hi ↦ hp i hi)
  simp only [smul_eq_mul, ← mul_sum] at hJ
  rw [← le_div_iff₀' (by positivity), div_eq_mul_inv, one_div, inv_inv] at hJ
  have h1 : (B.card : ℝ) * Real.negMulLog ((B.card : ℝ)⁻¹ * P) =
      P * Real.log B.card + Real.negMulLog P := by
    rcases eq_or_lt_of_le hP0 with h | h
    · rw [← h]; simp
    · simp only [Real.negMulLog, Real.log_mul (inv_pos.2 hc).ne' h.ne', Real.log_inv]
      field_simp
      ring
  have h2 : Real.negMulLog P ≤ 1 := by
    rcases eq_or_lt_of_le hP0 with h | h
    · rw [← h]; simp
    · have := Real.one_sub_inv_le_log_of_pos h
      rw [Real.negMulLog]
      have : P * (1 - P⁻¹) ≤ P * Real.log P := mul_le_mul_of_nonneg_left this hP0
      rw [mul_sub, mul_inv_cancel₀ h.ne'] at this
      nlinarith
  calc ∑ i ∈ B, Real.negMulLog (p i) ≤ (B.card : ℝ) * Real.negMulLog ((B.card : ℝ)⁻¹ * P) := by
        simpa [mul_comm] using hJ
    _ ≤ _ := by rw [h1]; linarith

/-- **The lower tail.** The probability of the sequences `w` of `N` letters with
`log (p w)⁻¹ ≤ N (H - δ)` tends to zero: the mean of `log (p w)⁻¹ / N` tends to `H`, the upper
tail is rare, and its contribution to the mean is small. -/
theorem tendsto_sum_law_lower (hν₀ : (∀ v, 0 ≤ ν₀ v) ∧ ∑ v, ν₀ v = 1)
    (hπ : MarkovChain.IsStationary K.stateMatrix π)
    (hone : ∀ ν, MarkovChain.IsStationary K.stateMatrix ν ∧
      (∀ v, 0 < ν v → ∃ v₀ t, 0 < ν₀ v₀ ∧ 0 < (K.stateMatrix ^ t) v₀ v) → ν = π)
    {H : ℝ} (hH : Tendsto (fun N : ℕ ↦ entropy (K.law π N) / N) atTop (𝓝 H)) {δ : ℝ}
    (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ ∑ w : Fin N → L with
      0 < K.law ν₀ N w ∧ Real.log (K.law ν₀ N w)⁻¹ ≤ N * (H - δ), K.law ν₀ N w) atTop (𝓝 0) := by
  have hlaw0 : ∀ N w, 0 ≤ K.law ν₀ N w := fun N w ↦ K.law_nonneg hν₀.1 N w
  have hlaw1 : ∀ N, ∑ w, K.law ν₀ N w = 1 := fun N ↦ (K.law_isProb hν₀ N).2
  -- the mean of `log (p w)⁻¹ / N` tends to `H`
  have hE : Tendsto (fun N : ℕ ↦ entropy (K.law ν₀ N) / N) atTop (𝓝 H) :=
    K.tendsto_entropy_law_of_cesaro hν₀ hπ (φ := id)
      (K.tendsto_cesaro_of_unique hν₀ fun ν h1 h2 ↦ hone ν ⟨h1, h2⟩) hH
  have hH0 : 0 ≤ H := ge_of_tendsto hH (Eventually.of_forall fun N ↦
    div_nonneg (entropy_nonneg (K.law_isProb ⟨hπ.1, hπ.2.1⟩ N)) (Nat.cast_nonneg _))
  set B := Real.log (Fintype.card L) with hBdef
  have hB0 : 0 ≤ B := Real.log_natCast_nonneg _
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun N ↦
    lt_of_lt_of_le ha (sum_nonneg fun w _ ↦ hlaw0 _ w), fun η hη ↦ ?_⟩
  set δ' := δ * η / 4 with hδ'
  have hδ'0 : 0 < δ' := by positivity
  have hup := K.tendsto_sum_law_upper hν₀ hπ hone hH hδ'0
  -- the bound on the probability of the lower tail
  have hbound : ∀ N : ℕ, 0 < N → (∑ w : Fin N → L with
      0 < K.law ν₀ N w ∧ Real.log (K.law ν₀ N w)⁻¹ ≤ N * (H - δ), K.law ν₀ N w) * (δ + δ') ≤
        H + δ' - entropy (K.law ν₀ N) / N + (∑ w : Fin N → L with
          0 < K.law ν₀ N w ∧ N * (H + δ') ≤ Real.log (K.law ν₀ N w)⁻¹, K.law ν₀ N w) * B +
          1 / N := by
    intro N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    set p := K.law ν₀ N
    set A := univ.filter fun w : Fin N → L ↦ 0 < p w ∧ Real.log (p w)⁻¹ ≤ N * (H - δ)
    set U := univ.filter fun w : Fin N → L ↦ 0 < p w ∧ N * (H + δ') ≤ Real.log (p w)⁻¹
    have hent : entropy p = ∑ w ∈ U, Real.negMulLog (p w) +
        ∑ w ∈ univ.filter (fun w ↦ ¬(0 < p w ∧ N * (H + δ') ≤ Real.log (p w)⁻¹)),
          Real.negMulLog (p w) := (sum_filter_add_sum_filter_not _ _ _).symm
    -- the upper tail carries little entropy
    have hU : ∑ w ∈ U, Real.negMulLog (p w) ≤ (∑ w ∈ U, p w) * (N * B) + 1 := by
      have h := sum_negMulLog_le U (fun w _ ↦ hlaw0 N w)
        ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ ↦ hlaw0 N w).trans
          (hlaw1 N).le)
      have hcard : Real.log U.card ≤ N * B := by
        rcases U.eq_empty_or_nonempty with h0 | h0
        · rw [h0]; simp; positivity
        · have : (U.card : ℝ) ≤ (Fintype.card L : ℝ) ^ N := by
            exact_mod_cast (card_le_univ U).trans (by simp)
          calc Real.log U.card ≤ Real.log ((Fintype.card L : ℝ) ^ N) :=
                Real.log_le_log (by exact_mod_cast h0.card_pos) this
            _ = N * B := by rw [Real.log_pow]
      calc _ ≤ (∑ w ∈ U, p w) * Real.log U.card + 1 := h
        _ ≤ _ := by gcongr; exact sum_nonneg fun w _ ↦ hlaw0 N w
    -- elsewhere `log (p w)⁻¹ ≤ N (H + δ')`, and `≤ N (H - δ)` on the lower tail
    have hrest : ∀ w ∈ univ.filter (fun w ↦ ¬(0 < p w ∧ N * (H + δ') ≤ Real.log (p w)⁻¹)),
        Real.negMulLog (p w) ≤ N * (H + δ') * p w - N * (δ + δ') * (if w ∈ A then p w else 0) := by
      intro w hw
      have hw' := (mem_filter.1 hw).2
      rcases eq_or_lt_of_le (hlaw0 N w) with h0 | h0
      · have hp0 : p w = 0 := h0.symm
        rw [hp0]
        simp
      · have hlt : Real.log (p w)⁻¹ < N * (H + δ') := by
          push Not at hw'; exact hw' h0
        have hneg : Real.negMulLog (p w) = p w * Real.log (p w)⁻¹ := by
          rw [Real.negMulLog, Real.log_inv]; ring
        rw [hneg]
        split_ifs with hA
        · have := (mem_filter.1 hA).2.2
          nlinarith
        · nlinarith
    set R := univ.filter (fun w ↦ ¬(0 < p w ∧ N * (H + δ') ≤ Real.log (p w)⁻¹))
    have hAR : A ⊆ R := by
      intro w hw
      obtain ⟨h0, h1⟩ := (mem_filter.1 hw).2
      refine mem_filter.2 ⟨mem_univ w, fun h ↦ ?_⟩
      have : (N : ℝ) * (H - δ) < N * (H + δ') := by nlinarith
      linarith [h.2]
    have hsum_rest : ∑ w ∈ R, Real.negMulLog (p w) ≤
        N * (H + δ') * ∑ w ∈ R, p w - N * (δ + δ') * ∑ w ∈ A, p w := by
      refine (sum_le_sum hrest).trans (le_of_eq ?_)
      rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_ite_mem, inter_eq_right.2 hAR]
    have hR1 : ∑ w ∈ R, p w ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ ↦ hlaw0 N w).trans (hlaw1 N).le
    have hUB : 0 ≤ ∑ w ∈ U, p w := sum_nonneg fun w _ ↦ hlaw0 N w
    have hmain : (∑ w ∈ A, p w) * (δ + δ') * N ≤
        (H + δ') * N - entropy p + (∑ w ∈ U, p w) * B * N + 1 := by
      have hHd : 0 ≤ (N : ℝ) * (H + δ') := by positivity
      have k1 : (N : ℝ) * (H + δ') * ∑ w ∈ R, p w ≤ N * (H + δ') := by
        have := mul_le_mul_of_nonneg_left hR1 hHd
        linarith
      linarith
    rw [show (H + δ' - entropy p / N + (∑ w ∈ U, p w) * B + 1 / N) =
      ((H + δ') * N - entropy p + (∑ w ∈ U, p w) * B * N + 1) / N by field_simp]
    rw [le_div_iff₀ hN']
    exact hmain
  -- the bound tends to `δ' / (δ + δ') < η`
  have hlim : Tendsto (fun N : ℕ ↦ (H + δ' - entropy (K.law ν₀ N) / N + (∑ w : Fin N → L with
      0 < K.law ν₀ N w ∧ N * (H + δ') ≤ Real.log (K.law ν₀ N w)⁻¹, K.law ν₀ N w) * B +
        1 / N) / (δ + δ')) atTop (𝓝 (δ' / (δ + δ'))) := by
    have h1 : Tendsto (fun N : ℕ ↦ 1 / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have := ((((tendsto_const_nhds (x := H + δ')).sub hE).add (hup.mul_const B)).add h1).div_const
      (δ + δ')
    simpa using this
  have hlt : δ' / (δ + δ') < η := by
    rw [div_lt_iff₀ (by positivity), hδ']
    nlinarith
  filter_upwards [hlim.eventually (gt_mem_nhds hlt), eventually_gt_atTop 0] with N hN hN0
  have hb := hbound N hN0
  rw [← le_div_iff₀ (by positivity)] at hb
  exact lt_of_le_of_lt hb hN

/-- **The asymptotic equipartition property** for the letters of a hidden Markov kernel: when every
stationary law carried by the states reachable from `ν₀` is `π`, and the entropy per letter from `π`
tends to `H`, the sequences of letters from `ν₀` are equipartitioned at `H`. -/
theorem isEquipartitioned_law (hν₀ : (∀ v, 0 ≤ ν₀ v) ∧ ∑ v, ν₀ v = 1)
    (hπ : MarkovChain.IsStationary K.stateMatrix π)
    (hone : ∀ ν, MarkovChain.IsStationary K.stateMatrix ν ∧
      (∀ v, 0 < ν v → ∃ v₀ t, 0 < ν₀ v₀ ∧ 0 < (K.stateMatrix ^ t) v₀ v) → ν = π)
    {H : ℝ} (hH : Tendsto (fun N : ℕ ↦ entropy (K.law π N) / N) atTop (𝓝 H)) :
    IsEquipartitioned (fun N (w : Fin N → L) ↦ K.law ν₀ N w) H := by
  classical
  intro δ hδ
  have hlaw0 : ∀ N w, 0 ≤ K.law ν₀ N w := fun N w ↦ K.law_nonneg hν₀.1 N w
  have hsum := (K.tendsto_sum_law_upper hν₀ hπ hone hH hδ).add
    (K.tendsto_sum_law_lower hν₀ hπ hone hH hδ)
  rw [zero_add] at hsum
  refine squeeze_zero' (Eventually.of_forall fun N ↦ sum_nonneg fun w _ ↦ hlaw0 N w) ?_ hsum
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set U := univ.filter fun w : Fin N → L ↦
    0 < K.law ν₀ N w ∧ N * (H + δ) ≤ Real.log (K.law ν₀ N w)⁻¹
  set D := univ.filter fun w : Fin N → L ↦
    0 < K.law ν₀ N w ∧ Real.log (K.law ν₀ N w)⁻¹ ≤ N * (H - δ)
  have h1 : ∑ w with w ∉ typicalSet (fun N (w : Fin N → L) ↦ K.law ν₀ N w) H δ N, K.law ν₀ N w ≤
      ∑ w ∈ U ∪ D, K.law ν₀ N w := by
    rw [← sum_filter_ne_zero]
    refine sum_le_sum_of_subset_of_nonneg (fun w hw ↦ ?_) fun w _ _ ↦ hlaw0 N w
    obtain ⟨hw, hw0⟩ := mem_filter.1 hw
    have hpos : 0 < K.law ν₀ N w := lt_of_le_of_ne (hlaw0 N w) (Ne.symm hw0)
    have hnt := (mem_filter.1 hw).2
    rw [mem_typicalSet] at hnt
    push Not at hnt
    have h := hnt hpos
    rw [mem_union, mem_filter, mem_filter]
    rcases le_abs'.1 h with h' | h'
    · right
      refine ⟨mem_univ w, hpos, ?_⟩
      have : Real.log (K.law ν₀ N w)⁻¹ / N ≤ H - δ := by linarith
      rwa [div_le_iff₀ hN', mul_comm] at this
    · left
      refine ⟨mem_univ w, hpos, ?_⟩
      have : H + δ ≤ Real.log (K.law ν₀ N w)⁻¹ / N := by linarith
      rwa [le_div_iff₀ hN', mul_comm] at this
  have h2 := sum_union_inter (s₁ := U) (s₂ := D) (f := fun w ↦ K.law ν₀ N w)
  have h3 : 0 ≤ ∑ w ∈ U ∩ D, K.law ν₀ N w := sum_nonneg fun w _ ↦ hlaw0 N w
  refine le_trans (le_of_eq ?_) (h1.trans ?_)
  · exact sum_congr (by ext w; simp) fun _ _ ↦ rfl
  · linarith

omit [DecidableEq L] [Nonempty L] in
/-- **The asymptotic equipartition property from one reachable closed class.** When the chain of
the states, started with `ν₀`, has one reachable closed class, the entropy per letter from `ν₀`
converges, and the sequences of letters, relabelled by any `f`, are equipartitioned at its
limit. -/
theorem exists_isEquipartitioned_law_map {L' : Type*} [Fintype L'] [DecidableEq L'] [Nonempty L']
    (hν₀ : (∀ v, 0 ≤ ν₀ v) ∧ ∑ v, ν₀ v = 1)
    (hone : MarkovChain.HasOneReachableClass K.stateMatrix ν₀) (f : L → L') :
    ∃ H : ℝ, Tendsto (fun N : ℕ ↦ entropy ((K.map f).law ν₀ N) / N) atTop (𝓝 H) ∧
      IsEquipartitioned (fun N (w : Fin N → L') ↦ (K.map f).law ν₀ N w) H := by
  obtain ⟨π, hπ, huniq⟩ := hone
  have hone' : ∀ ν, MarkovChain.IsStationary (K.map f).stateMatrix ν ∧
      (∀ v, 0 < ν v → ∃ v₀ t, 0 < ν₀ v₀ ∧ 0 < ((K.map f).stateMatrix ^ t) v₀ v) → ν = π := by
    rw [K.stateMatrix_map]
    exact huniq
  have hπ' : MarkovChain.IsStationary (K.map f).stateMatrix π := by
    rw [K.stateMatrix_map]; exact hπ.1
  obtain ⟨H, -, hH⟩ := ((K.map f).isStationaryLaw_law hπ').exists_tendsto
  refine ⟨H, (K.map f).tendsto_entropy_law_of_cesaro hν₀ hπ' (φ := id)
    ((K.map f).tendsto_cesaro_of_unique hν₀ fun ν h1 h2 ↦ hone' ν ⟨h1, h2⟩) hH,
    (K.map f).isEquipartitioned_law hν₀ hπ' hone' hH⟩

/-- **The asymptotic equipartition property from one reachable closed class**, for the letters
themselves. -/
theorem exists_isEquipartitioned_law (hν₀ : (∀ v, 0 ≤ ν₀ v) ∧ ∑ v, ν₀ v = 1)
    (hone : MarkovChain.HasOneReachableClass K.stateMatrix ν₀) :
    ∃ H : ℝ, Tendsto (fun N : ℕ ↦ entropy (K.law ν₀ N) / N) atTop (𝓝 H) ∧
      IsEquipartitioned (fun N (w : Fin N → L) ↦ K.law ν₀ N w) H := by
  obtain ⟨π, hπ, huniq⟩ := hone
  obtain ⟨H, -, hH⟩ := (K.isStationaryLaw_law hπ.1).exists_tendsto
  exact ⟨H, K.tendsto_entropy_law_of_cesaro hν₀ hπ.1 (φ := id)
    (K.tendsto_cesaro_of_unique hν₀ fun ν h1 h2 ↦ huniq ν ⟨h1, h2⟩) hH,
    K.isEquipartitioned_law hν₀ hπ.1 huniq hH⟩

end Tails

end HMMKernel

end InformationTheory
