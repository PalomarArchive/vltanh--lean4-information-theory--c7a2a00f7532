module

public import InformationTheory.Sources.Unifilar

/-! # The successive blocks of a source

The blocks of `N` letters that a unifilar source produces one after another are the letters of a
unifilar source with the same states: in the state `s` it produces the block `b` with the
probability that the first source, started in `s`, produces first the letters of `b`, and moves to
the state reached after them. A stationary law of the states of the first source is one of the
second, `k` successive blocks have the probability of their concatenation, and the entropy per block
is `N` times the entropy per letter.

## Main definitions

* `UnifilarSource.blockSource N`

## Main results

* `UnifilarSource.blockSource_isStationary`
* `UnifilarSource.blockSource_wordProb`: the law of `k` successive blocks.
* `UnifilarSource.blockSource_blockEntropy`: the entropy of `k` successive blocks is `k N G_{k N}`.
* `UnifilarSource.blockSource_entropy`
* `UnifilarSource.sum_mul_prob_pos_of_wordProb_ne_zero`: with a stationary law, every letter of a
  sequence of positive probability has a positive probability.
-/

@[expose] public section

open Filter Topology Finset

namespace InformationTheory

namespace UnifilarSource

variable {S A : Type*} [Fintype S] [Fintype A] (src : UnifilarSource S A)

/-- The source of the successive blocks of `N` letters of `src`. -/
noncomputable def blockSource (N : ℕ) : UnifilarSource S (Fin N → A) where
  prob s b := src.probFrom s (List.ofFn b)
  prob_nonneg s b := src.probFrom_nonneg s (List.ofFn b)
  sum_prob s := src.sum_probFrom s N
  next s b := src.stateAfter s (List.ofFn b)

omit [Fintype S] in
/-- Successive blocks have the probability of their concatenation. -/
theorem blockSource_probFrom (N : ℕ) (s : S) (L : List (Fin N → A)) :
    (src.blockSource N).probFrom s L = src.probFrom s (L.map List.ofFn).flatten := by
  induction L generalizing s with
  | nil => rfl
  | cons b L ih =>
    rw [List.map_cons, List.flatten_cons, probFrom_append, probFrom, ih]
    rfl

/-- The sequences of `k` blocks of `N` letters are the sequences of `k N` letters. -/
def blocksEquiv (A : Type*) (k N : ℕ) : (Fin k → Fin N → A) ≃ (Fin (k * N) → A) :=
  (Equiv.curry (Fin k) (Fin N) A).symm.trans (finProdFinEquiv.arrowCongr (Equiv.refl A))

omit [Fintype A] in
theorem ofFn_blocksEquiv {k N : ℕ} (b : Fin k → Fin N → A) :
    List.ofFn (blocksEquiv A k N b) = ((List.ofFn b).map List.ofFn).flatten := by
  rw [List.ofFn_mul, List.map_ofFn]
  congr 2
  funext i
  refine congrArg List.ofFn (funext fun j ↦ ?_)
  have h : (⟨i * N + j, by
      calc i * N + j < i * N + N := by have := j.isLt; omega
        _ = (i + 1) * N := by ring
        _ ≤ k * N := Nat.mul_le_mul_right N i.isLt⟩ : Fin (k * N)) = finProdFinEquiv (i, j) :=
    Fin.ext (by simp [finProdFinEquiv, mul_comm, add_comm])
  simp only [blocksEquiv]
  rw [h]
  simp [Equiv.arrowCongr]

/-- The law of `k` successive blocks of `N` letters is the law of `k N` letters. -/
theorem blockSource_wordProb (μ : S → ℝ) {k N : ℕ} (b : Fin k → Fin N → A) :
    (src.blockSource N).wordProb μ b = src.wordProb μ (blocksEquiv A k N b) := by
  simp only [wordProb, blockSource_probFrom, ofFn_blocksEquiv]

/-- The entropy of `k` successive blocks of `N` letters is `k N G_{k N}`. -/
theorem blockSource_blockEntropy (μ : S → ℝ) (k N : ℕ) :
    (src.blockSource N).blockEntropy μ k =
      InformationTheory.entropy (fun w : Fin (k * N) → A ↦ src.wordProb μ w) / k := by
  rw [blockEntropy]
  congr 1
  simp only [blockSource_wordProb]
  exact (blocksEquiv A k N).sum_comp fun w ↦ Real.negMulLog (src.wordProb μ w)

variable [DecidableEq S]

theorem blockSource_stateMatrix (N : ℕ) :
    (src.blockSource N).stateMatrix = src.stateMatrix ^ N := by
  funext s t
  change ∑ b : Fin N → A with src.stateAfter s (List.ofFn b) = t, src.probFrom s (List.ofFn b) = _
  rw [sum_filter]
  induction N generalizing s with
  | zero => simp [stateAfter, probFrom, Matrix.one_apply]
  | succ N ih =>
    rw [pow_succ', Matrix.mul_apply, sum_block_cons,
      ← src.sum_prob_mul_next s fun r ↦ (src.stateMatrix ^ N) r t]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [← ih, mul_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [ofFn_block_cons]
    change (if src.stateAfter (src.next s a) (List.ofFn b) = t then _ else _) = _
    split_ifs
    · rfl
    · rw [mul_zero]

theorem blockSource_isStationary {π : S → ℝ} (hπ : MarkovChain.IsStationary src.stateMatrix π)
    (N : ℕ) : MarkovChain.IsStationary (src.blockSource N).stateMatrix π :=
  ⟨hπ.1, hπ.2.1, by rw [blockSource_stateMatrix, hπ.vecMul_pow]⟩

/-- The entropy of the source of the successive blocks of `N` letters is `N H` per block. -/
theorem blockSource_entropy {π : S → ℝ} (hπ : MarkovChain.IsStationary src.stateMatrix π) (N : ℕ) :
    (src.blockSource N).entropy π = N * src.entropy π := by
  have h1 := (src.blockSource N).tendsto_blockEntropy (src.blockSource_isStationary hπ N)
  refine tendsto_nhds_unique h1 ?_
  rcases N.eq_zero_or_pos with rfl | hN
  · refine tendsto_const_nhds.congr fun k ↦ ?_
    have hp := (src.isConsistentLaw_wordProb ⟨hπ.1, hπ.2.1⟩).zero
    rw [blockSource_blockEntropy, Nat.cast_zero, zero_mul, InformationTheory.entropy]
    have h0 : ∀ w : Fin (k * 0) → A, src.wordProb π w = 1 := hp
    simp [h0]
  · have h2 : Tendsto (fun k : ℕ ↦ k * N) atTop atTop :=
      tendsto_id.atTop_mul_const' hN
    refine (((src.tendsto_blockEntropy hπ).comp h2).const_mul (N : ℝ)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hk' : (k : ℝ) ≠ 0 := by positivity
    have hN' : (N : ℝ) ≠ 0 := by positivity
    rw [blockSource_blockEntropy, Function.comp_apply, blockEntropy]
    push_cast
    field_simp

/-- With a stationary law of the states, every letter of a sequence of positive probability has a
positive probability. -/
theorem sum_mul_prob_pos_of_wordProb_ne_zero {π : S → ℝ}
    (hπ : MarkovChain.IsStationary src.stateMatrix π) {N : ℕ} {w : Fin N → A}
    (h : src.wordProb π w ≠ 0) (i : Fin N) : 0 < ∑ s, π s * src.prob s (w i) := by
  have key : ∀ (l : List A) (s : S), 0 < π s → src.probFrom s l ≠ 0 → ∀ a ∈ l,
      0 < ∑ s, π s * src.prob s a := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih =>
      intro s hs hl a ha
      have hb : 0 < src.prob s b := (src.prob_nonneg s b).lt_of_ne' (left_ne_zero_of_mul hl)
      rcases List.mem_cons.1 ha with rfl | ha
      · exact (mul_pos hs hb).trans_le (single_le_sum (f := fun s ↦ π s * src.prob s a)
          (fun s _ ↦ mul_nonneg (hπ.1 s) (src.prob_nonneg s a)) (mem_univ s))
      · exact ih _ (src.pos_next_of_isStationary hπ hs hb) (right_ne_zero_of_mul hl) a ha
  obtain ⟨s, -, hs⟩ := exists_ne_zero_of_sum_ne_zero h
  exact key _ s ((hπ.1 s).lt_of_ne' (left_ne_zero_of_mul hs)) (right_ne_zero_of_mul hs) _
    (List.mem_ofFn.2 ⟨i, rfl⟩)

end UnifilarSource

end InformationTheory
