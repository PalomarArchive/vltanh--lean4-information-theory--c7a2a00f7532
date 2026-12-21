module

public import InformationTheory.Channels.MemoryCode
public import InformationTheory.Channels.MemorylessProduct

/-! # Codes with a finite memory over any number of blocks

Let a code send a message block after block, and let `G` be a set of triples (state of the memory,
state of the source, state of the channel) which contains the triples at the start of the message
and is never left. If, from every triple of `G` at the start of a block, the probability that the
first `k'` of the `k` letters of the block are not all decoded correctly is at most `η`, then over
any number of blocks:

* the frequency of errors is at most `η + (k - k') / k` (`MemoryCode.errorFreqFrom_le`);
* the equivocation per letter is at most
  `(log 2 + η k' log |A| + H(k letters) - H(k' letters)) / k` (`MemoryCode.equivocationFrom_le`),
  where `H(j letters)` is the entropy of `j` successive letters of the message.

This is the remark of Shannon (1948, p. 413) for an equivocation: when only a part of the
information of the source is sent, "the neglected part gives an equivocation" equal to its entropy
given the part that is sent, "and the part transmitted need only add `ε`". The proof is by Gibbs'
inequality against the law under which, given the received signal, the blocks of the message are
independent; the first `k'` letters of a block are those decoded with probability `1/2` and any
block with probability `1/2`; and the other letters follow the law of the source given the first.

## Main results

* `InformationTheory.condEntropy_le_neg_sum_mul_log`
* `HMMKernel.sum_law_mul_apply`, `HMMKernel.sum_law_mul_apply_le`
* `MemoryCode.errorFreqFrom_le`, `MemoryCode.equivocationFrom_le`
-/

@[expose] public section

open Finset

namespace InformationTheory

/-- **Gibbs' inequality for a conditional law**: for a probability law `p` of `(a, b)` and weights
`r a b ≥ 0` with `∑_b r a b ≤ 1` that vanish only where `p` does, the conditional entropy of `b`
given `a` is at most `-∑ p(a, b) log r(a, b)`. -/
theorem condEntropy_le_neg_sum_mul_log {α β : Type*} [Fintype α] [Fintype β] {p : α × β → ℝ}
    (hp : (∀ ab, 0 ≤ p ab) ∧ ∑ ab, p ab = 1) {r : α → β → ℝ} (hr₀ : ∀ a b, 0 ≤ r a b)
    (hr : ∀ a, ∑ b, r a b ≤ 1) (hac : ∀ a b, r a b = 0 → p (a, b) = 0) :
    condEntropy p ≤ -∑ ab, p ab * Real.log (r ab.1 ab.2) := by
  have hm₀ : ∀ a, 0 ≤ marginalFst p a := fun a ↦ sum_nonneg fun b _ ↦ hp.1 _
  have hpm : ∀ ab, p ab ≤ marginalFst p ab.1 := fun ab ↦
    single_le_sum (f := fun b ↦ p (ab.1, b)) (fun b _ ↦ hp.1 _) (mem_univ ab.2)
  have hpt : ∀ ab, p ab * Real.log (r ab.1 ab.2) - p ab * Real.log (p ab / marginalFst p ab.1) ≤
      marginalFst p ab.1 * r ab.1 ab.2 - p ab := fun ab ↦ by
    rcases (hp.1 ab).eq_or_lt with h | h
    · rw [← h]
      simpa using mul_nonneg (hm₀ ab.1) (hr₀ ab.1 ab.2)
    · have hm : 0 < marginalFst p ab.1 := h.trans_le (hpm ab)
      have hr' : 0 < r ab.1 ab.2 := (hr₀ _ _).lt_of_ne' fun h0 ↦ h.ne' (hac _ _ h0)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (mul_pos hm hr') h)
      rw [Real.log_div (mul_pos hm hr').ne' h.ne', Real.log_mul hm.ne' hr'.ne'] at hlog
      rw [Real.log_div h.ne' hm.ne']
      have := mul_le_mul_of_nonneg_left hlog h.le
      have h2 : p ab * (marginalFst p ab.1 * r ab.1 ab.2 / p ab - 1) =
          marginalFst p ab.1 * r ab.1 ab.2 - p ab := by field_simp
      rw [h2] at this
      linarith
  have hsum := sum_le_sum fun ab (_ : ab ∈ univ) ↦ hpt ab
  have h1 : ∑ ab : α × β, marginalFst p ab.1 * r ab.1 ab.2 ≤ 1 := by
    rw [Fintype.sum_prod_type]
    calc _ ≤ ∑ a, marginalFst p a := sum_le_sum fun a _ ↦ by
          simp only [← mul_sum]
          exact mul_le_of_le_one_right (hm₀ a) (hr a)
      _ = 1 := (marginalFst_isProb hp).2
  rw [sum_sub_distrib, sum_sub_distrib, hp.2] at hsum
  rw [condEntropy]
  linarith

namespace HMMKernel

variable {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V] (K : HMMKernel V L)

/-- The mean of a function of the letter `j` is the mean of the function of the next letter under
the law of the state at the time `j`. -/
theorem sum_law_mul_apply (ν : V → ℝ) (g : L → ℝ) {N : ℕ} (j : Fin N) :
    ∑ w : Fin N → L, K.law ν N w * g (w j) =
      ∑ v, Matrix.vecMul ν (K.stateMatrix ^ (j : ℕ)) v * K.nextMean g v := by
  induction N generalizing ν with
  | zero => exact j.elim0
  | succ N ih =>
    rw [sum_block_cons]
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp only [Fin.cons_zero, Fin.val_zero, pow_zero, Matrix.vecMul_one, nextMean, mul_sum]
      have h : ∀ l, ∑ w : Fin N → L, K.law ν (N + 1) (Fin.cons l w) * g l =
          ∑ v, ∑ v', ν v * (K.prob v l v' * g l) := fun l ↦ by
        simp only [law, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, emitFrom, sum_mul]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun v _ ↦ ?_
        calc ∑ w : Fin N → L, ν v * (∑ v', K.prob v l v' * K.emitFrom v' (List.ofFn w)) * g l
            = ∑ v', ν v * (K.prob v l v' * g l) * ∑ w : Fin N → L, K.emitFrom v' (List.ofFn w) := by
              simp only [mul_sum, sum_mul]
              rw [Finset.sum_comm]
              exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
          _ = _ := by simp only [K.sum_emitFrom, mul_one]
      simp only [h]
      rw [Finset.sum_comm]
    · simp only [Fin.cons_succ, Fin.val_succ]
      rw [Finset.sum_comm]
      simp_rw [← sum_mul, K.sum_law_cons, ih]
      rw [pow_succ', ← Matrix.vecMul_vecMul]

/-- A set of states that contains the support of `ν` and is never left contains the support of the
law of the state at every time. -/
theorem mem_of_vecMul_pow_pos {G : Set V} (hG : ∀ v ∈ G, ∀ l v', 0 < K.prob v l v' → v' ∈ G)
    {ν : V → ℝ} (hν₀ : ∀ v, 0 ≤ ν v) (hν : ∀ v, 0 < ν v → v ∈ G) (t : ℕ) {v : V}
    (hv : 0 < Matrix.vecMul ν (K.stateMatrix ^ t) v) : v ∈ G := by
  induction t generalizing v with
  | zero => exact hν v (by simpa using hv)
  | succ t ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul] at hv
    have h0 : ∀ u, 0 ≤ Matrix.vecMul ν (K.stateMatrix ^ t) u := fun u ↦
      Matrix.nonneg_vecMul_of_mem_rowStochastic (pow_mem K.stateMatrix_mem_rowStochastic _) hν₀ u
    obtain ⟨u, -, hu⟩ := (sum_pos_iff_of_nonneg fun u _ ↦ mul_nonneg (h0 u)
      (K.stateMatrix_nonneg u v)).1 hv
    have hu1 := pos_of_mul_pos_left hu (K.stateMatrix_nonneg u v)
    obtain ⟨l, -, hl⟩ := (sum_pos_iff_of_nonneg fun l _ ↦ K.prob_nonneg u l v).1
      (pos_of_mul_pos_right hu (h0 u))
    exact hG u (ih hu1) l v hl

/-- When the mean of `g` over the next letter is at most `η` from every state of a set that contains
the support of the initial law and is never left, the mean of `g` over each letter is at most
`η`. -/
theorem sum_law_mul_apply_le {G : Set V} (hG : ∀ v ∈ G, ∀ l v', 0 < K.prob v l v' → v' ∈ G)
    {ν : V → ℝ} (hν : (∀ v, 0 ≤ ν v) ∧ ∑ v, ν v = 1) (hνG : ∀ v, 0 < ν v → v ∈ G) {g : L → ℝ}
    {η : ℝ} (hη : ∀ v ∈ G, K.nextMean g v ≤ η) {N : ℕ} (j : Fin N) :
    ∑ w : Fin N → L, K.law ν N w * g (w j) ≤ η := by
  have hp := K.vecMul_pow_isProb hν (j : ℕ)
  rw [K.sum_law_mul_apply]
  calc _ ≤ ∑ v, Matrix.vecMul ν (K.stateMatrix ^ (j : ℕ)) v * η := sum_le_sum fun v _ ↦ by
        rcases (hp.1 v).eq_or_lt with h | h
        · rw [← h, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left
            (hη v (K.mem_of_vecMul_pow_pos hG hν.1 hνG _ h)) h.le
    _ = η := by rw [← sum_mul, hp.2, one_mul]

/-- The first `k'` of `k` letters have the law of the first `k'` letters. -/
theorem sum_law_filter_castLE [DecidableEq L] (ν : V → ℝ) {k k' : ℕ} (hk : k' ≤ k)
    (u : Fin k' → L) :
    ∑ w : Fin k → L with (fun i ↦ w (Fin.castLE hk i)) = u, K.law ν k w = K.law ν k' u := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [sum_filter, ← (Fin.appendEquiv k' d).sum_comp, Fintype.sum_prod_type,
    sum_eq_single u (fun u' _ hu' ↦ ?_) (by simp)]
  · rw [← K.sum_law_append_right ν u (N := d)]
    refine sum_congr rfl fun w _ ↦ ?_
    rw [ite_eq_left]
    · rfl
    · funext i
      exact Fin.append_left u w i
  · refine sum_eq_zero fun w _ ↦ ite_eq_right fun h ↦ hu' ?_
    rw [← h]
    funext i
    exact (Fin.append_left u' w i).symm

end HMMKernel

end InformationTheory
