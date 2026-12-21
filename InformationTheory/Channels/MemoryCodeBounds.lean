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

namespace FiniteStateSource

variable {S E A : Type*} [Fintype S] [Fintype E] [Fintype A] [DecidableEq S] [DecidableEq A]
  (F : FiniteStateSource S E A)

/-- From a stationary law, each of `b` successive blocks of `k` letters has the law of the first `k`
letters. -/
theorem sum_letterLaw_flattenBlocks_mul_apply {μ : S → ℝ}
    (hμ : MarkovChain.IsStationary F.stateMatrix μ) {k b : ℕ} (h : (Fin k → A) → ℝ) (j : Fin b) :
    ∑ w : Fin b → Fin k → A, F.letterLaw μ (flattenBlocks w) * h (w j) =
      ∑ x : Fin k → A, F.letterLaw μ x * h x := by
  -- the blocks are the letters of a hidden Markov kernel on the states of the source
  set K := F.encodeKernel (id : (Fin k → A) → Fin k → A) with hK
  have hprob : ∀ s x s', K.prob s x s' = F.hmmKernel.emitTo s (List.ofFn x) s' := fun s x s' ↦ by
    rw [hK, F.encodeKernel_prob]
    simp [filter_eq']
  have hlaw : ∀ w : Fin b → Fin k → A, F.letterLaw μ (flattenBlocks w) = K.law μ b w := fun w ↦ by
    rw [hK, F.law_encodeKernel]
    exact ((sum_congr (by ext w'; simp [funext_iff]) fun _ _ ↦ rfl).trans
      (sum_singleton (fun w' ↦ F.letterLaw μ (flattenBlocks w')) w)).symm
  have hP : K.stateMatrix = F.stateMatrix ^ k := by
    funext s s'
    simp only [HMMKernel.stateMatrix, hprob]
    rw [F.hmmKernel.sum_emitTo, F.hmmKernel_stateMatrix]
  have hstat : ∀ t : ℕ, Matrix.vecMul μ (K.stateMatrix ^ t) = μ := fun t ↦ by
    rw [hP, ← pow_mul]
    generalize k * t = N
    induction N with
    | zero => simp
    | succ N ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hμ.2.2]
  simp_rw [hlaw]
  rw [K.sum_law_mul_apply, hstat]
  simp only [HMMKernel.nextMean, hprob, ← sum_mul, ← F.hmmKernel.emitFrom_eq_sum_emitTo, mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [F.letterLaw_eq_law, HMMKernel.law, sum_mul]
  exact sum_congr rfl fun v _ ↦ by ring

end FiniteStateSource

namespace MemoryCode

section Mean

variable {M S E Q A X Y : Type*} [Fintype M] [Fintype S] [Fintype E] [Fintype Q] [Fintype A]
  [Fintype Y] [DecidableEq M] [DecidableEq S] [DecidableEq Q] [DecidableEq A] {k n : ℕ}
  (c : MemoryCode M A X Y k n) (ch : FiniteStateChannel Q X Y)

/-- The indicator of an error among the first `k'` letters of a block: `1` when the block received
is decoded with a wrong letter among them. -/
def wrong (k' : ℕ) (l : (Fin k → A) × (Fin n → Y)) : ℝ :=
  if ∀ i : Fin k, (i : ℕ) < k' → c.dec l.2 i = l.1 i then 0 else 1

omit [Fintype M] [Fintype S] [Fintype E] [Fintype Q] [Fintype A] [Fintype Y] [DecidableEq M]
  [DecidableEq S] [DecidableEq Q] in
theorem wrong_nonneg (k' : ℕ) (l : (Fin k → A) × (Fin n → Y)) : 0 ≤ c.wrong k' l := by
  rw [wrong]
  split_ifs <;> norm_num

omit [DecidableEq A] in
/-- The mean, over a block of the message and the block received, from the triple of states at the
start of the block. -/
theorem nextMean_kernel (G : HMMKernel S A) (g : (Fin k → A) × (Fin n → Y) → ℝ) (z : M × S × Q) :
    (c.kernel ch G).nextMean g z = ∑ w, G.emitFrom z.2.1 (List.ofFn w) *
      ∑ y, ch.blockProb z.2.2 (c.enc z.1 w) y * g (w, y) := by
  simp only [HMMKernel.nextMean, ← sum_mul]
  simp only [sum_kernel_prob]
  rw [Fintype.sum_prod_type]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

omit [DecidableEq A] in
private theorem sum_pairLaw_mul (G : HMMKernel S A) (ν : M × S × Q → ℝ) {b : ℕ} (j : Fin b)
    (g : (Fin k → A) × (Fin n → Y) → ℝ) :
    ∑ wy, (c.kernel ch G).pairLaw ν b wy * g (wy.1 j, wy.2 j) =
      ∑ W, (c.kernel ch G).law ν b W * g (W j) := by
  rw [← (Equiv.arrowProdEquivProdArrow (Fin b) (fun _ ↦ Fin k → A)
    (fun _ ↦ Fin n → Y)).symm.sum_comp]
  rfl

/-- Each block of the message has the law of the first `k` letters of the source. -/
private theorem sum_pairLaw_mul_fst (F : FiniteStateSource S E A) {μ : S → ℝ}
    (hμ : MarkovChain.IsStationary F.stateMatrix μ) {ρ : Q → ℝ} (hρ : ∑ α, ρ α = 1) {b : ℕ}
    (j : Fin b) (h : (Fin k → A) → ℝ) :
    ∑ wy, (c.kernel ch F.hmmKernel).pairLaw (c.initLaw μ ρ) b wy * h (wy.1 j) =
      ∑ x, F.letterLaw μ x * h x := by
  rw [← F.sum_letterLaw_flattenBlocks_mul_apply hμ h j, ← c.sum_messageLaw_eq_pairLaw ch F μ ρ b,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun w _ ↦ ?_
  calc ∑ y : Fin b → Fin n → Y, (∑ α, ρ α * c.messageLaw ch F μ α b (w, y)) * h (w j)
      = F.letterLaw μ (flattenBlocks w) * h (w j) * ∑ α, ρ α *
          ∑ y : Fin b → Fin n → Y,
            ch.blockProb α (flattenBlocks (c.signals w)) (flattenBlocks y) := by
        simp only [messageLaw, mul_sum, sum_mul]
        rw [Finset.sum_comm]
        exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
    _ = _ := by
        have h1 : ∀ α, ∑ y : Fin b → Fin n → Y,
            ch.blockProb α (flattenBlocks (c.signals w)) (flattenBlocks y) = 1 := fun α ↦ by
          rw [sum_comp_flattenBlocks (fun y ↦ ch.blockProb α (flattenBlocks (c.signals w)) y),
            ch.sum_blockProb]
        simp only [h1, mul_one, hρ]

variable {F : FiniteStateSource S E A} {μ : S → ℝ} {ρ : Q → ℝ} {G : Set (M × S × Q)} {k' : ℕ}
  {η : ℝ}

/-- The errors over `b` blocks, from a set of triples that is never left. -/
private theorem sum_pairLaw_mul_wrong_le (hμ : (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1)
    (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1)
    (hG : ∀ z ∈ G, ∀ l z', 0 < (c.kernel ch F.hmmKernel).prob z l z' → z' ∈ G)
    (hinit : ∀ z, 0 < c.initLaw μ ρ z → z ∈ G)
    (hη : ∀ z ∈ G, (c.kernel ch F.hmmKernel).nextMean (c.wrong k') z ≤ η) {b : ℕ} (j : Fin b) :
    ∑ wy, (c.kernel ch F.hmmKernel).pairLaw (c.initLaw μ ρ) b wy *
      c.wrong k' (wy.1 j, wy.2 j) ≤ η := by
  rw [c.sum_pairLaw_mul]
  exact HMMKernel.sum_law_mul_apply_le _ hG (c.initLaw_isProb hμ hρ) hinit hη j

/-- **The frequency of errors over any number of blocks.** Let `G` be a set of triples (state of the
memory, state of the source, state of the channel) that contains the triples at the start of the
message and is never left, and let the first `k'` of the `k` letters of a block be decoded with a
probability of error at most `η` from every triple of `G`. Then the frequency of errors over `b`
blocks is at most `η + (k - k') / k`. -/
theorem errorFreqFrom_le (hμ : (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1)
    (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1)
    (hG : ∀ z ∈ G, ∀ l z', 0 < (c.kernel ch F.hmmKernel).prob z l z' → z' ∈ G)
    (hinit : ∀ z, 0 < c.initLaw μ ρ z → z ∈ G) (hk : k' ≤ k)
    (hη : ∀ z ∈ G, (c.kernel ch F.hmmKernel).nextMean (c.wrong k') z ≤ η) (b : ℕ) :
    c.errorFreqFrom ch F μ ρ b ≤ η + (k - k') / k := by
  have hν := c.initLaw_isProb hμ hρ
  set K := c.kernel ch F.hmmKernel with hK
  have hp := K.pairLaw_isProb hν b
  -- `η` is nonnegative
  have hη0 : 0 ≤ η := by
    obtain ⟨z, -, hz⟩ := (sum_pos_iff_of_nonneg fun z _ ↦ hν.1 z).1
      (by rw [hν.2]; exact zero_lt_one : 0 < ∑ z, c.initLaw μ ρ z)
    refine le_trans (sum_nonneg fun l _ ↦ sum_nonneg fun z' _ ↦ ?_) (hη z (hinit z hz))
    exact mul_nonneg (K.prob_nonneg _ _ _) (c.wrong_nonneg _ _)
  have hkk : (0 : ℝ) ≤ k - k' := by
    rw [sub_nonneg]
    exact_mod_cast hk
  -- the number of errors over the blocks
  have hcount : ∀ wy : (Fin b → Fin k → A) × (Fin b → Fin n → Y),
      ((#{p : Fin b × Fin k | c.dec (wy.2 p.1) p.2 ≠ wy.1 p.1 p.2} : ℕ) : ℝ) ≤
        ∑ j, (k * c.wrong k' (wy.1 j, wy.2 j) + (k - k')) := fun wy ↦ by
    have h1 : (#{p : Fin b × Fin k | c.dec (wy.2 p.1) p.2 ≠ wy.1 p.1 p.2} : ℕ) =
        ∑ j, #{i | c.dec (wy.2 j) i ≠ wy.1 j i} := by
      simp only [card_filter, Fintype.sum_prod_type]
    rw [h1, Nat.cast_sum]
    refine sum_le_sum fun j _ ↦ ?_
    rw [wrong]
    split_ifs with h
    · -- the errors are among the last `k - k'` letters
      have h2 : #{i | c.dec (wy.2 j) i ≠ wy.1 j i} ≤ k - k' := by
        calc _ ≤ #{i : Fin k | ¬ (i : ℕ) < k'} := card_le_card fun i hi ↦ by
              simp only [mem_filter, mem_univ, true_and] at hi ⊢
              exact fun hlt ↦ hi (h i hlt)
          _ = k - k' := by
              have h3 := card_filter_add_card_filter_not (s := (univ : Finset (Fin k)))
                fun i ↦ (i : ℕ) < k'
              have h4 : #{i : Fin k | (i : ℕ) < k'} = k' := by
                rw [Fin.card_filter_val_lt]
                exact min_eq_right hk
              rw [card_univ, Fintype.card_fin] at h3
              omega
      have h3 : ((#{i | c.dec (wy.2 j) i ≠ wy.1 j i} : ℕ) : ℝ) ≤ ((k - k' : ℕ) : ℝ) := by
        exact_mod_cast h2
      rw [Nat.cast_sub hk] at h3
      linarith
    · have h2 : #{i | c.dec (wy.2 j) i ≠ wy.1 j i} ≤ k := by
        have := card_filter_le (univ : Finset (Fin k)) fun i ↦ c.dec (wy.2 j) i ≠ wy.1 j i
        rwa [card_univ, Fintype.card_fin] at this
      have h3 : ((#{i | c.dec (wy.2 j) i ≠ wy.1 j i} : ℕ) : ℝ) ≤ k := by exact_mod_cast h2
      linarith
  have hfreq : c.errorFreqFrom ch F μ ρ b = (∑ wy, K.pairLaw (c.initLaw μ ρ) b wy *
      ((#{p : Fin b × Fin k | c.dec (wy.2 p.1) p.2 ≠ wy.1 p.1 p.2} : ℕ) : ℝ)) / (b * k) := by
    rw [hK, ← c.sum_messageLaw_eq_pairLaw ch F μ ρ b, sum_div]
    simp only [errorFreqFrom, errorFreq, mul_sum, sum_mul, sum_div]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  rw [hfreq]
  rcases Nat.eq_zero_or_pos (b * k) with h0 | h0
  · have : (b : ℝ) * k = 0 := by exact_mod_cast h0
    rw [this, div_zero]
    positivity
  have hb : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_mul_pos_right h0
  have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_mul_pos_left h0
  rw [div_le_iff₀ (mul_pos hb hk0)]
  calc _ ≤ ∑ wy, K.pairLaw (c.initLaw μ ρ) b wy *
        ∑ j, (k * c.wrong k' (wy.1 j, wy.2 j) + (k - k')) :=
        sum_le_sum fun wy _ ↦ mul_le_mul_of_nonneg_left (hcount wy) (hp.1 wy)
    _ = ∑ j : Fin b, (k * ∑ wy, K.pairLaw (c.initLaw μ ρ) b wy * c.wrong k' (wy.1 j, wy.2 j) +
          (k - k')) := by
        have h1 : ∑ wy, K.pairLaw (c.initLaw μ ρ) b wy * ((k : ℝ) - k') = k - k' := by
          rw [← sum_mul, hp.2, one_mul]
        simp only [mul_sum]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun j _ ↦ ?_
        conv_rhs => rw [← h1]
        rw [← sum_add_distrib]
        exact sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ _j : Fin b, (k * η + (k - k')) := sum_le_sum fun j _ ↦ by
        have := mul_le_mul_of_nonneg_left
          (c.sum_pairLaw_mul_wrong_le ch hμ hρ hG hinit hη j) hk0.le
        linarith
    _ = (η + (k - k') / k) * (b * k) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- **The equivocation over any number of blocks.** Let `G` be a set of triples (state of the
memory, state of the source, state of the channel) that contains the triples at the start of the
message and is never left, and let the first `k'` of the `k` letters of a block be decoded with a
probability of error at most `η` from every triple of `G`. For a source with a stationary law, the
equivocation per letter over `b ≥ 1` blocks is at most
`(log 2 + η k' log |A| + H(k letters) - H(k' letters)) / k`. -/
theorem equivocationFrom_le (hμ : MarkovChain.IsStationary F.stateMatrix μ)
    (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1)
    (hG : ∀ z ∈ G, ∀ l z', 0 < (c.kernel ch F.hmmKernel).prob z l z' → z' ∈ G)
    (hinit : ∀ z, 0 < c.initLaw μ ρ z → z ∈ G) (hk : k' ≤ k)
    (hη : ∀ z ∈ G, (c.kernel ch F.hmmKernel).nextMean (c.wrong k') z ≤ η) {b : ℕ} (hb : 0 < b) :
    c.equivocationFrom ch F μ ρ b ≤ (Real.log 2 + η * (k' * Real.log (Fintype.card A)) +
      (entropy (fun x : Fin k → A ↦ F.letterLaw μ x) -
        entropy (fun x : Fin k' → A ↦ F.letterLaw μ x))) / k := by
  classical
  have hμp : (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1 := ⟨hμ.1, hμ.2.1⟩
  have hν := c.initLaw_isProb hμp hρ
  set K := c.kernel ch F.hmmKernel with hK
  set P := K.pairLaw (c.initLaw μ ρ) b with hP
  have hp : (∀ wy, 0 ≤ P wy) ∧ ∑ wy, P wy = 1 := K.pairLaw_isProb hν b
  have hlaw := fun N ↦ F.hmmKernel.law_isProb hμp N
  simp_rw [← F.letterLaw_eq_law] at hlaw
  -- the law `q` of a block and the law `q'` of its first `k'` letters
  set τ : (Fin k → A) → Fin k' → A := fun x i ↦ x (Fin.castLE hk i) with hτ
  set q : (Fin k → A) → ℝ := fun x ↦ F.letterLaw μ x with hq
  set q' : (Fin k' → A) → ℝ := fun u ↦ F.letterLaw μ u with hq'
  have hq₀ : ∀ x, 0 ≤ q x := (hlaw k).1
  have hq'₀ : ∀ u, 0 ≤ q' u := (hlaw k').1
  have hqq' : ∀ u, ∑ x with τ x = u, q x = q' u := fun u ↦ by
    simp only [hq, hq', F.letterLaw_eq_law]
    exact F.hmmKernel.sum_law_filter_castLE μ hk u
  have hq_le : ∀ x, q x ≤ q' (τ x) := fun x ↦ by
    rw [← hqq']
    exact single_le_sum (f := q) (fun x _ ↦ hq₀ x) (mem_filter.2 ⟨mem_univ x, rfl⟩)
  -- the reference law of the first `k'` letters given the block received
  set R : ℝ := (Fintype.card (Fin k' → A) : ℝ) with hR
  set r₁ : (Fin n → Y) → (Fin k' → A) → ℝ :=
    fun y u ↦ 1 / 2 * (if u = τ (c.dec y) then 1 else 0) + 1 / 2 * (1 / R) with hr₁
  have hr₁₀ : ∀ y u, 0 ≤ r₁ y u := fun y u ↦ by
    simp only [hr₁]
    split_ifs <;> positivity
  have hr₁s : ∀ y, ∑ u, r₁ y u ≤ 1 := fun y ↦ by
    simp only [hr₁, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, ite_true, sum_const,
      card_univ, nsmul_eq_mul, mul_one]
    have : R * (1 / R) ≤ 1 := by rw [mul_one_div]; exact div_self_le_one R
    linarith
  set f : (Fin n → Y) → (Fin k → A) → ℝ := fun y x ↦ r₁ y (τ x) * (q x / q' (τ x)) with hf
  have hf₀ : ∀ y x, 0 ≤ f y x := fun y x ↦
    mul_nonneg (hr₁₀ _ _) (div_nonneg (hq₀ _) (hq'₀ _))
  have hfs : ∀ y, ∑ x, f y x ≤ 1 := fun y ↦ by
    rw [← sum_fiberwise univ τ]
    refine (sum_le_sum fun u _ ↦ ?_).trans (hr₁s y)
    calc ∑ x with τ x = u, f y x = ∑ x with τ x = u, r₁ y u * (q x / q' u) :=
          sum_congr rfl fun x hx ↦ by simp only [hf, (mem_filter.1 hx).2]
      _ = r₁ y u * (q' u / q' u) := by rw [← mul_sum, ← sum_div, hqq']
      _ ≤ r₁ y u := mul_le_of_le_one_right (hr₁₀ y u) (div_self_le_one _)
  -- the blocks of a message of positive probability have a positive probability
  have hqpos : ∀ wy, 0 < P wy → ∀ j, 0 < q (wy.1 j) := fun wy hwy j ↦ by
    have h := c.sum_pairLaw_mul_fst ch F hμ hρ.2 j fun x ↦ if x = wy.1 j then 1 else 0
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at h
    change 0 < F.letterLaw μ (wy.1 j)
    rw [← h]
    refine lt_of_lt_of_le hwy (le_trans (by simp [hP, hK]) (single_le_sum (f := fun wy' :
      (Fin b → Fin k → A) × (Fin b → Fin n → Y) ↦ if wy'.1 j = wy.1 j then P wy' else 0)
      (fun wy' _ ↦ ?_) (mem_univ wy)))
    split_ifs
    · exact hp.1 wy'
    · exact le_rfl
  have hRpos : ∀ u : Fin k' → A, 0 < R := fun u ↦ by
    rw [hR]
    exact_mod_cast Fintype.card_pos_iff.2 ⟨u⟩
  have hr₁pos : ∀ y u, 0 < r₁ y u := fun y u ↦ by
    have := hRpos u
    simp only [hr₁]
    split_ifs <;> positivity
  have hfpos : ∀ wy, 0 < P wy → ∀ j, 0 < f (wy.2 j) (wy.1 j) := fun wy hwy j ↦
    mul_pos (hr₁pos _ _) (div_pos (hqpos wy hwy j) ((hqpos wy hwy j).trans_le (hq_le _)))
  -- Gibbs' inequality
  have hsw : (∀ yw, 0 ≤ swapDist P yw) ∧ ∑ yw, swapDist P yw = 1 :=
    ⟨fun yw ↦ hp.1 _, by rw [← hp.2]; exact (Equiv.prodComm _ _).sum_comp P⟩
  have hgibbs := condEntropy_le_neg_sum_mul_log hsw (r := fun y w ↦ ∏ j, f (y j) (w j))
    (fun y w ↦ prod_nonneg fun j _ ↦ hf₀ _ _)
    (fun y ↦ by
      rw [sum_prod_apply fun j x ↦ f (y j) x]
      exact prod_le_one₀ (fun j _ ↦ sum_nonneg fun x _ ↦ hf₀ _ _) fun j _ ↦ hfs _)
    (fun y w h0 ↦ by
      by_contra hne
      exact (prod_pos fun j _ ↦ hfpos (w, y) ((hp.1 _).lt_of_ne' hne) j).ne' h0)
  set ℓ := (k' : ℝ) * Real.log (Fintype.card A) with hℓ
  have hℓ0 : 0 ≤ ℓ := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have hlogR : Real.log R = ℓ := by
    rw [hR, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  -- the logarithm of the reference law
  have hlogr : ∀ y x, -Real.log (r₁ y (τ x)) ≤ Real.log 2 + c.wrong k' (x, y) * ℓ := fun y x ↦ by
    have hR0 := hRpos (τ x)
    have hR1 : 0 < 1 / R := one_div_pos.2 hR0
    rw [wrong]
    split_ifs with h
    · have hτx : τ x = τ (c.dec y) := funext fun i ↦ (h (Fin.castLE hk i) i.2).symm
      have h1 : (1 : ℝ) / 2 ≤ r₁ y (τ x) := by
        simp only [hr₁, hτx, ite_true]
        linarith
      have := Real.log_le_log (by norm_num) h1
      rw [one_div, Real.log_inv] at this
      linarith
    · have h1 : (2 * R)⁻¹ ≤ r₁ y (τ x) := by
        have : (2 * R)⁻¹ = 1 / 2 * (1 / R) := by field_simp
        rw [this]
        simp only [hr₁]
        split_ifs <;> linarith
      have := Real.log_le_log (by positivity) h1
      rw [Real.log_inv, Real.log_mul two_ne_zero hR0.ne', hlogR] at this
      linarith
  -- the entropy of the letters that follow the first `k'`
  have hrest : ∑ x, q x * -Real.log (q x / q' (τ x)) = entropy q - entropy q' := by
    have h1 : ∀ x, q x * -Real.log (q x / q' (τ x)) =
        Real.negMulLog (q x) + q x * Real.log (q' (τ x)) := fun x ↦ by
      rcases (hq₀ x).eq_or_lt with h | h
      · rw [← h]; simp
      · rw [Real.log_div h.ne' (h.trans_le (hq_le x)).ne', Real.negMulLog]
        ring
    have h2 : ∑ x, q x * Real.log (q' (τ x)) = -entropy q' := by
      rw [← sum_fiberwise univ τ, entropy, ← sum_neg_distrib]
      refine sum_congr rfl fun u _ ↦ ?_
      calc _ = ∑ x with τ x = u, q x * Real.log (q' u) :=
            sum_congr rfl fun x hx ↦ by rw [(mem_filter.1 hx).2]
        _ = _ := by rw [← sum_mul, hqq', Real.negMulLog]; ring
    simp only [h1, sum_add_distrib, h2, entropy]
    ring
  have hmain : condEntropy (swapDist P) ≤ b * (Real.log 2 + η * ℓ + (entropy q - entropy q')) := by
    refine hgibbs.trans ?_
    calc -∑ yw, swapDist P yw * Real.log (∏ j, f (yw.1 j) (yw.2 j))
        = ∑ wy, P wy * -Real.log (∏ j, f (wy.2 j) (wy.1 j)) := by
          rw [← sum_neg_distrib, ← (Equiv.prodComm _ _).sum_comp]
          exact sum_congr rfl fun wy _ ↦ by simp [swapDist]
      _ ≤ ∑ wy, P wy * ∑ j, (Real.log 2 + c.wrong k' (wy.1 j, wy.2 j) * ℓ +
            -Real.log (q (wy.1 j) / q' (τ (wy.1 j)))) := by
          refine sum_le_sum fun wy _ ↦ ?_
          rcases (hp.1 wy).eq_or_lt with h | h
          · rw [← h, zero_mul, zero_mul]
          refine mul_le_mul_of_nonneg_left ?_ h.le
          rw [Real.log_prod fun j _ ↦ (hfpos wy h j).ne', ← sum_neg_distrib]
          refine sum_le_sum fun j _ ↦ ?_
          have h1 := (hqpos wy h j)
          simp only [hf]
          rw [Real.log_mul (hr₁pos _ _).ne' (div_pos h1 (h1.trans_le (hq_le _))).ne']
          have := hlogr (wy.2 j) (wy.1 j)
          linarith
      _ = ∑ j : Fin b, (Real.log 2 + (∑ wy, P wy * c.wrong k' (wy.1 j, wy.2 j)) * ℓ +
            ∑ wy, P wy * -Real.log (q (wy.1 j) / q' (τ (wy.1 j)))) := by
          simp only [mul_sum]
          rw [Finset.sum_comm]
          refine sum_congr rfl fun j _ ↦ ?_
          simp only [mul_add, sum_add_distrib, ← sum_mul, hp.2, one_mul]
          simp only [← mul_assoc, ← sum_mul]
      _ ≤ ∑ _j : Fin b, (Real.log 2 + η * ℓ + (entropy q - entropy q')) := by
          refine sum_le_sum fun j _ ↦ ?_
          have h1 := mul_le_mul_of_nonneg_right
            (c.sum_pairLaw_mul_wrong_le ch hμp hρ hG hinit hη j) hℓ0
          have h2 := c.sum_pairLaw_mul_fst ch F hμ hρ.2 j fun x ↦ -Real.log (q x / q' (τ x))
          have h3 : ∑ wy, P wy * -Real.log (q (wy.1 j) / q' (τ (wy.1 j))) =
              entropy q - entropy q' := h2.trans hrest
          rw [h3]
          linarith
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [equivocationFrom, c.sum_messageLaw_eq_pairLaw ch F μ ρ b]
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · have : (k : ℝ) = 0 := by exact_mod_cast h0
    simp [this]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast h0
  rw [div_le_div_iff₀ (mul_pos hb' hk0) hk0]
  have := mul_le_mul_of_nonneg_right hmain hk0.le
  calc _ ≤ _ := this
    _ = _ := by ring

end Mean

end MemoryCode

end InformationTheory
