module

public import InformationTheory.Sources.Unifilar

/-! # The source of order `k` with given statistics

A stationary family of laws `p` of blocks of letters determines a source whose states are the blocks
of `k` letters: in the state `b` it produces the letter `a` with probability `p(b a) / p(b)`, and it
moves to the last `k` letters of `b a`. This source of order `k` gives the blocks of `k + 1`
letters the probabilities `p`, and its entropy per letter is the conditional entropy `F_{k+1}` of a
letter given the `k` letters before it. It has the largest entropy per letter among the stationary
laws with these probabilities of the blocks of `k + 1` letters, and it is the only one with this
entropy.

The reason is that `log m(w)`, for the law `m` of the source of order `k`, is a sum of terms that
depend on `k + 1` successive letters of `w`; its mean is the same under every stationary law with
these statistics, and Gibbs's inequality compares the entropies.

## Main definitions

* `IsStationaryLaw.markovSource hp k`: the source of order `k`.

## Main results

* `IsStationaryLaw.markovSource_isStationary`: its stationary law is that of the blocks of `k`
  letters.
* `IsStationaryLaw.markovSource_wordProb`: it has the statistics of `p` up to `k + 1` letters.
* `IsStationaryLaw.markovSource_entropy`: its entropy is `F_{k+1}`.
* `IsStationaryLaw.sum_mul_log_markovSource`: the mean of the logarithm of its probabilities under
  the laws with the same statistics.
* `IsStationaryLaw.le_entropy_markovSource`, `IsStationaryLaw.eq_markovSource`: the maximum of the
  entropy, and its uniqueness.
-/

@[expose] public section

open Filter Topology Finset

namespace InformationTheory

variable {A : Type*} [Fintype A]

/-- Two consistent families of laws that agree on the blocks of `n` letters agree on the shorter
blocks. -/
theorem IsConsistentLaw.eq_of_le {p q : (N : ℕ) → (Fin N → A) → ℝ} (hp : IsConsistentLaw p)
    (hq : IsConsistentLaw q) {n : ℕ} (h : q n = p n) {N : ℕ} (hN : N ≤ n) : q N = p N := by
  induction hN using Nat.decreasingInduction with
  | self => exact h
  | of_succ N _ ih =>
    funext w
    rw [← hp.sum_snoc N w, ← hq.sum_snoc N w, ih]

namespace IsStationaryLaw

variable {p : (N : ℕ) → (Fin N → A) → ℝ}

/-- **The source of order `k`** with the statistics `p`: its states are the blocks of `k` letters;
in the state `b` it produces the letter `a` with probability `p(b a) / p(b)`, and moves to the last
`k` letters of `b a`. In the states of probability zero, which do not occur, the letters have the
law `p 1`. -/
noncomputable def markovSource (hp : IsStationaryLaw p) (k : ℕ) :
    UnifilarSource (Fin k → A) A where
  prob b a := open Classical in
    if 0 < p k b then p (k + 1) (Fin.snoc b a) / p k b else p 1 fun _ ↦ a
  prob_nonneg b a := by
    split_ifs
    · exact div_nonneg (hp.nonneg _ _) (hp.nonneg _ _)
    · exact hp.nonneg _ _
  sum_prob b := by
    split_ifs with h
    · rw [← sum_div, hp.sum_snoc, div_self h.ne']
    · rw [← hp.sum_eq_one 1]
      exact (Equiv.funUnique (Fin 1) A).symm.sum_comp (p 1)
  next b a := Fin.tail (Fin.snoc b a : Fin (k + 1) → A)

variable (hp : IsStationaryLaw p) (k : ℕ)

theorem mul_markovSource_prob (b : Fin k → A) (a : A) :
    p k b * (hp.markovSource k).prob b a = p (k + 1) (Fin.snoc b a) := by
  rcases (hp.nonneg k b).eq_or_lt with h | h
  · have h1 : p (k + 1) (Fin.snoc b a) ≤ p k b := by
      rw [← hp.sum_snoc k b]
      exact single_le_sum (f := fun a ↦ p (k + 1) (Fin.snoc b a))
        (fun a _ ↦ hp.nonneg (k + 1) _) (mem_univ a)
    rw [← h] at h1 ⊢
    rw [zero_mul]
    exact le_antisymm (hp.nonneg _ _) h1
  · simp only [markovSource, ite_eq_left h]
    exact mul_div_cancel₀ _ h.ne'

/-- The law of the blocks of `k` letters is stationary for the source of order `k`. -/
theorem markovSource_isStationary [DecidableEq A] :
    MarkovChain.IsStationary (hp.markovSource k).stateMatrix (p k) := by
  refine ⟨hp.nonneg k, hp.sum_eq_one k, funext fun c ↦ ?_⟩
  simp only [Matrix.vecMul, dotProduct, UnifilarSource.stateMatrix, sum_filter, mul_sum, mul_ite,
    mul_zero, hp.mul_markovSource_prob]
  change ∑ b, ∑ a, (if Fin.tail (Fin.snoc b a : Fin (k + 1) → A) = c then
    p (k + 1) (Fin.snoc b a) else 0) = p k c
  rw [← sum_block_snoc fun x : Fin (k + 1) → A ↦ if Fin.tail x = c then p (k + 1) x else 0,
    sum_block_cons, ← hp.sum_cons k c]
  simp

/-- After the letters `l`, the state is the block of the last `k` letters of the initial state
followed by `l`. -/
private theorem markovSource_stateAfter (b : Fin k → A) (l : List A) (i : Fin k) :
    (List.ofFn b ++ l)[l.length + i.val]? = some ((hp.markovSource k).stateAfter b l i) := by
  induction l generalizing b with
  | nil => simp [UnifilarSource.stateAfter]
  | cons a l ih =>
    have h : List.ofFn b ++ a :: l = (Fin.snoc b a : Fin (k + 1) → A) 0 ::
        (List.ofFn (Fin.tail (Fin.snoc b a : Fin (k + 1) → A)) ++ l) := by
      rw [← List.singleton_append, ← List.append_assoc, ← UnifilarSource.ofFn_block_snoc,
        List.ofFn_succ]
      rfl
    rw [h, List.length_cons, show l.length + 1 + i.val = l.length + i.val + 1 by omega,
      List.getElem?_cons_succ, ih]
    rfl

private theorem markovSource_stateAfter_ofFn (b : Fin k → A) {N : ℕ} (hN : k ≤ N)
    (w : Fin N → A) : (hp.markovSource k).stateAfter b (List.ofFn w) =
      fun i : Fin k ↦ w ⟨N - k + i, by omega⟩ := by
  funext i
  have h := hp.markovSource_stateAfter k b (List.ofFn w) i
  rw [List.getElem?_append_right (by simp; omega)] at h
  simp only [List.length_ofFn] at h
  rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_ofFn] at h
  rw [← Option.some_injective _ h]
  exact congrArg w (Fin.ext (by simp only; omega))

/-- The letters after the first `k`: each has its probability given the `k` letters before it. -/
private theorem markovSource_wordProb_succ {N : ℕ} (hN : k ≤ N) (x : Fin (N + 1) → A) :
    (hp.markovSource k).wordProb (p k) x =
      (hp.markovSource k).wordProb (p k) (Fin.init x) *
        (hp.markovSource k).prob (fun i : Fin k ↦ x ⟨N - k + i, by omega⟩) (x (Fin.last N)) := by
  conv_lhs => rw [← Fin.snoc_init_self x]
  simp only [UnifilarSource.wordProb, UnifilarSource.ofFn_block_snoc,
    UnifilarSource.probFrom_append, UnifilarSource.probFrom, mul_one,
    hp.markovSource_stateAfter_ofFn k _ hN, sum_mul, mul_assoc]
  rfl

/-- The law of the state after any number of letters is that of the blocks of `k` letters. -/
private theorem sum_markovSource_stateAfter (n : ℕ) (f : (Fin k → A) → ℝ) :
    ∑ b, p k b * ∑ w : Fin n → A, (hp.markovSource k).probFrom b (List.ofFn w) *
      f ((hp.markovSource k).stateAfter b (List.ofFn w)) = ∑ b, p k b * f b := by
  classical
  induction n generalizing f with
  | zero => simp [UnifilarSource.probFrom, UnifilarSource.stateAfter]
  | succ n ih =>
    have h1 : ∀ b, ∑ w : Fin (n + 1) → A, (hp.markovSource k).probFrom b (List.ofFn w) *
        f ((hp.markovSource k).stateAfter b (List.ofFn w)) =
        ∑ w : Fin n → A, (hp.markovSource k).probFrom b (List.ofFn w) *
          ∑ t, (hp.markovSource k).stateMatrix
            ((hp.markovSource k).stateAfter b (List.ofFn w)) t * f t := fun b ↦ by
      rw [sum_block_snoc]
      refine sum_congr rfl fun w _ ↦ ?_
      rw [← (hp.markovSource k).sum_prob_mul_next, mul_sum]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [UnifilarSource.ofFn_block_snoc, UnifilarSource.probFrom_append,
        UnifilarSource.stateAfter_append, UnifilarSource.probFrom, UnifilarSource.probFrom,
        mul_one, mul_assoc]
      rfl
    simp only [h1]
    rw [ih fun s ↦ ∑ t, (hp.markovSource k).stateMatrix s t * f t]
    have h2 := (hp.markovSource_isStationary k).2.2
    conv_rhs => rw [← h2]
    simp only [Matrix.vecMul, dotProduct, mul_sum, sum_mul, mul_assoc]
    exact sum_comm

/-- The source of order `k` gives the blocks of at most `k + 1` letters the probabilities `p`. -/
theorem markovSource_wordProb {N : ℕ} (hN : N ≤ k + 1) :
    (fun w : Fin N → A ↦ (hp.markovSource k).wordProb (p k) w) = p N := by
  classical
  have hs := (hp.markovSource k).isStationaryLaw_wordProb (hp.markovSource_isStationary k)
  have hk : ∀ w : Fin k → A, (hp.markovSource k).wordProb (p k) w = p k w := fun w₀ ↦ by
    have h := hp.sum_markovSource_stateAfter k k fun c ↦ if c = w₀ then 1 else 0
    simp only [hp.markovSource_stateAfter_ofFn k _ le_rfl, Nat.sub_self, zero_add, Fin.eta] at h
    simpa [UnifilarSource.wordProb] using h
  refine hp.toIsConsistentLaw.eq_of_le hs.toIsConsistentLaw (n := k + 1) (funext fun x ↦ ?_) hN
  rw [hp.markovSource_wordProb_succ k le_rfl, hk, ← Fin.snoc_init_self x]
  simp only [Nat.sub_self, zero_add, Fin.init_snoc, Fin.snoc_last]
  rw [← hp.mul_markovSource_prob]
  congr 2
  funext i
  exact Fin.snoc_castSucc (α := fun _ ↦ A) _ _ i

section SameStatistics

variable {q : (N : ℕ) → (Fin N → A) → ℝ}

/-- A block that a stationary law with the statistics of `p` can produce can be produced by the
source of order `k`. -/
theorem markovSource_wordProb_pos (hq : IsStationaryLaw q) (h : q (k + 1) = p (k + 1)) {N : ℕ}
    {w : Fin N → A} (hw : 0 < q N w) : 0 < (hp.markovSource k).wordProb (p k) w := by
  have hsmall : ∀ {N : ℕ} {w : Fin N → A}, N ≤ k + 1 → 0 < q N w →
      0 < (hp.markovSource k).wordProb (p k) w := fun {N w} hN hw ↦ by
    rw [congrFun (hp.markovSource_wordProb k hN) w]
    rwa [hp.toIsConsistentLaw.eq_of_le hq.toIsConsistentLaw h hN] at hw
  induction N with
  | zero => exact hsmall (by omega) hw
  | succ N ih =>
    rcases Nat.lt_or_ge N k with hN | hN
    · exact hsmall (by omega) hw
    rw [hp.markovSource_wordProb_succ k hN]
    have h1 : 0 < q N (Fin.init w) := by
      refine hw.trans_le ?_
      rw [← hq.sum_snoc N (Fin.init w)]
      conv_lhs => rw [← Fin.snoc_init_self w]
      exact single_le_sum (f := fun a ↦ q (N + 1) (Fin.snoc (Fin.init w) a))
        (fun a _ ↦ hq.nonneg (N + 1) _) (mem_univ _)
    refine mul_pos (ih h1) ?_
    have h2 := hq.pos_window (n := k + 1) (N - k) (by omega) hw
    rw [h, ← Fin.snoc_init_self fun i : Fin (k + 1) ↦ w ⟨N - k + i, by omega⟩,
      ← hp.mul_markovSource_prob] at h2
    refine (pos_of_mul_pos_right h2 (hp.nonneg _ _)).trans_eq
      (congrArg₂ _ rfl (congrArg w (Fin.ext ?_)))
    simp only [Fin.val_last]
    omega

/-- One more letter changes the mean of the logarithm of the probabilities of the source of order
`k` by the same amount, under all the stationary laws with the statistics of `p`. -/
private theorem sum_mul_log_succ (hq : IsStationaryLaw q) (h : q (k + 1) = p (k + 1)) {N : ℕ}
    (hN : k ≤ N) : ∑ x, q (N + 1) x * Real.log ((hp.markovSource k).wordProb (p k) x) =
      ∑ w, q N w * Real.log ((hp.markovSource k).wordProb (p k) w) +
        ∑ v, p (k + 1) v * Real.log ((hp.markovSource k).prob (Fin.init v) (v (Fin.last k))) := by
  have h1 : ∀ x : Fin (N + 1) → A,
      q (N + 1) x * Real.log ((hp.markovSource k).wordProb (p k) x) =
        q (N + 1) x * Real.log ((hp.markovSource k).wordProb (p k) (Fin.init x)) +
          q (N + 1) x * Real.log ((hp.markovSource k).prob (fun i : Fin k ↦ x ⟨N - k + i, by omega⟩)
            (x (Fin.last N))) := fun x ↦ by
    rcases (hq.nonneg _ x).eq_or_lt with h0 | h0
    · simp [← h0]
    · have h2 := hp.markovSource_wordProb_pos k hq h h0
      rw [hp.markovSource_wordProb_succ k hN] at h2 ⊢
      have h3 := pos_of_mul_pos_left h2 ((hp.markovSource k).prob_nonneg _ _)
      have h4 := pos_of_mul_pos_right h2 h3.le
      rw [Real.log_mul h3.ne' h4.ne', mul_add]
  have h2 := hq.sum_mul_window (n := k + 1) (N - k) (show N - k + (k + 1) ≤ N + 1 by omega)
    fun v ↦ Real.log ((hp.markovSource k).prob (Fin.init v) (v (Fin.last k)))
  rw [h] at h2
  simp only [h1, sum_add_distrib]
  rw [← h2, sum_block_snoc]
  congr 1
  · refine sum_congr rfl fun w _ ↦ ?_
    simp only [Fin.init_snoc, ← sum_mul, hq.sum_snoc]
  · refine sum_congr rfl fun x _ ↦ ?_
    congr 3
    exact congrArg x (Fin.ext (by simp only [Fin.val_last]; omega))

/-- The mean of the logarithm of the probability of a block under the source of order `k` is the
same for every stationary law with the statistics of `p`: it is minus the entropy of the block under
the source of order `k`. -/
theorem sum_mul_log_markovSource (hq : IsStationaryLaw q) (h : q (k + 1) = p (k + 1)) (N : ℕ) :
    -∑ w, q N w * Real.log ((hp.markovSource k).wordProb (p k) w) =
      entropy fun w : Fin N → A ↦ (hp.markovSource k).wordProb (p k) w := by
  classical
  have hs := (hp.markovSource k).isStationaryLaw_wordProb (hp.markovSource_isStationary k)
  have hm := hp.markovSource_wordProb k le_rfl
  suffices h1 : ∑ w, q N w * Real.log ((hp.markovSource k).wordProb (p k) w) =
      ∑ w : Fin N → A, (hp.markovSource k).wordProb (p k) w *
        Real.log ((hp.markovSource k).wordProb (p k) w) by
    rw [h1, entropy, ← sum_neg_distrib]
    exact sum_congr rfl fun w _ ↦ by rw [Real.negMulLog]; ring
  induction N with
  | zero =>
    exact sum_congr rfl fun w _ ↦ by rw [hq.zero, hs.zero]
  | succ N ih =>
    rcases Nat.lt_or_ge N k with hN | hN
    · rw [hp.toIsConsistentLaw.eq_of_le hq.toIsConsistentLaw h (by omega),
        ← hp.markovSource_wordProb k (show N + 1 ≤ k + 1 by omega)]
    · rw [hp.sum_mul_log_succ k hq h hN, ih, hp.sum_mul_log_succ k hs hm hN]

end SameStatistics

/-- The entropy per letter of the source of order `k` is the conditional entropy `F_{k+1}` of a
letter given the `k` letters before it. -/
theorem markovSource_entropy :
    (hp.markovSource k).entropy (p k) = lawCondEntropy p (k + 1) := by
  classical
  have hπ := hp.markovSource_isStationary k
  have hs := (hp.markovSource k).isStationaryLaw_wordProb hπ
  have hm := hp.markovSource_wordProb k le_rfl
  have hstep : ∀ N, k ≤ N → lawCondEntropy (fun N (w : Fin N → A) ↦
      (hp.markovSource k).wordProb (p k) w) (N + 1) =
      -∑ v, p (k + 1) v *
        Real.log ((hp.markovSource k).prob (Fin.init v) (v (Fin.last k))) := fun N hN ↦ by
    rw [hs.lawCondEntropy_succ, ← hp.sum_mul_log_markovSource k hs hm,
      ← hp.sum_mul_log_markovSource k hs hm, hp.sum_mul_log_succ k hs hm hN]
    ring
  have hk : lawCondEntropy (fun N (w : Fin N → A) ↦ (hp.markovSource k).wordProb (p k) w) (k + 1) =
      lawCondEntropy p (k + 1) := by
    rw [hs.lawCondEntropy_succ, hp.lawCondEntropy_succ, hm,
      hp.markovSource_wordProb k (Nat.le_succ k)]
  refine tendsto_nhds_unique ((hp.markovSource k).tendsto_condLetterEntropy hπ)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop (k + 1)] with N hN
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ N by omega)
  exact hk.symm.trans ((hstep k le_rfl).trans (hstep n (by omega)).symm)

variable {q : (N : ℕ) → (Fin N → A) → ℝ}

/-- **The source of order `k` has the largest entropy per letter** among the stationary laws with
the same probabilities of the blocks of `k + 1` letters. -/
theorem le_entropy_markovSource (hq : IsStationaryLaw q) (h : q (k + 1) = p (k + 1)) {H : ℝ}
    (hH : Tendsto (lawBlockEntropy q) atTop (𝓝 H)) : H ≤ (hp.markovSource k).entropy (p k) := by
  classical
  have hs := (hp.markovSource k).isStationaryLaw_wordProb (hp.markovSource_isStationary k)
  refine le_of_tendsto_of_tendsto' hH
    ((hp.markovSource k).tendsto_blockEntropy (hp.markovSource_isStationary k)) fun N ↦ ?_
  have h1 := (entropy_le_neg_sum_mul_log ⟨hq.nonneg N, hq.sum_eq_one N⟩
    ⟨hs.nonneg N, hs.sum_eq_one N⟩ fun w hw ↦ by
      by_contra h0
      exact (hp.markovSource_wordProb_pos k hq h ((hq.nonneg N w).lt_of_ne' h0)).ne' hw).1
  rw [hp.sum_mul_log_markovSource k hq h] at h1
  exact div_le_div_of_nonneg_right h1 (Nat.cast_nonneg N)

/-- **The source of order `k` is the only one with the largest entropy per letter** among the
stationary laws with the same probabilities of the blocks of `k + 1` letters. If the entropy of `q`
is `F_{k+1}`, no conditional entropy `F_N` of `q` with `N > k` is smaller; so the blocks have at
least the entropy that they have under the source of order `k`, and the case of equality of Gibbs's
inequality applies. -/
theorem eq_markovSource (hq : IsStationaryLaw q) (h : q (k + 1) = p (k + 1))
    (hH : Tendsto (lawBlockEntropy q) atTop (𝓝 ((hp.markovSource k).entropy (p k)))) (N : ℕ)
    (w : Fin N → A) : q N w = (hp.markovSource k).wordProb (p k) w := by
  classical
  have hs := (hp.markovSource k).isStationaryLaw_wordProb (hp.markovSource_isStationary k)
  rcases Nat.lt_or_ge N (k + 1) with hN | hN
  · rw [hp.toIsConsistentLaw.eq_of_le hq.toIsConsistentLaw h hN.le,
      ← hp.markovSource_wordProb k hN.le]
  have hF : ∀ n, k ≤ n → lawCondEntropy (fun N (w : Fin N → A) ↦
      (hp.markovSource k).wordProb (p k) w) (n + 1) ≤ lawCondEntropy q (n + 1) := fun n hn ↦ by
    have h1 := hs.antitone_lawCondEntropy (show 1 ≤ k + 1 by omega) (show k + 1 ≤ n + 1 by omega)
    have h2 : lawCondEntropy (fun N (w : Fin N → A) ↦ (hp.markovSource k).wordProb (p k) w)
        (k + 1) = (hp.markovSource k).entropy (p k) := by
      rw [hp.markovSource_entropy, hs.lawCondEntropy_succ, hp.lawCondEntropy_succ,
        hp.markovSource_wordProb k le_rfl, hp.markovSource_wordProb k (Nat.le_succ k)]
    obtain ⟨H, hFlim, hGlim⟩ := hq.exists_tendsto
    obtain rfl := tendsto_nhds_unique hGlim hH
    refine (h1.trans h2.le).trans (le_of_tendsto hFlim ?_)
    filter_upwards [eventually_ge_atTop (n + 1)] with M hM
    exact hq.antitone_lawCondEntropy (by omega) hM
  have hent : ∀ n, k + 1 ≤ n → entropy (fun w : Fin n → A ↦
      (hp.markovSource k).wordProb (p k) w) ≤ entropy (q n) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rw [h, hp.markovSource_wordProb k le_rfl]
    | succ n hn ih =>
      have h1 := hF n (by omega)
      rw [hs.lawCondEntropy_succ, hq.lawCondEntropy_succ] at h1
      linarith
  obtain ⟨h1, h2⟩ := entropy_le_neg_sum_mul_log ⟨hq.nonneg N, hq.sum_eq_one N⟩
    ⟨hs.nonneg N, hs.sum_eq_one N⟩ fun w hw ↦ by
      by_contra h0
      exact (hp.markovSource_wordProb_pos k hq h ((hq.nonneg N w).lt_of_ne' h0)).ne' hw
  rw [hp.sum_mul_log_markovSource k hq h] at h1 h2
  exact h2.1 (le_antisymm h1 (hent N hN)) w

end IsStationaryLaw

end InformationTheory
