module

public import InformationTheory.Channels.Basic
public import InformationTheory.Channels.HiddenMarkov
public import InformationTheory.Channels.LargeNumbers

/-! # Indecomposable channels forget their initial state

A hidden Markov source of letters `K`, with states `S`, feeds a finite-state channel with states
`Q`: the pair (state of the source, state of the channel) and the pairs (input, output) form one
hidden Markov kernel (`FiniteStateChannel.feedKernel`). Its transition probabilities over `t` steps
are the sums, over the blocks `w` of `t` letters, of the probability that the source emits `w` and
ends in `s'` times the probability that `w` leads the channel from `α` to `β`.

When the channel is indecomposable, the second factor depends little on `α` for long blocks,
uniformly in `w`. So the laws of the pair of states from two initial laws with the same law of the
state of the source merge, uniformly in the initial laws. Hence:

* the pair has at most one stationary law when the source has at most one;
* the mutual information of the first `N` inputs and outputs, from two such initial laws, differs by
  at most `ε N` for large `N`: a shift by `t` changes the entropy of a block by at most `t log |L|`,
  and a change of the initial law of total variation `η` by at most `η N log |L| + log 2`.

A finite chain in which every state leads to one state `s₀` has at most one stationary law.

## Main definitions

* `FiniteStateChannel.feedKernel ch K`

## Main results

* `MarkovChain.IsStationary.eq_of_forall_exists_pow_pos`
* `HMMKernel.hasOneReachableClass_of_unique`
* `FiniteStateChannel.IsIndecomposable.exists_sum_abs_vecMul_sub_le`
* `FiniteStateChannel.IsIndecomposable.eq_of_isStationary_feedKernel`
* `FiniteStateChannel.IsIndecomposable.exists_abs_mutualInfo_sub_le`
-/

@[expose] public section

open Filter Topology Finset

namespace MarkovChain

variable {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}

/-- A nonnegative invariant vector that vanishes at a state to which every state leads is zero. -/
private theorem eq_zero_of_forall_exists_pow_pos (hP : P ∈ Matrix.rowStochastic ℝ S) {s₀ : S}
    (h : ∀ s, ∃ k, 0 < (P ^ k) s s₀) {u : S → ℝ} (hu : ∀ s, 0 ≤ u s)
    (huP : Matrix.vecMul u P = u) (h0 : u s₀ = 0) (s : S) : u s = 0 := by
  have hpow : ∀ k : ℕ, Matrix.vecMul u (P ^ k) = u := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, huP]
  obtain ⟨k, hk⟩ := h s
  have h1 : u s * (P ^ k) s s₀ ≤ u s₀ := by
    conv_rhs => rw [← hpow k]
    exact single_le_sum (f := fun r ↦ u r * (P ^ k) r s₀) (fun r _ ↦ mul_nonneg (hu r)
      (Matrix.nonneg_of_mem_rowStochastic (pow_mem hP k))) (mem_univ s)
  rw [h0] at h1
  exact le_antisymm (le_of_mul_le_mul_right (by simpa using h1) hk) (hu s)

/-- **A chain in which every state leads to `s₀` has at most one stationary law.** Proof: for the
difference `d` of two stationary laws, `|d| ≤ |d| P` with equal sums, so `|d| + d` and `|d| - d` are
invariant; one of them vanishes at `s₀`, hence everywhere, and `d`, of constant sign and of sum
zero, is zero. -/
theorem IsStationary.eq_of_forall_exists_pow_pos (hP : P ∈ Matrix.rowStochastic ℝ S) {s₀ : S}
    (h : ∀ s, ∃ k, 0 < (P ^ k) s s₀) {π π' : S → ℝ} (hπ : IsStationary P π)
    (hπ' : IsStationary P π') : π = π' := by
  have hP0 : ∀ s t, 0 ≤ P s t := fun s t ↦ Matrix.nonneg_of_mem_rowStochastic hP
  set d : S → ℝ := fun s ↦ π s - π' s with hd
  have hdP : Matrix.vecMul d P = d := by
    have : d = π - π' := rfl
    rw [this, Matrix.sub_vecMul, hπ.2.2, hπ'.2.2]
  have hd0 : ∑ s, d s = 0 := by rw [hd, sum_sub_distrib, hπ.2.1, hπ'.2.1, sub_self]
  set a : S → ℝ := fun s ↦ |d s| with ha
  have h1 : ∀ t, a t ≤ Matrix.vecMul a P t := fun t ↦ by
    calc a t = |∑ s, d s * P s t| := by
          rw [ha]; exact congrArg abs (congrFun hdP t).symm
      _ ≤ ∑ s, |d s * P s t| := abs_sum_le_sum_abs _ _
      _ = Matrix.vecMul a P t := sum_congr rfl fun s _ ↦ by rw [abs_mul, abs_of_nonneg (hP0 s t)]
  have h2 : ∑ t, a t = ∑ t, Matrix.vecMul a P t := by
    simp only [Matrix.vecMul, dotProduct]
    rw [sum_comm]
    simp_rw [← mul_sum, Matrix.sum_row_of_mem_rowStochastic hP, mul_one]
  have haP : Matrix.vecMul a P = a := funext fun t ↦
    (((sum_eq_sum_iff_of_le fun t _ ↦ h1 t).1 h2) t (mem_univ t)).symm
  have hplus : Matrix.vecMul (a + d) P = a + d := by rw [Matrix.add_vecMul, haP, hdP]
  have hminus : Matrix.vecMul (a - d) P = a - d := by rw [Matrix.sub_vecMul, haP, hdP]
  have hprod : (a + d) s₀ = 0 ∨ (a - d) s₀ = 0 := by
    rcases le_total 0 (d s₀) with h0 | h0
    · right; simp [ha, abs_of_nonneg h0]
    · left; simp [ha, abs_of_nonpos h0]
  have hzero : ∀ s, d s = 0 := by
    rcases hprod with h0 | h0
    · have hz := eq_zero_of_forall_exists_pow_pos hP h
        (fun s ↦ by simpa [ha] using neg_le_iff_add_nonneg'.1 (neg_abs_le (d s))) hplus h0
      have hneg : ∀ s, 0 ≤ -d s := fun s ↦ by
        have := hz s
        simp only [Pi.add_apply, ha] at this
        linarith [abs_nonneg (d s)]
      have := (sum_eq_zero_iff_of_nonneg fun s _ ↦ hneg s).1
        (by rw [sum_neg_distrib, hd0, neg_zero])
      exact fun s ↦ neg_eq_zero.1 (this s (mem_univ s))
    · have hz := eq_zero_of_forall_exists_pow_pos hP h
        (fun s ↦ by simpa [ha] using sub_nonneg.2 (le_abs_self (d s))) hminus h0
      have hpos : ∀ s, 0 ≤ d s := fun s ↦ by
        have := hz s
        simp only [Pi.sub_apply, ha] at this
        linarith [abs_nonneg (d s)]
      exact fun s ↦ (sum_eq_zero_iff_of_nonneg fun s _ ↦ hpos s).1 hd0 s (mem_univ s)
  exact funext fun s ↦ sub_eq_zero.1 (hzero s)

end MarkovChain

namespace InformationTheory

namespace HMMKernel

variable {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V]

/-- When the states have at most one stationary law, the chain has one reachable closed class from
every initial law: a limit point of the averages of the laws of the state is a stationary law
carried by reachable states. -/
theorem hasOneReachableClass_of_unique (K : HMMKernel V L)
    (huniq : ∀ ν ν', MarkovChain.IsStationary K.stateMatrix ν →
      MarkovChain.IsStationary K.stateMatrix ν' → ν = ν')
    {ν₀ : V → ℝ} (hν₀ : (∀ v, 0 ≤ ν₀ v) ∧ ∑ v, ν₀ v = 1) :
    MarkovChain.HasOneReachableClass K.stateMatrix ν₀ := by
  obtain ⟨ν, hν, φ, -, hlim⟩ := K.exists_isStationary_tendsto_cesaro hν₀
  refine ⟨ν, ⟨hν, fun v hv ↦ ?_⟩, fun ν' hν' ↦ huniq _ _ hν'.1 hν⟩
  obtain ⟨j, hj⟩ := (((continuous_apply v).tendsto ν |>.comp hlim).eventually
    (lt_mem_nhds hv)).exists
  exact K.exists_pos_of_cesaro_pos hν₀.1 hj

/-- Two initial laws whose laws of the state at time `t` differ by `D` in total give entropies of
`N` letters that differ by at most `(2 t + D N) log |L| + log 2`. -/
theorem abs_entropy_law_sub_le_of_vecMul_pow (K : HMMKernel V L) {μ μ' : V → ℝ}
    (hμ : (∀ v, 0 ≤ μ v) ∧ ∑ v, μ v = 1) (hμ' : (∀ v, 0 ≤ μ' v) ∧ ∑ v, μ' v = 1) (t N : ℕ) :
    |entropy (K.law μ N) - entropy (K.law μ' N)| ≤
      (2 * t + (∑ v, |Matrix.vecMul μ (K.stateMatrix ^ t) v -
        Matrix.vecMul μ' (K.stateMatrix ^ t) v|) * N) * Real.log (Fintype.card L) +
          Real.log 2 := by
  have h1 := K.abs_entropy_law_sub_le hμ t N
  have h2 := K.abs_entropy_law_sub_le hμ' t N
  have h3 := K.abs_entropy_law_sub_le_of_sum_abs (K.vecMul_pow_isProb hμ t)
    (K.vecMul_pow_isProb hμ' t) N
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- Two initial laws whose laws of the state at time `t` differ by `D` in total give mutual
informations of the blocks of `N` pairs of letters that differ by at most
`(2 t + D N) (log |X| + log |Y| + log |X × Y|) + 3 log 2`. -/
theorem abs_mutualInfo_pairLaw_sub_le {X Y : Type*} [Fintype X] [Fintype Y]
    (K : HMMKernel V (X × Y)) {μ μ' : V → ℝ} (hμ : (∀ v, 0 ≤ μ v) ∧ ∑ v, μ v = 1)
    (hμ' : (∀ v, 0 ≤ μ' v) ∧ ∑ v, μ' v = 1) (t N : ℕ) :
    |mutualInfo (K.pairLaw μ N) - mutualInfo (K.pairLaw μ' N)| ≤
      (2 * t + (∑ v, |Matrix.vecMul μ (K.stateMatrix ^ t) v -
        Matrix.vecMul μ' (K.stateMatrix ^ t) v|) * N) *
          (Real.log (Fintype.card X) + Real.log (Fintype.card Y) +
            Real.log (Fintype.card (X × Y))) + 3 * Real.log 2 := by
  classical
  have h1 := (K.map Prod.fst).abs_entropy_law_sub_le_of_vecMul_pow hμ hμ' t N
  have h2 := (K.map Prod.snd).abs_entropy_law_sub_le_of_vecMul_pow hμ hμ' t N
  have h3 := K.abs_entropy_law_sub_le_of_vecMul_pow hμ hμ' t N
  rw [stateMatrix_map] at h1 h2
  rw [mutualInfo_eq_entropy_add (K.pairLaw_isProb hμ N).1,
    mutualInfo_eq_entropy_add (K.pairLaw_isProb hμ' N).1, marginalFst_pairLaw, marginalSnd_pairLaw,
    marginalFst_pairLaw, marginalSnd_pairLaw, entropy_pairLaw, entropy_pairLaw]
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

end HMMKernel

namespace FiniteStateChannel

variable {S Q X Y : Type*} [Fintype S] [Fintype Q] [Fintype X] [Fintype Y]

/-- A hidden Markov source of letters `X` feeding the channel, as one hidden Markov kernel on the
pairs of states: from `(s, α)` the pair `(x, y)` is emitted and the pair moves to `(s', β)` with
probability `K s x s' p_{α,x}(β, y)`. -/
noncomputable def feedKernel (ch : FiniteStateChannel Q X Y) (K : HMMKernel S X) :
    HMMKernel (S × Q) (X × Y) where
  prob z xy z' := K.prob z.1 xy.1 z'.1 * ch.prob z.2 xy.1 z'.2 xy.2
  prob_nonneg z xy z' := mul_nonneg (K.prob_nonneg _ _ _) (ch.prob_nonneg _ _ _ _)
  sum_prob z := by
    rw [← K.sum_prob z.1]
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ ↦ ?_
    calc ∑ y : Y, ∑ s' : S, ∑ β : Q, K.prob z.1 x s' * ch.prob z.2 x β y
        = ∑ s' : S, K.prob z.1 x s' * ∑ β : Q, ∑ y : Y, ch.prob z.2 x β y := by
          rw [Finset.sum_comm]
          refine sum_congr rfl fun s' _ ↦ ?_
          rw [Finset.sum_comm, mul_sum]
          exact sum_congr rfl fun β _ ↦ by rw [mul_sum]
      _ = ∑ s', K.prob z.1 x s' := by simp [ch.sum_prob]

theorem feedKernel_emitFrom (ch : FiniteStateChannel Q X Y) (K : HMMKernel S X) (z : S × Q)
    {N : ℕ} (x : Fin N → X) (y : Fin N → Y) :
    (ch.feedKernel K).emitFrom z (List.ofFn fun k ↦ (x k, y k)) =
      K.emitFrom z.1 (List.ofFn x) * ch.blockProb z.2 x y := by
  induction N generalizing z with
  | zero => simp [HMMKernel.emitFrom, blockProb, outputProbFrom]
  | succ N ih =>
    have hx : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
    have hy : y = Fin.cons (y 0) (Fin.tail y) := (Fin.cons_self_tail y).symm
    rw [hx, hy, blockProb_cons]
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, HMMKernel.emitFrom,
      Fintype.sum_prod_type, sum_mul, mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine sum_congr rfl fun s' _ ↦ sum_congr rfl fun β _ ↦ ?_
    rw [show (List.ofFn fun i ↦ (Fin.tail x i, Fin.tail y i)) =
      List.ofFn fun k ↦ (Fin.tail x k, Fin.tail y k) from rfl, ih (s', β) (Fin.tail x) (Fin.tail y)]
    simp only [feedKernel]
    ring

/-- The transition matrix of the pair (state of the source, state of the channel). -/
theorem feedKernel_stateMatrix_apply (ch : FiniteStateChannel Q X Y) (K : HMMKernel S X)
    (z z' : S × Q) : (ch.feedKernel K).stateMatrix z z' =
      ∑ x, K.prob z.1 x z'.1 * ∑ y, ch.prob z.2 x z'.2 y := by
  simp only [HMMKernel.stateMatrix, feedKernel, Fintype.sum_prod_type, mul_sum]

variable [DecidableEq S] [DecidableEq Q]

omit [DecidableEq S] [DecidableEq Q] in
/-- The law of the state of the source under a stationary law of the pair is stationary. -/
theorem isStationary_sum_of_feedKernel (ch : FiniteStateChannel Q X Y) (K : HMMKernel S X)
    {ν : S × Q → ℝ} (hν : MarkovChain.IsStationary (ch.feedKernel K).stateMatrix ν) :
    MarkovChain.IsStationary K.stateMatrix fun s ↦ ∑ α, ν (s, α) := by
  refine ⟨fun s ↦ sum_nonneg fun α _ ↦ hν.1 _, by rw [← hν.2.1, Fintype.sum_prod_type], ?_⟩
  funext s'
  have h : ∀ β, ν (s', β) = ∑ s, ∑ α, ν (s, α) * ∑ x, K.prob s x s' * ∑ y, ch.prob α x β y :=
    fun β ↦ by
      conv_lhs => rw [← hν.2.2]
      simp only [Matrix.vecMul, dotProduct, feedKernel_stateMatrix_apply, Fintype.sum_prod_type]
  simp_rw [h]
  rw [Finset.sum_comm]
  simp only [Matrix.vecMul, dotProduct]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_comm, sum_mul]
  refine sum_congr rfl fun α _ ↦ ?_
  rw [← mul_sum, Finset.sum_comm]
  simp_rw [← mul_sum, ch.sum_prob, mul_one]
  rfl

omit [Fintype X] in
theorem stateProbFrom_nonneg (ch : FiniteStateChannel Q X Y) (α : Q) (x : List X) (β : Q) :
    0 ≤ ch.stateProbFrom α x β := by
  induction x generalizing α with
  | nil => simp only [stateProbFrom]; split_ifs <;> norm_num
  | cons i x ih =>
    exact sum_nonneg fun α' _ ↦ mul_nonneg (sum_nonneg fun j _ ↦ ch.prob_nonneg _ _ _ _) (ih _)

omit [Fintype X] in
theorem sum_stateProbFrom (ch : FiniteStateChannel Q X Y) (α : Q) (x : List X) :
    ∑ β, ch.stateProbFrom α x β = 1 := by
  induction x generalizing α with
  | nil => simp [stateProbFrom]
  | cons i x ih =>
    simp only [stateProbFrom]
    rw [Finset.sum_comm]
    simp_rw [← mul_sum, ih, mul_one]
    exact ch.sum_prob α i

/-- The transition probabilities of the pair over `t` steps: the sum over the blocks `w` of `t`
letters of the probability that the source emits `w` and ends in `s'` times the probability that
`w` leads the channel to `β`. -/
theorem feedKernel_stateMatrix_pow (ch : FiniteStateChannel Q X Y) (K : HMMKernel S X) (t : ℕ)
    (z z' : S × Q) : ((ch.feedKernel K).stateMatrix ^ t) z z' =
      ∑ w : Fin t → X, K.emitTo z.1 (List.ofFn w) z'.1 *
        ch.stateProbFrom z.2 (List.ofFn w) z'.2 := by
  induction t generalizing z with
  | zero =>
    obtain ⟨s, α⟩ := z
    obtain ⟨s', β⟩ := z'
    by_cases h1 : s = s' <;> by_cases h2 : α = β <;>
      simp [HMMKernel.emitTo, stateProbFrom, h1, h2]
  | succ t ih =>
    rw [pow_succ', Matrix.mul_apply, sum_block_cons]
    simp_rw [ih, UnifilarSource.ofFn_block_cons, HMMKernel.emitTo, stateProbFrom,
      feedKernel_stateMatrix_apply, sum_mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun w _ ↦ ?_
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun u _ ↦ sum_congr rfl fun β _ ↦ by ring

/-- **The initial state of an indecomposable channel is forgotten, uniformly.** For every `ε > 0`
there is `t₀`, the same for all sources, such that, for `t ≥ t₀` and any two initial laws of the
pair (state of the source, state of the channel) with the same law of the state of the source, the
laws of the pair at time `t` differ by at most `ε` in total. -/
theorem IsIndecomposable.exists_sum_abs_vecMul_sub_le {ch : FiniteStateChannel Q X Y}
    (hch : ch.IsIndecomposable) {ε : ℝ} (hε : 0 < ε) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ {S : Type*} [Fintype S] [DecidableEq S] (K : HMMKernel S X)
      (ν ν' : S × Q → ℝ), ((∀ z, 0 ≤ ν z) ∧ ∑ z, ν z = 1) →
      ((∀ z, 0 ≤ ν' z) ∧ ∑ z, ν' z = 1) → (∀ s, ∑ α, ν (s, α) = ∑ α, ν' (s, α)) →
        ∑ z, |Matrix.vecMul ν ((ch.feedKernel K).stateMatrix ^ t) z -
          Matrix.vecMul ν' ((ch.feedKernel K).stateMatrix ^ t) z| ≤ ε := by
  set δ : ℝ := ε / (2 * (Fintype.card Q + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨t₀, ht₀⟩ := hch δ hδ
  refine ⟨t₀, fun t ht S _ _ K ν ν' hν hν' hm ↦ ?_⟩
  obtain ⟨α₀⟩ : Nonempty Q := by
    by_contra h
    rw [not_nonempty_iff] at h
    simpa using hν.2
  set m : S → ℝ := fun s ↦ ∑ α, ν (s, α) with hmdef
  have hm0 : ∀ s, 0 ≤ m s := fun s ↦ sum_nonneg fun α _ ↦ hν.1 _
  have hm1 : ∑ s, m s = 1 := by rw [← hν.2, Fintype.sum_prod_type]
  -- averages of the probabilities of the state of the channel after `w` differ little
  have hone : ∀ (η : S × Q → ℝ), (∀ z, 0 ≤ η z) → ∀ s, ∑ α, η (s, α) = m s →
      ∀ (w : Fin t → X) (β : Q), |∑ α, η (s, α) * ch.stateProbFrom α (List.ofFn w) β -
        m s * ch.stateProbFrom α₀ (List.ofFn w) β| ≤ m s * δ := by
    intro η hη s hs w β
    rw [← hs, sum_mul, ← sum_sub_distrib, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun α _ ↦ ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (hη _)]
    exact mul_le_mul_of_nonneg_left (ht₀ t ht w α α₀ β) (hη _)
  have hvec : ∀ (η : S × Q → ℝ) (z' : S × Q),
      Matrix.vecMul η ((ch.feedKernel K).stateMatrix ^ t) z' = ∑ s, ∑ w : Fin t → X,
        K.emitTo s (List.ofFn w) z'.1 *
          ∑ α, η (s, α) * ch.stateProbFrom α (List.ofFn w) z'.2 := by
    intro η z'
    simp only [Matrix.vecMul, dotProduct, feedKernel_stateMatrix_pow, Fintype.sum_prod_type]
    refine sum_congr rfl fun s _ ↦ ?_
    simp only [mul_sum]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun w _ ↦ sum_congr rfl fun α _ ↦ by ring
  have hz : ∀ z' : S × Q, |Matrix.vecMul ν ((ch.feedKernel K).stateMatrix ^ t) z' -
      Matrix.vecMul ν' ((ch.feedKernel K).stateMatrix ^ t) z'| ≤
        ∑ s, ∑ w : Fin t → X, K.emitTo s (List.ofFn w) z'.1 * (m s * (2 * δ)) := by
    intro z'
    rw [hvec, hvec, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ ↦ ?_)
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ ↦ ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (K.emitTo_nonneg _ _ _)]
    refine mul_le_mul_of_nonneg_left ?_ (K.emitTo_nonneg _ _ _)
    have h1 := hone ν hν.1 s rfl w z'.2
    have h2 := hone ν' hν'.1 s (hm s).symm w z'.2
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  calc ∑ z', |Matrix.vecMul ν ((ch.feedKernel K).stateMatrix ^ t) z' -
        Matrix.vecMul ν' ((ch.feedKernel K).stateMatrix ^ t) z'|
      ≤ ∑ z' : S × Q, ∑ s, ∑ w : Fin t → X,
          K.emitTo s (List.ofFn w) z'.1 * (m s * (2 * δ)) := sum_le_sum fun z' _ ↦ hz z'
    _ = ∑ _β : Q, ∑ s, m s * (2 * δ) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine sum_congr rfl fun β _ ↦ ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_comm]
        simp_rw [← sum_mul, ← K.emitFrom_eq_sum_emitTo, K.sum_emitFrom, one_mul]
    _ = Fintype.card Q * (2 * δ) := by
        rw [← sum_mul, hm1, one_mul, sum_const, card_univ, nsmul_eq_mul]
    _ ≤ ε := by
        rw [hδdef]
        have hq : (0 : ℝ) ≤ Fintype.card Q := Nat.cast_nonneg _
        rw [show (Fintype.card Q : ℝ) * (2 * (ε / (2 * (Fintype.card Q + 1)))) =
          Fintype.card Q * ε / (Fintype.card Q + 1) by field_simp, div_le_iff₀ (by positivity)]
        nlinarith

/-- **An indecomposable channel fed by a source with at most one stationary law**: the pair (state
of the source, state of the channel) has at most one stationary law. -/
theorem IsIndecomposable.eq_of_isStationary_feedKernel {ch : FiniteStateChannel Q X Y}
    (hch : ch.IsIndecomposable) (K : HMMKernel S X)
    (huniq : ∀ π π', MarkovChain.IsStationary K.stateMatrix π →
      MarkovChain.IsStationary K.stateMatrix π' → π = π') {ν ν' : S × Q → ℝ}
    (hν : MarkovChain.IsStationary (ch.feedKernel K).stateMatrix ν)
    (hν' : MarkovChain.IsStationary (ch.feedKernel K).stateMatrix ν') : ν = ν' := by
  have hm := huniq _ _ (ch.isStationary_sum_of_feedKernel K hν)
    (ch.isStationary_sum_of_feedKernel K hν')
  have hle : ∑ z, |ν z - ν' z| ≤ 0 := le_of_forall_pos_le_add fun ε hε ↦ by
    obtain ⟨t₀, ht₀⟩ := hch.exists_sum_abs_vecMul_sub_le hε
    have h := ht₀ t₀ le_rfl K ν ν' ⟨hν.1, hν.2.1⟩ ⟨hν'.1, hν'.2.1⟩ (congrFun hm)
    rwa [hν.vecMul_pow, hν'.vecMul_pow, ← zero_add ε] at h
  have h0 := (sum_eq_zero_iff_of_nonneg fun z _ ↦ abs_nonneg (ν z - ν' z)).1
    (le_antisymm hle (sum_nonneg fun z _ ↦ abs_nonneg _))
  exact funext fun z ↦ sub_eq_zero.1 (abs_eq_zero.1 (h0 z (mem_univ z)))

/-- **The initial state of an indecomposable channel has no effect on the rate, uniformly.** For
every `ε > 0` there is `N₀`, the same for all sources, such that, for `N ≥ N₀` and any two initial
laws of the pair (state of the source, state of the channel) with the same law of the state of the
source, the mutual informations of the first `N` inputs and outputs differ by at most `ε N`. -/
theorem IsIndecomposable.exists_abs_mutualInfo_sub_le {ch : FiniteStateChannel Q X Y}
    (hch : ch.IsIndecomposable) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {S : Type*} [Fintype S] [DecidableEq S] (K : HMMKernel S X)
      (ν ν' : S × Q → ℝ), ((∀ z, 0 ≤ ν z) ∧ ∑ z, ν z = 1) →
      ((∀ z, 0 ≤ ν' z) ∧ ∑ z, ν' z = 1) → (∀ s, ∑ α, ν (s, α) = ∑ α, ν' (s, α)) →
        |mutualInfo ((ch.feedKernel K).pairLaw ν N) - mutualInfo ((ch.feedKernel K).pairLaw ν' N)| ≤
          ε * N := by
  set A := Real.log (Fintype.card X) + Real.log (Fintype.card Y) +
    Real.log (Fintype.card (X × Y)) with hA
  have hA0 : 0 ≤ A := add_nonneg (add_nonneg (Real.log_natCast_nonneg _)
    (Real.log_natCast_nonneg _)) (Real.log_natCast_nonneg _)
  obtain ⟨t, ht⟩ := hch.exists_sum_abs_vecMul_sub_le (ε := ε / (2 * (A + 1))) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge ((2 * t * A + 3 * Real.log 2) / (ε / 2))
  refine ⟨N₀, fun N hN S _ _ K ν ν' hν hν' hm ↦ ?_⟩
  have h1 := (ch.feedKernel K).abs_mutualInfo_pairLaw_sub_le hν hν' t N
  have h2 := ht t le_rfl K ν ν' hν hν' hm
  refine h1.trans ?_
  rw [← hA]
  set D := ∑ z, |Matrix.vecMul ν ((ch.feedKernel K).stateMatrix ^ t) z -
    Matrix.vecMul ν' ((ch.feedKernel K).stateMatrix ^ t) z|
  have hNr : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
  have h3 : 2 * t * A + 3 * Real.log 2 ≤ ε / 2 * N := by
    have := hN₀.trans hNr
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have h4 : D * A ≤ ε / 2 := by
    calc D * A ≤ ε / (2 * (A + 1)) * A := mul_le_mul_of_nonneg_right h2 hA0
      _ ≤ ε / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
  have h5 : D * A * N ≤ ε / 2 * N := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg _)
  nlinarith

end FiniteStateChannel

end InformationTheory
