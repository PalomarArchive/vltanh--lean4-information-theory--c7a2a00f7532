module

public import InformationTheory.Channels.HiddenMarkov
public import MarkovChains.LargeNumbers.SecondMoment

/-! # The law of large numbers for the letters of a hidden Markov kernel

A finite chain started with the law `ν₀` has one reachable closed class when exactly one stationary
law `π` is carried by the states that can be reached from a state of positive initial probability
(`MarkovChain.HasOneReachableClass`). From every reachable state the averages of the laws of the
state over the first `T` times then tend to `π`.

The letters `w₀, w₁, …` emitted by a hidden Markov kernel `K` from such an initial law obey the weak
law of large numbers: for every function `g` of the letters, the average `(1/N) ∑ g(wᵢ)` tends in
probability to the mean `m` of `g(w₀)` under the stationary law. The lines `(vᵢ, wᵢ, vᵢ₊₁)` of the
kernel form a Markov chain; with an approximate solution `h` of the Poisson equation, built from the
averages of the powers of the transition matrix, `∑ (g(wᵢ) - m)` is a sum of martingale increments,
a boundary term and a sum of small terms, and Chebyshev's inequality concludes.

## Main definitions

* `MarkovChain.HasOneReachableClass`
* `HMMKernel.lineMatrix`, `HMMKernel.lineInit`: the chain of the lines.

## Main results

* `HMMKernel.tendsto_cesaro_single`: the averages of the laws of the state from a reachable state.
* `HMMKernel.sum_pathProb_line`: the letters of the chain of the lines have the law of the letters
  of the kernel.
* `HMMKernel.exists_poisson_approx`: an approximate solution of the Poisson equation.
* `HMMKernel.sum_pathProb_line_sq_le`: the second moment of the sum over the letters.
* `HMMKernel.tendsto_sum_law_deviation`: the weak law of large numbers.
-/

@[expose] public section

open Filter Topology Finset

namespace MarkovChain

variable {T : Type*} [Fintype T] [DecidableEq T]

/-- The chain with transition matrix `P`, started with the law `ν₀`, has one reachable closed class:
exactly one stationary law is carried by the states that can be reached from a state of positive
initial probability. The process of the chain is then asymptotically mean stationary and ergodic. -/
def HasOneReachableClass (P : Matrix T T ℝ) (ν₀ : T → ℝ) : Prop :=
  ∃! ν, IsStationary P ν ∧ ∀ z, 0 < ν z → ∃ z₀ k, 0 < ν₀ z₀ ∧ 0 < (P ^ k) z₀ z

end MarkovChain

namespace InformationTheory

namespace HMMKernel

variable {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V] (K : HMMKernel V L)

theorem pow_nonneg_stateMatrix (t : ℕ) (a b : V) : 0 ≤ (K.stateMatrix ^ t) a b :=
  Matrix.nonneg_of_mem_rowStochastic (pow_mem K.stateMatrix_mem_rowStochastic t)

/-- A step of positive probability after a path of positive probability. -/
theorem pow_add_pos {a b c : V} {t s : ℕ} (h1 : 0 < (K.stateMatrix ^ t) a b)
    (h2 : 0 < (K.stateMatrix ^ s) b c) : 0 < (K.stateMatrix ^ (t + s)) a c := by
  rw [pow_add, Matrix.mul_apply]
  exact lt_of_lt_of_le (mul_pos h1 h2) (single_le_sum (f := fun u ↦
    (K.stateMatrix ^ t) a u * (K.stateMatrix ^ s) u c)
    (fun u _ ↦ mul_nonneg (K.pow_nonneg_stateMatrix t a u) (K.pow_nonneg_stateMatrix s u c))
    (mem_univ b))

/-- A state where the average of the laws of the state is positive is reachable. -/
theorem exists_pos_of_cesaro_pos {μ : V → ℝ} (hμ : ∀ v, 0 ≤ μ v) {T : ℕ} {v : V}
    (h : 0 < K.cesaro μ T v) : ∃ v₀ t, 0 < μ v₀ ∧ 0 < (K.stateMatrix ^ t) v₀ v := by
  obtain ⟨t, -, ht⟩ := (sum_pos_iff_of_nonneg fun t _ ↦ mul_nonneg (by positivity)
    (Matrix.nonneg_vecMul_of_mem_rowStochastic (pow_mem K.stateMatrix_mem_rowStochastic _) hμ v)).1
    h
  have ht' : 0 < Matrix.vecMul μ (K.stateMatrix ^ (t : ℕ)) v := pos_of_mul_pos_right ht
    (by positivity)
  obtain ⟨v₀, -, hv₀⟩ := (sum_pos_iff_of_nonneg fun u _ ↦ mul_nonneg (hμ u)
    (K.pow_nonneg_stateMatrix _ u v)).1 ht'
  exact ⟨v₀, t, pos_of_mul_pos_left hv₀ (K.pow_nonneg_stateMatrix _ _ _),
    pos_of_mul_pos_right hv₀ (hμ _)⟩

/-- When every stationary law carried by the states reachable from `μ` is `π`, the averages of the
laws of the state tend to `π`: their limit points are such stationary laws. -/
theorem tendsto_cesaro_of_unique {μ : V → ℝ} (hμ : (∀ v, 0 ≤ μ v) ∧ ∑ v, μ v = 1) {π : V → ℝ}
    (hπ : ∀ ν, MarkovChain.IsStationary K.stateMatrix ν →
      (∀ v, 0 < ν v → ∃ v₀ t, 0 < μ v₀ ∧ 0 < (K.stateMatrix ^ t) v₀ v) → ν = π) :
    Tendsto (K.cesaro μ) atTop (𝓝 π) := by
  have hprob : ∀ T, (∀ v, 0 ≤ K.cesaro μ T v) ∧ ∑ v, K.cesaro μ T v = 1 :=
    K.cesaro_isProb hμ
  set s : Set (V → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc 0 1 with hs
  have hsc : IsCompact s := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hmem : ∀ T, K.cesaro μ T ∈ s := fun T v _ ↦ ⟨(hprob T).1 v, by
    rw [← (hprob T).2]
    exact single_le_sum (fun w _ ↦ (hprob T).1 w) (mem_univ v)⟩
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ν, -, φ, hφ, hlim⟩ := hsc.tendsto_subseq fun j ↦ hmem (ns j)
  have hst := K.isStationary_of_tendsto_cesaro hμ (hns.comp hφ.tendsto_atTop) hlim
  have hsupp : ∀ v, 0 < ν v → ∃ v₀ t, 0 < μ v₀ ∧ 0 < (K.stateMatrix ^ t) v₀ v := fun v hv ↦ by
    have hev := (((continuous_apply v).tendsto ν).comp hlim).eventually (lt_mem_nhds hv)
    obtain ⟨j, hj⟩ := (hev.and (Eventually.of_forall fun _ ↦ trivial)).exists
    exact K.exists_pos_of_cesaro_pos hμ.1 hj.1
  exact ⟨φ, hπ ν hst hsupp ▸ hlim⟩

/-- **The averages from a reachable state.** When the chain started with `ν₀` has one reachable
closed class, with stationary law `π`, the averages of the laws of the state from every state `v`
reachable from `ν₀` tend to `π`. -/
theorem tendsto_cesaro_single {ν₀ : V → ℝ} {π : V → ℝ}
    (hone : ∀ ν, MarkovChain.IsStationary K.stateMatrix ν ∧
      (∀ v, 0 < ν v → ∃ v₀ t, 0 < ν₀ v₀ ∧ 0 < (K.stateMatrix ^ t) v₀ v) → ν = π)
    {v : V} (hv : ∃ v₀ t, 0 < ν₀ v₀ ∧ 0 < (K.stateMatrix ^ t) v₀ v) :
    Tendsto (K.cesaro (Pi.single v 1)) atTop (𝓝 π) := by
  obtain ⟨v₀, t, hv₀, hvt⟩ := hv
  refine K.tendsto_cesaro_of_unique ⟨fun u ↦ ?_, by simp⟩ fun ν hν hsupp ↦ hone ν ⟨hν, ?_⟩
  · by_cases h : u = v
    · subst h; simp
    · simp [h]
  · intro u hu
    obtain ⟨w, s, hw, hws⟩ := hsupp u hu
    have hwv : w = v := by
      by_contra h
      simp [h] at hw
    subst hwv
    exact ⟨v₀, t + s, hv₀, K.pow_add_pos hvt hws⟩

theorem emitTo_append (v : V) (w w' : List L) (v'' : V) :
    K.emitTo v (w ++ w') v'' = ∑ v', K.emitTo v w v' * K.emitTo v' w' v'' := by
  induction w generalizing v with
  | nil => simp [emitTo]
  | cons l w ih =>
    simp only [List.cons_append, emitTo, ih, mul_sum, sum_mul]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

theorem emitTo_singleton (v : V) (l : L) (v' : V) : K.emitTo v [l] v' = K.prob v l v' := by
  simp [emitTo]

section Lines

variable [DecidableEq L]

/-- The chain of the lines `(v, l, v')` of the kernel: from a line ending in `v'`, the next line
starts in `v'`. -/
noncomputable def lineMatrix : Matrix (V × L × V) (V × L × V) ℝ :=
  fun z z' ↦ if z'.1 = z.2.2 then K.prob z'.1 z'.2.1 z'.2.2 else 0

/-- The law of the first line, the state starting with the law `ν`. -/
noncomputable def lineInit (ν : V → ℝ) : V × L × V → ℝ :=
  fun z ↦ ν z.1 * K.prob z.1 z.2.1 z.2.2

omit [DecidableEq L] in
theorem sum_lineMatrix_mul (z : V × L × V) (f : V × L × V → ℝ) :
    ∑ z', K.lineMatrix z z' * f z' = ∑ l, ∑ v', K.prob z.2.2 l v' * f (z.2.2, l, v') := by
  simp only [lineMatrix, ite_mul, zero_mul, Fintype.sum_prod_type]
  rw [sum_eq_single z.2.2 (fun u _ hu ↦ by simp [hu]) (by simp)]
  simp

theorem lineMatrix_mem_rowStochastic : K.lineMatrix ∈ Matrix.rowStochastic ℝ (V × L × V) := by
  refine Matrix.mem_rowStochastic_iff_sum.2 ⟨fun z z' ↦ ?_, fun z ↦ ?_⟩
  · simp only [lineMatrix]
    split_ifs
    · exact K.prob_nonneg _ _ _
    · exact le_rfl
  · have := K.sum_lineMatrix_mul z fun _ ↦ 1
    simp only [mul_one] at this
    rw [this, K.sum_prob]

omit [DecidableEq V] [DecidableEq L] in
theorem lineInit_isProb {ν : V → ℝ} (hν : (∀ v, 0 ≤ ν v) ∧ ∑ v, ν v = 1) :
    (∀ z, 0 ≤ K.lineInit ν z) ∧ ∑ z, K.lineInit ν z = 1 := by
  refine ⟨fun z ↦ mul_nonneg (hν.1 _) (K.prob_nonneg _ _ _), ?_⟩
  simp only [lineInit, Fintype.sum_prod_type, ← mul_sum, K.sum_prob, mul_one, hν.2]

omit [DecidableEq L] in
/-- **The letters of the chain of the lines** have the law of the letters of the kernel; with the
last state, the joint law of the letters and of the state after them. -/
theorem sum_pathProb_line (ν : V → ℝ) {N : ℕ} (G : (Fin (N + 1) → L) → V → ℝ) :
    ∑ z : Fin (N + 1) → V × L × V, MarkovChain.pathProb (K.lineInit ν) K.lineMatrix z *
        G (fun k ↦ (z k).2.1) (z (Fin.last N)).2.2 =
      ∑ w : Fin (N + 1) → L, ∑ v', (∑ v, ν v * K.emitTo v (List.ofFn w) v') * G w v' := by
  induction N with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) (V × L × V)).symm.sum_comp,
      ← (Equiv.funUnique (Fin 1) L).symm.sum_comp]
    simp only [MarkovChain.pathProb, Equiv.funUnique_symm_apply, univ_eq_empty, prod_empty,
      mul_one, lineInit, Fintype.sum_prod_type]
    simp only [Fin.last, Fin.isValue]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun v' _ ↦ ?_
    simp only [List.ofFn_succ, List.ofFn_zero, emitTo_singleton, sum_mul]
    rfl
  | succ N ih =>
    rw [MarkovChain.sum_pathProb_mul_eq_sum_snoc]
    have h1 : ∀ z : Fin (N + 1) → V × L × V, ∑ b, K.lineMatrix (z (Fin.last N)) b *
        G (fun k ↦ ((Fin.snoc z b : Fin (N + 1 + 1) → V × L × V) k).2.1)
          ((Fin.snoc z b : Fin (N + 1 + 1) → V × L × V) (Fin.last (N + 1))).2.2 =
        (fun w v ↦ ∑ l, ∑ v'', K.prob v l v'' * G (Fin.snoc w l) v'') (fun k ↦ (z k).2.1)
          (z (Fin.last N)).2.2 := by
      intro z
      rw [K.sum_lineMatrix_mul]
      refine sum_congr rfl fun l _ ↦ sum_congr rfl fun v'' _ ↦ ?_
      congr 2
      · funext k
        refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · simp
        · simp
      · simp
    simp_rw [h1]
    refine Eq.trans (ih fun w v ↦ ∑ l, ∑ v'', K.prob v l v'' * G (Fin.snoc w l) v'') ?_
    rw [sum_block_snoc (f := fun w' : Fin (N + 1 + 1) → L ↦
      ∑ v'', (∑ v, ν v * K.emitTo v (List.ofFn w') v'') * G w' v'')]
    refine sum_congr rfl fun w _ ↦ ?_
    simp only [UnifilarSource.ofFn_block_snoc, emitTo_append, emitTo_singleton]
    calc ∑ v', (∑ v, ν v * K.emitTo v (List.ofFn w) v') *
          ∑ l, ∑ v'', K.prob v' l v'' * G (Fin.snoc w l) v''
        = ∑ l, ∑ v'', ∑ v', (∑ v, ν v * K.emitTo v (List.ofFn w) v') *
          (K.prob v' l v'' * G (Fin.snoc w l) v'') := by
          simp only [mul_sum]
          rw [Finset.sum_comm]
          refine sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_comm]
      _ = _ := by
          refine sum_congr rfl fun l _ ↦ sum_congr rfl fun v'' _ ↦ ?_
          simp only [mul_sum, sum_mul]
          rw [Finset.sum_comm]
          exact sum_congr rfl fun v _ ↦ sum_congr rfl fun v' _ ↦ by ring

omit [DecidableEq L] in
/-- The law of the letters, from the chain of the lines. -/
theorem sum_pathProb_line_eq_law (ν : V → ℝ) {N : ℕ} (F : (Fin (N + 1) → L) → ℝ) :
    ∑ z : Fin (N + 1) → V × L × V, MarkovChain.pathProb (K.lineInit ν) K.lineMatrix z *
        F (fun k ↦ (z k).2.1) = ∑ w, K.law ν (N + 1) w * F w := by
  have h := K.sum_pathProb_line ν fun w _ ↦ F w
  rw [h]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [← sum_mul, law]
  congr 1
  rw [Finset.sum_comm]
  exact sum_congr rfl fun v _ ↦ by rw [← mul_sum, ← emitFrom_eq_sum_emitTo]

end Lines

section Moment

variable [DecidableEq L]

/-- The mean of `g` of the next letter, from the state `v`. -/
noncomputable def nextMean (g : L → ℝ) (v : V) : ℝ := ∑ l, ∑ v', K.prob v l v' * g l

omit [DecidableEq V] [DecidableEq L] in
theorem abs_nextMean_le (g : L → ℝ) (v : V) : |K.nextMean g v| ≤ ∑ l, |g l| := by
  calc |K.nextMean g v| ≤ ∑ l, ∑ v', |K.prob v l v' * g l| := by
        unfold nextMean
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ ↦ abs_sum_le_sum_abs _ _)
    _ ≤ ∑ l, ∑ v', K.prob v l v' * ∑ l', |g l'| := by
        refine sum_le_sum fun l _ ↦ sum_le_sum fun v' _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (K.prob_nonneg _ _ _)]
        exact mul_le_mul_of_nonneg_left (single_le_sum (fun l' _ ↦ abs_nonneg (g l'))
          (mem_univ l)) (K.prob_nonneg _ _ _)
    _ = ∑ l, |g l| := by simp_rw [← sum_mul, K.sum_prob, one_mul]

omit [DecidableEq V] [DecidableEq L] in
theorem abs_mulVec_le (h : V → ℝ) (v : V) : |∑ u, K.stateMatrix v u * h u| ≤ ∑ u, |h u| := by
  calc |∑ u, K.stateMatrix v u * h u| ≤ ∑ u, K.stateMatrix v u * ∑ u', |h u'| := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (K.stateMatrix_nonneg _ _)]
        exact mul_le_mul_of_nonneg_left (single_le_sum (fun u' _ ↦ abs_nonneg (h u'))
          (mem_univ u)) (K.stateMatrix_nonneg _ _)
    _ = ∑ u, |h u| := by rw [← sum_mul, K.sum_stateMatrix, one_mul]

omit [DecidableEq L] in
/-- On a path of positive probability of the chain of the lines, each line starts where the
previous one ends, and its starting state is reachable from the initial law. -/
theorem pathProb_line_ne_zero {ν : V → ℝ} (hν : ∀ v, 0 ≤ ν v) {M : ℕ}
    {z : Fin (M + 1) → V × L × V}
    (hz : MarkovChain.pathProb (K.lineInit ν) K.lineMatrix z ≠ 0) :
    (∀ k : Fin M, (z k.succ).1 = (z k.castSucc).2.2) ∧
      ∀ i, ∃ v₀ t, 0 < ν v₀ ∧ 0 < (K.stateMatrix ^ t) v₀ (z i).1 := by
  simp only [MarkovChain.pathProb, mul_ne_zero_iff, prod_ne_zero_iff, mem_univ, true_implies]
    at hz
  obtain ⟨h0, hk⟩ := hz
  have hcons : ∀ k : Fin M, (z k.succ).1 = (z k.castSucc).2.2 := fun k ↦ by
    have := hk k
    simp only [lineMatrix] at this
    by_contra h
    exact this (ite_eq_right_iff.2 fun h' ↦ absurd h' h)
  have hpos : ∀ k : Fin M, 0 < K.prob (z k.succ).1 (z k.succ).2.1 (z k.succ).2.2 := fun k ↦ by
    have := hk k
    simp only [lineMatrix, hcons k, ite_true] at this
    rw [hcons k]
    exact lt_of_le_of_ne (K.prob_nonneg _ _ _) (Ne.symm this)
  have hν0 : 0 < ν (z 0).1 := lt_of_le_of_ne (hν _) (Ne.symm (left_ne_zero_of_mul h0))
  have hstep : ∀ a l b, 0 < K.prob a l b → 0 < K.stateMatrix a b := fun a l b hab ↦
    lt_of_lt_of_le hab (single_le_sum (f := fun l' ↦ K.prob a l' b)
      (fun l' _ ↦ K.prob_nonneg _ _ _) (mem_univ l))
  have hp0 : 0 < K.prob (z 0).1 (z 0).2.1 (z 0).2.2 :=
    lt_of_le_of_ne (K.prob_nonneg _ _ _) (Ne.symm (right_ne_zero_of_mul h0))
  refine ⟨hcons, fun i ↦ ⟨(z 0).1, i, hν0, ?_⟩⟩
  induction i using Fin.induction with
  | zero => simp
  | succ k ih =>
    have h1 : 0 < K.stateMatrix (z k.castSucc).1 (z k.succ).1 := by
      rw [hcons k]
      rcases Fin.eq_zero_or_eq_succ k.castSucc with h | ⟨j, hj⟩
      · rw [h]; exact hstep _ _ _ hp0
      · rw [hj]
        exact hstep _ _ _ (hpos j |>.trans_eq (by rw [← hj]))
    have := K.pow_add_pos ih (t := k) (s := 1) (by rwa [pow_one])
    simpa using this

omit [DecidableEq L] in
/-- **An approximate solution of the Poisson equation.** For every `T`, with `Aₜ = P^t f - m`, the
function `h = (1/(T+1)) ∑_{s ≤ T} ∑_{t < s} Aₜ` satisfies `f - m = h - P h + e`, where `e(v)` is
the average of `(P^t f)(v)` over `t ≤ T`, less `m`. -/
theorem exists_poisson_approx (f : V → ℝ) (m : ℝ) (T : ℕ) :
    ∃ h : V → ℝ, ∀ v, f v - m = h v - ∑ u, K.stateMatrix v u * h u +
      (∑ u, K.cesaro (Pi.single v 1) T u * f u - m) := by
  set P := K.stateMatrix with hPdef
  set A : ℕ → V → ℝ := fun t v ↦ ∑ u, (P ^ t) v u * f u - m with hA
  have hPA : ∀ t v, ∑ u, P v u * A t u = A (t + 1) v := by
    intro t v
    simp only [hA, mul_sub, sum_sub_distrib]
    rw [← sum_mul, K.sum_stateMatrix, one_mul, pow_succ']
    congr 1
    simp only [Matrix.mul_apply, sum_mul, mul_sum]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun w _ ↦ sum_congr rfl fun u _ ↦ by ring
  set c : ℝ := 1 / (T + 1 : ℝ) with hc
  refine ⟨fun v ↦ c * ∑ s ∈ range (T + 1), ∑ t ∈ range s, A t v, fun v ↦ ?_⟩
  have hPh : ∑ u, P v u * (c * ∑ s ∈ range (T + 1), ∑ t ∈ range s, A t u) =
      c * ∑ s ∈ range (T + 1), ∑ t ∈ range s, A (t + 1) v := by
    simp only [mul_sum, ← hPA]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]
    exact sum_congr rfl fun t _ ↦ sum_congr rfl fun u _ ↦ by ring
  have htel : ∀ s, ∑ t ∈ range s, A t v - ∑ t ∈ range s, A (t + 1) v = A 0 v - A s v := by
    intro s
    rw [← sum_sub_distrib, sum_range_sub']
  have hA0 : A 0 v = f v - m := by simp [hA, Matrix.one_apply]
  have hces : ∑ u, K.cesaro (Pi.single v 1) T u * f u - m = c * ∑ s ∈ range (T + 1), A s v := by
    have h1 : ∀ u, K.cesaro (Pi.single v 1) T u = ∑ t ∈ range (T + 1), c * (P ^ t) v u := by
      intro u
      simp only [cesaro]
      rw [Fin.sum_univ_eq_sum_range
        (fun t ↦ 1 / (T + 1 : ℝ) * Matrix.vecMul (Pi.single v 1) (K.stateMatrix ^ t) u)]
      refine sum_congr rfl fun t _ ↦ ?_
      simp [Matrix.vecMul, dotProduct, Pi.single_apply, hc, hPdef]
    simp only [h1, hA, sum_mul, mul_sub, sum_sub_distrib]
    rw [Finset.sum_comm]
    simp only [sum_const, card_range, nsmul_eq_mul, mul_sum, mul_assoc]
    congr 1
    rw [hc]
    field_simp
    push_cast
    ring
  rw [hPh, hces, ← mul_sub, ← sum_sub_distrib]
  simp only [htel, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, hA0]
  rw [hc]
  field_simp
  push_cast
  ring

/-- **The second moment.** With `ḡ - m = h - P h + e`, `|e| ≤ ε` on the reachable states, the mean
square of `∑ᵢ (g(wᵢ) - m)` over `M + 1` letters is at most
`4 (B² (M + 1) + 4 ‖h‖² + (M + 1)² ε²)`, where `B = 2 ‖g‖ + 2 ‖h‖` bounds the martingale
increments `g(w) - ḡ(v) + h(v') - (P h)(v)` of the line `(v, w, v')`. -/
theorem sum_pathProb_line_sq_le {ν : V → ℝ} (hν : (∀ v, 0 ≤ ν v) ∧ ∑ v, ν v = 1) (g : L → ℝ)
    (m : ℝ) (h e : V → ℝ)
    (hhe : ∀ v, K.nextMean g v - m = h v - ∑ u, K.stateMatrix v u * h u + e v) {ε : ℝ}
    (he : ∀ v, (∃ v₀ t, 0 < ν v₀ ∧ 0 < (K.stateMatrix ^ t) v₀ v) → |e v| ≤ ε) (M : ℕ) :
    ∑ z : Fin (M + 1) → V × L × V, MarkovChain.pathProb (K.lineInit ν) K.lineMatrix z *
        (∑ i, (g (z i).2.1 - m)) ^ 2 ≤
      4 * ((2 * ∑ l, |g l| + 2 * ∑ v, |h v|) ^ 2 * (M + 1) + 4 * (∑ v, |h v|) ^ 2 +
        (M + 1) ^ 2 * ε ^ 2) := by
  set Bg := ∑ l, |g l| with hBg
  set Bh := ∑ v, |h v| with hBh
  set B := 2 * Bg + 2 * Bh with hB
  set P := K.stateMatrix with hP
  set ψ : V × L × V → ℝ := fun z ↦ g z.2.1 - K.nextMean g z.1 + h z.2.2 - ∑ u, P z.1 u * h u
    with hψdef
  have hg : ∀ l, |g l| ≤ Bg := fun l ↦ single_le_sum (fun l _ ↦ abs_nonneg (g l)) (mem_univ l)
  have hh : ∀ v, |h v| ≤ Bh := fun v ↦ single_le_sum (fun v _ ↦ abs_nonneg (h v)) (mem_univ v)
  have hBg0 : 0 ≤ Bg := sum_nonneg fun l _ ↦ abs_nonneg _
  have hBh0 : 0 ≤ Bh := sum_nonneg fun v _ ↦ abs_nonneg _
  have hψ : ∀ z, |ψ z| ≤ B := by
    intro z
    have h1 := K.abs_nextMean_le g z.1
    have h2 := K.abs_mulVec_le h z.1
    calc |ψ z| ≤ |g z.2.1| + |K.nextMean g z.1| + |h z.2.2| + |∑ u, P z.1 u * h u| := by
          simp only [hψdef]
          refine (abs_sub _ _).trans ?_
          gcongr
          refine (abs_add_le _ _).trans ?_
          gcongr
          exact abs_sub _ _
      _ ≤ Bg + Bg + Bh + Bh := by gcongr <;> first | exact hg _ | exact hh _
      _ = B := by rw [hB]; ring
  have hψ0 : ∀ a, ∑ b, K.lineMatrix a b * ψ b = 0 := by
    intro a
    rw [K.sum_lineMatrix_mul]
    have e1 : ∑ l, ∑ v', K.prob a.2.2 l v' * g l = K.nextMean g a.2.2 := rfl
    have e2 : ∑ l, ∑ v', K.prob a.2.2 l v' * h v' = ∑ u, P a.2.2 u * h u := by
      simp only [hP, stateMatrix, sum_mul]
      exact Finset.sum_comm
    have e3 : ∀ c : ℝ, ∑ l, ∑ v', K.prob a.2.2 l v' * c = c := fun c ↦ by
      simp_rw [← sum_mul, K.sum_prob, one_mul]
    simp only [hψdef, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, e1, e2, e3]
    ring
  have hψ2 : ∀ a, ∑ b, K.lineMatrix a b * ψ b ^ 2 ≤ B ^ 2 := by
    intro a
    calc ∑ b, K.lineMatrix a b * ψ b ^ 2 ≤ ∑ b, K.lineMatrix a b * B ^ 2 :=
          sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left
            (sq_le_sq' (abs_le.1 (hψ b)).1 (abs_le.1 (hψ b)).2)
            (Matrix.nonneg_of_mem_rowStochastic K.lineMatrix_mem_rowStochastic)
      _ = B ^ 2 := by
          rw [← sum_mul, Matrix.sum_row_of_mem_rowStochastic K.lineMatrix_mem_rowStochastic,
            one_mul]
  have hmart := MarkovChain.sum_pathProb_sq_le_of_mean_zero K.lineMatrix_mem_rowStochastic
    (K.lineInit_isProb hν) (ψ := fun _ b ↦ ψ b) hψ0 hψ2 M
  have hpp := fun z : Fin (M + 1) → V × L × V ↦
    MarkovChain.pathProb_nonneg K.lineMatrix_mem_rowStochastic (K.lineInit_isProb hν).1 z
  -- the decomposition on a path of positive probability
  have hpt : ∀ z : Fin (M + 1) → V × L × V,
      MarkovChain.pathProb (K.lineInit ν) K.lineMatrix z * (∑ i, (g (z i).2.1 - m)) ^ 2 ≤
        MarkovChain.pathProb (K.lineInit ν) K.lineMatrix z *
          (4 * ((∑ k : Fin M, ψ (z k.succ)) ^ 2 + B ^ 2 + 4 * Bh ^ 2 + (M + 1) ^ 2 * ε ^ 2)) := by
    intro z
    by_cases hz : MarkovChain.pathProb (K.lineInit ν) K.lineMatrix z = 0
    · rw [hz, zero_mul, zero_mul]
    obtain ⟨hcons, hreach⟩ := K.pathProb_line_ne_zero hν.1 hz
    refine mul_le_mul_of_nonneg_left ?_ (hpp z)
    have hterm : ∀ i, g (z i).2.1 - m = ψ (z i) + (h (z i).1 - h (z i).2.2) + e (z i).1 := by
      intro i
      have := hhe (z i).1
      simp only [hψdef]
      linarith
    have htel : ∑ i, (h (z i).1 - h (z i).2.2) = h (z 0).1 - h (z (Fin.last M)).2.2 := by
      rw [sum_sub_distrib, Fin.sum_univ_succ (f := fun i ↦ h (z i).1),
        Fin.sum_univ_castSucc (f := fun i ↦ h (z i).2.2)]
      simp only [hcons]
      ring
    have hdec : ∑ i, (g (z i).2.1 - m) = (∑ k : Fin M, ψ (z k.succ)) + ψ (z 0) +
        (h (z 0).1 - h (z (Fin.last M)).2.2) + ∑ i, e (z i).1 := by
      simp only [hterm, sum_add_distrib, htel, Fin.sum_univ_succ (f := fun i ↦ ψ (z i))]
      ring
    rw [hdec]
    set a := ∑ k : Fin M, ψ (z k.succ)
    set b := ψ (z 0)
    set c := h (z 0).1 - h (z (Fin.last M)).2.2
    set d := ∑ i, e (z i).1
    have hb : b ^ 2 ≤ B ^ 2 := sq_le_sq' (abs_le.1 (hψ _)).1 (abs_le.1 (hψ _)).2
    have hc : c ^ 2 ≤ 4 * Bh ^ 2 := by
      have h1 := abs_le.1 (hh (z 0).1)
      have h2 := abs_le.1 (hh (z (Fin.last M)).2.2)
      have : |c| ≤ 2 * Bh := by rw [abs_le]; constructor <;> linarith
      nlinarith [abs_nonneg c, sq_abs c]
    have hd : d ^ 2 ≤ (M + 1) ^ 2 * ε ^ 2 := by
      have h1 : |d| ≤ (M + 1) * ε := by
        calc |d| ≤ ∑ i, |e (z i).1| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin (M + 1), ε := sum_le_sum fun i _ ↦ he _ (hreach i)
          _ = (M + 1) * ε := by simp
      have hε : 0 ≤ ε := (abs_nonneg _).trans (he _ (hreach 0))
      have : d ^ 2 ≤ ((M + 1) * ε) ^ 2 := sq_le_sq' (by linarith [abs_le.1 h1]) (abs_le.1 h1).2
      nlinarith
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c),
      sq_nonneg (b - d), sq_nonneg (c - d)]
  calc _ ≤ ∑ z : Fin (M + 1) → V × L × V, MarkovChain.pathProb (K.lineInit ν) K.lineMatrix z *
        (4 * ((∑ k : Fin M, ψ (z k.succ)) ^ 2 + B ^ 2 + 4 * Bh ^ 2 + (M + 1) ^ 2 * ε ^ 2)) :=
        sum_le_sum fun z _ ↦ hpt z
    _ = 4 * (∑ z : Fin (M + 1) → V × L × V, MarkovChain.pathProb (K.lineInit ν) K.lineMatrix z *
          (∑ k : Fin M, ψ (z k.succ)) ^ 2 + (B ^ 2 + 4 * Bh ^ 2 + (M + 1) ^ 2 * ε ^ 2)) := by
        have h1 := MarkovChain.sum_pathProb_eq_one K.lineMatrix_mem_rowStochastic
          (K.lineInit_isProb hν).2 M
        simp only [mul_add, sum_add_distrib, ← sum_mul, h1, one_mul, mul_sum]
        ring_nf
    _ ≤ 4 * (B ^ 2 * M + (B ^ 2 + 4 * Bh ^ 2 + (M + 1) ^ 2 * ε ^ 2)) := by
        gcongr
    _ = _ := by ring

/-- **The weak law of large numbers for the letters of a hidden Markov kernel.** Let every
stationary law carried by the states reachable from the initial law `ν₀` be `π` (one reachable
closed class). For every function `g` of the letters and every `δ > 0`, the probability that the
average of `g` over the first `N` letters differs from its stationary mean
`m = ∑ᵥ π v ∑ₗ ∑ᵥ' K.prob v l v' g l` by at least `δ` tends to zero. -/
theorem tendsto_sum_law_deviation {ν₀ : V → ℝ} (hν₀ : (∀ v, 0 ≤ ν₀ v) ∧ ∑ v, ν₀ v = 1)
    {π : V → ℝ}
    (hone : ∀ ν, MarkovChain.IsStationary K.stateMatrix ν ∧
      (∀ v, 0 < ν v → ∃ v₀ t, 0 < ν₀ v₀ ∧ 0 < (K.stateMatrix ^ t) v₀ v) → ν = π)
    (g : L → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ ∑ w : Fin N → L with
      δ ≤ |(∑ i, g (w i)) / N - ∑ v, π v * K.nextMean g v|, K.law ν₀ N w) atTop (𝓝 0) := by
  set m := ∑ v, π v * K.nextMean g v with hm
  rw [← tendsto_add_atTop_iff_nat 1]
  have hlaw0 : ∀ N w, 0 ≤ K.law ν₀ N w := fun N w ↦ K.law_nonneg hν₀.1 N w
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun M ↦
    lt_of_lt_of_le ha (sum_nonneg fun w _ ↦ hlaw0 _ w), fun η hη ↦ ?_⟩
  set ε := δ * √(η / 16) with hε
  have hε0 : 0 < ε := mul_pos hδ (Real.sqrt_pos.2 (by positivity))
  have hε2 : 4 * ε ^ 2 / δ ^ 2 = η / 4 := by
    rw [hε, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  -- a window `T` with small errors on the reachable states
  have hlim : ∀ v, (∃ v₀ t, 0 < ν₀ v₀ ∧ 0 < (K.stateMatrix ^ t) v₀ v) →
      Tendsto (fun T ↦ ∑ u, K.cesaro (Pi.single v 1) T u * K.nextMean g u) atTop (𝓝 m) := by
    intro v hv
    have h1 := K.tendsto_cesaro_single hone hv
    have hc : Continuous fun x : V → ℝ ↦ ∑ u, x u * K.nextMean g u := by fun_prop
    exact (hc.tendsto π).comp h1
  have hev : ∀ᶠ T in atTop, ∀ v, (∃ v₀ t, 0 < ν₀ v₀ ∧ 0 < (K.stateMatrix ^ t) v₀ v) →
      |∑ u, K.cesaro (Pi.single v 1) T u * K.nextMean g u - m| ≤ ε := by
    rw [eventually_all]
    intro v
    by_cases hv : ∃ v₀ t, 0 < ν₀ v₀ ∧ 0 < (K.stateMatrix ^ t) v₀ v
    · filter_upwards [(hlim v hv).eventually (Metric.closedBall_mem_nhds m hε0)] with T hT _
      rwa [Real.dist_eq] at hT
    · exact Eventually.of_forall fun T h ↦ absurd h hv
  obtain ⟨T, hT⟩ := hev.exists
  obtain ⟨h, hh⟩ := K.exists_poisson_approx (K.nextMean g) m T
  set Bh := ∑ v, |h v| with hBh
  set B := 2 * ∑ l, |g l| + 2 * Bh with hB
  -- Chebyshev's inequality
  have hcheb : ∀ M : ℕ, ∑ w : Fin (M + 1) → L with δ ≤ |(∑ i, g (w i)) / ↑(M + 1) - m|,
      K.law ν₀ (M + 1) w ≤
        4 * (B ^ 2 * (M + 1) + 4 * Bh ^ 2 + (M + 1) ^ 2 * ε ^ 2) / ((M + 1) ^ 2 * δ ^ 2) := by
    intro M
    have hM : (0 : ℝ) < M + 1 := by positivity
    rw [le_div_iff₀ (by positivity)]
    have hmom := K.sum_pathProb_line_sq_le hν₀ g m h
      (fun v ↦ ∑ u, K.cesaro (Pi.single v 1) T u * K.nextMean g u - m) hh
      (fun v hv ↦ hT v hv) M
    rw [K.sum_pathProb_line_eq_law ν₀ (fun w ↦ (∑ i, (g (w i) - m)) ^ 2)] at hmom
    refine le_trans ?_ hmom
    rw [sum_mul]
    refine (sum_le_sum fun w hw ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun w _ _ ↦ mul_nonneg (hlaw0 _ w) (sq_nonneg _))
    refine mul_le_mul_of_nonneg_left ?_ (hlaw0 _ w)
    have hw' := (mem_filter.1 hw).2
    have hS : ∑ i, (g (w i) - m) = (M + 1) * ((∑ i, g (w i)) / ↑(M + 1) - m) := by
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp
    rw [hS, mul_pow]
    have hsq : δ ^ 2 ≤ ((∑ i, g (w i)) / ↑(M + 1) - m) ^ 2 := by
      rw [← sq_abs ((∑ i, g (w i)) / ↑(M + 1) - m)]
      exact pow_le_pow_left₀ hδ.le hw' 2
    nlinarith [sq_nonneg (M + 1 : ℝ)]
  -- the bound tends to `η / 4 < η`
  have hbound : Tendsto (fun M : ℕ ↦
      4 * (B ^ 2 * (M + 1) + 4 * Bh ^ 2 + (M + 1) ^ 2 * ε ^ 2) / ((M + 1) ^ 2 * δ ^ 2)) atTop
        (𝓝 (4 * ε ^ 2 / δ ^ 2)) := by
    have hf : (fun M : ℕ ↦
        4 * (B ^ 2 * (M + 1) + 4 * Bh ^ 2 + (M + 1) ^ 2 * ε ^ 2) / ((M + 1) ^ 2 * δ ^ 2)) =
        fun M : ℕ ↦ 4 * B ^ 2 / δ ^ 2 * (1 / ((M : ℝ) + 1)) +
          16 * Bh ^ 2 / δ ^ 2 * (1 / ((M : ℝ) + 1)) ^ 2 + 4 * ε ^ 2 / δ ^ 2 := by
      funext M
      have hM : (0 : ℝ) < M + 1 := by positivity
      field_simp
      ring
    rw [hf]
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have := ((h1.const_mul (4 * B ^ 2 / δ ^ 2)).add
      ((h1.pow 2).const_mul (16 * Bh ^ 2 / δ ^ 2))).add_const (4 * ε ^ 2 / δ ^ 2)
    simpa using this
  filter_upwards [hbound.eventually (gt_mem_nhds (show 4 * ε ^ 2 / δ ^ 2 < η by
    rw [hε2]; linarith))] with M hM
  exact lt_of_le_of_lt (hcheb M) hM

end Moment

end HMMKernel

end InformationTheory
