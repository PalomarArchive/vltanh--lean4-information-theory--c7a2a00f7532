module

public import InformationTheory.Entropy.Properties
public import InformationTheory.Sources.FiniteState
public import InformationTheory.Sources.StationaryLaw
public import MarkovChains.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.MetricSpace.Bounded

/-! # Letters emitted along a finite Markov chain

A hidden Markov kernel `K` on a finite set of states `V` and a finite alphabet `L` gives, for each
state `v`, the probability `K v l v'` that the chain emits the letter `l` and moves to the state
`v'`. The states form a Markov chain with transition matrix `P v v' = ∑ₗ K v l v'`; started with
the law `μ` of its state, the chain emits a random sequence of letters, whose first `N` letters have
the law `K.law μ N`. The letters of a finite-state source with letters on its lines, and the pairs
(input, output) of a source feeding a finite-state channel, are such sequences.

The law of the letters `t + 1, …, t + N` is the law of the first `N` letters from the law `μ P^t`
of the state at time `t`; the law from a mixture of initial laws is the mixture of the laws. From a
stationary law of the states the letters form a stationary sequence, whose entropy per letter
converges. From any initial law it converges too, to the same limit as from a stationary law that is
a limit of the averages `(1/T) ∑_{t < T} μ P^t`: the entropy of `N` letters changes by at most
`t log |L|` under a shift by `t`, by at most `log T` under an average of `T` initial laws, and by at
most `η N log |L| + log 2` under a change of the initial law of total variation `η`.

## Main definitions

* `InformationTheory.HMMKernel V L`
* `HMMKernel.emitFrom`, `HMMKernel.emitTo`, `HMMKernel.law`, `HMMKernel.stateMatrix`
* `HMMKernel.map`: the letters relabelled by a function.
* `FiniteStateSource.hmmKernel`: a finite-state source with letters on its lines.

## Main results

* `HMMKernel.isStationaryLaw_law`: the letters from a stationary law form a stationary sequence.
* `InformationTheory.entropy_mixture_bounds`: the entropy of a mixture of laws.
* `HMMKernel.abs_entropy_law_sub_le`, `HMMKernel.entropy_law_mixture_bounds`,
  `HMMKernel.abs_entropy_law_sub_le_of_sum_abs`: the entropy of `N` letters under a shift, a mixture
  and a change of the initial law.
* `HMMKernel.exists_tendsto_entropy_law`: the entropy of `N` letters divided by `N` converges from
  every initial law.
* `FiniteStateSource.letterLaw_eq_law`
* `FiniteStateSource.exists_tendsto_blockEntropy_of_isProb`: the entropy per letter of a source,
  from every law of its initial state.
-/

@[expose] public section

open Filter Topology Finset

namespace InformationTheory

/-- A hidden Markov kernel: in the state `v`, the letter `l` is emitted and the state moves to `v'`
with probability `prob v l v'`. -/
structure HMMKernel (V L : Type*) [Fintype V] [Fintype L] where
  /-- The probability of emitting `l` and moving to `v'` from `v`. -/
  prob : V → L → V → ℝ
  prob_nonneg : ∀ v l v', 0 ≤ prob v l v'
  sum_prob : ∀ v, ∑ l, ∑ v', prob v l v' = 1


section Entropy

variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]

/-- The entropy of the first coordinate is at most the entropy of the pair. -/
theorem entropy_marginalFst_le {p : α × β → ℝ} (hp : ∀ ab, 0 ≤ p ab) :
    entropy (marginalFst p) ≤ entropy p := by
  have h1 := condEntropy_eq_entropy_sub hp
  have h2 := condEntropy_nonneg hp
  linarith

/-- The entropy of the second coordinate is at most the entropy of the pair. -/
theorem entropy_marginalSnd_le {p : α × β → ℝ} (hp : ∀ ab, 0 ≤ p ab) :
    entropy (marginalSnd p) ≤ entropy p := by
  rw [← marginalFst_swapDist, ← entropy_swapDist p]
  exact entropy_marginalFst_le fun ab ↦ hp ab.swap

/-- The entropy of a law of the blocks of `N` letters is at most `N log |L|`. -/
theorem entropy_le_mul_log_card {L : Type*} [Fintype L] {N : ℕ} {p : (Fin N → L) → ℝ}
    (hp : (∀ w, 0 ≤ p w) ∧ ∑ w, p w = 1) : entropy p ≤ N * Real.log (Fintype.card L) := by
  have h := (entropy_le_log_card hp).1
  rwa [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h

/-- For the joint law `λᵢ pᵢ(w)` of an index `i` and a value `w`, the conditional entropy of `w`
given `i` is the mean `∑ λᵢ H(pᵢ)`. -/
theorem condEntropy_mixture (c : ι → ℝ) (p : ι → β → ℝ) (hp : ∀ i, ∑ b, p i b = 1) :
    condEntropy (fun x : ι × β ↦ c x.1 * p x.1 x.2) = ∑ i, c i * entropy (p i) := by
  have hm : ∀ i, marginalFst (fun x : ι × β ↦ c x.1 * p x.1 x.2) i = c i := fun i ↦ by
    simp [marginalFst, ← mul_sum, hp i]
  rw [condEntropy, Fintype.sum_prod_type, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [hm, entropy, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun b _ ↦ ?_
  by_cases hc : c i = 0
  · simp [hc]
  · rw [mul_div_cancel_left₀ _ hc, Real.negMulLog]
    ring

/-- **The entropy of a mixture.** For a law `λ` of an index and laws `pᵢ`, the entropy of the
mixture `∑ λᵢ pᵢ` is at least the mean of the entropies and at most the mean plus `H(λ)`. -/
theorem entropy_mixture_bounds {c : ι → ℝ} (hc : (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1)
    {p : ι → β → ℝ} (hp : ∀ i, (∀ b, 0 ≤ p i b) ∧ ∑ b, p i b = 1) :
    ∑ i, c i * entropy (p i) ≤ entropy (fun b ↦ ∑ i, c i * p i b) ∧
      entropy (fun b ↦ ∑ i, c i * p i b) ≤ ∑ i, c i * entropy (p i) + entropy c := by
  set q : ι × β → ℝ := fun x ↦ c x.1 * p x.1 x.2 with hq
  have hq0 : ∀ x, 0 ≤ q x := fun x ↦ mul_nonneg (hc.1 _) ((hp _).1 _)
  have hq1 : ∑ x, q x = 1 := by
    simp [hq, Fintype.sum_prod_type, ← mul_sum, (hp _).2, hc.2]
  have hcond := condEntropy_mixture c p fun i ↦ (hp i).2
  have hsnd : marginalSnd q = fun b ↦ ∑ i, c i * p i b := rfl
  have hfst : marginalFst q = c := funext fun i ↦ by simp [hq, marginalFst, ← mul_sum, (hp i).2]
  constructor
  · rw [← hsnd, ← hcond]
    exact (condEntropy_le_entropy_marginalSnd ⟨hq0, hq1⟩).1
  · have h1 := entropy_marginalSnd_le hq0
    have h2 := condEntropy_eq_entropy_sub hq0
    rw [hsnd] at h1
    rw [hfst, hcond] at h2
    linarith

/-- The mutual information is `H(x) + H(y) - H(x, y)`. -/
theorem mutualInfo_eq_entropy_add {p : α × β → ℝ} (hp : ∀ ab, 0 ≤ p ab) :
    mutualInfo p = entropy (marginalFst p) + entropy (marginalSnd p) - entropy p := by
  rw [mutualInfo, condEntropy_eq_entropy_sub (p := swapDist p) fun ba ↦ hp ba.swap,
    entropy_swapDist, marginalFst_swapDist]
  ring

/-- The mutual information of a joint law is nonnegative. -/
theorem mutualInfo_nonneg {p : α × β → ℝ} (hp : (∀ ab, 0 ≤ p ab) ∧ ∑ ab, p ab = 1) :
    0 ≤ mutualInfo p := by
  rw [mutualInfo_eq_entropy_add hp.1]
  linarith [(entropy_le_entropy_marginalFst_add hp).1]

/-- The mutual information is at most the entropy of the first coordinate. -/
theorem mutualInfo_le_entropy_marginalFst {p : α × β → ℝ} (hp : ∀ ab, 0 ≤ p ab) :
    mutualInfo p ≤ entropy (marginalFst p) := by
  rw [mutualInfo]
  linarith [condEntropy_nonneg (p := swapDist p) fun ba ↦ hp ba.swap]

/-- For a message `w` sent as `φ w` over a channel `K`, the equivocation of the message is its
entropy less the rate of transmission of the inputs. -/
theorem condEntropy_swap_channel {W X' Y' : Type*} [Fintype W] [Fintype X'] [Fintype Y']
    [DecidableEq X'] {P : W → ℝ} (hP : (∀ w, 0 ≤ P w) ∧ ∑ w, P w = 1) (φ : W → X')
    {K : X' → Y' → ℝ} (hK0 : ∀ x y, 0 ≤ K x y) (hK1 : ∀ x, ∑ y, K x y = 1) :
    condEntropy (swapDist fun wy : W × Y' ↦ P wy.1 * K (φ wy.1) wy.2) =
      entropy P - mutualInfo (fun xy : X' × Y' ↦ (∑ w with φ w = xy.1, P w) * K xy.1 xy.2) := by
  set M : W × Y' → ℝ := fun wy ↦ P wy.1 * K (φ wy.1) wy.2 with hM
  set Px : X' → ℝ := fun x ↦ ∑ w with φ w = x, P w with hPx
  set J : X' × Y' → ℝ := fun xy ↦ Px xy.1 * K xy.1 xy.2 with hJ
  have hM0 : ∀ wy, 0 ≤ M wy := fun wy ↦ mul_nonneg (hP.1 _) (hK0 _ _)
  have hPx0 : ∀ x, 0 ≤ Px x := fun x ↦ sum_nonneg fun w _ ↦ hP.1 w
  have hJ0 : ∀ xy, 0 ≤ J xy := fun xy ↦ mul_nonneg (hPx0 _) (hK0 _ _)
  have h1 : condEntropy (swapDist M) = entropy M - entropy (marginalSnd M) := by
    rw [condEntropy_eq_entropy_sub (p := swapDist M) fun ba ↦ hM0 ba.swap, entropy_swapDist,
      marginalFst_swapDist]
  have hfst : marginalFst M = P := funext fun w ↦ by
    simp [marginalFst, hM, ← mul_sum, hK1]
  have h2 : entropy M = entropy P + ∑ w, P w * entropy (K (φ w)) := by
    have := condEntropy_eq_entropy_sub hM0
    rw [hfst, show condEntropy M = ∑ w, P w * entropy (K (φ w)) from
      condEntropy_mixture P (fun w ↦ K (φ w)) fun w ↦ hK1 _] at this
    linarith
  have hsnd : marginalSnd M = marginalSnd J := funext fun y ↦ by
    simp only [marginalSnd, hM, hJ, hPx, sum_mul]
    rw [← sum_fiberwise univ φ fun w ↦ P w * K (φ w) y]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun w hw ↦ ?_
    rw [(mem_filter.1 hw).2]
  have hcJ : condEntropy J = ∑ w, P w * entropy (K (φ w)) := by
    rw [show condEntropy J = ∑ x, Px x * entropy (K x) from
      condEntropy_mixture Px K hK1]
    simp only [hPx, sum_mul]
    rw [← sum_fiberwise univ φ fun w ↦ P w * entropy (K (φ w))]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun w hw ↦ ?_
    rw [(mem_filter.1 hw).2]
  have hfJ : marginalFst J = Px := funext fun x ↦ by
    simp [marginalFst, hJ, ← mul_sum, hK1]
  have h3 : mutualInfo J = entropy (marginalSnd J) - condEntropy J := by
    rw [mutualInfo_eq_entropy_add hJ0, condEntropy_eq_entropy_sub hJ0]
    ring
  rw [h1, h2, hsnd, h3, hcJ]
  ring

/-- The mutual information does not change under a relabelling of the second coordinate. -/
theorem mutualInfo_comp_equiv_snd {β' : Type*} [Fintype β'] (e : β' ≃ β) {q : α × β → ℝ}
    (hq : ∀ ab, 0 ≤ q ab) :
    mutualInfo (fun ab : α × β' ↦ q (ab.1, e ab.2)) = mutualInfo q := by
  rw [mutualInfo_eq_entropy_add (fun ab ↦ hq _), mutualInfo_eq_entropy_add hq]
  have h1 : marginalFst (fun ab : α × β' ↦ q (ab.1, e ab.2)) = marginalFst q :=
    funext fun a ↦ e.sum_comp fun b ↦ q (a, b)
  have h2 : marginalSnd (fun ab : α × β' ↦ q (ab.1, e ab.2)) = fun b ↦ marginalSnd q (e b) := rfl
  have h3 : entropy (fun ab : α × β' ↦ q (ab.1, e ab.2)) = entropy q :=
    entropy_comp_equiv ((Equiv.refl α).prodCongr e) q
  rw [h1, h2, h3, entropy_comp_equiv e (marginalSnd q)]

/-- When the second coordinate determines the first, the conditional entropy of the first given the
second is zero. -/
theorem condEntropy_swapDist_eq_zero {p : α × β → ℝ} (f : β → α)
    (hf : ∀ a b, a ≠ f b → p (a, b) = 0) : condEntropy (swapDist p) = 0 := by
  have hm : ∀ b, marginalFst (swapDist p) b = p (f b, b) := fun b ↦
    sum_eq_single (f b) (fun a _ ha ↦ hf a b ha) (by simp)
  simp only [condEntropy, neg_eq_zero]
  refine sum_eq_zero fun ba _ ↦ ?_
  rw [hm]
  by_cases h : ba.2 = f ba.1
  · simp only [swapDist, Prod.swap, h]
    by_cases h0 : p (f ba.1, ba.1) = 0
    · simp [h0]
    · rw [div_self h0, Real.log_one, mul_zero]
  · have h0 : swapDist p ba = 0 := hf ba.2 ba.1 h
    rw [h0, zero_mul]

end Entropy

namespace HMMKernel

variable {V L : Type*} [Fintype V] [Fintype L] (K : HMMKernel V L)

/-- The probability that the chain, started in the state `v`, emits first the letters `w`. -/
noncomputable def emitFrom (K : HMMKernel V L) : V → List L → ℝ
  | _, [] => 1
  | v, l :: w => ∑ v', K.prob v l v' * K.emitFrom v' w

/-- The law of the first `N` letters, the state starting with the law `μ`. -/
noncomputable def law (K : HMMKernel V L) (μ : V → ℝ) (N : ℕ) (w : Fin N → L) : ℝ :=
  ∑ v, μ v * K.emitFrom v (List.ofFn w)

/-- The transition matrix of the states. -/
noncomputable def stateMatrix (K : HMMKernel V L) : Matrix V V ℝ :=
  fun v v' ↦ ∑ l, K.prob v l v'

theorem emitFrom_nonneg (v : V) (w : List L) : 0 ≤ K.emitFrom v w := by
  induction w generalizing v with
  | nil => exact zero_le_one
  | cons l w ih => exact sum_nonneg fun v' _ ↦ mul_nonneg (K.prob_nonneg _ _ _) (ih _)

theorem stateMatrix_nonneg (v v' : V) : 0 ≤ K.stateMatrix v v' :=
  sum_nonneg fun _ _ ↦ K.prob_nonneg _ _ _

theorem sum_stateMatrix (v : V) : ∑ v', K.stateMatrix v v' = 1 := by
  rw [← K.sum_prob v]
  exact sum_comm

theorem sum_emitFrom_append (v : V) (w : List L) :
    ∑ l, K.emitFrom v (w ++ [l]) = K.emitFrom v w := by
  induction w generalizing v with
  | nil =>
    simp only [List.nil_append, emitFrom, mul_one]
    exact K.sum_prob v
  | cons a w ih =>
    simp only [List.cons_append, emitFrom]
    rw [sum_comm]
    simp_rw [← mul_sum, ih]

/-- From every state, the probabilities of the blocks of `N` letters sum to one. -/
theorem sum_emitFrom (v : V) (N : ℕ) : ∑ w : Fin N → L, K.emitFrom v (List.ofFn w) = 1 := by
  induction N with
  | zero => simp [emitFrom]
  | succ N ih =>
    rw [sum_block_snoc]
    simp_rw [UnifilarSource.ofFn_block_snoc, K.sum_emitFrom_append, ih]

theorem law_nonneg {μ : V → ℝ} (hμ : ∀ v, 0 ≤ μ v) (N : ℕ) (w : Fin N → L) :
    0 ≤ K.law μ N w :=
  sum_nonneg fun v _ ↦ mul_nonneg (hμ v) (K.emitFrom_nonneg _ _)

theorem sum_law (μ : V → ℝ) (N : ℕ) : ∑ w, K.law μ N w = ∑ v, μ v := by
  simp only [law]
  rw [sum_comm]
  simp_rw [← mul_sum, K.sum_emitFrom, mul_one]

theorem law_isProb {μ : V → ℝ} (hμ : (∀ v, 0 ≤ μ v) ∧ ∑ v, μ v = 1) (N : ℕ) :
    (∀ w, 0 ≤ K.law μ N w) ∧ ∑ w, K.law μ N w = 1 :=
  ⟨K.law_nonneg hμ.1 N, by rw [K.sum_law, hμ.2]⟩

/-- The law of the first `N` letters is the law of the first `N` of `N + 1` letters. -/
theorem sum_law_snoc (μ : V → ℝ) {N : ℕ} (w : Fin N → L) :
    ∑ l, K.law μ (N + 1) (Fin.snoc w l) = K.law μ N w := by
  simp only [law, UnifilarSource.ofFn_block_snoc]
  rw [sum_comm]
  simp_rw [← mul_sum, K.sum_emitFrom_append]

/-- The law of the letters `2, …, N + 1` is the law of the first `N` letters from the law `μ P` of
the state at time one. -/
theorem sum_law_cons (μ : V → ℝ) {N : ℕ} (w : Fin N → L) :
    ∑ l, K.law μ (N + 1) (Fin.cons l w) = K.law (Matrix.vecMul μ K.stateMatrix) N w := by
  simp only [law, UnifilarSource.ofFn_block_cons, emitFrom, Matrix.vecMul, dotProduct, stateMatrix]
  calc ∑ l, ∑ v, μ v * ∑ v', K.prob v l v' * K.emitFrom v' (List.ofFn w)
      = ∑ v, ∑ v', ∑ l, μ v * (K.prob v l v' * K.emitFrom v' (List.ofFn w)) := by
        simp_rw [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun v _ ↦ sum_comm
    _ = ∑ v', ∑ v, ∑ l, μ v * K.prob v l v' * K.emitFrom v' (List.ofFn w) := by
        rw [sum_comm]
        simp_rw [mul_assoc]
    _ = _ := by simp_rw [mul_sum, sum_mul]

/-- The law of the letters is linear in the law of the initial state. -/
theorem law_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (μ : ι → V → ℝ) (N : ℕ) (w : Fin N → L) :
    K.law (fun v ↦ ∑ i ∈ s, c i * μ i v) N w = ∑ i ∈ s, c i * K.law (μ i) N w := by
  simp only [law, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun v _ ↦ by ring


/-- From a stationary law of the states, the letters form a stationary sequence. -/
theorem isStationaryLaw_law {μ : V → ℝ} (hμ : MarkovChain.IsStationary K.stateMatrix μ) :
    IsStationaryLaw (K.law μ) where
  nonneg N w := K.law_nonneg hμ.1 N w
  zero w := by simp [law, emitFrom, hμ.2.1]
  sum_snoc N w := K.sum_law_snoc μ w
  sum_cons N w := by rw [K.sum_law_cons, hμ.2.2]


section Map

variable {L' : Type*} [Fintype L'] [DecidableEq L']

/-- The letters of `K` relabelled by `f`. -/
noncomputable def map (K : HMMKernel V L) (f : L → L') : HMMKernel V L' where
  prob v l' v' := ∑ l ∈ univ.filter (fun l ↦ f l = l'), K.prob v l v'
  prob_nonneg v l' v' := sum_nonneg fun l _ ↦ K.prob_nonneg _ _ _
  sum_prob v := by
    rw [← K.sum_prob v]
    rw [Finset.sum_comm (t := univ) (s := univ)]
    rw [Finset.sum_comm (t := univ) (s := univ) (f := fun l v' ↦ K.prob v l v')]
    refine sum_congr rfl fun v' _ ↦ ?_
    exact sum_fiberwise univ f (fun l ↦ K.prob v l v')

theorem emitFrom_map (f : L → L') (v : V) {N : ℕ} (w' : Fin N → L') :
    (K.map f).emitFrom v (List.ofFn w') =
      ∑ w : Fin N → L with f ∘ w = w', K.emitFrom v (List.ofFn w) := by
  induction N generalizing v with
  | zero =>
    have h : ∀ w : Fin 0 → L, f ∘ w = w' := fun w ↦ funext fun i ↦ i.elim0
    simp [h, emitFrom]
  | succ N ih =>
    have hw : w' = Fin.cons (w' 0) (Fin.tail w') := (Fin.cons_self_tail w').symm
    rw [hw]
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, emitFrom, map]
    have key : ∀ (a : L) (u : Fin N → L), (f ∘ (Fin.cons a u : Fin (N + 1) → L) =
        Fin.cons (w' 0) (Fin.tail w')) ↔ (f a = w' 0 ∧ f ∘ u = Fin.tail w') := by
      intro a u
      rw [← Fin.cons_self_tail (f ∘ (Fin.cons a u : Fin (N + 1) → L)), Fin.cons_inj]
      simp only [Function.comp_apply, Fin.cons_zero, and_congr_right_iff]
      exact fun _ ↦ Iff.rfl
    rw [sum_filter, sum_block_cons]
    simp only [Fin.cons_zero, Fin.cons_succ, key, ite_and]
    calc ∑ v', (∑ l with f l = w' 0, K.prob v l v') *
          (K.map f).emitFrom v' (List.ofFn fun i ↦ Fin.tail w' i)
        = ∑ v', ∑ a, ∑ u : Fin N → L, if f a = w' 0 then (if f ∘ u = Fin.tail w' then
            K.prob v a v' * K.emitFrom v' (List.ofFn u) else 0) else 0 := by
          refine sum_congr rfl fun v' _ ↦ ?_
          rw [show (List.ofFn fun i ↦ Fin.tail w' i) = List.ofFn (Fin.tail w') from rfl,
            ih v' (Fin.tail w'), sum_filter, sum_mul]
          refine sum_congr rfl fun a _ ↦ ?_
          rw [sum_filter, mul_sum]
          split_ifs <;> simp
      _ = _ := by
          rw [Finset.sum_comm]
          refine sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]
          refine sum_congr rfl fun u _ ↦ ?_
          split_ifs <;> simp

theorem stateMatrix_map (f : L → L') : (K.map f).stateMatrix = K.stateMatrix := by
  funext v v'
  simp only [stateMatrix, map]
  exact sum_fiberwise univ f (fun l ↦ K.prob v l v')

/-- The law of the relabelled letters is the image of the law of the letters. -/
theorem law_map (f : L → L') (μ : V → ℝ) {N : ℕ} (w' : Fin N → L') :
    (K.map f).law μ N w' = ∑ w : Fin N → L with f ∘ w = w', K.law μ N w := by
  simp only [law, emitFrom_map, mul_sum]
  rw [Finset.sum_comm]

end Map

section Pairs

variable {X Y : Type*} [Fintype X] [Fintype Y] (K : HMMKernel V (X × Y))

/-- The law of the first `N` pairs of letters, as a law of a pair of blocks. -/
noncomputable def pairLaw (μ : V → ℝ) (N : ℕ) : (Fin N → X) × (Fin N → Y) → ℝ :=
  fun xy ↦ K.law μ N fun k ↦ (xy.1 k, xy.2 k)

theorem entropy_pairLaw (μ : V → ℝ) (N : ℕ) : entropy (K.pairLaw μ N) = entropy (K.law μ N) := by
  rw [← entropy_comp_equiv (Equiv.arrowProdEquivProdArrow (Fin N) (fun _ ↦ X) (fun _ ↦ Y))
    (K.pairLaw μ N)]
  rfl

theorem pairLaw_isProb {μ : V → ℝ} (hμ : (∀ v, 0 ≤ μ v) ∧ ∑ v, μ v = 1) (N : ℕ) :
    (∀ xy, 0 ≤ K.pairLaw μ N xy) ∧ ∑ xy, K.pairLaw μ N xy = 1 := by
  refine ⟨fun xy ↦ K.law_nonneg hμ.1 N _, ?_⟩
  rw [← (K.law_isProb hμ N).2,
    ← (Equiv.arrowProdEquivProdArrow (Fin N) (fun _ ↦ X) (fun _ ↦ Y)).symm.sum_comp]
  rfl

theorem marginalFst_pairLaw [DecidableEq X] (μ : V → ℝ) (N : ℕ) :
    marginalFst (K.pairLaw μ N) = (K.map Prod.fst).law μ N := by
  classical
  funext x
  rw [law_map, sum_filter,
    ← (Equiv.arrowProdEquivProdArrow (Fin N) (fun _ ↦ X) (fun _ ↦ Y)).symm.sum_comp]
  simp only [marginalFst, pairLaw, Fintype.sum_prod_type]
  rw [sum_eq_single x (fun x' _ hx' ↦ ?_) (by simp)]
  · refine sum_congr rfl fun y _ ↦ ?_
    rw [ite_eq_left]
    · rfl
    · funext k; rfl
  · refine sum_eq_zero fun y _ ↦ ite_eq_right fun h ↦ hx' ?_
    funext k
    exact congrFun h k

theorem marginalSnd_pairLaw [DecidableEq Y] (μ : V → ℝ) (N : ℕ) :
    marginalSnd (K.pairLaw μ N) = (K.map Prod.snd).law μ N := by
  classical
  funext y
  rw [law_map, sum_filter,
    ← (Equiv.arrowProdEquivProdArrow (Fin N) (fun _ ↦ X) (fun _ ↦ Y)).symm.sum_comp]
  simp only [marginalSnd, pairLaw, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  rw [sum_eq_single y (fun y' _ hy' ↦ ?_) (by simp)]
  · refine sum_congr rfl fun x _ ↦ ?_
    rw [ite_eq_left]
    · rfl
    · funext k; rfl
  · refine sum_eq_zero fun x _ ↦ ite_eq_right fun h ↦ hy' ?_
    funext k
    exact congrFun h k

end Pairs

section Shift

variable [DecidableEq V]

/-- The probability that the chain, started in the state `v`, emits first the letters `w` and is
then in the state `v'`. -/
noncomputable def emitTo (K : HMMKernel V L) : V → List L → V → ℝ
  | v, [], v' => if v = v' then 1 else 0
  | v, l :: w, v' => ∑ u, K.prob v l u * K.emitTo u w v'

theorem emitTo_nonneg (v : V) (w : List L) (v' : V) : 0 ≤ K.emitTo v w v' := by
  induction w generalizing v with
  | nil => simp only [emitTo]; split_ifs <;> norm_num
  | cons l w ih => exact sum_nonneg fun u _ ↦ mul_nonneg (K.prob_nonneg _ _ _) (ih _)

theorem emitFrom_append (v : V) (w w' : List L) :
    K.emitFrom v (w ++ w') = ∑ v', K.emitTo v w v' * K.emitFrom v' w' := by
  induction w generalizing v with
  | nil => simp [emitTo]
  | cons l w ih =>
    simp only [List.cons_append, emitFrom, emitTo, ih, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

theorem sum_emitTo (v : V) (t : ℕ) (v' : V) :
    ∑ u : Fin t → L, K.emitTo v (List.ofFn u) v' = (K.stateMatrix ^ t) v v' := by
  induction t generalizing v with
  | zero => simp [emitTo, Matrix.one_apply]
  | succ t ih =>
    rw [sum_block_cons, pow_succ', Matrix.mul_apply]
    simp_rw [UnifilarSource.ofFn_block_cons, emitTo]
    calc ∑ a : L, ∑ u : Fin t → L, ∑ x, K.prob v a x * K.emitTo x (List.ofFn u) v'
        = ∑ a : L, ∑ x, K.prob v a x * ∑ u : Fin t → L, K.emitTo x (List.ofFn u) v' := by
          refine sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]
          simp_rw [mul_sum]
      _ = ∑ x, K.stateMatrix v x * (K.stateMatrix ^ t) x v' := by
          simp_rw [ih, stateMatrix, sum_mul]
          rw [Finset.sum_comm]

theorem emitFrom_eq_sum_emitTo (v : V) (w : List L) : K.emitFrom v w = ∑ v', K.emitTo v w v' := by
  simpa [emitFrom] using K.emitFrom_append v w []

/-- The law of `t + N` letters, split into the first `t` and the last `N`. -/
theorem law_append (μ : V → ℝ) {t N : ℕ} (u : Fin t → L) (w : Fin N → L) :
    K.law μ (t + N) (Fin.append u w) =
      ∑ v, μ v * ∑ v', K.emitTo v (List.ofFn u) v' * K.emitFrom v' (List.ofFn w) := by
  rw [law, List.ofFn_fin_append]
  simp_rw [K.emitFrom_append]

/-- The first `t` of `t + N` letters have the law of the first `t` letters. -/
theorem sum_law_append_right (μ : V → ℝ) {t N : ℕ} (u : Fin t → L) :
    ∑ w : Fin N → L, K.law μ (t + N) (Fin.append u w) = K.law μ t u := by
  calc ∑ w : Fin N → L, K.law μ (t + N) (Fin.append u w)
      = ∑ w : Fin N → L, ∑ v, μ v * ∑ v', K.emitTo v (List.ofFn u) v' *
          K.emitFrom v' (List.ofFn w) := sum_congr rfl fun w _ ↦ K.law_append μ u w
    _ = ∑ v, μ v * ∑ v', K.emitTo v (List.ofFn u) v' *
          ∑ w : Fin N → L, K.emitFrom v' (List.ofFn w) := by
        rw [Finset.sum_comm]
        refine sum_congr rfl fun v _ ↦ ?_
        rw [← mul_sum]
        congr 1
        rw [Finset.sum_comm]
        simp_rw [mul_sum]
    _ = K.law μ t u := by
        simp_rw [K.sum_emitFrom, mul_one, law, K.emitFrom_eq_sum_emitTo]

/-- The last `N` of `t + N` letters have the law of the first `N` letters from the law `μ P^t` of
the state at time `t`. -/
theorem sum_law_append_left (μ : V → ℝ) {t N : ℕ} (w : Fin N → L) :
    ∑ u : Fin t → L, K.law μ (t + N) (Fin.append u w) =
      K.law (Matrix.vecMul μ (K.stateMatrix ^ t)) N w := by
  calc ∑ u : Fin t → L, K.law μ (t + N) (Fin.append u w)
      = ∑ u : Fin t → L, ∑ v, μ v * ∑ v', K.emitTo v (List.ofFn u) v' *
          K.emitFrom v' (List.ofFn w) := sum_congr rfl fun u _ ↦ K.law_append μ u w
    _ = ∑ v, μ v * ∑ v', (∑ u : Fin t → L, K.emitTo v (List.ofFn u) v') *
          K.emitFrom v' (List.ofFn w) := by
        rw [Finset.sum_comm]
        refine sum_congr rfl fun v _ ↦ ?_
        rw [← mul_sum]
        congr 1
        rw [Finset.sum_comm]
        simp_rw [sum_mul]
    _ = K.law (Matrix.vecMul μ (K.stateMatrix ^ t)) N w := by
        simp_rw [K.sum_emitTo, law, Matrix.vecMul, dotProduct, sum_mul, mul_sum]
        rw [Finset.sum_comm]
        exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

end Shift


section Rate

variable [DecidableEq V]

theorem stateMatrix_mem_rowStochastic : K.stateMatrix ∈ Matrix.rowStochastic ℝ V :=
  Matrix.mem_rowStochastic_iff_sum.2 ⟨K.stateMatrix_nonneg, K.sum_stateMatrix⟩

/-- The law of the state at time `t` is a law. -/
theorem vecMul_pow_isProb {μ : V → ℝ} (hμ : (∀ v, 0 ≤ μ v) ∧ ∑ v, μ v = 1) (t : ℕ) :
    (∀ v, 0 ≤ Matrix.vecMul μ (K.stateMatrix ^ t) v) ∧
      ∑ v, Matrix.vecMul μ (K.stateMatrix ^ t) v = 1 := by
  have hP := pow_mem K.stateMatrix_mem_rowStochastic t
  refine ⟨Matrix.nonneg_vecMul_of_mem_rowStochastic hP hμ.1, ?_⟩
  have h := Matrix.vecMul_dotProduct_one_eq_one_rowStochastic hP
    (x := μ) (by simpa [dotProduct] using hμ.2)
  simpa [dotProduct] using h

/-- The `t + N` letters, as the pair (first `t`, last `N`). -/
private noncomputable def splitLaw (μ : V → ℝ) (t N : ℕ) : (Fin t → L) × (Fin N → L) → ℝ :=
  fun p ↦ K.law μ (t + N) (Fin.append p.1 p.2)

omit [DecidableEq V] in
private theorem entropy_splitLaw (μ : V → ℝ) (t N : ℕ) :
    entropy (K.splitLaw μ t N) = entropy (K.law μ (t + N)) := by
  have h := entropy_comp_equiv (Fin.appendEquiv t N) (K.law μ (t + N))
  exact h

omit [DecidableEq V] in
private theorem splitLaw_isProb {μ : V → ℝ} (hμ : (∀ v, 0 ≤ μ v) ∧ ∑ v, μ v = 1) (t N : ℕ) :
    (∀ p, 0 ≤ K.splitLaw μ t N p) ∧ ∑ p, K.splitLaw μ t N p = 1 := by
  refine ⟨fun p ↦ K.law_nonneg hμ.1 _ _, ?_⟩
  rw [← (K.law_isProb hμ (t + N)).2]
  exact (Fin.appendEquiv t N).sum_comp (K.law μ (t + N))

private theorem marginalFst_splitLaw (μ : V → ℝ) (t N : ℕ) :
    marginalFst (K.splitLaw μ t N) = K.law μ t :=
  funext fun u ↦ K.sum_law_append_right μ u

private theorem marginalSnd_splitLaw (μ : V → ℝ) (t N : ℕ) :
    marginalSnd (K.splitLaw μ t N) = K.law (Matrix.vecMul μ (K.stateMatrix ^ t)) N :=
  funext fun w ↦ K.sum_law_append_left μ w

/-- **A shift by `t` changes the entropy of `N` letters by at most `t log |L|`.** -/
theorem abs_entropy_law_sub_le {μ : V → ℝ} (hμ : (∀ v, 0 ≤ μ v) ∧ ∑ v, μ v = 1) (t N : ℕ) :
    |entropy (K.law μ N) - entropy (K.law (Matrix.vecMul μ (K.stateMatrix ^ t)) N)| ≤
      t * Real.log (Fintype.card L) := by
  have hp := K.splitLaw_isProb hμ t N
  have hq := K.splitLaw_isProb hμ N t
  have h1 := entropy_marginalSnd_le hp.1
  have h2 := (entropy_le_entropy_marginalFst_add hp).1
  have h3 := entropy_marginalFst_le hq.1
  have h4 := (entropy_le_entropy_marginalFst_add hq).1
  rw [marginalSnd_splitLaw, entropy_splitLaw] at h1
  rw [marginalFst_splitLaw, marginalSnd_splitLaw, entropy_splitLaw] at h2
  rw [marginalFst_splitLaw, entropy_splitLaw] at h3
  rw [marginalFst_splitLaw, marginalSnd_splitLaw, entropy_splitLaw] at h4
  have hc : entropy (K.law μ (N + t)) = entropy (K.law μ (t + N)) :=
    congrArg (fun M ↦ entropy (K.law μ M)) (Nat.add_comm N t)
  have h5 := entropy_le_mul_log_card (K.law_isProb hμ t)
  have h6 := entropy_le_mul_log_card (K.law_isProb (K.vecMul_pow_isProb hμ N) t)
  rw [abs_le]
  constructor <;> linarith

omit [DecidableEq V] in
/-- **A mixture of initial laws changes the entropy of `N` letters by at most the entropy of the
weights.** -/
theorem entropy_law_mixture_bounds {ι : Type*} [Fintype ι] {c : ι → ℝ}
    (hc : (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1) {μ : ι → V → ℝ}
    (hμ : ∀ i, (∀ v, 0 ≤ μ i v) ∧ ∑ v, μ i v = 1) (N : ℕ) :
    ∑ i, c i * entropy (K.law (μ i) N) ≤ entropy (K.law (fun v ↦ ∑ i, c i * μ i v) N) ∧
      entropy (K.law (fun v ↦ ∑ i, c i * μ i v) N) ≤
        ∑ i, c i * entropy (K.law (μ i) N) + entropy c := by
  have h : K.law (fun v ↦ ∑ i, c i * μ i v) N = fun w ↦ ∑ i, c i * K.law (μ i) N w :=
    funext fun w ↦ K.law_sum univ c μ N w
  rw [h]
  exact entropy_mixture_bounds hc fun i ↦ K.law_isProb (hμ i) N

end Rate


section Limit

variable [DecidableEq V]

omit [DecidableEq V] in
/-- **A change of the initial law changes the entropy of `N` letters little**: by at most
`‖μ - μ'‖₁ N log |L| + log 2`. -/
theorem abs_entropy_law_sub_le_of_sum_abs {μ μ' : V → ℝ} (hμ : (∀ v, 0 ≤ μ v) ∧ ∑ v, μ v = 1)
    (hμ' : (∀ v, 0 ≤ μ' v) ∧ ∑ v, μ' v = 1) (N : ℕ) :
    |entropy (K.law μ N) - entropy (K.law μ' N)| ≤
      (∑ v, |μ v - μ' v|) * (N * Real.log (Fintype.card L)) + Real.log 2 := by
  set B := (N : ℝ) * Real.log (Fintype.card L) with hB
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hH0 := entropy_nonneg (K.law_isProb hμ N)
  have hH0' := entropy_nonneg (K.law_isProb hμ' N)
  have hH1 := entropy_le_mul_log_card (K.law_isProb hμ N)
  have hH1' := entropy_le_mul_log_card (K.law_isProb hμ' N)
  have hB0 : 0 ≤ B := hH0.trans hH1
  set m : V → ℝ := fun v ↦ min (μ v) (μ' v) with hm
  set η := ∑ v, (μ v - m v) with hη
  have hd0 : ∀ v, 0 ≤ μ v - m v := fun v ↦ sub_nonneg.2 (min_le_left _ _)
  have hd0' : ∀ v, 0 ≤ μ' v - m v := fun v ↦ sub_nonneg.2 (min_le_right _ _)
  have hm0 : ∀ v, 0 ≤ m v := fun v ↦ le_min (hμ.1 v) (hμ'.1 v)
  have hη' : ∑ v, (μ' v - m v) = η := by
    simp only [hη, sum_sub_distrib, hμ.2, hμ'.2]
  have hη0 : 0 ≤ η := sum_nonneg fun v _ ↦ hd0 v
  have habs : ∑ v, |μ v - μ' v| = 2 * η := by
    rw [two_mul]
    nth_rewrite 2 [← hη']
    rw [hη, ← sum_add_distrib]
    refine sum_congr rfl fun v _ ↦ ?_
    rcases le_total (μ v) (μ' v) with h | h
    · rw [abs_of_nonpos (by linarith)]
      simp only [hm, min_eq_left h]
      ring
    · rw [abs_of_nonneg (by linarith)]
      simp only [hm, min_eq_right h]
      ring
  rw [habs]
  rcases eq_or_lt_of_le hη0 with h0 | h0
  · -- `μ = μ'`
    have he : μ = μ' := by
      have h1 := (sum_eq_zero_iff_of_nonneg fun v _ ↦ hd0 v).1 h0.symm
      have h2 := (sum_eq_zero_iff_of_nonneg fun v _ ↦ hd0' v).1 (hη'.trans h0.symm)
      funext v
      linarith [h1 v (mem_univ v), h2 v (mem_univ v)]
    rw [he, sub_self, abs_zero]
    positivity
  rcases le_or_gt (1 / 2) η with h1 | h1
  · rw [abs_le]
    constructor <;> nlinarith
  · -- the decomposition `μ = (1 - η) ν₀ + η ν₁`, `μ' = (1 - η) ν₀ + η ν₁'`
    have h1η : 0 < 1 - η := by linarith
    let c : Fin 2 → ℝ := ![1 - η, η]
    have hc : (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 := ⟨fun i ↦ by fin_cases i <;> simp [c] <;> linarith,
      by simp [c, Fin.sum_univ_two]⟩
    have hcH : entropy c ≤ Real.log 2 := by
      simpa using (entropy_le_log_card hc).1
    let ν₀ : V → ℝ := fun v ↦ m v / (1 - η)
    have hν₀ : (∀ v, 0 ≤ ν₀ v) ∧ ∑ v, ν₀ v = 1 := by
      refine ⟨fun v ↦ div_nonneg (hm0 v) h1η.le, ?_⟩
      rw [← sum_div, div_eq_one_iff_eq h1η.ne']
      have : ∑ v, m v = ∑ v, μ v - η := by rw [hη, sum_sub_distrib]; ring
      rw [this, hμ.2]
    have hν (d : V → ℝ) (hd : ∀ v, 0 ≤ d v - m v) (hds : ∑ v, (d v - m v) = η) :
        (∀ v, 0 ≤ (d v - m v) / η) ∧ ∑ v, (d v - m v) / η = 1 :=
      ⟨fun v ↦ div_nonneg (hd v) h0.le, by rw [← sum_div, hds, div_self h0.ne']⟩
    have hdec (d : V → ℝ) : d = fun v ↦ ∑ i, c i * (![ν₀, fun v ↦ (d v - m v) / η] i) v := by
      funext v
      simp only [Fin.sum_univ_two, c, ν₀]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
      ring
    have hb := K.entropy_law_mixture_bounds hc (μ := ![ν₀, fun v ↦ (μ v - m v) / η])
      (fun i ↦ by fin_cases i; exacts [hν₀, hν μ hd0 rfl]) N
    have hb' := K.entropy_law_mixture_bounds hc (μ := ![ν₀, fun v ↦ (μ' v - m v) / η])
      (fun i ↦ by fin_cases i; exacts [hν₀, hν μ' hd0' hη']) N
    rw [← hdec μ] at hb
    rw [← hdec μ'] at hb'
    simp only [Fin.sum_univ_two, c, Matrix.cons_val_zero, Matrix.cons_val_one] at hb hb'
    have e1 := entropy_nonneg (K.law_isProb (hν μ hd0 rfl) N)
    have e2 := entropy_le_mul_log_card (K.law_isProb (hν μ hd0 rfl) N)
    have e3 := entropy_nonneg (K.law_isProb (hν μ' hd0' hη') N)
    have e4 := entropy_le_mul_log_card (K.law_isProb (hν μ' hd0' hη') N)
    rw [abs_le]
    constructor <;> nlinarith

/-- The average `(1/(T + 1)) ∑_{t ≤ T} μ P^t` of the laws of the state over the first `T + 1`
times. -/
noncomputable def cesaro (μ : V → ℝ) (T : ℕ) : V → ℝ :=
  fun v ↦ ∑ t : Fin (T + 1), (1 / (T + 1 : ℝ)) * Matrix.vecMul μ (K.stateMatrix ^ (t : ℕ)) v

theorem cesaro_isProb {μ : V → ℝ} (hμ : (∀ v, 0 ≤ μ v) ∧ ∑ v, μ v = 1) (T : ℕ) :
    (∀ v, 0 ≤ K.cesaro μ T v) ∧ ∑ v, K.cesaro μ T v = 1 := by
  have hT : (0 : ℝ) < T + 1 := by positivity
  refine ⟨fun v ↦ sum_nonneg fun t _ ↦ mul_nonneg (by positivity)
    ((K.vecMul_pow_isProb hμ t).1 v), ?_⟩
  calc ∑ v, K.cesaro μ T v = ∑ t : Fin (T + 1), (1 / (T + 1 : ℝ)) *
        ∑ v, Matrix.vecMul μ (K.stateMatrix ^ (t : ℕ)) v := by
        simp only [cesaro]
        rw [Finset.sum_comm]
        simp_rw [mul_sum]
    _ = ∑ _t : Fin (T + 1), (1 / (T + 1 : ℝ)) := by
        simp_rw [(K.vecMul_pow_isProb hμ _).2, mul_one]
    _ = 1 := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp

/-- The average of the laws of the state over the first `T + 1` times changes the entropy of `N`
letters by at most `(T + 1) log |L| + log (T + 1)`. -/
theorem abs_entropy_law_sub_cesaro_le {μ : V → ℝ} (hμ : (∀ v, 0 ≤ μ v) ∧ ∑ v, μ v = 1)
    (T N : ℕ) :
    |entropy (K.law μ N) - entropy (K.law (K.cesaro μ T) N)| ≤
      (T + 1) * Real.log (Fintype.card L) + Real.log (T + 1) := by
  have hT : (0 : ℝ) < T + 1 := by positivity
  let c : Fin (T + 1) → ℝ := fun _ ↦ 1 / (T + 1 : ℝ)
  have hc : (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 := ⟨fun _ ↦ by positivity, by
    simp [c, Finset.card_univ]; field_simp⟩
  have hcH : entropy c = Real.log (T + 1) := by
    have := entropy_uniform (α := Fin (T + 1))
    simpa [c] using this
  have hb := K.entropy_law_mixture_bounds hc
    (μ := fun t : Fin (T + 1) ↦ Matrix.vecMul μ (K.stateMatrix ^ (t : ℕ)))
    (fun t ↦ K.vecMul_pow_isProb hμ t) N
  have hL : 0 ≤ Real.log (Fintype.card L) := Real.log_natCast_nonneg _
  -- each shifted law is within `(T + 1) log |L|` of `μ`
  have hshift : ∀ t : Fin (T + 1),
      |entropy (K.law μ N) - entropy (K.law (Matrix.vecMul μ (K.stateMatrix ^ (t : ℕ))) N)| ≤
        (T + 1) * Real.log (Fintype.card L) := fun t ↦
    (K.abs_entropy_law_sub_le hμ t N).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast t.is_lt.le) hL)
  have hsum : |entropy (K.law μ N) - ∑ t, c t *
      entropy (K.law (Matrix.vecMul μ (K.stateMatrix ^ (t : ℕ))) N)| ≤
        (T + 1) * Real.log (Fintype.card L) := by
    have : entropy (K.law μ N) - ∑ t, c t *
        entropy (K.law (Matrix.vecMul μ (K.stateMatrix ^ (t : ℕ))) N) =
          ∑ t, c t * (entropy (K.law μ N) -
            entropy (K.law (Matrix.vecMul μ (K.stateMatrix ^ (t : ℕ))) N)) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hc.2, one_mul]
    rw [this]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ t, |c t * (entropy (K.law μ N) -
            entropy (K.law (Matrix.vecMul μ (K.stateMatrix ^ (t : ℕ))) N))|
        ≤ ∑ t, c t * ((T + 1) * Real.log (Fintype.card L)) := sum_le_sum fun t _ ↦ by
          rw [abs_mul, abs_of_nonneg (hc.1 t)]
          exact mul_le_mul_of_nonneg_left (hshift t) (hc.1 t)
      _ = (T + 1) * Real.log (Fintype.card L) := by rw [← sum_mul, hc.2, one_mul]
  have hces : K.cesaro μ T = fun v ↦ ∑ i, c i *
      (fun t : Fin (T + 1) ↦ Matrix.vecMul μ (K.stateMatrix ^ (t : ℕ))) i v := rfl
  rw [hces]
  rw [abs_le] at hsum ⊢
  constructor <;> linarith [hb.1, hb.2]

/-- `cesaro μ T P - cesaro μ T = (μ P^{T+1} - μ) / (T + 1)` tends to zero. -/
theorem tendsto_vecMul_cesaro_sub {μ : V → ℝ} (hμ : (∀ v, 0 ≤ μ v) ∧ ∑ v, μ v = 1) :
    Tendsto (fun T : ℕ ↦ Matrix.vecMul (K.cesaro μ T) K.stateMatrix - K.cesaro μ T) atTop
      (𝓝 0) := by
  have hdiff : ∀ T, Matrix.vecMul (K.cesaro μ T) K.stateMatrix - K.cesaro μ T =
      fun v ↦ (1 / (T + 1 : ℝ)) * (Matrix.vecMul μ (K.stateMatrix ^ (T + 1)) v - μ v) := by
    intro T
    funext v
    set f : ℕ → ℝ := fun t ↦ Matrix.vecMul μ (K.stateMatrix ^ t) v with hf
    have h1 : Matrix.vecMul (K.cesaro μ T) K.stateMatrix v =
        ∑ t : Fin (T + 1), (1 / (T + 1 : ℝ)) * f ((t : ℕ) + 1) := by
      simp only [cesaro, hf, Matrix.vecMul, dotProduct, sum_mul, pow_succ, Matrix.mul_apply,
        mul_sum]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun t _ ↦ ?_
      rw [Finset.sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
    have h2 : K.cesaro μ T v = ∑ t : Fin (T + 1), (1 / (T + 1 : ℝ)) * f t := rfl
    have h3 : ∑ t : Fin (T + 1), (f ((t : ℕ) + 1) - f t) = f (T + 1) - f 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun t ↦ f (t + 1) - f t), Finset.sum_range_sub]
    have h4 : f 0 = μ v := by simp [hf]
    rw [Pi.sub_apply, h1, h2, ← sum_sub_distrib]
    simp_rw [← mul_sub]
    rw [← mul_sum, h3, h4]
  simp_rw [hdiff]
  rw [tendsto_pi_nhds]
  intro v
  have hb : ∀ T : ℕ, |Matrix.vecMul μ (K.stateMatrix ^ (T + 1)) v - μ v| ≤ 2 := by
    intro T
    have h1 := (K.vecMul_pow_isProb hμ (T + 1)).1 v
    have h2 : Matrix.vecMul μ (K.stateMatrix ^ (T + 1)) v ≤ 1 := by
      rw [← (K.vecMul_pow_isProb hμ (T + 1)).2]
      exact single_le_sum (fun w _ ↦ (K.vecMul_pow_isProb hμ (T + 1)).1 w) (mem_univ v)
    have h3 := hμ.1 v
    have h4 : μ v ≤ 1 := by
      rw [← hμ.2]
      exact single_le_sum (fun w _ ↦ hμ.1 w) (mem_univ v)
    rw [abs_le]; constructor <;> linarith
  have hlim0 : Tendsto (fun T : ℕ ↦ (1 / (T + 1 : ℝ)) * 2) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).mul_const (2 : ℝ)
  refine squeeze_zero_norm (fun T ↦ ?_) hlim0
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (T + 1))]
  exact mul_le_mul_of_nonneg_left (hb T) (by positivity)

/-- A limit of the averages of the laws of the state along times that tend to infinity is a
stationary law. -/
theorem isStationary_of_tendsto_cesaro {μ : V → ℝ} (hμ : (∀ v, 0 ≤ μ v) ∧ ∑ v, μ v = 1)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {ν : V → ℝ}
    (hlim : Tendsto (fun j ↦ K.cesaro μ (φ j)) atTop (𝓝 ν)) :
    MarkovChain.IsStationary K.stateMatrix ν := by
  have hprob : ∀ T, (∀ v, 0 ≤ K.cesaro μ T v) ∧ ∑ v, K.cesaro μ T v = 1 :=
    K.cesaro_isProb hμ
  refine ⟨fun v ↦ ge_of_tendsto ((continuous_apply v).tendsto ν |>.comp hlim)
    (Eventually.of_forall fun j ↦ (hprob (φ j)).1 v), ?_, ?_⟩
  · have hc : Continuous fun x : V → ℝ ↦ ∑ v, x v := by fun_prop
    have h1 := (hc.tendsto ν).comp hlim
    have h2 : (fun x : V → ℝ ↦ ∑ v, x v) ∘ (fun j ↦ K.cesaro μ (φ j)) = fun _ ↦ 1 :=
      funext fun j ↦ (hprob (φ j)).2
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  · have hcont : Continuous fun x : V → ℝ ↦ Matrix.vecMul x K.stateMatrix - x := by
      fun_prop
    have h1 := (hcont.tendsto ν).comp hlim
    have h2 := (K.tendsto_vecMul_cesaro_sub hμ).comp hφ
    exact sub_eq_zero.1 (tendsto_nhds_unique h1 h2)

/-- The averages of the laws of the state have a limit point along a subsequence, and it is a
stationary law. -/
theorem exists_isStationary_tendsto_cesaro {μ : V → ℝ} (hμ : (∀ v, 0 ≤ μ v) ∧ ∑ v, μ v = 1) :
    ∃ ν, MarkovChain.IsStationary K.stateMatrix ν ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j ↦ K.cesaro μ (φ j)) atTop (𝓝 ν) := by
  have hprob : ∀ T, (∀ v, 0 ≤ K.cesaro μ T v) ∧ ∑ v, K.cesaro μ T v = 1 :=
    K.cesaro_isProb hμ
  set s : Set (V → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc 0 1 with hs
  have hsc : IsCompact s := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hmem : ∀ T, K.cesaro μ T ∈ s := fun T v _ ↦ ⟨(hprob T).1 v, by
    rw [← (hprob T).2]
    exact single_le_sum (fun w _ ↦ (hprob T).1 w) (mem_univ v)⟩
  obtain ⟨ν, -, φ, hφ, hlim⟩ := hsc.tendsto_subseq hmem
  exact ⟨ν, K.isStationary_of_tendsto_cesaro hμ hφ.tendsto_atTop hlim, φ, hφ, hlim⟩

/-- When the averages of the laws of the state tend to the stationary law `ν` along some times, the
entropy per letter from `μ` has the limit of the entropy per letter from `ν`. -/
theorem tendsto_entropy_law_of_cesaro {μ : V → ℝ} (hμ : (∀ v, 0 ≤ μ v) ∧ ∑ v, μ v = 1)
    {ν : V → ℝ} (hν : MarkovChain.IsStationary K.stateMatrix ν) {φ : ℕ → ℕ}
    (hlim : Tendsto (fun j ↦ K.cesaro μ (φ j)) atTop (𝓝 ν)) {h : ℝ}
    (hh : Tendsto (fun N : ℕ ↦ entropy (K.law ν N) / N) atTop (𝓝 h)) :
    Tendsto (fun N : ℕ ↦ entropy (K.law μ N) / N) atTop (𝓝 h) := by
  have hνp : (∀ v, 0 ≤ ν v) ∧ ∑ v, ν v = 1 := ⟨hν.1, hν.2.1⟩
  set B := Real.log (Fintype.card L) with hB
  have hB0 : 0 ≤ B := Real.log_natCast_nonneg _
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- a time average close to `ν`
  have hD : Tendsto (fun j ↦ ∑ v, |K.cesaro μ (φ j) v - ν v|) atTop (𝓝 0) := by
    have hc : Continuous fun x : V → ℝ ↦ ∑ v, |x v - ν v| := by fun_prop
    have := (hc.tendsto ν).comp hlim
    simp only [sub_self, abs_zero, sum_const_zero] at this
    exact this
  obtain ⟨j, hj⟩ := (hD.eventually (gt_mem_nhds (show (0 : ℝ) < ε / (3 * (B + 1)) by
    positivity))).exists
  set T := φ j with hT
  set D := ∑ v, |K.cesaro μ T v - ν v| with hDdef
  have hD0 : 0 ≤ D := sum_nonneg fun v _ ↦ abs_nonneg _
  have hcp : (∀ v, 0 ≤ K.cesaro μ T v) ∧ ∑ v, K.cesaro μ T v = 1 := K.cesaro_isProb hμ T
  set E := (T + 1) * B + Real.log (T + 1) + Real.log 2 with hE
  have hE0 : 0 ≤ E := by
    have : 0 ≤ Real.log (T + 1 : ℝ) := Real.log_nonneg (by linarith [(T.cast_nonneg : (0:ℝ) ≤ T)])
    have := Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)
    positivity
  have hbound : ∀ N : ℕ, 0 < N → |entropy (K.law μ N) / N - entropy (K.law ν N) / N| ≤
      E / N + D * B := by
    intro N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have h1 := K.abs_entropy_law_sub_cesaro_le hμ T N
    have h2 := K.abs_entropy_law_sub_le_of_sum_abs hcp hνp N
    have h3 : |entropy (K.law μ N) - entropy (K.law ν N)| ≤ E + D * (N * B) := by
      calc _ ≤ |entropy (K.law μ N) - entropy (K.law (K.cesaro μ T) N)| +
            |entropy (K.law (K.cesaro μ T) N) - entropy (K.law ν N)| := abs_sub_le _ _ _
        _ ≤ _ := by linarith
    rw [← sub_div, abs_div, abs_of_pos hN', div_le_iff₀ hN']
    calc _ ≤ E + D * (N * B) := h3
      _ = (E / N + D * B) * N := by field_simp
  have hEN : Tendsto (fun N : ℕ ↦ E / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hEN (ε / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hh (ε / 3) (by positivity)
  refine ⟨max (max N₁ N₂) 1, fun N hN ↦ ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN0 : 0 < N := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hN)
  have a1 := hN₁ N hN1
  have a2 : dist (entropy (K.law ν N) / N) h < ε / 3 := hN₂ N hN2
  have a3 := hbound N hN0
  rw [Real.dist_eq, sub_zero] at a1
  rw [Real.dist_eq] at a2 ⊢
  have hDB : D * B ≤ ε / 3 := by
    have : D * B ≤ ε / (3 * (B + 1)) * B := mul_le_mul_of_nonneg_right hj.le hB0
    calc D * B ≤ ε / (3 * (B + 1)) * B := this
      _ ≤ ε / 3 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
  have := abs_sub_le (entropy (K.law μ N) / N) (entropy (K.law ν N) / N) h
  have h4 : |E / N| = E / N := abs_of_nonneg (by positivity)
  rw [h4] at a1
  linarith

/-- **The entropy per letter converges from every initial law**, to its limit from a stationary
law that is a limit point of the averages of the laws of the state. -/
theorem exists_tendsto_entropy_law {μ : V → ℝ} (hμ : (∀ v, 0 ≤ μ v) ∧ ∑ v, μ v = 1) :
    ∃ ν, MarkovChain.IsStationary K.stateMatrix ν ∧ ∃ h : ℝ,
      Tendsto (fun N : ℕ ↦ entropy (K.law ν N) / N) atTop (𝓝 h) ∧
      Tendsto (fun N : ℕ ↦ entropy (K.law μ N) / N) atTop (𝓝 h) := by
  obtain ⟨ν, hν, φ, -, hlim⟩ := K.exists_isStationary_tendsto_cesaro hμ
  obtain ⟨h, -, hh⟩ := (K.isStationaryLaw_law hν).exists_tendsto
  exact ⟨ν, hν, h, hh, K.tendsto_entropy_law_of_cesaro hμ hν hlim hh⟩

/-- When the states have a unique stationary law `ν₀`, the entropy per letter has the same limit
from every initial law as from `ν₀`. -/
theorem exists_tendsto_entropy_law_of_unique {ν₀ : V → ℝ}
    (huniq : ∀ ν', MarkovChain.IsStationary K.stateMatrix ν' → ν' = ν₀) {μ : V → ℝ}
    (hμ : (∀ v, 0 ≤ μ v) ∧ ∑ v, μ v = 1) :
    ∃ h : ℝ, Tendsto (fun N : ℕ ↦ entropy (K.law ν₀ N) / N) atTop (𝓝 h) ∧
      Tendsto (fun N : ℕ ↦ entropy (K.law μ N) / N) atTop (𝓝 h) := by
  obtain ⟨ν', hν', h, h1, h2⟩ := K.exists_tendsto_entropy_law hμ
  rw [huniq ν' hν'] at h1
  exact ⟨h, h1, h2⟩

end Limit

end HMMKernel

namespace FiniteStateSource

variable {S E L : Type*} [Fintype S] [Fintype E] [Fintype L] [DecidableEq S]

/-- A finite-state source with letters on its lines as a hidden Markov kernel: from `s` the letter
`a` is emitted and the state moves to `s'` with the total probability of the lines from `s` to
`s'` labelled `a`. -/
noncomputable def hmmKernel (F : FiniteStateSource S E L) [DecidableEq L] : HMMKernel S L where
  prob s a s' := ∑ e with F.fromState e = s ∧ F.toState e = s' ∧ F.label e = a, F.prob e
  prob_nonneg s a s' := sum_nonneg fun e _ ↦ F.prob_nonneg e
  sum_prob s := by
    rw [← F.sum_prob s]
    simp_rw [sum_filter]
    have h : ∀ e : E, ∑ a : L, ∑ s' : S, (if F.fromState e = s ∧ F.toState e = s' ∧
        F.label e = a then F.prob e else 0) = if F.fromState e = s then F.prob e else 0 := by
      intro e
      by_cases he : F.fromState e = s
      · simp only [he, true_and, ite_true]
        rw [sum_eq_single (F.label e) (fun a _ ha ↦ sum_eq_zero fun s' _ ↦
          ite_eq_right fun h ↦ ha h.2.symm) (by simp)]
        rw [sum_eq_single (F.toState e) (fun s' _ hs ↦ ite_eq_right fun h ↦ hs h.1.symm) (by simp)]
        simp
      · simp [he]
    calc ∑ a : L, ∑ s' : S, ∑ e : E, (if F.fromState e = s ∧ F.toState e = s' ∧
          F.label e = a then F.prob e else 0)
        = ∑ a : L, ∑ e : E, ∑ s' : S, (if F.fromState e = s ∧ F.toState e = s' ∧
          F.label e = a then F.prob e else 0) := sum_congr rfl fun a _ ↦ Finset.sum_comm
      _ = ∑ e : E, ∑ a : L, ∑ s' : S, (if F.fromState e = s ∧ F.toState e = s' ∧
          F.label e = a then F.prob e else 0) := Finset.sum_comm
      _ = _ := sum_congr rfl fun e _ ↦ h e

variable [DecidableEq L] (F : FiniteStateSource S E L)

theorem hmmKernel_emitFrom (s : S) {N : ℕ} (w : Fin N → L) :
    F.hmmKernel.emitFrom s (List.ofFn w) =
      ∑ l : Fin N → E with F.label ∘ l = w, F.pathProbFrom s (List.ofFn l) := by
  induction N generalizing s with
  | zero =>
    have h : ∀ l : Fin 0 → E, F.label ∘ l = w := fun l ↦ funext fun i ↦ i.elim0
    simp [h, HMMKernel.emitFrom, pathProbFrom]
  | succ N ih =>
    have hw : w = Fin.cons (w 0) (Fin.tail w) := (Fin.cons_self_tail w).symm
    rw [hw]
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, HMMKernel.emitFrom]
    have key : ∀ (e : E) (u : Fin N → E), (F.label ∘ (Fin.cons e u : Fin (N + 1) → E) =
        Fin.cons (w 0) (Fin.tail w)) ↔ (F.label e = w 0 ∧ F.label ∘ u = Fin.tail w) := by
      intro e u
      rw [← Fin.cons_self_tail (F.label ∘ (Fin.cons e u : Fin (N + 1) → E)), Fin.cons_inj]
      simp only [Function.comp_apply, Fin.cons_zero, and_congr_right_iff]
      exact fun _ ↦ Iff.rfl
    rw [sum_filter, sum_block_cons]
    simp only [Fin.cons_zero, Fin.cons_succ, key, ite_and, pathProbFrom]
    calc ∑ x, F.hmmKernel.prob s (w 0) x * F.hmmKernel.emitFrom x (List.ofFn fun i ↦ Fin.tail w i)
        = ∑ x, ∑ e, ∑ u : Fin N → E, if F.label e = w 0 then (if F.label ∘ u = Fin.tail w then
            (if F.fromState e = s then (if F.toState e = x then
              F.prob e * F.pathProbFrom (F.toState e) (List.ofFn fun i ↦ u i) else 0) else 0)
              else 0) else 0 := by
          refine sum_congr rfl fun x _ ↦ ?_
          rw [show (List.ofFn fun i ↦ Fin.tail w i) = List.ofFn (Fin.tail w) from rfl, ih x]
          simp only [hmmKernel, sum_filter, sum_mul, mul_sum]
          rw [Finset.sum_comm]
          refine sum_congr rfl fun e _ ↦ sum_congr rfl fun u _ ↦ ?_
          by_cases h1 : F.label e = w 0 <;> by_cases h2 : F.label ∘ u = Fin.tail w <;>
            by_cases h3 : F.fromState e = s <;> by_cases h4 : F.toState e = x <;>
            simp [h1, h2, h3, h4]
      _ = _ := by
          rw [Finset.sum_comm]
          refine sum_congr rfl fun e _ ↦ ?_
          rw [Finset.sum_comm]
          refine sum_congr rfl fun u _ ↦ ?_
          by_cases h1 : F.label e = w 0 <;> by_cases h2 : F.label ∘ u = Fin.tail w <;>
            by_cases h3 : F.fromState e = s <;> simp [h1, h2, h3]
theorem letterLaw_eq_law (μ : S → ℝ) {N : ℕ} (w : Fin N → L) :
    F.letterLaw μ w = F.hmmKernel.law μ N w := by
  simp only [letterLaw, lineLaw, HMMKernel.law, hmmKernel_emitFrom, mul_sum]
  rw [Finset.sum_comm]

theorem hmmKernel_stateMatrix : F.hmmKernel.stateMatrix = F.stateMatrix := by
  funext s s'
  simp only [HMMKernel.stateMatrix, hmmKernel, stateMatrix]
  rw [← sum_fiberwise (univ.filter fun e ↦ F.fromState e = s ∧ F.toState e = s') F.label]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [filter_filter]
  exact sum_congr (by ext e; simp [and_assoc]) fun _ _ ↦ rfl

/-- The entropy of the letters of a finite-state source, divided by their number, is `G_N`. -/
theorem blockEntropy_eq (μ : S → ℝ) (N : ℕ) :
    F.blockEntropy μ N = entropy (fun w : Fin N → L ↦ F.letterLaw μ w) / N := by
  rw [FiniteStateSource.blockEntropy, entropyMap_eq_entropy]
  rfl

/-- `G_N` converges from every law of the initial state. -/
theorem exists_tendsto_blockEntropy_of_isProb {μ : S → ℝ} (hμ : (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1) :
    ∃ H : ℝ, Tendsto (F.blockEntropy μ) atTop (𝓝 H) := by
  obtain ⟨-, -, H, -, hH⟩ := F.hmmKernel.exists_tendsto_entropy_law hμ
  refine ⟨H, hH.congr fun N ↦ ?_⟩
  rw [F.blockEntropy_eq]
  simp only [F.letterLaw_eq_law]

/-- For a stationary law of the states, `N H ≤ H(first N letters)`, `H = lim G_N`. -/
theorem mul_le_entropy_letterLaw {μ : S → ℝ}
    (hμ : MarkovChain.IsStationary F.stateMatrix μ) {H : ℝ}
    (hH : Tendsto (F.blockEntropy μ) atTop (𝓝 H)) (N : ℕ) :
    N * H ≤ entropy (fun w : Fin N → L ↦ F.letterLaw μ w) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.cast_zero, zero_mul]
    have := F.hmmKernel.law_isProb ⟨hμ.1, hμ.2.1⟩ 0
    simp_rw [F.letterLaw_eq_law]
    exact entropy_nonneg this
  have hst : IsStationaryLaw (F.hmmKernel.law μ) :=
    F.hmmKernel.isStationaryLaw_law (by rwa [F.hmmKernel_stateMatrix])
  have hG : ∀ M, F.blockEntropy μ M = lawBlockEntropy (F.hmmKernel.law μ) M := fun M ↦ by
    rw [F.blockEntropy_eq, lawBlockEntropy]
    congr 2
    funext w
    exact F.letterLaw_eq_law μ w
  have hanti : Antitone fun M ↦ lawBlockEntropy (F.hmmKernel.law μ) (M + 1) := fun a b hab ↦
    hst.antitone_lawBlockEntropy (by omega) (by omega)
  have hlim : Tendsto (fun M ↦ lawBlockEntropy (F.hmmKernel.law μ) (M + 1)) atTop (𝓝 H) := by
    have := (hH.comp (tendsto_add_atTop_nat 1))
    simpa [Function.comp_def, hG] using this
  have h1 := hanti.le_of_tendsto hlim (N - 1)
  rw [Nat.sub_add_cancel hN, ← hG, F.blockEntropy_eq] at h1
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [le_div_iff₀ hN'] at h1
  linarith


section Relabel

variable {S' E' : Type*} [Fintype S'] [Fintype E'] [DecidableEq S']

/-- The source `F` with its states renamed by `eS` and its lines by `eE`. -/
noncomputable def relabel (eS : S ≃ S') (eE : E ≃ E') : FiniteStateSource S' E' L where
  fromState e := eS (F.fromState (eE.symm e))
  toState e := eS (F.toState (eE.symm e))
  label e := F.label (eE.symm e)
  prob e := F.prob (eE.symm e)
  prob_nonneg e := F.prob_nonneg _
  sum_prob s := by
    rw [← F.sum_prob (eS.symm s), sum_filter, sum_filter]
    rw [← eE.symm.sum_comp fun e ↦ if F.fromState e = eS.symm s then F.prob e else 0]
    refine sum_congr rfl fun e _ ↦ ?_
    simp only [← Equiv.eq_symm_apply]

omit [Fintype S] [Fintype S'] [Fintype L] [DecidableEq L] in
theorem pathProbFrom_relabel (eS : S ≃ S') (eE : E ≃ E') (s : S) (l : List E') :
    (F.relabel eS eE).pathProbFrom (eS s) l = F.pathProbFrom s (l.map eE.symm) := by
  induction l generalizing s with
  | nil => rfl
  | cons e l ih =>
    simp only [pathProbFrom, List.map_cons]
    simp only [relabel, EmbeddingLike.apply_eq_iff_eq]
    rw [← ih]
    rfl

omit [Fintype L] in
/-- Renaming the states and the lines does not change the law of the letters. -/
theorem letterLaw_relabel (eS : S ≃ S') (eE : E ≃ E') (μ : S → ℝ) {N : ℕ} (w : Fin N → L) :
    (F.relabel eS eE).letterLaw (fun s' ↦ μ (eS.symm s')) w = F.letterLaw μ w := by
  simp only [letterLaw, lineLaw]
  rw [sum_filter, sum_filter]
  rw [← (Equiv.arrowCongr (Equiv.refl (Fin N)) eE).sum_comp]
  refine sum_congr rfl fun l _ ↦ ?_
  have hlab : (F.relabel eS eE).label ∘ (Equiv.arrowCongr (Equiv.refl (Fin N)) eE) l =
      F.label ∘ l := by
    funext i
    simp [relabel, Equiv.arrowCongr_apply]
  rw [hlab]
  split_ifs
  · rw [← eS.sum_comp]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [eS.symm_apply_apply, pathProbFrom_relabel]
    congr 2
    simp [List.map_ofFn, Function.comp_def, Equiv.arrowCongr_apply]
  · rfl

end Relabel

end FiniteStateSource

end InformationTheory
