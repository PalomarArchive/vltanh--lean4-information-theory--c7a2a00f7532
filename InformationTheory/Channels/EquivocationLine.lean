module

public import InformationTheory.Channels.IndependentLetters
public import InformationTheory.Channels.LargeNumbers
public import InformationTheory.Channels.Memoryless
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-! # Sources that attain the least equivocation

A source of entropy `H` per letter feeds a channel of capacity `C`, one letter per symbol. Its
equivocation `E = H_y(x)` per letter is at least `max 0 (H - C)`: it is not negative, and the rate
of transmission `H - E` is at most `C`. This file finds the finite-state sources that attain
`E = max 0 (H - C)` when the channel is memoryless, with any law of their initial state.

* `E = 0`. If any two inputs can be received as the same output, `E = 0` only when `H = 0`. When the
  states of the source at the ends of the successive blocks of `n` letters are known, the blocks are
  independent; if they have no equivocation, there is one block at most from a state to a state, and
  the entropy of `n` letters is at most `2 log |S|`. If two inputs are never received as the same
  output, the sources that use them alone attain every `H` from `0` to `log 2`.
* `E = H - C`. If the rows of the channel are linearly independent, one input law `P` attains the
  capacity, and `E = H - C` only when `H = H(P)`: the outputs must be independent, and so must the
  inputs, with the law `P`.

So a channel with both properties has two such pairs `(H, E)`: `(0, 0)` and `(H(P), H(P) - C)`.

## Main definitions

* `FiniteStateChannel.equivocationPoints ch ρ`: the pairs `(H, E)` of the finite-state sources.

## Main results

* `MemorylessChannel.entropy_eq_zero_of_equivocation_eq_zero`,
  `MemorylessChannel.entropy_eq_of_rate_eq_capacity`
* `MemorylessChannel.equivocationPoints_inter_line`: the two pairs.
* `MemorylessChannel.lt_entropy_of_isGreatest`: `C < H(P)`, so that the two pairs differ.
* `MemorylessChannel.finite_equivocationPoints_inter_line_iff`: when the rows are linearly
  independent, there are finitely many pairs if and only if any two inputs can be received as the
  same output.
-/

@[expose] public section

open Filter Topology Finset

namespace InformationTheory

section CondEntropy

variable {α β σ γ α' β' : Type*} [Fintype α] [Fintype β] [Fintype σ] [Fintype γ] [Fintype α']
  [Fintype β']

private theorem condEntropy_comp_equiv (e₁ : α' ≃ α) (e₂ : β' ≃ β) (p : α × β → ℝ) :
    condEntropy (fun w : α' × β' ↦ p (e₁ w.1, e₂ w.2)) = condEntropy p := by
  have h : ∀ a, marginalFst (fun w : α' × β' ↦ p (e₁ w.1, e₂ w.2)) a = marginalFst p (e₁ a) :=
    fun a ↦ e₂.sum_comp fun b ↦ p (e₁ a, b)
  simp only [condEntropy, h]
  rw [← (e₁.prodCongr e₂).sum_comp]
  rfl

/-- If the conditional entropy of `b` given `a` is zero, no two values of `b` have a positive
probability together with the same value of `a`. -/
private theorem eq_of_condEntropy_eq_zero {p : α × β → ℝ} (hp : ∀ w, 0 ≤ p w)
    (h : condEntropy p = 0) {a : α} {b b' : β} (hb : p (a, b) ≠ 0) (hb' : p (a, b') ≠ 0) :
    b = b' := by
  classical
  have hm : ∀ w, p w ≤ marginalFst p w.1 := fun w ↦
    single_le_sum (f := fun b ↦ p (w.1, b)) (fun b _ ↦ hp _) (mem_univ w.2)
  have hterm : ∀ w, 0 ≤ -(p w * Real.log (p w / marginalFst p w.1)) := fun w ↦ by
    have := mul_nonpos_of_nonneg_of_nonpos (hp w) (Real.log_nonpos
      (div_nonneg (hp w) ((hp w).trans (hm w)))
      (div_le_one_of_le₀ (hm w) ((hp w).trans (hm w))))
    linarith
  rw [condEntropy, ← sum_neg_distrib] at h
  have h1 := (sum_eq_zero_iff_of_nonneg fun w _ ↦ hterm w).1 h (a, b) (mem_univ _)
  have hpos : 0 < p (a, b) := (hp _).lt_of_ne' hb
  have hMpos : 0 < marginalFst p a := hpos.trans_le (hm (a, b))
  have h2 : p (a, b) = marginalFst p a := by
    have h3 : Real.log (p (a, b) / marginalFst p a) = 0 := by
      rcases mul_eq_zero.1 (neg_eq_zero.1 h1) with h3 | h3
      · exact absurd h3 hb
      · exact h3
    exact (div_eq_one_iff_eq hMpos.ne').1
      (Real.eq_one_of_pos_of_log_eq_zero (div_pos hpos hMpos) h3)
  by_contra hne
  have h4 : p (a, b) + p (a, b') ≤ marginalFst p a := by
    rw [← sum_pair (f := fun b ↦ p (a, b)) hne]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ ↦ hp _
  have h5 : 0 < p (a, b') := (hp _).lt_of_ne' hb'
  linarith

/-- If each value of `a` determines the value of `b`, the conditional entropy of `b` given `a` is
zero. -/
private theorem condEntropy_eq_zero_of_forall {p : α × β → ℝ}
    (h : ∀ a b b', p (a, b) ≠ 0 → p (a, b') ≠ 0 → b = b') : condEntropy p = 0 := by
  rw [condEntropy, neg_eq_zero]
  refine sum_eq_zero fun w _ ↦ ?_
  by_cases h0 : p w = 0
  · rw [h0, zero_mul]
  have hm : marginalFst p w.1 = p w :=
    sum_eq_single w.2 (fun b _ hb ↦ by_contra fun hne ↦ hb (h w.1 b w.2 hne h0)) (by simp)
  rw [hm, div_self h0, Real.log_one, mul_zero]

/-- A chance variable `a` is observed through `(b, s)`, and then `(c, a')` is drawn with a law
`k s` that depends on `s` alone. The conditional entropy of `(a, a')` given `(b, c)` is at least
that of `a` given `(b, s)` plus that of `a'` given `(s, c)`: it does not increase when `s` is also
known, and it is then the sum of the two. -/
private theorem condEntropy_add_le {p : (β × σ) × α → ℝ} (hp : ∀ w, 0 ≤ p w)
    {k : σ → γ × α' → ℝ} (hk : ∀ s w, 0 ≤ k s w) (hk1 : ∀ s, ∑ w, k s w = 1) :
    condEntropy p + condEntropy (fun w : (σ × γ) × α' ↦
        (∑ b, ∑ a, p ((b, w.1.1), a)) * k w.1.1 (w.1.2, w.2)) ≤
      condEntropy (fun w : (β × γ) × (α × α') ↦
        ∑ s, p ((w.1.1, s), w.2.1) * k s (w.1.2, w.2.2)) := by
  refine le_trans (le_of_eq ?_) (condEntropy_le_condEntropy_sum
    (q := fun (s : σ) (bc : β × γ) (aa : α × α') ↦ p ((bc.1, s), aa.1) * k s (bc.2, aa.2))
    fun s bc aa ↦ mul_nonneg (hp _) (hk _ _))
  set P : β → σ → ℝ := fun b s ↦ ∑ a, p ((b, s), a) with hP
  set K : σ → γ → ℝ := fun s c ↦ ∑ a', k s (c, a') with hK
  have hpP : ∀ b s a, p ((b, s), a) ≤ P b s := fun b s a ↦
    single_le_sum (f := fun a ↦ p ((b, s), a)) (fun a _ ↦ hp _) (mem_univ a)
  have hkK : ∀ s c a', k s (c, a') ≤ K s c := fun s c a' ↦
    single_le_sum (f := fun a' ↦ k s (c, a')) (fun a' _ ↦ hk _ _) (mem_univ a')
  have hPK : ∀ s b c, ∑ aa : α × α', p ((b, s), aa.1) * k s (c, aa.2) = P b s * K s c :=
    fun s b c ↦ by simp only [Fintype.sum_prod_type, hP, hK, sum_mul_sum]
  have hsplit : ∀ s b c a a', p ((b, s), a) * k s (c, a') *
      Real.log (p ((b, s), a) * k s (c, a') / (P b s * K s c)) =
      p ((b, s), a) * Real.log (p ((b, s), a) / P b s) * k s (c, a') +
        p ((b, s), a) * (k s (c, a') * Real.log (k s (c, a') / K s c)) := by
    intro s b c a a'
    rcases (hp ((b, s), a)).eq_or_lt with h | h
    · simp [← h]
    rcases (hk s (c, a')).eq_or_lt with h' | h'
    · simp [← h']
    have h1 : 0 < P b s := h.trans_le (hpP b s a)
    have h2 : 0 < K s c := h'.trans_le (hkK s c a')
    rw [mul_div_mul_comm, Real.log_mul (div_pos h h1).ne' (div_pos h' h2).ne']
    ring
  have hL : condEntropy (fun w : (σ × (β × γ)) × (α × α') ↦
      p ((w.1.2.1, w.1.1), w.2.1) * k w.1.1 (w.1.2.2, w.2.2)) =
      -(∑ s, ∑ b, ∑ a, p ((b, s), a) * Real.log (p ((b, s), a) / P b s) +
        ∑ s, (∑ b, P b s) * ∑ c, ∑ a', k s (c, a') * Real.log (k s (c, a') / K s c)) := by
    rw [condEntropy, neg_inj]
    simp only [marginalFst, hPK, Fintype.sum_prod_type, hsplit]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun b _ ↦ ?_
    simp only [sum_add_distrib, ← mul_sum, ← sum_mul]
    have h1 : ∑ c, ∑ a', k s (c, a') = 1 := by rw [← hk1 s, Fintype.sum_prod_type]
    rw [h1, mul_one]
  have h1 : condEntropy p =
      -∑ s, ∑ b, ∑ a, p ((b, s), a) * Real.log (p ((b, s), a) / P b s) := by
    rw [condEntropy, Fintype.sum_prod_type, Fintype.sum_prod_type_right]
    rfl
  have h2 : condEntropy (fun w : (σ × γ) × α' ↦
      (∑ b, ∑ a, p ((b, w.1.1), a)) * k w.1.1 (w.1.2, w.2)) =
      -∑ s, (∑ b, P b s) * ∑ c, ∑ a', k s (c, a') * Real.log (k s (c, a') / K s c) := by
    rw [condEntropy, Fintype.sum_prod_type, Fintype.sum_prod_type, neg_inj]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun a' _ ↦ ?_
    simp only [marginalFst, ← mul_sum]
    change (∑ b, P b s) * k s (c, a') * Real.log ((∑ b, P b s) * k s (c, a') /
      ((∑ b, P b s) * K s c)) = _
    by_cases h : ∑ b, P b s = 0
    · simp [h]
    · rw [mul_div_mul_left _ _ h, mul_assoc]
  rw [hL, h1, h2]
  ring

end CondEntropy

namespace MemorylessChannel

variable {S X Y : Type*} [Fintype S] [Fintype X] [Fintype Y] [DecidableEq S]
  (ch : MemorylessChannel X Y) (K : HMMKernel S X)

omit [Fintype X] in
private theorem blockProb_nonneg {N : ℕ} (x : Fin N → X) (y : Fin N → Y) : 0 ≤ ch.blockProb x y :=
  prod_nonneg fun _ _ ↦ ch.prob_nonneg _ _

omit [Fintype X] in
private theorem sum_blockProb {N : ℕ} (x : Fin N → X) : ∑ y, ch.blockProb x y = 1 :=
  sum_prod_law (p := fun k ↦ ch.prob (x k)) fun k ↦ ch.sum_prob (x k)

omit [Fintype X] in
private theorem blockProb_append {N n : ℕ} (x : Fin N → X) (x' : Fin n → X) (y : Fin N → Y)
    (y' : Fin n → Y) :
    ch.blockProb (Fin.append x x') (Fin.append y y') = ch.blockProb x y * ch.blockProb x' y' := by
  simp [blockProb, Fin.prod_univ_add]

/-- The probability that the source, in the state `s`, produces the letters `x` and is then in the
state `t`, and that `x` is received as `y`; as a law of `((y, t), x)`. -/
private noncomputable def blockGiven (N : ℕ) (s : S) (w : ((Fin N → Y) × S) × (Fin N → X)) : ℝ :=
  K.emitTo s (List.ofFn w.2) w.1.2 * ch.blockProb w.2 w.1.1

private theorem blockGiven_nonneg (N : ℕ) (s : S) (w) : 0 ≤ ch.blockGiven K N s w :=
  mul_nonneg (K.emitTo_nonneg _ _ _) (ch.blockProb_nonneg _ _)

private theorem sum_blockGiven_fst (N : ℕ) (s t : S) :
    ∑ y, ∑ x, ch.blockGiven K N s ((y, t), x) = (K.stateMatrix ^ N) s t := by
  rw [sum_comm]
  simp only [blockGiven, ← mul_sum, sum_blockProb, mul_one, K.sum_emitTo]

private theorem sum_blockGiven (N : ℕ) (s : S) : ∑ w, ch.blockGiven K N s w = 1 := by
  simp only [Fintype.sum_prod_type]
  rw [sum_comm]
  simp only [sum_blockGiven_fst]
  have h := (Matrix.mem_rowStochastic.1 (pow_mem K.stateMatrix_mem_rowStochastic N)).2
  simpa [Matrix.mulVec, dotProduct] using congrFun h s

/-- The law of `((y, t), x)`: the first `N` letters `x`, the letters `y` received for them, and the
state `t` of the source after them. -/
private noncomputable def observedLaw (μ : S → ℝ) (N : ℕ) (w : ((Fin N → Y) × S) × (Fin N → X)) :
    ℝ :=
  ∑ s, μ s * ch.blockGiven K N s w

/-- The conditional entropy of a block of `N` letters when the states of the source at its two ends
and the letters received are known. -/
private noncomputable def endsEntropy (μ : S → ℝ) (N : ℕ) : ℝ :=
  condEntropy fun w : (S × ((Fin N → Y) × S)) × (Fin N → X) ↦
    μ w.1.1 * ch.blockGiven K N w.1.1 (w.1.2, w.2)

private theorem observedLaw_nonneg {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s) (N : ℕ) (w) :
    0 ≤ ch.observedLaw K μ N w :=
  sum_nonneg fun s _ ↦ mul_nonneg (hμ s) (ch.blockGiven_nonneg K N s w)

private theorem observedLaw_append (μ : S → ℝ) (N n : ℕ) (y : Fin N → Y) (y' : Fin n → Y) (t : S)
    (x : Fin N → X) (x' : Fin n → X) :
    ch.observedLaw K μ (N + n) ((Fin.append y y', t), Fin.append x x') =
      ∑ s, ch.observedLaw K μ N ((y, s), x) * ch.blockGiven K n s ((y', t), x') := by
  simp only [observedLaw, blockGiven, List.ofFn_fin_append, K.emitTo_append, blockProb_append,
    sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

private theorem sum_observedLaw {μ : S → ℝ} (hμ : MarkovChain.IsStationary K.stateMatrix μ)
    (N : ℕ) (t : S) : ∑ y, ∑ x, ch.observedLaw K μ N ((y, t), x) = μ t := by
  have h : ∀ n : ℕ, Matrix.vecMul μ (K.stateMatrix ^ n) = μ := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hμ.2.2]
  calc ∑ y, ∑ x, ch.observedLaw K μ N ((y, t), x)
      = ∑ s, μ s * ∑ y, ∑ x, ch.blockGiven K N s ((y, t), x) := by
        simp only [observedLaw, mul_sum]
        rw [sum_congr rfl fun y _ ↦ sum_comm, sum_comm]
    _ = μ t := by
        simp only [sum_blockGiven_fst]
        exact congrFun (h N) t

/-- `n` more letters add at least the entropy that they have when the states at their two ends are
known. -/
private theorem condEntropy_observedLaw_add {μ : S → ℝ}
    (hμ : MarkovChain.IsStationary K.stateMatrix μ) (N n : ℕ) :
    condEntropy (ch.observedLaw K μ N) + ch.endsEntropy K μ n ≤
      condEntropy (ch.observedLaw K μ (N + n)) := by
  have h := condEntropy_add_le (ch.observedLaw_nonneg K hμ.1 N) (ch.blockGiven_nonneg K n)
    (ch.sum_blockGiven K n)
  simp only [sum_observedLaw ch K hμ] at h
  refine h.trans (le_of_eq ?_)
  rw [← condEntropy_comp_equiv ((Equiv.prodAssoc (Fin N → Y) (Fin n → Y) S).symm.trans
    ((Fin.appendEquiv N n).prodCongr (Equiv.refl S))) (Fin.appendEquiv N n)]
  congr 1
  funext w
  exact (ch.observedLaw_append K μ N n w.1.1 w.1.2.1 w.1.2.2 w.2.1 w.2.2).symm

private theorem mul_endsEntropy_le {μ : S → ℝ} (hμ : MarkovChain.IsStationary K.stateMatrix μ)
    (n b : ℕ) : b * ch.endsEntropy K μ n ≤ condEntropy (ch.observedLaw K μ (n * b)) := by
  induction b with
  | zero => simpa using condEntropy_nonneg (ch.observedLaw_nonneg K hμ.1 _)
  | succ b ih =>
    have h := ch.condEntropy_observedLaw_add K hμ (n * b) n
    push_cast
    rw [Nat.mul_succ]
    linarith

/-- The conditional entropy of the letters given the letters received is at least `b` times that of
a block of `n` of them when the states at its two ends are also known. -/
private theorem mul_endsEntropy_le_condEntropy {μ : S → ℝ}
    (hμ : MarkovChain.IsStationary K.stateMatrix μ) (n b : ℕ) :
    b * ch.endsEntropy K μ n ≤
      condEntropy (swapDist ((ch.blockChannel (n * b)).jointOf (K.law μ (n * b)))) := by
  refine (ch.mul_endsEntropy_le K hμ n b).trans ?_
  rw [← condEntropy_comp_equiv (Equiv.prodComm S (Fin (n * b) → Y)) (Equiv.refl _)]
  refine (condEntropy_le_condEntropy_sum (q := fun (t : S) (y : Fin (n * b) → Y)
    (x : Fin (n * b) → X) ↦ ch.observedLaw K μ (n * b) ((y, t), x))
    fun t y x ↦ ch.observedLaw_nonneg K hμ.1 _ _).trans (le_of_eq ?_)
  congr 1
  funext w
  simp only [observedLaw, blockGiven, swapDist, jointOf, blockChannel, HMMKernel.law, Prod.fst_swap,
    Prod.snd_swap, K.emitFrom_eq_sum_emitTo, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-- If the entropy of a block vanishes when the states at its two ends and the letters received are
known, the states at the two ends determine the block. -/
private theorem entropy_law_le_of_endsEntropy_eq_zero
    (hconf : ∀ i i', ∃ j, 0 < ch.prob i j ∧ 0 < ch.prob i' j) {μ : S → ℝ}
    (hμ : (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1) {n : ℕ} (h : ch.endsEntropy K μ n = 0) :
    entropy (K.law μ n) ≤ 2 * Real.log (Fintype.card S) := by
  set L : (S × S) × (Fin n → X) → ℝ := fun w ↦ μ w.1.1 * K.emitTo w.1.1 (List.ofFn w.2) w.1.2
    with hL
  have hL0 : ∀ w, 0 ≤ L w := fun w ↦ mul_nonneg (hμ.1 _) (K.emitTo_nonneg _ _ _)
  have hc : condEntropy L = 0 := by
    refine condEntropy_eq_zero_of_forall fun a x x' hx hx' ↦ ?_
    choose f hf hf' using hconf
    have hy : ch.blockProb x (fun k ↦ f (x k) (x' k)) ≠ 0 :=
      (prod_pos fun k _ ↦ hf (x k) (x' k)).ne'
    have hy' : ch.blockProb x' (fun k ↦ f (x k) (x' k)) ≠ 0 :=
      (prod_pos fun k _ ↦ hf' (x k) (x' k)).ne'
    refine eq_of_condEntropy_eq_zero (fun w ↦ mul_nonneg (hμ.1 _) (ch.blockGiven_nonneg K n _ _)) h
      (a := (a.1, ((fun k ↦ f (x k) (x' k)), a.2))) ?_ ?_
    · rw [blockGiven, ← mul_assoc]
      exact mul_ne_zero hx hy
    · rw [blockGiven, ← mul_assoc]
      exact mul_ne_zero hx' hy'
  have hsnd : marginalSnd L = K.law μ n := by
    funext x
    simp only [marginalSnd, hL, HMMKernel.law, Fintype.sum_prod_type, ← mul_sum,
      K.emitFrom_eq_sum_emitTo]
  have hsum : ∑ w, L w = 1 := by
    rw [Fintype.sum_prod_type_right]
    change ∑ x, marginalSnd L x = 1
    rw [hsnd, K.sum_law, hμ.2]
  have h1 := entropy_marginalSnd_le hL0
  have h2 := condEntropy_eq_entropy_sub hL0
  have h3 := (entropy_le_log_card (marginalFst_isProb ⟨hL0, hsum⟩)).1
  rw [Fintype.card_prod, Nat.cast_mul, ← pow_two, Real.log_pow] at h3
  rw [hsnd] at h1
  push_cast at h3
  linarith

/-- For a source that starts with a stationary law of its states, over a channel any two inputs of
which can be received as the same output: if the equivocation per letter is zero, so is the entropy
per letter. -/
private theorem eq_zero_of_tendsto_condEntropy
    (hconf : ∀ i i', ∃ j, 0 < ch.prob i j ∧ 0 < ch.prob i' j) {μ : S → ℝ}
    (hμ : MarkovChain.IsStationary K.stateMatrix μ) {H : ℝ}
    (hH : Tendsto (fun N : ℕ ↦ entropy (K.law μ N) / N) atTop (𝓝 H))
    (hE : Tendsto (fun N : ℕ ↦ condEntropy (swapDist ((ch.blockChannel N).jointOf (K.law μ N))) / N)
      atTop (𝓝 0)) : H = 0 := by
  have hends : ∀ n : ℕ, 0 < n → ch.endsEntropy K μ n = 0 := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine le_antisymm ?_
      (condEntropy_nonneg fun w ↦ mul_nonneg (hμ.1 _) (ch.blockGiven_nonneg K n _ _))
    have hmul : Tendsto (fun b : ℕ ↦ n * b) atTop atTop :=
      tendsto_atTop_mono (fun b ↦ Nat.le_mul_of_pos_left b hn) tendsto_id
    have h1 : ch.endsEntropy K μ n / n ≤ 0 := by
      refine ge_of_tendsto (hE.comp hmul) ((eventually_gt_atTop 0).mono fun b hb ↦ ?_)
      have hb' : (0 : ℝ) < b := by exact_mod_cast hb
      simp only [Function.comp_apply]
      push_cast
      rw [div_le_div_iff₀ hn' (by positivity)]
      nlinarith [ch.mul_endsEntropy_le_condEntropy K hμ n b]
    rw [div_le_iff₀ hn', zero_mul] at h1
    exact h1
  refine le_antisymm ?_ (ge_of_tendsto' hH fun N ↦
    div_nonneg (entropy_nonneg (K.law_isProb ⟨hμ.1, hμ.2.1⟩ N)) N.cast_nonneg)
  have hlim : Tendsto (fun N : ℕ ↦ 2 * Real.log (Fintype.card S) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine le_of_tendsto_of_tendsto hH hlim ((eventually_gt_atTop 0).mono fun N hN ↦ ?_)
  exact div_le_div_of_nonneg_right
    (ch.entropy_law_le_of_endsEntropy_eq_zero K hconf ⟨hμ.1, hμ.2.1⟩ (hends N hN)) N.cast_nonneg

/-! ### The rate equal to the capacity -/

omit [Fintype X] [DecidableEq S] [Fintype S] in
private theorem jointOf_nonneg' {P : X → ℝ} (hP : ∀ i, 0 ≤ P i) (w : X × Y) : 0 ≤ ch.jointOf P w :=
  mul_nonneg (hP _) (ch.prob_nonneg _ _)

omit [Fintype X] [DecidableEq S] [Fintype S] in
private theorem marginalFst_jointOf' (P : X → ℝ) : marginalFst (ch.jointOf P) = P := by
  funext i
  simp [marginalFst, jointOf, ← mul_sum, ch.sum_prob]

omit [DecidableEq S] [Fintype S] in
/-- The equivocation is the entropy of the input less the rate. -/
private theorem condEntropy_swapDist_jointOf (P : X → ℝ) :
    condEntropy (swapDist (ch.jointOf P)) = entropy P - ch.mutualInfoOf P := by
  rw [mutualInfoOf, mutualInfo, marginalFst_jointOf']
  ring

/-- Two input laws with the same output law are equal when the rows of the channel are linearly
independent. -/
theorem eq_of_outputLaw_eq (hind : LinearIndependent ℝ ch.prob) {P P' : X → ℝ}
    (h : ch.outputLaw P = ch.outputLaw P') : P = P' :=
  funext <| Fintype.linearIndependent_iffₛ.1 hind P P' <| by
    funext j
    simpa [outputLaw] using congrFun h j

/-- Two laws of the input block with the same law of the output block are equal when the rows of
the channel are linearly independent. -/
theorem eq_of_outputLaw_blockChannel_eq (hind : LinearIndependent ℝ ch.prob) {N : ℕ}
    {p p' : (Fin N → X) → ℝ}
    (h : (ch.blockChannel N).outputLaw p = (ch.blockChannel N).outputLaw p') : p = p' := by
  induction N with
  | zero =>
    funext x
    have h0 := congrFun h fun k ↦ k.elim0
    simpa [outputLaw, blockChannel, blockProb, Subsingleton.elim x default] using h0
  | succ N ih =>
    have hcons : ∀ (r : (Fin (N + 1) → X) → ℝ) (j : Y) (y : Fin N → Y),
        (ch.blockChannel (N + 1)).outputLaw r (Fin.cons j y) =
          ch.outputLaw (fun i ↦ (ch.blockChannel N).outputLaw (fun x ↦ r (Fin.cons i x)) y) j := by
      intro r j y
      simp only [outputLaw, blockChannel, sum_block_cons, blockProb, Fin.prod_univ_succ,
        Fin.cons_zero, Fin.cons_succ, sum_mul]
      exact sum_congr rfl fun i _ ↦ sum_congr rfl fun x _ ↦ by ring
    funext x
    have h1 : ∀ i, (fun x ↦ p (Fin.cons i x)) = fun x ↦ p' (Fin.cons i x) := fun i ↦ ih <| by
      funext y
      refine congrFun (ch.eq_of_outputLaw_eq hind (P := fun i ↦ (ch.blockChannel N).outputLaw
        (fun x ↦ p (Fin.cons i x)) y) (P' := fun i ↦ (ch.blockChannel N).outputLaw
        (fun x ↦ p' (Fin.cons i x)) y) ?_) i
      funext j
      rw [← hcons, ← hcons, h]
    rw [← Fin.cons_self_tail x]
    exact congrFun (h1 (x 0)) (Fin.tail x)

/-- The law of the outputs when the input block has independent letters of law `P`. -/
theorem outputLaw_blockChannel_prod (P : X → ℝ) (N : ℕ) (y : Fin N → Y) :
    (ch.blockChannel N).outputLaw (fun x ↦ ∏ k, P (x k)) y = ∏ k, ch.outputLaw P (y k) := by
  simp only [outputLaw, blockChannel, blockProb, ← prod_mul_distrib]
  exact sum_prod_apply fun k i ↦ P i * ch.prob i (y k)

private theorem outputLaw_isProb' {P : X → ℝ} (hP : (∀ i, 0 ≤ P i) ∧ ∑ i, P i = 1) :
    (∀ j, 0 ≤ ch.outputLaw P j) ∧ ∑ j, ch.outputLaw P j = 1 :=
  marginalSnd_isProb (ch.jointOf_isProb hP)

/-- When the inputs have a stationary family of laws, so have the outputs. -/
theorem isStationaryLaw_outputLaw {p : (N : ℕ) → (Fin N → X) → ℝ} (hp : IsStationaryLaw p) :
    IsStationaryLaw fun N ↦ (ch.blockChannel N).outputLaw (p N) where
  nonneg N y := sum_nonneg fun x _ ↦ mul_nonneg (hp.nonneg N x) (ch.blockProb_nonneg _ _)
  zero y := by simp [outputLaw, hp.zero, blockChannel, blockProb]
  sum_snoc N y := by
    simp only [outputLaw, blockChannel, sum_block_snoc, blockProb, Fin.prod_univ_castSucc,
      Fin.snoc_castSucc, Fin.snoc_last]
    rw [sum_comm]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [sum_comm, ← hp.sum_snoc N x, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← mul_sum, ← mul_sum, ch.sum_prob, mul_one]
  sum_cons N y := by
    simp only [outputLaw, blockChannel, sum_block_cons, blockProb, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ]
    rw [sum_comm, sum_congr rfl fun i _ ↦ sum_comm, sum_comm]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← hp.sum_cons N x, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← mul_sum, ← sum_mul, ch.sum_prob, one_mul]

/-- For an input law `P'`, the capacity exceeds the rate by at least the divergence of the output
law of `P'` from that of a law `P` that attains the capacity. -/
private theorem mutualInfoOf_add_le {P : X → ℝ} (hP : (∀ i, 0 ≤ P i) ∧ ∑ i, P i = 1) {C : ℝ}
    (hC : IsGreatest ch.inputRates C) (hPC : ch.mutualInfoOf P = C) {P' : X → ℝ}
    (hP' : (∀ i, 0 ≤ P' i) ∧ ∑ i, P' i = 1) :
    ch.mutualInfoOf P' + (-∑ j, ch.outputLaw P' j * Real.log (ch.outputLaw P j) -
        entropy (ch.outputLaw P')) ≤ C ∧
      ∀ j, ch.outputLaw P j = 0 → ch.outputLaw P' j = 0 := by
  have hk := (ch.isGreatest_iff_kkt hP).1 ⟨hC, hPC⟩
  have hq : ∀ s j, 0 < ch.prob s j → 0 < ch.outputLaw P j := fun s j hj ↦ by
    by_cases hs : P s = 0
    · exact ((hk s).2 hs).1 j hj
    · exact sum_pos' (fun i _ ↦ mul_nonneg (hP.1 i) (ch.prob_nonneg i j))
        ⟨s, mem_univ s, mul_pos ((hP.1 s).lt_of_ne' hs) hj⟩
  have hle : ∀ s, ∑ j, ch.prob s j * Real.log (ch.prob s j / ch.outputLaw P j) ≤ C := fun s ↦ by
    by_cases hs : P s = 0
    · exact ((hk s).2 hs).2
    · exact ((hk s).1 ((hP.1 s).lt_of_ne' hs)).le
  constructor
  · have h1 : ∑ s, P' s * ∑ j, ch.prob s j * Real.log (ch.prob s j / ch.outputLaw P j) ≤ C := by
      calc _ ≤ ∑ s, P' s * C := sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hle s) (hP'.1 s)
        _ = C := by rw [← sum_mul, hP'.2, one_mul]
    have h2 : ∑ s, P' s * ∑ j, ch.prob s j * Real.log (ch.prob s j / ch.outputLaw P j) =
        ∑ s, ∑ j, P' s * ch.prob s j * Real.log (ch.prob s j) -
          ∑ s, ∑ j, P' s * ch.prob s j * Real.log (ch.outputLaw P j) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun s _ ↦ ?_
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      rcases (ch.prob_nonneg s j).eq_or_lt with hj | hj
      · simp [← hj]
      · rw [Real.log_div hj.ne' (hq s j hj).ne']
        ring
    have hout : ∀ f : Y → ℝ, ∑ s, ∑ j, P' s * ch.prob s j * f j =
        ∑ j, ch.outputLaw P' j * f j := fun f ↦ by
      rw [sum_comm]
      simp [outputLaw, sum_mul]
    rw [ch.mutualInfoOf_eq hP', hout fun j ↦ Real.log (ch.outputLaw P' j)]
    rw [h2, hout fun j ↦ Real.log (ch.outputLaw P j)] at h1
    have h3 : entropy (ch.outputLaw P') =
        -∑ j, ch.outputLaw P' j * Real.log (ch.outputLaw P' j) := by
      simp [entropy, Real.negMulLog]
    rw [h3]
    linarith
  · intro j hj
    refine sum_eq_zero fun s _ ↦ ?_
    by_contra hne
    exact (hq s j ((ch.prob_nonneg s j).lt_of_ne' (mul_ne_zero_iff.1 hne).2)).ne' hj

/-- When the rows of the channel are linearly independent, one law of the input alone attains the
capacity. -/
theorem eq_of_mutualInfoOf_eq (hind : LinearIndependent ℝ ch.prob) {C : ℝ}
    (hC : IsGreatest ch.inputRates C) {P P' : X → ℝ} (hP : (∀ i, 0 ≤ P i) ∧ ∑ i, P i = 1)
    (hPC : ch.mutualInfoOf P = C) (hP' : (∀ i, 0 ≤ P' i) ∧ ∑ i, P' i = 1)
    (hPC' : ch.mutualInfoOf P' = C) : P' = P := by
  obtain ⟨h1, h2⟩ := ch.mutualInfoOf_add_le hP hC hPC hP'
  have h3 := entropy_le_neg_sum_mul_log (ch.outputLaw_isProb' hP') (ch.outputLaw_isProb' hP) h2
  exact ch.eq_of_outputLaw_eq hind (funext (h3.2.1 (by linarith [h3.1])))

omit [DecidableEq S] in
/-- For a source that starts with a stationary law of its states, over a channel whose rows are
linearly independent: if the rate of transmission is the capacity, the letters are independent, with
the law that attains the capacity. -/
private theorem law_eq_prod_of_tendsto (hind : LinearIndependent ℝ ch.prob) {C : ℝ}
    (hC : IsGreatest ch.inputRates C) {P : X → ℝ} (hP : (∀ i, 0 ≤ P i) ∧ ∑ i, P i = 1)
    (hPC : ch.mutualInfoOf P = C) {μ : S → ℝ} (hμ : MarkovChain.IsStationary K.stateMatrix μ)
    (hR : Tendsto (fun N : ℕ ↦ (ch.blockChannel N).mutualInfoOf (K.law μ N) / N) atTop (𝓝 C))
    {N : ℕ} (hN : 0 < N) : K.law μ N = fun x ↦ ∏ k, P (x k) := by
  have hpN := fun N ↦ K.law_isProb ⟨hμ.1, hμ.2.1⟩ N
  set q : (N : ℕ) → (Fin N → Y) → ℝ := fun N ↦ (ch.blockChannel N).outputLaw (K.law μ N) with hq
  have hqs : IsStationaryLaw q := ch.isStationaryLaw_outputLaw (K.isStationaryLaw_law hμ)
  set qP : (N : ℕ) → (Fin N → Y) → ℝ := fun N y ↦ ∏ k, ch.outputLaw P (y k) with hqP
  have hblock := fun N ↦ ch.isGreatest_blockChannel hP hC hPC N
  have hPN : ∀ N, (∀ x : Fin N → X, 0 ≤ ∏ k, P (x k)) ∧ ∑ x : Fin N → X, ∏ k, P (x k) = 1 :=
    fun N ↦ ⟨fun x ↦ prod_nonneg fun k _ ↦ hP.1 _, sum_prod_law fun _ ↦ hP.2⟩
  have hqPeq : ∀ N, (ch.blockChannel N).outputLaw (fun x ↦ ∏ k, P (x k)) = qP N := fun N ↦
    funext (ch.outputLaw_blockChannel_prod P N)
  have hgap := fun N ↦ (ch.blockChannel N).mutualInfoOf_add_le (hPN N) (hblock N).1 (hblock N).2
    (hpN N)
  simp only [hqPeq] at hgap
  have hqPprob : ∀ N, (∀ y, 0 ≤ qP N y) ∧ ∑ y, qP N y = 1 := fun N ↦ by
    rw [← hqPeq]; exact outputLaw_isProb' _ (hPN N)
  -- the mean of `-log` of the law of independent outputs is linear in `N`
  set a : ℝ := -∑ v : Fin 1 → Y, q 1 v * Real.log (ch.outputLaw P (v 0)) with ha
  have hlin : ∀ N, -∑ y, q N y * Real.log (qP N y) = N * a := fun N ↦ by
    have h1 : ∀ y, q N y * Real.log (qP N y) =
        ∑ k, q N y * Real.log (ch.outputLaw P (y k)) := fun y ↦ by
      by_cases h0 : q N y = 0
      · simp [h0]
      · have h2 : qP N y ≠ 0 := fun h ↦ h0 ((hgap N).2 y h)
        rw [Real.log_prod (prod_ne_zero_iff.1 h2), mul_sum]
    simp only [h1]
    rw [sum_comm]
    have h3 : ∀ k : Fin N, ∑ y, q N y * Real.log (ch.outputLaw P (y k)) = -a := fun k ↦ by
      rw [ha, neg_neg, ← hqs.sum_mul_window (n := 1) (M := N) k (by omega)
        fun v ↦ Real.log (ch.outputLaw P (v 0))]
      rfl
    simp [h3]
  have hG := fun N ↦ entropy_le_neg_sum_mul_log ⟨hqs.nonneg N, hqs.sum_eq_one N⟩ (hqPprob N)
    (hgap N).2
  have hg : ∀ N : ℕ, 0 < N → 0 ≤ a - lawBlockEntropy q N ∧
      a - lawBlockEntropy q N ≤ C - (ch.blockChannel N).mutualInfoOf (K.law μ N) / N := by
    intro N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have h1 := (hG N).1
    have h2 := (hgap N).1
    rw [hlin] at h1
    change _ + (-∑ y, q N y * Real.log (qP N y) - entropy (q N)) ≤ _ at h2
    rw [hlin] at h2
    rw [← hqs.mul_lawBlockEntropy] at h1 h2
    constructor
    · have := le_of_mul_le_mul_left h1 hN'
      linarith
    · rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hN']
      nlinarith
  have hlim : Tendsto (lawBlockEntropy q) atTop (𝓝 a) := by
    have h1 : Tendsto (fun N ↦ a - lawBlockEntropy q N) atTop (𝓝 0) := by
      refine squeeze_zero' ((eventually_gt_atTop 0).mono fun N hN ↦ (hg N hN).1)
        ((eventually_gt_atTop 0).mono fun N hN ↦ (hg N hN).2) ?_
      simpa using hR.const_sub C
    simpa using h1.const_sub a
  have hEq : entropy (q N) = -∑ y, q N y * Real.log (qP N y) := by
    refine le_antisymm (hG N).1 ?_
    rw [hlin, ← hqs.mul_lawBlockEntropy]
    exact mul_le_mul_of_nonneg_left (hqs.le_lawBlockEntropy hlim hN) N.cast_nonneg
  exact ch.eq_of_outputLaw_blockChannel_eq hind
    ((funext ((hG N).2.1 hEq)).trans (hqPeq N).symm)

/-! ### Every law of the initial state -/

omit [DecidableEq S] in
private theorem pairLaw_feedKernel (ν : S × Unit → ℝ) (N : ℕ) :
    (ch.toFiniteStateChannel.feedKernel K).pairLaw ν N =
      (ch.blockChannel N).jointOf (K.law (fun s ↦ ∑ u, ν (s, u)) N) := by
  funext w
  simp only [HMMKernel.pairLaw, HMMKernel.law, FiniteStateChannel.feedKernel_emitFrom,
    Fintype.sum_prod_type, jointOf, blockChannel, sum_mul, Fintype.univ_unit, sum_singleton,
    blockProb_toFiniteStateChannel, mul_assoc]

omit [Fintype X] [Fintype Y] [Fintype S] [DecidableEq S] in
/-- When the averages of the laws of the state tend to the stationary law `ν₀`, every function of
the letters has the same entropy per letter from the two laws. -/
private theorem tendsto_entropy_map_law {V L L' : Type*} [Fintype V] [DecidableEq V] [Fintype L]
    [Fintype L'] [DecidableEq L'] (G : HMMKernel V L) {ν ν₀ : V → ℝ}
    (hν : (∀ v, 0 ≤ ν v) ∧ ∑ v, ν v = 1) (hν₀ : MarkovChain.IsStationary G.stateMatrix ν₀)
    {φ : ℕ → ℕ} (hlim : Tendsto (fun j ↦ G.cesaro ν (φ j)) atTop (𝓝 ν₀)) (f : L → L') {h : ℝ}
    (hh : Tendsto (fun N : ℕ ↦ entropy ((G.map f).law ν N) / N) atTop (𝓝 h)) :
    Tendsto (fun N : ℕ ↦ entropy ((G.map f).law ν₀ N) / N) atTop (𝓝 h) := by
  have hst : MarkovChain.IsStationary (G.map f).stateMatrix ν₀ := by
    rwa [HMMKernel.stateMatrix_map]
  obtain ⟨h', -, hh'⟩ := ((G.map f).isStationaryLaw_law hst).exists_tendsto
  have hces : (G.map f).cesaro ν = G.cesaro ν := by
    funext T v
    simp only [HMMKernel.cesaro, HMMKernel.stateMatrix_map]
  have := (G.map f).tendsto_entropy_law_of_cesaro hν hst (by rwa [hces]) hh'
  rwa [tendsto_nhds_unique hh this]

/-- From every law of its initial state, a source has the entropy and the equivocation per letter
that it has from some stationary law. -/
private theorem exists_isStationary_tendsto {μ : S → ℝ} (hμ : (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1)
    {H E : ℝ} (hH : Tendsto (fun N : ℕ ↦ entropy (K.law μ N) / N) atTop (𝓝 H))
    (hE : Tendsto (fun N : ℕ ↦ condEntropy (swapDist ((ch.blockChannel N).jointOf (K.law μ N))) / N)
      atTop (𝓝 E)) :
    ∃ μ₀, MarkovChain.IsStationary K.stateMatrix μ₀ ∧
      Tendsto (fun N : ℕ ↦ entropy (K.law μ₀ N) / N) atTop (𝓝 H) ∧
      Tendsto (fun N : ℕ ↦ condEntropy (swapDist ((ch.blockChannel N).jointOf (K.law μ₀ N))) / N)
        atTop (𝓝 E) := by
  classical
  set G := ch.toFiniteStateChannel.feedKernel K with hG
  set ν : S × Unit → ℝ := fun z ↦ μ z.1 with hν
  have hνp : (∀ z, 0 ≤ ν z) ∧ ∑ z, ν z = 1 :=
    ⟨fun z ↦ hμ.1 _, by simpa [hν, Fintype.sum_prod_type] using hμ.2⟩
  obtain ⟨ν₀, hν₀, φ, -, hlim⟩ := G.exists_isStationary_tendsto_cesaro hνp
  -- the entropies per letter have the same limits from the two laws
  have hmap₁ := fun h ↦ tendsto_entropy_map_law G hνp hν₀ hlim Prod.fst (h := h)
  have hmap₂ := fun h ↦ tendsto_entropy_map_law G hνp hν₀ hlim Prod.snd (h := h)
  have hmap₃ := fun h ↦ tendsto_entropy_map_law G hνp hν₀ hlim id (h := h)
  have hfst : ∀ (ν' : S × Unit → ℝ) (N : ℕ), (G.map Prod.fst).law ν' N =
      K.law (fun s ↦ ∑ u, ν' (s, u)) N := fun ν' N ↦ by
    rw [← HMMKernel.marginalFst_pairLaw, hG, pairLaw_feedKernel, marginalFst_jointOf']
  have hsnd : ∀ (ν' : S × Unit → ℝ) (N : ℕ), (G.map Prod.snd).law ν' N =
      (ch.blockChannel N).outputLaw (K.law (fun s ↦ ∑ u, ν' (s, u)) N) := fun ν' N ↦ by
    rw [← HMMKernel.marginalSnd_pairLaw, hG, pairLaw_feedKernel]
    rfl
  have hid : ∀ (ν' : S × Unit → ℝ) (N : ℕ), entropy ((G.map id).law ν' N) =
      entropy ((ch.blockChannel N).jointOf (K.law (fun s ↦ ∑ u, ν' (s, u)) N)) := fun ν' N ↦ by
    rw [← pairLaw_feedKernel, HMMKernel.entropy_pairLaw]
    congr 1
    funext w
    simp [HMMKernel.law_map, filter_eq', hG]
  have hνμ : (fun s ↦ ∑ u, ν (s, u)) = μ := by simp [hν]
  have hce : ∀ (p : S → ℝ) (_ : (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1) (N : ℕ),
      condEntropy (swapDist ((ch.blockChannel N).jointOf (K.law p N))) / N =
        entropy ((ch.blockChannel N).jointOf (K.law p N)) / N -
          entropy ((ch.blockChannel N).outputLaw (K.law p N)) / N := fun p hp N ↦ by
    rw [condEntropy_eq_entropy_sub (p := swapDist ((ch.blockChannel N).jointOf (K.law p N)))
      fun w ↦ jointOf_nonneg' _ (K.law_isProb hp N).1 _, entropy_swapDist, marginalFst_swapDist,
      sub_div]
    rfl
  have hμ₀ := FiniteStateChannel.isStationary_sum_of_feedKernel _ K hν₀
  set μ₀ : S → ℝ := fun s ↦ ∑ u, ν₀ (s, u) with hμ₀def
  refine ⟨μ₀, hμ₀, ?_, ?_⟩
  · have h := hmap₁ H (by simpa only [hfst, hνμ] using hH)
    simpa only [hfst] using h
  · obtain ⟨-, -, b, -, hb⟩ := (G.map Prod.snd).exists_tendsto_entropy_law hνp
    obtain ⟨-, -, c, -, hc⟩ := (G.map id).exists_tendsto_entropy_law hνp
    have hb₀ := hmap₂ b hb
    have hc₀ := hmap₃ c hc
    simp only [hsnd, hid, hνμ] at hb hc hb₀ hc₀
    have h1 : E = c - b := by
      simp only [hce μ hμ] at hE
      exact tendsto_nhds_unique hE (hc.sub hb)
    simp only [hce μ₀ ⟨hμ₀.1, hμ₀.2.1⟩]
    rw [h1]
    exact hc₀.sub hb₀

end MemorylessChannel

/-! ### The entropies and equivocations of the sources that feed a channel -/

/-- The pairs `(H(x), H_y(x))` per symbol, the entropy of the input and its equivocation, of the
finite-state sources that feed the channel, with any law of their initial state, when the initial
state of the channel has the law `ρ`. The states and the lines of a source are taken in `Fin n` and
`Fin m`, which loses no source (`FiniteStateChannel.mem_equivocationPoints`). -/
def FiniteStateChannel.equivocationPoints {Q X Y : Type*} [Fintype Q] [Fintype X] [Fintype Y]
    [DecidableEq X] (ch : FiniteStateChannel Q X Y) (ρ : Q → ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ (n m : ℕ) (F : FiniteStateSource (Fin n) (Fin m) X) (μ : Fin n → ℝ),
    ((∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1) ∧ Tendsto (F.blockEntropy μ) atTop (𝓝 z.1) ∧
      Tendsto (fun N : ℕ ↦ condEntropy (swapDist (ch.jointLawFS F μ ρ N)) / N) atTop (𝓝 z.2)}

/-- The entropy and the equivocation per symbol of a source with any finite sets of states and lines
are one of the `equivocationPoints`. -/
theorem FiniteStateChannel.mem_equivocationPoints {S E Q X Y : Type*} [Fintype S] [Fintype E]
    [Fintype Q] [Fintype X] [Fintype Y] [DecidableEq S] [DecidableEq X]
    (ch : FiniteStateChannel Q X Y) (ρ : Q → ℝ) (F : FiniteStateSource S E X) {μ : S → ℝ}
    (hμ : (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1) {z : ℝ × ℝ}
    (hH : Tendsto (F.blockEntropy μ) atTop (𝓝 z.1))
    (hE : Tendsto (fun N : ℕ ↦ condEntropy (swapDist (ch.jointLawFS F μ ρ N)) / N) atTop
      (𝓝 z.2)) : z ∈ ch.equivocationPoints ρ := by
  refine ⟨_, _, F.relabel (Fintype.equivFin S) (Fintype.equivFin E),
    fun s' ↦ μ ((Fintype.equivFin S).symm s'), ⟨fun s ↦ hμ.1 _, ?_⟩, hH.congr fun N ↦ ?_, ?_⟩
  · rw [(Fintype.equivFin S).symm.sum_comp μ]
    exact hμ.2
  · simp only [FiniteStateSource.blockEntropy_eq, FiniteStateSource.letterLaw_relabel]
  · simpa only [jointLawFS_relabel] using hE

namespace MemorylessChannel

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] (ch : MemorylessChannel X Y)

private theorem jointLawFS_eq_jointOf {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    (F : FiniteStateSource S E X) (μ : S → ℝ) (N : ℕ) :
    ch.toFiniteStateChannel.jointLawFS F μ (fun _ ↦ 1) N =
      (ch.blockChannel N).jointOf (F.hmmKernel.law μ N) := by
  funext w
  simp [FiniteStateChannel.jointLawFS, jointOf, blockChannel, blockProb_toFiniteStateChannel,
    F.letterLaw_eq_law]

/-- Independent letters of law `P` have the entropy and the equivocation of one letter. -/
theorem mem_equivocationPoints_iid {P : X → ℝ} (hP : (∀ i, 0 ≤ P i) ∧ ∑ i, P i = 1) :
    (entropy P, condEntropy (swapDist (ch.jointOf P))) ∈
      ch.toFiniteStateChannel.equivocationPoints fun _ ↦ 1 := by
  set src := UnifilarSource.iid P hP with hsrc
  have hlaw : ∀ N : ℕ, ch.toFiniteStateChannel.jointLawFS src.toFiniteStateSource (fun _ ↦ 1)
      (fun _ ↦ 1) N = pairPi (ch.jointOf P) N := fun N ↦ by
    rw [FiniteStateChannel.jointLawFS_toFiniteStateSource]
    have h : (FiniteStateChannel.indepLaw (fun _ : Unit ↦ (1 : ℝ)) fun _ : Unit ↦ (1 : ℝ)) =
        fun _ ↦ 1 := by funext z; simp [FiniteStateChannel.indepLaw]
    rw [h]
    exact ch.jointLaw_eq_pairPi src N
  refine FiniteStateChannel.mem_equivocationPoints _ _ src.toFiniteStateSource (μ := fun _ ↦ 1)
    ⟨fun _ ↦ zero_le_one, by simp⟩ ?_ ?_
  · rw [← UnifilarSource.iid_entropy P hP]
    exact src.tendsto_toFiniteStateSource_blockEntropy (UnifilarSource.iid_isStationary P hP)
  · refine tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun N hN ↦ ?_)
    simp only [hlaw]
    rw [(entropies_pairPi (ch.jointOf_isProb hP) N).2.2.1,
      mul_div_cancel_left₀ _ (by exact_mod_cast hN.ne')]

/-- **Sources without equivocation.** If any two inputs of a memoryless channel can be received as
the same output, a finite-state source, from any law of its initial state, whose equivocation per
letter is zero has the entropy zero per letter.

Proof: let the states at the two ends of the successive blocks of `n` letters be known in addition
to the letters received. The blocks are then independent, so the equivocation of a block is zero.
Two blocks that lead from the same state to the same state could be received as the same block of
outputs; so there is one block at most for each pair of states, and the entropy of `n` letters is at
most `2 log |S|`, for every `n`. -/
theorem entropy_eq_zero_of_equivocation_eq_zero {S E : Type*} [Fintype S] [Fintype E]
    [DecidableEq S] (hconf : ∀ i i', ∃ j, 0 < ch.prob i j ∧ 0 < ch.prob i' j)
    (F : FiniteStateSource S E X) {μ : S → ℝ} (hμ : (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1) {H : ℝ}
    (hH : Tendsto (F.blockEntropy μ) atTop (𝓝 H))
    (hE : Tendsto (fun N : ℕ ↦ condEntropy (swapDist
      (ch.toFiniteStateChannel.jointLawFS F μ (fun _ ↦ 1) N)) / N) atTop (𝓝 0)) : H = 0 := by
  simp only [jointLawFS_eq_jointOf] at hE
  have hH' : Tendsto (fun N : ℕ ↦ entropy (F.hmmKernel.law μ N) / N) atTop (𝓝 H) :=
    hH.congr fun N ↦ by simp only [F.blockEntropy_eq, F.letterLaw_eq_law]
  obtain ⟨μ₀, hμ₀, h1, h2⟩ := ch.exists_isStationary_tendsto F.hmmKernel hμ hH' hE
  exact ch.eq_zero_of_tendsto_condEntropy F.hmmKernel hconf hμ₀ h1 h2

/-- **Sources that transmit at the capacity.** If the rows of a memoryless channel are linearly
independent and `P` is the law of an input that attains its capacity `C`, a finite-state source,
from any law of its initial state, whose rate of transmission `H(x) - H_y(x)` is `C` has the entropy
`H(P)` per letter.

Proof, for a stationary law of the initial state: the capacity of `N` letters exceeds their rate by
at least the divergence of the law of the `N` outputs from the law of `N` independent outputs of the
law that `P` gives. Divided by `N`, this divergence does not decrease with `N`, and it tends to
zero; so the outputs are independent, and the linear independence of the rows gives the law of the
inputs: they are independent, of law `P`. -/
theorem entropy_eq_of_rate_eq_capacity {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    (hind : LinearIndependent ℝ ch.prob) {C : ℝ} (hC : IsGreatest ch.inputRates C) {P : X → ℝ}
    (hP : (∀ i, 0 ≤ P i) ∧ ∑ i, P i = 1) (hPC : ch.mutualInfoOf P = C)
    (F : FiniteStateSource S E X) {μ : S → ℝ} (hμ : (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1) {H : ℝ}
    (hH : Tendsto (F.blockEntropy μ) atTop (𝓝 H))
    (hE : Tendsto (fun N : ℕ ↦ condEntropy (swapDist
      (ch.toFiniteStateChannel.jointLawFS F μ (fun _ ↦ 1) N)) / N) atTop (𝓝 (H - C))) :
    H = entropy P := by
  simp only [jointLawFS_eq_jointOf] at hE
  have hH' : Tendsto (fun N : ℕ ↦ entropy (F.hmmKernel.law μ N) / N) atTop (𝓝 H) :=
    hH.congr fun N ↦ by simp only [F.blockEntropy_eq, F.letterLaw_eq_law]
  obtain ⟨μ₀, hμ₀, h1, h2⟩ := ch.exists_isStationary_tendsto F.hmmKernel hμ hH' hE
  have h3 := h1.sub h2
  simp only [condEntropy_swapDist_jointOf, ← sub_div, sub_sub_cancel] at h3
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [ch.law_eq_prod_of_tendsto F.hmmKernel hind hC hP hPC hμ₀ h3 hN, entropy_pi hP,
    mul_div_cancel_left₀ _ (by exact_mod_cast hN.ne')]

omit [DecidableEq X] in
/-- If any two inputs can be received as the same output and the capacity is positive, the entropy
of an input law that attains the capacity exceeds it: its equivocation is positive. -/
theorem lt_entropy_of_isGreatest (hconf : ∀ i i', ∃ j, 0 < ch.prob i j ∧ 0 < ch.prob i' j) {C : ℝ}
    (hC₀ : 0 < C) {P : X → ℝ} (hP : (∀ i, 0 ≤ P i) ∧ ∑ i, P i = 1) (hPC : ch.mutualInfoOf P = C) :
    C < entropy P := by
  have hJ := fun w : Y × X ↦ ch.jointOf_nonneg' hP.1 w.swap
  have h0 := condEntropy_nonneg (p := swapDist (ch.jointOf P)) hJ
  have h1 := ch.condEntropy_swapDist_jointOf P
  refine lt_of_le_of_ne (by linarith) fun h ↦ ?_
  -- otherwise one input has probability one, and the rate is zero
  have hE : condEntropy (swapDist (ch.jointOf P)) = 0 := by linarith
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (hP.2.trans_ne one_ne_zero)
  have huniq : ∀ i', P i' ≠ 0 → i' = i := fun i' hi' ↦ by
    obtain ⟨j, hj', hj⟩ := hconf i' i
    exact eq_of_condEntropy_eq_zero hJ hE (a := j) (mul_ne_zero hi' hj'.ne')
      (mul_ne_zero hi hj.ne')
  have hPi : P i = 1 := by
    rw [← hP.2]
    exact (sum_eq_single i (fun i' _ hne ↦ by_contra fun h ↦ hne (huniq i' h)) (by simp)).symm
  have h2 := (entropy_eq_zero_iff hP).2 ⟨i, hPi, fun i' hne ↦ by_contra fun h ↦ hne (huniq i' h)⟩
  linarith

/-- **The sources that attain the least equivocation.** The least equivocation that a channel of
capacity `C` allows for the entropy `H` per letter of its input is `max 0 (H - C)`. Let the channel
be memoryless, its rows linearly independent, and let any two of its inputs be possible causes of
the same output (as when all its transition probabilities are positive). Then the finite-state
sources that attain this least value have the entropy and the equivocation `(0, 0)` or
`(H(P), H(P) - C)`, `P` the law of an input that attains the capacity, and both pairs are attained:
by a source that produces one letter only, and by independent letters of law `P`. -/
theorem equivocationPoints_inter_line (hind : LinearIndependent ℝ ch.prob)
    (hconf : ∀ i i', ∃ j, 0 < ch.prob i j ∧ 0 < ch.prob i' j) {C : ℝ}
    (hC : IsGreatest ch.inputRates C) {P : X → ℝ} (hP : (∀ i, 0 ≤ P i) ∧ ∑ i, P i = 1)
    (hPC : ch.mutualInfoOf P = C) :
    (ch.toFiniteStateChannel.equivocationPoints fun _ ↦ 1) ∩ {z | z.2 = max 0 (z.1 - C)} =
      {(0, 0), (entropy P, entropy P - C)} := by
  have hE := ch.condEntropy_swapDist_jointOf P
  rw [hPC] at hE
  have hE₀ := condEntropy_nonneg (p := swapDist (ch.jointOf P)) fun w ↦
    ch.jointOf_nonneg' hP.1 w.swap
  have hC₀ : 0 ≤ C := hPC ▸ mutualInfo_nonneg (ch.jointOf_isProb hP)
  ext ⟨H, E⟩
  constructor
  · rintro ⟨⟨n, m, F, μ, hμ, hH, hE'⟩, hline⟩
    change E = max 0 (H - C) at hline
    dsimp only at hH hE'
    rcases le_total (H - C) 0 with h | h
    · rw [max_eq_left h] at hline
      rw [hline] at hE'
      left
      rw [hline, ch.entropy_eq_zero_of_equivocation_eq_zero hconf F hμ hH hE']
    · rw [max_eq_right h] at hline
      rw [hline] at hE'
      right
      rw [hline, ch.entropy_eq_of_rate_eq_capacity hind hC hP hPC F hμ hH hE']
      rfl
  · rintro (h | h)
    · rw [h]
      refine ⟨?_, by simp [hC₀]⟩
      obtain ⟨i, -, -⟩ := exists_ne_zero_of_sum_ne_zero (hP.2.trans_ne one_ne_zero)
      have hQ : (∀ i', 0 ≤ (Pi.single i 1 : X → ℝ) i') ∧ ∑ i', (Pi.single i 1 : X → ℝ) i' = 1 :=
        ⟨fun i' ↦ by by_cases h : i' = i <;> simp [h], by simp⟩
      have h1 := ch.mem_equivocationPoints_iid hQ
      have h2 : entropy (Pi.single i 1 : X → ℝ) = 0 :=
        (entropy_eq_zero_iff hQ).2 ⟨i, by simp, fun b hb ↦ by simp [hb]⟩
      have h3 : condEntropy (swapDist (ch.jointOf (Pi.single i 1 : X → ℝ))) = 0 := by
        refine le_antisymm ?_ (condEntropy_nonneg fun w ↦ ch.jointOf_nonneg' hQ.1 w.swap)
        have h4 := mutualInfo_nonneg (ch.jointOf_isProb hQ)
        have h5 := ch.condEntropy_swapDist_jointOf (Pi.single i 1 : X → ℝ)
        rw [mutualInfoOf] at h5
        linarith
      rwa [h2, h3] at h1
    · rw [Set.mem_singleton_iff.1 h]
      refine ⟨hE ▸ ch.mem_equivocationPoints_iid hP, ?_⟩
      change _ = _
      rw [max_eq_right (by linarith)]

/-- If some two inputs of a memoryless channel of capacity `C` are never received as the same
output, every entropy `H` per letter from `0` to `log 2` is attained with the equivocation zero, by
independent letters equal to one of these two inputs; and `H ≤ C`, so that zero is the least
equivocation `max 0 (H - C)`. -/
theorem Icc_prod_subset_equivocationPoints {i i' : X}
    (hii' : ∀ j, ch.prob i j = 0 ∨ ch.prob i' j = 0) {C : ℝ} (hC : IsGreatest ch.inputRates C) :
    Set.Icc 0 (Real.log 2) ×ˢ {0} ⊆
      (ch.toFiniteStateChannel.equivocationPoints fun _ ↦ 1) ∩ {z | z.2 = max 0 (z.1 - C)} := by
  have hne : i ≠ i' := fun h ↦ by
    have h1 : ∀ j, ch.prob i j = 0 := fun j ↦ (hii' j).elim id fun h2 ↦ by rw [h, h2]
    simpa [h1] using ch.sum_prob i
  rintro ⟨H, E⟩ ⟨hH, hE⟩
  obtain rfl : E = 0 := hE
  -- a probability `t` with the binary entropy `H`
  obtain ⟨t, ht, rfl⟩ : H ∈ Real.binEntropy '' Set.Icc 0 2⁻¹ :=
    intermediate_value_Icc (by norm_num) Real.binEntropy_continuous.continuousOn
      (by simpa [Real.binEntropy_two_inv] using hH)
  set P : X → ℝ := fun x ↦ if x = i then t else if x = i' then 1 - t else 0 with hPdef
  have hP0 : ∀ x, x ≠ i ∧ x ≠ i' → P x = 0 := fun x hx ↦ by simp [hPdef, hx.1, hx.2]
  have hPi : P i = t := by simp [hPdef]
  have hPi' : P i' = 1 - t := by simp [hPdef, hne.symm]
  have hP : (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1 := by
    refine ⟨fun x ↦ ?_, by rw [Fintype.sum_eq_add i i' hne hP0, hPi, hPi']; ring⟩
    have ht1 : t ≤ 1 := ht.2.trans (by norm_num)
    simp only [hPdef]
    split_ifs <;> linarith [ht.1]
  have hent : entropy P = Real.binEntropy t := by
    rw [entropy, Fintype.sum_eq_add i i' hne fun x hx ↦ by rw [hP0 x hx, Real.negMulLog_zero],
      hPi, hPi', Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have hc : condEntropy (swapDist (ch.jointOf P)) = 0 := by
    refine condEntropy_eq_zero_of_forall fun j x x' hx hx' ↦ ?_
    have hmem : ∀ x, swapDist (ch.jointOf P) (j, x) ≠ 0 →
        (x = i ∧ ch.prob i j ≠ 0) ∨ (x = i' ∧ ch.prob i' j ≠ 0) := fun x hx ↦ by
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 (show P x * ch.prob x j ≠ 0 from hx)
      by_cases hi : x = i
      · exact .inl ⟨hi, hi ▸ h2⟩
      · by_cases hi' : x = i'
        · exact .inr ⟨hi', hi' ▸ h2⟩
        · exact absurd (hP0 x ⟨hi, hi'⟩) h1
    rcases hmem x hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hmem x' hx' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [h1, h3]
    · exact absurd (hii' j) (not_or.2 ⟨h2, h4⟩)
    · exact absurd (hii' j) (not_or.2 ⟨h4, h2⟩)
    · rw [h1, h3]
  have h1 := ch.mem_equivocationPoints_iid hP
  rw [hent, hc] at h1
  have h2 := ch.condEntropy_swapDist_jointOf P
  have h3 : ch.mutualInfoOf P ≤ C := hC.2 ⟨P, hP.1, hP.2, rfl⟩
  exact ⟨h1, by change _ = _; rw [max_eq_left (by linarith)]⟩

/-- For a memoryless channel of capacity `C` whose rows are linearly independent, the pairs
(entropy, equivocation) of the finite-state sources that attain the least equivocation
`max 0 (H - C)` are finitely many if and only if any two inputs can be received as the same output.
-/
theorem finite_equivocationPoints_inter_line_iff [Nonempty X]
    (hind : LinearIndependent ℝ ch.prob) {C : ℝ} (hC : IsGreatest ch.inputRates C) :
    ((ch.toFiniteStateChannel.equivocationPoints fun _ ↦ 1) ∩
        {z | z.2 = max 0 (z.1 - C)}).Finite ↔
      ∀ i i', ∃ j, 0 < ch.prob i j ∧ 0 < ch.prob i' j := by
  constructor
  · intro h
    by_contra! hii'
    obtain ⟨i, i', hii'⟩ := hii'
    have h1 : ∀ j, ch.prob i j = 0 ∨ ch.prob i' j = 0 := fun j ↦ by
      rcases (ch.prob_nonneg i j).eq_or_lt with h0 | h0
      · exact .inl h0.symm
      · exact .inr (le_antisymm (hii' j h0) (ch.prob_nonneg i' j))
    have h2 := h.subset (ch.Icc_prod_subset_equivocationPoints h1 hC)
    have h3 : (Set.Icc 0 (Real.log 2)).Finite := by
      have := h2.image Prod.fst
      rwa [Set.fst_image_prod _ (Set.singleton_nonempty _)] at this
    exact (Set.Icc_infinite (Real.log_pos one_lt_two)) h3
  · intro hconf
    obtain ⟨P, hP₀, hP₁, hPC⟩ := hC.1
    rw [ch.equivocationPoints_inter_line hind hconf hC ⟨hP₀, hP₁⟩ hPC.symm]
    exact Set.toFinite _

end MemorylessChannel

end InformationTheory
