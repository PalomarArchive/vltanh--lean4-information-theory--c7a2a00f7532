module

public import InformationTheory.Channels.Coding

/-! # The strong converse for finite-state channels

`N(n, q)` is the largest number of blocks of `n` inputs that can be used, with equal probabilities,
so that the receiver that selects the most probable cause errs with probability at most `q`
(`FiniteStateChannel.maxReliableSignalsFrom`). This file bounds it above for every finite-state
channel and every `q < 1`: if `k` symbols carry at most `D` from every initial state, for every law
of the inputs, then `limsup log N(n, q) / n ≤ (D + log |Q|) / k`
(`FiniteStateChannel.limsup_log_maxReliableSignalsFrom_le`). For an indecomposable channel of
capacity `C`, long blocks carry at most `k (C + ε)` from every initial state, so that
`log N(n, q) / n` tends to `C` for `0 < q < 1`
(`FiniteStateChannel.IsIndecomposable.tendsto_log_maxReliableSignalsFrom`), as in Theorem 12 of
Shannon (1948, p. 414).

The upper bound is a strong converse, by the comparison of the channel with a law of the outputs
that does not depend on the input. For memoryless channels, where the strong converse is due to
Wolfowitz (1957), `MemorylessChannel.tendsto_log_maxReliableSignals` compares them in the same way.
The steps are the following.

* *The blocks.* The `n` symbols are completed to `m` blocks of `k` symbols, `m = ⌊n / k⌋ + 1`. The
  channel used for one block is a channel with the same states, whose input and output are blocks.
* *The reference law.* It is a product along the states: from the state at the start of a block, it
  gives to the output of the block and to the state after it the law that the best input law gives
  them. By the conditions of Kuhn and Tucker the logarithm of the likelihood ratio of the channel to
  this law has, for every input block, a mean at most the capacity of the block from this state. The
  output with the next state carries at most `log |Q|` more than the output alone, so that the mean
  is at most `B = D + log |Q|`.
* *The deviations.* For a small `t > 0` the mean of the `t`-th power of the likelihood ratio of a
  block is at most `e^{t (B + δ)}`, from every state and for every input. The likelihood ratio of
  the `m` blocks is therefore above `e^{m (B + 2 δ)}` with a probability at most `e^{-t δ m}`. These
  exponential moments multiply along the blocks, whose likelihood ratios are not independent. A
  bound of the variance, as in Chebyshev's inequality, would need martingale differences.
* *The codes.* The outputs decoded correctly have, for `M` signals, a total probability at most
  `e^{m (B + 2 δ)}`, the threshold times the total mass of the reference law, plus
  `M e^{-t δ m}`; it is at least `(1 - q) M`.

For an indecomposable channel, the state after a fixed number of symbols hardly depends on the
initial state, whatever the inputs, so that a law of long blocks carries almost as much from every
initial state as from the best one. Independent blocks with this law form a source, whose rate is at
most `C`.

## Main results

* `FiniteStateChannel.limsup_log_maxReliableSignalsFrom_le`: the bound for every finite-state
  channel.
* `FiniteStateChannel.IsIndecomposable.exists_forall_mutualInfo_le`: long blocks carry at most the
  capacity from every initial state of an indecomposable channel.
* `FiniteStateChannel.IsIndecomposable.tendsto_log_maxReliableSignalsFrom`: the limit for
  indecomposable channels.
-/

@[expose] public section

open Filter Topology Finset

namespace InformationTheory

/-- **The exponential moments of a function of mean at most `D`.** For a law `w` and a function `ℓ`
of mean at most `D`, the mean of `e^{t ℓ}` is at most `e^{t (D + δ)}` for small `t > 0`: both are
`1` at `t = 0`, and the derivative of the first is smaller there. -/
private theorem eventually_sum_mul_exp_le {J : Type*} [Fintype J] {w ℓ : J → ℝ}
    (hw : ∑ j, w j = 1) {D δ : ℝ} (hδ : 0 < δ) (hD : ∑ j, w j * ℓ j ≤ D) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∑ j, w j * Real.exp (t * ℓ j) ≤ Real.exp (t * (D + δ)) := by
  set h : ℝ → ℝ := fun t ↦ ∑ j, w j * Real.exp (t * ℓ j) - Real.exp (t * (D + δ)) with hh
  have h0 : h 0 = 0 := by simp [hh, hw]
  have hexp : ∀ a : ℝ, HasDerivAt (fun t : ℝ ↦ Real.exp (t * a)) a 0 := fun a ↦ by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).exp
  have hder : HasDerivAt h (∑ j, w j * ℓ j - (D + δ)) 0 :=
    (HasDerivAt.fun_sum fun j _ ↦ (hexp (ℓ j)).const_mul (w j)).sub (hexp (D + δ))
  have hlim := hder.tendsto_slope_zero_right
  filter_upwards [hlim.eventually (gt_mem_nhds (show ∑ j, w j * ℓ j - (D + δ) < 0 by linarith)),
    self_mem_nhdsWithin] with t ht ht0
  rw [zero_add, h0, sub_zero, smul_eq_mul] at ht
  have ht0' : (0 : ℝ) < t := ht0
  have := neg_of_mul_neg_right ht (inv_nonneg.2 ht0'.le)
  exact (sub_neg.1 this).le

namespace FiniteStateChannel

variable {Q X Y : Type*} [Fintype Q] [Fintype Y]

/-- **Comparison along the states.** Let the law `ref` of the outputs and of the next state, which
may depend on the present state and not on the input, charge what the channel can give, and let the
exponential moment of order `t` of the logarithm of the likelihood ratio be at most `G` for each
state and each input. Then for every block `x` of `m` inputs and every threshold `e^c` the
probability of the outputs `y` is at most `e^c` times their probability under `ref`, plus
`e^{-t c} T y`, where `T ≥ 0` has a sum at most `G ^ m`. The threshold is distributed over the
symbols: in the step from `m` to `m + 1` the threshold of the last `m` symbols is `e^c` divided by
the likelihood ratio of the first. -/
private theorem exists_blockProb_le (ch : FiniteStateChannel Q X Y)
    (ref : FiniteStateChannel Q Unit Y)
    (hpos : ∀ α x β y, 0 < ch.prob α x β y → 0 < ref.prob α () β y) {t G : ℝ} (ht : 0 ≤ t)
    (hG0 : 0 ≤ G) (hG : ∀ α x, ∑ β, ∑ y, ch.prob α x β y *
      Real.exp (t * Real.log (ch.prob α x β y / ref.prob α () β y)) ≤ G) :
    ∀ {m : ℕ} (x : Fin m → X), ∃ T : Q → (Fin m → Y) → ℝ, (∀ α y, 0 ≤ T α y) ∧
      (∀ α, ∑ y, T α y ≤ G ^ m) ∧ ∀ α y (c : ℝ), ch.blockProb α x y ≤
        Real.exp c * ref.blockProb α (fun _ ↦ ()) y + Real.exp (-(t * c)) * T α y := by
  intro m
  induction m with
  | zero =>
    refine fun x ↦ ⟨fun _ _ ↦ 1, fun _ _ ↦ zero_le_one, fun α ↦ by simp, fun α y c ↦ ?_⟩
    have h1 : ch.blockProb α x y = 1 := by simp [blockProb, outputProbFrom]
    have h2 : ref.blockProb α (fun _ : Fin 0 ↦ ()) y = 1 := by simp [blockProb, outputProbFrom]
    rw [h1, h2, mul_one, mul_one]
    rcases le_total 0 c with hc | hc
    · linarith [Real.one_le_exp hc, Real.exp_pos (-(t * c))]
    · linarith [Real.one_le_exp (show 0 ≤ -(t * c) by nlinarith), Real.exp_pos c]
  | succ m ih =>
    intro x
    obtain ⟨T, hT0, hT, hle⟩ := ih (Fin.tail x)
    refine ⟨fun α y ↦ ∑ β, ch.prob α (x 0) β (y 0) *
      Real.exp (t * Real.log (ch.prob α (x 0) β (y 0) / ref.prob α () β (y 0))) *
        T β (Fin.tail y), fun α y ↦ sum_nonneg fun β _ ↦ mul_nonneg
          (mul_nonneg (ch.prob_nonneg _ _ _ _) (Real.exp_pos _).le) (hT0 _ _),
      fun α ↦ ?_, fun α y c ↦ ?_⟩
    · rw [sum_block_cons]
      simp only [Fin.cons_zero, Fin.tail_cons]
      calc _ = ∑ β, ∑ j, ch.prob α (x 0) β j *
            Real.exp (t * Real.log (ch.prob α (x 0) β j / ref.prob α () β j)) * ∑ w, T β w := by
            simp only [mul_sum]
            conv_rhs => rw [Finset.sum_comm]
            exact sum_congr rfl fun j _ ↦ Finset.sum_comm
        _ ≤ ∑ β, ∑ j, ch.prob α (x 0) β j *
            Real.exp (t * Real.log (ch.prob α (x 0) β j / ref.prob α () β j)) * G ^ m :=
            sum_le_sum fun β _ ↦ sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hT β)
              (mul_nonneg (ch.prob_nonneg _ _ _ _) (Real.exp_pos _).le)
        _ ≤ G * G ^ m := by
            simp only [← sum_mul]
            exact mul_le_mul_of_nonneg_right (hG α (x 0)) (pow_nonneg hG0 m)
        _ = _ := (pow_succ' G m).symm
    · have hx : ch.blockProb α x y =
          ∑ β, ch.prob α (x 0) β (y 0) * ch.blockProb β (Fin.tail x) (Fin.tail y) := by
        rw [← ch.blockProb_cons, Fin.cons_self_tail, Fin.cons_self_tail]
      have hr : ref.blockProb α (fun _ ↦ ()) y =
          ∑ β, ref.prob α () β (y 0) * ref.blockProb β (fun _ ↦ ()) (Fin.tail y) := by
        rw [← ref.blockProb_cons, Fin.cons_self_tail]
      rw [hx, hr, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun β _ ↦ ?_
      rcases (ch.prob_nonneg α (x 0) β (y 0)).eq_or_lt with h0 | h0
      · rw [← h0]
        have := mul_nonneg (Real.exp_pos c).le (mul_nonneg (ref.prob_nonneg α () β (y 0))
          (ref.blockProb_nonneg β (fun _ ↦ ()) (Fin.tail y)))
        simpa using this
      set p := ch.prob α (x 0) β (y 0)
      set r := ref.prob α () β (y 0)
      have hr0 : 0 < r := hpos _ _ _ _ h0
      have hl : Real.exp (-Real.log (p / r)) * p = r := by
        rw [Real.exp_neg, Real.exp_log (div_pos h0 hr0)]
        field_simp
      refine (mul_le_mul_of_nonneg_left (hle β (Fin.tail y) (c - Real.log (p / r)))
        h0.le).trans_eq ?_
      rw [sub_eq_add_neg, Real.exp_add, show -(t * (c + -Real.log (p / r))) =
        -(t * c) + t * Real.log (p / r) by ring, Real.exp_add]
      linear_combination Real.exp c * ref.blockProb β (fun _ ↦ ()) (Fin.tail y) * hl

/-- **The probability of a correct interpretation.** With the hypotheses of the comparison along the
states, `m` symbols used with the codewords `c i`, `i ∈ S`, and any decoder `g`: the sum over `S` of
the probabilities of a correct interpretation is at most `e^a + |S| e^{-t a} G ^ m`, for every
threshold `e^a`. -/
private theorem sum_mixBlockProb_le (ch : FiniteStateChannel Q X Y)
    (ref : FiniteStateChannel Q Unit Y)
    (hpos : ∀ α x β y, 0 < ch.prob α x β y → 0 < ref.prob α () β y) {t G : ℝ} (ht : 0 ≤ t)
    (hG0 : 0 ≤ G) (hG : ∀ α x, ∑ β, ∑ y, ch.prob α x β y *
      Real.exp (t * Real.log (ch.prob α x β y / ref.prob α () β y)) ≤ G) {ρ : Q → ℝ}
    (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) {ι : Type*} [DecidableEq ι] (S : Finset ι) {m : ℕ}
    (c : ι → Fin m → X) (g : (Fin m → Y) → ι) (a : ℝ) :
    ∑ i ∈ S, ∑ y with g y = i, ch.mixBlockProb ρ (c i) y ≤
      Real.exp a + #S * (Real.exp (-(t * a)) * G ^ m) := by
  choose T hT0 hT hle using fun i ↦ ch.exists_blockProb_le ref hpos ht hG0 hG (c i)
  have h1 : ∀ i y, ch.mixBlockProb ρ (c i) y ≤ Real.exp a * ref.mixBlockProb ρ (fun _ ↦ ()) y +
      Real.exp (-(t * a)) * ∑ α, ρ α * T i α y := fun i y ↦ by
    rw [mixBlockProb, mixBlockProb, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun α _ ↦ ?_
    have := mul_le_mul_of_nonneg_left (hle i α y a) (hρ.1 α)
    linarith
  have hT1 : ∀ i y, 0 ≤ ∑ α, ρ α * T i α y := fun i y ↦
    sum_nonneg fun α _ ↦ mul_nonneg (hρ.1 α) (hT0 i α y)
  have hT2 : ∀ i, ∑ y, ∑ α, ρ α * T i α y ≤ G ^ m := fun i ↦ by
    rw [Finset.sum_comm]
    simp_rw [← mul_sum]
    calc _ ≤ ∑ α, ρ α * G ^ m := sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_left (hT i α) (hρ.1 α)
      _ = G ^ m := by rw [← sum_mul, hρ.2, one_mul]
  have hR0 : ∀ y : Fin m → Y, 0 ≤ ref.mixBlockProb ρ (fun _ ↦ ()) y := fun y ↦
    sum_nonneg fun α _ ↦ mul_nonneg (hρ.1 α) (ref.blockProb_nonneg _ _ _)
  have hR1 : ∑ y : Fin m → Y, ref.mixBlockProb ρ (fun _ ↦ ()) y = 1 := by
    simp only [mixBlockProb]
    rw [Finset.sum_comm]
    simp only [← mul_sum, ref.sum_blockProb, mul_one, hρ.2]
  have hR2 : ∑ i ∈ S, ∑ y with g y = i, ref.mixBlockProb ρ (fun _ ↦ ()) y ≤ 1 := by
    rw [← hR1]
    simp only [sum_filter]
    rw [Finset.sum_comm]
    refine sum_le_sum fun y _ ↦ ?_
    rw [sum_ite_eq]
    split_ifs
    exacts [le_rfl, hR0 y]
  calc _ ≤ ∑ i ∈ S, (Real.exp a * ∑ y with g y = i, ref.mixBlockProb ρ (fun _ ↦ ()) y +
          Real.exp (-(t * a)) * G ^ m) := by
        refine sum_le_sum fun i _ ↦ (sum_le_sum fun y _ ↦ h1 i y).trans ?_
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) _
        exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun y _ _ ↦ hT1 i y).trans
          (hT2 i)
    _ = Real.exp a * ∑ i ∈ S, ∑ y with g y = i, ref.mixBlockProb ρ (fun _ ↦ ()) y +
          #S * (Real.exp (-(t * a)) * G ^ m) := by
        rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    _ ≤ _ := add_le_add_left (mul_le_of_le_one_right (Real.exp_pos a).le hR2) _

/-- The probabilities of the first `n` of `N` outputs are those of the first `n` inputs. -/
private theorem sum_blockProb_castLE [DecidableEq Q] [DecidableEq Y] (ch : FiniteStateChannel Q X Y)
    (α : Q) {n N : ℕ} (h : n ≤ N) (x : Fin N → X) (y : Fin n → Y) :
    ∑ z : Fin N → Y with (fun i ↦ z (Fin.castLE h i)) = y, ch.blockProb α x z =
      ch.blockProb α (fun i ↦ x (Fin.castLE h i)) y := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [sum_filter, ← (Fin.appendEquiv n j).sum_comp, Fintype.sum_prod_type]
  have hc : ∀ (y' : Fin n → Y) (w : Fin j → Y),
      ((fun i ↦ Fin.appendEquiv n j (y', w) (Fin.castLE h i)) = y) = (y' = y) := fun y' w ↦ by
    congr 1
    funext i
    exact Fin.append_left y' w i
  have hx : x = Fin.append (fun i ↦ x (Fin.castLE h i)) fun i ↦ x (Fin.natAdd n i) := by
    funext i
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
    · rw [Fin.append_left]; rfl
    · rw [Fin.append_right]
  simp only [hc]
  rw [sum_eq_single y (fun y' _ hy ↦ by simp [hy]) (by simp)]
  simp only [ite_true]
  calc ∑ w : Fin j → Y, ch.blockProb α x (Fin.append y w)
      = ∑ w : Fin j → Y, ∑ β, ch.outputProbTo α (List.ofFn fun i ↦ x (Fin.castLE h i))
          (List.ofFn y) β * ch.blockProb β (fun i ↦ x (Fin.natAdd n i)) w := by
        refine sum_congr rfl fun w _ ↦ ?_
        conv_lhs => rw [hx]
        rw [blockProb, List.ofFn_fin_append, List.ofFn_fin_append,
          ch.outputProbFrom_append _ _ _ _ _ (by simp)]
        rfl
    _ = _ := by
        rw [Finset.sum_comm]
        simp_rw [← mul_sum, ch.sum_blockProb, mul_one]
        exact (ch.outputProbFrom_eq_sum_outputProbTo α _ _ (by simp)).symm

/-- `k` successive uses of the channel as one use of a channel with the same states. -/
private noncomputable def blockUses [DecidableEq Q] (ch : FiniteStateChannel Q X Y) (k : ℕ) :
    FiniteStateChannel Q (Fin k → X) (Fin k → Y) where
  prob α x β y := ch.outputProbTo α (List.ofFn x) (List.ofFn y) β
  prob_nonneg _ _ _ _ := ch.outputProbTo_nonneg _ _ _ _
  sum_prob α x := by
    rw [Finset.sum_comm, ← ch.sum_blockProb α x]
    exact sum_congr rfl fun y _ ↦
      (ch.outputProbFrom_eq_sum_outputProbTo α _ _ (by simp)).symm

private theorem blockProb_blockUses [DecidableEq Q] (ch : FiniteStateChannel Q X Y) {k m : ℕ}
    (α : Q) (x : Fin m → Fin k → X) (y : Fin m → Fin k → Y) :
    (ch.blockUses k).blockProb α x y = ch.blockProb α (flattenBlocks x) (flattenBlocks y) := by
  induction m generalizing α with
  | zero =>
    have h1 : List.ofFn (flattenBlocks x) = [] := by rw [ofFn_flattenBlocks]; simp
    have h2 : List.ofFn (flattenBlocks y) = [] := by rw [ofFn_flattenBlocks]; simp
    rw [blockProb, blockProb, h1, h2]
    simp [outputProbFrom]
  | succ m ih =>
    rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, blockProb_cons, blockProb,
      ofFn_flattenBlocks_succ, ofFn_flattenBlocks_succ,
      ch.outputProbFrom_append _ _ _ _ _ (by simp)]
    simp only [ih, Fin.cons_zero, Fin.tail_cons]
    rfl

/-- **The reference law.** Let one use of the channel carry at most `D`, from each state and for
every law of the input, to a receiver who sees the output and the next state. Then there is a law
`ref` of these two, which depends on the present state alone, such that for every input the mean of
the logarithm of the likelihood ratio of the channel to `ref` is at most `D`: the law that the best
input law gives them, by the conditions of Kuhn and Tucker. -/
private theorem exists_reference [Fintype X] [Nonempty X] (ch : FiniteStateChannel Q X Y) {D : ℝ}
    (hD : ∀ (α : Q) (P : X → ℝ), (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1 →
      mutualInfo (fun w : X × (Q × Y) ↦ P w.1 * ch.prob α w.1 w.2.1 w.2.2) ≤ D) :
    ∃ ref : FiniteStateChannel Q Unit Y,
      (∀ α x β y, 0 < ch.prob α x β y → 0 < ref.prob α () β y) ∧
        ∀ α x, ∑ β, ∑ y, ch.prob α x β y *
          Real.log (ch.prob α x β y / ref.prob α () β y) ≤ D := by
  have h : ∀ α, ∃ r : Q → Y → ℝ, (∀ β y, 0 ≤ r β y) ∧ ∑ β, ∑ y, r β y = 1 ∧
      (∀ x β y, 0 < ch.prob α x β y → 0 < r β y) ∧
        ∀ x, ∑ β, ∑ y, ch.prob α x β y * Real.log (ch.prob α x β y / r β y) ≤ D := fun α ↦ by
    let W : MemorylessChannel X (Q × Y) :=
      { prob := fun x w ↦ ch.prob α x w.1 w.2
        prob_nonneg := fun _ _ ↦ ch.prob_nonneg _ _ _ _
        sum_prob := fun x ↦ by rw [Fintype.sum_prod_type]; exact ch.sum_prob α x }
    obtain ⟨C, hC⟩ := W.exists_isGreatest_inputRates
    obtain ⟨P, hP0, hP1, hPC⟩ := hC.1
    have hCD : C ≤ D := hPC.trans_le (hD α P ⟨hP0, hP1⟩)
    have hk := (W.isGreatest_iff_kkt ⟨hP0, hP1⟩).1 ⟨hC, hPC.symm⟩
    refine ⟨fun β y ↦ W.outputLaw P (β, y), fun β y ↦ sum_nonneg fun x _ ↦
      mul_nonneg (hP0 x) (W.prob_nonneg _ _), ?_, fun x β y hx ↦ ?_, fun x ↦ ?_⟩
    · rw [← Fintype.sum_prod_type' fun β y ↦ W.outputLaw P (β, y)]
      simp only [MemorylessChannel.outputLaw]
      rw [Finset.sum_comm]
      simp_rw [← mul_sum, W.sum_prob, mul_one, hP1]
    · rcases (hP0 x).eq_or_lt with h0 | h0
      · exact ((hk x).2 h0.symm).1 (β, y) hx
      · exact (mul_pos h0 hx).trans_le (single_le_sum (f := fun i ↦ P i * W.prob i (β, y))
          (fun i _ ↦ mul_nonneg (hP0 i) (W.prob_nonneg _ _)) (mem_univ x))
    · rw [← Fintype.sum_prod_type' fun β y ↦ ch.prob α x β y *
        Real.log (ch.prob α x β y / W.outputLaw P (β, y))]
      refine le_trans ?_ hCD
      rcases (hP0 x).eq_or_lt with h0 | h0
      · exact ((hk x).2 h0.symm).2
      · exact ((hk x).1 h0).le
  choose r hr0 hr1 hrpos hrD using h
  exact ⟨⟨fun α _ β y ↦ r α β y, fun α _ β y ↦ hr0 α β y, fun α _ ↦ hr1 α⟩,
    hrpos, hrD⟩

/-- Knowledge of the state after the block adds at most `log |Q|` to what a block carries. -/
private theorem mutualInfo_blockUses_le [DecidableEq Q] [Fintype X] (ch : FiniteStateChannel Q X Y)
    {k : ℕ} (α : Q) {P : (Fin k → X) → ℝ} (hP : (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1) :
    mutualInfo (fun w : (Fin k → X) × (Q × (Fin k → Y)) ↦
        P w.1 * (ch.blockUses k).prob α w.1 w.2.1 w.2.2) ≤
      mutualInfo (fun xy : (Fin k → X) × (Fin k → Y) ↦ P xy.1 * ch.blockProb α xy.1 xy.2) +
        Real.log (Fintype.card Q) := by
  set q : (Fin k → Y) × (Fin k → X) × Q → ℝ :=
    fun w ↦ P w.2.1 * (ch.blockUses k).prob α w.2.1 w.2.2 w.1 with hq
  have hq0 : ∀ w, 0 ≤ q w := fun w ↦ mul_nonneg (hP.1 _) ((ch.blockUses k).prob_nonneg _ _ _ _)
  have hyx : ∀ x y, ∑ β, P x * (ch.blockUses k).prob α x β y = P x * ch.blockProb α x y :=
    fun x y ↦ by
      rw [← mul_sum]
      exact congrArg _ (ch.outputProbFrom_eq_sum_outputProbTo α _ _ (by simp)).symm
  have hq1 : ∑ w, q w = 1 := by
    simp only [hq, Fintype.sum_prod_type, hyx]
    rw [Finset.sum_comm]
    simp_rw [← mul_sum, ch.sum_blockProb, mul_one, hP.2]
  have h1 := condEntropy_sub_entropy_le ⟨hq0, hq1⟩
  have h2 : entropy (fun β : Q ↦ ∑ y, ∑ x, q (y, x, β)) ≤ Real.log (Fintype.card Q) := by
    refine (entropy_le_log_card ⟨fun β ↦ sum_nonneg fun y _ ↦ sum_nonneg fun x _ ↦ hq0 _, ?_⟩).1
    rw [← hq1, Finset.sum_comm, Fintype.sum_prod_type]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_comm, Fintype.sum_prod_type]
  rw [← mutualInfo_comp_equiv (Equiv.refl _) (Equiv.prodComm (Fin k → Y) Q) fun w ↦
    mul_nonneg (hP.1 _) ((ch.blockUses k).prob_nonneg _ _ _ _), mutualInfo, mutualInfo]
  have h3 : marginalFst (fun w : (Fin k → X) × ((Fin k → Y) × Q) ↦
      P w.1 * (ch.blockUses k).prob α w.1 w.2.2 w.2.1) =
      marginalFst fun xy : (Fin k → X) × (Fin k → Y) ↦ P xy.1 * ch.blockProb α xy.1 xy.2 := by
    funext x
    simp only [marginalFst, Fintype.sum_prod_type, hyx]
  have h4 : (fun w : (Fin k → Y) × (Fin k → X) ↦ ∑ β, q (w.1, w.2, β)) =
      swapDist fun xy : (Fin k → X) × (Fin k → Y) ↦ P xy.1 * ch.blockProb α xy.1 xy.2 :=
    funext fun w ↦ hyx w.2 w.1
  rw [h4] at h1
  have h5 : swapDist (fun w : (Fin k → X) × ((Fin k → Y) × Q) ↦
      P w.1 * (ch.blockUses k).prob α w.1 w.2.2 w.2.1) =
      fun w : ((Fin k → Y) × Q) × (Fin k → X) ↦ q (w.1.1, w.2, w.1.2) := rfl
  change entropy (marginalFst fun w : (Fin k → X) × ((Fin k → Y) × Q) ↦
      P w.1 * (ch.blockUses k).prob α w.1 w.2.2 w.2.1) - condEntropy (swapDist
        fun w : (Fin k → X) × ((Fin k → Y) × Q) ↦
          P w.1 * (ch.blockUses k).prob α w.1 w.2.2 w.2.1) ≤ _
  rw [h3, h5]
  linarith

/-- The probability of a correct interpretation of blocks of `n ≤ m k` symbols, as that of the
blocks completed to `m k` symbols, whose last outputs the decoder does not use. -/
private theorem sum_mixBlockProb_eq [DecidableEq Q] [DecidableEq X] [DecidableEq Y]
    (ch : FiniteStateChannel Q X Y) (ρ : Q → ℝ) {n m k : ℕ} (h : n ≤ m * k) (x : Fin n → X)
    (c : Fin m → Fin k → X) (hc : ∀ i, flattenBlocks c (Fin.castLE h i) = x i)
    (g : (Fin n → Y) → Fin n → X) :
    ∑ y with g y = x, ch.mixBlockProb ρ x y =
      ∑ z : Fin m → Fin k → Y with g (fun i ↦ flattenBlocks z (Fin.castLE h i)) = x,
        (ch.blockUses k).mixBlockProb ρ c z := by
  have h1 : ∀ y : Fin n → Y, ch.mixBlockProb ρ x y =
      ∑ z : Fin (m * k) → Y with (fun i ↦ z (Fin.castLE h i)) = y,
        ch.mixBlockProb ρ (flattenBlocks c) z := fun y ↦ by
    simp only [mixBlockProb]
    rw [Finset.sum_comm]
    simp_rw [← mul_sum, ch.sum_blockProb_castLE, hc]
  have h2 : ∀ z : Fin m → Fin k → Y, (ch.blockUses k).mixBlockProb ρ c z =
      ch.mixBlockProb ρ (flattenBlocks c) (flattenBlocks z) := fun z ↦ by
    simp only [mixBlockProb, blockProb_blockUses]
  simp only [h1, h2, sum_filter]
  rw [sum_comp_flattenBlocks fun z : Fin (m * k) → Y ↦
    if (g fun i ↦ z (Fin.castLE h i)) = x then ch.mixBlockProb ρ (flattenBlocks c) z else 0]
  calc _ = ∑ y : Fin n → Y, ∑ z : Fin (m * k) → Y, if (fun i ↦ z (Fin.castLE h i)) = y then
          (if g y = x then ch.mixBlockProb ρ (flattenBlocks c) z else 0) else 0 := by
        refine sum_congr rfl fun y _ ↦ ?_
        split_ifs with hy
        · rfl
        · simp
    _ = _ := by
        rw [Finset.sum_comm]
        exact sum_congr rfl fun z _ ↦ by simp

variable [Fintype X] [DecidableEq Q] [DecidableEq X]

/-- **The bound for large `n`.** With the hypothesis of
`FiniteStateChannel.limsup_log_maxReliableSignalsFrom_le`, for every `δ > 0` and large `n`,
`N(n, q) ≤ 2 (1 - q)⁻¹ e^{(n / k + 1) (D + log |Q| + 2 δ)}`. -/
private theorem eventually_maxReliableSignalsFrom_le [Nonempty X] (ch : FiniteStateChannel Q X Y)
    {ρ : Q → ℝ} (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) {k : ℕ} (hk : 0 < k) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ (α : Q) (P : (Fin k → X) → ℝ), (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1 →
      mutualInfo (fun xy : (Fin k → X) × (Fin k → Y) ↦ P xy.1 * ch.blockProb α xy.1 xy.2) ≤ D)
    {q : ℝ} (hq : q < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (ch.maxReliableSignalsFrom ρ n q : ℝ) ≤ 2 / (1 - q) *
      Real.exp ((n / k + 1) * (D + Real.log (Fintype.card Q) + 2 * δ)) := by
  classical
  set B := D + Real.log (Fintype.card Q) with hB
  have hB0 : 0 ≤ B := add_nonneg hD0 (Real.log_natCast_nonneg _)
  have hq1 : 0 < 1 - q := by linarith
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨ref, hpos, href⟩ := (ch.blockUses k).exists_reference (D := B) fun α P hP ↦
    (ch.mutualInfo_blockUses_le α hP).trans (add_le_add_left (hD α P hP) _)
  -- the order `t` of the exponential moment
  obtain ⟨t, ht0, ht⟩ : ∃ t > 0, ∀ (α : Q) (x : Fin k → X),
      ∑ β, ∑ y, (ch.blockUses k).prob α x β y *
        Real.exp (t * Real.log ((ch.blockUses k).prob α x β y / ref.prob α () β y)) ≤
          Real.exp (t * (B + δ)) := by
    have h : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ (α : Q) (x : Fin k → X),
        ∑ β, ∑ y, (ch.blockUses k).prob α x β y *
          Real.exp (t * Real.log ((ch.blockUses k).prob α x β y / ref.prob α () β y)) ≤
            Real.exp (t * (B + δ)) := by
      refine eventually_all.2 fun α ↦ eventually_all.2 fun x ↦ ?_
      have h1 := eventually_sum_mul_exp_le (J := Q × (Fin k → Y)) (D := B)
        (w := fun w ↦ (ch.blockUses k).prob α x w.1 w.2)
        (ℓ := fun w ↦ Real.log ((ch.blockUses k).prob α x w.1 w.2 / ref.prob α () w.1 w.2))
        (by rw [Fintype.sum_prod_type]; exact (ch.blockUses k).sum_prob α x) hδ
        (by rw [Fintype.sum_prod_type]; exact href α x)
      simpa only [Fintype.sum_prod_type] using h1
    obtain ⟨t, ht, ht0⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨t, ht0, ht⟩
  have hsmall : ∀ᶠ n : ℕ in atTop, Real.exp (-(t * δ / k * n)) < (1 - q) / 2 := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.exp (-(t * δ / k * n))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
    exact h1.eventually (gt_mem_nhds (half_pos hq1))
  filter_upwards [hsmall] with n hn
  set m := n / k + 1 with hm
  have hnm : n ≤ m * k := by
    have := Nat.lt_div_mul_add hk (a := n)
    rw [hm, Nat.add_mul, one_mul]
    omega
  have hm1 : (n : ℝ) / k ≤ m := by
    rw [div_le_iff₀ hk']
    exact_mod_cast hnm
  have hm2 : (m : ℝ) ≤ n / k + 1 := by
    rw [hm]
    push_cast
    exact add_le_add_left Nat.cast_div_le _
  have hbound : ∀ M ∈ {M | ∃ (S : Finset (Fin n → X)) (g : (Fin n → Y) → Fin n → X),
      S.card = M ∧ ch.IsMLDecoderFrom ρ S g ∧ ch.decodingErrorProbFrom ρ S g ≤ q},
      (M : ℝ) ≤ 2 / (1 - q) * Real.exp ((n / k + 1) * (B + 2 * δ)) := by
    rintro M ⟨S, g, rfl, -, herr⟩
    rcases (Nat.cast_nonneg (α := ℝ) #S).eq_or_lt with h0 | hK
    · rw [← h0]
      positivity
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have hc : ∀ x : Fin n → X, ∃ c : Fin m → Fin k → X,
        ∀ i, flattenBlocks c (Fin.castLE hnm i) = x i := fun x ↦ by
      refine ⟨(flattenEquiv X m k).symm fun i ↦ if h : (i : ℕ) < n then x ⟨i, h⟩ else x₀,
        fun i ↦ ?_⟩
      rw [← flattenEquiv_apply, Equiv.apply_symm_apply]
      simp
    choose c hc using hc
    have h1 := (ch.blockUses k).sum_mixBlockProb_le ref hpos ht0.le (Real.exp_pos _).le ht hρ S c
      (fun z ↦ g fun i ↦ flattenBlocks z (Fin.castLE hnm i)) (m * (B + 2 * δ))
    have h2 : Real.exp (-(t * (m * (B + 2 * δ)))) * Real.exp (t * (B + δ)) ^ m ≤ (1 - q) / 2 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      refine le_trans (Real.exp_le_exp.2 ?_) hn.le
      have : t * δ / k * n = t * δ * (n / k) := by ring
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_left hm1 (mul_pos ht0 hδ).le]
    have h3 := mul_le_mul_of_nonneg_left h2 hK.le
    have h4 : Real.exp (m * (B + 2 * δ)) ≤ Real.exp ((n / k + 1) * (B + 2 * δ)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hm2 (by positivity))
    simp only [decodingErrorProbFrom, fun x ↦ ch.sum_mixBlockProb_eq ρ hnm x (c x) (hc x) g] at herr
    rw [sub_le_comm, le_div_iff₀ hK] at herr
    rw [div_mul_eq_mul_div, le_div_iff₀ hq1]
    linarith
  have hbdd : BddAbove {M | ∃ (S : Finset (Fin n → X)) (g : (Fin n → Y) → Fin n → X),
      S.card = M ∧ ch.IsMLDecoderFrom ρ S g ∧ ch.decodingErrorProbFrom ρ S g ≤ q} := by
    refine ⟨Fintype.card (Fin n → X), ?_⟩
    rintro M ⟨S, g, rfl, -⟩
    exact card_le_univ S
  by_cases hne : {M | ∃ (S : Finset (Fin n → X)) (g : (Fin n → Y) → Fin n → X),
      S.card = M ∧ ch.IsMLDecoderFrom ρ S g ∧ ch.decodingErrorProbFrom ρ S g ≤ q}.Nonempty
  · exact hbound _ (Nat.sSup_mem hne hbdd)
  · rw [maxReliableSignalsFrom, Set.not_nonempty_iff_eq_empty.1 hne, csSup_empty]
    simp only [bot_eq_zero', Nat.cast_zero]
    positivity

/-- **The strong converse for a finite-state channel.** Let `D` bound the mutual information of `k`
inputs and `k` outputs, for every law of the inputs and from every initial state of the channel.
Then, for every `q < 1` and every law `ρ` of the initial state, the numbers `N(n, q)` of signals of
`n` symbols that can be used with a probability of error at most `q` satisfy
`limsup log N(n, q) / n ≤ (D + log |Q|) / k`. The probability of the received blocks is compared
with a law that follows the states at the ends of the blocks of `k` symbols and does not depend on
the signal; `log |Q|` is what these states can add. -/
theorem limsup_log_maxReliableSignalsFrom_le [Nonempty X] (ch : FiniteStateChannel Q X Y)
    {ρ : Q → ℝ} (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) {k : ℕ} (hk : 0 < k) {D : ℝ}
    (hD : ∀ (α : Q) (P : (Fin k → X) → ℝ), (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1 →
      mutualInfo (fun xy : (Fin k → X) × (Fin k → Y) ↦ P xy.1 * ch.blockProb α xy.1 xy.2) ≤ D)
    {q : ℝ} (hq : q < 1) :
    limsup (fun n : ℕ ↦ Real.log (ch.maxReliableSignalsFrom ρ n q) / n) atTop ≤
      (D + Real.log (Fintype.card Q)) / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hq1 : 0 < 1 - q := by linarith
  obtain ⟨α₀, -, -⟩ := exists_ne_zero_of_sum_ne_zero (hρ.2.trans_ne one_ne_zero)
  have hD0 : 0 ≤ D := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have hP : (∀ x : Fin k → X, 0 ≤ (Pi.single (fun _ ↦ x₀) 1 : (Fin k → X) → ℝ) x) ∧
        ∑ x, (Pi.single (fun _ ↦ x₀) 1 : (Fin k → X) → ℝ) x = 1 :=
      ⟨fun x ↦ by simp only [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩
    refine (mutualInfo_nonneg ⟨fun xy ↦ mul_nonneg (hP.1 _) (ch.blockProb_nonneg _ _ _), ?_⟩).trans
      (hD α₀ _ hP)
    rw [Fintype.sum_prod_type]
    simp_rw [← mul_sum, ch.sum_blockProb, mul_one, hP.2]
  set B := D + Real.log (Fintype.card Q) with hB
  have hB0 : 0 ≤ B := add_nonneg hD0 (Real.log_natCast_nonneg _)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ := ε * k / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  set c := Real.log (2 / (1 - q) + 1) + (B + 2 * δ) with hc
  have hlim : Tendsto (fun n : ℕ ↦ (B + 2 * δ) / k + c * (1 / n)) atTop (𝓝 ((B + 2 * δ) / k)) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat.const_mul c).const_add ((B + 2 * δ) / k)
  have hev : ∀ᶠ n : ℕ in atTop, Real.log (ch.maxReliableSignalsFrom ρ n q) / n ≤
      (B + 2 * δ) / k + c * (1 / n) := by
    filter_upwards [ch.eventually_maxReliableSignalsFrom_le hρ hk hD0 hD hq hδ0,
      eventually_gt_atTop 0] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have h1 : (0 : ℝ) < 2 / (1 - q) := by positivity
    have h2 : Real.log (ch.maxReliableSignalsFrom ρ n q) ≤
        Real.log (2 / (1 - q) + 1) + (n / k + 1) * (B + 2 * δ) := by
      rcases (Nat.cast_nonneg (α := ℝ) (ch.maxReliableSignalsFrom ρ n q)).eq_or_lt with h | h
      · rw [← h, Real.log_zero]
        have := Real.log_nonneg (show 1 ≤ 2 / (1 - q) + 1 by linarith)
        positivity
      · rw [← Real.log_exp ((n / k + 1) * (B + 2 * δ)), ← Real.log_mul (by positivity)
          (Real.exp_pos _).ne']
        refine Real.log_le_log h (hn.trans ?_)
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    rw [div_le_iff₀ hn']
    refine h2.trans_eq ?_
    rw [hc]
    field_simp
    ring
  have h3 := limsup_le_limsup hev (isCoboundedUnder_le_of_le atTop fun n ↦
    div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg n)) hlim.isBoundedUnder_le
  rw [hlim.limsup_eq] at h3
  refine h3.trans_eq ?_
  rw [hδ]
  field_simp

section IndependentBlocks

omit [Fintype Y] [DecidableEq Q] in
/-- The source that emits blocks of `n + 1` letters of law `P`, independent of one another. -/
private noncomputable def blockKernel {n : ℕ} (P : (Fin (n + 1) → X) → ℝ)
    (hP : (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1) :
    HMMKernel (Unit × (Fin (n + 1) → X) × Fin (n + 1)) X :=
  HMMKernel.unblock (V := Unit)
    { prob := fun _ w _ ↦ P w
      prob_nonneg := fun _ w _ ↦ hP.1 w
      sum_prob := fun _ ↦ by simpa using hP.2 }

/-- The law of the first state of `blockKernel`: a block of law `P`, at its first letter. -/
private noncomputable def blockInit {n : ℕ} (P : (Fin (n + 1) → X) → ℝ) :
    Unit × (Fin (n + 1) → X) × Fin (n + 1) → ℝ :=
  fun z ↦ if z.2.2 = 0 then P z.2.1 else 0

omit [DecidableEq X] in
private theorem blockInit_isProb {n : ℕ} {P : (Fin (n + 1) → X) → ℝ}
    (hP : (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1) :
    (∀ z, 0 ≤ blockInit P z) ∧ ∑ z, blockInit P z = 1 := by
  refine ⟨fun z ↦ ?_, ?_⟩
  · rw [blockInit]
    split_ifs
    exacts [hP.1 _, le_rfl]
  · simp [blockInit, Fintype.sum_prod_type, hP.2]

/-- The probability that `blockKernel` emits first the block `u`, then the letters `l`. -/
private theorem sum_blockInit_mul_emitFrom {n : ℕ} {P : (Fin (n + 1) → X) → ℝ}
    (hP : (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1) (u : Fin (n + 1) → X) (l : List X) :
    ∑ z, blockInit P z * (blockKernel P hP).emitFrom z (List.ofFn u ++ l) =
      P u * ∑ z, blockInit P z * (blockKernel P hP).emitFrom z l := by
  have h : ∀ l : List X, ∑ z, blockInit P z * (blockKernel P hP).emitFrom z l =
      ∑ x, P x * (blockKernel P hP).emitFrom ((), x, 0) l := fun l ↦ by
    simp [blockInit, Fintype.sum_prod_type]
  rw [h, h]
  simp only [blockKernel, HMMKernel.emitFrom_unblock_zero]
  simp

/-- **A block law that is good from every initial state.** If a law `P` of blocks of `n + 1` inputs
gives a mutual information at least `d` from every law of the initial state, then
`d ≤ (n + 1) C`: independent blocks of law `P` form a source whose rate is at least
`d / (n + 1)`. -/
private theorem le_mul_of_forall_le_mutualInfo (ch : FiniteStateChannel Q X Y) {ρ : Q → ℝ}
    (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) {C : ℝ} (hC : ch.IsCapacityFromAll ρ C) {n : ℕ}
    {P : (Fin (n + 1) → X) → ℝ} (hP : (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1) {d : ℝ}
    (hd : ∀ ρ' : Q → ℝ, (∀ α, 0 ≤ ρ' α) ∧ ∑ α, ρ' α = 1 →
      d ≤ mutualInfo fun xy : (Fin (n + 1) → X) × (Fin (n + 1) → Y) ↦
        P xy.1 * ∑ α, ρ' α * ch.blockProb α xy.1 xy.2) :
    d ≤ (n + 1) * C := by
  set K := blockKernel P hP
  set μ := blockInit P
  have hμ := blockInit_isProb hP
  have hlaw := K.law_isProb hμ
  have hJ : ∀ (ρ' : Q → ℝ) (N : ℕ), ch.jointLawFS K.toSource μ ρ' N = fun xy ↦
      K.law μ N xy.1 * ∑ α, ρ' α * ch.blockProb α xy.1 xy.2 := fun ρ' N ↦ by
    funext xy
    rw [jointLawFS, HMMKernel.letterLaw_toSource]
  have hblocks : ∀ (b : ℕ) (ρ' : Q → ℝ), (∀ α, 0 ≤ ρ' α) ∧ ∑ α, ρ' α = 1 →
      b * d ≤ mutualInfo (ch.jointLawFS K.toSource μ ρ' (b * (n + 1))) := by
    intro b
    induction b with
    | zero =>
      intro ρ' hρ'
      rw [Nat.cast_zero, zero_mul]
      exact mutualInfo_nonneg (ch.jointLawFS_isProb K.toSource hμ hρ' _)
    | succ b ih =>
      intro ρ' hρ'
      rw [show (b + 1) * (n + 1) = (n + 1) + b * (n + 1) by ring]
      have h := ch.mutualInfo_append_ge (N := n + 1) (n := b * (n + 1)) hP
        (P₂ := K.law μ (b * (n + 1))) (hlaw _) (P := K.law μ ((n + 1) + b * (n + 1)))
        (fun x₁ x₂ ↦ by
          rw [HMMKernel.law, List.ofFn_fin_append]
          exact sum_blockInit_mul_emitFrom hP x₁ _) (d := b * d) (fun ρ'' hρ'' ↦ by
          rw [← hJ]
          exact ih ρ'' hρ'') hρ'
      have h1 := hd ρ' hρ'
      rw [hJ]
      push_cast
      linarith
  have hle := hC.1 (ch.limsup_mem_ratesAll K.toSource hμ ρ)
  have hn : (0 : ℝ) < n + 1 := by positivity
  rw [← div_le_iff₀' hn]
  refine le_trans (le_limsup_of_frequently_le (frequently_atTop.2 fun a ↦
    ⟨(a + 1) * (n + 1), by nlinarith, ?_⟩) (isBoundedUnder_of ⟨Real.log (Fintype.card X), fun N ↦
      mutualInfo_div_le_log_card (ch.jointLawFS_isProb K.toSource hμ hρ N)⟩)) hle
  have h := hblocks (a + 1) ρ hρ
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) h
  push_cast
  field_simp

omit [Fintype Y] [Fintype X] [DecidableEq Q] [DecidableEq X] in
private theorem indepLaw_isProb {S : Type*} [Fintype S] {μ : S → ℝ} {ρ : Q → ℝ}
    (hμ : (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1) (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) :
    (∀ z, 0 ≤ indepLaw μ ρ z) ∧ ∑ z, indepLaw μ ρ z = 1 := by
  refine ⟨fun z ↦ mul_nonneg (hμ.1 _) (hρ.1 _), ?_⟩
  simp [indepLaw, Fintype.sum_prod_type, ← mul_sum, hρ.2, hμ.2]

omit [DecidableEq X] in
/-- If the laws of the state after `t` inputs, whatever these are, differ by at most `δ` from one
initial state to another, the laws of the pair (state of the source, state of the channel) at time
`t`, from two laws of the initial state of the channel, differ by at most `2 |Q| δ` in total. -/
private theorem sum_abs_vecMul_feedKernel_sub_le {S : Type*} [Fintype S] [DecidableEq S]
    (ch : FiniteStateChannel Q X Y) (K : HMMKernel S X) {μ : S → ℝ}
    (hμ : (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1) {ρ ρ' : Q → ℝ} (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1)
    (hρ' : (∀ α, 0 ≤ ρ' α) ∧ ∑ α, ρ' α = 1) {t : ℕ} {δ : ℝ}
    (h : ∀ (w : Fin t → X) (α α' β : Q),
      |ch.stateProbFrom α (List.ofFn w) β - ch.stateProbFrom α' (List.ofFn w) β| ≤ δ) :
    ∑ z, |Matrix.vecMul (indepLaw μ ρ) ((ch.feedKernel K).stateMatrix ^ t) z -
      Matrix.vecMul (indepLaw μ ρ') ((ch.feedKernel K).stateMatrix ^ t) z| ≤
        Fintype.card Q * (2 * δ) := by
  obtain ⟨α₀, -, -⟩ := exists_ne_zero_of_sum_ne_zero (hρ.2.trans_ne one_ne_zero)
  have hone : ∀ η : Q → ℝ, (∀ α, 0 ≤ η α) ∧ ∑ α, η α = 1 → ∀ (w : Fin t → X) (β : Q),
      |∑ α, η α * ch.stateProbFrom α (List.ofFn w) β - ch.stateProbFrom α₀ (List.ofFn w) β| ≤ δ :=
    fun η hη w β ↦ by
      have h1 : ∑ α, η α * ch.stateProbFrom α (List.ofFn w) β -
          ch.stateProbFrom α₀ (List.ofFn w) β = ∑ α, η α *
            (ch.stateProbFrom α (List.ofFn w) β - ch.stateProbFrom α₀ (List.ofFn w) β) := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, hη.2, one_mul]
      rw [h1]
      calc _ ≤ ∑ α, η α * δ := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun α _ ↦ by
            rw [abs_mul, abs_of_nonneg (hη.1 α)]
            exact mul_le_mul_of_nonneg_left (h w α α₀ β) (hη.1 α))
        _ = δ := by rw [← sum_mul, hη.2, one_mul]
  have hvec : ∀ (η : Q → ℝ) (z' : S × Q),
      Matrix.vecMul (indepLaw μ η) ((ch.feedKernel K).stateMatrix ^ t) z' =
        ∑ s, ∑ w : Fin t → X, μ s * K.emitTo s (List.ofFn w) z'.1 *
          ∑ α, η α * ch.stateProbFrom α (List.ofFn w) z'.2 := by
    intro η z'
    simp only [Matrix.vecMul, dotProduct, indepLaw, feedKernel_stateMatrix_pow,
      Fintype.sum_prod_type]
    refine sum_congr rfl fun s _ ↦ ?_
    simp only [mul_sum]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun w _ ↦ sum_congr rfl fun α _ ↦ by ring
  have hz : ∀ z' : S × Q,
      |Matrix.vecMul (indepLaw μ ρ) ((ch.feedKernel K).stateMatrix ^ t) z' -
        Matrix.vecMul (indepLaw μ ρ') ((ch.feedKernel K).stateMatrix ^ t) z'| ≤
        ∑ s, ∑ w : Fin t → X, μ s * K.emitTo s (List.ofFn w) z'.1 * (2 * δ) := by
    intro z'
    rw [hvec, hvec, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ ↦ ?_)
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ ↦ ?_)
    have h0 := mul_nonneg (hμ.1 s) (K.emitTo_nonneg s (List.ofFn w) z'.1)
    rw [← mul_sub, abs_mul, abs_of_nonneg h0]
    refine mul_le_mul_of_nonneg_left ?_ h0
    have h1 := hone ρ hρ w z'.2
    have h2 := hone ρ' hρ' w z'.2
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  refine (sum_le_sum fun z' _ ↦ hz z').trans_eq ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  calc _ = ∑ _β : Q, 2 * δ := by
        refine sum_congr rfl fun β _ ↦ ?_
        rw [Finset.sum_comm]
        calc _ = ∑ s, μ s * (2 * δ) := by
              refine sum_congr rfl fun s _ ↦ ?_
              rw [Finset.sum_comm]
              simp_rw [← sum_mul, ← mul_sum]
              simp_rw [← K.emitFrom_eq_sum_emitTo, K.sum_emitFrom, mul_one]
          _ = 2 * δ := by rw [← sum_mul, hμ.2, one_mul]
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- **The initial state of an indecomposable channel has no effect on what a long block carries,
uniformly in the law of the block.** For every `ε > 0` and large `N`, the mutual informations of
`N` inputs and `N` outputs, from two laws of the initial state, differ by at most `ε N`, for every
law of the inputs. -/
private theorem IsIndecomposable.exists_forall_abs_mutualInfo_sub_le {ch : FiniteStateChannel Q X Y}
    (hch : ch.IsIndecomposable) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ P : (Fin N → X) → ℝ, (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1 →
      ∀ ρ ρ' : Q → ℝ, (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1 → (∀ α, 0 ≤ ρ' α) ∧ ∑ α, ρ' α = 1 →
        |mutualInfo (fun xy : (Fin N → X) × (Fin N → Y) ↦
            P xy.1 * ∑ α, ρ α * ch.blockProb α xy.1 xy.2) -
          mutualInfo (fun xy : (Fin N → X) × (Fin N → Y) ↦
            P xy.1 * ∑ α, ρ' α * ch.blockProb α xy.1 xy.2)| ≤ ε * N := by
  set A := Real.log (Fintype.card X) + Real.log (Fintype.card Y) +
    Real.log (Fintype.card (X × Y)) with hA
  have hA0 : 0 ≤ A := add_nonneg (add_nonneg (Real.log_natCast_nonneg _)
    (Real.log_natCast_nonneg _)) (Real.log_natCast_nonneg _)
  set c : ℝ := (Fintype.card Q : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  set δ := ε / (4 * (c * A + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨t, ht⟩ := hch δ hδ0
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge ((2 * t * A + 3 * Real.log 2) / (ε / 2))
  refine ⟨max N₀ 1, fun N hN P hP ρ ρ' hρ hρ' ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.one_le_iff_ne_zero.1 ((le_max_right _ _).trans hN))
  set K := blockKernel P hP
  set μ := blockInit P
  have hμ := blockInit_isProb hP
  have hpair : ∀ η : Q → ℝ, (ch.feedKernel K).pairLaw (indepLaw μ η) (n + 1) =
      fun xy ↦ P xy.1 * ∑ α, η α * ch.blockProb α xy.1 xy.2 := fun η ↦ by
    have h0 := ch.jointLawFS_eq_pairLaw K.toSource μ η (n + 1)
    rw [K.toSource_hmmKernel] at h0
    rw [← h0]
    funext xy
    have h1 := sum_blockInit_mul_emitFrom hP xy.1 []
    simp only [List.append_nil, HMMKernel.emitFrom, mul_one, hμ.2] at h1
    rw [jointLawFS, HMMKernel.letterLaw_toSource, HMMKernel.law, h1]
  have h1 := (ch.feedKernel K).abs_mutualInfo_pairLaw_sub_le (indepLaw_isProb hμ hρ)
    (indepLaw_isProb hμ hρ') t (n + 1)
  rw [hpair, hpair, ← hA] at h1
  have h2 := ch.sum_abs_vecMul_feedKernel_sub_le K hμ hρ hρ' fun w α α' β ↦ ht t le_rfl w α α' β
  refine h1.trans ?_
  set D := ∑ z, |Matrix.vecMul (indepLaw μ ρ) ((ch.feedKernel K).stateMatrix ^ t) z -
    Matrix.vecMul (indepLaw μ ρ') ((ch.feedKernel K).stateMatrix ^ t) z|
  have h3 : 2 * t * A + 3 * Real.log 2 ≤ ε / 2 * ((n + 1 : ℕ) : ℝ) := by
    have h4 : (N₀ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (le_max_left _ _).trans hN
    have := hN₀.trans h4
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have h4 : D * A ≤ ε / 2 := by
    calc D * A ≤ c * (2 * δ) * A := mul_le_mul_of_nonneg_right h2 hA0
      _ = ε / 2 * (c * A / (c * A + 1)) := by rw [hδ]; field_simp; ring
      _ ≤ ε / 2 * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_one (by positivity)]
        linarith
      _ = ε / 2 := mul_one _
  have h5 : D * A * ((n + 1 : ℕ) : ℝ) ≤ ε / 2 * ((n + 1 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg _)
  nlinarith

/-- **What a long block carries from any state.** Let `C` be the capacity of an indecomposable
channel. For every `ε > 0` and large `N`, the mutual information of `N` inputs and `N` outputs is at
most `N (C + ε)`, for every law of the inputs and from every initial state: a block law that
carries more from one state carries almost as much from all of them, and independent blocks with
this law would have a rate above `C`. -/
theorem IsIndecomposable.exists_forall_mutualInfo_le {ch : FiniteStateChannel Q X Y}
    (hch : ch.IsIndecomposable) {ρ : Q → ℝ} (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) {C : ℝ}
    (hC : ch.IsCapacityFromAll ρ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (α : Q) (P : (Fin N → X) → ℝ), (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1 →
      mutualInfo (fun xy : (Fin N → X) × (Fin N → Y) ↦ P xy.1 * ch.blockProb α xy.1 xy.2) ≤
        N * (C + ε) := by
  obtain ⟨N₀, hN₀⟩ := hch.exists_forall_abs_mutualInfo_sub_le hε
  refine ⟨max N₀ 1, fun N hN α P hP ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.one_le_iff_ne_zero.1 ((le_max_right _ _).trans hN))
  have hα : (∀ β, 0 ≤ (Pi.single α 1 : Q → ℝ) β) ∧ ∑ β, (Pi.single α 1 : Q → ℝ) β = 1 :=
    ⟨fun β ↦ by simp only [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩
  have h1 : (fun xy : (Fin (n + 1) → X) × (Fin (n + 1) → Y) ↦ P xy.1 * ch.blockProb α xy.1 xy.2) =
      fun xy ↦ P xy.1 * ∑ β, (Pi.single α 1 : Q → ℝ) β * ch.blockProb β xy.1 xy.2 := by
    funext xy
    simp [Pi.single_apply]
  have h2 := ch.le_mul_of_forall_le_mutualInfo hρ hC hP (d := mutualInfo
    (fun xy : (Fin (n + 1) → X) × (Fin (n + 1) → Y) ↦ P xy.1 * ch.blockProb α xy.1 xy.2) -
      ε * ((n + 1 : ℕ) : ℝ)) fun ρ' hρ' ↦ by
    have h := hN₀ (n + 1) ((le_max_left _ _).trans hN) P hP _ ρ' hα hρ'
    rw [← h1] at h
    linarith [(abs_le.1 h).2]
  push_cast at h2 ⊢
  linarith

end IndependentBlocks

/-- **The number of reliably distinguishable signals of an indecomposable channel.** For an
indecomposable channel of capacity `C`, every law `ρ` of its initial state and `0 < q < 1`,
`log N(n, q) / n` tends to `C` (Shannon 1948, Theorem 12). The lower bound is that of random coding
(`FiniteStateChannel.le_liminf_log_maxReliableSignalsFrom`), the upper bound the strong converse
(`FiniteStateChannel.limsup_log_maxReliableSignalsFrom_le`) for longer and longer blocks. -/
theorem IsIndecomposable.tendsto_log_maxReliableSignalsFrom {ch : FiniteStateChannel Q X Y}
    (hch : ch.IsIndecomposable) {ρ : Q → ℝ} (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) {C : ℝ}
    (hC : ch.IsCapacityFrom ρ C) {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    Tendsto (fun n : ℕ ↦ Real.log (ch.maxReliableSignalsFrom ρ n q) / n) atTop (𝓝 C) := by
  have hCA := (IsIndecomposable.isCapacityFromAll_iff ch hch hρ).2 hC
  -- a channel without inputs has no source, and no capacity
  have : Nonempty X := by
    by_contra hX
    rw [not_nonempty_iff] at hX
    have h : C ≤ C - 1 := hC.2 (by
      rintro R ⟨n, src, π, hπ, -⟩
      obtain ⟨s, -, -⟩ := exists_ne_zero_of_sum_ne_zero (hπ.2.1.trans_ne one_ne_zero)
      simpa using src.sum_prob s)
    linarith
  have hup : ∀ n : ℕ, Real.log (ch.maxReliableSignalsFrom ρ n q) / n ≤
      Real.log (Fintype.card X) := fun n ↦ by
    have h : ch.maxReliableSignalsFrom ρ n q ≤ Fintype.card X ^ n := by
      refine csSup_le' ?_
      rintro M ⟨S, g, rfl, -⟩
      simpa using card_le_univ S
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using Real.log_natCast_nonneg _
    rw [div_le_iff₀ (by exact_mod_cast hn), mul_comm, ← Real.log_pow, ← Nat.cast_pow]
    rcases Nat.eq_zero_or_pos (ch.maxReliableSignalsFrom ρ n q) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast h)
  refine tendsto_of_le_liminf_of_limsup_le
    (ch.le_liminf_log_maxReliableSignalsFrom hρ
      (IsIndecomposable.hasNearCapacitySources ch hch hρ hCA) hq₀ hq₁)
    (le_of_forall_pos_le_add fun ε hε ↦ ?_) (isBoundedUnder_of ⟨_, hup⟩)
    (isBoundedUnder_of ⟨0, fun n ↦ div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg n)⟩)
  obtain ⟨N₀, hN₀⟩ := hch.exists_forall_mutualInfo_le hρ hCA (half_pos hε)
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (Real.log (Fintype.card Q) / (ε / 2))
  set k := max (max N₀ N₁) 1 with hk
  have hk0 : 0 < k := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
  refine (ch.limsup_log_maxReliableSignalsFrom_le hρ hk0
    (hN₀ k ((le_max_left _ _).trans (le_max_left _ _))) hq₁).trans ?_
  have h1 : (N₁ : ℝ) ≤ k := by exact_mod_cast (le_max_right N₀ N₁).trans (le_max_left _ 1)
  have h2 := hN₁.trans h1
  rw [div_le_iff₀ (half_pos hε)] at h2
  rw [div_le_iff₀ hk']
  nlinarith

end FiniteStateChannel

end InformationTheory
