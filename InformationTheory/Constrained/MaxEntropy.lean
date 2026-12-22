module

public import InformationTheory.Coding.WordSums
public import InformationTheory.Constrained.SignalEntropy
public import MarkovChains.Stationary.Basic
public import InformationTheory.Constrained.Basic
public import InformationTheory.Entropy.Basic
public import MarkovChains.Basic

/-! # The sources of maximal entropy on a channel with constraints

Assigning to the lines of a channel with constraints probabilities `p q a` (in the state `q`, a
probability on the symbols allowed there) makes it a source; with a stationary law `P` of its
states, its entropy per unit time is the entropy per symbol `∑ Pᵢ H(pᵢ)` divided by the mean
duration of a symbol `∑ Pᵢ ∑ₐ pᵢ(a) dur a`. This entropy is at most the capacity `C`. With `W = e^C`
and a positive vector `B` with `Bᵢ = ∑ Bⱼ W^{-dur a}` (over the symbols `a` allowed in `i`, leading
to `j`), the assignment `pᵢ(a) = (Bⱼ / Bᵢ) W^{-dur a}` attains it (Shannon 1948).

## Main definitions

* `ConstrainedChannel.IsLineProb p`: `p` is an assignment of probabilities to the lines.
* `ConstrainedChannel.lineStateMatrix p`: the transition matrix of the states under `p`.
* `ConstrainedChannel.entropyPerTime p P`: the entropy per unit time.
* `ConstrainedChannel.maxEntropicProb W B`: the assignment `(Bⱼ / Bᵢ) W^{-dur a}`.
* `ConstrainedChannel.lineSource hp`: the unifilar source given by the assignment `p`.

## Main results

* `ConstrainedChannel.isLineProb_maxEntropicProb`,
  `ConstrainedChannel.entropyPerTime_maxEntropicProb`: the assignment is a source of entropy `C` per
  unit time.
* `ConstrainedChannel.entropyPerTime_le`: no source on the channel exceeds `C`.
* `ConstrainedChannel.isGreatest_entropyPerTime`: `C` is the largest entropy per unit time of a
  source on the channel.
* `ConstrainedChannel.exists_pos_maxEntropicVector`,
  `ConstrainedChannel.exists_pos_maxEntropicCovector`: for a strongly connected graph, the vectors
  `B` and `γ` exist.
* `ConstrainedChannel.isStationary_maxEntropicProb`: the stationary law `Pᵢ = Bᵢ γᵢ`.
* `ConstrainedChannel.eq_maxEntropicProb_of_entropyPerTime_eq`: for a strongly connected graph, the
  source of maximal entropy is unique.
-/

@[expose] public section

open Finset

namespace InformationTheory

namespace ConstrainedChannel

variable {Q A : Type*} [Fintype Q] [Fintype A] [DecidableEq Q] (ch : ConstrainedChannel Q A)

/-- `p` assigns probabilities to the lines of the channel: in each state, a probability on the
symbols, zero on those not allowed there. -/
def IsLineProb (p : Q → A → ℝ) : Prop :=
  (∀ q a, 0 ≤ p q a) ∧ (∀ q a, ch.next q a = none → p q a = 0) ∧ ∀ q, ∑ a, p q a = 1

/-- The transition matrix of the states of the channel when the symbols are chosen with the
probabilities `p`. -/
noncomputable def lineStateMatrix (p : Q → A → ℝ) : Matrix Q Q ℝ :=
  fun i j ↦ ∑ a with ch.next i a = some j, p i a

/-- The entropy per unit time of the source given by `p`, with the law `P` of its states: the
entropy per symbol `∑ Pᵢ H(pᵢ)` divided by the mean duration of a symbol `∑ Pᵢ ∑ₐ pᵢ(a) dur a`. -/
noncomputable def entropyPerTime (p : Q → A → ℝ) (P : Q → ℝ) : ℝ :=
  (∑ i, P i * entropy (p i)) / ∑ i, P i * ∑ a, p i a * ch.dur a

/-- The assignment `pᵢ(a) = (Bⱼ / Bᵢ) W^{-dur a}` for a symbol `a` allowed in `i` and leading to
`j`, and zero for a symbol not allowed in `i`. -/
noncomputable def maxEntropicProb (W : ℝ) (B : Q → ℝ) (i : Q) (a : A) : ℝ :=
  ∑ j with ch.next i a = some j, B j / B i * W ^ (-ch.dur a)

section Rows

variable {W : ℝ} {B : Q → ℝ}

omit [Fintype A] in
theorem maxEntropicProb_of_eq_some {i j : Q} {a : A} (h : ch.next i a = some j) :
    ch.maxEntropicProb W B i a = B j / B i * W ^ (-ch.dur a) := by
  simp [maxEntropicProb, h, Finset.filter_eq]

omit [Fintype A] in
theorem maxEntropicProb_of_eq_none {i : Q} {a : A} (h : ch.next i a = none) :
    ch.maxEntropicProb W B i a = 0 := by
  simp [maxEntropicProb, h]

omit [Fintype A] in
private theorem maxEntropicProb_nonneg (hW : 0 ≤ W) (hB : ∀ i, 0 ≤ B i) (i : Q) (a : A) :
    0 ≤ ch.maxEntropicProb W B i a :=
  sum_nonneg fun j _ ↦ mul_nonneg (div_nonneg (hB j) (hB i)) (Real.rpow_nonneg hW _)

private theorem sum_maxEntropicProb {i : Q} (hi : 0 < B i)
    (h : B i = ∑ a, ∑ j with ch.next i a = some j, B j * W ^ (-ch.dur a)) :
    ∑ a, ch.maxEntropicProb W B i a = 1 := by
  have h1 : ∑ a, ch.maxEntropicProb W B i a =
      (∑ a, ∑ j with ch.next i a = some j, B j * W ^ (-ch.dur a)) / B i := by
    simp only [maxEntropicProb, sum_div]
    exact sum_congr rfl fun a _ ↦ sum_congr rfl fun j _ ↦ by ring
  rw [h1, ← h, div_self hi.ne']

end Rows

section Rate

variable {ch} {p : Q → A → ℝ} {P : Q → ℝ}

omit [Fintype Q] [Fintype A] [DecidableEq Q] in
private theorem exists_next (hp : ∀ q a, ch.next q a = none → p q a = 0) {i : Q} {a : A}
    (h : p i a ≠ 0) : ∃ j, ch.next i a = some j := by
  rcases hq : ch.next i a with _ | j
  · exact absurd (hp i a hq) h
  · exact ⟨j, rfl⟩

/-- The state that follows a symbol has the stationary law. -/
private theorem sum_mul_next (hP : MarkovChain.IsStationary (ch.lineStateMatrix p) P) (f : Q → ℝ) :
    ∑ i, P i * ∑ a, ∑ j with ch.next i a = some j, p i a * f j = ∑ i, P i * f i := by
  have h1 : ∀ j, ∑ i, P i * ch.lineStateMatrix p i j = P j := fun j ↦ by
    simpa [Matrix.vecMul, dotProduct] using congrFun hP.2.2 j
  have h2 : ∀ i, ∑ a, ∑ j with ch.next i a = some j, p i a * f j =
      ∑ j, ch.lineStateMatrix p i j * f j := fun i ↦ by
    simp only [lineStateMatrix, sum_mul, sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun a _ ↦ sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  simp only [h2, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← h1 j, sum_mul]
  exact sum_congr rfl fun i _ ↦ by ring

/-- The mean duration of a symbol is positive. -/
private theorem meanDur_pos (hp : ch.IsLineProb p)
    (hP : MarkovChain.IsStationary (ch.lineStateMatrix p) P) :
    0 < ∑ i, P i * ∑ a, p i a * ch.dur a := by
  obtain ⟨d, hd, hdur⟩ := ch.exists_pos_le_dur
  refine hd.trans_le ?_
  calc d = ∑ i, P i * ∑ a, p i a * d := by
        simp only [← sum_mul, hp.2.2, one_mul, hP.2.1]
    _ ≤ _ := sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hdur a) (hp.1 i a)) (hP.1 i)

/-- **The computation of the rate.** With `pᵢ(a)` the probabilities of the lines and `P` a
stationary law, `-∑ Pᵢ pᵢ(a) log((Bⱼ / Bᵢ) W^{-dur a}) = C ∑ Pᵢ pᵢ(a) dur a` for `W = e^C`: the
terms in `log B` cancel. -/
private theorem rate_eq (hp : ch.IsLineProb p)
    (hP : MarkovChain.IsStationary (ch.lineStateMatrix p) P) (C : ℝ) {B : Q → ℝ}
    (hB : ∀ i a j, P i ≠ 0 → p i a ≠ 0 → ch.next i a = some j → 0 < B i ∧ 0 < B j) :
    ∑ i, P i * -∑ a, p i a * Real.log (ch.maxEntropicProb (Real.exp C) B i a) =
      C * ∑ i, P i * ∑ a, p i a * ch.dur a := by
  have key : ∀ i, P i * -∑ a, p i a * Real.log (ch.maxEntropicProb (Real.exp C) B i a) =
      P i * Real.log (B i) -
        P i * ∑ a, ∑ j with ch.next i a = some j, p i a * Real.log (B j) +
        C * (P i * ∑ a, p i a * ch.dur a) := by
    intro i
    by_cases hi : P i = 0
    · simp [hi]
    have h1 : Real.log (B i) = ∑ a, p i a * Real.log (B i) := by
      rw [← sum_mul, hp.2.2, one_mul]
    rw [h1, mul_left_comm C, ← mul_sub, ← mul_add, mul_sum _ _ C, ← sum_sub_distrib,
      ← sum_add_distrib, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun a _ ↦ ?_
    by_cases ha : p i a = 0
    · simp [ha]
    · obtain ⟨j, hj⟩ := exists_next hp.2.1 ha
      obtain ⟨hBi, hBj⟩ := hB i a j hi ha hj
      rw [ch.maxEntropicProb_of_eq_some hj, Real.log_mul (div_pos hBj hBi).ne'
        (Real.rpow_pos_of_pos (Real.exp_pos C) _).ne', Real.log_div hBj.ne' hBi.ne',
        Real.log_rpow (Real.exp_pos C), Real.log_exp]
      simp only [hj, Option.some.injEq, Finset.filter_eq, mem_univ, ite_eq_left, sum_singleton]
      ring
  rw [sum_congr rfl fun i _ ↦ key i, sum_add_distrib, sum_sub_distrib, ← mul_sum _ _ C,
    sum_mul_next hP fun j ↦ Real.log (B j)]
  ring

/-- The rate of a source on the channel whose probabilities are `(Bⱼ / Bᵢ) W^{-dur a}` in the states
of positive probability. -/
private theorem entropyPerTime_eq (hp : ch.IsLineProb p)
    (hP : MarkovChain.IsStationary (ch.lineStateMatrix p) P) {C : ℝ} {B : Q → ℝ}
    (hB : ∀ i a j, P i ≠ 0 → p i a ≠ 0 → ch.next i a = some j → 0 < B i ∧ 0 < B j)
    (hpB : ∀ i a, P i ≠ 0 → p i a = ch.maxEntropicProb (Real.exp C) B i a) :
    ch.entropyPerTime p P = C := by
  rw [entropyPerTime, div_eq_iff (meanDur_pos hp hP).ne', ← rate_eq hp hP C hB]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hi : P i = 0
  · simp [hi]
  · congr 1
    rw [entropy, ← sum_neg_distrib]
    exact sum_congr rfl fun a _ ↦ by rw [← hpB i a hi, Real.negMulLog, neg_mul]

end Rate

/-- The source on the channel given by `p`: in the state `i` it produces the symbol `a` with
probability `p i a`, and moves to the state that follows `a`. -/
noncomputable def lineSource {p : Q → A → ℝ} (hp : ch.IsLineProb p) : UnifilarSource Q A where
  prob := p
  prob_nonneg := hp.1
  sum_prob := hp.2.2
  next q a := (ch.next q a).getD q

omit [Fintype Q] in
theorem lineSource_stateMatrix {p : Q → A → ℝ} (hp : ch.IsLineProb p) :
    (ch.lineSource hp).stateMatrix = ch.lineStateMatrix p := by
  funext i j
  change ∑ a with (ch.next i a).getD i = j, p i a = ∑ a with ch.next i a = some j, p i a
  rw [sum_filter, sum_filter]
  refine sum_congr rfl fun a _ ↦ ?_
  rcases h : ch.next i a with _ | k
  · simp [hp.2.1 i a h]
  · simp

omit [Fintype Q] [DecidableEq Q] in
private theorem isAllowedFrom_of_probFrom_ne_zero {p : Q → A → ℝ} (hp : ch.IsLineProb p) {q : Q}
    {w : List A} (h : (ch.lineSource hp).probFrom q w ≠ 0) : ch.IsAllowedFrom q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨j, hj⟩ := exists_next hp.2.1 (left_ne_zero_of_mul h)
    have h2 := ih (right_ne_zero_of_mul h)
    simpa [IsAllowedFrom, runFrom, hj, lineSource] using h2

private theorem hasCycle_of_exists [Nonempty Q] (hout : ∀ q, ∃ a, (ch.next q a).isSome) :
    ch.HasCycle := by
  rw [hasCycle_iff_one_le_perronRoot]
  have hM := ch.durationMatrix_nonneg zero_le_one
  refine Matrix.le_perronRoot_of_smul_le_mulVec hM (u := fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (fun h ↦ one_ne_zero (congrFun h (Classical.arbitrary Q))) zero_le_one fun i ↦ ?_
  obtain ⟨a, ha⟩ := hout i
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 ha
  have h1 : 1 ≤ ch.durationMatrix 1 i j := by
    simp only [durationMatrix, Real.one_rpow, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast card_pos.2 ⟨a, by simpa using hj⟩
  simpa [Matrix.mulVec, dotProduct] using
    h1.trans (single_le_sum (fun j _ ↦ hM i j) (mem_univ j))

omit [Fintype Q] [Fintype A] [DecidableEq Q] in
private theorem hasCycle_of_isStronglyConnected [Nonempty Q] (hsc : ch.IsStronglyConnected) :
    ch.HasCycle :=
  ⟨Classical.arbitrary Q, hsc _ _⟩

/-- With `W = e^C` for the capacity `C`, and `B` positive with `Bᵢ = ∑ Bⱼ W^{-dur a}`, the
assignment `(Bⱼ / Bᵢ) W^{-dur a}` is an assignment of probabilities to the lines. -/
theorem isLineProb_maxEntropicProb {C : ℝ} {B : Q → ℝ} (hB : ∀ i, 0 < B i)
    (hBeq : ∀ i, B i = ∑ a, ∑ j with ch.next i a = some j, B j * Real.exp C ^ (-ch.dur a)) :
    ch.IsLineProb (ch.maxEntropicProb (Real.exp C) B) := by
  exact ⟨ch.maxEntropicProb_nonneg (Real.exp_pos C).le fun i ↦ (hB i).le,
    fun q a h ↦ ch.maxEntropicProb_of_eq_none h, fun q ↦ ch.sum_maxEntropicProb (hB q) (hBeq q)⟩

/-- With `W = e^C` and `B` positive with `Bᵢ = ∑ Bⱼ W^{-dur a}`, as for the capacity `C`, the source
`(Bⱼ / Bᵢ) W^{-dur a}` has entropy `C` per unit time, for every stationary law of its states. -/
theorem entropyPerTime_maxEntropicProb {C : ℝ} {B : Q → ℝ} (hB : ∀ i, 0 < B i)
    (hBeq : ∀ i, B i = ∑ a, ∑ j with ch.next i a = some j, B j * Real.exp C ^ (-ch.dur a))
    {P : Q → ℝ}
    (hP : MarkovChain.IsStationary (ch.lineStateMatrix (ch.maxEntropicProb (Real.exp C) B)) P) :
    ch.entropyPerTime (ch.maxEntropicProb (Real.exp C) B) P = C := by
  exact entropyPerTime_eq (ch.isLineProb_maxEntropicProb hB hBeq) hP
    (fun i _ j _ _ _ ↦ ⟨hB i, hB j⟩) fun _ _ _ ↦ rfl

/-- No source on the channel has an entropy per unit time above the capacity: the entropy of `N`
symbols, for large `N`, is at most the capacity times their mean duration, up to `o(N)`. -/
theorem entropyPerTime_le {C : ℝ} (hC : ch.HasCapacity C) {p : Q → A → ℝ}
    (hp : ch.IsLineProb p) {P : Q → ℝ} (hP : MarkovChain.IsStationary (ch.lineStateMatrix p) P) :
    ch.entropyPerTime p P ≤ C := by
  rw [entropyPerTime, div_le_iff₀ (meanDur_pos hp hP)]
  have h := entropy_le_mul_meanDuration_letter hC (ch.lineSource hp) (π := P)
    (by rwa [lineSource_stateMatrix]) (fun a ↦ [a])
    (fun N w hw ↦ by
      obtain ⟨s, -, hs⟩ := WordSum.exists_ne_zero_of_wordProb_ne_zero _ hw
      rw [List.flatMap_singleton']
      exact ⟨s, ch.isAllowedFrom_of_probFrom_ne_zero hp hs⟩)
    fun N w _ w' _ h ↦ List.ofFn_injective (by simpa using h)
  simp only [duration_cons, duration_nil, add_zero] at h
  exact h

/-- If the channel has a state and some symbol is allowed in every state, the capacity is the
largest entropy per unit time of a source on the channel. -/
theorem isGreatest_entropyPerTime [Nonempty Q] {C : ℝ} (hC : ch.HasCapacity C)
    (hout : ∀ q, ∃ a, (ch.next q a).isSome) :
    IsGreatest {h | ∃ (p : Q → A → ℝ) (P : Q → ℝ), ch.IsLineProb p ∧
      MarkovChain.IsStationary (ch.lineStateMatrix p) P ∧ h = ch.entropyPerTime p P} C := by
  classical
  refine ⟨?_, ?_⟩
  swap
  · rintro _ ⟨p, P, hp, hP, rfl⟩
    exact ch.entropyPerTime_le hC hp hP
  have hW : 0 < Real.exp C := Real.exp_pos C
  obtain ⟨B, hB, hB0, hAB⟩ :=
    Matrix.exists_nonneg_eigenvector_perronRoot (ch.durationMatrix_nonneg hW.le)
  rw [hC.perronRoot_exp (ch.hasCycle_of_exists hout), one_smul] at hAB
  have hBeq : ∀ i, B i = ∑ a, ∑ j with ch.next i a = some j, B j * Real.exp C ^ (-ch.dur a) := by
    intro i
    rw [← sum_durationMatrix_mul]
    exact (congrFun hAB i).symm
  choose b hb using hout
  -- the states where `B` is positive keep the probabilities `(Bⱼ / Bᵢ) W^{-dur a}`
  let p : Q → A → ℝ := fun i a ↦
    if 0 < B i then ch.maxEntropicProb (Real.exp C) B i a else if a = b i then 1 else 0
  have hpos : ∀ i, 0 < B i → p i = ch.maxEntropicProb (Real.exp C) B i := fun i hi ↦
    funext fun a ↦ ite_eq_left hi
  have hp : ch.IsLineProb p := by
    refine ⟨fun i a ↦ ?_, fun i a h ↦ ?_, fun i ↦ ?_⟩
    · dsimp only [p]
      split_ifs
      exacts [ch.maxEntropicProb_nonneg hW.le hB i a, zero_le_one, le_rfl]
    · dsimp only [p]
      split_ifs with h1 h2
      · exact ch.maxEntropicProb_of_eq_none h
      · have := hb i
        rw [← h2, h] at this
        simp at this
      · rfl
    · by_cases hi : 0 < B i
      · rw [hpos i hi]
        exact ch.sum_maxEntropicProb hi (hBeq i)
      · simp [p, hi]
  have hclosed : ∀ i a j, 0 < B i → p i a ≠ 0 → ch.next i a = some j → 0 < B j := by
    intro i a j hi ha hj
    rw [hpos i hi, ch.maxEntropicProb_of_eq_some hj] at ha
    refine (hB j).lt_of_ne' fun h ↦ ha ?_
    simp [h]
  have hzero : ∀ i j, 0 < B i → ¬ 0 < B j → ch.lineStateMatrix p i j = 0 := fun i j hi hj ↦
    sum_eq_zero fun a ha ↦ by
      by_contra h
      exact hj (hclosed i a j hi h (mem_filter.1 ha).2)
  have hrow : ∀ i, ∑ j, ch.lineStateMatrix p i j = 1 := fun i ↦ by
    rw [← hp.2.2 i]
    simp only [lineStateMatrix, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun a _ ↦ ?_
    by_cases ha : p i a = 0
    · simp [ha]
    · obtain ⟨j, hj⟩ := exists_next hp.2.1 ha
      simp [hj]
  let V := {i // 0 < B i}
  have hV : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hB0 (funext fun i ↦ le_antisymm (not_lt.1 fun hi ↦ h.elim ⟨i, hi⟩) (hB i))
  have hsum : ∀ f : Q → ℝ, (∀ i, ¬ 0 < B i → f i = 0) → ∑ i : V, f i = ∑ i, f i := by
    intro f hf
    rw [← sum_filter_of_ne (p := fun i ↦ 0 < B i) fun i _ h ↦ by_contra fun hi ↦ h (hf i hi)]
    exact (sum_subtype _ (by simp) f).symm
  let M : Matrix V V ℝ := fun i j ↦ ch.lineStateMatrix p i j
  obtain ⟨π, hπ⟩ := MarkovChain.exists_isStationary (P := M) (by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ sum_nonneg fun a _ ↦ hp.1 _ a, fun i ↦ ?_⟩
    rw [hsum (fun j ↦ ch.lineStateMatrix p i j) fun j hj ↦ hzero i j i.2 hj]
    exact hrow i)
  let P : Q → ℝ := fun i ↦ if h : 0 < B i then π ⟨i, h⟩ else 0
  have hPV : ∀ i : V, P i = π i := fun i ↦ dite_eq_left i.2
  have hP0 : ∀ i, ¬ 0 < B i → P i = 0 := fun i hi ↦ dite_eq_right hi
  have hP : MarkovChain.IsStationary (ch.lineStateMatrix p) P := by
    refine ⟨fun i ↦ ?_, ?_, funext fun j ↦ ?_⟩
    · by_cases hi : 0 < B i
      · rw [hPV ⟨i, hi⟩]
        exact hπ.1 _
      · rw [hP0 i hi]
    · rw [← hsum P hP0, ← hπ.2.1]
      exact sum_congr rfl fun i _ ↦ hPV i
    · simp only [Matrix.vecMul, dotProduct]
      rw [← hsum (fun i ↦ P i * ch.lineStateMatrix p i j) fun i hi ↦ by
        rw [hP0 i hi, zero_mul]]
      by_cases hj : 0 < B j
      · rw [hPV ⟨j, hj⟩, ← congrFun hπ.2.2 ⟨j, hj⟩]
        exact sum_congr rfl fun i _ ↦ by rw [hPV i]
      · rw [hP0 j hj]
        exact sum_eq_zero fun i _ ↦ by rw [hzero i j i.2 hj, mul_zero]
  have hPB : ∀ i, P i ≠ 0 → 0 < B i := fun i h ↦ by_contra fun hi ↦ h (hP0 i hi)
  exact ⟨p, P, hp, hP, (entropyPerTime_eq hp hP
    (fun i a j hi ha hj ↦ ⟨hPB i hi, hclosed i a j (hPB i hi) ha hj⟩)
    fun i a hi ↦ congrFun (hpos i (hPB i hi)) a).symm⟩

/-- For a strongly connected graph, with `W = e^C` for the capacity `C`, there is a positive vector
`B` with `Bᵢ = ∑ Bⱼ W^{-dur a}` over the symbols `a` allowed in `i`, leading to `j`: a Perron vector
of `durationMatrix W`. -/
theorem exists_pos_maxEntropicVector [Nonempty Q] (hsc : ch.IsStronglyConnected) {C : ℝ}
    (hC : ch.HasCapacity C) :
    ∃ B : Q → ℝ, (∀ i, 0 < B i) ∧
      ∀ i, B i = ∑ a, ∑ j with ch.next i a = some j, B j * Real.exp C ^ (-ch.dur a) := by
  have hW : 0 < Real.exp C := Real.exp_pos C
  obtain ⟨-, B, hB, hAB⟩ := ((ch.isStronglyConnected_iff_isIrreducible hW).1
    hsc).exists_pos_eigenvector
  rw [hC.perronRoot_exp (ch.hasCycle_of_isStronglyConnected hsc), one_smul] at hAB
  refine ⟨B, hB, fun i ↦ ?_⟩
  rw [← sum_durationMatrix_mul]
  exact (congrFun hAB i).symm

/-- For a strongly connected graph, with `W = e^C` for the capacity `C`, there is a positive vector
`γ` with `γⱼ = ∑ γᵢ W^{-dur a}` over the states `i` and the symbols `a` allowed in `i`, leading to
`j`: a left Perron vector of `durationMatrix W`. -/
theorem exists_pos_maxEntropicCovector [Nonempty Q] (hsc : ch.IsStronglyConnected) {C : ℝ}
    (hC : ch.HasCapacity C) :
    ∃ γ : Q → ℝ, (∀ j, 0 < γ j) ∧
      ∀ j, γ j = ∑ i, ∑ a with ch.next i a = some j, γ i * Real.exp C ^ (-ch.dur a) := by
  have hW : 0 < Real.exp C := Real.exp_pos C
  obtain ⟨-, γ, hγ, hAγ⟩ := ((ch.isStronglyConnected_iff_isIrreducible hW).1
    hsc).transpose.exists_pos_eigenvector
  rw [perronRoot_transpose, hC.perronRoot_exp (ch.hasCycle_of_isStronglyConnected hsc),
    one_smul] at hAγ
  refine ⟨γ, hγ, fun j ↦ ?_⟩
  rw [← sum_mul_durationMatrix]
  have h := congrFun hAγ j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at h
  rw [← h]
  exact sum_congr rfl fun i _ ↦ mul_comm _ _

/-- The stationary law of the assignment `(Bⱼ / Bᵢ) W^{-dur a}`: `Pᵢ = Bᵢ γᵢ`, for `B` positive and
a positive left vector `γ` of `durationMatrix W`, normalized by `∑ Bᵢ γᵢ = 1`. The rows of the
assignment are probabilities when `B` is a right vector (`isLineProb_maxEntropicProb`). -/
theorem isStationary_maxEntropicProb {C : ℝ} {B : Q → ℝ} (hB : ∀ i, 0 < B i)
    {γ : Q → ℝ} (hγ : ∀ j, 0 < γ j)
    (hγeq : ∀ j, γ j = ∑ i, ∑ a with ch.next i a = some j, γ i * Real.exp C ^ (-ch.dur a))
    (hnorm : ∑ i, B i * γ i = 1) :
    MarkovChain.IsStationary (ch.lineStateMatrix (ch.maxEntropicProb (Real.exp C) B))
      fun i ↦ B i * γ i := by
  refine ⟨fun i ↦ (mul_pos (hB i) (hγ i)).le, hnorm, funext fun j ↦ ?_⟩
  simp only [Matrix.vecMul, dotProduct, lineStateMatrix]
  conv_rhs => rw [hγeq j, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun a ha ↦ ?_
  rw [ch.maxEntropicProb_of_eq_some (mem_filter.1 ha).2]
  have := (hB i).ne'
  field_simp

/-- **Uniqueness of the source of maximal entropy** among the Markov sources on the states of the
channel. For a strongly connected graph, such a source whose entropy per unit time is `C`, where
`Bᵢ = ∑ Bⱼ W^{-dur a}` has a positive solution for `W = e^C`, as for the capacity `C`, is the source
`(Bⱼ / Bᵢ) W^{-dur a}`. Parry (1964) proves the uniqueness among all stationary processes, for
symbols of equal duration. -/
theorem eq_maxEntropicProb_of_entropyPerTime_eq (hsc : ch.IsStronglyConnected) {C : ℝ} {B : Q → ℝ}
    (hB : ∀ i, 0 < B i)
    (hBeq : ∀ i, B i = ∑ a, ∑ j with ch.next i a = some j, B j * Real.exp C ^ (-ch.dur a))
    {p : Q → A → ℝ} (hp : ch.IsLineProb p) {P : Q → ℝ}
    (hP : MarkovChain.IsStationary (ch.lineStateMatrix p) P) (h : ch.entropyPerTime p P = C) :
    p = ch.maxEntropicProb (Real.exp C) B := by
  have hq := ch.isLineProb_maxEntropicProb hB hBeq
  set q := ch.maxEntropicProb (Real.exp C) B
  have hqpos : ∀ i a j, ch.next i a = some j → 0 < q i a := fun i a j hj ↦ by
    rw [show q i a = _ from ch.maxEntropicProb_of_eq_some hj]
    exact mul_pos (div_pos (hB j) (hB i)) (Real.rpow_pos_of_pos (Real.exp_pos C) _)
  have hgibbs := fun i ↦ entropy_le_neg_sum_mul_log (p := p i) (q := q i)
    ⟨hp.1 i, hp.2.2 i⟩ ⟨hq.1 i, hq.2.2 i⟩ fun a ha ↦ by
      by_contra h0
      obtain ⟨j, hj⟩ := exists_next hp.2.1 h0
      exact (hqpos i a j hj).ne' ha
  -- equality in Gibbs' inequality in the states of positive probability
  have hrate := rate_eq hp hP C (B := B) fun i _ j _ _ _ ↦ ⟨hB i, hB j⟩
  have hsum : ∑ i, P i * entropy (p i) = ∑ i, P i * -∑ a, p i a * Real.log (q i a) := by
    rw [hrate]
    rwa [entropyPerTime, div_eq_iff (meanDur_pos hp hP).ne'] at h
  have heq := (sum_eq_sum_iff_of_le fun i _ ↦
    mul_le_mul_of_nonneg_left (hgibbs i).1 (hP.1 i)).1 hsum
  have hpq : ∀ i, 0 < P i → p i = q i := fun i hi ↦
    funext ((hgibbs i).2.1 (mul_left_cancel₀ hi.ne' (heq i (mem_univ i))))
  -- these states are all the states
  have hstep : ∀ i a j, 0 < P i → ch.next i a = some j → 0 < P j := by
    intro i a j hi hj
    have h1 : P i * p i a ≤ P j := by
      rw [← congrFun hP.2.2 j]
      simp only [Matrix.vecMul, dotProduct]
      refine le_trans ?_ (single_le_sum (f := fun i ↦ P i * ch.lineStateMatrix p i j)
        (fun i _ ↦ mul_nonneg (hP.1 i) (sum_nonneg fun a _ ↦ hp.1 i a)) (mem_univ i))
      exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun a ↦ p i a)
        (fun a _ ↦ hp.1 i a) (by simpa using hj)) (hP.1 i)
    refine lt_of_lt_of_le (mul_pos hi ?_) h1
    rw [hpq i hi]
    exact hqpos i a j hj
  have hrun : ∀ (w : List A) i j, 0 < P i → ch.runFrom i w = some j → 0 < P j := by
    intro w
    induction w with
    | nil =>
      intro i j hi h
      obtain rfl : i = j := by simpa [runFrom] using h
      exact hi
    | cons a w ih =>
      intro i j hi h
      simp only [runFrom, Option.bind_eq_some_iff] at h
      obtain ⟨k, hk, h⟩ := h
      exact ih k j (hstep i a k hi hk) h
  obtain ⟨i, -, hi⟩ : ∃ i ∈ univ, 0 < P i :=
    exists_lt_of_sum_lt (by simp [hP.2.1] : ∑ _i : Q, (0 : ℝ) < ∑ i, P i)
  funext j
  obtain ⟨w, -, hw⟩ := hsc i j
  exact hpq j (hrun w i j hi hw)

end ConstrainedChannel

end InformationTheory
