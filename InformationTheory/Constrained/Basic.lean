module

public import MarkovChains.PerronFrobenius.Basic
public import MarkovChains.Period.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Discrete noiseless channels with constraints

A discrete noiseless channel transmits sequences of symbols from a finite alphabet `A`; each symbol
has a positive duration. Its constraints are of finite-state type: the channel has a finite set of
states `Q`, and in each state only some symbols may be sent, each leading to a new state determined
by the old state and the symbol. An allowed signal is a sequence of symbols that can be sent from
some state.

The capacity of the channel is `C = lim log N(T) / T`, where `N(T)` is the number of allowed signals
of duration at most `T`. When the graph of the constraints has a cycle, `C = log W`, where `W` is
the largest real root of `det (∑ W^{-b} - I) = 0`, the matrix having in place `(i, j)` the sum of
`W^{-b}` over the durations `b` of the symbols allowed in the state `i` and leading to the state `j`
(Shannon 1948). The same growth holds for the signals sent from a fixed state from which every state
can be reached.

## Main definitions

* `InformationTheory.ConstrainedChannel Q A`
* `ConstrainedChannel.runFrom q w`: the state reached from `q` after sending `w`, if `w` is allowed
  from `q`.
* `ConstrainedChannel.numSignals T`, `ConstrainedChannel.numSignalsFrom q T`: the number of allowed
  signals (from `q`) of duration at most `T`.
* `ConstrainedChannel.numSignalsExact T`, `ConstrainedChannel.numSignalsExactFrom q T`: the number
  of allowed signals (from `q`) of duration exactly `T`.
* `ConstrainedChannel.numBlocksEndingIn j L`: the number of pairs (starting state, signal) of
  duration exactly `L` that end in the state `j`.
* `ConstrainedChannel.HasCapacity C`: `log N(T) / T` tends to `C`.
* `ConstrainedChannel.HasCycle`, `ConstrainedChannel.IsStronglyConnected`,
  `ConstrainedChannel.durationMatrix`.
* `ConstrainedChannel.unconstrained`: the channel in which every sequence is allowed.
* `ConstrainedChannel.numPaths q j D`: the number of signals from `q` to `j` of duration in `D`.

## Main results

* `ConstrainedChannel.isStronglyConnected_iff_isIrreducible`
* `ConstrainedChannel.exists_hasCapacity`: the capacity exists.
* `ConstrainedChannel.exists_isGreatest_det`: when there is a cycle, the determinant equation has a
  largest positive root.
* `ConstrainedChannel.hasCapacity_log`: the capacity is the logarithm of that root.
* `ConstrainedChannel.tendsto_log_numSignalsFrom`: the growth from a fixed state.
* `ConstrainedChannel.numBlocksEndingIn_eq_sum`, `ConstrainedChannel.numPaths_eq`: the difference
  equations of the counts.
* `ConstrainedChannel.exists_le_numPaths_self`: for some state `q`, the number of signals from `q`
  back to `q` grows at least like `W ^ T`.
* `ConstrainedChannel.exists_sum_rpow_neg_duration_le`: the sums of `x ^ {-T(w)}` over the signals
  `w`, `T(w)` the duration of `w`, are bounded for `x > e ^ C`.

## The growth of the counts

The number of signals of duration at most `T` that lead to the state `j` satisfies a linear
difference equation, with a further term `1` for the empty signal. When `A` is a left null vector of
`durationMatrix W - 1`, `Aⱼ W ^ T` solves the equation without this term (Shannon 1948): a
nonnegative `A ≠ 0` of this kind makes a multiple of `Aⱼ W ^ T` a subsolution. For `x > W` some
nonnegative `A` satisfies `A ≥ 1 + A durationMatrix x`, and `Aⱼ x ^ T` is a supersolution. Induction
on the duration, in steps of the smallest duration of a symbol, compares the counts with both.

For the signals sent from a fixed state, and those that lead from a state back to it, `A` is taken
among the nonnegative vectors with `A ≤ A durationMatrix W`, of least support: its support is a
strongly connected part of the graph, of greatest growth.
-/

@[expose] public section

open Filter Topology Finset

namespace InformationTheory

/-- A discrete noiseless channel with finite-state constraints: each symbol `a` has the duration
`dur a > 0`; in the state `q`, the symbol `a` may be sent if `next q a ≠ none`, and then the channel
moves to the state `next q a`. -/
structure ConstrainedChannel (Q A : Type*) where
  /-- The duration of a symbol. -/
  dur : A → ℝ
  dur_pos : ∀ a, 0 < dur a
  /-- The state that follows a symbol sent in a state, or `none` if it may not be sent there. -/
  next : Q → A → Option Q

namespace ConstrainedChannel

variable {Q A : Type*}

/-- The state reached from `q` after sending the symbols of `w`, or `none` if `w` may not be sent
from `q`. -/
def runFrom (ch : ConstrainedChannel Q A) : Q → List A → Option Q
  | q, [] => some q
  | q, a :: w => (ch.next q a).bind fun q' ↦ ch.runFrom q' w

/-- The signal `w` may be sent from the state `q`. -/
def IsAllowedFrom (ch : ConstrainedChannel Q A) (q : Q) (w : List A) : Prop :=
  (ch.runFrom q w).isSome

/-- The signal `w` is allowed: it may be sent from some state. -/
def IsAllowed (ch : ConstrainedChannel Q A) (w : List A) : Prop :=
  ∃ q, ch.IsAllowedFrom q w

/-- The duration of a signal: the sum of the durations of its symbols. -/
def duration (ch : ConstrainedChannel Q A) (w : List A) : ℝ :=
  (w.map ch.dur).sum

/-- `N(T)`: the number of allowed signals of duration at most `T`. -/
noncomputable def numSignals (ch : ConstrainedChannel Q A) (T : ℝ) : ℕ :=
  {w : List A | ch.IsAllowed w ∧ ch.duration w ≤ T}.ncard

/-- The number of signals of duration at most `T` that may be sent from the state `q`. -/
noncomputable def numSignalsFrom (ch : ConstrainedChannel Q A) (q : Q) (T : ℝ) : ℕ :=
  {w : List A | ch.IsAllowedFrom q w ∧ ch.duration w ≤ T}.ncard

/-- The number of allowed signals of duration exactly `T`. -/
noncomputable def numSignalsExact (ch : ConstrainedChannel Q A) (T : ℝ) : ℕ :=
  {w : List A | ch.IsAllowed w ∧ ch.duration w = T}.ncard

/-- The number of signals of duration exactly `T` that may be sent from the state `q`. -/
noncomputable def numSignalsExactFrom (ch : ConstrainedChannel Q A) (q : Q) (T : ℝ) : ℕ :=
  {w : List A | ch.IsAllowedFrom q w ∧ ch.duration w = T}.ncard

/-- The number of blocks of symbols of duration exactly `L` ending in the state `j`: the pairs
`(q, w)` of a starting state and a signal sent from it that leads to `j`. -/
noncomputable def numBlocksEndingIn (ch : ConstrainedChannel Q A) (j : Q) (L : ℝ) : ℕ :=
  {qw : Q × List A | ch.runFrom qw.1 qw.2 = some j ∧ ch.duration qw.2 = L}.ncard

/-- The channel has the capacity `C`: `log N(T) / T` tends to `C` as `T → ∞`. -/
def HasCapacity (ch : ConstrainedChannel Q A) (C : ℝ) : Prop :=
  Tendsto (fun T : ℝ ↦ Real.log (ch.numSignals T) / T) atTop (𝓝 C)

/-- The graph of the constraints has a cycle: some nonempty signal leads from a state back to it. -/
def HasCycle (ch : ConstrainedChannel Q A) : Prop :=
  ∃ (q : Q) (w : List A), w ≠ [] ∧ ch.runFrom q w = some q

/-- The graph of the constraints is strongly connected: from every state a nonempty signal leads to
every state. -/
def IsStronglyConnected (ch : ConstrainedChannel Q A) : Prop :=
  ∀ q q' : Q, ∃ w : List A, w ≠ [] ∧ ch.runFrom q w = some q'

/-- The channel in which every sequence of symbols is allowed: one state, every symbol allowed. -/
def unconstrained (dur : A → ℝ) (hdur : ∀ a, 0 < dur a) : ConstrainedChannel Unit A where
  dur := dur
  dur_pos := hdur
  next _ _ := some ()

section Paths

variable {Q A : Type*} (ch : ConstrainedChannel Q A)

theorem runFrom_append (q : Q) (w w' : List A) :
    ch.runFrom q (w ++ w') = (ch.runFrom q w).bind fun q' ↦ ch.runFrom q' w' := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    simp only [List.cons_append, runFrom, Option.bind_assoc]
    exact congrArg _ (funext fun q' ↦ ih q')

theorem runFrom_append_of_eq {q q' : Q} {w : List A} (h : ch.runFrom q w = some q')
    (w' : List A) : ch.runFrom q (w ++ w') = ch.runFrom q' w' := by
  rw [runFrom_append, h, Option.bind_some]

@[simp]
theorem duration_nil : ch.duration [] = 0 := rfl

@[simp]
theorem duration_cons (a : A) (w : List A) :
    ch.duration (a :: w) = ch.dur a + ch.duration w := by
  simp [duration]

@[simp]
theorem duration_append (w w' : List A) :
    ch.duration (w ++ w') = ch.duration w + ch.duration w' := by
  simp [duration]

theorem duration_nonneg (w : List A) : 0 ≤ ch.duration w := by
  induction w with
  | nil => simp
  | cons a w ih => rw [duration_cons]; linarith [ch.dur_pos a]

theorem duration_pos {w : List A} (hw : w ≠ []) : 0 < ch.duration w := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a w => rw [duration_cons]; linarith [ch.dur_pos a, ch.duration_nonneg w]

theorem exists_pos_le_dur [Finite A] : ∃ d : ℝ, 0 < d ∧ ∀ a, d ≤ ch.dur a := by
  rcases isEmpty_or_nonempty A with h | h
  · exact ⟨1, one_pos, fun a ↦ h.elim a⟩
  · obtain ⟨a, ha⟩ := Finite.exists_min ch.dur
    exact ⟨ch.dur a, ch.dur_pos a, ha⟩

theorem exists_dur_le [Finite A] : ∃ D : ℝ, 0 < D ∧ ∀ a, ch.dur a ≤ D := by
  rcases isEmpty_or_nonempty A with h | h
  · exact ⟨1, one_pos, fun a ↦ h.elim a⟩
  · obtain ⟨a, ha⟩ := Finite.exists_max ch.dur
    exact ⟨ch.dur a, ch.dur_pos a, ha⟩

theorem length_mul_le_duration {d : ℝ} (hd : ∀ a, d ≤ ch.dur a) (w : List A) :
    w.length * d ≤ ch.duration w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [duration_cons, List.length_cons]
    push_cast
    linarith [hd a]

/-- There are finitely many signals of bounded duration. -/
theorem finite_setOf_duration_le [Finite A] (T : ℝ) : {w : List A | ch.duration w ≤ T}.Finite := by
  obtain ⟨d, hd, hdur⟩ := ch.exists_pos_le_dur
  refine (List.finite_length_le A ⌈T / d⌉₊).subset fun w hw ↦ ?_
  have h1 : (w.length : ℝ) ≤ T / d := by
    rw [le_div_iff₀ hd]
    exact (ch.length_mul_le_duration hdur w).trans hw
  exact_mod_cast h1.trans (Nat.le_ceil _)

theorem finite_setOf_duration_mem [Finite A] {D : Set ℝ} (hD : BddAbove D) (p : List A → Prop) :
    {w : List A | p w ∧ ch.duration w ∈ D}.Finite := by
  obtain ⟨T, hT⟩ := hD
  exact (ch.finite_setOf_duration_le T).subset fun w hw ↦ hT hw.2

/-- The number of signals that lead from the state `q` to the state `j` and have a duration in
`D`. -/
noncomputable def numPaths (q j : Q) (D : Set ℝ) : ℕ :=
  {w : List A | ch.runFrom q w = some j ∧ ch.duration w ∈ D}.ncard

theorem runFrom_concat_eq_some {q j : Q} {w : List A} {a : A} :
    ch.runFrom q (w ++ [a]) = some j ↔ ∃ i, ch.runFrom q w = some i ∧ ch.next i a = some j := by
  simp [runFrom_append, Option.bind_eq_some_iff, runFrom]

/-- **The difference equations.** The signals from `q` to `j` are counted according to their last
symbol. -/
theorem numPaths_eq [Fintype Q] [Fintype A] [DecidableEq Q] (q j : Q) {D : Set ℝ}
    (hD : BddAbove D) [Decidable (q = j ∧ (0 : ℝ) ∈ D)] :
    ch.numPaths q j D = (if q = j ∧ (0 : ℝ) ∈ D then 1 else 0) +
      ∑ i, ∑ a with ch.next i a = some j, ch.numPaths q i {x | x + ch.dur a ∈ D} := by
  classical
  set P : Finset (Q × A) := {p | ch.next p.1 p.2 = some j}
  set s : Q × A → Set (List A) := fun p ↦
    (· ++ [p.2]) '' {w | ch.runFrom q w = some p.1 ∧ ch.duration w + ch.dur p.2 ∈ D}
  have hbdd : ∀ a, BddAbove {x | x + ch.dur a ∈ D} := fun a ↦ by
    obtain ⟨T, hT⟩ := hD
    exact ⟨T - ch.dur a, fun x hx ↦ by linarith [hT hx]⟩
  have hfin : ∀ p, (s p).Finite := fun p ↦
    (ch.finite_setOf_duration_mem (hbdd p.2) fun w ↦ ch.runFrom q w = some p.1).image _
  have hs : {w : List A | ch.runFrom q w = some j ∧ ch.duration w ∈ D} =
      {w | w = [] ∧ q = j ∧ (0 : ℝ) ∈ D} ∪ ⋃ p ∈ (P : Set (Q × A)), s p := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, s, P, Set.mem_image, coe_filter,
      mem_univ, true_and, exists_prop, Prod.exists]
    rcases List.eq_nil_or_concat w with rfl | ⟨w, a, rfl⟩
    · simp [runFrom]
    · rw [List.concat_eq_append, runFrom_concat_eq_some]
      simp only [duration_append, duration_cons, duration_nil, add_zero, List.append_eq_nil_iff,
        List.cons_ne_self, and_false, false_and, false_or]
      constructor
      · rintro ⟨⟨i, h1, h2⟩, h3⟩
        exact ⟨i, a, h2, w, ⟨h1, h3⟩, rfl⟩
      · rintro ⟨i, a', h2, w', ⟨h1, h3⟩, h4⟩
        obtain ⟨rfl, h5⟩ := List.append_inj' h4 rfl
        obtain rfl : a' = a := by simpa using h5
        exact ⟨⟨i, h1, h2⟩, h3⟩
  have hdisj : (P : Set (Q × A)).PairwiseDisjoint s := by
    intro p _ p' _ hne
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', h⟩
    obtain ⟨rfl, h5⟩ := List.append_inj' h rfl
    have h6 : p'.2 = p.2 := by simpa using h5
    have h7 : p'.1 = p.1 := Option.some_injective _ (hw'.1.symm.trans hw.1)
    exact hne (Prod.ext h7.symm h6.symm)
  have hfin₀ : {w : List A | w = [] ∧ q = j ∧ (0 : ℝ) ∈ D}.Finite :=
    (Set.finite_singleton []).subset fun w hw ↦ hw.1
  rw [numPaths, hs, Set.ncard_union_eq ?_ hfin₀ (P.finite_toSet.biUnion fun p _ ↦ hfin p),
    Set.Finite.ncard_biUnion P.finite_toSet (fun p _ ↦ hfin p) hdisj, finsum_mem_coe_finset]
  · congr 1
    · split_ifs with h
      · simp [h]
      · simp [h]
    · simp only [P, sum_filter, Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun a _ ↦ ?_
      split_ifs
      · exact Set.ncard_image_of_injective _ (List.append_left_injective [a])
      · rfl
  · refine Set.disjoint_left.2 ?_
    rintro w ⟨rfl, -⟩ hw
    simp only [Set.mem_iUnion, s, Set.mem_image] at hw
    obtain ⟨p, _, w', _, h⟩ := hw
    simp at h

theorem numPaths_eq_zero {q j : Q} {D : Set ℝ} (hD : ∀ x ∈ D, x < 0) : ch.numPaths q j D = 0 := by
  rw [numPaths, ← Set.ncard_empty (List A)]
  refine congrArg _ (Set.eq_empty_iff_forall_notMem.2 ?_)
  exact fun w hw ↦ absurd (hD _ hw.2) (not_lt.2 (ch.duration_nonneg w))

theorem numPaths_mono [Finite A] {q j : Q} {D D' : Set ℝ} (h : D ⊆ D') (hD' : BddAbove D') :
    ch.numPaths q j D ≤ ch.numPaths q j D' :=
  Set.ncard_le_ncard (fun _ hw ↦ ⟨hw.1, h hw.2⟩) (ch.finite_setOf_duration_mem hD' _)

/-- Every signal is counted once, at the state it leads to. -/
theorem ncard_isAllowedFrom_eq_sum [Fintype Q] [Finite A] (q : Q) {D : Set ℝ} (hD : BddAbove D) :
    {w : List A | ch.IsAllowedFrom q w ∧ ch.duration w ∈ D}.ncard = ∑ j, ch.numPaths q j D := by
  have hs : {w : List A | ch.IsAllowedFrom q w ∧ ch.duration w ∈ D} =
      ⋃ j, {w | ch.runFrom q w = some j ∧ ch.duration w ∈ D} := by
    ext w
    simp [IsAllowedFrom, Option.isSome_iff_exists]
  rw [hs, Set.ncard_iUnion_of_finite (fun j ↦ ch.finite_setOf_duration_mem hD _),
    finsum_eq_sum_of_fintype]
  · rfl
  · intro i j hij
    refine Set.disjoint_left.2 fun w hw hw' ↦ hij ?_
    exact Option.some_injective _ (hw.1.symm.trans hw'.1)

theorem numSignalsFrom_eq_sum [Fintype Q] [Finite A] (q : Q) (T : ℝ) :
    ch.numSignalsFrom q T = ∑ j, ch.numPaths q j (Set.Iic T) :=
  ch.ncard_isAllowedFrom_eq_sum q bddAbove_Iic

theorem numSignalsExactFrom_eq_sum [Fintype Q] [Finite A] (q : Q) (T : ℝ) :
    ch.numSignalsExactFrom q T = ∑ j, ch.numPaths q j {T} :=
  ch.ncard_isAllowedFrom_eq_sum q bddAbove_singleton

theorem numBlocksEndingIn_eq_sum_numPaths [Fintype Q] [Finite A] (j : Q) (L : ℝ) :
    ch.numBlocksEndingIn j L = ∑ q, ch.numPaths q j {L} := by
  have hs : {qw : Q × List A | ch.runFrom qw.1 qw.2 = some j ∧ ch.duration qw.2 = L} =
      ⋃ q, Prod.mk q '' {w | ch.runFrom q w = some j ∧ ch.duration w ∈ ({L} : Set ℝ)} := by
    ext ⟨q, w⟩
    simp
  have hfin := fun q ↦ ch.finite_setOf_duration_mem (bddAbove_singleton (a := L))
    fun w ↦ ch.runFrom q w = some j
  rw [numBlocksEndingIn, hs, Set.ncard_iUnion_of_finite (fun q ↦ (hfin q).image _),
    finsum_eq_sum_of_fintype]
  · exact sum_congr rfl fun q _ ↦ Set.ncard_image_of_injective _ (Prod.mk_right_injective q)
  · intro i j hij
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨w, _, rfl⟩ ⟨w', _, h⟩
    exact hij (congrArg Prod.fst h).symm

theorem numPaths_le_numPaths_append [Finite A] {q q' j : Q} {w₀ : List A}
    (h : ch.runFrom q w₀ = some q') (T : ℝ) :
    ch.numPaths q' j (Set.Iic T) ≤ ch.numPaths q j (Set.Iic (T + ch.duration w₀)) := by
  refine Set.ncard_le_ncard_of_injOn (w₀ ++ ·) (fun w hw ↦ ?_)
    (List.append_right_injective w₀).injOn (ch.finite_setOf_duration_mem bddAbove_Iic _)
  refine ⟨(ch.runFrom_append_of_eq h w).trans hw.1, ?_⟩
  have := hw.2
  simp only [Set.mem_Iic, duration_append] at this ⊢
  linarith

theorem numSignalsFrom_le_numSignals [Finite A] (q : Q) (T : ℝ) :
    ch.numSignalsFrom q T ≤ ch.numSignals T :=
  Set.ncard_le_ncard (fun _ hw ↦ ⟨⟨q, hw.1⟩, hw.2⟩)
    ((ch.finite_setOf_duration_le T).subset fun _ hw ↦ hw.2)

theorem numSignals_le_sum [Fintype Q] [Finite A] (T : ℝ) :
    ch.numSignals T ≤ ∑ q, ch.numSignalsFrom q T := by
  have hs : {w : List A | ch.IsAllowed w ∧ ch.duration w ≤ T} =
      ⋃ q, {w | ch.IsAllowedFrom q w ∧ ch.duration w ≤ T} := by
    ext w
    simp [IsAllowed]
  rw [numSignals, hs]
  exact Set.ncard_iUnion_le_of_fintype _

end Paths

section Matrix

open scoped Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A matrix and its transpose have the same Perron root. -/
theorem perronRoot_transpose (M : Matrix n n ℝ) : Mᵀ.perronRoot = M.perronRoot := by
  have h : spectrum ℂ (Mᵀ.map ((↑) : ℝ → ℂ)) = spectrum ℂ (M.map ((↑) : ℝ → ℂ)) := by
    ext z
    rw [spectrum.mem_iff, spectrum.mem_iff, ← Matrix.isUnit_transpose, Matrix.transpose_sub,
      Matrix.transpose_map, Matrix.transpose_transpose, Matrix.algebraMap_eq_diagonal,
      Matrix.diagonal_transpose]
  rw [Matrix.perronRoot, Matrix.perronRoot, spectralRadius_eq_of_unital,
    spectralRadius_eq_of_unital, h]

/-- If the Perron root of a nonnegative matrix `M` is less than one, some vector `v ≥ 0` satisfies
`1 + M v ≤ v`: a multiple of the Perron vector of the positive matrix `M + ε`. -/
private theorem exists_one_add_mulVec_le {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (h : M.perronRoot < 1) : ∃ v : n → ℝ, (∀ i, 0 ≤ v i) ∧ ∀ i, 1 + ∑ j, M i j * v j ≤ v i := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨0, fun i ↦ hn.elim i, fun i ↦ hn.elim i⟩
  have hc : Continuous fun ε : ℝ ↦ (M + ε • Matrix.of fun _ _ : n ↦ (1 : ℝ)).perronRoot :=
    Matrix.continuous_perronRoot.comp (by fun_prop)
  have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, (M + ε • Matrix.of fun _ _ : n ↦ (1 : ℝ)).perronRoot < 1 :=
    (hc.continuousAt.eventually_lt continuousAt_const (by simpa using h)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨ε, hε1, hε⟩ := (h1.and self_mem_nhdsWithin).exists
  replace hε : 0 < ε := hε
  set N := M + ε • Matrix.of fun _ _ : n ↦ (1 : ℝ)
  have hN : ∀ i j, 0 < N i j := fun i j ↦ by
    simpa [N] using add_pos_of_nonneg_of_pos (hM i j) hε
  have hirr : N.IsIrreducible :=
    (Matrix.isIrreducible_iff_exists_pow_pos fun i j ↦ (hN i j).le).2
      fun i j ↦ ⟨1, one_pos, by simpa using hN i j⟩
  obtain ⟨-, u, hu, hNu⟩ := hirr.exists_pos_eigenvector
  obtain ⟨k, hk⟩ := Finite.exists_min u
  set r := N.perronRoot
  have hc0 : 0 < (1 - r) * u k := mul_pos (by linarith) (hu k)
  refine ⟨fun i ↦ u i / ((1 - r) * u k), fun i ↦ (div_pos (hu i) hc0).le, fun i ↦ ?_⟩
  have h2 : ∑ j, M i j * u j ≤ r * u i := by
    have h3 := congrFun hNu i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h3
    rw [← h3]
    exact sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (by simp [N, hε.le]) (hu j).le
  simp only [mul_div_assoc', ← sum_div]
  rw [← sub_nonneg]
  have h3 : u i / ((1 - r) * u k) - (1 + (∑ j, M i j * u j) / ((1 - r) * u k)) =
      (u i - (1 - r) * u k - ∑ j, M i j * u j) / ((1 - r) * u k) := by
    rw [sub_div, sub_div, div_self hc0.ne', sub_sub]
  rw [h3]
  refine div_nonneg ?_ hc0.le
  nlinarith [hk i]

/-- If the Perron root of a nonnegative matrix `M` is at least one, some vector `u ≥ 0`, `u ≠ 0`,
satisfies `u ≤ u M` and is carried by a set of indices that `M` connects strongly: a vector with
`u ≤ u M` whose support has the least size. -/
private theorem exists_le_vecMul_connected {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (h : 1 ≤ M.perronRoot) : ∃ u : n → ℝ, (∀ i, 0 ≤ u i) ∧ (∃ i, 0 < u i) ∧
      (∀ j, u j ≤ ∑ i, u i * M i j) ∧
      ∀ i j, 0 < u i → 0 < u j → Relation.ReflTransGen (fun a b ↦ 0 < M a b) i j := by
  classical
  have hne : Nonempty n := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have : M.perronRoot = 0 := by simp [Matrix.perronRoot, spectralRadius]
    linarith
  let p : ℕ → Prop := fun k ↦ ∃ u : n → ℝ, (∀ i, 0 ≤ u i) ∧ (∃ i, 0 < u i) ∧
      (∀ j, u j ≤ ∑ i, u i * M i j) ∧ #{i | 0 < u i} = k
  have hp : ∃ k, p k := by
    obtain ⟨v, hv, hv0, hMv⟩ := Matrix.exists_nonneg_eigenvector_perronRoot (A := Mᵀ)
      fun i j ↦ hM j i
    refine ⟨_, v, hv, ?_, fun j ↦ ?_, rfl⟩
    · by_contra! h0
      exact hv0 (funext fun i ↦ le_antisymm (h0 i) (hv i))
    · have h1 := congrFun hMv j
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.transpose_apply,
        perronRoot_transpose] at h1
      simp only [mul_comm (v _)]
      rw [h1]
      exact le_mul_of_one_le_left (hv j) h
  obtain ⟨u, hu, ⟨i₀, hi₀⟩, huM, hcard⟩ := Nat.find_spec hp
  refine ⟨u, hu, ⟨i₀, hi₀⟩, huM, fun i j hi hj ↦ ?_⟩
  -- the indices from which `j` can be reached carry a vector of the same kind
  set R : n → Prop := fun a ↦ Relation.ReflTransGen (fun a b ↦ 0 < M a b) a j
  by_contra hR
  refine Nat.find_min hp (m := #{a | 0 < if R a then u a else 0}) ?_
    ⟨fun a ↦ if R a then u a else 0, fun a ↦ ?_, ⟨j, ?_⟩, fun b ↦ ?_, rfl⟩
  · rw [← hcard]
    refine card_lt_card ((ssubset_iff_of_subset fun a ha ↦ ?_).2 ⟨i, ?_, ?_⟩)
    · simp only [mem_filter, mem_univ, true_and] at ha ⊢
      split_ifs at ha with h'
      · exact ha
      · exact absurd ha (lt_irrefl _)
    · simpa using hi
    · simp [R, hR]
  · dsimp only
    split_ifs
    exacts [hu a, le_rfl]
  · simpa [R, Relation.ReflTransGen.refl] using hj
  · dsimp only
    split_ifs with hb
    · refine (huM b).trans (sum_le_sum fun a _ ↦ ?_)
      split_ifs with ha
      · exact le_rfl
      · have : M a b = 0 := le_antisymm
          (not_lt.1 fun hab ↦ ha (Relation.ReflTransGen.head hab hb)) (hM a b)
        simp [this]
    · exact sum_nonneg fun a _ ↦ mul_nonneg (by split_ifs; exacts [hu a, le_rfl]) (hM a b)

end Matrix

variable [Fintype Q] [Fintype A] [DecidableEq Q]

/-- The matrix whose entry `(i, j)` is `∑ x^{-b}` over the durations `b` of the symbols allowed in
the state `i` and leading to the state `j`. -/
noncomputable def durationMatrix (ch : ConstrainedChannel Q A) (x : ℝ) : Matrix Q Q ℝ :=
  fun i j ↦ ∑ a with ch.next i a = some j, x ^ (-ch.dur a)

variable (ch : ConstrainedChannel Q A)

omit [Fintype Q] in
theorem durationMatrix_nonneg {x : ℝ} (hx : 0 ≤ x) (i j : Q) : 0 ≤ ch.durationMatrix x i j :=
  sum_nonneg fun _ _ ↦ Real.rpow_nonneg hx _

omit [Fintype Q] in
theorem durationMatrix_pos {x : ℝ} (hx : 0 < x) {i j : Q} :
    0 < ch.durationMatrix x i j ↔ ∃ a, ch.next i a = some j := by
  constructor
  · intro h
    obtain ⟨a, ha, -⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
    exact ⟨a, by simpa using ha⟩
  · rintro ⟨a, ha⟩
    exact sum_pos (fun _ _ ↦ Real.rpow_pos_of_pos hx _) ⟨a, by simpa using ha⟩

private theorem continuousOn_perronRoot :
    ContinuousOn (fun x ↦ (ch.durationMatrix x).perronRoot) (Set.Ioi 0) := by
  refine Matrix.continuous_perronRoot.comp_continuousOn
    (continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ ?_)
  exact continuousOn_finsetSum _ fun a _ ↦
    continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt hx)

/-- A sum over the lines into `j`, in terms of the matrix. -/
theorem sum_mul_durationMatrix (u : Q → ℝ) (x : ℝ) (j : Q) :
    ∑ i, u i * ch.durationMatrix x i j =
      ∑ i, ∑ a with ch.next i a = some j, u i * x ^ (-ch.dur a) := by
  simp only [durationMatrix, mul_sum]

theorem sum_durationMatrix_mul (u : Q → ℝ) (x : ℝ) (i : Q) :
    ∑ j, ch.durationMatrix x i j * u j =
      ∑ a, ∑ j with ch.next i a = some j, u j * x ^ (-ch.dur a) := by
  simp only [durationMatrix, sum_mul, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun a _ ↦ sum_congr rfl fun j _ ↦ by split_ifs <;> ring

omit [Fintype Q] [Fintype A] [DecidableEq Q] in
/-- The states joined by a series of lines are joined by a signal. -/
private theorem exists_runFrom_of_reflTransGen {i j : Q}
    (h : Relation.ReflTransGen (fun i j ↦ ∃ a, ch.next i a = some j) i j) :
    ∃ w, ch.runFrom i w = some j := by
  induction h with
  | refl => exact ⟨[], rfl⟩
  | tail _ h ih =>
    obtain ⟨w, hw⟩ := ih
    obtain ⟨a, ha⟩ := h
    exact ⟨w ++ [a], ch.runFrom_concat_eq_some.2 ⟨_, hw, ha⟩⟩

/-- An induction on a real variable in steps bounded below. -/
private theorem forall_real_of_step {d : ℝ} (hd : 0 < d) {p : ℝ → Prop} (h0 : ∀ T < 0, p T)
    (h : ∀ T, 0 ≤ T → (∀ T' ≤ T - d, p T') → p T) (T : ℝ) : p T := by
  have key : ∀ n : ℕ, ∀ T < n * d, p T := by
    intro n
    induction n with
    | zero => exact fun T hT ↦ h0 T (by simpa using hT)
    | succ n ih =>
      intro T hT
      rcases lt_or_ge T 0 with hT0 | hT0
      · exact h0 T hT0
      · refine h T hT0 fun T' hT' ↦ ih T' ?_
        push_cast at hT
        linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (T / d)
  exact key n T ((div_lt_iff₀ hd).1 hn)

private theorem numPaths_Iic_eq (q j : Q) (T : ℝ) :
    (ch.numPaths q j (Set.Iic T) : ℝ) = (if q = j ∧ 0 ≤ T then 1 else 0) +
      ∑ i, ∑ a with ch.next i a = some j, (ch.numPaths q i (Set.Iic (T - ch.dur a)) : ℝ) := by
  rw [ch.numPaths_eq q j bddAbove_Iic]
  push_cast
  congr 1
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun a _ ↦ ?_
  congr 2
  ext x
  simp [le_sub_iff_add_le]

/-- **The upper bound.** If `A ≥ 0` satisfies `1 + ∑ᵢ Aᵢ x^{-b} ≤ Aⱼ` over the lines into `j`, with
`x ≥ 1`, then `Aⱼ x^T` is a supersolution of the difference equations, and bounds the number of
signals of duration at most `T` from any state to `j`. -/
private theorem numPaths_le_mul_rpow {x : ℝ} (hx : 1 ≤ x) {v : Q → ℝ} (hv : ∀ j, 0 ≤ v j)
    (h : ∀ j, 1 + ∑ i, v i * ch.durationMatrix x i j ≤ v j) (q : Q) (T : ℝ) :
    ∀ j, (ch.numPaths q j (Set.Iic T) : ℝ) ≤ v j * x ^ T := by
  have hx0 : 0 < x := one_pos.trans_le hx
  obtain ⟨d, hd, hdur⟩ := ch.exists_pos_le_dur
  refine forall_real_of_step hd
    (p := fun T ↦ ∀ j, (ch.numPaths q j (Set.Iic T) : ℝ) ≤ v j * x ^ T)
    (fun T hT j ↦ ?_) (fun T hT ih j ↦ ?_) T
  · rw [ch.numPaths_eq_zero fun y hy ↦ lt_of_le_of_lt hy hT]
    simpa using mul_nonneg (hv j) (Real.rpow_nonneg hx0.le T)
  · rw [numPaths_Iic_eq]
    calc _ ≤ x ^ T + ∑ i, ∑ a with ch.next i a = some j, v i * x ^ (T - ch.dur a) := by
          refine add_le_add ?_ (sum_le_sum fun i _ ↦ sum_le_sum fun a _ ↦
            ih _ (by linarith [hdur a]) i)
          have := Real.one_le_rpow hx hT
          split_ifs <;> linarith
      _ = (1 + ∑ i, v i * ch.durationMatrix x i j) * x ^ T := by
          rw [sum_mul_durationMatrix, add_mul, one_mul, sum_mul]
          simp only [sum_mul]
          congr 1
          refine sum_congr rfl fun i _ ↦ sum_congr rfl fun a _ ↦ ?_
          rw [sub_eq_neg_add, Real.rpow_add hx0, mul_assoc]
      _ ≤ v j * x ^ T := mul_le_mul_of_nonneg_right (h j) (Real.rpow_nonneg hx0.le T)

/-- **The lower bound.** If `A ≥ 0` satisfies `Aⱼ ≤ ∑ᵢ Aᵢ x^{-b}` over the lines into `j`, with
`x ≥ 1`, then a multiple of `Aⱼ x^T` is a subsolution of the difference equations, and bounds from
below the number of signals of duration at most `T` that lead to `j` from the states where `A` is
positive. -/
private theorem exists_mul_rpow_le_numPaths {x : ℝ} (hx : 1 ≤ x) {u : Q → ℝ} (hu : ∀ j, 0 ≤ u j)
    (h : ∀ j, u j ≤ ∑ i, u i * ch.durationMatrix x i j) :
    ∃ c : ℝ, 0 < c ∧ ∀ T, 0 ≤ T → ∀ j,
      c * u j * x ^ T ≤ ∑ q with 0 < u q, (ch.numPaths q j (Set.Iic T) : ℝ) := by
  have hx0 : 0 < x := one_pos.trans_le hx
  obtain ⟨d, hd, hdur⟩ := ch.exists_pos_le_dur
  obtain ⟨D, hD, hdurD⟩ := ch.exists_dur_le
  have hS : 0 < 1 + ∑ i, u i := by linarith [sum_nonneg fun i (_ : i ∈ univ) ↦ hu i]
  have hxD : 0 < x ^ D := Real.rpow_pos_of_pos hx0 D
  refine ⟨((1 + ∑ i, u i) * x ^ D)⁻¹, by positivity, fun T ↦ ?_⟩
  set c := ((1 + ∑ i, u i) * x ^ D)⁻¹
  have hc : 0 < c := by positivity
  refine forall_real_of_step hd (p := fun T ↦ 0 ≤ T → ∀ j,
    c * u j * x ^ T ≤ ∑ q with 0 < u q, (ch.numPaths q j (Set.Iic T) : ℝ))
    (fun T hT hT' ↦ absurd hT' (not_le.2 hT)) (fun T hT ih _ j ↦ ?_) T
  rcases (hu j).eq_or_lt with hj | hj
  · rw [← hj, mul_zero, zero_mul]
    positivity
  rcases lt_or_ge T D with hTD | hTD
  · -- the empty signal
    have h1 : (1 : ℝ) ≤ ch.numPaths j j (Set.Iic T) := by
      rw [numPaths_Iic_eq, ite_eq_left ⟨rfl, hT⟩]
      exact le_add_of_nonneg_right (by positivity)
    refine le_trans ?_ (h1.trans (single_le_sum
      (f := fun q ↦ (ch.numPaths q j (Set.Iic T) : ℝ)) (fun q _ ↦ by positivity)
      (by simpa using hj)))
    have h2 : u j ≤ 1 + ∑ i, u i := by
      linarith [single_le_sum (fun i _ ↦ hu i) (mem_univ j)]
    calc c * u j * x ^ T ≤ c * (1 + ∑ i, u i) * x ^ D := by
          have := Real.rpow_le_rpow_of_exponent_le hx hTD.le
          gcongr
      _ = 1 := by
          rw [mul_assoc]
          exact inv_mul_cancel₀ (by positivity)
  · calc c * u j * x ^ T ≤ c * (∑ i, u i * ch.durationMatrix x i j) * x ^ T := by
          have := h j
          gcongr
      _ = ∑ i, ∑ a with ch.next i a = some j, c * u i * x ^ (T - ch.dur a) := by
          rw [sum_mul_durationMatrix, mul_sum, sum_mul]
          simp only [mul_sum, sum_mul]
          refine sum_congr rfl fun i _ ↦ sum_congr rfl fun a _ ↦ ?_
          rw [sub_eq_neg_add, Real.rpow_add hx0]
          ring
      _ ≤ ∑ i, ∑ a with ch.next i a = some j,
            ∑ q with 0 < u q, (ch.numPaths q i (Set.Iic (T - ch.dur a)) : ℝ) :=
          sum_le_sum fun i _ ↦ sum_le_sum fun a _ ↦
            ih _ (by linarith [hdur a]) (by linarith [hdurD a]) i
      _ = ∑ q with 0 < u q, ∑ i, ∑ a with ch.next i a = some j,
            (ch.numPaths q i (Set.Iic (T - ch.dur a)) : ℝ) := by
          rw [sum_comm]
          exact sum_congr rfl fun i _ ↦ sum_comm
      _ ≤ _ := sum_le_sum fun q _ ↦ by
          rw [numPaths_Iic_eq ch q j T]
          exact le_add_of_nonneg_left (by split_ifs <;> norm_num)

/-- Above the value of `x` where the Perron root is one, the number of signals grows at most like
`x ^ T`. -/
theorem exists_numSignals_le {x : ℝ} (hx : 1 ≤ x) (h : (ch.durationMatrix x).perronRoot < 1) :
    ∃ K : ℝ, ∀ T, (ch.numSignals T : ℝ) ≤ K * x ^ T := by
  obtain ⟨v, hv, hv1⟩ := exists_one_add_mulVec_le (M := (ch.durationMatrix x).transpose)
    (fun i j ↦ ch.durationMatrix_nonneg (by linarith) j i) (by rwa [perronRoot_transpose])
  refine ⟨∑ _q : Q, ∑ j, v j, fun T ↦ ?_⟩
  calc (ch.numSignals T : ℝ) ≤ ∑ q, ∑ j, (ch.numPaths q j (Set.Iic T) : ℝ) := by
        have := ch.numSignals_le_sum T
        simp only [numSignalsFrom_eq_sum] at this
        exact_mod_cast this
    _ ≤ ∑ q : Q, ∑ j, v j * x ^ T := sum_le_sum fun q _ ↦ sum_le_sum fun j _ ↦
        ch.numPaths_le_mul_rpow hx hv (fun j ↦ by simpa [mul_comm] using hv1 j) q T j
    _ = _ := by simp only [sum_mul]

/-- **The lower bound of the number of signals.** When the Perron root of `durationMatrix x` is one,
`x ≥ 1`, some `A ≥ 0`, `A ≠ 0`, satisfies `Aⱼ = ∑ᵢ Aᵢ x^{-b}` over the lines into `j`, so that
`Aⱼ x ^ T` solves the difference equations; the number of signals of duration at most `T` is at
least a multiple of `x ^ T`. -/
private theorem exists_le_numSignals {x : ℝ} (hx : 1 ≤ x)
    (h : (ch.durationMatrix x).perronRoot = 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ T, 0 ≤ T → c * x ^ T ≤ ch.numSignals T := by
  have hx0 : 0 < x := one_pos.trans_le hx
  have hne : Nonempty Q := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have : (ch.durationMatrix x).perronRoot = 0 := by simp [Matrix.perronRoot, spectralRadius]
    linarith
  obtain ⟨u, hu, hu0, hMu⟩ := Matrix.exists_nonneg_eigenvector_perronRoot
    (A := (ch.durationMatrix x).transpose) fun i j ↦ ch.durationMatrix_nonneg hx0.le j i
  rw [perronRoot_transpose, h, one_smul] at hMu
  have heq : ∀ j, u j = ∑ i, u i * ch.durationMatrix x i j := fun j ↦ by
    have h1 := congrFun hMu j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at h1
    rw [← h1]
    exact sum_congr rfl fun i _ ↦ mul_comm _ _
  obtain ⟨j, hj⟩ : ∃ j, 0 < u j := by
    by_contra! h0
    exact hu0 (funext fun i ↦ le_antisymm (h0 i) (hu i))
  obtain ⟨c, hc, hbound⟩ := ch.exists_mul_rpow_le_numPaths hx hu fun j ↦ (heq j).le
  have hcard : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  refine ⟨c * u j / Fintype.card Q, by positivity, fun T hT ↦ ?_⟩
  have h1 : ∑ q with 0 < u q, (ch.numPaths q j (Set.Iic T) : ℝ) ≤
      Fintype.card Q * ch.numSignals T := by
    calc _ ≤ ∑ q : Q, (ch.numPaths q j (Set.Iic T) : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
      _ ≤ ∑ _q : Q, (ch.numSignals T : ℝ) := by
          refine sum_le_sum fun q _ ↦
            Nat.cast_le.2 (le_trans ?_ (ch.numSignalsFrom_le_numSignals q T))
          rw [numSignalsFrom_eq_sum]
          exact single_le_sum (f := fun j ↦ ch.numPaths q j (Set.Iic T))
            (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  rw [div_mul_eq_mul_div, div_le_iff₀ hcard]
  linarith [hbound T hT j]

/-- **Signals from a state back to it.** If the Perron root of `durationMatrix x` is at least one,
`x ≥ 1`, the number of signals of duration at most `T` that lead from some state `q` back to `q`
grows at least like `x ^ T`: `q` is a state of a strongly connected part of greatest growth. -/
theorem exists_le_numPaths_self {x : ℝ} (hx : 1 ≤ x) (h : 1 ≤ (ch.durationMatrix x).perronRoot) :
    ∃ (q : Q) (c : ℝ), 0 < c ∧ ∀ T, 0 ≤ T → c * x ^ T ≤ ch.numPaths q q (Set.Iic T) := by
  have hx0 : 0 < x := one_pos.trans_le hx
  obtain ⟨u, hu, ⟨q, hq⟩, huM, hconn⟩ :=
    exists_le_vecMul_connected (ch.durationMatrix_nonneg hx0.le) h
  obtain ⟨c, hc, hbound⟩ := ch.exists_mul_rpow_le_numPaths hx hu huM
  -- signals from `q` to the states of its part
  have hw : ∀ i, ∃ w, 0 < u i → ch.runFrom q w = some i := fun i ↦ by
    by_cases hi : 0 < u i
    · obtain ⟨w, hw⟩ := ch.exists_runFrom_of_reflTransGen
        (Relation.ReflTransGen.mono (fun a b ↦ (ch.durationMatrix_pos hx0).1) _ _ (hconn q i hq hi))
      exact ⟨w, fun _ ↦ hw⟩
    · exact ⟨[], fun h ↦ absurd h hi⟩
  choose w hw using hw
  set D := ∑ i, ch.duration (w i)
  have hD : ∀ i, ch.duration (w i) ≤ D := fun i ↦
    single_le_sum (fun i _ ↦ ch.duration_nonneg (w i)) (mem_univ i)
  have hD0 : 0 ≤ D := sum_nonneg fun i _ ↦ ch.duration_nonneg (w i)
  have hcard : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos_iff.2 ⟨q⟩
  have key : ∀ T, 0 ≤ T →
      c * u q * x ^ T ≤ Fintype.card Q * ch.numPaths q q (Set.Iic (T + D)) := fun T hT ↦ by
    refine (hbound T hT q).trans ?_
    calc _ ≤ ∑ i with 0 < u i, (ch.numPaths q q (Set.Iic (T + D)) : ℝ) := by
          refine sum_le_sum fun i hi ↦ ?_
          have h1 := ch.numPaths_le_numPaths_append (j := q) (hw i (by simpa using hi)) T
          exact_mod_cast h1.trans (ch.numPaths_mono (Set.Iic_subset_Iic.2 (by linarith [hD i]))
            bddAbove_Iic)
      _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          have : (#{i | 0 < u i} : ℝ) ≤ Fintype.card Q := by exact_mod_cast card_le_univ _
          gcongr
  refine ⟨q, min (c * u q / (Fintype.card Q * x ^ D)) (x ^ D)⁻¹, by positivity, fun T hT ↦ ?_⟩
  have hxD : 0 < x ^ D := Real.rpow_pos_of_pos hx0 D
  rcases lt_or_ge T D with hTD | hTD
  · calc _ ≤ (x ^ D)⁻¹ * x ^ D := by
          have := Real.rpow_le_rpow_of_exponent_le hx hTD.le
          have := min_le_right (c * u q / (Fintype.card Q * x ^ D)) (x ^ D)⁻¹
          gcongr
      _ = 1 := inv_mul_cancel₀ hxD.ne'
      _ ≤ _ := by
          rw [numPaths_Iic_eq, ite_eq_left ⟨rfl, hT⟩]
          exact le_add_of_nonneg_right (by positivity)
  · have h1 := key (T - D) (by linarith)
    rw [sub_add_cancel, Real.rpow_sub hx0] at h1
    calc _ ≤ c * u q / (Fintype.card Q * x ^ D) * x ^ T :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hx0.le T)
      _ = c * u q * (x ^ T / x ^ D) / Fintype.card Q := by field_simp
      _ ≤ _ := by rw [div_le_iff₀ hcard]; linarith

/-- The logarithm of a function between multiples of `W ^ T` and of `x ^ T`, for every `x > W`,
grows like `T log W`. -/
private theorem tendsto_log_div {f : ℝ → ℕ} {W : ℝ} (hW : 1 ≤ W)
    (hlow : ∃ c : ℝ, 0 < c ∧ ∀ᶠ T in atTop, c * W ^ T ≤ f T)
    (hup : ∀ x > W, ∃ K : ℝ, ∀ᶠ T in atTop, (f T : ℝ) ≤ K * x ^ T) :
    Tendsto (fun T : ℝ ↦ Real.log (f T) / T) atTop (𝓝 (Real.log W)) := by
  have hW0 : 0 < W := one_pos.trans_le hW
  have hlim : ∀ c y : ℝ, Tendsto (fun T : ℝ ↦ (Real.log c + T * y) / T) atTop (𝓝 y) := by
    intro c y
    have h1 : Tendsto (fun T : ℝ ↦ Real.log c / T + y) atTop (𝓝 (0 + y)) :=
      (tendsto_const_nhds.div_atTop tendsto_id).add_const y
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    field_simp
  obtain ⟨c, hc, hlow⟩ := hlow
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [(tendsto_order.1 (hlim c (Real.log W))).1 a ha, hlow, eventually_gt_atTop 0]
      with T h1 h2 hT
    refine h1.trans_le (div_le_div_of_nonneg_right ?_ hT.le)
    have := Real.log_le_log (by positivity) h2
    rwa [Real.log_mul hc.ne' (by positivity), Real.log_rpow hW0] at this
  · obtain ⟨y, hy1, hy2⟩ := exists_between hb
    have hx : W < Real.exp y := (Real.log_lt_iff_lt_exp hW0).1 hy1
    obtain ⟨K, hK⟩ := hup _ hx
    filter_upwards [(tendsto_order.1 (hlim K y)).2 b hy2, hK, hlow, eventually_gt_atTop 0]
      with T h1 h2 h3 hT
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ hT.le) h1
    have h4 : (0 : ℝ) < f T := lt_of_lt_of_le (by positivity) h3
    have h5 : 0 < K := pos_of_mul_pos_left (h4.trans_le h2) (Real.exp_pos y |>.le.trans' le_rfl
      |> fun h ↦ Real.rpow_nonneg h T)
    have := Real.log_le_log h4 h2
    rwa [Real.log_mul h5.ne' (by positivity), Real.log_rpow (Real.exp_pos y), Real.log_exp] at this

/-- The graph of the constraints is strongly connected exactly when `durationMatrix x` is
irreducible, for any `x > 0`. -/
theorem isStronglyConnected_iff_isIrreducible {x : ℝ} (hx : 0 < x) :
    ch.IsStronglyConnected ↔ (ch.durationMatrix x).IsIrreducible := by
  have hM := ch.durationMatrix_nonneg hx.le
  rw [Matrix.isIrreducible_iff_exists_pow_pos hM]
  constructor
  · intro h i j
    obtain ⟨w, hw0, hw⟩ := h i j
    refine ⟨w.length, List.length_pos_iff.2 hw0, ?_⟩
    clear hw0
    induction w generalizing i with
    | nil =>
      obtain rfl : i = j := by simpa [runFrom] using hw
      simp
    | cons a w ih =>
      simp only [runFrom, Option.bind_eq_some_iff] at hw
      obtain ⟨k, hk, hw⟩ := hw
      rw [List.length_cons, add_comm]
      exact Matrix.pow_add_apply_pos hM (by simpa using (ch.durationMatrix_pos hx).2 ⟨a, hk⟩)
        (ih k hw)
  · intro h i j
    obtain ⟨k, hk, hkij⟩ := h i j
    have key : ∀ (k : ℕ) (j : Q), 0 < (ch.durationMatrix x ^ k) i j →
        ∃ w : List A, w.length = k ∧ ch.runFrom i w = some j := by
      intro k
      induction k with
      | zero =>
        intro j h
        refine ⟨[], rfl, ?_⟩
        by_contra hne
        rw [pow_zero, Matrix.one_apply_ne fun h ↦ hne (by rw [h]; rfl)] at h
        exact lt_irrefl _ h
      | succ k ih =>
        intro j h
        rw [pow_succ, Matrix.mul_apply] at h
        obtain ⟨l, -, hl⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
        have h1 : 0 < (ch.durationMatrix x ^ k) i l :=
          (Matrix.pow_apply_nonneg hM k i l).lt_of_ne' (left_ne_zero_of_mul hl)
        have h2 := (hM l j).lt_of_ne' (right_ne_zero_of_mul hl)
        obtain ⟨w, hw, hw'⟩ := ih l h1
        obtain ⟨a, ha⟩ := (ch.durationMatrix_pos hx).1 h2
        exact ⟨w ++ [a], by simp [hw], ch.runFrom_concat_eq_some.2 ⟨l, hw', ha⟩⟩
    obtain ⟨w, hw, hw'⟩ := key k j hkij
    exact ⟨w, by rintro rfl; simp at hw; omega, hw'⟩

/-- The graph of the constraints has a cycle exactly when the Perron root at `1`, where the entries
of the matrix are the numbers of lines, is at least one. -/
theorem hasCycle_iff_one_le_perronRoot : ch.HasCycle ↔ 1 ≤ (ch.durationMatrix 1).perronRoot := by
  classical
  have hM := ch.durationMatrix_nonneg zero_le_one
  constructor
  · rintro ⟨q, w, hw0, hw⟩
    -- the states of the cycles
    let V : Q → Prop := fun q ↦ ∃ w : List A, w ≠ [] ∧ ch.runFrom q w = some q
    refine Matrix.le_perronRoot_of_smul_le_mulVec hM (u := fun q ↦ if V q then 1 else 0)
      (fun i ↦ by split_ifs <;> norm_num) (fun h ↦ ?_) zero_le_one fun i ↦ ?_
    · have := congrFun h q
      simp [show V q from ⟨w, hw0, hw⟩] at this
    · rw [one_mul]
      split_ifs with hi
      · obtain ⟨w, hw0, hw⟩ := hi
        obtain ⟨a, w, rfl⟩ := List.exists_cons_of_ne_nil hw0
        simp only [runFrom, Option.bind_eq_some_iff] at hw
        obtain ⟨k, hk, hw⟩ := hw
        have hVk : V k := ⟨w ++ [a], by simp, ch.runFrom_concat_eq_some.2 ⟨i, hw, hk⟩⟩
        have h1 : 1 ≤ ch.durationMatrix 1 i k := by
          simp only [durationMatrix, Real.one_rpow, sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast card_pos.2 ⟨a, by simpa using hk⟩
        refine h1.trans ?_
        have := single_le_sum (f := fun j ↦ ch.durationMatrix 1 i j * if V j then 1 else 0)
          (fun j _ ↦ mul_nonneg (hM i j) (by split_ifs <;> norm_num)) (mem_univ k)
        simpa [hVk, Matrix.mulVec, dotProduct] using this
      · exact sum_nonneg fun j _ ↦ mul_nonneg (hM i j) (by dsimp only; split_ifs <;> norm_num)
  · intro h
    by_contra hcyc
    obtain ⟨u, hu, ⟨q, hq⟩, huM, hconn⟩ := exists_le_vecMul_connected hM h
    -- a line into `q` from a state of its strongly connected part closes a cycle
    obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (hq.trans_le (huM q)).ne'
    have hi1 := (hu i).lt_of_ne' (left_ne_zero_of_mul hi)
    obtain ⟨a, ha⟩ := (ch.durationMatrix_pos one_pos).1
      ((hM i q).lt_of_ne' (right_ne_zero_of_mul hi))
    obtain ⟨w, hw⟩ := ch.exists_runFrom_of_reflTransGen
      (Relation.ReflTransGen.mono (fun a b ↦ (ch.durationMatrix_pos one_pos).1) _ _
        (hconn q i hq hi1))
    exact hcyc ⟨q, w ++ [a], by simp, ch.runFrom_concat_eq_some.2 ⟨i, hw, ha⟩⟩

/-- A positive root of the determinant equation makes the Perron root at least one. -/
private theorem one_le_perronRoot_of_det {x : ℝ} (hx : 0 < x)
    (h : (ch.durationMatrix x - 1).det = 0) : 1 ≤ (ch.durationMatrix x).perronRoot := by
  obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  have hM := ch.durationMatrix_nonneg hx.le
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hu
  refine Matrix.le_perronRoot_of_smul_le_mulVec hM (u := fun i ↦ |u i|) (fun i ↦ abs_nonneg _)
    (fun h ↦ hu0 (funext fun i ↦ abs_eq_zero.1 (congrFun h i))) zero_le_one fun i ↦ ?_
  rw [one_mul, ← congrFun hu i]
  refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun j _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (hM i j)]

/-- The largest positive root of the determinant equation, and the Perron root there and above. -/
private theorem exists_root (hcyc : ch.HasCycle) :
    ∃ W, IsGreatest {x : ℝ | 0 < x ∧ (ch.durationMatrix x - 1).det = 0} W ∧ 1 ≤ W ∧
      (ch.durationMatrix W).perronRoot = 1 ∧
      ∀ x > W, (ch.durationMatrix x).perronRoot < 1 := by
  have hne : Nonempty Q := ⟨hcyc.choose⟩
  set S : Set ℝ := {x | 1 ≤ x ∧ 1 ≤ (ch.durationMatrix x).perronRoot}
  have h1 : (1 : ℝ) ∈ S := ⟨le_rfl, ch.hasCycle_iff_one_le_perronRoot.1 hcyc⟩
  have hcont : ContinuousOn (fun x ↦ (ch.durationMatrix x).perronRoot) (Set.Ici 1) :=
    ch.continuousOn_perronRoot.mono fun x hx ↦ lt_of_lt_of_le one_pos hx
  have hclosed : IsClosed S := by
    have := hcont.preimage_isClosed_of_isClosed isClosed_Ici (isClosed_Ici (a := (1 : ℝ)))
    exact this
  -- the matrix tends to zero
  have hbdd : BddAbove S := by
    have hzero : Tendsto (fun x ↦ (ch.durationMatrix x).perronRoot) atTop (𝓝 0) := by
      have h0 : (0 : Matrix Q Q ℝ).perronRoot = 0 := by
        simp [Matrix.perronRoot, Matrix.map_zero]
      rw [← h0]
      refine (Matrix.continuous_perronRoot.tendsto _).comp
        (tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_)
      have : Tendsto (fun x : ℝ ↦ ∑ a with ch.next i a = some j, x ^ (-ch.dur a)) atTop
          (𝓝 (∑ a with ch.next i a = some j, 0)) :=
        tendsto_finsetSum _ fun a _ ↦ tendsto_rpow_neg_atTop (ch.dur_pos a)
      simpa [durationMatrix] using this
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hzero.eventually_lt_const one_pos)
    exact ⟨K, fun x hx ↦ not_lt.1 fun h ↦ (hK x h.le).not_ge hx.2⟩
  have hWS : sSup S ∈ S := hclosed.csSup_mem ⟨1, h1⟩ hbdd
  set W := sSup S
  have hW0 : 0 < W := one_pos.trans_le hWS.1
  have hlt : ∀ x > W, (ch.durationMatrix x).perronRoot < 1 := fun x hx ↦
    not_le.1 fun h ↦ (le_csSup hbdd ⟨hWS.1.trans hx.le, h⟩).not_gt hx
  have heq : (ch.durationMatrix W).perronRoot = 1 := by
    refine le_antisymm ?_ hWS.2
    have hc : Tendsto (fun x ↦ (ch.durationMatrix x).perronRoot) (𝓝[>] W)
        (𝓝 (ch.durationMatrix W).perronRoot) :=
      ((ch.continuousOn_perronRoot.continuousAt (Ioi_mem_nhds hW0)).tendsto).mono_left
        nhdsWithin_le_nhds
    exact le_of_tendsto hc (eventually_mem_nhdsWithin.mono fun x hx ↦ (hlt x hx).le)
  refine ⟨W, ⟨⟨hW0, ?_⟩, fun x hx ↦ ?_⟩, hWS.1, heq, hlt⟩
  · obtain ⟨v, -, hv0, hv⟩ :=
      Matrix.exists_nonneg_eigenvector_perronRoot (ch.durationMatrix_nonneg hW0.le)
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv0, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv, heq, one_smul, sub_self]
  · exact not_lt.1 fun h ↦ (hlt x h).not_ge (ch.one_le_perronRoot_of_det hx.1 hx.2)

private theorem root_spec (hcyc : ch.HasCycle) {W : ℝ}
    (hW : IsGreatest {x : ℝ | 0 < x ∧ (ch.durationMatrix x - 1).det = 0} W) :
    1 ≤ W ∧ (ch.durationMatrix W).perronRoot = 1 ∧
      ∀ x > W, (ch.durationMatrix x).perronRoot < 1 := by
  obtain ⟨W', h1, h2⟩ := ch.exists_root hcyc
  rwa [hW.unique h1]

/-- When the graph of the constraints has a cycle, the equation `det (durationMatrix x - I) = 0` has
a largest positive root, and it is at least one. -/
theorem exists_isGreatest_det (hcyc : ch.HasCycle) :
    ∃ W, IsGreatest {x : ℝ | 0 < x ∧ (ch.durationMatrix x - 1).det = 0} W ∧ 1 ≤ W := by
  obtain ⟨W, h1, h2, -⟩ := ch.exists_root hcyc
  exact ⟨W, h1, h2⟩

/-- The largest positive root `W` of the determinant equation is the value of `x` at which the
spectral radius of `durationMatrix x` is one. -/
theorem perronRoot_durationMatrix (hcyc : ch.HasCycle) {W : ℝ}
    (hW : IsGreatest {x : ℝ | 0 < x ∧ (ch.durationMatrix x - 1).det = 0} W) :
    Matrix.perronRoot (ch.durationMatrix W) = 1 := by
  exact (ch.root_spec hcyc hW).2.1

/-- **The capacity of a channel with constraints.** When the graph of the constraints has a cycle,
the capacity is `log W`, where `W` is the largest real root of `det (durationMatrix W - I) = 0`. -/
theorem hasCapacity_log (hcyc : ch.HasCycle) {W : ℝ}
    (hW : IsGreatest {x : ℝ | 0 < x ∧ (ch.durationMatrix x - 1).det = 0} W) :
    ch.HasCapacity (Real.log W) := by
  obtain ⟨h1, h2, h3⟩ := ch.root_spec hcyc hW
  obtain ⟨c, hc, hlow⟩ := ch.exists_le_numSignals h1 h2
  refine tendsto_log_div h1 ⟨c, hc, ?_⟩ fun x hx ↦ ?_
  · filter_upwards [eventually_ge_atTop 0] with T hT
    exact hlow T hT
  · obtain ⟨K, hK⟩ := ch.exists_numSignals_le (h1.trans hx.le) (h3 x hx)
    exact ⟨K, Eventually.of_forall hK⟩

/-- The capacity of a channel with finite-state constraints exists. -/
theorem exists_hasCapacity : ∃ C, ch.HasCapacity C := by
  by_cases hcyc : ch.HasCycle
  · obtain ⟨W, hW, -⟩ := ch.exists_isGreatest_det hcyc
    exact ⟨_, ch.hasCapacity_log hcyc hW⟩
  · refine ⟨0, ?_⟩
    obtain ⟨K, hK⟩ := ch.exists_numSignals_le le_rfl
      (not_le.1 (mt ch.hasCycle_iff_one_le_perronRoot.2 hcyc))
    simp only [Real.one_rpow, mul_one] at hK
    have h0 : Tendsto (fun T : ℝ ↦ Real.log (max K 1) / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine squeeze_zero' ?_ ?_ h0
    · filter_upwards [eventually_ge_atTop 0] with T hT
      exact div_nonneg (Real.log_natCast_nonneg _) hT
    · filter_upwards [eventually_ge_atTop 0] with T hT
      refine div_le_div_of_nonneg_right ?_ hT
      rcases (ch.numSignals T).eq_zero_or_pos with h | h
      · rw [h, Nat.cast_zero, Real.log_zero]
        exact Real.log_nonneg (le_max_right _ _)
      · exact Real.log_le_log (by exact_mod_cast h) ((hK T).trans (le_max_left _ _))

/-- **The growth from a fixed state.** From a state `q` from which every state can be reached, the
number of signals of duration at most `T` grows at the same rate `log W`. -/
theorem tendsto_log_numSignalsFrom (hcyc : ch.HasCycle) {W : ℝ}
    (hW : IsGreatest {x : ℝ | 0 < x ∧ (ch.durationMatrix x - 1).det = 0} W) {q : Q}
    (hq : ∀ q', ∃ w, ch.runFrom q w = some q') :
    Tendsto (fun T : ℝ ↦ Real.log (ch.numSignalsFrom q T) / T) atTop (𝓝 (Real.log W)) := by
  obtain ⟨h1, h2, h3⟩ := ch.root_spec hcyc hW
  have hW0 : 0 < W := one_pos.trans_le h1
  obtain ⟨q', c, hc, hlow⟩ := ch.exists_le_numPaths_self h1 h2.ge
  obtain ⟨w, hw⟩ := hq q'
  refine tendsto_log_div h1 ⟨c / W ^ ch.duration w, by positivity, ?_⟩ fun x hx ↦ ?_
  · filter_upwards [eventually_ge_atTop (ch.duration w)] with T hT
    have h4 := hlow (T - ch.duration w) (by linarith)
    have h5 := ch.numPaths_le_numPaths_append (j := q') hw (T - ch.duration w)
    rw [sub_add_cancel] at h5
    rw [Real.rpow_sub hW0] at h4
    have h6 : ch.numPaths q q' (Set.Iic T) ≤ ch.numSignalsFrom q T := by
      rw [numSignalsFrom_eq_sum]
      exact single_le_sum (f := fun j ↦ ch.numPaths q j (Set.Iic T))
        (fun _ _ ↦ Nat.zero_le _) (mem_univ q')
    calc _ = c * (W ^ T / W ^ ch.duration w) := by ring
      _ ≤ _ := h4.trans (by exact_mod_cast h5.trans h6)
  · obtain ⟨K, hK⟩ := ch.exists_numSignals_le (h1.trans hx.le) (h3 x hx)
    exact ⟨K, Eventually.of_forall fun T ↦
      le_trans (by exact_mod_cast ch.numSignalsFrom_le_numSignals q T) (hK T)⟩

omit [Fintype Q] [Fintype A] [DecidableEq Q] in
/-- The capacity is nonnegative. -/
theorem HasCapacity.nonneg {ch : ConstrainedChannel Q A} {C : ℝ} (hC : ch.HasCapacity C) :
    0 ≤ C := by
  refine ge_of_tendsto hC ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  exact div_nonneg (Real.log_natCast_nonneg _) hT

/-- When the graph of the constraints has a cycle, `e ^ C` is the largest root of the determinant
equation, for the capacity `C`. -/
theorem HasCapacity.isGreatest_exp {ch : ConstrainedChannel Q A} {C : ℝ} (hC : ch.HasCapacity C)
    (hcyc : ch.HasCycle) :
    IsGreatest {x : ℝ | 0 < x ∧ (ch.durationMatrix x - 1).det = 0} (Real.exp C) := by
  obtain ⟨W, hW, hW1⟩ := ch.exists_isGreatest_det hcyc
  rwa [tendsto_nhds_unique hC (ch.hasCapacity_log hcyc hW), Real.exp_log (by linarith)]

/-- At `e ^ C`, for the capacity `C`, the Perron root is one, if the graph has a cycle. -/
theorem HasCapacity.perronRoot_exp {ch : ConstrainedChannel Q A} {C : ℝ} (hC : ch.HasCapacity C)
    (hcyc : ch.HasCycle) : (ch.durationMatrix (Real.exp C)).perronRoot = 1 :=
  ch.perronRoot_durationMatrix hcyc (hC.isGreatest_exp hcyc)

/-- Above `e ^ C`, for the capacity `C`, the Perron root is less than one. -/
theorem HasCapacity.perronRoot_lt_one {ch : ConstrainedChannel Q A} {C : ℝ}
    (hC : ch.HasCapacity C) {x : ℝ} (hx : Real.exp C < x) :
    (ch.durationMatrix x).perronRoot < 1 := by
  by_cases hcyc : ch.HasCycle
  · exact (ch.root_spec hcyc (hC.isGreatest_exp hcyc)).2.2 x hx
  · refine lt_of_le_of_lt ?_ (not_le.1 (mt ch.hasCycle_iff_one_le_perronRoot.2 hcyc))
    have hx1 : 1 ≤ x := (Real.one_le_exp hC.nonneg).trans hx.le
    refine Matrix.perronRoot_le_of_le (ch.durationMatrix_nonneg (by linarith)) fun i j ↦ ?_
    refine sum_le_sum fun a _ ↦ ?_
    rw [Real.one_rpow]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith [ch.dur_pos a])

/-- A channel without a cycle has the capacity zero. -/
theorem HasCapacity.hasCycle {ch : ConstrainedChannel Q A} {C : ℝ} (hC : ch.HasCapacity C)
    (h : 0 < C) : ch.HasCycle := by
  by_contra hcyc
  have h1 := not_le.1 (mt ch.hasCycle_iff_one_le_perronRoot.2 hcyc)
  obtain ⟨K, hK⟩ := ch.exists_numSignals_le le_rfl h1
  simp only [Real.one_rpow, mul_one] at hK
  have h0 : Tendsto (fun T : ℝ ↦ Real.log (max K 1) / T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine (le_of_tendsto_of_tendsto hC h0 ?_).not_gt h
  filter_upwards [eventually_ge_atTop 0] with T hT
  refine div_le_div_of_nonneg_right ?_ hT
  rcases (ch.numSignals T).eq_zero_or_pos with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact Real.log_nonneg (le_max_right _ _)
  · exact Real.log_le_log (by exact_mod_cast h) ((hK T).trans (le_max_left _ _))

/-- **The sum of `x ^ {-T(w)}` over the signals `w`.** If the Perron root of `durationMatrix x` is
less than one, the sums of `x ^ {-T(w)}`, `T(w)` the duration of `w`, over finite sets of signals
sent from a state are bounded. -/
theorem exists_sum_rpow_neg_duration_le {x : ℝ} (hx : 0 < x)
    (h : (ch.durationMatrix x).perronRoot < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : Q) (F : Finset (List A)), (∀ w ∈ F, ch.IsAllowedFrom q w) →
      ∑ w ∈ F, x ^ (-ch.duration w) ≤ K := by
  classical
  obtain ⟨v, hv, hv1⟩ := exists_one_add_mulVec_le (ch.durationMatrix_nonneg hx.le) h
  have key : ∀ (n : ℕ) (q : Q) (F : Finset (List A)), (∀ w ∈ F, ch.IsAllowedFrom q w) →
      (∀ w ∈ F, w.length < n) → ∑ w ∈ F, x ^ (-ch.duration w) ≤ v q := by
    intro n
    induction n with
    | zero =>
      intro q F _ hF
      rw [eq_empty_of_forall_notMem fun w hw ↦ absurd (hF w hw) (Nat.not_lt_zero _), sum_empty]
      exact hv q
    | succ n ih =>
      intro q F hF hn
      set G : A → Finset (List A) := fun a ↦
        F.preimage (List.cons a) (List.cons_injective.injOn)
      have hsub : F ⊆ insert [] (univ.biUnion fun a ↦ (G a).image (List.cons a)) := by
        intro w hw
        cases w with
        | nil => simp
        | cons a w => simp [G, hw]
      refine le_trans ?_ (hv1 q)
      rw [sum_durationMatrix_mul]
      calc _ ≤ ∑ w ∈ insert [] (univ.biUnion fun a ↦ (G a).image (List.cons a)),
            x ^ (-ch.duration w) :=
            sum_le_sum_of_subset_of_nonneg hsub fun w _ _ ↦ Real.rpow_nonneg hx.le _
        _ = 1 + ∑ a, ∑ w ∈ G a, x ^ (-ch.duration w) * x ^ (-ch.dur a) := by
            rw [sum_insert (by simp), sum_biUnion]
            · simp only [duration_nil, neg_zero, Real.rpow_zero]
              congr 1
              refine sum_congr rfl fun a _ ↦ ?_
              rw [sum_image List.cons_injective.injOn]
              refine sum_congr rfl fun w _ ↦ ?_
              rw [duration_cons, neg_add, Real.rpow_add hx, mul_comm]
            · intro a _ b _ hab
              refine disjoint_left.2 fun w hw hw' ↦ hab ?_
              simp only [mem_image] at hw hw'
              obtain ⟨u, -, rfl⟩ := hw
              obtain ⟨u', -, h'⟩ := hw'
              exact (List.cons.inj h').1.symm
        _ ≤ _ := by
            refine add_le_add le_rfl (sum_le_sum fun a _ ↦ ?_)
            rw [← sum_mul, ← sum_mul]
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx.le _)
            rcases hq : ch.next q a with _ | j
            · have hG : G a = ∅ := eq_empty_of_forall_notMem fun w hw ↦ by
                have := hF _ (mem_preimage.1 hw)
                simp [IsAllowedFrom, runFrom, hq] at this
              simp [hG]
            · refine (ih j (G a) (fun w hw ↦ ?_) fun w hw ↦ ?_).trans_eq
                (by simp [Finset.filter_eq])
              · have := hF _ (mem_preimage.1 hw)
                simpa [IsAllowedFrom, runFrom, hq] using this
              · simpa using hn _ (mem_preimage.1 hw)
  refine ⟨1 + ∑ q, v q, by linarith [sum_nonneg fun q (_ : q ∈ univ) ↦ hv q], fun q F hF ↦ ?_⟩
  refine (key (F.sup List.length + 1) q F hF fun w hw ↦
    Nat.lt_succ_of_le (le_sup (f := List.length) hw)).trans ?_
  linarith [single_le_sum (fun i _ ↦ hv i) (mem_univ q)]

/-- **The difference equations of the counts.** For `L > 0`, the number of blocks of duration `L`
ending in the state `j` is the sum, over the states `i` and the symbols `a` allowed in `i` and
leading to `j`, of the number of blocks of duration `L - dur a` ending in `i`. -/
theorem numBlocksEndingIn_eq_sum (j : Q) {L : ℝ} (hL : 0 < L) :
    ch.numBlocksEndingIn j L =
      ∑ i, ∑ a with ch.next i a = some j, ch.numBlocksEndingIn i (L - ch.dur a) := by
  classical
  have h : ∀ q, ch.numPaths q j {L} =
      ∑ i, ∑ a with ch.next i a = some j, ch.numPaths q i {L - ch.dur a} := fun q ↦ by
    rw [ch.numPaths_eq q j bddAbove_singleton, ite_eq_right (by simp [hL.ne]), zero_add]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun a _ ↦ congrArg _ ?_
    ext x
    simp [eq_sub_iff_add_eq]
  simp only [numBlocksEndingIn_eq_sum_numPaths, h]
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_comm

end ConstrainedChannel

end InformationTheory
