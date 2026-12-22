module

public import InformationTheory.Channels.HiddenMarkov
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Sources of blocks

A hidden Markov kernel `K` is a finite-state source whose lines are the triples `(v, l, v')` of a
state, a letter and the next state (`HMMKernel.toSource`).

A hidden Markov kernel `M` whose letters are blocks of `n + 1` letters gives a source of letters
(`HMMKernel.unblock`): its states are the triples `(s, x, j)` of the state `s` that follows the
block `x` being emitted and the place `j` in it; the letter `x j` is emitted, and after the last
letter of the block the next block and the state that follows it are drawn with `M`. Started with
the law of the first block and the state that follows it (`HMMKernel.unblockInit`), its first
`b (n + 1)` letters have the law of the first `b` blocks of `M`, placed one after the other.

When the blocks of `k` letters of a finite-state source are encoded by a function `enc` into blocks
of `n + 1` letters, the encoded blocks are emitted by a hidden Markov kernel on the states of the
source (`FiniteStateSource.encodeKernel`).

## Main definitions

* `InformationTheory.flattenBlocks`, `InformationTheory.flattenEquiv`
* `HMMKernel.toSource`, `HMMKernel.unblock`, `HMMKernel.unblockInit`
* `FiniteStateSource.encodeKernel`

## Main results

* `HMMKernel.letterLaw_toSource`
* `HMMKernel.law_unblock`
* `FiniteStateSource.emitFrom_encodeKernel`
-/

@[expose] public section

open Finset

namespace InformationTheory

/-- `b` blocks of `n` symbols as one sequence of `b n` symbols, block after block. -/
def flattenBlocks {α : Type*} {b n : ℕ} (w : Fin b → Fin n → α) : Fin (b * n) → α :=
  fun i ↦ w (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

/-- `flattenBlocks` as an equivalence. -/
def flattenEquiv (α : Type*) (b n : ℕ) : (Fin b → Fin n → α) ≃ (Fin (b * n) → α) :=
  (Equiv.curry (Fin b) (Fin n) α).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl α))

theorem flattenEquiv_apply {α : Type*} {b n : ℕ} (w : Fin b → Fin n → α) :
    flattenEquiv α b n w = flattenBlocks w := by
  funext i
  simp [flattenEquiv, flattenBlocks, Equiv.arrowCongr_apply]

theorem entropy_comp_flattenBlocks {α : Type*} [Fintype α] {b n : ℕ} (p : (Fin (b * n) → α) → ℝ) :
    entropy (fun w : Fin b → Fin n → α ↦ p (flattenBlocks w)) = entropy p := by
  rw [← entropy_comp_equiv (flattenEquiv α b n) p]
  simp only [flattenEquiv_apply]

theorem sum_comp_flattenBlocks {α M : Type*} [Fintype α] [AddCommMonoid M] {b n : ℕ}
    (f : (Fin (b * n) → α) → M) :
    ∑ w : Fin b → Fin n → α, f (flattenBlocks w) = ∑ x, f x := by
  rw [← (flattenEquiv α b n).sum_comp f]
  simp only [flattenEquiv_apply]

theorem ofFn_flattenBlocks {α : Type*} {b n : ℕ} (w : Fin b → Fin n → α) :
    List.ofFn (flattenBlocks w) = (List.ofFn fun i ↦ List.ofFn (w i)).flatten := by
  rw [List.ofFn_mul]
  congr 2
  funext i
  congr 1
  funext j
  have h : finProdFinEquiv.symm ⟨i * n + j, by
      calc (i : ℕ) * n + j < (i + 1) * n := by rw [Nat.add_mul, one_mul]; omega
        _ ≤ b * n := Nat.mul_le_mul_right _ i.2⟩ = (i, j) := by
    rw [Equiv.symm_apply_eq]
    ext
    simp only [finProdFinEquiv_apply_val]
    ring
  simp only [flattenBlocks, h]

theorem ofFn_flattenBlocks_succ {α : Type*} {b n : ℕ} (w : Fin (b + 1) → Fin n → α) :
    List.ofFn (flattenBlocks w) = List.ofFn (w 0) ++ List.ofFn (flattenBlocks (Fin.tail w)) := by
  rw [ofFn_flattenBlocks, ofFn_flattenBlocks, List.ofFn_succ, List.flatten_cons]
  rfl

namespace HMMKernel

variable {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V] [DecidableEq L]

omit [DecidableEq V] [DecidableEq L] in
theorem ext_prob {K K' : HMMKernel V L} (h : K.prob = K'.prob) : K = K' := by
  cases K
  cases K'
  simp only at h
  subst h
  rfl

/-- A hidden Markov kernel as a finite-state source: its lines are the triples `(v, l, v')`, from
`v` to `v'`, labelled `l`, with the probability `K.prob v l v'`. -/
noncomputable def toSource (K : HMMKernel V L) : FiniteStateSource V (V × L × V) L where
  fromState e := e.1
  toState e := e.2.2
  label e := e.2.1
  prob e := K.prob e.1 e.2.1 e.2.2
  prob_nonneg e := K.prob_nonneg _ _ _
  sum_prob v := by
    rw [sum_filter, Fintype.sum_prod_type, Fintype.sum_eq_single v fun u hu ↦ by simp [hu]]
    simp only [ite_true]
    rw [Fintype.sum_prod_type]
    exact K.sum_prob v

theorem toSource_hmmKernel (K : HMMKernel V L) : K.toSource.hmmKernel = K := by
  refine ext_prob (funext fun v ↦ funext fun l ↦ funext fun v' ↦ ?_)
  simp only [FiniteStateSource.hmmKernel]
  rw [sum_filter, Fintype.sum_eq_single (v, l, v') fun e he ↦ ?_]
  · simp [toSource]
  · rw [ite_eq_right_iff]
    rintro ⟨h1, h2, h3⟩
    exact absurd (Prod.ext h1 (Prod.ext h3 h2)) he

/-- The letters of `toSource` have the law of the letters of the kernel. -/
theorem letterLaw_toSource (K : HMMKernel V L) (μ : V → ℝ) {N : ℕ} (w : Fin N → L) :
    K.toSource.letterLaw μ w = K.law μ N w := by
  rw [FiniteStateSource.letterLaw_eq_law, toSource_hmmKernel]

theorem toSource_stateMatrix (K : HMMKernel V L) : K.toSource.stateMatrix = K.stateMatrix := by
  rw [← FiniteStateSource.hmmKernel_stateMatrix, toSource_hmmKernel]

section Unblock

variable {n : ℕ} (M : HMMKernel V (Fin (n + 1) → L))

/-- The source of the letters of the blocks of `M`: in the state `(s, x, j)` the letter `x j` is
emitted; before the last letter the place moves to `j + 1`, and at the last letter the next block
`x'` and the state `s'` that follows it are drawn with the probability `M.prob s x' s'`. -/
noncomputable def unblock : HMMKernel (V × (Fin (n + 1) → L) × Fin (n + 1)) L where
  prob z l z' :=
    if (z.2.2 : ℕ) < n then (if l = z.2.1 z.2.2 ∧ z' = (z.1, z.2.1, z.2.2 + 1) then 1 else 0)
    else if l = z.2.1 z.2.2 ∧ z'.2.2 = 0 then M.prob z.1 z'.2.1 z'.1 else 0
  prob_nonneg z l z' := by
    split_ifs <;> first | exact zero_le_one | exact le_rfl | exact M.prob_nonneg _ _ _
  sum_prob z := by
    split_ifs with h
    · rw [sum_eq_single (z.2.1 z.2.2) (fun l _ hl ↦ sum_eq_zero fun z' _ ↦
        ite_eq_right_iff.2 fun h' ↦ absurd h'.1 hl) (by simp)]
      simp
    · rw [sum_eq_single (z.2.1 z.2.2) (fun l _ hl ↦ sum_eq_zero fun z' _ ↦
        ite_eq_right_iff.2 fun h' ↦ absurd h'.1 hl) (by simp)]
      simp only [true_and]
      have h1 : ∀ s' : V, ∀ x' : Fin (n + 1) → L, (∑ j' : Fin (n + 1),
          if j' = 0 then M.prob z.1 x' s' else 0) = M.prob z.1 x' s' := fun s' x' ↦ by simp
      calc (∑ z' : V × (Fin (n + 1) → L) × Fin (n + 1),
            if z'.2.2 = 0 then M.prob z.1 z'.2.1 z'.1 else 0)
          = ∑ s' : V, ∑ x' : Fin (n + 1) → L, ∑ j' : Fin (n + 1),
            if j' = 0 then M.prob z.1 x' s' else 0 := by
            simp only [Fintype.sum_prod_type]
        _ = ∑ s' : V, ∑ x' : Fin (n + 1) → L, M.prob z.1 x' s' := by simp only [h1]
        _ = 1 := by rw [Finset.sum_comm]; exact M.sum_prob z.1

/-- The law of the first state of `unblock`: the first block and the state that follows it, drawn
from the law `μ` of the state of `M`, at the place `0`. -/
noncomputable def unblockInit (μ : V → ℝ) : V × (Fin (n + 1) → L) × Fin (n + 1) → ℝ :=
  fun z ↦ if z.2.2 = 0 then ∑ s₀, μ s₀ * M.prob s₀ z.2.1 z.1 else 0

omit [DecidableEq V] [DecidableEq L] in
theorem unblockInit_isProb {μ : V → ℝ} (hμ : (∀ v, 0 ≤ μ v) ∧ ∑ v, μ v = 1) :
    (∀ z, 0 ≤ M.unblockInit μ z) ∧ ∑ z, M.unblockInit μ z = 1 := by
  refine ⟨fun z ↦ ?_, ?_⟩
  · simp only [unblockInit]
    split_ifs
    · exact sum_nonneg fun s _ ↦ mul_nonneg (hμ.1 s) (M.prob_nonneg _ _ _)
    · exact le_rfl
  · have h1 : ∀ s : V, ∀ x : Fin (n + 1) → L, (∑ j : Fin (n + 1),
        if j = 0 then ∑ s₀, μ s₀ * M.prob s₀ x s else 0) = ∑ s₀, μ s₀ * M.prob s₀ x s :=
      fun s x ↦ by simp
    calc ∑ z, M.unblockInit μ z
        = ∑ s : V, ∑ x : Fin (n + 1) → L, ∑ j : Fin (n + 1),
          if j = 0 then ∑ s₀, μ s₀ * M.prob s₀ x s else 0 := by
          simp only [unblockInit, Fintype.sum_prod_type]
      _ = ∑ s : V, ∑ x : Fin (n + 1) → L, ∑ s₀, μ s₀ * M.prob s₀ x s := by simp only [h1]
      _ = ∑ x : Fin (n + 1) → L, ∑ s : V, ∑ s₀, μ s₀ * M.prob s₀ x s := Finset.sum_comm
      _ = ∑ x : Fin (n + 1) → L, ∑ s₀, ∑ s : V, μ s₀ * M.prob s₀ x s :=
          sum_congr rfl fun x _ ↦ Finset.sum_comm
      _ = ∑ s₀, ∑ x : Fin (n + 1) → L, ∑ s : V, μ s₀ * M.prob s₀ x s := Finset.sum_comm
      _ = ∑ s₀, μ s₀ * ∑ x : Fin (n + 1) → L, ∑ s : V, M.prob s₀ x s := by simp only [mul_sum]
      _ = 1 := by simp [M.sum_prob, hμ.2]

/-- From the place `j`, `m + 1` letters before the end of the block `x`, the letters `u` are
emitted only if they are the rest of `x`; then the next block and state are drawn with `M`. -/
theorem emitFrom_unblock (m : ℕ) : ∀ (j : ℕ) (hj : j + m = n) (s : V) (x : Fin (n + 1) → L)
    (u : Fin (m + 1) → L) (l : List L),
    M.unblock.emitFrom (s, x, ⟨j, by omega⟩) (List.ofFn u ++ l) =
      (if ∀ i : Fin (m + 1), u i = x ⟨j + i, by omega⟩ then 1 else 0) *
        ∑ s', ∑ x', M.prob s x' s' * M.unblock.emitFrom (s', x', 0) l := by
  induction m with
  | zero =>
    intro j hj s x u l
    rw [List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append, emitFrom]
    have hjn : ¬ (j < n) := by omega
    have hcond : (∀ i : Fin (0 + 1), u i = x ⟨j + i, by omega⟩) ↔ u 0 = x ⟨j, by omega⟩ := by
      constructor
      · intro h; simpa using h 0
      · intro h i; rw [Fin.fin_one_eq_zero i]; simpa using h
    simp only [hcond]
    by_cases hu : u 0 = x ⟨j, by omega⟩
    · simp only [unblock, hjn, ite_false, hu, true_and, ite_true, one_mul, ite_mul, zero_mul,
        Fintype.sum_prod_type]
      refine sum_congr rfl fun s' _ ↦ sum_congr rfl fun x' _ ↦ ?_
      rw [sum_eq_single (0 : Fin (n + 1)) (fun j' _ hj' ↦ by simp [hj']) (by simp)]
      simp
    · simp only [unblock, hjn, ite_false, hu, false_and, ite_false, zero_mul, sum_const_zero]
  | succ m ih =>
    intro j hj s x u l
    rw [List.ofFn_succ, List.cons_append, emitFrom]
    have hjn : j < n := by omega
    have hnext : ((⟨j, by omega⟩ : Fin (n + 1)) + 1) = ⟨j + 1, by omega⟩ := by
      ext
      rw [Fin.val_add_one_of_lt (show (⟨j, by omega⟩ : Fin (n + 1)) < Fin.last n by
        rw [Fin.lt_def, Fin.val_last]; exact hjn)]
    have hcond : (∀ i : Fin (m + 1 + 1), u i = x ⟨j + i, by omega⟩) ↔
        u 0 = x ⟨j, by omega⟩ ∧ ∀ i : Fin (m + 1), u i.succ = x ⟨j + 1 + i, by omega⟩ := by
      rw [Fin.forall_fin_succ]
      simp only [Fin.val_zero, add_zero, Fin.val_succ]
      constructor
      · rintro ⟨h0, h⟩
        exact ⟨h0, fun i ↦ by rw [h i]; congr 1; ext; simp; omega⟩
      · rintro ⟨h0, h⟩
        exact ⟨h0, fun i ↦ by rw [h i]; congr 1; ext; simp; omega⟩
    by_cases hu : u 0 = x ⟨j, by omega⟩
    · have h1 : ∀ z' : V × (Fin (n + 1) → L) × Fin (n + 1),
          M.unblock.prob (s, x, ⟨j, by omega⟩) (u 0) z' =
            if z' = (s, x, ⟨j + 1, by omega⟩) then 1 else 0 := fun z' ↦ by
        simp only [unblock, hjn, ite_true, hu, true_and, hnext]
      simp only [h1, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
      have := ih (j + 1) (by omega) s x (fun i ↦ u i.succ) l
      rw [this]
      simp only [hcond, hu, true_and, ite_mul, one_mul, zero_mul]
    · have h1 : ∀ z' : V × (Fin (n + 1) → L) × Fin (n + 1),
          M.unblock.prob (s, x, ⟨j, by omega⟩) (u 0) z' = 0 := fun z' ↦ by
        simp [unblock, hjn, hu]
      simp only [h1, zero_mul, sum_const_zero, hcond, hu, false_and, ite_false]

/-- At the start of the block `x`, the letters `u` of a whole block are emitted only if `u = x`. -/
theorem emitFrom_unblock_zero (s : V) (x u : Fin (n + 1) → L) (l : List L) :
    M.unblock.emitFrom (s, x, 0) (List.ofFn u ++ l) =
      (if u = x then 1 else 0) * ∑ s', ∑ x', M.prob s x' s' * M.unblock.emitFrom (s', x', 0) l := by
  have h := M.emitFrom_unblock n 0 (zero_add n) s x u l
  have hc : (∀ i : Fin (n + 1), u i = x ⟨0 + i, by omega⟩) ↔ u = x := by
    rw [funext_iff]
    simp
  simp only [hc, Fin.zero_eta] at h
  exact h

theorem sum_emitFrom_unblock {b : ℕ} (s : V) (y : Fin b → Fin (n + 1) → L) :
    ∑ s', ∑ x', M.prob s x' s' * M.unblock.emitFrom (s', x', 0) (List.ofFn (flattenBlocks y)) =
      M.emitFrom s (List.ofFn y) := by
  induction b generalizing s with
  | zero =>
    have h : List.ofFn (flattenBlocks y) = [] := by rw [ofFn_flattenBlocks]; simp
    rw [h, List.ofFn_zero]
    simp only [emitFrom, mul_one]
    rw [Finset.sum_comm]
    exact M.sum_prob s
  | succ b ih =>
    rw [ofFn_flattenBlocks_succ]
    conv_rhs => rw [List.ofFn_succ, emitFrom]
    simp_rw [M.emitFrom_unblock_zero, ih]
    refine sum_congr rfl fun s' _ ↦ ?_
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
    rfl

/-- The first `b (n + 1)` letters of `unblock` have the law of the first `b` blocks of `M`. -/
theorem law_unblock (μ : V → ℝ) {b : ℕ} (y : Fin b → Fin (n + 1) → L) :
    M.unblock.law (M.unblockInit μ) (b * (n + 1)) (flattenBlocks y) = M.law μ b y := by
  have h1 : ∀ s : V, ∀ x : Fin (n + 1) → L, (∑ j : Fin (n + 1),
      (if j = 0 then ∑ s₀, μ s₀ * M.prob s₀ x s else 0) *
        M.unblock.emitFrom (s, x, j) (List.ofFn (flattenBlocks y))) =
      (∑ s₀, μ s₀ * M.prob s₀ x s) * M.unblock.emitFrom (s, x, 0) (List.ofFn (flattenBlocks y)) :=
    fun s x ↦ by simp
  calc M.unblock.law (M.unblockInit μ) (b * (n + 1)) (flattenBlocks y)
      = ∑ s : V, ∑ x : Fin (n + 1) → L, (∑ s₀, μ s₀ * M.prob s₀ x s) *
          M.unblock.emitFrom (s, x, 0) (List.ofFn (flattenBlocks y)) := by
        simp only [law, unblockInit, Fintype.sum_prod_type, h1]
    _ = ∑ s₀, μ s₀ * ∑ s : V, ∑ x : Fin (n + 1) → L,
          M.prob s₀ x s * M.unblock.emitFrom (s, x, 0) (List.ofFn (flattenBlocks y)) := by
        simp only [sum_mul, mul_sum]
        calc ∑ s : V, ∑ x : Fin (n + 1) → L, ∑ s₀, μ s₀ * M.prob s₀ x s *
              M.unblock.emitFrom (s, x, 0) (List.ofFn (flattenBlocks y))
            = ∑ s : V, ∑ s₀, ∑ x : Fin (n + 1) → L, μ s₀ * M.prob s₀ x s *
              M.unblock.emitFrom (s, x, 0) (List.ofFn (flattenBlocks y)) :=
              sum_congr rfl fun s _ ↦ Finset.sum_comm
          _ = ∑ s₀, ∑ s : V, ∑ x : Fin (n + 1) → L, μ s₀ * M.prob s₀ x s *
              M.unblock.emitFrom (s, x, 0) (List.ofFn (flattenBlocks y)) := Finset.sum_comm
          _ = _ := sum_congr rfl fun s₀ _ ↦ sum_congr rfl fun s _ ↦ sum_congr rfl fun x _ ↦
              by ring
    _ = M.law μ b y := by
        simp only [sum_emitFrom_unblock, law]

end Unblock

end HMMKernel

namespace FiniteStateSource

variable {S E A X : Type*} [Fintype S] [Fintype E] [Fintype A] [Fintype X] [DecidableEq S]
  [DecidableEq A] [DecidableEq X] (F : FiniteStateSource S E A) {k n : ℕ}
  (enc : (Fin k → A) → Fin n → X)

/-- The blocks of `k` letters of `F`, encoded by `enc` into blocks of `n` letters: from the state
`s`, the block `x` is emitted and the state moves to `s'` with the probability that `F` emits from
`s` a block of `k` letters encoded as `x` and ends in `s'`. -/
noncomputable def encodeKernel : HMMKernel S (Fin n → X) where
  prob s x s' := ∑ w with enc w = x, F.hmmKernel.emitTo s (List.ofFn w) s'
  prob_nonneg s x s' := sum_nonneg fun w _ ↦ F.hmmKernel.emitTo_nonneg _ _ _
  sum_prob s := by
    calc ∑ x : Fin n → X, ∑ s' : S, ∑ w with enc w = x, F.hmmKernel.emitTo s (List.ofFn w) s'
        = ∑ s' : S, ∑ x : Fin n → X, ∑ w with enc w = x,
            F.hmmKernel.emitTo s (List.ofFn w) s' := Finset.sum_comm
      _ = ∑ s' : S, ∑ w : Fin k → A, F.hmmKernel.emitTo s (List.ofFn w) s' :=
          sum_congr rfl fun s' _ ↦ sum_fiberwise univ enc _
      _ = ∑ w : Fin k → A, ∑ s' : S, F.hmmKernel.emitTo s (List.ofFn w) s' := Finset.sum_comm
      _ = ∑ w : Fin k → A, F.hmmKernel.emitFrom s (List.ofFn w) :=
          sum_congr rfl fun w _ ↦ (F.hmmKernel.emitFrom_eq_sum_emitTo s _).symm
      _ = 1 := F.hmmKernel.sum_emitFrom s k

theorem encodeKernel_prob (s : S) (x : Fin n → X) (s' : S) :
    (F.encodeKernel enc).prob s x s' = ∑ w with enc w = x, F.hmmKernel.emitTo s (List.ofFn w) s' :=
  rfl

/-- The encoded blocks `y` are emitted with the total probability of the blocks of letters of `F`
that are encoded as `y`. -/
theorem emitFrom_encodeKernel (s : S) {b : ℕ} (y : Fin b → Fin n → X) :
    (F.encodeKernel enc).emitFrom s (List.ofFn y) =
      ∑ w : Fin b → Fin k → A with ∀ j, enc (w j) = y j,
        F.hmmKernel.emitFrom s (List.ofFn (flattenBlocks w)) := by
  induction b generalizing s with
  | zero => simp [HMMKernel.emitFrom]
  | succ b ih =>
    rw [List.ofFn_succ, HMMKernel.emitFrom]
    simp_rw [encodeKernel_prob, ih]
    rw [sum_filter (s := univ), sum_block_cons]
    have hR : ∀ (w₀ : Fin k → A) (w' : Fin b → Fin k → A),
        (if ∀ j : Fin (b + 1), enc ((Fin.cons w₀ w' : Fin (b + 1) → Fin k → A) j) = y j then
          F.hmmKernel.emitFrom s
            (List.ofFn (flattenBlocks (Fin.cons w₀ w' : Fin (b + 1) → Fin k → A))) else 0) =
        if enc w₀ = y 0 then (if ∀ j, enc (w' j) = y j.succ then
          ∑ v', F.hmmKernel.emitTo s (List.ofFn w₀) v' *
            F.hmmKernel.emitFrom v' (List.ofFn (flattenBlocks w')) else 0) else 0 := by
      intro w₀ w'
      simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
      rw [ofFn_flattenBlocks_succ, HMMKernel.emitFrom_append]
      simp only [Fin.cons_zero, Fin.tail_cons]
      by_cases h0 : enc w₀ = y 0 <;> by_cases h1 : ∀ j, enc (w' j) = y j.succ <;> simp [h0, h1]
    simp_rw [hR]
    simp only [sum_filter, sum_mul, mul_sum]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext w'; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun w₀ _ ↦ sum_congr rfl fun w' _ ↦ ?_
    by_cases h0 : enc w₀ = y 0 <;> by_cases h1 : ∀ j, enc (w' j) = y j.succ <;> simp [h0, h1]

/-- The law of the encoded blocks, from the law `μ` of the state of `F`. -/
theorem law_encodeKernel (μ : S → ℝ) {b : ℕ} (y : Fin b → Fin n → X) :
    (F.encodeKernel enc).law μ b y =
      ∑ w : Fin b → Fin k → A with ∀ j, enc (w j) = y j, F.letterLaw μ (flattenBlocks w) := by
  simp only [HMMKernel.law, emitFrom_encodeKernel, F.letterLaw_eq_law, mul_sum]
  rw [Finset.sum_comm]

end FiniteStateSource

end InformationTheory
