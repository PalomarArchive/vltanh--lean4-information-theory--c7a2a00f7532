module

public import InformationTheory.Entropy.Basic
public import InformationTheory.Sources.MostProbable
public import InformationTheory.Sources.TypicalSet
public import MarkovChains.Basic
public import MarkovChains.LargeNumbers.TransitionCount
public import MarkovChains.Period.Basic
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Unifilar finite-state sources

A unifilar finite-state source has a finite set of states `S` and an alphabet `A`. In the state `s`
it produces the letter `a` with probability `pₛ(a)` and moves to the state `next s a`, a function of
the state and the letter. The states form a Markov chain with transition matrix
`P s t = ∑_{next s a = t} pₛ(a)` (`UnifilarSource.stateMatrix`). With a stationary law `π` of the
states, the entropy of the source is `H = ∑ₛ πₛ H(pₛ)` per letter.

## Main definitions

* `InformationTheory.UnifilarSource S A`
* `UnifilarSource.probFrom s w`: the probability that the source started in `s` produces first the
  letters of `w`; `UnifilarSource.wordProb μ w`: the same with the law `μ` of the initial state.
* `UnifilarSource.stateMatrix`, `UnifilarSource.entropy`.
* `UnifilarSource.IsErgodic`: the graph of the lines of positive probability is strongly connected
  and the lengths of its circuits have greatest common divisor one.
* `UnifilarSource.blockEntropy π N`: `G_N = -(1/N) ∑_B p(B) log p(B)` over the blocks of `N`
  letters.
* `UnifilarSource.condLetterEntropy π N`: `F_N`, the conditional entropy of a letter given the
  `N - 1` letters before it.
* `UnifilarSource.iid p`: the source of independent letters with the law `p`.
* `UnifilarSource.lineCount i b s w`: the number of times the line from `i` with the letter `b` is
  traversed from the state `s` along the letters `w`.
* `UnifilarSource.IsLetterProcess`: a process on a probability space with the source's
  finite-dimensional laws.

## Main results

* `UnifilarSource.isErgodic_iff_isPrimitive`
* `UnifilarSource.iid_isErgodic`, `UnifilarSource.iid_isStationary`, `UnifilarSource.iid_entropy`,
  `UnifilarSource.iid_wordProb`: the source of independent letters.
* `UnifilarSource.probFrom_eq_prod_pow`: the probability of a sequence is the product of the
  probabilities of the lines, raised to the numbers of times they are traversed.
* `UnifilarSource.tendsto_sum_probFrom_lineCount`: the law of large numbers for these numbers.
* `UnifilarSource.isEquipartitioned_wordProb_of_lineCount`: the equipartition of the sequences from
  the convergence in probability of the frequencies of the lines.
* `UnifilarSource.tendsto_sum_wordProb_not_typical`: the asymptotic equipartition property.
* `UnifilarSource.tendsto_log_numToAccumulate`: the number of most probable sequences of probability
  `q` grows like `exp (N H)`.
* `UnifilarSource.antitone_blockEntropy`, `UnifilarSource.tendsto_blockEntropy`,
  `UnifilarSource.entropy_le_blockEntropy`: `G_N` decreases to `H`.
* `UnifilarSource.condLetterEntropy_eq`, `UnifilarSource.blockEntropy_eq_sum`,
  `UnifilarSource.antitone_condLetterEntropy`, `UnifilarSource.condLetterEntropy_le_blockEntropy`,
  `UnifilarSource.tendsto_condLetterEntropy`: `F_N` and its relations with `G_N`.
* `UnifilarSource.ae_tendsto_wordFrequency`: the frequencies of words along a sequence tend almost
  surely to their stationary probabilities.

These are the results of Shannon (1948) on the entropy of a discrete source; see also Cover and
Thomas, *Elements of Information Theory*, Chapters 3 and 4.
-/

@[expose] public section

open Filter Topology Finset MeasureTheory

namespace InformationTheory

/-- A unifilar finite-state source: in the state `s` it produces the letter `a` with probability
`prob s a` and moves to the state `next s a`. -/
structure UnifilarSource (S A : Type*) [Fintype A] where
  /-- The probability `pₛ(a)` that the letter `a` is produced in the state `s`. -/
  prob : S → A → ℝ
  prob_nonneg : ∀ s a, 0 ≤ prob s a
  sum_prob : ∀ s, ∑ a, prob s a = 1
  /-- The state that follows the state `s` when the letter `a` is produced. -/
  next : S → A → S

namespace UnifilarSource

variable {S A : Type*} [Fintype S] [Fintype A]

/-- The state reached from `s` after the letters of `w`. -/
def stateAfter (src : UnifilarSource S A) (s : S) (w : List A) : S :=
  w.foldl src.next s

/-- The probability that the source, started in the state `s`, produces first the letters of
`w`. -/
noncomputable def probFrom (src : UnifilarSource S A) : S → List A → ℝ
  | _, [] => 1
  | s, a :: w => src.prob s a * src.probFrom (src.next s a) w

/-- The probability that the source, with the law `μ` of its initial state, produces first the
letters `w 0, …, w (N - 1)`. -/
noncomputable def wordProb (src : UnifilarSource S A) (μ : S → ℝ) {N : ℕ} (w : Fin N → A) : ℝ :=
  ∑ s, μ s * src.probFrom s (List.ofFn w)

/-- The entropy of the source per letter, `H = ∑ₛ πₛ Hₛ`, where `Hₛ = -∑ₐ pₛ(a) log pₛ(a)` is the
entropy of the letter produced in the state `s` and `π` is the law of the state. -/
noncomputable def entropy (src : UnifilarSource S A) (π : S → ℝ) : ℝ :=
  ∑ s, π s * InformationTheory.entropy (src.prob s)

/-- `G_N = -(1/N) ∑_B p(B) log p(B)`, over the blocks `B` of `N` letters, with the law `π` of the
initial state. -/
noncomputable def blockEntropy (src : UnifilarSource S A) (π : S → ℝ) (N : ℕ) : ℝ :=
  InformationTheory.entropy (fun w : Fin N → A ↦ src.wordProb π w) / N

/-- `F_N = -∑_{B, a} p(B, a) log p_B(a)`, over the blocks `B` of `N - 1` letters and the letters
`a`: the conditional entropy of the `N`-th letter given the `N - 1` letters before it (for
`N ≥ 1`). -/
noncomputable def condLetterEntropy (src : UnifilarSource S A) (π : S → ℝ) (N : ℕ) : ℝ :=
  condEntropy fun Ba : (Fin (N - 1) → A) × A ↦ src.wordProb π (Fin.snoc Ba.1 Ba.2)

/-- The entropy of the source is `-∑_{s, a} πₛ pₛ(a) log pₛ(a)`. -/
theorem entropy_eq (src : UnifilarSource S A) (π : S → ℝ) :
    src.entropy π = -∑ s, ∑ a, π s * src.prob s a * Real.log (src.prob s a) := by
  simp only [entropy, InformationTheory.entropy, Real.negMulLog, mul_sum, ← sum_neg_distrib]
  exact sum_congr rfl fun s _ ↦ sum_congr rfl fun a _ ↦ by ring

section Words

variable (src : UnifilarSource S A)

omit [Fintype S] in
theorem probFrom_nonneg (s : S) (w : List A) : 0 ≤ src.probFrom s w := by
  induction w generalizing s with
  | nil => exact zero_le_one
  | cons a w ih => exact mul_nonneg (src.prob_nonneg s a) (ih _)

omit [Fintype S] in
theorem probFrom_append (s : S) (u v : List A) :
    src.probFrom s (u ++ v) = src.probFrom s u * src.probFrom (src.stateAfter s u) v := by
  induction u generalizing s with
  | nil => simp [probFrom, stateAfter]
  | cons a u ih =>
    simp only [List.cons_append, probFrom, ih, mul_assoc]
    rfl

omit [Fintype S] in
theorem stateAfter_append (s : S) (u v : List A) :
    src.stateAfter s (u ++ v) = src.stateAfter (src.stateAfter s u) v :=
  List.foldl_append

omit [Fintype A] in
theorem ofFn_block_cons {N : ℕ} (a : A) (w : Fin N → A) :
    List.ofFn (Fin.cons a w : Fin (N + 1) → A) = a :: List.ofFn w := by
  simp [List.ofFn_succ]

omit [Fintype A] in
theorem ofFn_block_snoc {N : ℕ} (w : Fin N → A) (a : A) :
    List.ofFn (Fin.snoc w a : Fin (N + 1) → A) = List.ofFn w ++ [a] := by
  rw [List.ofFn_succ', List.concat_eq_append]
  simp

omit [Fintype S] in
theorem probFrom_cons {N : ℕ} (s : S) (a : A) (w : Fin N → A) :
    src.probFrom s (List.ofFn (Fin.cons a w : Fin (N + 1) → A)) =
      src.prob s a * src.probFrom (src.next s a) (List.ofFn w) := by
  rw [ofFn_block_cons, probFrom]

omit [Fintype S] in
theorem sum_probFrom_snoc {N : ℕ} (s : S) (w : Fin N → A) :
    ∑ a, src.probFrom s (List.ofFn (Fin.snoc w a : Fin (N + 1) → A)) =
      src.probFrom s (List.ofFn w) := by
  simp only [ofFn_block_snoc, probFrom_append, probFrom, mul_one, ← mul_sum, src.sum_prob]

omit [Fintype S] in
/-- The probabilities of the sequences of `N` letters from a given state sum to one. -/
theorem sum_probFrom (s : S) (N : ℕ) : ∑ w : Fin N → A, src.probFrom s (List.ofFn w) = 1 := by
  induction N with
  | zero => simp [probFrom]
  | succ N ih => simp only [sum_block_snoc, sum_probFrom_snoc, ih]

/-- The letters of a source with a law of the initial state have a consistent family of laws. -/
theorem isConsistentLaw_wordProb {π : S → ℝ} (hπ : (∀ s, 0 ≤ π s) ∧ ∑ s, π s = 1) :
    IsConsistentLaw fun N (w : Fin N → A) ↦ src.wordProb π w where
  nonneg N w := sum_nonneg fun s _ ↦ mul_nonneg (hπ.1 s) (src.probFrom_nonneg s _)
  zero w := by simp [wordProb, probFrom, hπ.2]
  sum_snoc N w := by
    simp only [wordProb]
    rw [sum_comm]
    simp only [← mul_sum, sum_probFrom_snoc]

end Words

/-- The source of independent letters with the law `p`: a single state. -/
def iid (p : A → ℝ) (hp : (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1) : UnifilarSource Unit A where
  prob _ := p
  prob_nonneg _ := hp.1
  sum_prob _ := hp.2
  next _ _ := ()

/-- The entropy of a source of independent letters is the entropy of the law of a letter. -/
theorem iid_entropy (p : A → ℝ) (hp : (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1) :
    (iid p hp).entropy (fun _ ↦ 1) = InformationTheory.entropy p := by
  simp [entropy, iid]

/-- The letters of the source `iid p` are independent, of law `p`. -/
theorem iid_wordProb (p : A → ℝ) (hp : (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1) {N : ℕ} (w : Fin N → A) :
    (iid p hp).wordProb (fun _ ↦ 1) w = ∏ k, p (w k) := by
  have h : ∀ l : List A, (iid p hp).probFrom () l = (l.map p).prod := fun l ↦ by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, List.prod_cons, ← ih]; rfl
  simp [wordProb, h, List.map_ofFn, List.prod_ofFn]

variable [DecidableEq S]

/-- The transition matrix of the states: `P s t = ∑_{next s a = t} pₛ(a)`. -/
noncomputable def stateMatrix (src : UnifilarSource S A) : Matrix S S ℝ :=
  fun s t ↦ ∑ a with src.next s a = t, src.prob s a

/-- The source is ergodic: the graph whose lines are the transitions of positive probability is
strongly connected, and the lengths of its circuits have greatest common divisor one. -/
def IsErgodic (src : UnifilarSource S A) : Prop :=
  src.stateMatrix.IsIrreducible ∧ src.stateMatrix.IsCircuitGcd 1

variable (src : UnifilarSource S A)

omit [Fintype S] in
theorem stateMatrix_nonneg (s t : S) : 0 ≤ src.stateMatrix s t :=
  sum_nonneg fun a _ ↦ src.prob_nonneg s a

theorem stateMatrix_mem_rowStochastic : src.stateMatrix ∈ Matrix.rowStochastic ℝ S :=
  Matrix.mem_rowStochastic_iff_sum.2 ⟨src.stateMatrix_nonneg, fun s ↦ by
    simp only [stateMatrix]
    rw [sum_fiberwise, src.sum_prob]⟩

/-- The mean over the next letter of a function of the next state. -/
theorem sum_prob_mul_next (s : S) (f : S → ℝ) :
    ∑ a, src.prob s a * f (src.next s a) = ∑ t, src.stateMatrix s t * f t := by
  simp only [stateMatrix, sum_mul]
  rw [← sum_fiberwise univ (src.next s)]
  exact sum_congr rfl fun t _ ↦ sum_congr rfl fun a ha ↦ by rw [(mem_filter.1 ha).2]

/-- The source is ergodic exactly when its state matrix is primitive. -/
theorem isErgodic_iff_isPrimitive [Nonempty S] :
    src.IsErgodic ↔ src.stateMatrix.IsPrimitive :=
  (Matrix.isPrimitive_iff_isIrreducible_and_isCircuitGcd_one src.stateMatrix_nonneg).symm

omit [Fintype S] [DecidableEq S] in
/-- A source of independent letters is ergodic. -/
theorem iid_isErgodic (p : A → ℝ) (hp : (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1) :
    (iid p hp).IsErgodic :=
  (isErgodic_iff_isPrimitive _).2 ⟨(iid p hp).stateMatrix_nonneg, 1, one_pos, fun i j ↦ by
    simp [stateMatrix, iid, hp.2]⟩

omit [Fintype S] [DecidableEq S] in
/-- The stationary law of the single state of a source of independent letters. -/
theorem iid_isStationary (p : A → ℝ) (hp : (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1) :
    MarkovChain.IsStationary (iid p hp).stateMatrix fun _ ↦ 1 :=
  ⟨fun _ ↦ zero_le_one, by simp, funext fun j ↦ by
    simp [Matrix.vecMul, dotProduct, stateMatrix, iid, hp.2]⟩

/-- After one letter, a source started with the law `μ` is the source started with the law of the
second state. -/
theorem sum_wordProb_cons (μ : S → ℝ) {N : ℕ} (w : Fin N → A) :
    ∑ a, src.wordProb μ (Fin.cons a w : Fin (N + 1) → A) =
      src.wordProb (Matrix.vecMul μ src.stateMatrix) w := by
  simp only [wordProb, probFrom_cons]
  rw [sum_comm]
  simp only [← mul_sum, src.sum_prob_mul_next _ fun t ↦ src.probFrom t (List.ofFn w)]
  simp only [Matrix.vecMul, dotProduct, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

/-- After `m` letters, a source started with the law `μ` is the source started with the law
`μ P ^ m`. -/
theorem sum_wordProb_append (μ : S → ℝ) (m : ℕ) {N : ℕ} (w : Fin N → A) :
    ∑ u : Fin m → A, src.wordProb μ (Fin.append u w) =
      src.wordProb (Matrix.vecMul μ (src.stateMatrix ^ m)) w := by
  simp only [wordProb, List.ofFn_fin_append]
  generalize List.ofFn w = l
  induction m generalizing μ with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← Matrix.vecMul_vecMul, ← ih, sum_block_cons, sum_comm]
    refine sum_congr rfl fun u _ ↦ ?_
    simp only [ofFn_block_cons, List.cons_append, probFrom]
    rw [sum_comm]
    simp only [← mul_sum, src.sum_prob_mul_next _ fun t ↦ src.probFrom t (List.ofFn u ++ l)]
    simp only [Matrix.vecMul, dotProduct, mul_sum, sum_mul, mul_assoc]
    exact sum_comm

/-- With a stationary law of the states, the letters have a stationary family of laws. -/
theorem isStationaryLaw_wordProb {π : S → ℝ} (hπ : MarkovChain.IsStationary src.stateMatrix π) :
    IsStationaryLaw fun N (w : Fin N → A) ↦ src.wordProb π w where
  toIsConsistentLaw := src.isConsistentLaw_wordProb ⟨hπ.1, hπ.2.1⟩
  sum_cons N w := by rw [sum_wordProb_cons, hπ.2.2]

section LineCounts

/-! ### The number of times each line is traversed -/

/-- The path of the states visited from `s` along the letters `w`. -/
def statePath (s : S) {N : ℕ} (w : Fin N → A) (k : Fin (N + 1)) : S :=
  src.stateAfter s ((List.ofFn w).take k)

/-- The number of times the line that leaves the state `i` with the letter `b` is traversed by the
source started in `s` that produces the letters `w`. -/
def lineCount (i : S) (b : A) [DecidableEq A] (s : S) {N : ℕ} (w : Fin N → A) : ℕ :=
  #{k : Fin N | src.statePath s w k.castSucc = i ∧ w k = b}

/-- The sum of `g` over the lines traversed from `s` along the letters `w`. -/
private noncomputable def lineSum (g : S → A → ℝ) (s : S) {N : ℕ} (w : Fin N → A) : ℝ :=
  ∑ k : Fin N, g (src.statePath s w k.castSucc) (w k)

omit [Fintype S] [DecidableEq S] in
theorem statePath_cons (s : S) (a : A) {N : ℕ} (w : Fin N → A) :
    src.statePath s (Fin.cons a w : Fin (N + 1) → A) =
      Fin.cons s (src.statePath (src.next s a) w) := by
  funext k
  refine Fin.cases ?_ (fun k ↦ ?_) k
  · simp [statePath, stateAfter]
  · simp only [statePath, ofFn_block_cons, Fin.val_succ, List.take_succ_cons, Fin.cons_succ]
    rfl

omit [Fintype S] [DecidableEq S] in
private theorem lineSum_cons (g : S → A → ℝ) (s : S) (a : A) {N : ℕ} (w : Fin N → A) :
    src.lineSum g s (Fin.cons a w : Fin (N + 1) → A) = g s a + src.lineSum g (src.next s a) w := by
  simp only [lineSum, statePath_cons]
  rw [Fin.sum_univ_succ]
  simp

/-- The law of the path of states is that of the Markov chain of the states. -/
theorem sum_pathProb_mul (μ : S → ℝ) {N : ℕ} (F : (Fin (N + 1) → S) → ℝ) :
    ∑ x, MarkovChain.pathProb μ src.stateMatrix x * F x =
      ∑ s, ∑ w : Fin N → A, μ s * src.probFrom s (List.ofFn w) * F (src.statePath s w) := by
  induction N generalizing μ with
  | zero =>
    rw [sum_block_cons]
    refine sum_congr rfl fun s _ ↦ ?_
    simp only [univ_unique, sum_singleton, MarkovChain.pathProb, probFrom, List.ofFn_zero]
    have : src.statePath s (default : Fin 0 → A) = Fin.cons s default := by
      funext k
      rw [show k = 0 from Fin.fin_one_eq_zero k]
      simp [statePath, stateAfter]
    rw [this]
    simp
  | succ N ih =>
    rw [sum_block_cons]
    refine sum_congr rfl fun s _ ↦ ?_
    have h : ∀ x : Fin (N + 1) → S,
        MarkovChain.pathProb μ src.stateMatrix (Fin.cons s x : Fin (N + 1 + 1) → S) *
          F (Fin.cons s x) =
        μ s * (MarkovChain.pathProb (src.stateMatrix s) src.stateMatrix x * F (Fin.cons s x)) := by
      intro x
      simp only [MarkovChain.pathProb]
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.castSucc_zero, Fin.cons_succ, Fin.castSucc_succ]
      ring
    simp only [h, ← mul_sum]
    rw [ih _ fun x ↦ F (Fin.cons s x), sum_block_cons]
    simp only [mul_assoc, ← mul_sum]
    rw [← src.sum_prob_mul_next s fun t ↦ ∑ w : Fin N → A,
      src.probFrom t (List.ofFn w) * F (Fin.cons s (src.statePath t w))]
    congr 1
    refine sum_congr rfl fun a _ ↦ ?_
    simp only [probFrom_cons, statePath_cons, mul_assoc, ← mul_sum]

omit [Fintype S] [DecidableEq S] in
/-- For a function of the lines of mean zero in every state, the mean square of its sum along
`N` lines is at most `N` times a bound of its mean square in each state. -/
private theorem sum_probFrom_lineSum_sq_le {g : S → A → ℝ}
    (h0 : ∀ s, ∑ a, src.prob s a * g s a = 0) {K : ℝ}
    (hK : ∀ s, ∑ a, src.prob s a * g s a ^ 2 ≤ K) (s : S) (N : ℕ) (c : ℝ) :
    ∑ w : Fin N → A, src.probFrom s (List.ofFn w) * (c + src.lineSum g s w) ^ 2 ≤
      c ^ 2 + K * N := by
  induction N generalizing s c with
  | zero => simp [lineSum, probFrom]
  | succ N ih =>
    rw [sum_block_cons]
    simp only [probFrom_cons, lineSum_cons, mul_assoc, ← mul_sum, ← add_assoc]
    calc _ ≤ ∑ a, src.prob s a * ((c + g s a) ^ 2 + K * N) :=
          sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (ih _ _) (src.prob_nonneg s a)
      _ = c ^ 2 * ∑ a, src.prob s a + 2 * c * ∑ a, src.prob s a * g s a +
            ∑ a, src.prob s a * g s a ^ 2 + K * N * ∑ a, src.prob s a := by
          simp only [mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun a _ ↦ by ring
      _ ≤ _ := by
          rw [src.sum_prob, h0]
          push_cast
          linarith [hK s]

variable [DecidableEq A]

omit [Fintype S] in
private theorem lineCount_eq_lineSum (i : S) (b : A) (s : S) {N : ℕ} (w : Fin N → A) :
    (src.lineCount i b s w : ℝ) =
      src.lineSum (fun t a ↦ if t = i ∧ a = b then 1 else 0) s w := by
  rw [lineCount, lineSum, card_filter]
  push_cast
  rfl

omit [Fintype S] in
theorem lineCount_cons (i : S) (b : A) (s : S) (a : A) {N : ℕ} (w : Fin N → A) :
    src.lineCount i b s (Fin.cons a w : Fin (N + 1) → A) =
      (if s = i ∧ a = b then 1 else 0) + src.lineCount i b (src.next s a) w := by
  have h := src.lineSum_cons (fun t a ↦ if t = i ∧ a = b then 1 else 0) s a w
  rw [← lineCount_eq_lineSum, ← lineCount_eq_lineSum] at h
  exact_mod_cast h

/-- The probability of a sequence is the product of the probabilities of the lines, each raised to
the number of times the line is traversed. -/
theorem probFrom_eq_prod_pow (s : S) {N : ℕ} (w : Fin N → A) :
    src.probFrom s (List.ofFn w) = ∏ e : S × A, src.prob e.1 e.2 ^ src.lineCount e.1 e.2 s w := by
  induction N generalizing s with
  | zero => simp [probFrom, lineCount]
  | succ N ih =>
    obtain ⟨a, v, rfl⟩ : ∃ a v, w = (Fin.cons a v : Fin (N + 1) → A) :=
      ⟨w 0, Fin.tail w, (Fin.cons_self_tail w).symm⟩
    simp only [probFrom_cons, lineCount_cons, pow_add, prod_mul_distrib, ← ih]
    congr 1
    rw [prod_eq_single (s, a)]
    · simp
    · rintro ⟨t, b⟩ - hne
      rw [ite_eq_right, pow_zero]
      rintro ⟨rfl, rfl⟩
      exact hne rfl
    · simp

/-- For an irreducible source, the mean square of the difference between the number of times a line
is traversed and `N πᵢ pᵢ(b)` grows at most linearly in `N`. -/
theorem exists_sum_probFrom_lineCount_sq_le (hirr : src.stateMatrix.IsIrreducible) {π : S → ℝ}
    (hπ : MarkovChain.IsStationary src.stateMatrix π) (i : S) (b : A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : S) (N : ℕ), ∑ w : Fin N → A, src.probFrom s (List.ofFn w) *
      ((src.lineCount i b s w : ℝ) - N * (π i * src.prob i b)) ^ 2 ≤ C * (N + 1) := by
  choose C hC0 hC using fun j ↦ MarkovChain.exists_sum_pathProb_sq_le
    src.stateMatrix_mem_rowStochastic hirr hπ i j
  set p := src.prob i b with hp
  have hrow : ∑ j, src.stateMatrix i j = 1 :=
    (Matrix.mem_rowStochastic_iff_sum.1 src.stateMatrix_mem_rowStochastic).2 i
  have hple : ∀ a, src.prob i a ≤ 1 := fun a ↦
    src.sum_prob i ▸ single_le_sum (fun a _ ↦ src.prob_nonneg i a) (mem_univ a)
  have hp0 : 0 ≤ p := src.prob_nonneg i b
  -- the number of visits to `i`
  set v : S → A → ℝ := fun t _ ↦ if t = i then 1 else 0 with hv
  have hvisit : ∀ (s : S) (N : ℕ), ∑ w : Fin N → A, src.probFrom s (List.ofFn w) *
      (src.lineSum v s w - N * π i) ^ 2 ≤ (Fintype.card S * ∑ j, C j) * (N + 1) := by
    intro s N
    have hcount : ∀ x : Fin (N + 1) → S, ∑ k : Fin N, (if x k.castSucc = i then (1 : ℝ) else 0) =
        ∑ j, (MarkovChain.transitionCount x i j : ℝ) := by
      intro x
      simp only [MarkovChain.transitionCount_eq_sum]
      rw [sum_comm]
      refine sum_congr rfl fun k _ ↦ ?_
      by_cases h : x k.castSucc = i <;> simp [h]
    have hle : ∀ x : Fin (N + 1) → S,
        (∑ k : Fin N, (if x k.castSucc = i then (1 : ℝ) else 0) - N * π i) ^ 2 ≤
        Fintype.card S * ∑ j, ((MarkovChain.transitionCount x i j : ℝ) -
          N * (π i * src.stateMatrix i j)) ^ 2 := by
      intro x
      have : ∑ k : Fin N, (if x k.castSucc = i then (1 : ℝ) else 0) - N * π i =
          ∑ j, ((MarkovChain.transitionCount x i j : ℝ) - N * (π i * src.stateMatrix i j)) := by
        rw [sum_sub_distrib, hcount, ← mul_sum, ← mul_sum, hrow, mul_one]
      rw [this]
      exact sq_sum_le_card_mul_sum_sq
    have hprob : (∀ t, 0 ≤ (Pi.single s 1 : S → ℝ) t) ∧ ∑ t, (Pi.single s 1 : S → ℝ) t = 1 :=
      ⟨fun t ↦ by by_cases h : t = s <;> simp [h], by simp⟩
    have htr := src.sum_pathProb_mul (Pi.single s 1) (N := N)
      fun x ↦ (∑ k : Fin N, (if x k.castSucc = i then (1 : ℝ) else 0) - N * π i) ^ 2
    have hone : ∀ F : S → (Fin N → A) → ℝ, ∑ t, ∑ w, (Pi.single s 1 : S → ℝ) t *
        src.probFrom t (List.ofFn w) * F t w = ∑ w, src.probFrom s (List.ofFn w) * F s w := by
      intro F
      rw [sum_eq_single s (fun t _ h ↦ by simp [h]) (by simp)]
      simp
    rw [hone fun t w ↦ (∑ k : Fin N, (if src.statePath t w k.castSucc = i then (1 : ℝ) else 0) -
      N * π i) ^ 2] at htr
    simp only [lineSum, hv]
    rw [← htr]
    calc _ ≤ ∑ x : Fin (N + 1) → S, MarkovChain.pathProb (Pi.single s 1) src.stateMatrix x *
          (Fintype.card S * ∑ j, ((MarkovChain.transitionCount x i j : ℝ) -
            N * (π i * src.stateMatrix i j)) ^ 2) :=
          sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hle x)
            (MarkovChain.pathProb_nonneg src.stateMatrix_mem_rowStochastic hprob.1 x)
      _ = Fintype.card S * ∑ j, ∑ x : Fin (N + 1) → S,
            MarkovChain.pathProb (Pi.single s 1) src.stateMatrix x *
            ((MarkovChain.transitionCount x i j : ℝ) - N * (π i * src.stateMatrix i j)) ^ 2 := by
          rw [sum_comm, mul_sum]
          refine sum_congr rfl fun x _ ↦ ?_
          rw [← mul_sum]
          ring
      _ ≤ Fintype.card S * ∑ j, C j * (N + 1) := by
          gcongr with j
          exact hC j _ hprob N
      _ = _ := by rw [← sum_mul, mul_assoc]
  -- the difference between the number of traversals and `p` times the number of visits
  set g : S → A → ℝ := fun t a ↦ if t = i then (if a = b then 1 else 0) - p else 0 with hg
  have hg0 : ∀ s, ∑ a, src.prob s a * g s a = 0 := by
    intro s
    by_cases h : s = i
    · subst h
      simp [hg, mul_sub, sum_sub_distrib, ← sum_mul, src.sum_prob, hp]
    · simp [hg, h]
  have hg1 : ∀ s, ∑ a, src.prob s a * g s a ^ 2 ≤ 1 := by
    intro s
    rw [← src.sum_prob s]
    refine sum_le_sum fun a _ ↦ mul_le_of_le_one_right (src.prob_nonneg s a) ?_
    have := hple b
    simp only [hg]
    split_ifs <;> nlinarith
  have hdec : ∀ (s : S) (N : ℕ) (w : Fin N → A),
      (src.lineCount i b s w : ℝ) - N * (π i * p) =
        src.lineSum g s w + p * (src.lineSum v s w - N * π i) := by
    intro s N w
    have : (src.lineCount i b s w : ℝ) = src.lineSum g s w + p * src.lineSum v s w := by
      rw [lineCount_eq_lineSum]
      simp only [lineSum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun k _ ↦ ?_
      by_cases h : src.statePath s w k.castSucc = i <;> simp [hg, hv, h]
    rw [this]
    ring
  refine ⟨2 + 2 * p ^ 2 * (Fintype.card S * ∑ j, C j), by
    have := sum_nonneg fun j (_ : j ∈ univ) ↦ hC0 j
    positivity, fun s N ↦ ?_⟩
  have h1 := src.sum_probFrom_lineSum_sq_le hg0 hg1 s N 0
  have h2 := hvisit s N
  simp only [zero_add, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h1
  calc _ ≤ ∑ w : Fin N → A, (2 * (src.probFrom s (List.ofFn w) * src.lineSum g s w ^ 2) +
          2 * p ^ 2 * (src.probFrom s (List.ofFn w) * (src.lineSum v s w - N * π i) ^ 2)) := by
        refine sum_le_sum fun w _ ↦ ?_
        rw [hdec]
        have h := mul_nonneg (src.probFrom_nonneg s (List.ofFn w))
          (sq_nonneg (src.lineSum g s w - p * (src.lineSum v s w - N * π i)))
        nlinarith
    _ ≤ 2 * N + 2 * p ^ 2 * ((Fintype.card S * ∑ j, C j) * (N + 1)) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        gcongr
    _ ≤ _ := by linarith

/-- **The law of large numbers for the lines of a source.** For an irreducible source with
stationary law `π`, started in any state, the probability that the number of times the line from `i`
with the letter `b` is traversed lies outside `(πᵢ pᵢ(b) ± δ) N` tends to zero. -/
theorem tendsto_sum_probFrom_lineCount (hirr : src.stateMatrix.IsIrreducible) {π : S → ℝ}
    (hπ : MarkovChain.IsStationary src.stateMatrix π) (i : S) (b : A) (s : S) {δ : ℝ}
    (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ ∑ w : Fin N → A with
        δ ≤ |(src.lineCount i b s w : ℝ) / N - π i * src.prob i b|,
        src.probFrom s (List.ofFn w)) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := src.exists_sum_probFrom_lineCount_sq_le hirr hπ i b
  refine squeeze_zero' (Eventually.of_forall fun N ↦
    sum_nonneg fun w _ ↦ src.probFrom_nonneg s _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (2 * C / δ ^ 2))
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have h1 : (δ * N) ^ 2 * ∑ w : Fin N → A with
      δ ≤ |(src.lineCount i b s w : ℝ) / N - π i * src.prob i b|, src.probFrom s (List.ofFn w) ≤
      C * (N + 1) := by
    refine le_trans ?_ (hC s N)
    rw [mul_sum]
    refine (sum_le_sum fun w hw ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun w _ _ ↦ mul_nonneg (src.probFrom_nonneg s _) (sq_nonneg _))
    have h2 := (mem_filter.1 hw).2
    have h3 : (src.lineCount i b s w : ℝ) - N * (π i * src.prob i b) =
        ((src.lineCount i b s w : ℝ) / N - π i * src.prob i b) * N := by field_simp
    rw [mul_comm, h3]
    refine mul_le_mul_of_nonneg_left (sq_le_sq.2 ?_) (src.probFrom_nonneg s _)
    rw [abs_mul, abs_mul, abs_of_pos hN0, abs_of_pos hδ]
    exact mul_le_mul_of_nonneg_right h2 hN0.le
  rw [div_div, le_div_iff₀ (by positivity)]
  have h4 : C * (N + 1) ≤ 2 * C * N := by nlinarith
  refine le_of_mul_le_mul_right ?_ hN0
  calc _ = _ := by ring
    _ ≤ _ := h1.trans h4

/-- Let the source be started in the state `s`, and let the frequency of the line from `i` with the
letter `b` converge in probability to `πᵢ pᵢ(b)`, for every line. Then the probability of the
sequences whose probability `p` does not satisfy `|log p⁻¹ / N - H| < δ` tends to zero: for all but
a set of small probability the line from `i` with the letter `b` is traversed `(πᵢ pᵢ(b) ± η) N`
times, so that `log p / N` is within `η ∑ |log pᵢ(b)|` of `∑ πᵢ pᵢ(b) log pᵢ(b)`. -/
theorem tendsto_sum_probFrom_not_typical_of_lineCount {π : S → ℝ} {s : S}
    (hcount : ∀ (i : S) (b : A) (η : ℝ), 0 < η → Tendsto (fun N : ℕ ↦
      ∑ w : Fin N → A with η ≤ |(src.lineCount i b s w : ℝ) / N - π i * src.prob i b|,
        src.probFrom s (List.ofFn w)) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ ∑ w : Fin N → A with
        ¬ (0 < src.probFrom s (List.ofFn w) ∧
          |Real.log (src.probFrom s (List.ofFn w))⁻¹ / N - src.entropy π| < δ),
        src.probFrom s (List.ofFn w)) atTop (𝓝 0) := by
  set L := ∑ e : S × A, |Real.log (src.prob e.1 e.2)| with hL
  have hL0 : 0 ≤ L := sum_nonneg fun _ _ ↦ abs_nonneg _
  set η := δ / (L + 1) with hη
  have hη0 : 0 < η := by positivity
  have hηL : η * L < δ := by
    rw [hη, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hlim : Tendsto (fun N : ℕ ↦ ∑ e : S × A, ∑ w : Fin N → A with
      η ≤ |(src.lineCount e.1 e.2 s w : ℝ) / N - π e.1 * src.prob e.1 e.2|,
      src.probFrom s (List.ofFn w)) atTop (𝓝 0) := by
    have := tendsto_finsetSum univ fun (e : S × A) _ ↦
      hcount e.1 e.2 η hη0
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun N ↦
    sum_nonneg fun w _ ↦ src.probFrom_nonneg s _) ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun w _ ↦ ?_
  have hnn : ∀ e ∈ (univ : Finset (S × A)), 0 ≤
      if η ≤ |(src.lineCount e.1 e.2 s w : ℝ) / N - π e.1 * src.prob e.1 e.2| then
        src.probFrom s (List.ofFn w) else 0 := fun e _ ↦ by
    split_ifs
    exacts [src.probFrom_nonneg s _, le_rfl]
  split_ifs with hw
  · exact sum_nonneg hnn
  rcases (src.probFrom_nonneg s (List.ofFn w)).eq_or_lt with h0 | h0
  · rw [← h0]
    simp
  obtain ⟨e, he⟩ : ∃ e : S × A,
      η ≤ |(src.lineCount e.1 e.2 s w : ℝ) / N - π e.1 * src.prob e.1 e.2| := by
    by_contra! hall
    refine hw ⟨h0, ?_⟩
    have hlog : Real.log (src.probFrom s (List.ofFn w)) =
        ∑ e : S × A, (src.lineCount e.1 e.2 s w : ℝ) * Real.log (src.prob e.1 e.2) := by
      have h := src.probFrom_eq_prod_pow s w
      have hne : ∏ e : S × A, src.prob e.1 e.2 ^ src.lineCount e.1 e.2 s w ≠ 0 := h ▸ h0.ne'
      rw [h]
      refine (Real.log_prod (prod_ne_zero_iff.1 hne)).trans ?_
      exact sum_congr rfl fun e _ ↦ Real.log_pow _ _
    have hdiff : Real.log (src.probFrom s (List.ofFn w))⁻¹ / N - src.entropy π =
        -∑ e : S × A, ((src.lineCount e.1 e.2 s w : ℝ) / N - π e.1 * src.prob e.1 e.2) *
          Real.log (src.prob e.1 e.2) := by
      rw [Real.log_inv, hlog, src.entropy_eq, ← Fintype.sum_prod_type'
        (fun s a ↦ π s * src.prob s a * Real.log (src.prob s a))]
      simp only [sub_mul, sum_sub_distrib, neg_div, sum_div]
      rw [neg_sub_neg, neg_sub]
      congr 1
      exact sum_congr rfl fun e _ ↦ by ring
    rw [hdiff, abs_neg]
    refine (abs_sum_le_sum_abs _ _).trans_lt (lt_of_le_of_lt ?_ hηL)
    rw [hL, mul_sum]
    refine sum_le_sum fun e _ ↦ ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hall e).le (abs_nonneg _)
  refine le_trans ?_ (single_le_sum hnn (mem_univ e))
  rw [ite_eq_left he]

omit [DecidableEq A] in
/-- For an irreducible source started in the state `s`, the probability of the sequences whose
probability `p` does not satisfy `|log p⁻¹ / N - H| < δ` tends to zero. -/
theorem tendsto_sum_probFrom_not_typical (hirr : src.stateMatrix.IsIrreducible) {π : S → ℝ}
    (hπ : MarkovChain.IsStationary src.stateMatrix π) (s : S) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ ∑ w : Fin N → A with
        ¬ (0 < src.probFrom s (List.ofFn w) ∧
          |Real.log (src.probFrom s (List.ofFn w))⁻¹ / N - src.entropy π| < δ),
        src.probFrom s (List.ofFn w)) atTop (𝓝 0) := by
  classical
  exact src.tendsto_sum_probFrom_not_typical_of_lineCount
    (fun i b _ hη ↦ src.tendsto_sum_probFrom_lineCount hirr hπ i b s hη) hδ

/-- The letters of an irreducible source with stationary law `π` are equipartitioned at the entropy
of the source, when the frequency of the line from `i` with the letter `b` converges in probability
to `πᵢ pᵢ(b)`, for every line and every starting state. A sequence and a starting state determine
the path, and `πₛ pₛ(w) ≤ p(w) ≤ |S| max πₛ pₛ(w)`, so that the sum over the starting states changes
`log p` by at most a constant. -/
theorem isEquipartitioned_wordProb_of_lineCount (hirr : src.stateMatrix.IsIrreducible) {π : S → ℝ}
    (hπ : MarkovChain.IsStationary src.stateMatrix π)
    (hcount : ∀ (i : S) (b : A) (s : S) (η : ℝ), 0 < η → Tendsto (fun N : ℕ ↦
      ∑ w : Fin N → A with η ≤ |(src.lineCount i b s w : ℝ) / N - π i * src.prob i b|,
        src.probFrom s (List.ofFn w)) atTop (𝓝 0)) :
    IsEquipartitioned (fun N (w : Fin N → A) ↦ src.wordProb π w) (src.entropy π) := by
  intro δ hδ
  have hne : (univ : Finset S).Nonempty := by
    rw [← ne_empty_iff_nonempty]
    intro h
    have := hπ.2.1
    rw [h, sum_empty] at this
    exact zero_ne_one this
  have hpos := hπ.pos_of_isIrreducible src.stateMatrix_mem_rowStochastic hirr
  have hle1 : ∀ s, π s ≤ 1 := fun s ↦ hπ.2.1 ▸ single_le_sum (fun s _ ↦ hπ.1 s) (mem_univ s)
  have hcard : (1 : ℝ) ≤ Fintype.card S := by exact_mod_cast hne.card_pos
  set L := Real.log (Fintype.card S) + ∑ s, |Real.log (π s)| with hL
  set bad : (N : ℕ) → S → (Fin N → A) → Prop := fun N s w ↦
    ¬ (0 < src.probFrom s (List.ofFn w) ∧
      |Real.log (src.probFrom s (List.ofFn w))⁻¹ / N - src.entropy π| < δ / 2) with hbad
  have hlim : Tendsto (fun N : ℕ ↦ Fintype.card S * ∑ s, π s *
      ∑ w : Fin N → A with bad N s w, src.probFrom s (List.ofFn w)) atTop (𝓝 0) := by
    have := (tendsto_finsetSum univ fun s _ ↦ (src.tendsto_sum_probFrom_not_typical_of_lineCount
      (fun i b ↦ hcount i b s) (half_pos hδ)).const_mul (π s)).const_mul (Fintype.card S : ℝ)
    simp only [mul_zero, sum_const_zero] at this
    refine this.congr fun N ↦ ?_
    congr!
  refine squeeze_zero' (Eventually.of_forall fun N ↦ sum_nonneg fun w _ ↦
    sum_nonneg fun s _ ↦ mul_nonneg (hπ.1 s) (src.probFrom_nonneg s _)) ?_ hlim
  filter_upwards [eventually_gt_atTop 0, (tendsto_order.1
    (tendsto_const_div_atTop_nhds_zero_nat L)).2 (δ / 2) (half_pos hδ)] with N hN hLN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hrhs : Fintype.card S * ∑ s, π s *
      ∑ w : Fin N → A with bad N s w, src.probFrom s (List.ofFn w) =
      ∑ w : Fin N → A, Fintype.card S * ∑ s, if bad N s w then
        π s * src.probFrom s (List.ofFn w) else 0 := by
    rw [← mul_sum, sum_comm]
    congr 1
    refine sum_congr rfl fun s _ ↦ ?_
    rw [mul_sum, sum_filter]
  rw [hrhs, sum_filter]
  refine sum_le_sum fun w _ ↦ ?_
  have hterm : ∀ s, 0 ≤ π s * src.probFrom s (List.ofFn w) := fun s ↦
    mul_nonneg (hπ.1 s) (src.probFrom_nonneg s _)
  have hnn : ∀ s ∈ (univ : Finset S), 0 ≤ if bad N s w then
      π s * src.probFrom s (List.ofFn w) else 0 := fun s _ ↦ by
    split_ifs
    exacts [hterm s, le_rfl]
  split_ifs with hw
  · exact mul_nonneg (by positivity) (sum_nonneg hnn)
  obtain ⟨t, -, ht⟩ := exists_max_image univ
    (fun s ↦ π s * src.probFrom s (List.ofFn w)) hne
  have hup : src.wordProb π w ≤ Fintype.card S * (π t * src.probFrom t (List.ofFn w)) := by
    have := sum_le_card_nsmul univ _ _ ht
    simpa [wordProb] using this
  have hlow : π t * src.probFrom t (List.ofFn w) ≤ src.wordProb π w :=
    single_le_sum (f := fun s ↦ π s * src.probFrom s (List.ofFn w)) (fun s _ ↦ hterm s) (mem_univ t)
  by_cases hbt : bad N t w
  · refine hup.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine le_trans ?_ (single_le_sum hnn (mem_univ t))
    rw [ite_eq_left hbt]
  · exfalso
    rw [hbad] at hbt
    obtain ⟨hp0, hpt⟩ := not_not.1 hbt
    have hw0 : 0 < src.wordProb π w := (mul_pos (hpos t) hp0).trans_le hlow
    refine hw (mem_typicalSet.2 ⟨hw0, ?_⟩)
    have h1 := Real.log_le_log (mul_pos (hpos t) hp0) hlow
    have h2 := Real.log_le_log hw0 hup
    rw [Real.log_mul (hpos t).ne' hp0.ne'] at h1
    rw [Real.log_mul (by positivity) (mul_pos (hpos t) hp0).ne',
      Real.log_mul (hpos t).ne' hp0.ne'] at h2
    have h3 : |Real.log (π t)| ≤ ∑ s, |Real.log (π s)| :=
      single_le_sum (f := fun s ↦ |Real.log (π s)|) (fun _ _ ↦ abs_nonneg _) (mem_univ t)
    have h4 : 0 ≤ Real.log (Fintype.card S) := Real.log_nonneg hcard
    have h5 := abs_le.1 (le_refl |Real.log (π t)|)
    have h6 : Real.log (π t) ≤ 0 := Real.log_nonpos (hpos t).le (hle1 t)
    have h7 : |Real.log (src.wordProb π w)⁻¹ - Real.log (src.probFrom t (List.ofFn w))⁻¹| ≤ L := by
      rw [Real.log_inv, Real.log_inv, abs_le]
      constructor <;> linarith [h5.1, h5.2]
    have h8 : Real.log (src.wordProb π w)⁻¹ / N - src.entropy π =
        (Real.log (src.wordProb π w)⁻¹ - Real.log (src.probFrom t (List.ofFn w))⁻¹) / N +
          (Real.log (src.probFrom t (List.ofFn w))⁻¹ / N - src.entropy π) := by ring
    rw [h8]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_div, abs_of_pos hN0]
    have := div_le_div_of_nonneg_right h7 hN0.le
    linarith

end LineCounts

/-- The letters of an irreducible source with stationary law `π` are equipartitioned at the entropy
of the source, by the law of large numbers for its lines. -/
theorem isEquipartitioned_wordProb (hirr : src.stateMatrix.IsIrreducible) {π : S → ℝ}
    (hπ : MarkovChain.IsStationary src.stateMatrix π) :
    IsEquipartitioned (fun N (w : Fin N → A) ↦ src.wordProb π w) (src.entropy π) := by
  classical
  exact src.isEquipartitioned_wordProb_of_lineCount hirr hπ
    fun i b s _ hη ↦ src.tendsto_sum_probFrom_lineCount hirr hπ i b s hη

/-- **The asymptotic equipartition property.** For an irreducible source with stationary law `π`
and any `δ > 0`, the total probability of the sequences `w` of `N` letters that do not satisfy
`0 < p(w)` and `|log p(w)⁻¹ / N - H| < δ` tends to zero. -/
theorem tendsto_sum_wordProb_not_typical (hirr : src.stateMatrix.IsIrreducible) {π : S → ℝ}
    (hπ : MarkovChain.IsStationary src.stateMatrix π) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ ∑ w : Fin N → A with
        ¬ (0 < src.wordProb π w ∧ |Real.log (src.wordProb π w)⁻¹ / N - src.entropy π| < δ),
        src.wordProb π w) atTop (𝓝 0) := by
  classical
  refine (src.isEquipartitioned_wordProb hirr hπ δ hδ).congr fun N ↦ ?_
  simp only [mem_typicalSet]

/-- **The number of probable sequences.** For an irreducible source with stationary law `π` and
`0 < q < 1`, let `n_N(q)` be the number of sequences of `N` letters that must be taken, in order of
decreasing probability, to accumulate the probability `q`. Then `log n_N(q) / N` tends to `H`. -/
theorem tendsto_log_numToAccumulate (hirr : src.stateMatrix.IsIrreducible) {π : S → ℝ}
    (hπ : MarkovChain.IsStationary src.stateMatrix π) {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (e : (N : ℕ) → Fin (Fintype.card (Fin N → A)) ≃ (Fin N → A))
    (he : ∀ N, Antitone ((fun w : Fin N → A ↦ src.wordProb π w) ∘ e N)) :
    Tendsto (fun N : ℕ ↦
        Real.log (numToAccumulate (fun w : Fin N → A ↦ src.wordProb π w) (e N) q) / N)
      atTop (𝓝 (src.entropy π)) :=
  have h := src.isConsistentLaw_wordProb ⟨hπ.1, hπ.2.1⟩
  (src.isEquipartitioned_wordProb hirr hπ).tendsto_log_numToAccumulate h.nonneg h.sum_eq_one
    hq₀ hq₁ e he

/-- For a stationary law `π`, `G_N` is a non-increasing function of `N ≥ 1`. -/
theorem antitone_blockEntropy {π : S → ℝ} (hπ : MarkovChain.IsStationary src.stateMatrix π)
    {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) : src.blockEntropy π M ≤ src.blockEntropy π N :=
  (src.isStationaryLaw_wordProb hπ).antitone_lawBlockEntropy hN hNM

section Restrict

/-! ### The source on a closed set of states -/

variable {C : S → Prop} [DecidablePred C]

/-- The source on a set `C` of states that no line of positive probability leaves. -/
def restrict (C : S → Prop) [DecidablePred C] : UnifilarSource {s // C s} A where
  prob s := src.prob s
  prob_nonneg s := src.prob_nonneg s
  sum_prob s := src.sum_prob s
  next s a := if h : C (src.next s a) then ⟨src.next s a, h⟩ else s

omit [Fintype S] [DecidableEq S] in
theorem restrict_next (hC : ∀ s a, C s → 0 < src.prob s a → C (src.next s a)) (s : {s // C s})
    (a : A) (ha : 0 < src.prob s a) : ((src.restrict C).next s a : S) = src.next s a := by
  simp [restrict, hC s a s.2 ha]

omit [Fintype S] [DecidableEq S] in
theorem restrict_probFrom (hC : ∀ s a, C s → 0 < src.prob s a → C (src.next s a))
    (s : {s // C s}) (w : List A) : (src.restrict C).probFrom s w = src.probFrom s w := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    simp only [probFrom, ih]
    rcases (src.prob_nonneg s a).eq_or_lt with h | h
    · simp [restrict, ← h]
    · rw [src.restrict_next hC s a h]
      rfl

omit [Fintype S] in
theorem restrict_stateMatrix (hC : ∀ s a, C s → 0 < src.prob s a → C (src.next s a)) :
    (src.restrict C).stateMatrix =
      src.stateMatrix.submatrix (fun s : {s // C s} ↦ (s : S)) (fun s : {s // C s} ↦ (s : S)) := by
  ext s t
  simp only [stateMatrix, Matrix.submatrix_apply, sum_filter]
  refine sum_congr rfl fun a _ ↦ ?_
  rcases (src.prob_nonneg s a).eq_or_lt with h | h
  · simp [restrict, ← h]
  · simp only [Subtype.ext_iff, src.restrict_next hC s a h]
    rfl

omit [Fintype A] [DecidableEq S] in
theorem sum_restrict {f : S → ℝ} (hf : ∀ s, ¬ C s → f s = 0) :
    ∑ s : {s // C s}, f s = ∑ s, f s := by
  rw [← sum_subtype (univ.filter C) (by simp) f, sum_filter]
  exact sum_congr rfl fun s _ ↦ by by_cases h : C s <;> simp [h, hf]

theorem restrict_isStationary (hC : ∀ s a, C s → 0 < src.prob s a → C (src.next s a)) {ρ : S → ℝ}
    (hρ : MarkovChain.IsStationary src.stateMatrix ρ) (h0 : ∀ s, ¬ C s → ρ s = 0) :
    MarkovChain.IsStationary (src.restrict C).stateMatrix fun s ↦ ρ s := by
  refine ⟨fun s ↦ hρ.1 s, (sum_restrict h0).trans hρ.2.1, funext fun t ↦ ?_⟩
  rw [src.restrict_stateMatrix hC]
  simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply]
  rw [sum_restrict (C := C) (f := fun s ↦ ρ s * src.stateMatrix s t) fun s hs ↦ by simp [h0 s hs]]
  exact congrFun hρ.2.2 t

omit [DecidableEq S] in
theorem restrict_wordProb (hC : ∀ s a, C s → 0 < src.prob s a → C (src.next s a)) {ρ : S → ℝ}
    (h0 : ∀ s, ¬ C s → ρ s = 0) {N : ℕ} (w : Fin N → A) :
    (src.restrict C).wordProb (fun s ↦ ρ s) w = src.wordProb ρ w := by
  simp only [wordProb, src.restrict_probFrom hC]
  exact sum_restrict (f := fun s ↦ ρ s * src.probFrom s (List.ofFn w)) fun s hs ↦ by simp [h0 s hs]

omit [DecidableEq S] in
theorem restrict_entropy {ρ : S → ℝ} (h0 : ∀ s, ¬ C s → ρ s = 0) :
    (src.restrict C).entropy (fun s ↦ ρ s) = src.entropy ρ :=
  sum_restrict (f := fun s ↦ ρ s * InformationTheory.entropy (src.prob s))
    fun s hs ↦ by simp [h0 s hs]

end Restrict

omit [Fintype S] in
/-- A line of positive probability is a transition of positive probability. -/
theorem stateMatrix_next_pos {s : S} {a : A} (ha : 0 < src.prob s a) :
    0 < src.stateMatrix s (src.next s a) :=
  sum_pos' (fun b _ ↦ src.prob_nonneg s b) ⟨a, by simp, ha⟩

/-- No line of positive probability leaves the states of positive stationary probability. -/
theorem pos_next_of_isStationary {ρ : S → ℝ} (hρ : MarkovChain.IsStationary src.stateMatrix ρ)
    {s : S} {a : A} (hs : 0 < ρ s) (ha : 0 < src.prob s a) : 0 < ρ (src.next s a) := by
  rw [← congrFun hρ.2.2 (src.next s a)]
  exact sum_pos' (fun t _ ↦ mul_nonneg (hρ.1 t) (src.stateMatrix_nonneg _ _))
    ⟨s, mem_univ s, mul_pos hs (src.stateMatrix_next_pos ha)⟩

/-- For a stationary law `π`, `G_N` tends to `H`. For an irreducible source this follows from the
equipartition property; a stationary law is a mixture of laws carried by closed classes of states on
which the source is irreducible, and the entropy of the mixture is the mixture of the entropies. -/
theorem tendsto_blockEntropy {π : S → ℝ} (hπ : MarkovChain.IsStationary src.stateMatrix π) :
    Tendsto (src.blockEntropy π) atTop (𝓝 (src.entropy π)) := by
  classical
  obtain ⟨k, α, ρ, hα, hαsum, hρ, -, hirr, hmix⟩ :=
    hπ.exists_eq_sum_closedClasses src.stateMatrix_mem_rowStochastic
  have hcons := fun i ↦ src.isConsistentLaw_wordProb ⟨(hρ i).1, (hρ i).2.1⟩
  have hcomp : ∀ i, Tendsto (lawBlockEntropy fun N (w : Fin N → A) ↦ src.wordProb (ρ i) w) atTop
      (𝓝 (src.entropy (ρ i))) := by
    intro i
    have hC : ∀ s a, 0 < ρ i s → 0 < src.prob s a → 0 < ρ i (src.next s a) := fun s a hs ha ↦
      src.pos_next_of_isStationary (hρ i) hs ha
    have h0 : ∀ s, ¬ 0 < ρ i s → ρ i s = 0 := fun s hs ↦ le_antisymm (not_lt.1 hs) ((hρ i).1 s)
    have h := (src.restrict fun s ↦ 0 < ρ i s).isEquipartitioned_wordProb
      (by rw [src.restrict_stateMatrix hC]; exact hirr i) (src.restrict_isStationary hC (hρ i) h0)
    simp only [src.restrict_wordProb hC h0, src.restrict_entropy h0] at h
    exact h.tendsto_lawBlockEntropy (hcons i).nonneg (hcons i).sum_eq_one
  have h := tendsto_lawBlockEntropy_mixedLaw (fun i ↦ (hα i).le) hαsum
    (fun i ↦ (hcons i).nonneg) (fun i ↦ (hcons i).sum_eq_one) hcomp
  have h1 : mixedLaw α (fun i N (w : Fin N → A) ↦ src.wordProb (ρ i) w) =
      fun N (w : Fin N → A) ↦ src.wordProb π w := by
    funext N w
    simp only [mixedLaw, wordProb, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun s _ ↦ ?_
    simp [hmix, sum_mul, mul_assoc]
  have h2 : ∑ i, α i * src.entropy (ρ i) = src.entropy π := by
    simp only [entropy, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun s _ ↦ ?_
    simp [hmix, sum_mul, mul_assoc]
  rw [h1, h2] at h
  exact h

/-- For a stationary law `π`, `G_N ≥ H` for every `N ≥ 1`. -/
theorem entropy_le_blockEntropy {π : S → ℝ} (hπ : MarkovChain.IsStationary src.stateMatrix π)
    {N : ℕ} (hN : 1 ≤ N) : src.entropy π ≤ src.blockEntropy π N :=
  le_of_tendsto (src.tendsto_blockEntropy hπ)
    ((eventually_ge_atTop N).mono fun _ hM ↦ src.antitone_blockEntropy hπ hN hM)

omit [DecidableEq S] in
/-- `F_N = N G_N - (N - 1) G_{N-1}` for `N ≥ 1`. -/
theorem condLetterEntropy_eq {π : S → ℝ} (hπ : (∀ s, 0 ≤ π s) ∧ ∑ s, π s = 1) {N : ℕ}
    (hN : 1 ≤ N) :
    src.condLetterEntropy π N =
      N * src.blockEntropy π N - (N - 1 : ℕ) * src.blockEntropy π (N - 1) :=
  (src.isConsistentLaw_wordProb hπ).lawCondEntropy_eq hN

omit [DecidableEq S] in
/-- `G_N = (1/N) ∑_{n=1}^{N} F_n`. -/
theorem blockEntropy_eq_sum {π : S → ℝ} (hπ : (∀ s, 0 ≤ π s) ∧ ∑ s, π s = 1) (N : ℕ) :
    src.blockEntropy π N = (∑ n ∈ Icc 1 N, src.condLetterEntropy π n) / N :=
  (src.isConsistentLaw_wordProb hπ).lawBlockEntropy_eq_sum N

/-- For a stationary law `π`, `F_N` is a non-increasing function of `N ≥ 1`. -/
theorem antitone_condLetterEntropy {π : S → ℝ} (hπ : MarkovChain.IsStationary src.stateMatrix π)
    {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    src.condLetterEntropy π M ≤ src.condLetterEntropy π N :=
  (src.isStationaryLaw_wordProb hπ).antitone_lawCondEntropy hN hNM

/-- For a stationary law `π`, `F_N ≤ G_N` for `N ≥ 1`. -/
theorem condLetterEntropy_le_blockEntropy {π : S → ℝ}
    (hπ : MarkovChain.IsStationary src.stateMatrix π) {N : ℕ} (hN : 1 ≤ N) :
    src.condLetterEntropy π N ≤ src.blockEntropy π N :=
  (src.isStationaryLaw_wordProb hπ).lawCondEntropy_le_lawBlockEntropy hN

/-- For a stationary law `π`, `F_N` tends to `H`, the common limit of `F_N` and `G_N`. -/
theorem tendsto_condLetterEntropy {π : S → ℝ}
    (hπ : MarkovChain.IsStationary src.stateMatrix π) :
    Tendsto (src.condLetterEntropy π) atTop (𝓝 (src.entropy π)) := by
  obtain ⟨H, hF, hG⟩ := (src.isStationaryLaw_wordProb hπ).exists_tendsto
  exact tendsto_nhds_unique (src.tendsto_blockEntropy hπ) hG ▸ hF

/-- The pair `(Z₀, X)` on the probability space `(Ω, ℙ)` is the source with the law `μ` of its
initial state: `Z₀` is the initial state, `X k` the `k`-th letter, and the probability that the
initial state is `s` and the first letters are `w` is `μ s * probFrom s w`. -/
def IsLetterProcess {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace A]
    (ℙ : Measure Ω) (μ : S → ℝ) (Z₀ : Ω → S) (X : ℕ → Ω → A) : Prop :=
  Measurable Z₀ ∧ (∀ k, Measurable (X k)) ∧
    ∀ (N : ℕ) (s : S) (w : Fin N → A),
      ℙ {ω | Z₀ ω = s ∧ ∀ k : Fin N, X k ω = w k} =
        ENNReal.ofReal (μ s * src.probFrom s (List.ofFn w))

section Sequences

/-! ### The states along an infinite sequence of letters -/

/-- The state before the letter `x k`, when the source started in `z` produces the letters
`x 0, x 1, …`. -/
def stateSeq (z : S) (x : ℕ → A) : ℕ → S
  | 0 => z
  | k + 1 => src.next (stateSeq z x k) (x k)

omit [Fintype S] [DecidableEq S] in
theorem stateAfter_ofFn (z : S) (x : ℕ → A) (k : ℕ) :
    src.stateAfter z (List.ofFn fun i : Fin k ↦ x i) = src.stateSeq z x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have : (fun i : Fin (k + 1) ↦ x i) = Fin.snoc (fun i : Fin k ↦ x i) (x k) := by
      funext i
      refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> simp
    rw [this, ofFn_block_snoc, stateAfter_append, ih]
    rfl

omit [Fintype S] [DecidableEq S] in
theorem statePath_eq_stateSeq (z : S) (x : ℕ → A) {N : ℕ} (k : Fin (N + 1)) :
    src.statePath z (fun i : Fin N ↦ x i) k = src.stateSeq z x k := by
  rw [statePath, ← stateAfter_ofFn]
  congr 1
  refine List.ext_getElem (by simp; omega) fun i _ _ ↦ by simp

omit [Fintype S] [DecidableEq S] in
/-- When every initial segment of the sequence has positive probability, so has every letter in its
state. -/
theorem prob_stateSeq_pos {z : S} {x : ℕ → A}
    (h : ∀ N, 0 < src.probFrom z (List.ofFn fun i : Fin N ↦ x i)) (k : ℕ) :
    0 < src.prob (src.stateSeq z x k) (x k) := by
  have h1 := h (k + 1)
  have : (fun i : Fin (k + 1) ↦ x i) = Fin.snoc (fun i : Fin k ↦ x i) (x k) := by
    funext i
    refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> simp
  rw [this, ofFn_block_snoc, probFrom_append, stateAfter_ofFn] at h1
  have h2 := pos_of_mul_pos_right h1 (src.probFrom_nonneg z _)
  simpa [probFrom] using h2

/-- A path of positive probability of `k` lines from `s` to `t` exists exactly when
`(P ^ k) s t > 0`. -/
theorem stateMatrix_pow_pos_iff (k : ℕ) (s t : S) : 0 < (src.stateMatrix ^ k) s t ↔
    ∃ w : List A, w.length = k ∧ 0 < src.probFrom s w ∧ src.stateAfter s w = t := by
  induction k generalizing s with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, List.length_eq_zero_iff]
    constructor
    · intro h
      refine ⟨[], rfl, one_pos, ?_⟩
      by_contra hne
      exact absurd h (by simp [show s ≠ t from hne])
    · rintro ⟨_, rfl, -, h⟩
      simp [show s = t from h]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply, sum_pos_iff_of_nonneg fun u _ ↦
      mul_nonneg (src.stateMatrix_nonneg s u)
        (Matrix.pow_apply_nonneg src.stateMatrix_nonneg k u t)]
    constructor
    · rintro ⟨u, -, hu⟩
      have h1 : 0 < src.stateMatrix s u := (src.stateMatrix_nonneg s u).lt_of_ne fun h ↦ by
        simp [← h] at hu
      obtain ⟨w, hw, hpos, hst⟩ := (ih u).1 (pos_of_mul_pos_right hu h1.le)
      obtain ⟨a, ha, hpa⟩ := (sum_pos_iff_of_nonneg fun a _ ↦ src.prob_nonneg s a).1 h1
      obtain rfl := (mem_filter.1 ha).2
      exact ⟨a :: w, by simp [hw], mul_pos hpa hpos, hst⟩
    · rintro ⟨w, hw, hpos, hst⟩
      obtain ⟨a, w, rfl⟩ := List.exists_cons_of_length_eq_add_one hw
      have ha : 0 < src.prob s a := (src.prob_nonneg s a).lt_of_ne fun h ↦ by
        simp [probFrom, ← h] at hpos
      refine ⟨src.next s a, mem_univ _, mul_pos ?_ ((ih _).2 ⟨w, by simpa using hw,
        pos_of_mul_pos_right hpos ha.le, hst⟩)⟩
      exact (sum_pos_iff_of_nonneg fun a _ ↦ src.prob_nonneg s a).2 ⟨a, by simp, ha⟩

variable {T : Type*}

/-- The source whose states are the lines of positive probability of `src`: in the state `(s, a)`,
the line about to be traversed, it produces the letter `b` that follows `a`. The lines are
labelled by the type `T`. -/
noncomputable def lineSource (φ : T ≃ {e : S × A // 0 < src.prob e.1 e.2}) :
    UnifilarSource T A where
  prob t := src.prob (src.next (φ t).1.1 (φ t).1.2)
  prob_nonneg _ := src.prob_nonneg _
  sum_prob _ := src.sum_prob _
  next t b := open Classical in
    if h : 0 < src.prob (src.next (φ t).1.1 (φ t).1.2) b then
      φ.symm ⟨(src.next (φ t).1.1 (φ t).1.2, b), h⟩ else t

variable (φ : T ≃ {e : S × A // 0 < src.prob e.1 e.2})

omit [Fintype S] [DecidableEq S] in
theorem lineSource_next {t : T} {b : A}
    (h : 0 < src.prob (src.next (φ t).1.1 (φ t).1.2) b) :
    (φ ((src.lineSource φ).next t b)).1 = (src.next (φ t).1.1 (φ t).1.2, b) := by
  simp [lineSource, h]

omit [Fintype S] [DecidableEq S] in
theorem lineSource_probFrom (t : T) (w : List A) :
    (src.lineSource φ).probFrom t w = src.probFrom (src.next (φ t).1.1 (φ t).1.2) w := by
  induction w generalizing t with
  | nil => rfl
  | cons b w ih =>
    simp only [probFrom, ih]
    rcases (src.prob_nonneg (src.next (φ t).1.1 (φ t).1.2) b).eq_or_lt with h | h
    · simp [lineSource, ← h]
    · rw [src.lineSource_next φ h]
      rfl

omit [Fintype S] [DecidableEq S] in
theorem lineSource_stateAfter (t : T) (w : List A) (b : A)
    (h : 0 < src.probFrom (src.next (φ t).1.1 (φ t).1.2) (w ++ [b])) :
    (φ ((src.lineSource φ).stateAfter t (w ++ [b]))).1 =
      (src.stateAfter (src.next (φ t).1.1 (φ t).1.2) w, b) := by
  induction w generalizing t with
  | nil =>
    refine src.lineSource_next φ ?_
    simpa [probFrom] using h
  | cons a w ih =>
    have ha : 0 < src.prob (src.next (φ t).1.1 (φ t).1.2) a :=
      (src.prob_nonneg _ a).lt_of_ne fun h0 ↦ by simp [probFrom, ← h0] at h
    have h1 := src.lineSource_next φ ha
    have h2 := ih ((src.lineSource φ).next t a) (by
      rw [h1]
      exact pos_of_mul_pos_right h ha.le)
    rw [h1] at h2
    exact h2

variable [Fintype T] [DecidableEq T]

theorem lineSource_isIrreducible (hirr : src.stateMatrix.IsIrreducible) :
    (src.lineSource φ).stateMatrix.IsIrreducible := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos (src.lineSource φ).stateMatrix_nonneg]
  intro t u
  obtain ⟨k, -, hk⟩ := (Matrix.isIrreducible_iff_exists_pow_pos src.stateMatrix_nonneg).1 hirr
    (src.next (φ t).1.1 (φ t).1.2) (φ u).1.1
  obtain ⟨w, hw, hpos, hst⟩ := (src.stateMatrix_pow_pos_iff k _ _).1 hk
  have h : 0 < src.probFrom (src.next (φ t).1.1 (φ t).1.2) (w ++ [(φ u).1.2]) := by
    rw [probFrom_append, hst]
    refine mul_pos hpos ?_
    simpa [probFrom] using (φ u).2
  refine ⟨k + 1, k.succ_pos, ((src.lineSource φ).stateMatrix_pow_pos_iff _ _ _).2
    ⟨w ++ [(φ u).1.2], by simp [hw], by rwa [lineSource_probFrom], φ.injective (Subtype.ext ?_)⟩⟩
  rw [src.lineSource_stateAfter φ t w _ h, hst]

omit [DecidableEq S] [DecidableEq T] in
/-- A sum over the lines of positive probability, for a function that vanishes on the others. -/
theorem sum_lineSource (f : S × A → ℝ) (hf : ∀ e, src.prob e.1 e.2 = 0 → f e = 0) :
    ∑ t, f (φ t).1 = ∑ s, ∑ a, f (s, a) := by
  classical
  rw [φ.sum_comp fun e ↦ f e.1, ← Fintype.sum_prod_type]
  rw [← sum_subtype (univ.filter fun e : S × A ↦ 0 < src.prob e.1 e.2) (by simp) f, sum_filter]
  refine sum_congr rfl fun e _ ↦ ?_
  split_ifs with h
  · rfl
  · exact (hf e (le_antisymm (not_lt.1 h) (src.prob_nonneg _ _))).symm

theorem lineSource_isStationary {π : S → ℝ} (hπ : MarkovChain.IsStationary src.stateMatrix π) :
    MarkovChain.IsStationary (src.lineSource φ).stateMatrix
      fun t ↦ π (φ t).1.1 * src.prob (φ t).1.1 (φ t).1.2 := by
  classical
  refine ⟨fun t ↦ mul_nonneg (hπ.1 _) (src.prob_nonneg _ _), ?_, funext fun u ↦ ?_⟩
  · rw [src.sum_lineSource φ (fun e ↦ π e.1 * src.prob e.1 e.2) fun e h ↦ by simp [h]]
    simp [← mul_sum, src.sum_prob, hπ.2.1]
  · have hP : ∀ t, (src.lineSource φ).stateMatrix t u =
        if src.next (φ t).1.1 (φ t).1.2 = (φ u).1.1 then src.prob (φ u).1.1 (φ u).1.2 else 0 := by
      intro t
      have h1 : ∀ b, (if (src.lineSource φ).next t b = u then (src.lineSource φ).prob t b else 0) =
          if b = (φ u).1.2 then (if src.next (φ t).1.1 (φ t).1.2 = (φ u).1.1 then
            src.prob (φ u).1.1 (φ u).1.2 else 0) else 0 := by
        intro b
        have hiff : ∀ v : T, v = u ↔ (φ v).1 = (φ u).1 := fun v ↦
          ⟨fun h ↦ h ▸ rfl, fun h ↦ φ.injective (Subtype.ext h)⟩
        change (if _ then src.prob (src.next (φ t).1.1 (φ t).1.2) b else 0) = _
        rcases (src.prob_nonneg (src.next (φ t).1.1 (φ t).1.2) b).eq_or_lt with h | h
        · rw [← h, ite_self]
          split_ifs with h2 h3
          · rw [← h3, ← h2]
            exact h
          all_goals rfl
        · simp only [hiff, src.lineSource_next φ h, Prod.ext_iff]
          by_cases h2 : b = (φ u).1.2 <;>
            by_cases h3 : src.next (φ t).1.1 (φ t).1.2 = (φ u).1.1 <;> simp [h2, h3]
      simp only [stateMatrix, sum_filter, h1, sum_ite_eq', mem_univ, ite_true]
    simp only [Matrix.vecMul, dotProduct, hP]
    rw [src.sum_lineSource φ (fun e ↦ π e.1 * src.prob e.1 e.2 *
      if src.next e.1 e.2 = (φ u).1.1 then src.prob (φ u).1.1 (φ u).1.2 else 0)
      fun e h ↦ by simp [h]]
    have h3 : ∀ s, ∑ a, π s * src.prob s a *
        (if src.next s a = (φ u).1.1 then src.prob (φ u).1.1 (φ u).1.2 else 0) =
        π s * src.stateMatrix s (φ u).1.1 * src.prob (φ u).1.1 (φ u).1.2 := by
      intro s
      simp only [stateMatrix, sum_filter, mul_sum, sum_mul]
      refine sum_congr rfl fun a _ ↦ ?_
      split_ifs <;> ring
    simp only [h3, ← sum_mul]
    rw [← congrFun hπ.2.2 (φ u).1.1]
    rfl

end Sequences

section StrongLaw

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [DiscreteMeasurableSpace S]
  [MeasurableSpace A] [DiscreteMeasurableSpace A] {ℙ : Measure Ω}
  {μ : S → ℝ} {Z₀ : Ω → S} {X : ℕ → Ω → A}

omit [DecidableEq S] in
theorem measurable_stateSeq (hZ : Measurable Z₀) (hXm : ∀ k, Measurable (X k)) (k : ℕ) :
    Measurable fun ω ↦ src.stateSeq (Z₀ ω) (fun k ↦ X k ω) k := by
  induction k with
  | zero => exact hZ
  | succ k ih =>
    exact (measurable_of_countable fun q : S × A ↦ src.next q.1 q.2).comp
      (ih.prodMk (hXm k))

omit [DecidableEq S] [DiscreteMeasurableSpace S] [DiscreteMeasurableSpace A] in
/-- Almost surely every initial segment of the sequence of letters has positive probability. -/
theorem ae_probFrom_pos (hX : src.IsLetterProcess ℙ μ Z₀ X) :
    ∀ᵐ ω ∂ℙ, ∀ N, 0 < src.probFrom (Z₀ ω) (List.ofFn fun i : Fin N ↦ X i ω) := by
  refine ae_all_iff.2 fun N ↦ ?_
  have h : ∀ᵐ ω ∂ℙ, ∀ (s : S) (w : Fin N → A), src.probFrom s (List.ofFn w) = 0 →
      ¬ (Z₀ ω = s ∧ ∀ k : Fin N, X k ω = w k) := by
    refine ae_all_iff.2 fun s ↦ ae_all_iff.2 fun w ↦ ?_
    by_cases h0 : src.probFrom s (List.ofFn w) = 0
    · have := hX.2.2 N s w
      rw [h0, mul_zero, ENNReal.ofReal_zero] at this
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with ω hω _ using hω
    · exact Eventually.of_forall fun ω h ↦ absurd h h0
  filter_upwards [h] with ω hω
  exact (src.probFrom_nonneg _ _).lt_of_ne fun h0 ↦ hω _ _ h0.symm ⟨rfl, fun _ ↦ rfl⟩

/-- The states of a source form a Markov chain with the transition matrix `stateMatrix`. -/
theorem isMarkovChain_stateSeq (hX : src.IsLetterProcess ℙ μ Z₀ X) :
    MarkovChain.IsMarkovChain ℙ μ src.stateMatrix
      fun k ω ↦ src.stateSeq (Z₀ ω) (fun k ↦ X k ω) k := by
  classical
  refine ⟨src.measurable_stateSeq hX.1 hX.2.1, fun N x ↦ ?_⟩
  set W : Finset (Fin N → A) := {w | src.statePath (x 0) w = x} with hW
  have hset : {ω | ∀ k : Fin (N + 1), src.stateSeq (Z₀ ω) (fun k ↦ X k ω) k = x k} =
      ⋃ w ∈ W, {ω | Z₀ ω = x 0 ∧ ∀ k : Fin N, X k ω = w k} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, hW, mem_filter, mem_univ, true_and]
    constructor
    · intro h
      have h0 : Z₀ ω = x 0 := h 0
      refine ⟨fun k ↦ X k ω, funext fun k ↦ ?_, h0, fun _ ↦ rfl⟩
      rw [← h0]
      exact (src.statePath_eq_stateSeq (Z₀ ω) (fun k ↦ X k ω) k).trans (h k)
    · rintro ⟨w, hw, h0, hXw⟩ k
      have hw' : (fun k : Fin N ↦ X k ω) = w := funext hXw
      have := src.statePath_eq_stateSeq (Z₀ ω) (fun k ↦ X k ω) k
      rw [← this, hw', h0, hw]
  have hmeas : ∀ w ∈ W, MeasurableSet {ω | Z₀ ω = x 0 ∧ ∀ k : Fin N, X k ω = w k} := by
    intro w _
    rw [Set.ofPred_and, Set.ofPred_forall]
    exact (hX.1 (measurableSet_singleton (x 0))).inter
      (MeasurableSet.iInter fun k ↦ hX.2.1 k (measurableSet_singleton (w k)))
  have hdisj : Set.PairwiseDisjoint (W : Set (Fin N → A))
      fun w ↦ {ω | Z₀ ω = x 0 ∧ ∀ k : Fin N, X k ω = w k} := by
    intro w _ v _ hne
    refine Set.disjoint_left.2 fun ω h1 h2 ↦ hne (funext fun k ↦ ?_)
    rw [← h1.2 k, h2.2 k]
  have hprod : ∏ k : Fin N, src.stateMatrix (x k.castSucc) (x k.succ) =
      ∑ w ∈ W, src.probFrom (x 0) (List.ofFn w) := by
    have h := src.sum_pathProb_mul (Pi.single (x 0) 1) (N := N) fun y ↦ if y = x then 1 else 0
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at h
    rw [sum_eq_single (x 0) (fun t _ ht ↦ by simp [ht]) (by simp)] at h
    simpa [MarkovChain.pathProb, hW, sum_filter] using h
  rw [hset, measure_biUnion_finset hdisj hmeas, MarkovChain.pathProb, hprod,
    ENNReal.ofReal_mul' (sum_nonneg fun w _ ↦ src.probFrom_nonneg _ _),
    ENNReal.ofReal_sum_of_nonneg fun w _ ↦ src.probFrom_nonneg _ _, mul_sum]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [hX.2.2, ENNReal.ofReal_mul' (src.probFrom_nonneg _ _)]

variable [IsProbabilityMeasure ℙ] [DecidableEq A]

omit [DecidableEq A] in
/-- Almost surely the frequency of a state tends to its stationary probability. -/
private theorem ae_tendsto_stateFrequency (hirr : src.stateMatrix.IsIrreducible) {π : S → ℝ}
    (hπ : MarkovChain.IsStationary src.stateMatrix π) (hX : src.IsLetterProcess ℙ μ Z₀ X) (s : S) :
    ∀ᵐ ω ∂ℙ, Tendsto (fun N : ℕ ↦
      (#{k : Fin N | src.stateSeq (Z₀ ω) (fun k ↦ X k ω) k = s} : ℝ) / N) atTop (𝓝 (π s)) := by
  have h := ae_all_iff.2 fun j ↦ MarkovChain.ae_tendsto_transitionCount
    src.stateMatrix_mem_rowStochastic hirr hπ (src.isMarkovChain_stateSeq hX) s j
  filter_upwards [h] with ω hω
  have h1 := tendsto_finsetSum univ fun j _ ↦ hω j
  have hrow : ∑ j, src.stateMatrix s j = 1 :=
    (Matrix.mem_rowStochastic_iff_sum.1 src.stateMatrix_mem_rowStochastic).2 s
  rw [← mul_sum, hrow, mul_one] at h1
  refine h1.congr fun N ↦ ?_
  rw [← sum_div]
  congr 1
  simp only [MarkovChain.transitionCount_eq_sum]
  rw [sum_comm, card_filter]
  push_cast
  refine sum_congr rfl fun k _ ↦ ?_
  by_cases hk : src.stateSeq (Z₀ ω) (fun k ↦ X k ω) k = s <;> simp [hk]

omit [IsProbabilityMeasure ℙ] in
/-- The induction step on the length of the words: the word `a w` occurs from the state `s` where
the word `w` occurs, in the source of the lines, from the line `(s, a)`. -/
private theorem ae_tendsto_stateWordFrequency_succ {m : ℕ}
    (IH : ∀ (n : ℕ) (src' : UnifilarSource (Fin n) A), src'.stateMatrix.IsIrreducible →
      ∀ π' : Fin n → ℝ, MarkovChain.IsStationary src'.stateMatrix π' →
      ∀ (μ' : Fin n → ℝ) (Z₀' : Ω → Fin n) (X' : ℕ → Ω → A), src'.IsLetterProcess ℙ μ' Z₀' X' →
      ∀ (t : Fin n) (w : Fin m → A), ∀ᵐ ω ∂ℙ, Tendsto (fun N : ℕ ↦
        (#{k : Fin N | src'.stateSeq (Z₀' ω) (fun k ↦ X' k ω) k = t ∧
          ∀ i : Fin m, X' (k + i) ω = w i} : ℝ) / N) atTop
        (𝓝 (π' t * src'.probFrom t (List.ofFn w))))
    (hirr : src.stateMatrix.IsIrreducible) {π : S → ℝ}
    (hπ : MarkovChain.IsStationary src.stateMatrix π) (hX : src.IsLetterProcess ℙ μ Z₀ X)
    (s : S) (w : Fin (m + 1) → A) :
    ∀ᵐ ω ∂ℙ, Tendsto (fun N : ℕ ↦
      (#{k : Fin N | src.stateSeq (Z₀ ω) (fun k ↦ X k ω) k = s ∧
        ∀ i : Fin (m + 1), X (k + i) ω = w i} : ℝ) / N) atTop
      (𝓝 (π s * src.probFrom s (List.ofFn w))) := by
  classical
  obtain ⟨a, v, rfl⟩ : ∃ a v, w = (Fin.cons a v : Fin (m + 1) → A) :=
    ⟨w 0, Fin.tail w, (Fin.cons_self_tail w).symm⟩
  have hpos := src.ae_probFrom_pos hX
  rw [probFrom_cons]
  rcases (src.prob_nonneg s a).eq_or_lt with h0 | h0
  · filter_upwards [hpos] with ω hω
    rw [← h0, zero_mul, mul_zero]
    refine tendsto_const_nhds.congr fun N ↦ ?_
    rw [filter_eq_empty_iff.2]
    · simp
    · rintro k - ⟨h1, h2⟩
      have h3 := (src.prob_stateSeq_pos (z := Z₀ ω) (x := fun k ↦ X k ω) hω k)
      have h4 : X k ω = a := by simpa using h2 0
      rw [h1, h4, ← h0] at h3
      exact lt_irrefl _ h3
  set φ : Fin (Fintype.card {e : S × A // 0 < src.prob e.1 e.2}) ≃
    {e : S × A // 0 < src.prob e.1 e.2} := (Fintype.equivFin _).symm
  set t₀ := φ.symm ⟨(s, a), h0⟩ with ht₀
  set Z₀' : Ω → Fin (Fintype.card {e : S × A // 0 < src.prob e.1 e.2}) := fun ω ↦
    if h : 0 < src.prob (Z₀ ω) (X 0 ω) then φ.symm ⟨(Z₀ ω, X 0 ω), h⟩ else t₀ with hZ₀'
  have hφZ : ∀ ω, 0 < src.prob (Z₀ ω) (X 0 ω) → (φ (Z₀' ω)).1 = (Z₀ ω, X 0 ω) := fun ω h ↦ by
    simp [hZ₀', h]
  have hproc : (src.lineSource φ).IsLetterProcess ℙ
      (fun t ↦ μ (φ t).1.1 * src.prob (φ t).1.1 (φ t).1.2) Z₀' fun k ↦ X (k + 1) := by
    refine ⟨?_, fun k ↦ hX.2.1 (k + 1), fun N t u ↦ ?_⟩
    · exact (measurable_of_countable fun q : S × A ↦
        if h : 0 < src.prob q.1 q.2 then φ.symm ⟨q, h⟩ else t₀).comp (hX.1.prodMk (hX.2.1 0))
    · have hae : {ω | Z₀' ω = t ∧ ∀ k : Fin N, X (k + 1) ω = u k} =ᵐ[ℙ]
          {ω | Z₀ ω = (φ t).1.1 ∧ ∀ k : Fin (N + 1),
            X k ω = (Fin.cons (φ t).1.2 u : Fin (N + 1) → A) k} := by
        filter_upwards [hpos] with ω hω
        have h1 : 0 < src.prob (Z₀ ω) (X 0 ω) :=
          (src.prob_stateSeq_pos (z := Z₀ ω) (x := fun k ↦ X k ω) hω 0)
        change (Z₀' ω = t ∧ ∀ k : Fin N, X (k + 1) ω = u k) ↔ (Z₀ ω = (φ t).1.1 ∧
          ∀ k : Fin (N + 1), X k ω = (Fin.cons (φ t).1.2 u : Fin (N + 1) → A) k)
        rw [Fin.forall_fin_succ]
        have h2 : Z₀' ω = t ↔ Z₀ ω = (φ t).1.1 ∧ X 0 ω = (φ t).1.2 := by
          rw [← φ.injective.eq_iff, Subtype.ext_iff, hφZ ω h1, Prod.ext_iff]
        simp [h2, and_assoc]
      rw [measure_congr hae, hX.2.2, probFrom_cons, lineSource_probFrom, mul_assoc]
  have h := IH _ (src.lineSource φ) (src.lineSource_isIrreducible φ hirr) _
    (src.lineSource_isStationary φ hπ) _ Z₀' _ hproc t₀ v
  filter_upwards [h, hpos] with ω hω hposω
  have hφ₀ : (φ t₀).1 = (s, a) := by simp [ht₀]
  rw [lineSource_probFrom, hφ₀] at hω
  have hseq : ∀ k, (φ ((src.lineSource φ).stateSeq (Z₀' ω) (fun k ↦ X (k + 1) ω) k)).1 =
      (src.stateSeq (Z₀ ω) (fun k ↦ X k ω) k, X k ω) := by
    intro k
    induction k with
    | zero => exact hφZ ω (src.prob_stateSeq_pos (z := Z₀ ω) (x := fun k ↦ X k ω) hposω 0)
    | succ k ih =>
      have h1 := src.prob_stateSeq_pos (z := Z₀ ω) (x := fun k ↦ X k ω) hposω (k + 1)
      have h2 := src.lineSource_next φ
        (t := (src.lineSource φ).stateSeq (Z₀' ω) (fun k ↦ X (k + 1) ω) k) (b := X (k + 1) ω)
        (by rw [ih]; exact h1)
      rw [ih] at h2
      exact h2
  rw [← mul_assoc]
  refine hω.congr fun N ↦ ?_
  congr 3
  ext k
  simp only [mem_filter, mem_univ, true_and]
  rw [← φ.injective.eq_iff, Subtype.ext_iff, hseq, hφ₀, Prod.ext_iff, Fin.forall_fin_succ]
  simp [and_assoc, add_assoc]

private theorem ae_tendsto_stateWordFrequency_fin (m : ℕ) :
    ∀ (n : ℕ) (src' : UnifilarSource (Fin n) A), src'.stateMatrix.IsIrreducible →
      ∀ π' : Fin n → ℝ, MarkovChain.IsStationary src'.stateMatrix π' →
      ∀ (μ' : Fin n → ℝ) (Z₀' : Ω → Fin n) (X' : ℕ → Ω → A), src'.IsLetterProcess ℙ μ' Z₀' X' →
      ∀ (t : Fin n) (w : Fin m → A), ∀ᵐ ω ∂ℙ, Tendsto (fun N : ℕ ↦
        (#{k : Fin N | src'.stateSeq (Z₀' ω) (fun k ↦ X' k ω) k = t ∧
          ∀ i : Fin m, X' (k + i) ω = w i} : ℝ) / N) atTop
        (𝓝 (π' t * src'.probFrom t (List.ofFn w))) := by
  induction m with
  | zero =>
    intro n src' hirr π' hπ' μ' Z₀' X' hX' t w
    simpa [probFrom] using src'.ae_tendsto_stateFrequency hirr hπ' hX' t
  | succ m ih =>
    intro n src' hirr π' hπ' μ' Z₀' X' hX' t w
    exact src'.ae_tendsto_stateWordFrequency_succ ih hirr hπ' hX' t w

/-- For an irreducible source with stationary law `π`, started with any law, almost surely the
frequency of the positions where the state is `s` and the word `w` follows tends to
`πₛ pₛ(w)`. -/
theorem ae_tendsto_stateWordFrequency (hirr : src.stateMatrix.IsIrreducible) {π : S → ℝ}
    (hπ : MarkovChain.IsStationary src.stateMatrix π) (hX : src.IsLetterProcess ℙ μ Z₀ X) (s : S)
    {m : ℕ} (w : Fin m → A) :
    ∀ᵐ ω ∂ℙ, Tendsto (fun N : ℕ ↦
      (#{k : Fin N | src.stateSeq (Z₀ ω) (fun k ↦ X k ω) k = s ∧
        ∀ i : Fin m, X (k + i) ω = w i} : ℝ) / N) atTop
      (𝓝 (π s * src.probFrom s (List.ofFn w))) := by
  cases m with
  | zero => simpa [probFrom] using src.ae_tendsto_stateFrequency hirr hπ hX s
  | succ m =>
    exact src.ae_tendsto_stateWordFrequency_succ (ae_tendsto_stateWordFrequency_fin m)
      hirr hπ hX s w

end StrongLaw

/-- **Ergodic theorem for the words of a source.** For an irreducible source with stationary law
`π`, started with any law, almost surely the frequency of the word `w` among the first `N` positions
of the sequence tends to its stationary probability `p(w)`. Proof: by the strong law of large
numbers for finite Markov chains, applied to the chain of the states and, by induction on the length
of the word, to the chain of the lines. -/
theorem ae_tendsto_wordFrequency [DecidableEq A] {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    (hirr : src.stateMatrix.IsIrreducible) {π : S → ℝ}
    (hπ : MarkovChain.IsStationary src.stateMatrix π) {μ : S → ℝ} {Z₀ : Ω → S}
    {X : ℕ → Ω → A} (hX : src.IsLetterProcess ℙ μ Z₀ X) {m : ℕ} (w : Fin m → A) :
    ∀ᵐ ω ∂ℙ, Tendsto
      (fun N : ℕ ↦ (#{k : Fin N | ∀ i : Fin m, X (k + i) ω = w i} : ℝ) / N) atTop
      (𝓝 (src.wordProb π w)) := by
  filter_upwards [ae_all_iff.2 fun s ↦ src.ae_tendsto_stateWordFrequency hirr hπ hX s w] with ω hω
  refine (tendsto_finsetSum univ fun s _ ↦ hω s).congr fun N ↦ ?_
  rw [← sum_div]
  congr 1
  rw [card_eq_sum_card_fiberwise (t := univ)
    (f := fun k : Fin N ↦ src.stateSeq (Z₀ ω) (fun k ↦ X k ω) k) fun _ _ ↦ mem_univ _]
  push_cast
  refine sum_congr rfl fun s _ ↦ ?_
  rw [filter_filter]
  simp only [and_comm]

end UnifilarSource

end InformationTheory
