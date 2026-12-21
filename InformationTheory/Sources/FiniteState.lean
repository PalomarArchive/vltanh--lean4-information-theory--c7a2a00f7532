module

public import InformationTheory.Entropy.Properties
public import InformationTheory.Sources.Unifilar
public import MarkovChains.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Finite-state sources with letters on the transitions

A finite-state source is a Markov chain on a finite set of states in which every transition
produces a letter. It is given by its lines: each line goes from a state to a state, carries a
probability and is labelled by a letter, and the probabilities of the lines out of each state sum
to one. Several lines may join the same two states, and lines out of one state may carry the same
letter; the letter sequence then does not determine the states. The entropy of such a source is its
entropy rate, the limit of `G_N`, the entropy of the first `N` letters divided by `N`.

## Main definitions

* `InformationTheory.FiniteStateSource S E L`: states `S`, lines `E`, letters `L`.
* `FiniteStateSource.stateMatrix`: the transition matrix of the states.
* `FiniteStateSource.letterLaw μ w`: the probability that the first letters are `w`, with the law
  `μ` of the initial state.
* `FiniteStateSource.blockEntropy μ N`: `G_N`, the entropy of the first `N` letters divided by `N`.

## Main results

* `FiniteStateSource.isStationaryLaw_letterLaw`: for a stationary law of the states, the letters
  have a stationary family of laws.
* `FiniteStateSource.exists_tendsto_blockEntropy`: for a stationary law of the states, `G_N`
  converges.
* `UnifilarSource.toFiniteStateSource`, `UnifilarSource.toFiniteStateSource_letterLaw`,
  `UnifilarSource.tendsto_toFiniteStateSource_blockEntropy`: a unifilar source is a finite-state
  source with the same law of letters, and its entropy is the entropy rate.
-/

@[expose] public section

open Filter Topology Finset

namespace InformationTheory

/-- A finite-state source with letters on its transitions: lines `e : E`, each from the state
`fromState e` to the state `toState e`, labelled by the letter `label e` and carrying the
probability `prob e`; the probabilities of the lines out of each state sum to one. -/
structure FiniteStateSource (S E L : Type*) [Fintype E] [DecidableEq S] where
  /-- The state a line starts from. -/
  fromState : E → S
  /-- The state a line leads to. -/
  toState : E → S
  /-- The letter produced along a line. -/
  label : E → L
  /-- The probability of a line, given its starting state. -/
  prob : E → ℝ
  prob_nonneg : ∀ e, 0 ≤ prob e
  sum_prob : ∀ s, ∑ e with fromState e = s, prob e = 1

namespace FiniteStateSource

variable {S E L : Type*} [Fintype S] [Fintype E] [DecidableEq S]

/-- The transition matrix of the states: `P s t` is the total probability of the lines from `s` to
`t`. -/
noncomputable def stateMatrix (F : FiniteStateSource S E L) : Matrix S S ℝ :=
  fun s t ↦ ∑ e with F.fromState e = s ∧ F.toState e = t, F.prob e

/-- The probability that the source, started in the state `s`, follows the lines of `l` in order:
zero unless each line starts where the previous one ends. -/
noncomputable def pathProbFrom (F : FiniteStateSource S E L) : S → List E → ℝ
  | _, [] => 1
  | s, e :: l => if F.fromState e = s then F.prob e * F.pathProbFrom (F.toState e) l else 0

/-- The probability that the first `N` lines are `l 0, …, l (N - 1)`, with the law `μ` of the
initial state. -/
noncomputable def lineLaw (F : FiniteStateSource S E L) (μ : S → ℝ) {N : ℕ} (l : Fin N → E) : ℝ :=
  ∑ s, μ s * F.pathProbFrom s (List.ofFn l)

variable [DecidableEq L]

/-- The probability that the first `N` letters are `w 0, …, w (N - 1)`, with the law `μ` of the
initial state. -/
noncomputable def letterLaw (F : FiniteStateSource S E L) (μ : S → ℝ) {N : ℕ} (w : Fin N → L) :
    ℝ :=
  ∑ l : Fin N → E with F.label ∘ l = w, F.lineLaw μ l

/-- `G_N`: the entropy of the first `N` letters, divided by `N`. -/
noncomputable def blockEntropy (F : FiniteStateSource S E L) (μ : S → ℝ) (N : ℕ) : ℝ :=
  entropyMap (fun l : Fin N → E ↦ F.lineLaw μ l) (fun l ↦ F.label ∘ l) / N

omit [Fintype S] [DecidableEq L] in
theorem pathProbFrom_nonneg (F : FiniteStateSource S E L) (s : S) (l : List E) :
    0 ≤ F.pathProbFrom s l := by
  induction l generalizing s with
  | nil => exact zero_le_one
  | cons e l ih =>
    rw [pathProbFrom]
    split_ifs
    exacts [mul_nonneg (F.prob_nonneg e) (ih _), le_rfl]

omit [Fintype S] [DecidableEq L] in
theorem sum_pathProbFrom_append (F : FiniteStateSource S E L) (s : S) (l : List E) :
    ∑ e, F.pathProbFrom s (l ++ [e]) = F.pathProbFrom s l := by
  induction l generalizing s with
  | nil =>
    simp only [List.nil_append, pathProbFrom, mul_one]
    rw [← sum_filter, F.sum_prob]
  | cons e l ih =>
    simp only [List.cons_append, pathProbFrom]
    split_ifs
    · rw [← mul_sum, ih]
    · simp

omit [DecidableEq L] in
/-- With a stationary law of the states, the lines have a stationary family of laws. -/
theorem isStationaryLaw_lineLaw (F : FiniteStateSource S E L) {μ : S → ℝ}
    (hμ : MarkovChain.IsStationary F.stateMatrix μ) :
    IsStationaryLaw fun N (l : Fin N → E) ↦ F.lineLaw μ l where
  nonneg N l := sum_nonneg fun s _ ↦ mul_nonneg (hμ.1 s) (F.pathProbFrom_nonneg s _)
  zero l := by simp [lineLaw, pathProbFrom, hμ.2.1]
  sum_snoc N l := by
    simp only [lineLaw]
    rw [sum_comm]
    simp only [← mul_sum, UnifilarSource.ofFn_block_snoc, sum_pathProbFrom_append]
  sum_cons N l := by
    simp only [lineLaw, UnifilarSource.ofFn_block_cons, pathProbFrom, mul_ite, mul_zero,
      sum_ite_eq, mem_univ, ite_true]
    rw [← sum_fiberwise univ F.toState]
    refine sum_congr rfl fun t _ ↦ ?_
    have h : μ t = ∑ e with F.toState e = t, μ (F.fromState e) * F.prob e := by
      rw [← congrFun hμ.2.2 t]
      simp only [Matrix.vecMul, dotProduct, stateMatrix, mul_sum]
      rw [← sum_fiberwise (univ.filter fun e ↦ F.toState e = t) F.fromState]
      refine sum_congr rfl fun s _ ↦ ?_
      rw [filter_filter]
      refine sum_congr (by ext e; simp [and_comm]) fun e he ↦ ?_
      rw [(mem_filter.1 he).2.2]
    rw [h, sum_mul]
    refine sum_congr rfl fun e he ↦ ?_
    rw [(mem_filter.1 he).2, mul_assoc]

/-- With a stationary law of the states, the letters have a stationary family of laws. -/
theorem isStationaryLaw_letterLaw [Fintype L] (F : FiniteStateSource S E L) {μ : S → ℝ}
    (hμ : MarkovChain.IsStationary F.stateMatrix μ) :
    IsStationaryLaw fun N (w : Fin N → L) ↦ F.letterLaw μ w :=
  (F.isStationaryLaw_lineLaw hμ).map F.label

/-- `G_N` is the entropy per letter of the law of the letters. -/
theorem lawBlockEntropy_letterLaw [Fintype L] (F : FiniteStateSource S E L) (μ : S → ℝ) (N : ℕ) :
    lawBlockEntropy (fun N (w : Fin N → L) ↦ F.letterLaw μ w) N = F.blockEntropy μ N := by
  rw [lawBlockEntropy, blockEntropy, entropyMap_eq_entropy]
  rfl

/-- For a stationary law of the states, `G_N` converges: the entropy rate of the source. Proof: the
letters have a stationary family of laws, for which the entropy of a letter given the letters before
it does not increase with their number. -/
theorem exists_tendsto_blockEntropy (F : FiniteStateSource S E L) {μ : S → ℝ}
    (hμ : MarkovChain.IsStationary F.stateMatrix μ) :
    ∃ H : ℝ, Tendsto (F.blockEntropy μ) atTop (𝓝 H) := by
  set f : E → {x // x ∈ univ.image F.label} := fun e ↦
    ⟨F.label e, mem_image_of_mem _ (mem_univ e)⟩ with hf
  obtain ⟨H, -, hH⟩ := ((F.isStationaryLaw_lineLaw hμ).map f).exists_tendsto
  refine ⟨H, hH.congr fun N ↦ ?_⟩
  have hinj : Function.Injective fun (w : Fin N → {x // x ∈ univ.image F.label}) k ↦ (w k : L) :=
    fun w v h ↦ funext fun k ↦ Subtype.ext (congrFun h k)
  rw [lawBlockEntropy, ← entropyMap_eq_entropy, blockEntropy,
    ← entropyMap_comp_injective _ _ hinj]
  rfl

end FiniteStateSource

namespace UnifilarSource

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]

/-- A unifilar source as a finite-state source: its lines are the pairs `(s, a)` of a state and a
letter, from `s` to `next s a`, labelled `a`, with probability `pₛ(a)`. -/
noncomputable def toFiniteStateSource (src : UnifilarSource S A) :
    FiniteStateSource S (S × A) A where
  fromState e := e.1
  toState e := src.next e.1 e.2
  label e := e.2
  prob e := src.prob e.1 e.2
  prob_nonneg e := src.prob_nonneg e.1 e.2
  sum_prob s := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp [Finset.sum_ite_eq', src.sum_prob]

theorem toFiniteStateSource_stateMatrix (src : UnifilarSource S A) :
    src.toFiniteStateSource.stateMatrix = src.stateMatrix := by
  ext s t
  rw [FiniteStateSource.stateMatrix, stateMatrix, sum_filter, sum_filter, Fintype.sum_prod_type,
    sum_eq_single s (fun u _ hu ↦ by simp [toFiniteStateSource, hu]) (by simp)]
  simp [toFiniteStateSource]

/-- The law of the letters of a unifilar source, seen as a finite-state source, is `wordProb`. -/
theorem toFiniteStateSource_letterLaw [DecidableEq A] (src : UnifilarSource S A) (μ : S → ℝ)
    {N : ℕ} (w : Fin N → A) : src.toFiniteStateSource.letterLaw μ w = src.wordProb μ w := by
  have key : ∀ (N : ℕ) (w : Fin N → A) (s : S),
      ∑ l : Fin N → S × A, (if (fun k ↦ (l k).2) = w then
        src.toFiniteStateSource.pathProbFrom s (List.ofFn l) else 0) =
        src.probFrom s (List.ofFn w) := by
    intro N
    induction N with
    | zero =>
      intro w s
      simp [FiniteStateSource.pathProbFrom, probFrom, Subsingleton.elim _ w]
    | succ N ih =>
      intro w s
      obtain ⟨a, v, rfl⟩ : ∃ a v, w = (Fin.cons a v : Fin (N + 1) → A) :=
        ⟨w 0, Fin.tail w, (Fin.cons_self_tail w).symm⟩
      have h : ∀ (e : S × A) (l : Fin N → S × A),
          ((fun k ↦ ((Fin.cons e l : Fin (N + 1) → S × A) k).2) = Fin.cons a v) ↔
            e.2 = a ∧ (fun k ↦ (l k).2) = v := by
        intro e l
        simp only [funext_iff, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
      rw [sum_block_cons]
      simp only [h, ofFn_block_cons, FiniteStateSource.pathProbFrom, probFrom,
        Fintype.sum_prod_type]
      rw [sum_eq_single s (fun u _ hu ↦ by simp [toFiniteStateSource, hu]) (by simp),
        sum_eq_single a (fun b _ hb ↦ by simp [hb]) (by simp), ← ih, mul_sum]
      refine sum_congr rfl fun l _ ↦ ?_
      simp [toFiniteStateSource]
  simp only [FiniteStateSource.letterLaw, FiniteStateSource.lineLaw, wordProb, sum_filter, ← key,
    mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun l _ ↦ ?_
  have : (src.toFiniteStateSource.label ∘ l = w) ↔ (fun k ↦ (l k).2) = w := Iff.rfl
  by_cases h : (fun k ↦ (l k).2) = w <;> simp [this, h]

/-- The entropy rate of a unifilar source with a stationary law `π`, seen as a finite-state source,
is its entropy `∑ πₛ H(pₛ)`. -/
theorem tendsto_toFiniteStateSource_blockEntropy [DecidableEq A] (src : UnifilarSource S A)
    {π : S → ℝ} (hπ : MarkovChain.IsStationary src.stateMatrix π) :
    Tendsto (src.toFiniteStateSource.blockEntropy π) atTop (𝓝 (src.entropy π)) := by
  refine (src.tendsto_blockEntropy hπ).congr fun N ↦ ?_
  rw [FiniteStateSource.blockEntropy, entropyMap_eq_entropy, blockEntropy]
  congr 2
  exact funext fun w ↦ (src.toFiniteStateSource_letterLaw π w).symm

end UnifilarSource

end InformationTheory
