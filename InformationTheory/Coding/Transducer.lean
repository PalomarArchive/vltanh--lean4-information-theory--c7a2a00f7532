module

public import InformationTheory.Coding.WordSums
public import InformationTheory.Coding.EntropyMap
public import InformationTheory.Sources.FiniteState
public import InformationTheory.Sources.Unifilar

/-! # Finite-state transducers

A discrete transducer with a finite memory reads input symbols one at a time. In the state `σ`, the
input symbol `x` produces a block `out x σ` of output symbols (possibly empty) and moves the
transducer to the state `next x σ`:

  `yₙ = out xₙ σₙ`,  `σₙ₊₁ = next xₙ σₙ`.

Two transducers in tandem, the output symbols of the first being the input symbols of the second,
form a transducer whose states are the pairs of states. A transducer is non-singular if a second
finite-state transducer, operating on its output, recovers its input, up to a bounded delay.

Driven by a finite-state source, a transducer produces a finite-state source whose states are the
pairs (state of the source, state of the transducer); its entropy per input symbol is at most the
entropy of the input, and equal to it when the transducer is non-singular (Shannon 1948).

## Main definitions

* `InformationTheory.Transducer X Y Q`
* `Transducer.blocksFrom`, `Transducer.outputFrom`: the blocks produced, and their concatenation.
* `Transducer.comp`: two transducers in tandem.
* `Transducer.IsNonsingular`
* `Transducer.jointMatrix`, `Transducer.outputLaw`, `Transducer.outputEntropy`: the transducer
  driven by a unifilar source.

## Main results

* `Transducer.outputFrom_comp`
* `Transducer.outputSource`, `Transducer.outputSource_letterLaw`,
  `Transducer.outputEntropy_eq_mul_blockEntropy`: the output source and its entropy.
* `Transducer.exists_finiteStateSource_letterLaw_eq_outputLaw`
* `Transducer.sum_mul_entropyMap_out_le`: the weighted sum over the pairs of states of the entropies
  of the blocks is at most the entropy of the source.
* `Transducer.IsNonsingular.exists_entropyMap_le`: the entropy of the input of a non-singular
  transducer is at most that of its output, up to a constant.
* `Transducer.exists_tendsto_outputEntropy`
-/

@[expose] public section

open Filter Topology Finset

namespace InformationTheory

/-- A finite-state transducer: in the state `σ`, the input symbol `x` produces the block `out x σ`
of output symbols and moves the transducer to the state `next x σ`. -/
structure Transducer (X Y Q : Type*) where
  /-- The block of output symbols produced by an input symbol in a state. -/
  out : X → Q → List Y
  /-- The state that follows. -/
  next : X → Q → Q

namespace Transducer

variable {X Y Z Q Q₂ : Type*}

/-- The state reached from `σ` after the input `w`. -/
def stateAfter (T : Transducer X Y Q) (σ : Q) (w : List X) : Q :=
  w.foldl (fun σ x ↦ T.next x σ) σ

/-- The blocks produced from the state `σ` on the input `w`, one block per input symbol. -/
def blocksFrom (T : Transducer X Y Q) : Q → List X → List (List Y)
  | _, [] => []
  | σ, x :: w => T.out x σ :: T.blocksFrom (T.next x σ) w

/-- The output produced from the state `σ` on the input `w`: the concatenation of the blocks. -/
def outputFrom (T : Transducer X Y Q) (σ : Q) (w : List X) : List Y :=
  (T.blocksFrom σ w).flatten

/-- Two transducers in tandem: the output of `T₁` is the input of `T₂`. -/
def comp (T₂ : Transducer Y Z Q₂) (T₁ : Transducer X Y Q) : Transducer X Z (Q × Q₂) where
  out x σ := T₂.outputFrom σ.2 (T₁.out x σ.1)
  next x σ := (T₁.next x σ.1, T₂.stateAfter σ.2 (T₁.out x σ.1))

theorem stateAfter_append (T : Transducer X Y Q) (σ : Q) (w w' : List X) :
    T.stateAfter σ (w ++ w') = T.stateAfter (T.stateAfter σ w) w' :=
  List.foldl_append

theorem outputFrom_append (T : Transducer X Y Q) (σ : Q) (w w' : List X) :
    T.outputFrom σ (w ++ w') = T.outputFrom σ w ++ T.outputFrom (T.stateAfter σ w) w' := by
  induction w generalizing σ with
  | nil => rfl
  | cons x w ih =>
    have h := ih (T.next x σ)
    simp only [outputFrom, blocksFrom, List.cons_append, List.flatten_cons, List.append_assoc]
      at h ⊢
    rw [h]
    rfl

/-- The transducers in tandem produce the output of `T₂` on the output of `T₁`. -/
theorem outputFrom_comp (T₂ : Transducer Y Z Q₂) (T₁ : Transducer X Y Q) (σ₁ : Q) (σ₂ : Q₂)
    (w : List X) :
    (T₂.comp T₁).outputFrom (σ₁, σ₂) w = T₂.outputFrom σ₂ (T₁.outputFrom σ₁ w) := by
  induction w generalizing σ₁ σ₂ with
  | nil => rfl
  | cons x w ih =>
    have h := ih (T₁.next x σ₁) (T₂.stateAfter σ₂ (T₁.out x σ₁))
    simp only [outputFrom, blocksFrom, List.flatten_cons] at h ⊢
    have h2 := T₂.outputFrom_append σ₂ (T₁.out x σ₁)
      (T₁.blocksFrom (T₁.next x σ₁) w).flatten
    simp only [outputFrom] at h2
    rw [h2, ← h]
    rfl

/-- The transducer is non-singular: a second transducer with finitely many states, started in a
state determined by the state of the first, recovers the input from the output, up to a bounded
delay `D`: its output is a prefix of the input, shorter by at most `D` symbols. -/
def IsNonsingular (T : Transducer X Y Q) : Prop :=
  ∃ (n : ℕ) (T' : Transducer Y X (Fin n)) (init : Q → Fin n) (D : ℕ),
    ∀ (σ : Q) (w : List X),
      T'.outputFrom (init σ) (T.outputFrom σ w) <+: w ∧
        w.length ≤ (T'.outputFrom (init σ) (T.outputFrom σ w)).length + D

variable {S : Type*} [Fintype S] [Fintype X] [Fintype Q] [DecidableEq S] [DecidableEq Q]

/-- The transition matrix of the pairs (state of the source, state of the transducer) when the
unifilar source `src` drives the transducer `T`. -/
noncomputable def jointMatrix (src : UnifilarSource S X) (T : Transducer X Y Q) :
    Matrix (S × Q) (S × Q) ℝ :=
  fun z z' ↦ ∑ x with (src.next z.1 x, T.next x z.2) = z', src.prob z.1 x

variable [DecidableEq Y]

/-- The probability that the source `src` driving `T`, with the joint law `ν` of the initial
states, makes `T` produce the blocks `y 0, …, y (N - 1)` on its first `N` input symbols. -/
noncomputable def outputLaw (T : Transducer X Y Q) (src : UnifilarSource S X) (ν : S × Q → ℝ)
    {N : ℕ} (y : Fin N → List Y) : ℝ :=
  ∑ z : S × Q, ∑ x : Fin N → X with T.blocksFrom z.2 (List.ofFn x) = List.ofFn y,
    ν z * src.probFrom z.1 (List.ofFn x)

/-- The entropy of the blocks produced on the first `N` input symbols. -/
noncomputable def outputEntropy (T : Transducer X Y Q) (src : UnifilarSource S X)
    (ν : S × Q → ℝ) (N : ℕ) : ℝ :=
  entropyMap (fun z : (S × Q) × (Fin N → X) ↦ ν z.1 * src.probFrom z.1.1 (List.ofFn z.2))
    (fun z ↦ T.blocksFrom z.1.2 (List.ofFn z.2))

/-- The finite-state source of the output of `T` driven by `src`: its states are the pairs
`(s, σ)` of a state of the source and a state of the transducer, its lines are the triples
`(s, σ, x)` of such a pair and an input symbol, from `(s, σ)` to `(next s x, next x σ)`, with the
probability `pₛ(x)` and labelled by the block `out x σ`. -/
noncomputable def outputSource (T : Transducer X Y Q) (src : UnifilarSource S X) :
    FiniteStateSource (S × Q) (S × Q × X) (List Y) where
  fromState e := (e.1, e.2.1)
  toState e := (src.next e.1 e.2.2, T.next e.2.2 e.2.1)
  label e := T.out e.2.2 e.2.1
  prob e := src.prob e.1 e.2.2
  prob_nonneg e := src.prob_nonneg e.1 e.2.2
  sum_prob z := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Prod.ext_iff, ite_and]
    simp [Finset.sum_ite_eq', src.sum_prob]

/-- The lines of the output source followed from the pair of states `z` on the input `w`. -/
private def linesFrom (T : Transducer X Y Q) (src : UnifilarSource S X) :
    S × Q → List X → List (S × Q × X)
  | _, [] => []
  | z, x :: w => (z.1, z.2, x) :: T.linesFrom src (src.next z.1 x, T.next x z.2) w

omit [Fintype S] [Fintype Q] [DecidableEq S] [DecidableEq Q] [DecidableEq Y] in
private theorem map_linesFrom (T : Transducer X Y Q) (src : UnifilarSource S X) (z : S × Q)
    (w : List X) :
    (T.linesFrom src z w).map (fun e ↦ T.out e.2.2 e.2.1) = T.blocksFrom z.2 w := by
  induction w generalizing z with
  | nil => rfl
  | cons x w ih => simp only [linesFrom, List.map_cons, blocksFrom, ih]

omit [DecidableEq Y] in
private theorem sum_pathProbFrom (T : Transducer X Y Q) (src : UnifilarSource S X) (z : S × Q)
    (N : ℕ) (G : List (S × Q × X) → ℝ) :
    ∑ l : Fin N → S × Q × X, (T.outputSource src).pathProbFrom z (List.ofFn l) * G (List.ofFn l) =
      ∑ x : Fin N → X, src.probFrom z.1 (List.ofFn x) * G (T.linesFrom src z (List.ofFn x)) := by
  induction N generalizing z G with
  | zero => simp [FiniteStateSource.pathProbFrom, UnifilarSource.probFrom, linesFrom]
  | succ N ih =>
    rw [sum_block_cons]
    have h1 : ∀ e : S × Q × X, ∑ l : Fin N → S × Q × X,
        (T.outputSource src).pathProbFrom z
          (List.ofFn (Fin.cons e l : Fin (N + 1) → S × Q × X)) *
            G (List.ofFn (Fin.cons e l : Fin (N + 1) → S × Q × X)) =
        if (e.1, e.2.1) = z then src.prob e.1 e.2.2 *
          ∑ x : Fin N → X, src.probFrom (src.next e.1 e.2.2) (List.ofFn x) *
            G (e :: T.linesFrom src (src.next e.1 e.2.2, T.next e.2.2 e.2.1) (List.ofFn x))
        else 0 := by
      intro e
      simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, FiniteStateSource.pathProbFrom]
      change ∑ l : Fin N → S × Q × X, (if (e.1, e.2.1) = z then src.prob e.1 e.2.2 *
        (T.outputSource src).pathProbFrom (src.next e.1 e.2.2, T.next e.2.2 e.2.1) (List.ofFn l)
          else 0) * G (e :: List.ofFn l) = _
      split_ifs with h
      · rw [← ih (src.next e.1 e.2.2, T.next e.2.2 e.2.1) fun l ↦ G (e :: l), mul_sum]
        exact sum_congr rfl fun l _ ↦ mul_assoc _ _ _
      · simp
    rw [sum_congr rfl fun e _ ↦ h1 e, Fintype.sum_prod_type, Fintype.sum_eq_single z.1,
      Fintype.sum_prod_type, Fintype.sum_eq_single z.2,
      WordSum.sum_probFrom_mul_succ src z.1 fun w ↦ G (T.linesFrom src z w)]
    · simp only [ite_eq_left, linesFrom]
    · intro σ hσ
      simp [Prod.ext_iff, hσ]
    · intro s hs
      simp [Prod.ext_iff, hs]

private theorem sum_lineLaw_eq (T : Transducer X Y Q) (src : UnifilarSource S X) (ν : S × Q → ℝ)
    {N : ℕ} (c : List (List Y)) :
    ∑ l : Fin N → S × Q × X with (List.ofFn l).map (T.outputSource src).label = c,
        (T.outputSource src).lineLaw ν l =
      ∑ z : S × Q, ∑ x : Fin N → X with T.blocksFrom z.2 (List.ofFn x) = c,
        ν z * src.probFrom z.1 (List.ofFn x) := by
  simp only [FiniteStateSource.lineLaw]
  rw [sum_comm]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [← mul_sum, ← mul_sum]
  congr 1
  have h := T.sum_pathProbFrom src z N
    fun l ↦ if l.map (fun e ↦ T.out e.2.2 e.2.1) = c then 1 else 0
  simp only [map_linesFrom, mul_ite, mul_one, mul_zero] at h
  rw [sum_filter, sum_filter]
  exact h

omit [DecidableEq Y] in
theorem outputSource_stateMatrix (T : Transducer X Y Q) (src : UnifilarSource S X) :
    (T.outputSource src).stateMatrix = jointMatrix src T := by
  funext z z'
  simp only [FiniteStateSource.stateMatrix, jointMatrix, sum_filter]
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single z.1, Fintype.sum_prod_type,
    Fintype.sum_eq_single z.2]
  · simp [outputSource]
  · intro σ hσ
    simp [outputSource, Prod.ext_iff, hσ]
  · intro s hs
    simp [outputSource, Prod.ext_iff, hs]

/-- The law of the letters of `outputSource` is the law of the blocks produced by `T`. -/
theorem outputSource_letterLaw (T : Transducer X Y Q) (src : UnifilarSource S X) (ν : S × Q → ℝ)
    {N : ℕ} (y : Fin N → List Y) : (T.outputSource src).letterLaw ν y = T.outputLaw src ν y := by
  rw [outputLaw, ← sum_lineLaw_eq]
  refine sum_congr (filter_congr fun l _ ↦ ?_) fun _ _ ↦ rfl
  rw [← List.ofFn_injective.eq_iff, List.map_ofFn]

/-- The entropy of the blocks produced on the first `N` input symbols is `N G_N` for
`outputSource`. -/
theorem outputEntropy_eq_mul_blockEntropy (T : Transducer X Y Q) (src : UnifilarSource S X)
    (ν : S × Q → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    T.outputEntropy src ν N = N * (T.outputSource src).blockEntropy ν N := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  rw [FiniteStateSource.blockEntropy, mul_div_cancel₀ _ hN',
    ← entropyMap_comp_injective _ _ (g := (List.ofFn : (Fin N → List Y) → List (List Y)))
      List.ofFn_injective, outputEntropy]
  refine entropyMap.congr fun c ↦ ?_
  have h := T.sum_lineLaw_eq src ν (N := N) c
  simp only [List.map_ofFn] at h
  rw [h, sum_filter, Fintype.sum_prod_type]
  exact sum_congr rfl fun z _ ↦ (sum_filter _ _).symm

/-- **The output of a transducer driven by a source is a finite-state source**, with the pairs of
states as states and the blocks of output symbols as letters. -/
theorem exists_finiteStateSource_letterLaw_eq_outputLaw (T : Transducer X Y Q)
    (src : UnifilarSource S X) (ν : S × Q → ℝ) :
    ∃ F : FiniteStateSource (S × Q) (S × Q × X) (List Y),
      F.stateMatrix = jointMatrix src T ∧
        ∀ (N : ℕ) (y : Fin N → List Y), F.letterLaw ν y = T.outputLaw src ν y := by
  exact ⟨T.outputSource src, T.outputSource_stateMatrix src,
    fun _ y ↦ T.outputSource_letterLaw src ν y⟩

omit [Fintype X] in
/-- A list of at most `D` symbols is recovered from its symbols at the places below `D`. -/
private theorem reduceOption_ofFn_getElem? {D : ℕ} (l : List X) (hl : l.length ≤ D) :
    (List.ofFn fun i : Fin D ↦ l[(i : ℕ)]?).reduceOption = l := by
  induction D generalizing l with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hl)]
    rfl
  | succ D ih =>
    rw [List.ofFn_succ]
    cases l with
    | nil =>
      simp [List.reduceOption]
    | cons a l =>
      have h := ih l (by simpa using hl)
      simpa [List.reduceOption] using h

omit [DecidableEq S] [DecidableEq Q] in
/-- **The weighted sum over the pairs of states.** The entropy of the block that `T` produces from
the pair of states `(s, σ)`, weighted by the probabilities `ν (s, σ)` of the pairs, is at most the
entropy `∑ₛ πₛ H(pₛ)` of the source: in each pair of states the block is a function of the input
symbol, so its entropy is at most `H(pₛ)`, and the sum over `σ` of `ν (s, σ)` is `πₛ`. The weighted
sum is the entropy of a block when the pair of states before it is known; when only the blocks
before it are known the entropy is at least as large, so the weighted sum is at most the entropy of
the output per input symbol. -/
theorem sum_mul_entropyMap_out_le (T : Transducer X Y Q) (src : UnifilarSource S X) {π : S → ℝ}
    {ν : S × Q → ℝ} (hν : ∀ z, 0 ≤ ν z) (hνπ : ∀ s, ∑ σ, ν (s, σ) = π s) :
    ∑ z : S × Q, ν z * entropyMap (src.prob z.1) (fun x ↦ T.out x z.2) ≤ src.entropy π := by
  calc _ ≤ ∑ z : S × Q, ν z * InformationTheory.entropy (src.prob z.1) :=
        sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
          (entropyMap.le_entropy (src.prob_nonneg z.1) _) (hν z)
    _ = _ := by
        rw [Fintype.sum_prod_type, UnifilarSource.entropy]
        refine sum_congr rfl fun s _ ↦ ?_
        change ∑ σ, ν (s, σ) * InformationTheory.entropy (src.prob s) = _
        rw [← sum_mul, hνπ]

omit [Fintype Q] [DecidableEq Q] [DecidableEq Y] in
/-- A non-singular transducer, started in a given state, sends at most `|X| ^ D` words of `N ≥ D`
symbols to the same output: the inverse transducer recovers all but the last `D` symbols. -/
theorem IsNonsingular.exists_ncard_le {T : Transducer X Y Q} (hT : T.IsNonsingular) :
    ∃ D : ℕ, ∀ (σ : Q) (N : ℕ), D ≤ N → ∀ s : List Y,
      {w : Fin N → X | T.outputFrom σ (List.ofFn w) = s}.ncard ≤ Fintype.card X ^ D := by
  obtain ⟨n, T', init, D, hinv⟩ := hT
  refine ⟨D, fun σ N hN s ↦ ?_⟩
  have hinj : Set.InjOn (fun (w : Fin N → X) (i : Fin D) ↦ w ⟨N - D + i, by omega⟩)
      {w | T.outputFrom σ (List.ofFn w) = s} := by
    intro w hw w' hw' h
    rw [Set.mem_ofPred_eq] at hw hw'
    obtain ⟨h1, h2⟩ := hinv σ (List.ofFn w)
    obtain ⟨h1', -⟩ := hinv σ (List.ofFn w')
    rw [hw] at h1 h2
    rw [hw'] at h1'
    rw [List.length_ofFn] at h2
    funext j
    by_cases hj : (j : ℕ) < N - D
    · have hj' : (j : ℕ) < (T'.outputFrom (init σ) s).length := by omega
      have h3 := (h1.getElem hj').symm.trans (h1'.getElem hj')
      simpa using h3
    · have h3 := congrFun h ⟨j - (N - D), by omega⟩
      simpa [Nat.add_sub_cancel' (not_lt.1 hj)] using h3
  refine (Set.ncard_le_ncard_of_injOn _ (fun _ _ ↦ Set.mem_univ _) hinj).trans ?_
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

omit [Fintype Q] [DecidableEq Q] in
/-- **The input of a non-singular transducer is recovered by the inverse transducer.** There is a
constant `K` such that, for every law of the initial state and of the first `N` input symbols, the
entropy of the input is at most the entropy of the output plus `K`. The output of the inverse
transducer is a function of the output of the first transducer and of one of finitely many states,
so its entropy is at most that of the output, up to a constant; and it gives the input, but for a
bounded number of symbols. -/
theorem IsNonsingular.exists_entropyMap_le [DecidableEq X] {T : Transducer X Y Q}
    (hT : T.IsNonsingular) :
    ∃ K : ℝ, ∀ {Ω : Type*} [Fintype Ω] (p : Ω → ℝ), (∀ ω, 0 ≤ p ω) ∧ ∑ ω, p ω = 1 →
      ∀ (σ : Ω → Q) {N : ℕ} (x : Ω → Fin N → X),
        entropyMap p x ≤ entropyMap p (fun ω ↦ T.outputFrom (σ ω) (List.ofFn (x ω))) + K := by
  obtain ⟨n, T', init, D, hinv⟩ := hT
  refine ⟨Real.log (Fintype.card (Fin n)) + Real.log (Fintype.card (Fin D → Option X)),
    fun {Ω} _ p hp σ {N} x ↦ ?_⟩
  -- the input, but for its last `D` symbols, and these symbols
  let u : Ω → List X := fun ω ↦ (List.ofFn (x ω)).take (N - D)
  let v : Ω → Fin D → Option X := fun ω i ↦ ((List.ofFn (x ω)).drop (N - D))[(i : ℕ)]?
  -- the output of the inverse transducer
  let z : Ω → List X := fun ω ↦ T'.outputFrom (init (σ ω)) (T.outputFrom (σ ω) (List.ofFn (x ω)))
  have h1 : entropyMap p x ≤ entropyMap p fun ω ↦ (u ω, v ω) := by
    let r : List X × (Fin D → Option X) → List X := fun c ↦
      c.1 ++ (List.ofFn c.2).reduceOption
    have hr : ∀ ω, r (u ω, v ω) = List.ofFn (x ω) := fun ω ↦ by
      have hlen : ((List.ofFn (x ω)).drop (N - D)).length ≤ D := by simp; omega
      have hv : (List.ofFn (v ω)).reduceOption = (List.ofFn (x ω)).drop (N - D) := by
        exact reduceOption_ofFn_getElem? _ hlen
      simp only [r, hv, u, List.take_append_drop]
    rw [← entropyMap_comp_injective p x (g := (List.ofFn : (Fin N → X) → List X))
      List.ofFn_injective]
    simp only [← hr]
    exact entropyMap.comp_le hp.1 (fun ω ↦ (u ω, v ω)) r
  have h2 := entropyMap.prodMk_le hp u v
  have h3 : entropyMap p v ≤ _ := entropyMap.le_log_card hp v
  have h4 : entropyMap p u ≤ entropyMap p z := by
    have : u = fun ω ↦ (z ω).take (N - D) := by
      funext ω
      obtain ⟨⟨t, ht⟩, hlen⟩ := hinv (σ ω) (List.ofFn (x ω))
      have hlen' : N - D ≤ (z ω).length := by
        simp only [List.length_ofFn] at hlen
        simp only [z]
        omega
      simp only [u]
      rw [← ht, List.take_append_of_le_length hlen']
    rw [this]
    exact entropyMap.comp_le hp.1 z _
  have h5 : entropyMap p z ≤
      entropyMap p fun ω ↦ (init (σ ω), T.outputFrom (σ ω) (List.ofFn (x ω))) :=
    entropyMap.comp_le hp.1 (fun ω ↦ (init (σ ω), T.outputFrom (σ ω) (List.ofFn (x ω))))
      fun c ↦ T'.outputFrom c.1 c.2
  have h6 := entropyMap.prodMk_le hp (fun ω ↦ init (σ ω))
    fun ω ↦ T.outputFrom (σ ω) (List.ofFn (x ω))
  have h7 : entropyMap p (fun ω ↦ init (σ ω)) ≤ _ := entropyMap.le_log_card hp _
  linarith

/-- The limit of the entropy of the output per input symbol is at most that of the input: the output
is a function of the input and of the initial states. -/
private theorem limit_le [DecidableEq X] (T : Transducer X Y Q) (src : UnifilarSource S X)
    {π : S → ℝ} {ν : S × Q → ℝ}
    (hp : ∀ N, (∀ z : (S × Q) × (Fin N → X), 0 ≤ ν z.1 * src.probFrom z.1.1 (List.ofFn z.2)) ∧
      ∑ z : (S × Q) × (Fin N → X), ν z.1 * src.probFrom z.1.1 (List.ofFn z.2) = 1)
    (hinput : ∀ N, entropyMap (fun z : (S × Q) × (Fin N → X) ↦
      ν z.1 * src.probFrom z.1.1 (List.ofFn z.2)) Prod.snd = N * src.blockEntropy π N)
    {H : ℝ} (hlim : Tendsto (fun N : ℕ ↦ T.outputEntropy src ν N / N) atTop (𝓝 H))
    (hG : Tendsto (src.blockEntropy π) atTop (𝓝 (src.entropy π))) : H ≤ src.entropy π := by
  set K := Real.log (Fintype.card (S × Q))
  have h0 : Tendsto (fun N : ℕ ↦ K / N + src.blockEntropy π N) atTop (𝓝 (src.entropy π)) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat K).add hG
  refine le_of_tendsto_of_tendsto hlim h0 ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN' : (0 : ℝ) < N := by positivity
  have h1 : T.outputEntropy src ν N ≤ entropyMap (fun z : (S × Q) × (Fin N → X) ↦
      ν z.1 * src.probFrom z.1.1 (List.ofFn z.2)) fun z ↦ (z.1, z.2) :=
    entropyMap.comp_le (hp N).1 (fun z ↦ (z.1, z.2)) fun z ↦ T.blocksFrom z.1.2 (List.ofFn z.2)
  have h2 := entropyMap.prodMk_le (hp N) Prod.fst Prod.snd
  have h3 := entropyMap.le_log_card (hp N) Prod.fst
  rw [hinput] at h2
  rw [div_le_iff₀ hN', add_mul, div_mul_cancel₀ _ hN'.ne']
  linarith

/-- **The entropy of the output of a transducer.** Let the unifilar source `src`, with stationary
law `π`, drive `T`, the pair of initial states having a stationary law `ν` of the joint chain with
first marginal `π`. The entropy of the output blocks per input symbol converges, to at most the
entropy of the source, and to the entropy of the source when `T` is non-singular. The output is a
function of the input and of the initial states, so its entropy exceeds that of the input by at most
a constant; and the inverse of a non-singular transducer recovers the input from the output, so the
entropies differ by at most a constant. -/
theorem exists_tendsto_outputEntropy (T : Transducer X Y Q) (src : UnifilarSource S X)
    {π : S → ℝ} (hπ : MarkovChain.IsStationary src.stateMatrix π) {ν : S × Q → ℝ}
    (hν : MarkovChain.IsStationary (jointMatrix src T) ν) (hνπ : ∀ s, ∑ σ, ν (s, σ) = π s) :
    ∃ H : ℝ, Tendsto (fun N : ℕ ↦ T.outputEntropy src ν N / N) atTop (𝓝 H) ∧
      H ≤ src.entropy π ∧ (T.IsNonsingular → H = src.entropy π) := by
  classical
  obtain ⟨H, hH⟩ := (T.outputSource src).exists_tendsto_blockEntropy (μ := ν)
    (by rwa [outputSource_stateMatrix])
  have hlim : Tendsto (fun N : ℕ ↦ T.outputEntropy src ν N / N) atTop (𝓝 H) := by
    refine hH.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (N : ℝ) ≠ 0 := by positivity
    rw [T.outputEntropy_eq_mul_blockEntropy src ν hN, mul_div_cancel_left₀ _ hN']
  have hG : Tendsto (src.blockEntropy π) atTop (𝓝 (src.entropy π)) := src.tendsto_blockEntropy hπ
  have hconst : ∀ K : ℝ, Tendsto (fun N : ℕ ↦ K / N) atTop (𝓝 0) :=
    fun K ↦ tendsto_const_div_atTop_nhds_zero_nat K
  -- the joint law of the initial states and of the first letters
  let p : ∀ N : ℕ, (S × Q) × (Fin N → X) → ℝ :=
    fun N z ↦ ν z.1 * src.probFrom z.1.1 (List.ofFn z.2)
  have hp : ∀ N, (∀ z, 0 ≤ p N z) ∧ ∑ z, p N z = 1 := fun N ↦ by
    refine ⟨fun z ↦ mul_nonneg (hν.1 _) (UnifilarSource.probFrom_nonneg src _ _), ?_⟩
    simp only [p, Fintype.sum_prod_type (f := fun z : (S × Q) × (Fin N → X) ↦
      ν z.1 * src.probFrom z.1.1 (List.ofFn z.2)), ← mul_sum,
      UnifilarSource.sum_probFrom, mul_one, hν.2.1]
  have hinput : ∀ N, entropyMap (p N) Prod.snd = N * src.blockEntropy π N := fun N ↦ by
    rw [← WordSum.entropy_wordProb src ⟨hπ.1, hπ.2.1⟩, entropyMap_eq_entropy]
    congr 1
    funext w
    rw [sum_filter, Fintype.sum_prod_type]
    simp only [sum_ite_eq', mem_univ, ite_eq_left, p, UnifilarSource.wordProb, ← hνπ, sum_mul]
    rw [Fintype.sum_prod_type]
  refine ⟨H, hlim, ?_, fun hT ↦ le_antisymm ?_ ?_⟩
  -- the output is a function of the input and of the initial states
  · exact T.limit_le src hp hinput hlim hG
  · exact T.limit_le src hp hinput hlim hG
  -- the input is recovered by the inverse transducer
  · obtain ⟨K, hK⟩ := hT.exists_entropyMap_le
    refine le_of_tendsto_of_tendsto hG (by simpa using hlim.add (hconst K)) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (0 : ℝ) < N := by positivity
    have h1 := hK (p N) (hp N) (fun z ↦ z.1.2) Prod.snd
    have h2 : entropyMap (p N) (fun z ↦ T.outputFrom z.1.2 (List.ofFn z.2)) ≤
        T.outputEntropy src ν N :=
      entropyMap.comp_le (hp N).1 (fun z ↦ T.blocksFrom z.1.2 (List.ofFn z.2)) List.flatten
    rw [hinput] at h1
    rw [← add_div, le_div_iff₀ hN']
    linarith

end Transducer

end InformationTheory
