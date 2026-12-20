module

public import InformationTheory.Entropy.Basic
public import InformationTheory.Sources.MostProbable
public import MarkovChains.Basic
public import MarkovChains.Period.Basic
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
* `UnifilarSource.IsLetterProcess`: a process on a probability space with the source's
  finite-dimensional laws.

## Main results

* `UnifilarSource.isErgodic_iff_isPrimitive`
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
  sorry

variable [DecidableEq S]

/-- The transition matrix of the states: `P s t = ∑_{next s a = t} pₛ(a)`. -/
noncomputable def stateMatrix (src : UnifilarSource S A) : Matrix S S ℝ :=
  fun s t ↦ ∑ a with src.next s a = t, src.prob s a

/-- The source is ergodic: the graph whose lines are the transitions of positive probability is
strongly connected, and the lengths of its circuits have greatest common divisor one. -/
def IsErgodic (src : UnifilarSource S A) : Prop :=
  src.stateMatrix.IsIrreducible ∧ src.stateMatrix.IsCircuitGcd 1

variable (src : UnifilarSource S A)

theorem stateMatrix_mem_rowStochastic : src.stateMatrix ∈ Matrix.rowStochastic ℝ S := by
  sorry

/-- The source is ergodic exactly when its state matrix is primitive. -/
theorem isErgodic_iff_isPrimitive [Nonempty S] :
    src.IsErgodic ↔ src.stateMatrix.IsPrimitive := by
  sorry

/-- **The asymptotic equipartition property.** For an irreducible source with stationary law `π`
and any `δ > 0`, the total probability of the sequences `w` of `N` letters that do not satisfy
`0 < p(w)` and `|log p(w)⁻¹ / N - H| < δ` tends to zero. -/
theorem tendsto_sum_wordProb_not_typical (hirr : src.stateMatrix.IsIrreducible) {π : S → ℝ}
    (hπ : MarkovChain.IsStationary src.stateMatrix π) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ ∑ w : Fin N → A with
        ¬ (0 < src.wordProb π w ∧ |Real.log (src.wordProb π w)⁻¹ / N - src.entropy π| < δ),
        src.wordProb π w) atTop (𝓝 0) := by
  sorry

/-- **The number of probable sequences.** For an irreducible source with stationary law `π` and
`0 < q < 1`, let `n_N(q)` be the number of sequences of `N` letters that must be taken, in order of
decreasing probability, to accumulate the probability `q`. Then `log n_N(q) / N` tends to `H`. -/
theorem tendsto_log_numToAccumulate (hirr : src.stateMatrix.IsIrreducible) {π : S → ℝ}
    (hπ : MarkovChain.IsStationary src.stateMatrix π) {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (e : (N : ℕ) → Fin (Fintype.card (Fin N → A)) ≃ (Fin N → A))
    (he : ∀ N, Antitone ((fun w : Fin N → A ↦ src.wordProb π w) ∘ e N)) :
    Tendsto (fun N : ℕ ↦
        Real.log (numToAccumulate (fun w : Fin N → A ↦ src.wordProb π w) (e N) q) / N)
      atTop (𝓝 (src.entropy π)) := by
  sorry

/-- For a stationary law `π`, `G_N` is a non-increasing function of `N ≥ 1`. -/
theorem antitone_blockEntropy {π : S → ℝ} (hπ : MarkovChain.IsStationary src.stateMatrix π)
    {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) : src.blockEntropy π M ≤ src.blockEntropy π N := by
  sorry

/-- For a stationary law `π`, `G_N ≥ H` for every `N ≥ 1`. -/
theorem entropy_le_blockEntropy {π : S → ℝ} (hπ : MarkovChain.IsStationary src.stateMatrix π)
    {N : ℕ} (hN : 1 ≤ N) : src.entropy π ≤ src.blockEntropy π N := by
  sorry

/-- For a stationary law `π`, `G_N` tends to `H`. -/
theorem tendsto_blockEntropy {π : S → ℝ} (hπ : MarkovChain.IsStationary src.stateMatrix π) :
    Tendsto (src.blockEntropy π) atTop (𝓝 (src.entropy π)) := by
  sorry

/-- `F_N = N G_N - (N - 1) G_{N-1}` for `N ≥ 1`. -/
theorem condLetterEntropy_eq {π : S → ℝ} (hπ : (∀ s, 0 ≤ π s) ∧ ∑ s, π s = 1) {N : ℕ}
    (hN : 1 ≤ N) :
    src.condLetterEntropy π N =
      N * src.blockEntropy π N - (N - 1 : ℕ) * src.blockEntropy π (N - 1) := by
  sorry

/-- `G_N = (1/N) ∑_{n=1}^{N} F_n` for `N ≥ 1`. -/
theorem blockEntropy_eq_sum {π : S → ℝ} (hπ : (∀ s, 0 ≤ π s) ∧ ∑ s, π s = 1) {N : ℕ}
    (hN : 1 ≤ N) :
    src.blockEntropy π N = (∑ n ∈ Icc 1 N, src.condLetterEntropy π n) / N := by
  sorry

/-- For a stationary law `π`, `F_N` is a non-increasing function of `N ≥ 1`. -/
theorem antitone_condLetterEntropy {π : S → ℝ} (hπ : MarkovChain.IsStationary src.stateMatrix π)
    {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    src.condLetterEntropy π M ≤ src.condLetterEntropy π N := by
  sorry

/-- For a stationary law `π`, `F_N ≤ G_N` for `N ≥ 1`. -/
theorem condLetterEntropy_le_blockEntropy {π : S → ℝ}
    (hπ : MarkovChain.IsStationary src.stateMatrix π) {N : ℕ} (hN : 1 ≤ N) :
    src.condLetterEntropy π N ≤ src.blockEntropy π N := by
  sorry

/-- For a stationary law `π`, `F_N` tends to `H`. -/
theorem tendsto_condLetterEntropy {π : S → ℝ}
    (hπ : MarkovChain.IsStationary src.stateMatrix π) :
    Tendsto (src.condLetterEntropy π) atTop (𝓝 (src.entropy π)) := by
  sorry

/-- The pair `(Z₀, X)` on the probability space `(Ω, ℙ)` is the source with the law `μ` of its
initial state: `Z₀` is the initial state, `X k` the `k`-th letter, and the probability that the
initial state is `s` and the first letters are `w` is `μ s * probFrom s w`. -/
def IsLetterProcess {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace A]
    (ℙ : Measure Ω) (μ : S → ℝ) (Z₀ : Ω → S) (X : ℕ → Ω → A) : Prop :=
  Measurable Z₀ ∧ (∀ k, Measurable (X k)) ∧
    ∀ (N : ℕ) (s : S) (w : Fin N → A),
      ℙ {ω | Z₀ ω = s ∧ ∀ k : Fin N, X k ω = w k} =
        ENNReal.ofReal (μ s * src.probFrom s (List.ofFn w))

/-- **Ergodic theorem for the words of a source.** For an irreducible source with stationary law
`π`, started with any law, almost surely the frequency of the word `w` among the first `N` positions
of the sequence tends to its stationary probability `p(w)`. -/
theorem ae_tendsto_wordFrequency [DecidableEq A] {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    (hirr : src.stateMatrix.IsIrreducible) {π : S → ℝ}
    (hπ : MarkovChain.IsStationary src.stateMatrix π) {μ : S → ℝ} {Z₀ : Ω → S}
    {X : ℕ → Ω → A} (hX : src.IsLetterProcess ℙ μ Z₀ X) {m : ℕ} (w : Fin m → A) :
    ∀ᵐ ω ∂ℙ, Tendsto
      (fun N : ℕ ↦ (#{k : Fin N | ∀ i : Fin m, X (k + i) ω = w i} : ℝ) / N) atTop
      (𝓝 (src.wordProb π w)) := by
  sorry

end UnifilarSource

end InformationTheory
