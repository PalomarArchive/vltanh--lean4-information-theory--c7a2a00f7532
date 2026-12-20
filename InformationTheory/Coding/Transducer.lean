module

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

/-- The transducers in tandem produce the output of `T₂` on the output of `T₁`. -/
theorem outputFrom_comp (T₂ : Transducer Y Z Q₂) (T₁ : Transducer X Y Q) (σ₁ : Q) (σ₂ : Q₂)
    (w : List X) :
    (T₂.comp T₁).outputFrom (σ₁, σ₂) w = T₂.outputFrom σ₂ (T₁.outputFrom σ₁ w) := by
  sorry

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

theorem outputSource_stateMatrix (T : Transducer X Y Q) (src : UnifilarSource S X) :
    (T.outputSource src).stateMatrix = jointMatrix src T := by
  sorry

/-- The law of the letters of `outputSource` is the law of the blocks produced by `T`. -/
theorem outputSource_letterLaw (T : Transducer X Y Q) (src : UnifilarSource S X) (ν : S × Q → ℝ)
    {N : ℕ} (y : Fin N → List Y) : (T.outputSource src).letterLaw ν y = T.outputLaw src ν y := by
  sorry

/-- The entropy of the blocks produced on the first `N` input symbols is `N G_N` for
`outputSource`. -/
theorem outputEntropy_eq_mul_blockEntropy (T : Transducer X Y Q) (src : UnifilarSource S X)
    (ν : S × Q → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    T.outputEntropy src ν N = N * (T.outputSource src).blockEntropy ν N := by
  sorry

/-- **The output of a transducer driven by a source is a finite-state source**, with the pairs of
states as states and the blocks of output symbols as letters. -/
theorem exists_finiteStateSource_letterLaw_eq_outputLaw (T : Transducer X Y Q)
    (src : UnifilarSource S X) (ν : S × Q → ℝ) :
    ∃ F : FiniteStateSource (S × Q) (S × Q × X) (List Y),
      F.stateMatrix = jointMatrix src T ∧
        ∀ (N : ℕ) (y : Fin N → List Y), F.letterLaw ν y = T.outputLaw src ν y := by
  sorry

/-- **The entropy of the output of a transducer.** Let the unifilar source `src`, with stationary
law `π`, drive `T`, the pair of initial states having a stationary law `ν` of the joint chain with
first marginal `π`. The entropy of the output blocks per input symbol converges, to at most the
entropy of the source, and to the entropy of the source when `T` is non-singular. -/
theorem exists_tendsto_outputEntropy (T : Transducer X Y Q) (src : UnifilarSource S X)
    {π : S → ℝ} (hπ : MarkovChain.IsStationary src.stateMatrix π) {ν : S × Q → ℝ}
    (hν : MarkovChain.IsStationary (jointMatrix src T) ν) (hνπ : ∀ s, ∑ σ, ν (s, σ) = π s) :
    ∃ H : ℝ, Tendsto (fun N : ℕ ↦ T.outputEntropy src ν N / N) atTop (𝓝 H) ∧
      H ≤ src.entropy π ∧ (T.IsNonsingular → H = src.entropy π) := by
  sorry

end Transducer

end InformationTheory
