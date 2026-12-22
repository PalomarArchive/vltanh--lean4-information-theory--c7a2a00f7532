module

public import InformationTheory.Channels.Basic
public import InformationTheory.Channels.HiddenMarkov
public import InformationTheory.Channels.Indecomposable
public import InformationTheory.Channels.IndecomposableBlocks
public import InformationTheory.Channels.LargeNumbers
public import InformationTheory.Entropy.Properties
public import InformationTheory.Sources.FiniteState
public import InformationTheory.Sources.Unifilar

/-! # A source feeding a noisy channel

A unifilar source with states `S` and letters `X` feeds a finite-state channel with states `Q`,
inputs `X` and outputs `Y`: each letter of the source is sent as one symbol of the channel, one
symbol per unit of time. There are two statistical processes at work, the source and the noise.
The pair (state of the source, state of the channel) is a Markov chain, with transition matrix
`jointMatrix`; started with the law `ν` of the pair, the first `N` inputs `x` and outputs `y` have
the joint law `jointLaw ν N`. The source and the channel do not influence each other's choices
beyond this: the probability of `(x, y)` from the pair of states `(s, α)` is the probability that
the source produces `x` from `s` times the probability that the channel receives `x` as `y` from
`α`.

From the joint law of the blocks come the entropies of the input `H(x)`, of the output `H(y)`, of
the pair `H(x, y)`, the conditional entropy of the output when the input is known `H_x(y)`, the
equivocation `H_y(x)` (the conditional entropy of the input when the output is known), and the
rate of transmission `R = H(x) - H_y(x)`. Their values per symbol are the limits of the block
values divided by `N`; they exist for every law `ν` of the pair, and do not depend on `ν` when the
pair has a unique stationary law.

The capacity of the channel, its initial state having the law `ρ`, is the least upper bound of the
rates of transmission of all finite-state sources, with any law of their initial state (Shannon
1948; `FiniteStateChannel.IsCapacityFromAll`). `FiniteStateChannel.IsCapacityFrom` takes only the
unifilar sources, each started with a stationary law of its states independent of the state of the
channel; for an indecomposable channel the two are equal
(`FiniteStateChannel.IsIndecomposable.isCapacityFromAll_iff`). The states of a source are taken in
`Fin n`, which loses no source. When the channel is indecomposable, the pair has a unique stationary
law for every irreducible source, and the capacity does not depend on `ρ`.

## Main definitions

* `FiniteStateChannel.jointMatrix ch src`, `FiniteStateChannel.jointLaw ch src ν N`
* `FiniteStateChannel.jointMatrixFS`, `FiniteStateChannel.jointLawFS`: the same for a finite-state
  source with letters on its lines.
* `FiniteStateChannel.indepLaw π ρ`: the law of a pair of independent states.
* `FiniteStateChannel.inputEntropyRate`, `outputEntropyRate`, `jointEntropyRate`,
  `condOutputEntropyRate` (`H_x(y)`), `equivocationRate` (`H_y(x)`), `transmissionRate` (`R`): the
  values per symbol.
* `FiniteStateChannel.IsCapacityFrom ch ρ C`, over the stationary unifilar sources;
  `FiniteStateChannel.IsCapacityFromAll ch ρ C`, over all finite-state sources.
* `FiniteStateChannel.HasNearCapacitySources ch ρ C`: `C` is approached by sources whose joint
  process with the channel is ergodic.

## Main results

* `FiniteStateChannel.marginalFst_jointLaw`: the inputs have the law of the source.
* `FiniteStateChannel.tendsto_of_isProb`: the block values divided by `N` converge from every
  initial law of the pair.
* `FiniteStateChannel.tendsto_of_existsUnique_isStationary`: when the pair has a unique stationary
  law, the limits do not depend on the initial law.
* `FiniteStateChannel.inputEntropyRate_eq`: `H(x)` is the entropy of the source.
* `FiniteStateChannel.rates_eq`: `H(x, y) = H(x) + H_x(y) = H(y) + H_y(x)` and
  `R = H(x) - H_y(x) = H(y) - H_x(y) = H(x) + H(y) - H(x, y)` per symbol.
* `FiniteStateChannel.exists_isCapacityFrom`, `FiniteStateChannel.exists_isCapacityFromAll`
* `FiniteStateChannel.IsIndecomposable.existsUnique_isStationary`,
  `FiniteStateChannel.IsIndecomposable.isCapacityFrom_iff`,
  `FiniteStateChannel.IsIndecomposable.isCapacityFromAll_iff`,
  `FiniteStateChannel.IsIndecomposable.hasNearCapacitySources`: for an indecomposable channel, the
  pair of states has one stationary law for every irreducible source, the capacity depends neither
  on the initial law of the state nor on the class of sources, and it is approached by ergodic
  sources.
-/

@[expose] public section

open Filter Topology Finset

namespace InformationTheory

namespace FiniteStateChannel

variable {S Q X Y : Type*} [Fintype S] [Fintype Q] [Fintype X] [Fintype Y]

/-- The law of a pair of independent states with laws `π` and `ρ`. -/
def indepLaw (π : S → ℝ) (ρ : Q → ℝ) : S × Q → ℝ :=
  fun z ↦ π z.1 * ρ z.2

/-- The mutual information of a block of `N` inputs and outputs, divided by `N`, is at most
`log |X|`. -/
theorem mutualInfo_div_le_log_card {N : ℕ} {p : (Fin N → X) × (Fin N → Y) → ℝ}
    (hp : (∀ xy, 0 ≤ p xy) ∧ ∑ xy, p xy = 1) :
    mutualInfo p / N ≤ Real.log (Fintype.card X) := by
  have hX : 0 ≤ Real.log (Fintype.card X) := Real.log_natCast_nonneg _
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa using hX
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_le_iff₀ hN']
  have h1 := mutualInfo_le_entropy_marginalFst hp.1
  have h2 := entropy_le_mul_log_card (marginalFst_isProb hp)
  linarith

/-- The joint law of the first `N` inputs and outputs when the source `src` feeds the channel `ch`,
the pair (state of the source, state of the channel) having the initial law `ν`. -/
noncomputable def jointLaw (ch : FiniteStateChannel Q X Y) (src : UnifilarSource S X)
    (ν : S × Q → ℝ) (N : ℕ) : (Fin N → X) × (Fin N → Y) → ℝ :=
  fun xy ↦ ∑ z, ν z * src.probFrom z.1 (List.ofFn xy.1) * ch.blockProb z.2 xy.1 xy.2

/-- `H(x)` per symbol: the limit of the entropy of the first `N` inputs divided by `N`. -/
noncomputable def inputEntropyRate (ch : FiniteStateChannel Q X Y) (src : UnifilarSource S X)
    (ν : S × Q → ℝ) : ℝ :=
  limUnder atTop fun N : ℕ ↦ entropy (marginalFst (ch.jointLaw src ν N)) / N

/-- `H(y)` per symbol: the limit of the entropy of the first `N` outputs divided by `N`. -/
noncomputable def outputEntropyRate (ch : FiniteStateChannel Q X Y) (src : UnifilarSource S X)
    (ν : S × Q → ℝ) : ℝ :=
  limUnder atTop fun N : ℕ ↦ entropy (marginalSnd (ch.jointLaw src ν N)) / N

/-- `H(x, y)` per symbol. -/
noncomputable def jointEntropyRate (ch : FiniteStateChannel Q X Y) (src : UnifilarSource S X)
    (ν : S × Q → ℝ) : ℝ :=
  limUnder atTop fun N : ℕ ↦ entropy (ch.jointLaw src ν N) / N

/-- `H_x(y)` per symbol: the conditional entropy of the output when the input is known. -/
noncomputable def condOutputEntropyRate (ch : FiniteStateChannel Q X Y)
    (src : UnifilarSource S X) (ν : S × Q → ℝ) : ℝ :=
  limUnder atTop fun N : ℕ ↦ condEntropy (ch.jointLaw src ν N) / N

/-- The equivocation `H_y(x)` per symbol: the conditional entropy of the input when the output is
known. -/
noncomputable def equivocationRate (ch : FiniteStateChannel Q X Y) (src : UnifilarSource S X)
    (ν : S × Q → ℝ) : ℝ :=
  limUnder atTop fun N : ℕ ↦ condEntropy (swapDist (ch.jointLaw src ν N)) / N

/-- The rate of transmission `R = H(x) - H_y(x)` per symbol: the limit of the mutual information
of the first `N` inputs and outputs divided by `N`. -/
noncomputable def transmissionRate (ch : FiniteStateChannel Q X Y) (src : UnifilarSource S X)
    (ν : S × Q → ℝ) : ℝ :=
  limUnder atTop fun N : ℕ ↦ mutualInfo (ch.jointLaw src ν N) / N

/-- The channel has the capacity `C` from the initial law `ρ` of its state: `C` is the least upper
bound of the rates of transmission `lim (1/N) (H(x^N) - H_{y^N}(x^N))` of the unifilar sources,
each started with a stationary law `π` of its states independent of the state of the channel. -/
def IsCapacityFrom (ch : FiniteStateChannel Q X Y) (ρ : Q → ℝ) (C : ℝ) : Prop :=
  IsLUB {R | ∃ (n : ℕ) (src : UnifilarSource (Fin n) X) (π : Fin n → ℝ),
      MarkovChain.IsStationary src.stateMatrix π ∧
        Tendsto (fun N : ℕ ↦ mutualInfo (ch.jointLaw src (indepLaw π ρ) N) / N) atTop (𝓝 R)} C

variable (ch : FiniteStateChannel Q X Y) (src : UnifilarSource S X)

/-- The joint law of the blocks is a probability law when `ν` is one. -/
theorem jointLaw_nonneg_sum {ν : S × Q → ℝ} (hν : (∀ z, 0 ≤ ν z) ∧ ∑ z, ν z = 1) (N : ℕ) :
    (∀ xy, 0 ≤ ch.jointLaw src ν N xy) ∧ ∑ xy, ch.jointLaw src ν N xy = 1 := by
  refine ⟨fun xy ↦ sum_nonneg fun z _ ↦ mul_nonneg (mul_nonneg (hν.1 z)
    (src.probFrom_nonneg _ _)) (ch.blockProb_nonneg _ _ _), ?_⟩
  calc ∑ xy, ch.jointLaw src ν N xy
      = ∑ z, ν z * ∑ x : Fin N → X, src.probFrom z.1 (List.ofFn x) *
          ∑ y, ch.blockProb z.2 x y := by
        simp only [jointLaw]
        rw [sum_comm]
        refine sum_congr rfl fun z _ ↦ ?_
        rw [Fintype.sum_prod_type, mul_sum]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun y _ ↦ ?_
        ring
    _ = ∑ z, ν z := by simp [ch.sum_blockProb, src.sum_probFrom]
    _ = 1 := hν.2

/-- The inputs have the law of the words of the source, with the law of its initial state. -/
theorem marginalFst_jointLaw {ν : S × Q → ℝ} (N : ℕ) (x : Fin N → X) :
    marginalFst (ch.jointLaw src ν N) x = src.wordProb (fun s ↦ ∑ α, ν (s, α)) x := by
  simp only [marginalFst, jointLaw, UnifilarSource.wordProb]
  rw [sum_comm]
  simp_rw [← mul_sum, ch.sum_blockProb, mul_one, Fintype.sum_prod_type, sum_mul]

variable [DecidableEq S] [DecidableEq Q]

/-- The transition matrix of the pair (state of the source, state of the channel): from `(s, α)`
to `(s', β)` with probability `∑ pₛ(i) ∑ⱼ p_{α,i}(β, j)` over the letters `i` that lead the source
from `s` to `s'`. -/
noncomputable def jointMatrix (ch : FiniteStateChannel Q X Y) (src : UnifilarSource S X) :
    Matrix (S × Q) (S × Q) ℝ :=
  fun z z' ↦ ∑ i with src.next z.1 i = z'.1, src.prob z.1 i * ∑ j, ch.prob z.2 i z'.2 j

/-- The source and the channel as one hidden Markov kernel: from the pair of states `(s, α)` the
pair of symbols `(x, y)` is emitted and the pair moves to `(s', β)` with probability
`pₛ(x) p_{α,x}(β, y)` when `s'` is the state of the source after `x`. -/
noncomputable def jointKernel (ch : FiniteStateChannel Q X Y) (src : UnifilarSource S X) :
    HMMKernel (S × Q) (X × Y) where
  prob z xy z' := if src.next z.1 xy.1 = z'.1 then src.prob z.1 xy.1 * ch.prob z.2 xy.1 z'.2 xy.2
    else 0
  prob_nonneg z xy z' := by
    split_ifs
    · exact mul_nonneg (src.prob_nonneg _ _) (ch.prob_nonneg _ _ _ _)
    · exact le_rfl
  sum_prob z := by
    simp only [Fintype.sum_prod_type]
    calc ∑ x, ∑ y, ∑ s', ∑ β,
          (if src.next z.1 x = s' then src.prob z.1 x * ch.prob z.2 x β y else 0)
        = ∑ x, src.prob z.1 x * ∑ β, ∑ y, ch.prob z.2 x β y := by
          refine sum_congr rfl fun x _ ↦ ?_
          have h : ∀ y, ∑ s', ∑ β, (if src.next z.1 x = s' then
              src.prob z.1 x * ch.prob z.2 x β y else 0) =
                ∑ β, src.prob z.1 x * ch.prob z.2 x β y := fun y ↦ by
              rw [Finset.sum_comm]
              exact sum_congr rfl fun β _ ↦ by rw [sum_ite_eq]; simp
          rw [sum_congr rfl fun y _ ↦ h y, Finset.sum_comm, mul_sum]
          exact sum_congr rfl fun β _ ↦ by rw [mul_sum]
      _ = 1 := by simp [ch.sum_prob, src.sum_prob]

omit [DecidableEq Q] in
theorem jointKernel_stateMatrix : (ch.jointKernel src).stateMatrix = ch.jointMatrix src := by
  funext z z'
  simp only [HMMKernel.stateMatrix, jointKernel, jointMatrix, Fintype.sum_prod_type, sum_filter]
  refine sum_congr rfl fun x _ ↦ ?_
  split_ifs
  · rw [mul_sum]
  · simp

omit [DecidableEq Q] in
theorem jointKernel_emitFrom (z : S × Q) {N : ℕ} (x : Fin N → X) (y : Fin N → Y) :
    (ch.jointKernel src).emitFrom z (List.ofFn fun k ↦ (x k, y k)) =
      src.probFrom z.1 (List.ofFn x) * ch.blockProb z.2 x y := by
  induction N generalizing z with
  | zero => simp [HMMKernel.emitFrom, UnifilarSource.probFrom, blockProb, outputProbFrom]
  | succ N ih =>
    have hx : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
    have hy : y = Fin.cons (y 0) (Fin.tail y) := (Fin.cons_self_tail y).symm
    rw [hx, hy, blockProb_cons, UnifilarSource.probFrom_cons]
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, HMMKernel.emitFrom]
    rw [mul_sum]
    simp only [Fintype.sum_prod_type]
    rw [sum_eq_single (src.next z.1 (x 0)) (fun s' _ hs' ↦ by
      simp [jointKernel, Ne.symm hs']) (by simp)]
    refine sum_congr rfl fun β _ ↦ ?_
    rw [ih (src.next z.1 (x 0), β) (Fin.tail x) (Fin.tail y)]
    have hp : (ch.jointKernel src).prob z (x 0, y 0) (src.next z.1 (x 0), β) =
        src.prob z.1 (x 0) * ch.prob z.2 (x 0) β (y 0) := by simp [jointKernel]
    rw [hp]
    ring
omit [DecidableEq Q] in
/-- The joint law of the blocks is the law of the pairs emitted by `jointKernel`. -/
theorem jointLaw_eq_law (ν : S × Q → ℝ) (N : ℕ) (xy : (Fin N → X) × (Fin N → Y)) :
    ch.jointLaw src ν N xy = (ch.jointKernel src).law ν N (fun k ↦ (xy.1 k, xy.2 k)) := by
  simp only [jointLaw, HMMKernel.law, jointKernel_emitFrom, mul_assoc]

omit [DecidableEq Q] in
theorem entropy_jointLaw (ν : S × Q → ℝ) (N : ℕ) :
    entropy (ch.jointLaw src ν N) = entropy ((ch.jointKernel src).law ν N) := by
  rw [← entropy_comp_equiv (Equiv.arrowProdEquivProdArrow (Fin N) (fun _ ↦ X) (fun _ ↦ Y))
    (ch.jointLaw src ν N)]
  congr 1
  funext w
  rw [jointLaw_eq_law]
  rfl

omit [DecidableEq Q] in
theorem marginalFst_jointLaw_eq [DecidableEq X] (ν : S × Q → ℝ) (N : ℕ) :
    marginalFst (ch.jointLaw src ν N) = ((ch.jointKernel src).map Prod.fst).law ν N := by
  classical
  funext x
  rw [HMMKernel.law_map, sum_filter]
  rw [← (Equiv.arrowProdEquivProdArrow (Fin N) (fun _ ↦ X) (fun _ ↦ Y)).symm.sum_comp]
  simp only [marginalFst, jointLaw_eq_law, Fintype.sum_prod_type]
  rw [sum_eq_single x (fun x' _ hx' ↦ ?_) (by simp)]
  · refine sum_congr rfl fun y _ ↦ ?_
    rw [ite_eq_left]
    · rfl
    · funext k; rfl
  · refine sum_eq_zero fun y _ ↦ ite_eq_right fun h ↦ hx' ?_
    funext k
    exact congrFun h k

omit [DecidableEq Q] in
theorem marginalSnd_jointLaw_eq [DecidableEq Y] (ν : S × Q → ℝ) (N : ℕ) :
    marginalSnd (ch.jointLaw src ν N) = ((ch.jointKernel src).map Prod.snd).law ν N := by
  classical
  funext y
  rw [HMMKernel.law_map, sum_filter]
  rw [← (Equiv.arrowProdEquivProdArrow (Fin N) (fun _ ↦ X) (fun _ ↦ Y)).symm.sum_comp]
  simp only [marginalSnd, jointLaw_eq_law, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  rw [sum_eq_single y (fun y' _ hy' ↦ ?_) (by simp)]
  · refine sum_congr rfl fun x _ ↦ ?_
    rw [ite_eq_left]
    · rfl
    · funext k; rfl
  · refine sum_eq_zero fun x _ ↦ ite_eq_right fun h ↦ hy' ?_
    funext k
    exact congrFun h k

omit [DecidableEq S] [DecidableEq Q] in
/-- **The values per symbol exist from every initial law.** For every law `ν` of the pair
(state of the source, state of the channel), the entropies of the blocks divided by `N` converge to
the values per symbol: `H(x)`, `H(y)`, `H(x, y)`, `H_x(y)`, `H_y(x)` and `R`. The process of the
symbols is asymptotically mean stationary: its limits are those of the stationary law reached by
averaging the laws of the pair over time. -/
theorem tendsto_of_isProb {ν : S × Q → ℝ} (hν : (∀ z, 0 ≤ ν z) ∧ ∑ z, ν z = 1) :
    Tendsto (fun N : ℕ ↦ entropy (marginalFst (ch.jointLaw src ν N)) / N) atTop
        (𝓝 (ch.inputEntropyRate src ν)) ∧
      Tendsto (fun N : ℕ ↦ entropy (marginalSnd (ch.jointLaw src ν N)) / N) atTop
        (𝓝 (ch.outputEntropyRate src ν)) ∧
      Tendsto (fun N : ℕ ↦ entropy (ch.jointLaw src ν N) / N) atTop
        (𝓝 (ch.jointEntropyRate src ν)) ∧
      Tendsto (fun N : ℕ ↦ condEntropy (ch.jointLaw src ν N) / N) atTop
        (𝓝 (ch.condOutputEntropyRate src ν)) ∧
      Tendsto (fun N : ℕ ↦ condEntropy (swapDist (ch.jointLaw src ν N)) / N) atTop
        (𝓝 (ch.equivocationRate src ν)) ∧
      Tendsto (fun N : ℕ ↦ mutualInfo (ch.jointLaw src ν N) / N) atTop
        (𝓝 (ch.transmissionRate src ν)) := by
  classical
  set K := ch.jointKernel src
  have hJ := ch.jointLaw_nonneg_sum src hν
  obtain ⟨-, -, a, -, ha⟩ := (K.map Prod.fst).exists_tendsto_entropy_law hν
  obtain ⟨-, -, b, -, hb⟩ := (K.map Prod.snd).exists_tendsto_entropy_law hν
  obtain ⟨-, -, c, -, hc⟩ := K.exists_tendsto_entropy_law hν
  have t1 : Tendsto (fun N : ℕ ↦ entropy (marginalFst (ch.jointLaw src ν N)) / N) atTop (𝓝 a) := by
    simpa only [marginalFst_jointLaw_eq] using ha
  have t2 : Tendsto (fun N : ℕ ↦ entropy (marginalSnd (ch.jointLaw src ν N)) / N) atTop (𝓝 b) := by
    simpa only [marginalSnd_jointLaw_eq] using hb
  have t3 : Tendsto (fun N : ℕ ↦ entropy (ch.jointLaw src ν N) / N) atTop (𝓝 c) := by
    simpa only [entropy_jointLaw] using hc
  have e4 : ∀ N : ℕ, condEntropy (ch.jointLaw src ν N) / N =
      entropy (ch.jointLaw src ν N) / N - entropy (marginalFst (ch.jointLaw src ν N)) / N :=
    fun N ↦ by rw [condEntropy_eq_entropy_sub (ch.jointLaw_nonneg_sum src hν N).1, sub_div]
  have e5 : ∀ N : ℕ, condEntropy (swapDist (ch.jointLaw src ν N)) / N =
      entropy (ch.jointLaw src ν N) / N - entropy (marginalSnd (ch.jointLaw src ν N)) / N :=
    fun N ↦ by
      rw [condEntropy_eq_entropy_sub (p := swapDist (ch.jointLaw src ν N))
        fun ba ↦ (ch.jointLaw_nonneg_sum src hν N).1 ba.swap,
        entropy_swapDist, marginalFst_swapDist, sub_div]
  have e6 : ∀ N : ℕ, mutualInfo (ch.jointLaw src ν N) / N =
      entropy (marginalFst (ch.jointLaw src ν N)) / N -
        condEntropy (swapDist (ch.jointLaw src ν N)) / N := fun N ↦ by rw [mutualInfo, sub_div]
  have t4 : Tendsto (fun N : ℕ ↦ condEntropy (ch.jointLaw src ν N) / N) atTop (𝓝 (c - a)) := by
    simpa only [e4] using t3.sub t1
  have t5 : Tendsto (fun N : ℕ ↦ condEntropy (swapDist (ch.jointLaw src ν N)) / N) atTop
      (𝓝 (c - b)) := by
    simpa only [e5] using t3.sub t2
  have t6 : Tendsto (fun N : ℕ ↦ mutualInfo (ch.jointLaw src ν N) / N) atTop
      (𝓝 (a - (c - b))) := by
    simpa only [e6] using t1.sub t5
  exact ⟨tendsto_nhds_limUnder ⟨_, t1⟩, tendsto_nhds_limUnder ⟨_, t2⟩,
    tendsto_nhds_limUnder ⟨_, t3⟩, tendsto_nhds_limUnder ⟨_, t4⟩,
    tendsto_nhds_limUnder ⟨_, t5⟩, tendsto_nhds_limUnder ⟨_, t6⟩⟩

omit [DecidableEq Q] in
/-- When the source has the stationary law `π` and the state of the source has the law `π` under
`ν`, `H(x)` per symbol is the entropy of the source. -/
theorem inputEntropyRate_eq {π : S → ℝ} (hπ : MarkovChain.IsStationary src.stateMatrix π)
    {ν : S × Q → ℝ} (hνπ : ∀ s, ∑ α, ν (s, α) = π s) :
    ch.inputEntropyRate src ν = src.entropy π := by
  have h : (fun N : ℕ ↦ entropy (marginalFst (ch.jointLaw src ν N)) / N) = src.blockEntropy π := by
    funext N
    have hm : marginalFst (ch.jointLaw src ν N) = fun x ↦ src.wordProb π x := by
      funext x
      rw [marginalFst_jointLaw]
      simp only [hνπ]
    rw [hm]
    rfl
  rw [inputEntropyRate, h]
  exact (src.tendsto_blockEntropy hπ).limUnder_eq

omit [DecidableEq S] [DecidableEq Q] in
/-- For every law `ν` of the pair, the values per symbol satisfy
`H(x, y) = H(x) + H_x(y) = H(y) + H_y(x)` and `R = H(x) - H_y(x) = H(y) - H_x(y)
= H(x) + H(y) - H(x, y)`. -/
theorem rates_eq {ν : S × Q → ℝ} (hν : (∀ z, 0 ≤ ν z) ∧ ∑ z, ν z = 1) :
    ch.jointEntropyRate src ν = ch.inputEntropyRate src ν + ch.condOutputEntropyRate src ν ∧
      ch.jointEntropyRate src ν = ch.outputEntropyRate src ν + ch.equivocationRate src ν ∧
      ch.transmissionRate src ν = ch.inputEntropyRate src ν - ch.equivocationRate src ν ∧
      ch.transmissionRate src ν = ch.outputEntropyRate src ν - ch.condOutputEntropyRate src ν ∧
      ch.transmissionRate src ν =
        ch.inputEntropyRate src ν + ch.outputEntropyRate src ν - ch.jointEntropyRate src ν := by
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := ch.tendsto_of_isProb src hν
  have hJ := ch.jointLaw_nonneg_sum src hν
  have e4 : ∀ N : ℕ, entropy (ch.jointLaw src ν N) / N =
      entropy (marginalFst (ch.jointLaw src ν N)) / N + condEntropy (ch.jointLaw src ν N) / N :=
    fun N ↦ by rw [condEntropy_eq_entropy_sub (hJ N).1]; ring
  have e5 : ∀ N : ℕ, entropy (ch.jointLaw src ν N) / N =
      entropy (marginalSnd (ch.jointLaw src ν N)) / N +
        condEntropy (swapDist (ch.jointLaw src ν N)) / N := fun N ↦ by
    rw [condEntropy_eq_entropy_sub (p := swapDist (ch.jointLaw src ν N))
      fun ba ↦ (hJ N).1 ba.swap, entropy_swapDist, marginalFst_swapDist]
    ring
  have e6 : ∀ N : ℕ, mutualInfo (ch.jointLaw src ν N) / N =
      entropy (marginalFst (ch.jointLaw src ν N)) / N -
        condEntropy (swapDist (ch.jointLaw src ν N)) / N := fun N ↦ by rw [mutualInfo, sub_div]
  have r1 := tendsto_nhds_unique t3 (by simpa only [← e4] using t1.add t4)
  have r2 := tendsto_nhds_unique t3 (by simpa only [← e5] using t2.add t5)
  have r3 := tendsto_nhds_unique t6 (by simpa only [← e6] using t1.sub t5)
  refine ⟨r1, r2, r3, ?_, ?_⟩ <;> linarith

omit [DecidableEq S] [DecidableEq Q] in
/-- The capacity exists, from every initial law of the state of the channel. -/
theorem exists_isCapacityFrom [Nonempty X] {ρ : Q → ℝ} (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) :
    ∃ C, ch.IsCapacityFrom ρ C := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let src : UnifilarSource (Fin 1) X :=
    { prob := fun _ a ↦ if a = x₀ then 1 else 0
      prob_nonneg := fun _ a ↦ by split_ifs <;> norm_num
      sum_prob := fun _ ↦ by simp
      next := fun _ _ ↦ 0 }
  let π : Fin 1 → ℝ := fun _ ↦ 1
  have hπ : MarkovChain.IsStationary src.stateMatrix π := by
    refine ⟨fun _ ↦ zero_le_one, by simp [π], ?_⟩
    funext t
    have ht : t = 0 := Subsingleton.elim _ _
    subst ht
    simp [π, Matrix.vecMul, dotProduct, UnifilarSource.stateMatrix, src]
  have hν : (∀ z, 0 ≤ indepLaw π ρ z) ∧ ∑ z, indepLaw π ρ z = 1 := by
    refine ⟨fun z ↦ mul_nonneg zero_le_one (hρ.1 _), ?_⟩
    simp [indepLaw, π, Fintype.sum_prod_type, hρ.2]
  refine ⟨sSup _, isLUB_csSup ⟨_, 1, src, π, hπ, (ch.tendsto_of_isProb src hν).2.2.2.2.2⟩
    ⟨Real.log (Fintype.card X), ?_⟩⟩
  rintro R ⟨n, s, π', hπ', ht⟩
  have hν' : (∀ z, 0 ≤ indepLaw π' ρ z) ∧ ∑ z, indepLaw π' ρ z = 1 := by
    refine ⟨fun z ↦ mul_nonneg (hπ'.1 _) (hρ.1 _), ?_⟩
    simp [indepLaw, Fintype.sum_prod_type, ← mul_sum, hρ.2, hπ'.2.1]
  exact le_of_tendsto' ht fun N ↦ mutualInfo_div_le_log_card (ch.jointLaw_nonneg_sum s hν' N)


/-- When the pair (state of the source, state of the channel) has a unique stationary law `ν₀` (its
chain has one closed class), the block values divided by `N` converge, from every initial law `ν`,
to the values per symbol of `ν₀`. -/
theorem tendsto_of_existsUnique_isStationary {ν₀ : S × Q → ℝ}
    (hν₀ : MarkovChain.IsStationary (ch.jointMatrix src) ν₀)
    (huniq : ∀ ν', MarkovChain.IsStationary (ch.jointMatrix src) ν' → ν' = ν₀) {ν : S × Q → ℝ}
    (hν : (∀ z, 0 ≤ ν z) ∧ ∑ z, ν z = 1) :
    Tendsto (fun N : ℕ ↦ entropy (marginalFst (ch.jointLaw src ν N)) / N) atTop
        (𝓝 (ch.inputEntropyRate src ν₀)) ∧
      Tendsto (fun N : ℕ ↦ entropy (marginalSnd (ch.jointLaw src ν N)) / N) atTop
        (𝓝 (ch.outputEntropyRate src ν₀)) ∧
      Tendsto (fun N : ℕ ↦ entropy (ch.jointLaw src ν N) / N) atTop
        (𝓝 (ch.jointEntropyRate src ν₀)) ∧
      Tendsto (fun N : ℕ ↦ condEntropy (ch.jointLaw src ν N) / N) atTop
        (𝓝 (ch.condOutputEntropyRate src ν₀)) ∧
      Tendsto (fun N : ℕ ↦ condEntropy (swapDist (ch.jointLaw src ν N)) / N) atTop
        (𝓝 (ch.equivocationRate src ν₀)) ∧
      Tendsto (fun N : ℕ ↦ mutualInfo (ch.jointLaw src ν N) / N) atTop
        (𝓝 (ch.transmissionRate src ν₀)) := by
  classical
  set K := ch.jointKernel src
  have hν₀p : (∀ z, 0 ≤ ν₀ z) ∧ ∑ z, ν₀ z = 1 := ⟨hν₀.1, hν₀.2.1⟩
  have hu : ∀ ν', MarkovChain.IsStationary K.stateMatrix ν' → ν' = ν₀ := fun ν' h ↦
    huniq ν' (by rwa [jointKernel_stateMatrix] at h)
  obtain ⟨a, ha₀, ha⟩ := (K.map Prod.fst).exists_tendsto_entropy_law_of_unique
    (by rwa [HMMKernel.stateMatrix_map]) hν
  obtain ⟨b, hb₀, hb⟩ := (K.map Prod.snd).exists_tendsto_entropy_law_of_unique
    (by rwa [HMMKernel.stateMatrix_map]) hν
  obtain ⟨c, hc₀, hc⟩ := K.exists_tendsto_entropy_law_of_unique hu hν
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := ch.tendsto_of_isProb src hν₀p
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := ch.tendsto_of_isProb src hν
  have r1 : ch.inputEntropyRate src ν₀ = ch.inputEntropyRate src ν := by
    have e1 := tendsto_nhds_unique s1 (by simpa only [marginalFst_jointLaw_eq] using ha₀)
    have e2 := tendsto_nhds_unique u1 (by simpa only [marginalFst_jointLaw_eq] using ha)
    rw [e1, e2]
  have r2 : ch.outputEntropyRate src ν₀ = ch.outputEntropyRate src ν := by
    have e1 := tendsto_nhds_unique s2 (by simpa only [marginalSnd_jointLaw_eq] using hb₀)
    have e2 := tendsto_nhds_unique u2 (by simpa only [marginalSnd_jointLaw_eq] using hb)
    rw [e1, e2]
  have r3 : ch.jointEntropyRate src ν₀ = ch.jointEntropyRate src ν := by
    have e1 := tendsto_nhds_unique s3 (by simpa only [entropy_jointLaw] using hc₀)
    have e2 := tendsto_nhds_unique u3 (by simpa only [entropy_jointLaw] using hc)
    rw [e1, e2]
  have q₀ := ch.rates_eq src hν₀p
  have q := ch.rates_eq src hν
  have r4 : ch.condOutputEntropyRate src ν₀ = ch.condOutputEntropyRate src ν := by linarith
  have r5 : ch.equivocationRate src ν₀ = ch.equivocationRate src ν := by linarith
  have r6 : ch.transmissionRate src ν₀ = ch.transmissionRate src ν := by linarith
  rw [r1, r2, r3, r4, r5, r6]
  exact ⟨u1, u2, u3, u4, u5, u6⟩

section FiniteStateSource

variable {S E Q X Y : Type*} [Fintype S] [Fintype E] [Fintype Q] [Fintype X] [Fintype Y]
  [DecidableEq S] [DecidableEq X]

/-- The transition matrix of the pair (state of the source, state of the channel) when the
finite-state source `F`, with letters on its lines, feeds the channel: from `(s, α)` to `(s', β)`
with probability `∑ p(e) ∑ⱼ p_{α,i}(β, j)` over the lines `e` from `s` to `s'`, `i` the letter of
`e`. -/
noncomputable def jointMatrixFS (ch : FiniteStateChannel Q X Y) (F : FiniteStateSource S E X) :
    Matrix (S × Q) (S × Q) ℝ :=
  fun z z' ↦ ∑ e with F.fromState e = z.1 ∧ F.toState e = z'.1,
    F.prob e * ∑ j, ch.prob z.2 (F.label e) z'.2 j

/-- The joint law of the first `N` inputs and outputs when the finite-state source `F`, with the law
`μ` of its initial state, feeds the channel, whose initial state has the law `ρ`. -/
noncomputable def jointLawFS (ch : FiniteStateChannel Q X Y) (F : FiniteStateSource S E X)
    (μ : S → ℝ) (ρ : Q → ℝ) (N : ℕ) : (Fin N → X) × (Fin N → Y) → ℝ :=
  fun xy ↦ F.letterLaw μ xy.1 * ∑ α, ρ α * ch.blockProb α xy.1 xy.2

theorem jointLawFS_eq_pairLaw (ch : FiniteStateChannel Q X Y) (F : FiniteStateSource S E X)
    (μ : S → ℝ) (ρ : Q → ℝ) (N : ℕ) :
    ch.jointLawFS F μ ρ N = (ch.feedKernel F.hmmKernel).pairLaw (indepLaw μ ρ) N := by
  funext xy
  simp only [jointLawFS, HMMKernel.pairLaw, HMMKernel.law, feedKernel_emitFrom,
    F.letterLaw_eq_law, indepLaw, Fintype.sum_prod_type, sum_mul, mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun s _ ↦ sum_congr rfl fun α _ ↦ by ring

theorem feedKernel_hmmKernel_stateMatrix (ch : FiniteStateChannel Q X Y)
    (F : FiniteStateSource S E X) :
    (ch.feedKernel F.hmmKernel).stateMatrix = ch.jointMatrixFS F := by
  funext z z'
  have h1 : (ch.feedKernel F.hmmKernel).stateMatrix z z' = ∑ x : X,
      (∑ e with F.fromState e = z.1 ∧ F.toState e = z'.1 ∧ F.label e = x, F.prob e) *
        ∑ j, ch.prob z.2 x z'.2 j := by
    simp only [HMMKernel.stateMatrix, feedKernel, FiniteStateSource.hmmKernel,
      Fintype.sum_prod_type, mul_sum]
  have h2 : ch.jointMatrixFS F z z' = ∑ x : X, ∑ e with F.fromState e = z.1 ∧
      F.toState e = z'.1 ∧ F.label e = x, F.prob e * ∑ j, ch.prob z.2 x z'.2 j := by
    rw [jointMatrixFS, ← sum_fiberwise (univ.filter fun e ↦ F.fromState e = z.1 ∧
      F.toState e = z'.1) F.label]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [filter_filter]
    refine sum_congr (by ext e; simp [and_assoc]) fun e he ↦ ?_
    simp only [mem_filter] at he
    rw [he.2.2.2]
  rw [h1, h2]
  exact sum_congr rfl fun x _ ↦ sum_mul _ _ _

theorem jointLawFS_isProb (ch : FiniteStateChannel Q X Y) (F : FiniteStateSource S E X)
    {μ : S → ℝ} (hμ : (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1) {ρ : Q → ℝ}
    (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) (N : ℕ) :
    (∀ xy, 0 ≤ ch.jointLawFS F μ ρ N xy) ∧ ∑ xy, ch.jointLawFS F μ ρ N xy = 1 := by
  rw [jointLawFS_eq_pairLaw]
  refine HMMKernel.pairLaw_isProb _ ⟨fun z ↦ mul_nonneg (hμ.1 _) (hρ.1 _), ?_⟩ N
  simp [Fintype.sum_prod_type, ← mul_sum, hρ.2, hμ.2]

omit [DecidableEq X] in
/-- The chain of pairs of states when a unifilar source feeds the channel is that of the source seen
as a finite-state source. -/
theorem jointMatrixFS_toFiniteStateSource [DecidableEq Q] (ch : FiniteStateChannel Q X Y)
    (src : UnifilarSource S X) : ch.jointMatrixFS src.toFiniteStateSource = ch.jointMatrix src := by
  funext z z'
  rw [jointMatrixFS, jointMatrix, sum_filter, sum_filter, Fintype.sum_prod_type,
    sum_eq_single z.1 (fun u _ hu ↦ by simp [UnifilarSource.toFiniteStateSource, hu]) (by simp)]
  simp [UnifilarSource.toFiniteStateSource]

end FiniteStateSource

variable {Q X Y : Type*} [Fintype Q] [Fintype X] [Fintype Y] [DecidableEq X]

/-- The channel has the capacity `C` from the initial law `ρ` of its state, the maximum being taken
over all possible sources: `C` is the least upper bound, over the finite-state sources with letters
on their lines and every law of their initial state, of the rates of transmission
`limsup (1/N) (H(x^N) - H_{y^N}(x^N))`. The states and the lines of a source are taken in `Fin n`
and `Fin m`, which loses no source. -/
def IsCapacityFromAll (ch : FiniteStateChannel Q X Y) (ρ : Q → ℝ) (C : ℝ) : Prop :=
  IsLUB {R | ∃ (n m : ℕ) (F : FiniteStateSource (Fin n) (Fin m) X) (μ : Fin n → ℝ),
      ((∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1) ∧
        R = limsup (fun N : ℕ ↦ mutualInfo (ch.jointLawFS F μ ρ N) / N) atTop} C

/-- A unifilar source as a finite-state source feeds the channel with the same joint law. -/
theorem jointLawFS_toFiniteStateSource {S : Type*} [Fintype S] [DecidableEq S]
    (ch : FiniteStateChannel Q X Y) (src : UnifilarSource S X) (μ : S → ℝ) (ρ : Q → ℝ) (N : ℕ) :
    ch.jointLawFS src.toFiniteStateSource μ ρ N = ch.jointLaw src (indepLaw μ ρ) N := by
  funext xy
  simp only [jointLawFS, UnifilarSource.toFiniteStateSource_letterLaw, UnifilarSource.wordProb,
    jointLaw, indepLaw, Fintype.sum_prod_type, sum_mul, mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun s _ ↦ sum_congr rfl fun α _ ↦ by ring

omit [Fintype X] in
/-- Renaming the states and the lines of the source does not change the joint law. -/
theorem jointLawFS_relabel {S E S' E' : Type*} [Fintype S] [Fintype E] [Fintype S'] [Fintype E']
    [DecidableEq S] [DecidableEq S'] (ch : FiniteStateChannel Q X Y) (F : FiniteStateSource S E X)
    (eS : S ≃ S') (eE : E ≃ E') (μ : S → ℝ) (ρ : Q → ℝ) (N : ℕ) :
    ch.jointLawFS (F.relabel eS eE) (fun s' ↦ μ (eS.symm s')) ρ N = ch.jointLawFS F μ ρ N := by
  funext xy
  simp only [jointLawFS, FiniteStateSource.letterLaw_relabel]

/-- The rate of transmission of every finite-state source, with any finite sets of states and
lines, is one of the rates of `IsCapacityFromAll`. -/
theorem limsup_mem_ratesAll {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    (ch : FiniteStateChannel Q X Y) (F : FiniteStateSource S E X) {μ : S → ℝ}
    (hμ : (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1) (ρ : Q → ℝ) :
    limsup (fun N : ℕ ↦ mutualInfo (ch.jointLawFS F μ ρ N) / N) atTop ∈
      {R | ∃ (n m : ℕ) (F : FiniteStateSource (Fin n) (Fin m) X) (μ : Fin n → ℝ),
        ((∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1) ∧
          R = limsup (fun N : ℕ ↦ mutualInfo (ch.jointLawFS F μ ρ N) / N) atTop} := by
  refine ⟨_, _, F.relabel (Fintype.equivFin S) (Fintype.equivFin E),
    fun s' ↦ μ ((Fintype.equivFin S).symm s'), ⟨fun s ↦ hμ.1 _, ?_⟩, ?_⟩
  · rw [(Fintype.equivFin S).symm.sum_comp μ]
    exact hμ.2
  · simp only [jointLawFS_relabel]

variable [DecidableEq Q]

/-- The capacity `C` of the channel from the initial law `ρ` is approached by sources whose joint
process with the channel is ergodic: for every `δ > 0` there is a finite-state source, with a law
`μ` of its initial state, whose chain of pairs (state of the source, state of the channel), started
with the law `μ ⊗ ρ`, has one reachable closed class, and whose rate of transmission converges to a
limit above `C - δ`. -/
def HasNearCapacitySources (ch : FiniteStateChannel Q X Y) (ρ : Q → ℝ) (C : ℝ) : Prop :=
  ∀ δ > 0, ∃ (n m : ℕ) (F : FiniteStateSource (Fin n) (Fin m) X) (μ : Fin n → ℝ) (R : ℝ),
    ((∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1) ∧
      MarkovChain.HasOneReachableClass (ch.jointMatrixFS F) (indepLaw μ ρ) ∧
      Tendsto (fun N : ℕ ↦ mutualInfo (ch.jointLawFS F μ ρ N) / N) atTop (𝓝 R) ∧ C - δ < R

variable (ch : FiniteStateChannel Q X Y)

omit [DecidableEq Q] in
/-- The capacity over all sources exists, from every initial law of the state of the channel. -/
theorem exists_isCapacityFromAll [Nonempty X] {ρ : Q → ℝ} (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) :
    ∃ C, ch.IsCapacityFromAll ρ C := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let F : FiniteStateSource (Fin 1) (Fin 1) X :=
    { fromState := fun _ ↦ 0, toState := fun _ ↦ 0, label := fun _ ↦ x₀, prob := fun _ ↦ 1
      prob_nonneg := fun _ ↦ zero_le_one
      sum_prob := fun s ↦ by simp [Subsingleton.elim s 0] }
  refine ⟨sSup _, isLUB_csSup ⟨_, 1, 1, F, fun _ ↦ 1, ⟨fun _ ↦ zero_le_one, by simp⟩, rfl⟩
    ⟨Real.log (Fintype.card X), ?_⟩⟩
  rintro R ⟨n, m, G, μ, hμ, rfl⟩
  have hp := fun N ↦ ch.jointLawFS_isProb G hμ hρ N
  exact limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun N ↦
    div_nonneg (mutualInfo_nonneg (hp N)) (Nat.cast_nonneg _))
    (Eventually.of_forall fun N ↦ mutualInfo_div_le_log_card (hp N))

section Indecomposable

variable {S : Type*} [Fintype S] [DecidableEq S]

omit [DecidableEq X] in
/-- When the channel is indecomposable and the source has at most one stationary law, the pair
(state of the source, state of the channel) has a unique stationary law. -/
theorem IsIndecomposable.existsUnique_isStationary_of_unique [Nonempty S] [Nonempty Q]
    (hch : ch.IsIndecomposable) (src : UnifilarSource S X)
    (huniq : ∀ π π', MarkovChain.IsStationary src.stateMatrix π →
      MarkovChain.IsStationary src.stateMatrix π' → π = π') :
    ∃! ν, MarkovChain.IsStationary (ch.jointMatrix src) ν := by
  classical
  rw [← jointMatrixFS_toFiniteStateSource, ← feedKernel_hmmKernel_stateMatrix]
  obtain ⟨ν, hν⟩ := MarkovChain.exists_isStationary
    (ch.feedKernel src.toFiniteStateSource.hmmKernel).stateMatrix_mem_rowStochastic
  refine ⟨ν, hν, fun ν' hν' ↦ hch.eq_of_isStationary_feedKernel _ (fun π π' hπ hπ' ↦ ?_) hν' hν⟩
  rw [FiniteStateSource.hmmKernel_stateMatrix, UnifilarSource.toFiniteStateSource_stateMatrix]
    at hπ hπ'
  exact huniq π π' hπ hπ'

omit [DecidableEq X] in
/-- When the channel is indecomposable, the pair (state of the source, state of the channel) has a
unique stationary law for every irreducible source: from two states of the channel, the same
inputs lead to laws of the state that merge, so the chain of pairs has one closed class. -/
theorem IsIndecomposable.existsUnique_isStationary (src : UnifilarSource S X) [Nonempty S]
    [Nonempty Q] (hch : ch.IsIndecomposable) (hirr : src.stateMatrix.IsIrreducible) :
    ∃! ν, MarkovChain.IsStationary (ch.jointMatrix src) ν :=
  IsIndecomposable.existsUnique_isStationary_of_unique ch hch src fun _ _ hπ hπ' ↦
    hπ.eq_of_isIrreducible src.stateMatrix_mem_rowStochastic hirr hπ'

omit [DecidableEq X] in
/-- The rates of transmission of a source from two laws of the initial state of an indecomposable
channel have the same limit. -/
private theorem IsIndecomposable.tendsto_congr (hch : ch.IsIndecomposable)
    (src : UnifilarSource S X)
    {π : S → ℝ} (hπ : (∀ s, 0 ≤ π s) ∧ ∑ s, π s = 1) {ρ ρ' : Q → ℝ}
    (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) (hρ' : (∀ α, 0 ≤ ρ' α) ∧ ∑ α, ρ' α = 1) {R : ℝ}
    (hR : Tendsto (fun N : ℕ ↦ mutualInfo (ch.jointLaw src (indepLaw π ρ) N) / N) atTop (𝓝 R)) :
    Tendsto (fun N : ℕ ↦ mutualInfo (ch.jointLaw src (indepLaw π ρ') N) / N) atTop (𝓝 R) := by
  classical
  have hprob : ∀ σ : Q → ℝ, (∀ α, 0 ≤ σ α) ∧ ∑ α, σ α = 1 →
      (∀ z, 0 ≤ indepLaw π σ z) ∧ ∑ z, indepLaw π σ z = 1 := fun σ hσ ↦
    ⟨fun z ↦ mul_nonneg (hπ.1 _) (hσ.1 _), by
      simp [indepLaw, Fintype.sum_prod_type, ← mul_sum, hσ.2, hπ.2]⟩
  have hpair : ∀ (σ : Q → ℝ) (N : ℕ), ch.jointLaw src (indepLaw π σ) N =
      (ch.feedKernel src.toFiniteStateSource.hmmKernel).pairLaw (indepLaw π σ) N := fun σ N ↦ by
    rw [← jointLawFS_eq_pairLaw, jointLawFS_toFiniteStateSource]
  have h0 : Tendsto (fun N : ℕ ↦ mutualInfo (ch.jointLaw src (indepLaw π ρ') N) / N -
      mutualInfo (ch.jointLaw src (indepLaw π ρ) N) / N) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hch.exists_abs_mutualInfo_sub_le src.toFiniteStateSource.hmmKernel
      (half_pos hε)
    refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
    have hN1 : (0 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le one_pos ((le_max_right _ _).trans hN)
    have h := hN₀ N ((le_max_left _ _).trans hN) _ _ (hprob ρ' hρ') (hprob ρ hρ) fun s ↦ by
      simp [indepLaw, ← mul_sum, hρ.2, hρ'.2]
    rw [← hpair, ← hpair] at h
    rw [Real.dist_eq, sub_zero, ← sub_div, abs_div, abs_of_pos hN1, div_lt_iff₀ hN1]
    exact lt_of_le_of_lt h (mul_lt_mul_of_pos_right (half_lt_self hε) hN1)
  simpa using h0.add hR

omit [DecidableEq X] in
/-- The capacity of an indecomposable channel does not depend on the initial law of its state: from
two initial laws, every source has the same rate of transmission. -/
theorem IsIndecomposable.isCapacityFrom_iff (hch : ch.IsIndecomposable) {ρ ρ' : Q → ℝ}
    (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) (hρ' : (∀ α, 0 ≤ ρ' α) ∧ ∑ α, ρ' α = 1) {C : ℝ} :
    ch.IsCapacityFrom ρ C ↔ ch.IsCapacityFrom ρ' C := by
  have h : {R | ∃ (n : ℕ) (src : UnifilarSource (Fin n) X) (π : Fin n → ℝ),
      MarkovChain.IsStationary src.stateMatrix π ∧
        Tendsto (fun N : ℕ ↦ mutualInfo (ch.jointLaw src (indepLaw π ρ) N) / N) atTop (𝓝 R)} =
      {R | ∃ (n : ℕ) (src : UnifilarSource (Fin n) X) (π : Fin n → ℝ),
        MarkovChain.IsStationary src.stateMatrix π ∧
          Tendsto (fun N : ℕ ↦ mutualInfo (ch.jointLaw src (indepLaw π ρ') N) / N) atTop
            (𝓝 R)} := by
    ext R
    constructor
    · rintro ⟨n, src, π, hπ, hR⟩
      exact ⟨n, src, π, hπ, IsIndecomposable.tendsto_congr ch hch src ⟨hπ.1, hπ.2.1⟩ hρ hρ' hR⟩
    · rintro ⟨n, src, π, hπ, hR⟩
      exact ⟨n, src, π, hπ, IsIndecomposable.tendsto_congr ch hch src ⟨hπ.1, hπ.2.1⟩ hρ' hρ hR⟩
  simp only [IsCapacityFrom, h]

/-- A finite-state source, from any initial law, is replaced by a unifilar source of independent
blocks, every state of which leads to one state `s₀`: its rate of transmission from `s₀` has a
limit, as close as desired to the upper limit of the rates of the given source. -/
private theorem IsIndecomposable.exists_unifilar_rate (hch : ch.IsIndecomposable) {ρ : Q → ℝ}
    (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) {E : Type*} [Fintype E] (F : FiniteStateSource S E X)
    {μ : S → ℝ} (hμ : (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (src : UnifilarSource (Fin n) X) (s₀ : Fin n) (R : ℝ),
      (∀ s, ∃ k, 0 < (src.stateMatrix ^ k) s s₀) ∧
        limsup (fun N : ℕ ↦ mutualInfo (ch.jointLawFS F μ ρ N) / N) atTop - δ ≤ R ∧
          Tendsto (fun N : ℕ ↦ mutualInfo (ch.jointLaw src (indepLaw (Pi.single s₀ 1) ρ) N) / N)
            atTop (𝓝 R) := by
  set Rs := limsup (fun N : ℕ ↦ mutualInfo (ch.jointLawFS F μ ρ N) / N) atTop with hRs
  have hp := fun N ↦ ch.jointLawFS_isProb F hμ hρ N
  have hfreq : ∃ᶠ N : ℕ in atTop, Rs - δ / 2 < mutualInfo (ch.jointLawFS F μ ρ N) / N :=
    frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_le atTop fun N ↦
      div_nonneg (mutualInfo_nonneg (hp N)) (Nat.cast_nonneg _)) (by rw [← hRs]; linarith)
  obtain ⟨n, src, s₀, N, hs₀, hN, hge⟩ := hch.exists_independentBlocks_ge F.hmmKernel hμ hρ
    (R := Rs - δ / 2) (hfreq.mono fun N hN ↦ by
      rw [jointLawFS_eq_pairLaw] at hN
      exact hN.le) (half_pos hδ)
  have hν : (∀ z, 0 ≤ indepLaw (Pi.single s₀ 1 : Fin n → ℝ) ρ z) ∧
      ∑ z, indepLaw (Pi.single s₀ 1 : Fin n → ℝ) ρ z = 1 := by
    refine ⟨fun z ↦ mul_nonneg ?_ (hρ.1 _), by
      simp [indepLaw, Fintype.sum_prod_type, ← mul_sum, hρ.2]⟩
    by_cases h : z.1 = s₀ <;> simp [h]
  have hlim := (ch.tendsto_of_isProb src hν).2.2.2.2.2
  refine ⟨n, src, s₀, _, hs₀, ?_, hlim⟩
  have hmul : Tendsto (fun b : ℕ ↦ b * N) atTop atTop :=
    tendsto_atTop_mono (fun b ↦ Nat.le_mul_of_pos_right b hN) tendsto_id
  refine ge_of_tendsto (hlim.comp hmul) ((eventually_gt_atTop 0).mono fun b hb ↦ ?_)
  have hlaw : ch.jointLaw src (indepLaw (Pi.single s₀ 1) ρ) (b * N) = fun xy ↦
      src.probFrom s₀ (List.ofFn xy.1) * ∑ α, ρ α * ch.blockProb α xy.1 xy.2 := by
    funext xy
    simp only [jointLaw, indepLaw, Fintype.sum_prod_type]
    rw [sum_eq_single s₀ (fun s _ hs ↦ by simp [hs]) (by simp), mul_sum]
    exact sum_congr rfl fun α _ ↦ by simp; ring
  have h := hge ρ hρ b
  have hbN : (0 : ℝ) < (b * N : ℕ) := by exact_mod_cast Nat.mul_pos hb hN
  simp only [Function.comp_apply]
  rw [hlaw, le_div_iff₀ hbN]
  push_cast
  linarith

/-- **The two capacities of an indecomposable channel agree**: the maximum of the rate over all
finite-state sources from any initial law is the maximum over the unifilar sources started with a
stationary law. Proof: a source of rate above `R` along some lengths, from its initial law, is
replaced by the source of independent blocks of `N` letters, for a large `N`, each with the law of
the first `N` letters of the given source. It is unifilar, its rate is above `R - δ`, and its chain
of pairs of states has one stationary law, so that the rate is the same from its stationary law. -/
theorem IsIndecomposable.isCapacityFromAll_iff (hch : ch.IsIndecomposable) {ρ : Q → ℝ}
    (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) {C : ℝ} :
    ch.IsCapacityFromAll ρ C ↔ ch.IsCapacityFrom ρ C := by
  have : Nonempty Q := by
    by_contra h
    rw [not_nonempty_iff] at h
    simpa using hρ.2
  have h : upperBounds {R | ∃ (n m : ℕ) (F : FiniteStateSource (Fin n) (Fin m) X) (μ : Fin n → ℝ),
      ((∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1) ∧
        R = limsup (fun N : ℕ ↦ mutualInfo (ch.jointLawFS F μ ρ N) / N) atTop} =
      upperBounds {R | ∃ (n : ℕ) (src : UnifilarSource (Fin n) X) (π : Fin n → ℝ),
        MarkovChain.IsStationary src.stateMatrix π ∧
          Tendsto (fun N : ℕ ↦ mutualInfo (ch.jointLaw src (indepLaw π ρ) N) / N) atTop
            (𝓝 R)} := by
    ext B
    constructor
    · rintro hB R ⟨n, src, π, hπ, hR⟩
      have h := hB (ch.limsup_mem_ratesAll src.toFiniteStateSource ⟨hπ.1, hπ.2.1⟩ ρ)
      simp only [jointLawFS_toFiniteStateSource] at h
      rwa [hR.limsup_eq] at h
    · rintro hB R ⟨n, m, F, μ, hμ, rfl⟩
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      obtain ⟨n', src, s₀, R', hs₀, hRR', hR'⟩ :=
        IsIndecomposable.exists_unifilar_rate ch hch hρ F hμ hδ
      have : Nonempty (Fin n') := ⟨s₀⟩
      have huniq : ∀ π π', MarkovChain.IsStationary src.stateMatrix π →
          MarkovChain.IsStationary src.stateMatrix π' → π = π' := fun π π' hπ hπ' ↦
        hπ.eq_of_forall_exists_pow_pos src.stateMatrix_mem_rowStochastic hs₀ hπ'
      obtain ⟨π, hπ⟩ := MarkovChain.exists_isStationary src.stateMatrix_mem_rowStochastic
      obtain ⟨ν₀, hν₀, hν₀u⟩ :=
        IsIndecomposable.existsUnique_isStationary_of_unique ch hch src huniq
      have hlim : ∀ σ : Fin n' → ℝ, (∀ s, 0 ≤ σ s) ∧ ∑ s, σ s = 1 →
          Tendsto (fun N : ℕ ↦ mutualInfo (ch.jointLaw src (indepLaw σ ρ) N) / N) atTop
            (𝓝 (ch.transmissionRate src ν₀)) := fun σ hσ ↦
        (ch.tendsto_of_existsUnique_isStationary src hν₀ hν₀u (ν := indepLaw σ ρ)
          ⟨fun z ↦ mul_nonneg (hσ.1 _) (hρ.1 _), by
            simp [indepLaw, Fintype.sum_prod_type, ← mul_sum, hρ.2, hσ.2]⟩).2.2.2.2.2
      have h1 := tendsto_nhds_unique hR' (hlim (Pi.single s₀ 1) ⟨fun s ↦ by
        by_cases h : s = s₀ <;> simp [h], by simp⟩)
      have h2 := hB ⟨n', src, π, hπ, h1 ▸ hlim π ⟨hπ.1, hπ.2.1⟩⟩
      linarith
  simp only [IsCapacityFromAll, IsCapacityFrom, IsLUB, h]

/-- **The capacity of an indecomposable channel is approached by ergodic sources**: the sources of
independent long blocks, whose states all lead to the start of a block. -/
theorem IsIndecomposable.hasNearCapacitySources (hch : ch.IsIndecomposable) {ρ : Q → ℝ}
    (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) {C : ℝ} (hC : ch.IsCapacityFromAll ρ C) :
    ch.HasNearCapacitySources ρ C := by
  intro δ hδ
  obtain ⟨R, ⟨n, m, F, μ, hμ, rfl⟩, hR⟩ : ∃ R ∈ {R | ∃ (n m : ℕ)
      (F : FiniteStateSource (Fin n) (Fin m) X) (μ : Fin n → ℝ),
        ((∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1) ∧
          R = limsup (fun N : ℕ ↦ mutualInfo (ch.jointLawFS F μ ρ N) / N) atTop},
      C - δ / 2 < R := by
    by_contra! h
    have := hC.2 h
    linarith
  obtain ⟨n', src, s₀, R', hs₀, hRR', hR'⟩ :=
    IsIndecomposable.exists_unifilar_rate ch hch hρ F hμ (half_pos hδ)
  -- the lines of the source are numbered
  let eE := Fintype.equivFin (Fin n' × X)
  set G := src.toFiniteStateSource.relabel (Equiv.refl (Fin n')) eE with hG
  have hGm : G.stateMatrix = src.stateMatrix := by
    rw [← UnifilarSource.toFiniteStateSource_stateMatrix]
    funext s t
    simp only [FiniteStateSource.stateMatrix, sum_filter]
    rw [← eE.sum_comp]
    simp [hG, FiniteStateSource.relabel]
  have hsingle : (∀ s, 0 ≤ (Pi.single s₀ 1 : Fin n' → ℝ) s) ∧
      ∑ s, (Pi.single s₀ 1 : Fin n' → ℝ) s = 1 :=
    ⟨fun s ↦ by by_cases h : s = s₀ <;> simp [h], by simp⟩
  refine ⟨n', _, G, Pi.single s₀ 1, R', hsingle, ?_, ?_, by linarith⟩
  · rw [← feedKernel_hmmKernel_stateMatrix]
    refine HMMKernel.hasOneReachableClass_of_unique _ (fun ν ν' hν hν' ↦
      hch.eq_of_isStationary_feedKernel _ (fun π π' hπ hπ' ↦ ?_) hν hν')
      ⟨fun z ↦ mul_nonneg (hsingle.1 _) (hρ.1 _), by
        simp [indepLaw, Fintype.sum_prod_type, ← mul_sum, hρ.2]⟩
    rw [FiniteStateSource.hmmKernel_stateMatrix, hGm] at hπ hπ'
    exact hπ.eq_of_forall_exists_pow_pos src.stateMatrix_mem_rowStochastic hs₀ hπ'
  · have h : ∀ N : ℕ, ch.jointLawFS G (Pi.single s₀ 1) ρ N =
        ch.jointLaw src (indepLaw (Pi.single s₀ 1) ρ) N := fun N ↦ by
      rw [← jointLawFS_toFiniteStateSource]
      exact ch.jointLawFS_relabel src.toFiniteStateSource (Equiv.refl _) eE (Pi.single s₀ 1) ρ N
    simpa only [h] using hR'

end Indecomposable

end FiniteStateChannel

end InformationTheory
