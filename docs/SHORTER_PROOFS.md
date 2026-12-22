# Shorter proofs

Arguments shorter than those of the sources, or than those of the library, noticed while following
the sources. Some are shorter by the results they rest on, more than by their number of lines. The
works are listed in [REFERENCES.md](REFERENCES.md).

Status:

- "in the library": the library uses the argument, or has it beside the longer one;
- "Lean": the proof below compiles against this version of the library, with no `sorry`;
- "on paper": the argument is written out, not compiled.

| # | Result | Shorter proof | Status |
| --- | --- | --- | --- |
| 1 | Functions of `x` and `y` do not increase the mutual information: [`mutualInfoMeasure_map_prodMap_le`](../InformationTheory/MutualInfo/DataProcessing.lean#L50) | the divergence does not increase under a map, a theorem of Mathlib. The library goes through partitions, and needs [`iSupPartitionMutualInfo_eq`](../InformationTheory/MutualInfo/Partition.lean#L490) | Lean |
| 2 | An operation that commutes with the shifts keeps an ensemble stationary, and ergodic: [`IsStationaryUnder.map`](../InformationTheory/Ensembles/Basic.lean#L95), [`IsErgodicUnder.map`](../InformationTheory/Ensembles/Basic.lean#L117) | composition of image measures. The library follows Shannon 1948, Appendix 5, with an inclusion of sets and the equality of their measures | Lean |
| 3 | The entropy of a block is at most `C` times the mean duration of its codeword: [`ConstrainedChannel.BlockCode.entropy_le_mul_meanDuration`](../InformationTheory/Coding/BlockCode.lean#L374) | the Kraft–McMillan inequality for the channel, and `log x ≤ x - 1`. The library uses the entropy per unit of time of independent blocks | Lean |
| 4 | There are at most `K x^T` signals of duration at most `T`, for `x` above `W`: [`ConstrainedChannel.exists_numSignals_le`](../InformationTheory/Constrained/Basic.lean#L648) | the sums of `x^(-T(w))` over finite sets of signals `w` are bounded. The library has a supersolution of Shannon's difference equations | Lean |
| 5 | The entropy per letter of the blocks of a unifilar source tends to `H`: [`UnifilarSource.tendsto_blockEntropy`](../InformationTheory/Sources/Unifilar.lean#L875) | `N H ≤ H(N letters) ≤ N H + H(π)`, from the chain rule from each state. The library uses the equipartition on each closed class of states | Lean |
| 6 | Equipartition of an irreducible unifilar source | `log p` is a sum along the chain of the states: Poisson's equation bounds its variance by a multiple of `N`, and Chebyshev's inequality ends the proof. Shannon counts the traversals of each line | on paper |
| 7 | No source on a strongly connected channel has an entropy per unit of time above the capacity: [`ConstrainedChannel.entropyPerTime_le`](../InformationTheory/Constrained/MaxEntropy.lean#L260) | Gibbs's inequality in each state against `(Bⱼ / Bᵢ) W^(-dur a)`, a computation that is in the proof of [`ConstrainedChannel.eq_maxEntropicProb_of_entropyPerTime_eq`](../InformationTheory/Constrained/MaxEntropy.lean#L429). The library compares the entropy of long blocks with the number of signals, which needs no connectedness | on paper |
| 8 | Upper bound of the rate for a mean square error | the system `y = (1 - N / Q) x + z`, `z` normal and independent of `x`: [`rateAtFidelity_meanSqError_le_of_power`](../InformationTheory/RateDistortion/Basic.lean#L356). Shannon takes points at random in a sphere: [`eventually_exists_sphereCode`](../InformationTheory/RateDistortion/SphereCode.lean#L278) | in the library |
| 9 | Strong converse for white Gaussian noise: [`eventually_le_avgErrorProb_whiteNoise`](../InformationTheory/ContinuousChannel/Coding.lean#L472) | comparison of likelihoods and Chebyshev's inequality, in place of the solid angles and cones of Shannon 1959 | in the library |
| 10 | Equipartition in `L¹` for densities | comparison with mixtures of products of block densities: [`IsOrbitDensity.exists_tendsto_integral_abs_infoRate_of_blockMixture`](../InformationTheory/Ensembles/Equipartition.lean#L524). By a division into cells: [`IsOrbitDensity.exists_tendsto_integral_abs_infoRate`](../InformationTheory/Ensembles/EquipartitionCells.lean#L881) | in the library |

The scope of each is that of the theorem of the library, except for item 7, which needs a strongly
connected graph. Item 5 gives more than the theorem: an explicit bound for every `N`. The bounds for
the entropy of a mixture that it uses, [`entropy_mixture_bounds`](../InformationTheory/Channels/HiddenMarkov.lean#L104), are in [`Channels/HiddenMarkov.lean`](../InformationTheory/Channels/HiddenMarkov.lean),
which imports the file of the theorem: to use this proof in the library, they would move to
[`Entropy/`](../InformationTheory/Entropy).

## The proofs in Lean

The blocks compile in this order, in one file. The theorems have the names of the library's, with a
prime.

```lean
import InformationTheory

open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace InformationTheory
```

### 1. Mutual information of functions

The product of the marginals of the image is the image of the product of the marginals.

```lean
theorem mutualInfoMeasure_map_prodMap_le' {α β γ δ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ] (P : Measure (α × β))
    [IsProbabilityMeasure P] {f : α → γ} {g : β → δ} (hf : Measurable f) (hg : Measurable g) :
    mutualInfoMeasure (P.map (Prod.map f g)) ≤ mutualInfoMeasure P := by
  have h : (P.map (Prod.map f g)).fst.prod (P.map (Prod.map f g)).snd =
      (P.fst.prod P.snd).map (Prod.map f g) := by
    rw [← Measure.map_prod_map _ _ hf hg, Measure.fst, Measure.snd, Measure.fst, Measure.snd,
      Measure.map_map measurable_fst (hf.prodMap hg),
      Measure.map_map measurable_snd (hf.prodMap hg), Measure.map_map hf measurable_fst,
      Measure.map_map hg measurable_snd]
    rfl
  rw [mutualInfoMeasure, mutualInfoMeasure, h]
  exact klDiv_map_le _ _ (hf.prodMap hg)
```

### 2. Stationary and ergodic ensembles under an invariant operation

If `T ∘ SX s = SY s ∘ T`, the image under `SY s` of the image of `μ` under `T` is the image under `T`
of the image of `μ` under `SX s`, which is `μ`. If `A` is invariant under `SY`, up to null sets, its
preimage under `T` is invariant under `SX`.

```lean
section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {SX : ℝ → X → X} {SY : ℝ → Y → Y}
  {μ : Measure X} {T : X → Y}

theorem IsStationaryUnder.map' (hT : Measurable T) (hSX : ∀ s, Measurable (SX s))
    (hSY : ∀ s, Measurable (SY s)) (hTS : ∀ s x, T (SX s x) = SY s (T x))
    (hμ : IsStationaryUnder SX μ) : IsStationaryUnder SY (μ.map T) := fun s ↦ by
  rw [Measure.map_map (hSY s) hT, ← show T ∘ SX s = SY s ∘ T from funext (hTS s),
    ← Measure.map_map hT (hSX s), hμ s]

theorem IsErgodicUnder.map' (hT : Measurable T) (hSX : ∀ s, Measurable (SX s))
    (hSY : ∀ s, Measurable (SY s)) (hTS : ∀ s x, T (SX s x) = SY s (T x))
    (hμ : IsErgodicUnder SX μ) : IsErgodicUnder SY (μ.map T) := by
  refine ⟨hμ.1.map' hT hSX hSY hTS, fun A hA hinv ↦ ?_⟩
  rw [Measure.map_apply hT hA]
  refine hμ.2 _ (hT hA) fun s ↦ ?_
  rw [← Set.preimage_comp, show T ∘ SX s = SY s ∘ T from funext (hTS s)]
  exact (hT.quasiMeasurePreserving μ).preimage_ae_eq (hinv s)

end
```

### 3. The entropy of a block and the duration of its codeword

With `q(b) = exp (-C d(b))`, whose sum over the blocks of positive probability is at most `1`,
`log (q(b) / p(b)) ≤ q(b) / p(b) - 1` gives `H(p) - C ∑ p(b) d(b) ≤ ∑ q(b) - 1 ≤ 0`.

```lean
namespace ConstrainedChannel

variable {Q A : Type*} [Fintype Q] [Fintype A] [DecidableEq Q] {ch : ConstrainedChannel Q A}

theorem BlockCode.entropy_le_mul_meanDuration' {α : Type*} [Fintype α] {N : ℕ}
    {p : (Fin N → α) → ℝ} {C : ℝ} (hC : ch.HasCapacity C) (c : ch.BlockCode p)
    (hp : (∀ b, 0 ≤ p b) ∧ ∑ b, p b = 1) : entropy p ≤ C * c.meanDuration := by
  have hK := c.sum_exp_neg_mul_duration_le_one hC
  set q : (Fin N → α) → ℝ := fun b ↦ Real.exp (-(C * ch.duration (c.enc b)))
  have key : ∀ b, Real.negMulLog (p b) - C * (p b * ch.duration (c.enc b)) ≤
      (if 0 < p b then q b else 0) - p b := by
    intro b
    rcases (hp.1 b).eq_or_lt with h | h
    · simp [← h]
    · have := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (-(C * ch.duration (c.enc b)))) h)
      rw [Real.log_div (Real.exp_pos _).ne' h.ne', Real.log_exp] at this
      have h2 := mul_le_mul_of_nonneg_left this h.le
      rw [mul_sub, mul_sub, mul_div_cancel₀ _ h.ne'] at h2
      simp only [h, ite_true, Real.negMulLog, q]
      linarith
  have h := sum_le_sum fun b (_ : b ∈ univ) ↦ key b
  rw [sum_sub_distrib, sum_sub_distrib, hp.2, ← sum_filter, ← mul_sum] at h
  rw [entropy, BlockCode.meanDuration]
  linarith
```

### 4. The number of signals

A signal `w` of duration `T(w) ≤ T` has `x^(-T(w)) ≥ x^(-T)`, so the number of the signals from one
state is at most `x^T` times the sum of `x^(-T(w))` over them, which is bounded.

```lean
theorem exists_numSignals_le' {x : ℝ} (hx : 1 ≤ x) (h : (ch.durationMatrix x).perronRoot < 1) :
    ∃ K : ℝ, ∀ T, (ch.numSignals T : ℝ) ≤ K * x ^ T := by
  obtain ⟨K, -, hK⟩ := ch.exists_sum_rpow_neg_duration_le (by linarith) h
  have hx0 : 0 < x := by linarith
  have h1 : ∀ q T, (ch.numSignalsFrom q T : ℝ) ≤ K * x ^ T := fun q T ↦ by
    have hfin : {w : List A | ch.IsAllowedFrom q w ∧ ch.duration w ≤ T}.Finite :=
      (ch.finite_setOf_duration_le T).subset fun _ hw ↦ hw.2
    rw [numSignalsFrom, Set.ncard_eq_toFinset_card _ hfin,
      ← div_le_iff₀ (Real.rpow_pos_of_pos hx0 T), div_eq_mul_inv, ← Real.rpow_neg hx0.le,
      ← nsmul_eq_mul]
    refine (card_nsmul_le_sum _ _ _ fun w hw ↦ ?_).trans (hK q hfin.toFinset fun w hw ↦ ?_)
    · exact Real.rpow_le_rpow_of_exponent_le hx
        (neg_le_neg ((Set.Finite.mem_toFinset hfin).1 hw).2)
    · exact ((Set.Finite.mem_toFinset hfin).1 hw).1
  refine ⟨Fintype.card Q * K, fun T ↦ ?_⟩
  calc (ch.numSignals T : ℝ) ≤ ∑ q, (ch.numSignalsFrom q T : ℝ) := by
        exact_mod_cast ch.numSignals_le_sum T
    _ ≤ ∑ _q : Q, K * x ^ T := sum_le_sum fun q _ ↦ h1 q T
    _ = _ := by simp [mul_assoc]

end ConstrainedChannel
```

### 5. The entropy per letter of a unifilar source

Let `h(s, N)` be the entropy of `N` letters sent from the state `s`. The first letter and the state
after it give `h(s, N + 1) = H(pₛ) + ∑ₐ pₛ(a) h(next s a, N)`, so that `∑ₛ πₛ h(s, N) = N H` for a
stationary law `π`. The law of the blocks is the mixture, with the weights `πₛ`, of their laws from
each state, whose entropy is between the mean of the entropies and this mean plus `H(π)`.

```lean
namespace UnifilarSource

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] (src : UnifilarSource S A)

omit [Fintype S] [DecidableEq S] in
theorem entropy_probFrom_succ (s : S) (N : ℕ) :
    InformationTheory.entropy (fun w : Fin (N + 1) → A ↦ src.probFrom s (List.ofFn w)) =
      InformationTheory.entropy (src.prob s) + ∑ a, src.prob s a * InformationTheory.entropy
        fun w : Fin N → A ↦ src.probFrom (src.next s a) (List.ofFn w) := by
  simp only [InformationTheory.entropy, sum_block_cons, probFrom_cons, Real.negMulLog_mul,
    sum_add_distrib, ← sum_mul, ← mul_sum, sum_probFrom, one_mul]

theorem sum_entropy_probFrom {π : S → ℝ} (hπ : MarkovChain.IsStationary src.stateMatrix π)
    (N : ℕ) : ∑ s, π s * InformationTheory.entropy
      (fun w : Fin N → A ↦ src.probFrom s (List.ofFn w)) = N * src.entropy π := by
  induction N with
  | zero => simp [InformationTheory.entropy, probFrom]
  | succ N ih =>
    simp only [entropy_probFrom_succ, mul_add, sum_add_distrib]
    have hnext : ∀ s, ∑ a, src.prob s a * InformationTheory.entropy
        (fun w : Fin N → A ↦ src.probFrom (src.next s a) (List.ofFn w)) =
        ∑ t, src.stateMatrix s t * InformationTheory.entropy
          fun w : Fin N → A ↦ src.probFrom t (List.ofFn w) := fun s ↦
      src.sum_prob_mul_next s fun t ↦ InformationTheory.entropy
        fun w : Fin N → A ↦ src.probFrom t (List.ofFn w)
    simp only [hnext]
    have h : ∀ f : S → ℝ, ∑ s, π s * ∑ t, src.stateMatrix s t * f t = ∑ t, π t * f t :=
      fun f ↦ by
        simp only [mul_sum, ← mul_assoc]
        rw [sum_comm]
        simp only [← sum_mul]
        exact sum_congr rfl fun t _ ↦ by
          rw [show ∑ s, π s * src.stateMatrix s t = π t from congrFun hπ.2.2 t]
    rw [h, ih, entropy]
    push_cast
    ring

theorem blockEntropy_bounds {π : S → ℝ} (hπ : MarkovChain.IsStationary src.stateMatrix π) (N : ℕ) :
    N * src.entropy π ≤ InformationTheory.entropy (fun w : Fin N → A ↦ src.wordProb π w) ∧
      InformationTheory.entropy (fun w : Fin N → A ↦ src.wordProb π w) ≤
        N * src.entropy π + InformationTheory.entropy π := by
  rw [← src.sum_entropy_probFrom hπ N]
  exact entropy_mixture_bounds ⟨hπ.1, hπ.2.1⟩ fun s ↦
    ⟨fun w ↦ src.probFrom_nonneg s _, src.sum_probFrom s N⟩

theorem tendsto_blockEntropy' {π : S → ℝ} (hπ : MarkovChain.IsStationary src.stateMatrix π) :
    Tendsto (src.blockEntropy π) atTop (𝓝 (src.entropy π)) := by
  have h0 : Tendsto (fun N : ℕ ↦ src.entropy π + InformationTheory.entropy π / N) atTop
      (𝓝 (src.entropy π)) := by
    simpa using (tendsto_const_nhds (x := src.entropy π)).add
      (tendsto_const_div_atTop_nhds_zero_nat (InformationTheory.entropy π))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop 0] with N hN <;>
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  · rw [blockEntropy, le_div_iff₀ hN', mul_comm]
    exact (src.blockEntropy_bounds hπ N).1
  · rw [blockEntropy, div_le_iff₀ hN', add_mul, div_mul_cancel₀ _ hN'.ne', mul_comm]
    exact (src.blockEntropy_bounds hπ N).2

end UnifilarSource

end InformationTheory
```
