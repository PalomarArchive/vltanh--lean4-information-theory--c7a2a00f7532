module

public import InformationTheory.Channels.HiddenMarkovAEP
public import InformationTheory.Sources.FiniteState

/-! # The equipartition of finite-state sources

The letters of a finite-state source need not determine its states, so the probability of a
sequence of letters is a sum over the paths of states that produce it, and not a product of
transition probabilities. The equipartition holds all the same, with the entropy rate `H` in place
of the mean entropy of a letter: if every state can be reached from every state and the law of the
initial state is stationary, then for every `δ > 0` the probability of the sequences `w` of `N`
letters with `|log p(w)⁻¹ / N - H| ≥ δ` tends to zero. This is the theorem of Shannon (1948) and
McMillan (1953) for such a source.

The source is a hidden Markov kernel, and the property is `HMMKernel.isEquipartitioned_law`: the
probability of a sequence is compared with the product of the conditional probabilities of each
letter given the `k` letters before it, to which the law of large numbers applies. An irreducible
chain has only one stationary law.

## Main results

* `FiniteStateSource.isEquipartitioned_letterLaw`
* `FiniteStateSource.tendsto_log_numToAccumulate`: the number of sequences that must be taken, in
  order of decreasing probability, to accumulate a given probability.
-/

@[expose] public section

open Filter Topology Finset

namespace InformationTheory

namespace FiniteStateSource

variable {S E L : Type*} [Fintype S] [Fintype E] [Fintype L] [DecidableEq S] [DecidableEq L]

/-- **The equipartition of a finite-state source.** For an irreducible chain of states with
stationary law `μ`, and `H` the limit of the entropy per letter, the sequences of letters are
equipartitioned at `H`. -/
theorem isEquipartitioned_letterLaw (F : FiniteStateSource S E L)
    (hirr : F.stateMatrix.IsIrreducible) {μ : S → ℝ}
    (hμ : MarkovChain.IsStationary F.stateMatrix μ) {H : ℝ}
    (hH : Tendsto (F.blockEntropy μ) atTop (𝓝 H)) :
    IsEquipartitioned (fun N (w : Fin N → L) ↦ F.letterLaw μ w) H := by
  have hmat := F.hmmKernel_stateMatrix
  have hK : ∀ N, (fun w : Fin N → L ↦ F.letterLaw μ w) = F.hmmKernel.law μ N := fun N ↦
    funext fun w ↦ F.letterLaw_eq_law μ w
  -- the source produces some letter
  have hL : Nonempty L := by
    obtain ⟨s, -, -⟩ := exists_ne_zero_of_sum_ne_zero (hμ.2.1.trans_ne one_ne_zero)
    obtain ⟨e, -, -⟩ := exists_ne_zero_of_sum_ne_zero ((F.sum_prob s).trans_ne one_ne_zero)
    exact ⟨F.label e⟩
  have hstoch : F.stateMatrix ∈ Matrix.rowStochastic ℝ S :=
    hmat ▸ F.hmmKernel.stateMatrix_mem_rowStochastic
  simp only [hK]
  refine F.hmmKernel.isEquipartitioned_law (π := μ) ⟨hμ.1, hμ.2.1⟩ (hmat.symm ▸ hμ)
    (fun ν hν ↦ (hmat ▸ hν.1 : MarkovChain.IsStationary F.stateMatrix ν).eq_of_isIrreducible
      hstoch hirr hμ) (hH.congr fun N ↦ ?_)
  rw [← F.lawBlockEntropy_letterLaw, lawBlockEntropy, hK]

/-- **The number of probable sequences.** For an irreducible chain of states with stationary law
`μ`, `H` the limit of the entropy per letter and `0 < q < 1`, let `n_N(q)` be the number of
sequences of `N` letters that must be taken, in order of decreasing probability, to accumulate the
probability `q`. Then `log n_N(q) / N` tends to `H`. -/
theorem tendsto_log_numToAccumulate (F : FiniteStateSource S E L)
    (hirr : F.stateMatrix.IsIrreducible) {μ : S → ℝ}
    (hμ : MarkovChain.IsStationary F.stateMatrix μ) {H : ℝ}
    (hH : Tendsto (F.blockEntropy μ) atTop (𝓝 H)) {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (e : (N : ℕ) → Fin (Fintype.card (Fin N → L)) ≃ (Fin N → L))
    (he : ∀ N, Antitone ((fun w : Fin N → L ↦ F.letterLaw μ w) ∘ e N)) :
    Tendsto (fun N : ℕ ↦
        Real.log (numToAccumulate (fun w : Fin N → L ↦ F.letterLaw μ w) (e N) q) / N)
      atTop (𝓝 H) :=
  have h := F.isStationaryLaw_letterLaw hμ
  (F.isEquipartitioned_letterLaw hirr hμ hH).tendsto_log_numToAccumulate h.nonneg h.sum_eq_one
    hq₀ hq₁ e he

end FiniteStateSource

end InformationTheory
