module

public import InformationTheory.Constrained.SignalEntropy
public import InformationTheory.Coding.Transducer
public import InformationTheory.Constrained.Basic

/-! # Transmitters into a channel with constraints

A transmitter is a finite-state transducer from the letters of a source to the symbols of a channel
with constraints, started in a state `σ₀`, whose output may always be sent from a state `q₀` of the
channel. For the first `N` letters of the source it sends a signal of mean duration `d_N`
(`ConstrainedChannel.meanOutputDuration`), so that it transmits at the average rate `N / d_N`
letters per unit of time.

If the transmitter is non-singular, its rate cannot exceed `C / H` in the limit: for every `ε > 0`,
`N / d_N ≤ C / H + ε` for all large `N`. The output of `N` letters determines all but a bounded
number of them, so its entropy is at least `(N - D) H`; and a signal of mean duration `d` from a
channel of capacity `C` has an entropy at most `C d + o(d)` (Shannon 1948).

## Main definitions

* `ConstrainedChannel.meanOutputDuration`

## Main results

* `ConstrainedChannel.eventually_div_meanOutputDuration_le`
-/

@[expose] public section

open Filter Topology Finset

namespace InformationTheory

namespace ConstrainedChannel

variable {Q A α S Qt : Type*}

/-- The mean duration of the signal that the transducer `T`, started in `σ₀`, sends for the first
`N` letters of the source `src`, with the law `π` of the initial state of the source. -/
noncomputable def meanOutputDuration [Fintype α] [Fintype S] (ch : ConstrainedChannel Q A)
    (src : UnifilarSource S α) (π : S → ℝ) (T : Transducer α A Qt) (σ₀ : Qt) (N : ℕ) : ℝ :=
  ∑ w : Fin N → α, src.wordProb π w * ch.duration (T.outputFrom σ₀ (List.ofFn w))

/-- **Converse of the coding theorem, for transmitters.** For a unifilar source with stationary law
`π` and entropy `H > 0`, a channel of capacity `C`, and a non-singular finite-state transmitter
whose output may always be sent from the state `q₀`, the average rate `N / d_N` is eventually at
most `C / H + ε`, for every `ε > 0`. -/
theorem eventually_div_meanOutputDuration_le [Fintype Q] [Fintype A] [DecidableEq Q] [Fintype α]
    [Fintype S] [DecidableEq S] [Fintype Qt] (ch : ConstrainedChannel Q A) {C : ℝ}
    (hC : ch.HasCapacity C) (src : UnifilarSource S α) {π : S → ℝ}
    (hπ : MarkovChain.IsStationary src.stateMatrix π) (hH : 0 < src.entropy π)
    (T : Transducer α A Qt) (hT : T.IsNonsingular) (σ₀ : Qt) (q₀ : Q)
    (hallowed : ∀ w : List α, ch.IsAllowedFrom q₀ (T.outputFrom σ₀ w)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) / ch.meanOutputDuration src π T σ₀ N ≤ C / src.entropy π + ε := by
  classical
  set H := src.entropy π
  have hπ' : (∀ s, 0 ≤ π s) ∧ ∑ s, π s = 1 := ⟨hπ.1, hπ.2.1⟩
  have hC0 := hC.nonneg
  set y := C + ε * H / 2
  have hy : 0 < y := by positivity
  obtain ⟨K₁, hK₁⟩ := hT.exists_entropyMap_le
  obtain ⟨K₂, hK₂⟩ := exists_entropyMap_le hC (show C < y by
    have := mul_pos hε hH
    simp only [y]
    linarith)
  -- the entropy of the input of the channel is that of the source, and is at most `y` per second
  have key : ∀ N : ℕ, 1 ≤ N → N * H ≤ y * ch.meanOutputDuration src π T σ₀ N + (K₁ + K₂) := by
    intro N hN
    have hp := WordSum.isProb_wordProb src hπ' N
    have h1 := hK₁ _ hp (fun _ ↦ σ₀) id
    have h2 := hK₂ (fun w : Fin N → α ↦ src.wordProb π w)
      (fun w ↦ T.outputFrom σ₀ (List.ofFn w)) hp fun w _ ↦ ⟨q₀, hallowed _⟩
    rw [entropyMap.of_id, WordSum.entropy_wordProb src hπ'] at h1
    have h3 := mul_le_mul_of_nonneg_left (src.entropy_le_blockEntropy hπ hN)
      (Nat.cast_nonneg (α := ℝ) N)
    simp only [id_eq] at h1
    rw [meanOutputDuration]
    linarith
  set K := max (K₁ + K₂) 0
  have hK0 : 0 ≤ K := le_max_right _ _
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually_gt_atTop
    ((K + K * y / (ε * H / 2)) / H)] with N hN hlarge
  have h1 := (key N hN).trans (add_le_add_right (le_max_left (K₁ + K₂) 0) _)
  rw [div_lt_iff₀ hH] at hlarge
  set d := ch.meanOutputDuration src π T σ₀ N
  have h2 : K * y / (ε * H / 2) < y * d := by linarith
  have h3 : K < ε * H / 2 * d := by
    rw [div_lt_iff₀ (by positivity)] at h2
    nlinarith
  have hd : 0 < d := pos_of_mul_pos_right (hK0.trans_lt h3) (by positivity)
  rw [div_le_iff₀ hd]
  have h4 : (C / H + ε) * d * H = C * d + ε * H * d := by field_simp
  refine le_of_mul_le_mul_right ?_ hH
  rw [h4]
  simp only [y] at h1
  linarith

end ConstrainedChannel

end InformationTheory
