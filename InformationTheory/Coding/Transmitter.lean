module

public import InformationTheory.Constrained.SignalEntropy
public import InformationTheory.Coding.Transducer
public import InformationTheory.Constrained.Basic

/-! # Transmitters into a channel with constraints

A transmitter sends the messages of a source as signals of a channel with constraints. When the
blocks of `N` letters are sent as signals of mean duration `d_N`, it transmits at the average rate
`N / d_N` letters per unit of time.

Suppose that the entropy of a block per letter tends to `H > 0` as `N → ∞`, that the channel has the
capacity `C`, and that at most `K` blocks of positive probability are sent as the same signal, `K`
not depending on `N`. Then the rate cannot exceed `C / H` in the limit: for every `ε > 0`,
`N / d_N ≤ C / H + ε` for all large `N`, whatever the map of the blocks into signals. The signal
determines the block up to `K` possibilities, so its entropy is that of the block up to `log K`; and
a signal of mean duration `d` from a channel of capacity `C` has an entropy at most `C d + o(d)`
(Shannon 1948). For `K = 1` different blocks have different signals.

A finite-state transducer from the letters of the source to the symbols of the channel, started in a
state `σ₀`, sends for the first `N` letters a signal of mean duration
`ConstrainedChannel.meanOutputDuration`. If it is non-singular, the inverse transducer recovers all
but the last `D` letters, so at most `K = |α| ^ D` blocks are sent as the same signal, `α` being the
alphabet of the source.

## Main definitions

* `ConstrainedChannel.meanOutputDuration`

## Main results

* `ConstrainedChannel.exists_entropy_le_mul_add`: the entropy of a message is at most `y` times the
  mean duration of its signal, plus a constant, for `y > C`.
* `ConstrainedChannel.eventually_div_meanDuration_le`: the converse of the coding theorem for all
  maps of the blocks into signals.
* `ConstrainedChannel.eventually_div_meanOutputDuration_le`: the case of transducers.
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

/-- **The entropy of a message and the duration of its signal.** For a channel of capacity `C`,
`y > C` and a number `K`, there is a constant `L` such that, for all messages with a law `p` that
are sent as signals of the channel in such a way that at most `K` messages of positive probability
have the same signal, the entropy of the message is at most `y` times the mean duration of the
signal, plus `L`. -/
theorem exists_entropy_le_mul_add [Fintype A] {ch : ConstrainedChannel Q A} {C : ℝ}
    (hC : ch.HasCapacity C) (K : ℕ) {y : ℝ} (hy : C < y) :
    ∃ L : ℝ, ∀ {β : Type*} [Fintype β] (p : β → ℝ) (enc : β → List A),
      (∀ b, 0 ≤ p b) ∧ ∑ b, p b = 1 → (∀ b, 0 < p b → ch.IsAllowed (enc b)) →
        (∀ s, {b | 0 < p b ∧ enc b = s}.ncard ≤ K) →
          entropy p ≤ y * ∑ b, p b * ch.duration (enc b) + L := by
  classical
  obtain ⟨L, hL⟩ := exists_entropyMap_le hC hy
  refine ⟨L + Real.log K, fun p enc hp hallowed hcard ↦ ?_⟩
  have h1 := entropy_le_entropyMap_add_log hp enc hcard
  have h2 := hL p enc hp fun b hb ↦ hallowed b ((hp.1 b).lt_of_ne' hb)
  linarith

/-- **Converse of the coding theorem, for all maps into signals.** Let `p N` be the law of the
blocks of `N` letters, with an entropy per letter that tends to `H > 0`, and let the channel have
the capacity `C`. For every number `K`, every `ε > 0` and all large `N`, a map of the blocks into
signals of the channel that gives the same signal to at most `K` blocks of positive probability has
an average rate at most `C / H + ε`. -/
theorem eventually_div_meanDuration_le [Fintype A] [Fintype α] (ch : ConstrainedChannel Q A) {C : ℝ}
    (hC : ch.HasCapacity C) {p : (N : ℕ) → (Fin N → α) → ℝ}
    (hp : ∀ N, (∀ b, 0 ≤ p N b) ∧ ∑ b, p N b = 1) {H : ℝ}
    (hH : Tendsto (lawBlockEntropy p) atTop (𝓝 H)) (hHpos : 0 < H) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ enc : (Fin N → α) → List A,
      (∀ b, 0 < p N b → ch.IsAllowed (enc b)) →
        (∀ s, {b | 0 < p N b ∧ enc b = s}.ncard ≤ K) →
          (N : ℝ) / ∑ b, p N b * ch.duration (enc b) ≤ C / H + ε := by
  have hC0 := hC.nonneg
  have hεH := mul_pos hε hHpos
  -- a number `y` between `C` and `C + ε H = (C / H + ε) H`
  obtain ⟨y, hCy, hyH⟩ := exists_between (show C < (C / H + ε) * H by
    rw [add_mul, div_mul_cancel₀ _ hHpos.ne']
    linarith)
  obtain ⟨L, hL⟩ := exists_entropy_le_mul_add hC K hCy
  -- the entropy of a block per letter, less the constant
  have hG : Tendsto (fun N : ℕ ↦ lawBlockEntropy p N - L / N) atTop (𝓝 H) := by
    simpa using hH.sub (tendsto_const_div_atTop_nhds_zero_nat L)
  filter_upwards [eventually_ge_atTop 1, hG.eventually_const_lt hHpos,
    (hG.const_mul (C / H + ε)).eventually_const_lt hyH] with N hN hg hyg enc hallowed hcard
  have hN' : (0 : ℝ) < N := by positivity
  set d := ∑ b, p N b * ch.duration (enc b)
  set g := lawBlockEntropy p N - L / N with hgdef
  have h1 : N * g ≤ y * d := by
    have h2 := hL (p N) enc (hp N) hallowed hcard
    have h3 : N * g = entropy (p N) - L := by
      rw [hgdef, lawBlockEntropy]
      field_simp
    linarith
  have hd : 0 < d := pos_of_mul_pos_right ((mul_pos hN' hg).trans_le h1) (hC0.trans hCy.le)
  rw [div_le_iff₀ hd]
  refine le_of_mul_le_mul_right ?_ hg
  calc N * g ≤ y * d := h1
    _ ≤ (C / H + ε) * g * d := mul_le_mul_of_nonneg_right hyg.le hd.le
    _ = _ := by ring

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
  obtain ⟨D, hD⟩ := hT.exists_ncard_le
  filter_upwards [eventually_ge_atTop D, ch.eventually_div_meanDuration_le hC
    (WordSum.isProb_wordProb src ⟨hπ.1, hπ.2.1⟩) (src.tendsto_blockEntropy hπ) hH
    (Fintype.card α ^ D) hε] with N hN h
  exact h (fun w ↦ T.outputFrom σ₀ (List.ofFn w)) (fun w _ ↦ ⟨q₀, hallowed _⟩) fun s ↦
    (Set.ncard_le_ncard (fun _ hw ↦ And.right hw) (Set.toFinite _)).trans (hD σ₀ N hN s)

end ConstrainedChannel

end InformationTheory
