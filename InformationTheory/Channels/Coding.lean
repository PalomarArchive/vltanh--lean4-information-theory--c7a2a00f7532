module

public import InformationTheory.Channels.BlockSource
public import InformationTheory.Channels.CodingBlockCode
public import InformationTheory.Channels.Fano
public import InformationTheory.Channels.SourceChannel
public import InformationTheory.Channels.Memoryless
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Coding for a noisy channel

A finite-state source of letters `A`, with letters on its lines, is sent over a finite-state channel
with inputs `X` and outputs `Y`. The channel sends one symbol per unit of time and the source
produces `r > 0` letters per unit of time, so that a source of entropy `H` per letter has the
entropy `r H` per unit of time. A block code sends each block of `k` letters as a block of `n`
inputs (`enc`) and decodes each block of `n` outputs into a block of `k` letters (`dec`); it keeps
up with the source when `r n ≤ k`. The message is sent as `b` successive blocks, the source starting
with the law `μ` of its state and the channel in the state `α`, or with the law `ρ` of its state.
The frequency of errors is the expected fraction of the `b k` letters decoded wrongly; the
equivocation is the conditional entropy of the `b k` letters of the message when the received signal
is known, per letter, and `r` times it per unit of time.

The capacity `C` of the channel from the law `ρ` of its initial state is the maximum of the rate of
transmission over all sources (`FiniteStateChannel.IsCapacityFromAll`). When it is approached by
sources whose joint process with the channel is ergodic
(`FiniteStateChannel.HasNearCapacitySources`), an ergodic source of entropy `H` per letter is sent,
by block codes of long duration, with a frequency of errors and an equivocation as small as desired
if `r H ≤ C`, and with an equivocation per unit of time below `r H - C + ε` if `r H > C`. For every
channel and every block code, the equivocation per unit of time of a long message is at least
`r H - C`: the code applied to the source makes a finite-state source, whose rate of transmission is
at most `C`. These are Shannon's fundamental theorem for a discrete channel with noise (1948). For
an indecomposable channel the capacity over all sources is that over the stationary unifilar
sources, it is approached by ergodic sources, and the codes can be taken good from every initial
state and for every number of blocks (Blackwell, Breiman and Thomasian 1958; Gallager, *Information
Theory and Reliable Communication*, 1968, Sections 4.6 and 5.9). For a memoryless channel the
equivocation per unit of time is at least `r H - C` for every number of blocks, since `n` uses of
the channel carry at most `n C`.

The codes of the proof associate the messages at random with input blocks chosen independently with
the law of a source of rate close to `C`; the receiver selects the message of largest probability of
having produced the received block (`FiniteStateChannel.codebookErrorProbFrom`). Almost all such
associations have a small probability of error. The largest number `N(n, q)` of input blocks that
can be used with equal probabilities and a probability of error at most `q` satisfies
`liminf log N(n, q) / n ≥ C`.

A correction scheme serves an observer who sees both the inputs `x` and the outputs `y` of the
first `n` symbols of a source feeding a channel, and sends one of the `N(n)` signals of a noiseless
correction channel, `log N(n) / n → C'`, to a device that sees `y` and outputs the corrected input.
When the joint process is ergodic, the frequency of the remaining errors can be made as small as
desired if `0 < C'` and `C' ≥ H_y(x)`; for every channel, it cannot if `C' < H_y(x)` (Shannon
1948).

## Main definitions

* `FiniteStateChannel.mixBlockProb`, `FiniteStateChannel.codebookErrorProbFrom`,
  `FiniteStateChannel.maxReliableSignalsFrom`
* `FiniteStateChannel.correctionErrorFreq`

## Main results

* `BlockCode.eventually_exists_errorFreqFrom_lt`, `BlockCode.eventually_exists_equivocationFrom_lt`,
  `BlockCode.le_liminf_equivocationFrom`: the fundamental theorem.
* `BlockCode.exists_errorFreq_lt`, `BlockCode.exists_equivocation_lt`,
  `BlockCode.le_liminf_equivocation`: the fundamental theorem for indecomposable channels.
* `BlockCode.le_equivocation_of_memoryless`: the converse for memoryless channels.
* `FiniteStateChannel.tendsto_sum_codebookErrorProbFrom`: almost all random codes are good.
* `FiniteStateChannel.le_liminf_log_maxReliableSignalsFrom`
* `FiniteStateChannel.exists_correctionErrorFreq_lt`,
  `FiniteStateChannel.le_correctionErrorFreq`: correction of the errors.
-/

@[expose] public section

open Filter Topology Finset

namespace InformationTheory

namespace FiniteStateChannel

variable {Q X Y : Type*} [Fintype Q] [Fintype X] [Fintype Y]

/-- The probability that the channel, its initial state having the law `ρ`, receives the block `x`
as the block `y`. -/
noncomputable def mixBlockProb (ch : FiniteStateChannel Q X Y) (ρ : Q → ℝ) {n : ℕ}
    (x : Fin n → X) (y : Fin n → Y) : ℝ :=
  ∑ α, ρ α * ch.blockProb α x y

/-- The probability that the receiver that selects the most probable cause errs, the `M` messages
of the code `c` being sent with equal probabilities and the initial state of the channel having the
law `ρ`. -/
noncomputable def codebookErrorProbFrom (ch : FiniteStateChannel Q X Y) (ρ : Q → ℝ) {M n : ℕ}
    (c : Fin M → Fin n → X) : ℝ :=
  codeError (fun x y ↦ ch.mixBlockProb ρ x y) c

variable [DecidableEq X]

/-- `g` decodes the set `S` of input blocks by maximum likelihood, the initial state of the channel
having the law `ρ`: from the received block `y` it selects a block of `S` of largest probability of
producing `y`, the most probable cause when the blocks of `S` are equally probable. -/
def IsMLDecoderFrom (ch : FiniteStateChannel Q X Y) (ρ : Q → ℝ) {n : ℕ}
    (S : Finset (Fin n → X)) (g : (Fin n → Y) → Fin n → X) : Prop :=
  ∀ y, g y ∈ S ∧ ∀ x ∈ S, ch.mixBlockProb ρ x y ≤ ch.mixBlockProb ρ (g y) y

/-- The probability that `g` decodes wrongly, the blocks of `S` being sent with equal probabilities
and the initial state of the channel having the law `ρ`. -/
noncomputable def decodingErrorProbFrom (ch : FiniteStateChannel Q X Y) (ρ : Q → ℝ) {n : ℕ}
    (S : Finset (Fin n → X)) (g : (Fin n → Y) → Fin n → X) : ℝ :=
  1 - (∑ x ∈ S, ∑ y with g y = x, ch.mixBlockProb ρ x y) / S.card

/-- `N(n, q)`: the largest number of input blocks of length `n` that can be used with equal
probabilities, decoded by maximum likelihood, with a probability of incorrect decoding at most
`q`, the initial state of the channel having the law `ρ`. -/
noncomputable def maxReliableSignalsFrom (ch : FiniteStateChannel Q X Y) (ρ : Q → ℝ) (n : ℕ)
    (q : ℝ) : ℕ :=
  sSup {m | ∃ (S : Finset (Fin n → X)) (g : (Fin n → Y) → Fin n → X),
    S.card = m ∧ ch.IsMLDecoderFrom ρ S g ∧ ch.decodingErrorProbFrom ρ S g ≤ q}

end FiniteStateChannel

namespace BlockCode

variable {S E Q A X Y : Type*} [Fintype S] [Fintype E] [Fintype Q] [Fintype A] [Fintype X]
  [Fintype Y] [DecidableEq S] [DecidableEq A] {k n : ℕ}

variable [DecidableEq Q] [DecidableEq X] (ch : FiniteStateChannel Q X Y)
  (F : FiniteStateSource S E A)

/-- **The fundamental theorem, `r H ≤ C`.** Let the capacity `C` of the channel from the law `ρ` of
its initial state be approached by sources whose joint process with the channel is ergodic. For an
ergodic finite-state source of entropy `H` per letter, with stationary law `μ`, producing `r > 0`
letters per symbol of the channel, if `r H ≤ C` then for every `ε > 0` and every long enough
duration `n` there is a block code from `k` letters to `n` symbols, `r n ≤ k < r n + 1`, whose
frequency of errors and equivocation per unit of time are below `ε`. -/
theorem eventually_exists_errorFreqFrom_lt {ρ : Q → ℝ} (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1)
    {C : ℝ} (hC : ch.IsCapacityFromAll ρ C) (hgood : ch.HasNearCapacitySources ρ C)
    (hF : F.stateMatrix.IsIrreducible ∧ F.stateMatrix.IsCircuitGcd 1) {μ : S → ℝ}
    (hμ : MarkovChain.IsStationary F.stateMatrix μ) {H : ℝ}
    (hH : Tendsto (F.blockEntropy μ) atTop (𝓝 H)) {r : ℝ} (hr : 0 < r) (hrH : r * H ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, r * n ≤ k ∧ (k : ℝ) < r * n + 1 ∧ ∃ c : BlockCode A X Y k n,
      c.errorFreqFrom ch F μ ρ 1 < ε ∧ r * c.equivocationFrom ch F μ ρ 1 < ε := by
  sorry

/-- **The fundamental theorem, `r H > C`.** Under the hypotheses of
`eventually_exists_errorFreqFrom_lt`, if `r H > C`, then for every `ε > 0` and every long enough
duration `n` there is a block code from `k` letters to `n` symbols, `r n ≤ k < r n + 1`, whose
equivocation per unit of time is below `r H - C + ε`. -/
theorem eventually_exists_equivocationFrom_lt {ρ : Q → ℝ} (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1)
    {C : ℝ} (hC : ch.IsCapacityFromAll ρ C) (hgood : ch.HasNearCapacitySources ρ C)
    (hF : F.stateMatrix.IsIrreducible ∧ F.stateMatrix.IsCircuitGcd 1) {μ : S → ℝ}
    (hμ : MarkovChain.IsStationary F.stateMatrix μ) {H : ℝ}
    (hH : Tendsto (F.blockEntropy μ) atTop (𝓝 H)) {r : ℝ} (hr : 0 < r) (hrH : C < r * H)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, r * n ≤ k ∧ (k : ℝ) < r * n + 1 ∧ ∃ c : BlockCode A X Y k n,
      r * c.equivocationFrom ch F μ ρ 1 < r * H - C + ε := by
  sorry

/-- **The converse.** For every channel of capacity `C` from the law `ρ` of its initial state, every
source of entropy `H` per letter with stationary law `μ`, producing `r > 0` letters per symbol, and
every block code from `k` letters to `n ≥ 1` symbols with `r n ≤ k`, the equivocation per unit of
time of the code over `b` blocks is, in the limit of long messages, at least `r H - C`. -/
theorem le_liminf_equivocationFrom {ρ : Q → ℝ} (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) {C : ℝ}
    (hC : ch.IsCapacityFromAll ρ C) {μ : S → ℝ} (hμ : MarkovChain.IsStationary F.stateMatrix μ)
    {H : ℝ} (hH : Tendsto (F.blockEntropy μ) atTop (𝓝 H)) {r : ℝ} (hr : 0 < r) {k n : ℕ}
    (c : BlockCode A X Y k n) (hn : 0 < n) (hkn : r * n ≤ k) :
    r * H - C ≤ r * liminf (fun b : ℕ ↦ c.equivocationFrom ch F μ ρ b) atTop := by
  classical
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hnr : (0 : ℝ) < (n' + 1 : ℕ) := by positivity
  have hk : (0 : ℝ) < k := lt_of_lt_of_le (mul_pos hr hnr) hkn
  have hlaw := fun N ↦ F.hmmKernel.law_isProb (μ := μ) ⟨hμ.1, hμ.2.1⟩ N
  simp_rw [← F.letterLaw_eq_law] at hlaw
  -- the code applied to the source makes a finite-state source `G` of inputs of the channel
  set M := F.encodeKernel c.enc
  set G := M.unblock.toSource
  set μG := M.unblockInit μ
  have hμG := M.unblockInit_isProb ⟨hμ.1, hμ.2.1⟩
  -- its rates of transmission are at most `C` in the limit
  set I : ℕ → ℝ := fun N ↦ mutualInfo (ch.jointLawFS G μG ρ N) / N with hIdef
  have hp := fun N ↦ ch.jointLawFS_isProb G hμG hρ N
  have hI0 : ∀ N, 0 ≤ I N := fun N ↦ div_nonneg (mutualInfo_nonneg (hp N)) (Nat.cast_nonneg _)
  have hbdd : IsBoundedUnder (· ≤ ·) atTop I :=
    isBoundedUnder_of ⟨_, fun N ↦ FiniteStateChannel.mutualInfo_div_le_log_card (hp N)⟩
  have hlimsup : limsup I atTop ≤ C := hC.1 (ch.limsup_mem_ratesAll G hμG ρ)
  have hC0 : 0 ≤ C :=
    (le_limsup_of_frequently_le (Frequently.of_forall hI0) hbdd).trans hlimsup
  -- over `b` blocks the equivocation is the entropy of the message less the rate of transmission
  have hkey : ∀ b : ℕ, 0 < b → (b * k : ℝ) * H - (b * (n' + 1) : ℕ) * I (b * (n' + 1)) ≤
      condEntropy (swapDist fun wy ↦ ∑ α, ρ α * c.messageLaw ch F μ α b wy) := by
    intro b hb
    set P : (Fin b → Fin k → A) → ℝ := fun w ↦ F.letterLaw μ (flattenBlocks w) with hP
    have hPp : (∀ w, 0 ≤ P w) ∧ ∑ w, P w = 1 :=
      ⟨fun w ↦ (hlaw _).1 _, by
        rw [hP, sum_comp_flattenBlocks (fun x ↦ F.letterLaw μ x)]; exact (hlaw _).2⟩
    set K : (Fin (b * (n' + 1)) → X) → (Fin b → Fin (n' + 1) → Y) → ℝ :=
      fun x y ↦ ∑ α, ρ α * ch.blockProb α x (flattenBlocks y) with hK
    have hK0 : ∀ x y, 0 ≤ K x y := fun x y ↦
      sum_nonneg fun α _ ↦ mul_nonneg (hρ.1 α) (ch.blockProb_nonneg _ _ _)
    have hK1 : ∀ x, ∑ y, K x y = 1 := fun x ↦ by
      calc ∑ y, K x y = ∑ α, ρ α * ∑ y, ch.blockProb α x (flattenBlocks y) := by
            simp only [hK, mul_sum]; exact Finset.sum_comm
        _ = ∑ α, ρ α := sum_congr rfl fun α _ ↦ by
            rw [sum_comp_flattenBlocks (fun y ↦ ch.blockProb α x y), ch.sum_blockProb, mul_one]
        _ = 1 := hρ.2
    set φ : (Fin b → Fin k → A) → Fin (b * (n' + 1)) → X :=
      fun w ↦ flattenBlocks fun j ↦ c.enc (w j) with hφ
    have hmsg : (fun wy ↦ ∑ α, ρ α * c.messageLaw ch F μ α b wy) =
        fun wy ↦ P wy.1 * K (φ wy.1) wy.2 := by
      funext wy
      simp only [messageLaw, hP, hK, hφ, mul_sum]
      exact sum_congr rfl fun α _ ↦ by ring
    rw [hmsg, condEntropy_swap_channel hPp φ hK0 hK1]
    -- the law of the inputs is that of the first `b (n' + 1)` letters of `G`
    have hPx : ∀ x, (∑ w with φ w = x, P w) = G.letterLaw μG x := fun x ↦ by
      obtain ⟨y, rfl⟩ := (flattenEquiv X b (n' + 1)).surjective x
      have hfil : ∀ w, φ w = flattenEquiv X b (n' + 1) y ↔ ∀ j, c.enc (w j) = y j := fun w ↦ by
        change flattenBlocks (fun j ↦ c.enc (w j)) = _ ↔ _
        rw [← flattenEquiv_apply, Equiv.apply_eq_iff_eq, funext_iff]
      simp_rw [hfil]
      rw [flattenEquiv_apply, HMMKernel.letterLaw_toSource, HMMKernel.law_unblock,
        FiniteStateSource.law_encodeKernel]
    have hq : (fun xy : (Fin (b * (n' + 1)) → X) × (Fin b → Fin (n' + 1) → Y) ↦
        (∑ w with φ w = xy.1, P w) * K xy.1 xy.2) =
        fun xy ↦ ch.jointLawFS G μG ρ (b * (n' + 1)) (xy.1, flattenEquiv Y b (n' + 1) xy.2) := by
      funext xy
      rw [hPx, FiniteStateChannel.jointLawFS, flattenEquiv_apply]
    rw [hq, mutualInfo_comp_equiv_snd _ (hp _).1]
    have hN : ((b * (n' + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    have hIN : ((b * (n' + 1) : ℕ) : ℝ) * I (b * (n' + 1)) =
        mutualInfo (ch.jointLawFS G μG ρ (b * (n' + 1))) := by
      rw [hIdef]
      field_simp
    have hH' : ((b * k : ℕ) : ℝ) * H ≤ entropy P := by
      rw [hP, entropy_comp_flattenBlocks (fun x ↦ F.letterLaw μ x)]
      exact F.mul_le_entropy_letterLaw hμ hH (b * k)
    push_cast at hH'
    rw [hIN]
    linarith
  have hle := c.equivocationFrom_le_log_card ch F ⟨hμ.1, hμ.2.1⟩ hρ
  -- the bound in the limit
  have hlim : ∀ ε > 0, H - (n' + 1 : ℕ) / k * (C + ε) ≤
      liminf (fun b : ℕ ↦ c.equivocationFrom ch F μ ρ b) atTop := by
    intro ε hε
    have hev : ∀ᶠ N in atTop, I N < C + ε :=
      eventually_lt_of_limsup_lt (by linarith) hbdd
    have hmul : Tendsto (fun b : ℕ ↦ b * (n' + 1)) atTop atTop :=
      tendsto_atTop_mono (fun b ↦ Nat.le_mul_of_pos_right b (Nat.succ_pos n')) tendsto_id
    refine le_liminf_of_le (isCoboundedUnder_ge_of_le atTop hle) ?_
    filter_upwards [hmul.eventually hev, eventually_gt_atTop 0] with b hb hb0
    have h1 := hkey b hb0
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb0
    rw [equivocationFrom, le_div_iff₀ (by positivity)]
    have h2 : ((b * (n' + 1) : ℕ) : ℝ) * I (b * (n' + 1)) ≤ ((b * (n' + 1) : ℕ) : ℝ) * (C + ε) :=
      mul_le_mul_of_nonneg_left hb.le (by positivity)
    have h3 : (H - (n' + 1 : ℕ) / k * (C + ε)) * (b * k) =
        (b * k : ℝ) * H - ((b * (n' + 1) : ℕ) : ℝ) * (C + ε) := by
      push_cast
      field_simp
    rw [h3]
    linarith
  -- with `r (n' + 1) ≤ k`
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h := mul_le_mul_of_nonneg_left (hlim ε hε) hr.le
  rw [mul_sub] at h
  have hrk : r * (n' + 1 : ℕ) / k ≤ 1 := by rw [div_le_one hk]; exact hkn
  have h4 : r * ((n' + 1 : ℕ) / k * (C + ε)) ≤ C + ε := by
    rw [← mul_assoc, mul_div_assoc', ]
    calc r * (n' + 1 : ℕ) / k * (C + ε) ≤ 1 * (C + ε) :=
          mul_le_mul_of_nonneg_right hrk (by linarith)
      _ = C + ε := one_mul _
  linarith

/-- **The fundamental theorem for an indecomposable channel, `r H ≤ C`.** For an indecomposable
channel of capacity `C` over the stationary unifilar sources, and an ergodic finite-state source of
entropy `H` per letter producing `r > 0` letters per symbol, if `r H ≤ C` then for every `ε > 0`
there is a block code from `k` letters to `n ≥ 1` symbols, `r n ≤ k < r n + 1`, whose frequency of
errors and equivocation per unit of time are below `ε`, whatever the initial state of the channel
and the number of blocks. -/
theorem exists_errorFreq_lt (hch : ch.IsIndecomposable) {ρ : Q → ℝ}
    (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) {C : ℝ} (hC : ch.IsCapacityFrom ρ C)
    (hF : F.stateMatrix.IsIrreducible ∧ F.stateMatrix.IsCircuitGcd 1) {μ : S → ℝ}
    (hμ : MarkovChain.IsStationary F.stateMatrix μ) {H : ℝ}
    (hH : Tendsto (F.blockEntropy μ) atTop (𝓝 H)) {r : ℝ} (hr : 0 < r) (hrH : r * H ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k n : ℕ, 0 < n ∧ r * n ≤ k ∧ (k : ℝ) < r * n + 1 ∧ ∃ c : BlockCode A X Y k n,
      ∀ (α : Q) (b : ℕ), c.errorFreq ch F μ α b < ε ∧ r * c.equivocation ch F μ α b < ε := by
  sorry

/-- **The fundamental theorem for an indecomposable channel, `r H > C`.** Under the hypotheses of
`exists_errorFreq_lt`, if `r H > C`, then for every `ε > 0` there is a block code from `k` letters
to `n ≥ 1` symbols, `r n ≤ k < r n + 1`, whose equivocation per unit of time is below
`r H - C + ε`, whatever the initial state of the channel and the number of blocks. -/
theorem exists_equivocation_lt (hch : ch.IsIndecomposable) {ρ : Q → ℝ}
    (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) {C : ℝ} (hC : ch.IsCapacityFrom ρ C)
    (hF : F.stateMatrix.IsIrreducible ∧ F.stateMatrix.IsCircuitGcd 1) {μ : S → ℝ}
    (hμ : MarkovChain.IsStationary F.stateMatrix μ) {H : ℝ}
    (hH : Tendsto (F.blockEntropy μ) atTop (𝓝 H)) {r : ℝ} (hr : 0 < r) (hrH : C < r * H)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k n : ℕ, 0 < n ∧ r * n ≤ k ∧ (k : ℝ) < r * n + 1 ∧ ∃ c : BlockCode A X Y k n,
      ∀ (α : Q) (b : ℕ), r * c.equivocation ch F μ α b < r * H - C + ε := by
  sorry

/-- **The converse for an indecomposable channel.** For an indecomposable channel of capacity `C`
over the stationary unifilar sources, every block code from `k` letters to `n ≥ 1` symbols with
`r n ≤ k` has, from every initial state of the channel, an equivocation per unit of time at least
`r H - C` in the limit of long messages. -/
theorem le_liminf_equivocation (hch : ch.IsIndecomposable) {ρ : Q → ℝ}
    (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) {C : ℝ} (hC : ch.IsCapacityFrom ρ C) {μ : S → ℝ}
    (hμ : MarkovChain.IsStationary F.stateMatrix μ) {H : ℝ}
    (hH : Tendsto (F.blockEntropy μ) atTop (𝓝 H)) {r : ℝ} (hr : 0 < r) {k n : ℕ}
    (c : BlockCode A X Y k n) (hn : 0 < n) (hkn : r * n ≤ k) (α : Q) :
    r * H - C ≤ r * liminf (fun b : ℕ ↦ c.equivocation ch F μ α b) atTop := by
  set δ : Q → ℝ := fun β ↦ if β = α then 1 else 0 with hδdef
  have hδ : (∀ β, 0 ≤ δ β) ∧ ∑ β, δ β = 1 :=
    ⟨fun β ↦ by simp only [hδdef]; split_ifs <;> norm_num, by simp [hδdef]⟩
  have hCδ := (FiniteStateChannel.IsIndecomposable.isCapacityFrom_iff ch hch hρ hδ).1 hC
  have hCA := (FiniteStateChannel.IsIndecomposable.isCapacityFromAll_iff ch hch hδ).2 hCδ
  have heq : ∀ b, c.equivocation ch F μ α b = c.equivocationFrom ch F μ δ b := fun b ↦ by
    simp [equivocation, equivocationFrom, hδdef]
  simp_rw [heq]
  exact le_liminf_equivocationFrom ch F hδ hCA hμ hH hr c hn hkn

/-- **The converse for a memoryless channel.** For a memoryless channel of capacity `C` and a source
of entropy `H` per letter with stationary law `μ`, producing `r > 0` letters per symbol, every block
code from `k` letters to `n ≥ 1` symbols with `r n ≤ k` has an equivocation per unit of time at
least `r H - C`, over any number `b ≥ 1` of blocks: `b n` uses of the channel carry at most
`b n C`. -/
theorem le_equivocation_of_memoryless (ch : MemorylessChannel X Y) {C : ℝ}
    (hC : ch.toFiniteStateChannel.IsCapacityFrom (fun _ ↦ 1) C) {μ : S → ℝ}
    (hμ : MarkovChain.IsStationary F.stateMatrix μ) {H : ℝ}
    (hH : Tendsto (F.blockEntropy μ) atTop (𝓝 H)) {r : ℝ} (hr : 0 < r) {k n : ℕ}
    (c : BlockCode A X Y k n) (hkn : r * n ≤ k) (hn : 0 < n) {b : ℕ} (hb : 0 < b) :
    r * H - C ≤ r * c.equivocation ch.toFiniteStateChannel F μ () b := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (0 : ℝ) < k := lt_of_lt_of_le (mul_pos hr hn') hkn
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hlaw := fun N ↦ F.hmmKernel.law_isProb (μ := μ) ⟨hμ.1, hμ.2.1⟩ N
  simp_rw [← F.letterLaw_eq_law] at hlaw
  -- the inputs are not empty, so the channel has a capacity attained by a law of its input
  haveI : Nonempty A := by
    by_contra hA
    rw [not_nonempty_iff] at hA
    have := (hlaw 1).2
    simp at this
  haveI : Nonempty X := ⟨c.enc (fun _ ↦ Classical.arbitrary A) ⟨0, hn⟩⟩
  have hgr := (ch.isCapacityFrom_iff_isGreatest).1 hC
  obtain ⟨P₀, hP₀, hP₁, hP₀C⟩ := hgr.1
  have hC0 : 0 ≤ C := by
    rw [hP₀C, MemorylessChannel.mutualInfoOf]
    refine mutualInfo_nonneg ⟨fun ij ↦ mul_nonneg (hP₀ _) (ch.prob_nonneg _ _), ?_⟩
    simp [MemorylessChannel.jointOf, Fintype.sum_prod_type, ← mul_sum, ch.sum_prob, hP₁]
  -- the equivocation is the entropy of the message less the rate of transmission of the inputs
  set P : (Fin b → Fin k → A) → ℝ := fun w ↦ F.letterLaw μ (flattenBlocks w) with hP
  have hPp : (∀ w, 0 ≤ P w) ∧ ∑ w, P w = 1 :=
    ⟨fun w ↦ (hlaw _).1 _, by rw [hP, sum_comp_flattenBlocks (fun x ↦ F.letterLaw μ x)]; exact (hlaw _).2⟩
  set K : (Fin (b * n) → X) → (Fin b → Fin n → Y) → ℝ := fun x y ↦ ch.blockProb x (flattenBlocks y)
    with hK
  have hK0 : ∀ x y, 0 ≤ K x y := fun x y ↦ (ch.blockChannel (b * n)).prob_nonneg x _
  have hK1 : ∀ x, ∑ y, K x y = 1 := fun x ↦ by
    rw [hK, sum_comp_flattenBlocks (fun y ↦ ch.blockProb x y)]
    exact (ch.blockChannel (b * n)).sum_prob x
  set φ : (Fin b → Fin k → A) → Fin (b * n) → X := fun w ↦ flattenBlocks fun j ↦ c.enc (w j)
  have hmsg : c.messageLaw ch.toFiniteStateChannel F μ () b = fun wy ↦ P wy.1 * K (φ wy.1) wy.2 := by
    funext wy
    simp only [messageLaw, MemorylessChannel.blockProb_toFiniteStateChannel, hP, hK, φ]
  have hswap := condEntropy_swap_channel hPp φ hK0 hK1
  set Px : (Fin (b * n) → X) → ℝ := fun x ↦ ∑ w with φ w = x, P w with hPx
  have hPx0 : ∀ x, 0 ≤ Px x := fun x ↦ sum_nonneg fun w _ ↦ hPp.1 w
  have hPx1 : ∑ x, Px x = 1 := by
    rw [hPx, sum_fiberwise univ φ P]
    exact hPp.2
  have hI : mutualInfo (fun xy : (Fin (b * n) → X) × (Fin b → Fin n → Y) ↦ Px xy.1 * K xy.1 xy.2) ≤
      (b * n : ℕ) * C := by
    have h1 := mutualInfo_comp_equiv_snd (flattenEquiv Y b n)
      (q := (ch.blockChannel (b * n)).jointOf Px)
      fun xy ↦ mul_nonneg (hPx0 _) ((ch.blockChannel (b * n)).prob_nonneg _ _)
    have h2 : (fun xy : (Fin (b * n) → X) × (Fin b → Fin n → Y) ↦ Px xy.1 * K xy.1 xy.2) =
        fun xy ↦ (ch.blockChannel (b * n)).jointOf Px (xy.1, flattenEquiv Y b n xy.2) := by
      funext xy
      simp only [hK, MemorylessChannel.jointOf, flattenEquiv_apply]
      rfl
    rw [h2, h1]
    obtain ⟨hgr', -⟩ := ch.isGreatest_blockChannel ⟨hP₀, hP₁⟩ hgr hP₀C.symm (b * n)
    exact hgr'.2 ⟨Px, hPx0, hPx1, rfl⟩
  have hH' : ((b * k : ℕ) : ℝ) * H ≤ entropy P := by
    rw [hP, entropy_comp_flattenBlocks (fun x ↦ F.letterLaw μ x)]
    exact F.mul_le_entropy_letterLaw hμ hH (b * k)
  have hcond : (b * k : ℝ) * H - (b * n : ℝ) * C ≤
      condEntropy (swapDist (c.messageLaw ch.toFiniteStateChannel F μ () b)) := by
    rw [hmsg, hswap]
    push_cast at hI hH'
    linarith
  rw [equivocation, mul_div_assoc', le_div_iff₀ (by positivity)]
  have hrn : r * (b * n : ℝ) * C ≤ (b * k : ℝ) * C := by
    have : r * (b * n : ℝ) ≤ b * k := by nlinarith
    exact mul_le_mul_of_nonneg_right this hC0
  nlinarith

end BlockCode

namespace FiniteStateChannel

variable {S E Q X Y : Type*} [Fintype S] [Fintype E] [Fintype Q] [Fintype X] [Fintype Y]
  [DecidableEq S] [DecidableEq Q] [DecidableEq X]

/-- **Almost all codes are good.** Let the finite-state source `F`, with the law `μ` of its initial
state, feed the channel, whose initial state has the law `ρ`, with a joint process that is ergodic
(one reachable closed class) and a rate of transmission that tends to `I₀`. For `R < I₀` and
`δ > 0`, the probability that a code of `⌈e^{n R}⌉` codewords of length `n`, chosen independently
with the law of the first `n` letters of `F`, has a probability of error above `δ` tends to zero. -/
theorem tendsto_sum_codebookErrorProbFrom (ch : FiniteStateChannel Q X Y) {ρ : Q → ℝ}
    (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) (F : FiniteStateSource S E X) {μ : S → ℝ}
    (hμ : (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1)
    (herg : MarkovChain.HasOneReachableClass (ch.jointMatrixFS F) (indepLaw μ ρ)) {I₀ : ℝ}
    (hI₀ : Tendsto (fun N : ℕ ↦ mutualInfo (ch.jointLawFS F μ ρ N) / N) atTop (𝓝 I₀)) {R : ℝ}
    (hR : R < I₀) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ ∑ c : Fin ⌈Real.exp (n * R)⌉₊ → Fin n → X
      with δ < ch.codebookErrorProbFrom ρ c, ∏ m, F.letterLaw μ (c m)) atTop (𝓝 0) := by
  sorry

/-- **The number of reliably distinguishable signals, the direct half.** Let the capacity `C` of the
channel from the law `ρ` of its initial state be approached by sources whose joint process with the
channel is ergodic. For `0 < q < 1`, `liminf log N(n, q) / n ≥ C`. -/
theorem le_liminf_log_maxReliableSignalsFrom (ch : FiniteStateChannel Q X Y) {ρ : Q → ℝ}
    (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) {C : ℝ} (hC : ch.IsCapacityFromAll ρ C)
    (hgood : ch.HasNearCapacitySources ρ C) {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    C ≤ liminf (fun n : ℕ ↦ Real.log (ch.maxReliableSignalsFrom ρ n q) / n) atTop := by
  sorry

/-- The frequency of the errors that remain after correction: the source `src` feeds the channel
`ch` from the law `ν` of the pair of states; an observer who sees the first `n` inputs `x` and
outputs `y` sends the correction message `f (x, y)` among `K`; the correcting device outputs
`g y (f (x, y))`. The frequency is the expected fraction of the `n` symbols where this differs from
`x`. -/
noncomputable def correctionErrorFreq (ch : FiniteStateChannel Q X Y) (src : UnifilarSource S X)
    (ν : S × Q → ℝ) {n K : ℕ} (f : (Fin n → X) × (Fin n → Y) → Fin K)
    (g : (Fin n → Y) → Fin K → Fin n → X) : ℝ :=
  ∑ xy, ch.jointLaw src ν n xy * ((#{k | g xy.2 (f xy) k ≠ xy.1 k} : ℕ) : ℝ) / n

variable (ch : FiniteStateChannel Q X Y) (src : UnifilarSource S X)

/-- **Correction of the errors, `C' ≥ H_y(x)`.** Let the source have a stationary law `π`, the
channel the initial law `ρ`, and the chain of pairs (state of the source, state of the channel),
started with the law `π ⊗ ρ`, one reachable closed class. Let the correction channel have the
`N(n)` signals of duration `n`, with `log N(n) / n → C'`. If `0 < C'` and `C' ≥ H_y(x)`, for every
`ε > 0` and every long enough duration `n` there is a correction scheme with the signals of duration
`n` leaving a frequency of errors below `ε` on the first `n` symbols. -/
theorem exists_correctionErrorFreq_lt {π : S → ℝ}
    (hπ : MarkovChain.IsStationary src.stateMatrix π) {ρ : Q → ℝ}
    (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1)
    (herg : MarkovChain.HasOneReachableClass (ch.jointMatrix src) (indepLaw π ρ)) {C' : ℝ}
    (N : ℕ → ℕ) (hN : Tendsto (fun n : ℕ ↦ Real.log (N n) / n) atTop (𝓝 C'))
    (hC' : ch.equivocationRate src (indepLaw π ρ) ≤ C') (hC'pos : 0 < C') {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ (f : (Fin n → X) × (Fin n → Y) → Fin (N n))
      (g : (Fin n → Y) → Fin (N n) → Fin n → X),
      ch.correctionErrorFreq src (indepLaw π ρ) f g < ε := by
  sorry

/-- **Correction of the errors, `C' < H_y(x)`.** For every channel, a source with a stationary law
`π`, the channel with the initial law `ρ`, and a correction channel with `N(n)` signals of duration
`n`, `log N(n) / n → C'`: if `C' < H_y(x)`, there is `ε₀ > 0` such that, for all large `n`, every
correction scheme with the signals of duration `n` leaves a frequency of errors at least `ε₀`. -/
theorem le_correctionErrorFreq {π : S → ℝ} (hπ : MarkovChain.IsStationary src.stateMatrix π)
    {ρ : Q → ℝ} (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) {C' : ℝ} (N : ℕ → ℕ)
    (hN : Tendsto (fun n : ℕ ↦ Real.log (N n) / n) atTop (𝓝 C'))
    (hC' : C' < ch.equivocationRate src (indepLaw π ρ)) :
    ∃ ε₀ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (f : (Fin n → X) × (Fin n → Y) → Fin (N n))
      (g : (Fin n → Y) → Fin (N n) → Fin n → X),
        ε₀ ≤ ch.correctionErrorFreq src (indepLaw π ρ) f g := by
  -- the uncertainty of `x` given `y`, per symbol, tends to `H_y(x)`
  have hν : (∀ z, 0 ≤ indepLaw π ρ z) ∧ ∑ z, indepLaw π ρ z = 1 := by
    refine ⟨fun z ↦ mul_nonneg (hπ.1 _) (hρ.1 _), ?_⟩
    simp [indepLaw, Fintype.sum_prod_type, ← mul_sum, hρ.2, hπ.2.1]
  have hE := (ch.tendsto_of_isProb src hν).2.2.2.2.1
  set H := ch.equivocationRate src (indepLaw π ρ)
  set c := (H - C') / 2 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  have hlim : Tendsto (fun n : ℕ ↦ condEntropy (swapDist (ch.jointLaw src (indepLaw π ρ) n)) / n -
      Real.log (N n) / n) atTop (𝓝 (H - C')) := hE.sub hN
  have hev : ∀ᶠ n : ℕ in atTop, c < condEntropy (swapDist (ch.jointLaw src (indepLaw π ρ) n)) / n -
      Real.log (N n) / n := hlim.eventually (lt_mem_nhds (by rw [hc]; linarith))
  -- Fano's bound is small for a small frequency of errors
  set φ : ℝ → ℝ := fun p ↦ Real.binEntropy p + p * Real.log (Fintype.card X - 1) with hφ
  have hφc : Continuous φ := by fun_prop
  have hφ0 : φ 0 = 0 := by simp [hφ]
  obtain ⟨ε₀, hε₀, hεφ⟩ : ∃ ε₀ > 0, ∀ p : ℝ, |p| < ε₀ → φ p < c := by
    have := (hφc.tendsto 0).eventually (gt_mem_nhds (show φ 0 < c by rw [hφ0]; exact hc0))
    rw [Metric.eventually_nhds_iff] at this
    obtain ⟨ε, hε, h⟩ := this
    exact ⟨ε, hε, fun p hp ↦ h (by rwa [Real.dist_eq, sub_zero])⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hev.and (eventually_gt_atTop 0))
  refine ⟨ε₀, hε₀, n₀, fun n hn f g ↦ ?_⟩
  obtain ⟨hcn, hn0⟩ := hn₀ n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  set J := ch.jointLaw src (indepLaw π ρ) n with hJ
  have hJp := ch.jointLaw_nonneg_sum src hν n
  -- the joint law of the received block `y`, the block `x` and the correction message `z`
  set t : (Fin n → Y) × (Fin n → X) × Fin (N n) → ℝ :=
    fun w ↦ if w.2.2 = f (w.2.1, w.1) then J (w.2.1, w.1) else 0 with ht
  have ht0 : ∀ w, 0 ≤ t w := fun w ↦ by
    simp only [ht]; split_ifs
    · exact hJp.1 _
    · exact le_rfl
  have hts : ∀ y x, ∑ z, t (y, x, z) = J (x, y) := fun y x ↦ by
    simp only [ht]
    rw [sum_ite_eq']
    simp
  have ht1 : ∑ w, t w = 1 := by
    rw [← hJp.2, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ hts y x
  -- Shannon's inequality `H_yz(x) ≥ H_y(x) - H(z)`
  have hsh := condEntropy_sub_entropy_le (p := t) ⟨ht0, ht1⟩
  have hfirst : (fun w : (Fin n → Y) × (Fin n → X) ↦ ∑ z, t (w.1, w.2, z)) = swapDist J :=
    funext fun w ↦ hts w.1 w.2
  rw [hfirst] at hsh
  have hz : entropy (fun z : Fin (N n) ↦ ∑ a, ∑ b, t (a, b, z)) ≤ Real.log (N n) := by
    have hzp : (∀ z, 0 ≤ ∑ a, ∑ b, t (a, b, z)) ∧ ∑ z, ∑ a, ∑ b, t (a, b, z) = 1 := by
      refine ⟨fun z ↦ sum_nonneg fun a _ ↦ sum_nonneg fun b _ ↦ ht0 _, ?_⟩
      rw [← ht1, Finset.sum_comm, Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm, Fintype.sum_prod_type]
    simpa using (entropy_le_log_card hzp).1
  -- Fano's inequality for the corrected block
  set e := ch.correctionErrorFreq src (indepLaw π ρ) f g with he
  set eqv : ((Fin n → Y) × Fin (N n)) × (Fin n → X) ≃ (Fin n → Y) × (Fin n → X) × Fin (N n) :=
    (Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (Equiv.prodComm _ _)) with heqv
  have hsum1 : ∑ w : ((Fin n → Y) × Fin (N n)) × (Fin n → X), t (w.1.1, w.2, w.1.2) = 1 := by
    rw [← ht1]
    exact eqv.sum_comp t
  have hcount : ∑ w : ((Fin n → Y) × Fin (N n)) × (Fin n → X),
      t (w.1.1, w.2, w.1.2) * (#{k | g w.1.1 w.1.2 k ≠ w.2 k} : ℝ) = n * e := by
    rw [show (∑ w : ((Fin n → Y) × Fin (N n)) × (Fin n → X),
        t (w.1.1, w.2, w.1.2) * (#{k | g w.1.1 w.1.2 k ≠ w.2 k} : ℝ)) =
        ∑ w : (Fin n → Y) × (Fin n → X) × Fin (N n),
          t w * (#{k | g w.1 w.2.2 k ≠ w.2.1 k} : ℝ) from
        eqv.sum_comp (fun w ↦ t w * (#{k | g w.1 w.2.2 k ≠ w.2.1 k} : ℝ))]
    rw [he, correctionErrorFreq, mul_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
    conv_rhs => rw [Finset.sum_comm]
    refine sum_congr rfl fun yb _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun xb _ ↦ ?_
    simp only [ht, ite_mul, zero_mul]
    rw [sum_ite_eq']
    simp only [mem_univ, ite_true]
    field_simp
    rw [hJ]
    ring
  have hfano := condEntropy_le_fano (p := fun w : ((Fin n → Y) × Fin (N n)) × (Fin n → X) ↦
      t (w.1.1, w.2, w.1.2)) ⟨fun w ↦ ht0 _, hsum1⟩ (fun w ↦ g w.1 w.2) (e := e) hcount
  have hφe : c ≤ φ e := by
    have h1 : condEntropy (swapDist J) / n - Real.log (N n) / n ≤ φ e := by
      rw [div_sub_div_same, div_le_iff₀ hn']
      have := hsh.trans hfano
      rw [hφ]
      simp only at this ⊢
      linarith
    linarith
  have he0 : 0 ≤ e := sum_nonneg fun xy _ ↦ div_nonneg (mul_nonneg (hJp.1 _)
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  by_contra hlt
  push Not at hlt
  have := hεφ e (by rw [abs_of_nonneg he0]; exact hlt)
  linarith

end FiniteStateChannel

end InformationTheory
