module

public import InformationTheory.Coding.Transmitter
public import InformationTheory.Constrained.Basic
public import InformationTheory.Constrained.SignalEntropy
public import InformationTheory.Entropy.Properties
public import InformationTheory.Sources.Blocks
public import InformationTheory.Sources.TypicalSet
public import InformationTheory.Sources.Unifilar
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Combinatorics.Pigeonhole

/-! # Block codes into a channel with constraints

A block code of length `N` for a law `p` of the blocks of `N` letters sends each block of positive
probability as a signal of a channel with constraints. The blocks of the source are sent one after
another, so the code must make every concatenation of codewords an allowed signal (from a fixed
state of the channel, `start`) and must let the receiver recover the sequence of blocks from the
concatenated signal: the code is uniquely decodable. A block of probability zero needs no codeword.
The rate of the code is `N` divided by the mean duration of a codeword, in letters of the source per
unit of time.

For a source of entropy `H` per letter and a channel of capacity `C` per unit of time, no block code
has a rate above `C / H`, and block codes of rates arbitrarily close to `C / H` exist (Shannon's
fundamental theorem for a noiseless channel, 1948).

The converse holds because the entropy per unit time of the input of the channel is at most the
capacity: the signal of `k` successive blocks of the source has the entropy `k N G_{k N} ≥ k N H` of
the blocks, and `k` times the mean duration of the signal of one block. It is the case of the
converse for all maps of the blocks into signals (`InformationTheory.Coding.Transmitter`) in which
the message of `k N` letters is sent block by block, and it holds for every stationary family of
laws of the blocks, `H` being the limit of the entropy per letter. The codes that approach
`C / H` divide the blocks into the typical ones, at most `e^{(H + η) N}`, and the others, of small
total probability; the typical blocks are sent one to one as signals of one common duration, at most
`(H / C + lam) N`, and the others as longer signals between two copies of a signal not used for the
typical ones (Shannon 1948). The codewords of a uniquely decodable code also satisfy the inequality
`∑_b e^{-C d(b)} ≤ 1`, `d(b)` their durations (McMillan 1956, for symbols of equal duration).

## Main definitions

* `ConstrainedChannel.BlockCode ch p`
* `BlockCode.meanDuration c`, `BlockCode.rate c`
* `BlockCode.ofPrefixFree`: the code of codewords none of which is a prefix of another.
* `BlockCode.ofSupport`: the same code for a law whose blocks can all occur under the first.
* `BlockCode.signalEntropy c src π k`, `BlockCode.signalDuration c src π k`: the entropy and the
  mean duration of the signal of `k` successive blocks.

## Main results

* `BlockCode.entropyMap_enc`: the signal of a block has the entropy of the block.
* `BlockCode.sum_exp_neg_mul_duration_le_one`: the Kraft-McMillan inequality for the channel.
* `BlockCode.entropy_le_mul_meanDuration`: the entropy of the blocks is at most `C` times the mean
  duration.
* `BlockCode.signalDuration_eq`, `BlockCode.signalEntropy_eq`: the mean duration and the entropy
  of the signal of `k` successive blocks of a source.
* `BlockCode.mul_le_mul_meanDuration`, `BlockCode.mul_entropy_le_mul_meanDuration`: `N H ≤ C d_N`,
  for a stationary family of laws of the blocks and for a unifilar source.
* `BlockCode.rate_le_of_tendsto`, `BlockCode.rate_le`: no block code exceeds `C / H`, for the same
  sources.
* `BlockCode.exists_state_eventually_signals`: more than `e^{r N}` signals of the same duration, at
  most `(r / C + lam) N`, from a state back to it.
* `BlockCode.exists_rate_ge`: block codes reach rates arbitrarily close to `C / H`.
-/

@[expose] public section

open Filter Topology Finset

namespace InformationTheory

namespace ConstrainedChannel

variable {Q A : Type*}

/-- Two prefixes of the same signal that have the same duration are equal. -/
theorem eq_of_prefix_of_duration_eq {ch : ConstrainedChannel Q A} {w w' v : List A}
    (h : w <+: v) (h' : w' <+: v) (hd : ch.duration w = ch.duration w') : w = w' := by
  have key : ∀ {w w' : List A}, w <+: w' → ch.duration w = ch.duration w' → w = w' := by
    rintro w _ ⟨t, rfl⟩ hd
    rw [duration_append] at hd
    have ht : t = [] := by
      by_contra h0
      linarith [ch.duration_pos h0]
    rw [ht, List.append_nil]
  rcases List.prefix_or_prefix_of_prefix h h' with h1 | h1
  · exact key h1 hd
  · exact (key h1 hd.symm).symm

/-- A uniquely decodable block code of length `N` into the channel `ch`, for the law `p` of the
blocks of `N` letters: each block `b` of positive probability is sent as the signal `enc b`; every
concatenation of codewords of such blocks may be sent from the state `start`; and distinct sequences
of such blocks give distinct concatenations. The value of `enc` at a block of probability zero has
no meaning. -/
structure BlockCode (ch : ConstrainedChannel Q A) {α : Type*} {N : ℕ} (p : (Fin N → α) → ℝ) where
  /-- The codeword of a block. -/
  enc : (Fin N → α) → List A
  /-- The state of the channel in which transmission starts. -/
  start : Q
  isAllowedFrom_flatMap : ∀ L : List (Fin N → α), (∀ b ∈ L, 0 < p b) →
    ch.IsAllowedFrom start (L.flatMap enc)
  injOn_flatMap : Set.InjOn (fun L : List (Fin N → α) ↦ L.flatMap enc) {L | ∀ b ∈ L, 0 < p b}

namespace BlockCode

variable {ch : ConstrainedChannel Q A} {α : Type*} [Fintype α] {N : ℕ} {p : (Fin N → α) → ℝ}

/-- The mean duration of a codeword. -/
noncomputable def meanDuration (c : ch.BlockCode p) : ℝ :=
  ∑ b, p b * ch.duration (c.enc b)

/-- The rate of the code: `N` letters per mean duration of a codeword, in letters per unit of
time. -/
noncomputable def rate (c : ch.BlockCode p) : ℝ :=
  N / c.meanDuration

omit [Fintype α] in
/-- The codewords of the blocks of positive probability are distinct. -/
theorem injOn_enc (c : ch.BlockCode p) : Set.InjOn c.enc {b | 0 < p b} := fun b hb b' hb' h ↦ by
  have := c.injOn_flatMap (x₁ := [b]) (x₂ := [b']) (by simpa using hb) (by simpa using hb')
    (by simpa using h)
  simpa using this

/-- A code whose codewords lead from a state back to it, are not empty, and none of which is a
prefix of another, is uniquely decodable. -/
def ofPrefixFree (p : (Fin N → α) → ℝ) (enc : (Fin N → α) → List A) (q : Q)
    (hq : ∀ b, 0 < p b → ch.runFrom q (enc b) = some q) (hne : ∀ b, 0 < p b → enc b ≠ [])
    (hpre : ∀ b b', 0 < p b → 0 < p b' → enc b <+: enc b' → b = b') : ch.BlockCode p where
  enc := enc
  start := q
  isAllowedFrom_flatMap L hL := by
    have h : ch.runFrom q (L.flatMap enc) = some q := by
      induction L with
      | nil => rfl
      | cons b L ih =>
        rw [List.flatMap_cons, ch.runFrom_append_of_eq (hq b (hL b (by simp))),
          ih fun b hb ↦ hL b (by simp [hb])]
    rw [IsAllowedFrom, h]
    rfl
  injOn_flatMap := by
    intro L
    induction L with
    | nil =>
      intro _ L' hL' h
      cases L' with
      | nil => rfl
      | cons b' L' =>
        simp only [List.flatMap_nil, List.flatMap_cons] at h
        exact absurd (List.append_eq_nil_iff.1 h.symm).1 (hne b' (hL' b' (by simp)))
    | cons b L ih =>
      intro hL L' hL' h
      have hb : 0 < p b := hL b (by simp)
      cases L' with
      | nil =>
        simp only [List.flatMap_nil, List.flatMap_cons] at h
        exact absurd (List.append_eq_nil_iff.1 h).1 (hne b hb)
      | cons b' L' =>
        have hb' : 0 < p b' := hL' b' (by simp)
        simp only [List.flatMap_cons] at h
        have h1 : b = b' := by
          rcases List.prefix_or_prefix_of_prefix (List.prefix_append (enc b) (L.flatMap enc))
            (h ▸ List.prefix_append (enc b') (L'.flatMap enc)) with h1 | h1
          · exact hpre b b' hb hb' h1
          · exact (hpre b' b hb' hb h1).symm
        subst h1
        rw [ih (fun b hb ↦ hL b (by simp [hb])) (fun b hb ↦ hL' b (by simp [hb]))
          (List.append_cancel_left h)]

omit [Fintype α] in
/-- A code of the blocks of positive probability under `p` is a code for every law `r` that gives a
positive probability to these blocks only. -/
def ofSupport {r : (Fin N → α) → ℝ} (c : ch.BlockCode p) (h : ∀ b, 0 < r b → 0 < p b) :
    ch.BlockCode r where
  enc := c.enc
  start := c.start
  isAllowedFrom_flatMap L hL := c.isAllowedFrom_flatMap L fun b hb ↦ h b (hL b hb)
  injOn_flatMap _ hL _ hL' :=
    c.injOn_flatMap (fun b hb ↦ h b (hL b hb)) fun b hb ↦ h b (hL' b hb)

/-- The mean duration of the codewords is positive when no codeword of a block of positive
probability is empty. -/
theorem meanDuration_pos (c : ch.BlockCode p) (hp : (∀ b, 0 ≤ p b) ∧ ∑ b, p b = 1)
    (hne : ∀ b, 0 < p b → c.enc b ≠ []) : 0 < c.meanDuration := by
  refine (sum_nonneg fun b _ ↦ mul_nonneg (hp.1 b) (ch.duration_nonneg _)).lt_of_ne fun h ↦ ?_
  have h0 := (sum_eq_zero_iff_of_nonneg fun b _ ↦
    mul_nonneg (hp.1 b) (ch.duration_nonneg (c.enc b))).1 h.symm
  have : ∑ b, p b = 0 := sum_eq_zero fun b hb ↦ by
    rcases (hp.1 b).eq_or_lt with h1 | h1
    · exact h1.symm
    · exact (mul_eq_zero.1 (h0 b hb)).resolve_right (ch.duration_pos (hne b h1)).ne'
  linarith [hp.2]

/-- The codewords of a block code are distinct, so the signal of a block has the entropy of the
block. -/
theorem entropyMap_enc [DecidableEq A] (c : ch.BlockCode p) (hp : ∀ b, 0 ≤ p b) :
    entropyMap p c.enc = entropy p :=
  entropyMap.of_injOn hp fun b hb b' hb' h ↦
    c.injOn_enc ((hp b).lt_of_ne' hb) ((hp b').lt_of_ne' hb') h

section Converse

variable [Fintype A] {p : (N : ℕ) → (Fin N → α) → ℝ}

/-- **The entropy of the source is at most `C` times the duration**, `N H ≤ C d_N`, for a stationary
family of laws of the blocks whose entropy per letter tends to `H`, and a code of the blocks of `N`
letters. A message of `k N` letters, sent block by block, takes the mean time `k d_N` and is
determined by its signal, so its entropy, which is at least `k N H`, is at most `y k d_N` up to a
constant, for every `y > C`. -/
theorem mul_le_mul_meanDuration (hp : IsStationaryLaw p) {H : ℝ}
    (hH : Tendsto (lawBlockEntropy p) atTop (𝓝 H)) {C : ℝ} (hC : ch.HasCapacity C) {N : ℕ}
    (c : ch.BlockCode (p N)) : N * H ≤ C * c.meanDuration := by
  classical
  have hd : 0 ≤ c.meanDuration :=
    sum_nonneg fun b _ ↦ mul_nonneg (hp.nonneg N b) (ch.duration_nonneg _)
  rcases N.eq_zero_or_pos with rfl | hN
  · simpa using mul_nonneg hC.nonneg hd
  -- the blocks of `N` letters of a message of `k N` letters, and its signal
  have hle : ∀ {k : ℕ} (j : Fin k), j * N + N ≤ k * N := fun {k} j ↦ by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right N j.2
  let block : ∀ {k : ℕ}, (Fin (k * N) → α) → Fin k → Fin N → α := fun w j i ↦
    w ⟨j * N + i, (Nat.add_lt_add_left i.2 _).trans_le (hle j)⟩
  let sig : ∀ {k : ℕ}, (Fin (k * N) → α) → List A := fun w ↦ (List.ofFn (block w)).flatMap c.enc
  have hpos : ∀ {k : ℕ} (w : Fin (k * N) → α), 0 < p (k * N) w →
      ∀ b ∈ List.ofFn (block w), 0 < p N b := fun w hw b hb ↦ by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hb
    exact hp.pos_window (j * N) (hle j) hw
  have hinj : ∀ {k : ℕ}, Set.InjOn (sig (k := k)) {w | 0 < p (k * N) w} := by
    intro k w hw w' hw' h
    have h1 := List.ofFn_injective (c.injOn_flatMap (hpos w hw) (hpos w' hw') h)
    funext t
    have h2 := congrFun (congrFun h1 ⟨t / N, Nat.div_lt_of_lt_mul (mul_comm k N ▸ t.2)⟩)
      ⟨t % N, Nat.mod_lt _ hN⟩
    simpa only [block, Nat.div_add_mod'] using h2
  have hdur : ∀ k : ℕ, ∑ w, p (k * N) w * ch.duration (sig w) = k * c.meanDuration := fun k ↦ by
    have h1 : ∀ w : Fin (k * N) → α, p (k * N) w * ch.duration (sig w) =
        ∑ j : Fin k, p (k * N) w * ch.duration (c.enc (block w j)) := fun w ↦ by
      rw [duration_flatMap, List.map_ofFn, List.sum_ofFn, mul_sum]
      rfl
    have h2 : ∀ j : Fin k, ∑ w, p (k * N) w * ch.duration (c.enc (block w j)) = c.meanDuration :=
      fun j ↦ hp.sum_mul_window (j * N) (hle j) fun b ↦ ch.duration (c.enc b)
    simp only [h1]
    rw [sum_comm]
    simp [h2]
  refine ge_of_tendsto (((continuous_id.mul_const c.meanDuration).tendsto C).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi C))) (eventually_of_mem self_mem_nhdsWithin fun y hy ↦ ?_)
  obtain ⟨L, hL⟩ := exists_entropy_le_mul_add hC 1 hy
  have hlim : Tendsto (fun k : ℕ ↦ y * c.meanDuration + L / k) atTop
      (𝓝 (y * c.meanDuration)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat L)
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk' : (0 : ℝ) < k := by positivity
  have h1 := hL (p (k * N)) sig ⟨hp.nonneg _, hp.sum_eq_one _⟩
    (fun w hw ↦ ⟨c.start, c.isAllowedFrom_flatMap _ (hpos w hw)⟩) fun s ↦
      (Set.ncard_le_one (Set.toFinite _)).2 fun w hw w' hw' ↦
        hinj hw.1 hw'.1 (hw.2.trans hw'.2.symm)
  have h2 := mul_le_mul_of_nonneg_left (hp.le_lawBlockEntropy hH (Nat.mul_pos hk hN))
    (Nat.cast_nonneg (α := ℝ) (k * N))
  rw [hdur] at h1
  rw [hp.mul_lawBlockEntropy, Nat.cast_mul] at h2
  refine le_of_mul_le_mul_left ?_ hk'
  calc k * (N * H) = k * N * H := by ring
    _ ≤ y * (k * c.meanDuration) + L := h2.trans h1
    _ = _ := by field_simp

/-- **Converse of the coding theorem for block codes.** For a stationary family of laws of the
blocks whose entropy per letter tends to `H > 0`, and a channel of capacity `C`, every block code of
length `N ≥ 1` has a rate at most `C / H`. -/
theorem rate_le_of_tendsto (hp : IsStationaryLaw p) {H : ℝ}
    (hH : Tendsto (lawBlockEntropy p) atTop (𝓝 H)) (hHpos : 0 < H) {C : ℝ} (hC : ch.HasCapacity C)
    {N : ℕ} (hN : 1 ≤ N) (c : ch.BlockCode (p N)) : c.rate ≤ C / H := by
  have hN' : (0 : ℝ) < N := by positivity
  have h := c.mul_le_mul_meanDuration hp hH hC
  have hd : 0 < c.meanDuration :=
    pos_of_mul_pos_right ((mul_pos hN' hHpos).trans_le h) hC.nonneg
  rwa [rate, div_le_div_iff₀ hd hHpos]

end Converse

section SuccessiveBlocks

variable {S : Type*} [Fintype S] {src : UnifilarSource S α} {π : S → ℝ}

/-- The entropy of the signal of `k` successive blocks of the source, sent by the code. -/
noncomputable def signalEntropy [DecidableEq A] (c : ch.BlockCode p) (src : UnifilarSource S α)
    (π : S → ℝ) (k : ℕ) : ℝ :=
  entropyMap (fun w : Fin k → Fin N → α ↦ (src.blockSource N).wordProb π w)
    fun w ↦ (List.ofFn w).flatMap c.enc

/-- The mean duration of the signal of `k` successive blocks of the source, sent by the code. -/
noncomputable def signalDuration (c : ch.BlockCode p) (src : UnifilarSource S α) (π : S → ℝ)
    (k : ℕ) : ℝ :=
  ∑ w : Fin k → Fin N → α, (src.blockSource N).wordProb π w *
    ch.duration ((List.ofFn w).flatMap c.enc)

variable [DecidableEq S]

/-- In a sequence of successive blocks of positive probability, every block has a positive
probability. -/
theorem forall_mem_ofFn_pos (hπ : MarkovChain.IsStationary src.stateMatrix π) {k : ℕ}
    {w : Fin k → Fin N → α} (hw : (src.blockSource N).wordProb π w ≠ 0) :
    ∀ b ∈ List.ofFn w, 0 < src.wordProb π b := by
  intro b hb
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hb
  exact (src.blockSource N).sum_mul_prob_pos_of_wordProb_ne_zero
    (src.blockSource_isStationary hπ N) hw i

/-- The signals of the sequences of `k` successive blocks of positive probability are distinct. -/
theorem injOn_flatMap_ofFn (hπ : MarkovChain.IsStationary src.stateMatrix π)
    (c : ch.BlockCode fun b : Fin N → α ↦ src.wordProb π b) (k : ℕ) :
    Set.InjOn (fun w : Fin k → Fin N → α ↦ (List.ofFn w).flatMap c.enc)
      {w | (src.blockSource N).wordProb π w ≠ 0} := fun _ hw _ hw' h ↦
  List.ofFn_injective (c.injOn_flatMap (forall_mem_ofFn_pos hπ hw) (forall_mem_ofFn_pos hπ hw') h)

/-- The signal of `k` successive blocks has the entropy of the blocks. -/
theorem signalEntropy_eq [DecidableEq A] (hπ : MarkovChain.IsStationary src.stateMatrix π)
    (c : ch.BlockCode fun b : Fin N → α ↦ src.wordProb π b) (k : ℕ) :
    c.signalEntropy src π k = k * (src.blockSource N).blockEntropy π k := by
  rw [signalEntropy, entropyMap.of_injOn
    (WordSum.isProb_wordProb (src.blockSource N) ⟨hπ.1, hπ.2.1⟩ k).1 (c.injOn_flatMap_ofFn hπ k),
    WordSum.entropy_wordProb _ ⟨hπ.1, hπ.2.1⟩]

/-- The signal of `k` successive blocks has `k` times the mean duration of the signal of one. -/
theorem signalDuration_eq (hπ : MarkovChain.IsStationary src.stateMatrix π)
    (c : ch.BlockCode fun b : Fin N → α ↦ src.wordProb π b) (k : ℕ) :
    c.signalDuration src π k = k * c.meanDuration := by
  simp only [signalDuration, duration_flatMap]
  rw [WordSum.sum_wordProb_mul_sum _ (src.blockSource_isStationary hπ N)
    (fun b ↦ ch.duration (c.enc b)) k]
  congr 1
  exact (WordSum.sum_wordProb_mul src π _).symm

/-- **The entropy per unit time of the symbols sent.** The entropy of the signal of `k` successive
blocks, divided by its mean duration, tends to `N H / d_N` as `k → ∞`, `d_N` being the mean duration
of a codeword. -/
theorem tendsto_signalEntropy_div [DecidableEq A]
    (hπ : MarkovChain.IsStationary src.stateMatrix π)
    (c : ch.BlockCode fun b : Fin N → α ↦ src.wordProb π b) :
    Tendsto (fun k ↦ c.signalEntropy src π k / c.signalDuration src π k) atTop
      (𝓝 (N * src.entropy π / c.meanDuration)) := by
  have h := ((src.blockSource N).tendsto_blockEntropy
    (src.blockSource_isStationary hπ N)).div_const c.meanDuration
  rw [src.blockSource_entropy hπ] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : (k : ℝ) ≠ 0 := by positivity
  rw [signalEntropy_eq hπ, signalDuration_eq hπ, mul_div_mul_left _ _ hk']

variable [Fintype A]

/-- **The entropy of the source is at most `C` times the duration**, `N H ≤ C d_N`, for a unifilar
source with stationary law `π` and entropy `H` per letter. -/
theorem mul_entropy_le_mul_meanDuration (hπ : MarkovChain.IsStationary src.stateMatrix π) {C : ℝ}
    (hC : ch.HasCapacity C) (c : ch.BlockCode fun b : Fin N → α ↦ src.wordProb π b) :
    N * src.entropy π ≤ C * c.meanDuration :=
  c.mul_le_mul_meanDuration (src.isStationaryLaw_wordProb hπ) (src.tendsto_blockEntropy hπ) hC

/-- **Converse of the coding theorem.** For a unifilar source with stationary law `π` and entropy
`H > 0` per letter, and a channel of capacity `C`, every block code of length `N ≥ 1` has a rate at
most `C / H`. -/
theorem rate_le (src : UnifilarSource S α) {π : S → ℝ}
    (hπ : MarkovChain.IsStationary src.stateMatrix π) (hH : 0 < src.entropy π) {C : ℝ}
    (hC : ch.HasCapacity C) (hN : 1 ≤ N) (c : ch.BlockCode fun b : Fin N → α ↦ src.wordProb π b) :
    c.rate ≤ C / src.entropy π :=
  c.rate_le_of_tendsto (src.isStationaryLaw_wordProb hπ) (src.tendsto_blockEntropy hπ) hH hC hN

end SuccessiveBlocks

variable [Fintype A]

/-- The entropy of the blocks is at most `C` times the mean duration of a codeword, for every law
`p` of the blocks: the entropy per unit time of the input of the channel, when the blocks follow one
another independently with the law `p`, is at most the capacity. -/
theorem entropy_le_mul_meanDuration {C : ℝ} (hC : ch.HasCapacity C) (c : ch.BlockCode p)
    (hp : (∀ b, 0 ≤ p b) ∧ ∑ b, p b = 1) : entropy p ≤ C * c.meanDuration := by
  -- the blocks are the letters of a source with one state, which produces them independently
  have hpos : ∀ (k : ℕ) (w : Fin k → Fin N → α),
      (UnifilarSource.iid p hp).wordProb (fun _ ↦ 1) w ≠ 0 → ∀ b ∈ List.ofFn w, 0 < p b := by
    intro k w hw b hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hb
    rw [UnifilarSource.iid_wordProb] at hw
    exact (hp.1 _).lt_of_ne' (prod_ne_zero_iff.1 hw i (mem_univ i))
  have h := entropy_le_mul_meanDuration_letter hC (UnifilarSource.iid p hp)
    (UnifilarSource.iid_isStationary p hp) c.enc
    (fun k w hw ↦ ⟨c.start, c.isAllowedFrom_flatMap _ (hpos k w hw)⟩)
    fun k w hw w' hw' h ↦
      List.ofFn_injective (c.injOn_flatMap (hpos k w hw) (hpos k w' hw') h)
  rw [UnifilarSource.iid_entropy] at h
  simpa [meanDuration, UnifilarSource.iid] using h

variable [Fintype Q] [DecidableEq Q]

/-- **Kraft-McMillan inequality for a channel with constraints.** If the channel has capacity `C`,
the durations `d(b)` of the codewords of a uniquely decodable code satisfy `∑_b e^{-C d(b)} ≤ 1`,
the sum over the blocks of positive probability. The argument is that of Karush (1961) for
McMillan's inequality: for `y > C`, the powers of `∑_b e^{-y d(b)}` are sums over distinct signals,
and are bounded. -/
theorem sum_exp_neg_mul_duration_le_one {C : ℝ} (hC : ch.HasCapacity C) (c : ch.BlockCode p) :
    ∑ b with 0 < p b, Real.exp (-(C * ch.duration (c.enc b))) ≤ 1 := by
  classical
  -- powers of the sum are sums over concatenations of codewords
  have key : ∀ y > C, ∑ b with 0 < p b, Real.exp y ^ (-ch.duration (c.enc b)) ≤ 1 := by
    intro y hy
    obtain ⟨K, hK, hsum⟩ := ch.exists_sum_rpow_neg_duration_le (Real.exp_pos y)
      (hC.perronRoot_lt_one (Real.exp_lt_exp.2 hy))
    have hpow : ∀ k : ℕ,
        (∑ b with 0 < p b, Real.exp y ^ (-ch.duration (c.enc b))) ^ k ≤ K := by
      intro k
      have hpos : ∀ f ∈ Fintype.piFinset fun _ : Fin k ↦ ({b | 0 < p b} : Finset (Fin N → α)),
          ∀ b ∈ List.ofFn f, 0 < p b := fun f hf b hb ↦ by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hb
        simpa using Fintype.mem_piFinset.1 hf i
      have hinj : Set.InjOn (fun f : Fin k → Fin N → α ↦ (List.ofFn f).flatMap c.enc)
          (Fintype.piFinset fun _ : Fin k ↦ ({b | 0 < p b} : Finset (Fin N → α))) :=
        fun f hf f' hf' h ↦ List.ofFn_injective (c.injOn_flatMap (hpos f hf) (hpos f' hf') h)
      have h1 : ∀ f : Fin k → Fin N → α, ∏ i, Real.exp y ^ (-ch.duration (c.enc (f i))) =
          Real.exp y ^ (-ch.duration ((List.ofFn f).flatMap c.enc)) := fun f ↦ by
        rw [duration_flatMap, List.map_ofFn, List.sum_ofFn, ← sum_neg_distrib,
          Real.rpow_sum_of_pos (Real.exp_pos y)]
        rfl
      rw [sum_pow']
      simp only [h1]
      rw [← sum_image (f := fun w ↦ Real.exp y ^ (-ch.duration w)) hinj]
      refine hsum c.start _ fun w hw ↦ ?_
      obtain ⟨f, hf, rfl⟩ := mem_image.1 hw
      exact c.isAllowedFrom_flatMap _ (hpos f hf)
    by_contra! h
    obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt h).eventually_gt_atTop K).exists
    exact (hpow k).not_gt hk
  have hlim : Tendsto (fun y ↦ ∑ b with 0 < p b, Real.exp (-(y * ch.duration (c.enc b)))) (𝓝[>] C)
      (𝓝 (∑ b with 0 < p b, Real.exp (-(C * ch.duration (c.enc b))))) :=
    ((show Continuous fun y : ℝ ↦ ∑ b with 0 < p b, Real.exp (-(y * ch.duration (c.enc b))) by
      fun_prop).tendsto C).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim (eventually_of_mem self_mem_nhdsWithin fun y hy ↦ ?_)
  refine (sum_congr rfl fun b _ ↦ ?_).trans_le (key y hy)
  rw [← Real.exp_mul]
  ring_nf

/-- An exponential outgrows a linear function. -/
private theorem eventually_linear_lt_exp (a : ℝ) {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    ∀ᶠ N : ℕ in atTop, a * N + 1 < c * Real.exp (κ * N) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (2 * (|a| + 1) / (c * κ ^ 2)),
    eventually_ge_atTop 1] with N hN hN1
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  rw [div_lt_iff₀ (by positivity)] at hN
  have h1 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ κ * N by positivity)
  calc a * N + 1 ≤ (|a| + 1) * N := by nlinarith [le_abs_self a]
    _ < c * ((κ * N) ^ 2 / 2) := by nlinarith
    _ ≤ c * Real.exp (κ * N) := by
        have : 0 ≤ κ * N := by positivity
        gcongr
        linarith

/-- An exponential outgrows a power of a linear function. -/
private theorem eventually_linear_pow_lt_exp {a : ℝ} (ha : 0 ≤ a) (m : ℕ) {c κ : ℝ} (hc : 0 < c)
    (hκ : 0 < κ) : ∀ᶠ N : ℕ in atTop, (a * N + 1) ^ m < c * Real.exp (κ * N) := by
  filter_upwards [eventually_linear_lt_exp a one_pos (show 0 < κ / (2 * (m + 1)) by positivity),
    eventually_linear_lt_exp 0 hc (show 0 < κ / 2 by positivity)] with N h1 h2
  rw [one_mul] at h1
  rw [zero_mul, zero_add] at h2
  have h3 : (a * N + 1) ^ m ≤ Real.exp (κ / 2 * N) := by
    refine (pow_le_pow_left₀ (by positivity) h1.le m).trans ?_
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    have : (m : ℝ) / (m + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    calc (m : ℝ) * (κ / (2 * (m + 1)) * N) = m / (m + 1) * (κ / 2 * N) := by field_simp
      _ ≤ _ := mul_le_of_le_one_left (by positivity) this
  calc (a * N + 1) ^ m ≤ 1 * Real.exp (κ / 2 * N) := by rw [one_mul]; exact h3
    _ < c * Real.exp (κ / 2 * N) * Real.exp (κ / 2 * N) := by gcongr
    _ = c * Real.exp (κ * N) := by rw [mul_assoc, ← Real.exp_add]; ring_nf

omit [Fintype α] in
/-- **Enough signals of the same duration.** For a channel of capacity `C > 0`, some state `q` has,
for every `r ≥ 0`, `lam > 0` and all large `N`, more than `e^{r N}` signals of one common duration,
at most `(r / C + lam) N`, that lead from `q` back to `q`. The number of signals of duration at most
`T` from `q` to `q` grows like `e^{C T}`. Their durations are determined by the numbers of times the
symbols occur in them, which take at most `(T / δ + 1) ^ |A|` values, `δ` the least duration of a
symbol. -/
theorem exists_state_eventually_signals {C : ℝ} (hC : ch.HasCapacity C) (hCpos : 0 < C) :
    ∃ q : Q, ∀ r : ℝ, 0 ≤ r → ∀ lam : ℝ, 0 < lam → ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ N : ℕ in atTop,
      ∃ (T : ℝ) (F : Finset (List A)), T ≤ (r / C + lam) * N ∧ Real.exp ((r + κ) * N) < #F ∧
        ∀ w ∈ F, ch.runFrom q w = some q ∧ ch.duration w = T := by
  classical
  obtain ⟨q, c, hc, hlow⟩ := ch.exists_le_numPaths_self (Real.one_le_exp hC.nonneg)
    (hC.perronRoot_exp (hC.hasCycle hCpos)).ge
  obtain ⟨δ, hδ, hdur⟩ := ch.exists_pos_le_dur
  refine ⟨q, fun r hr lam hlam ↦ ⟨C * lam / 2, by positivity, ?_⟩⟩
  filter_upwards [eventually_linear_pow_lt_exp (show 0 ≤ (r / C + lam) / δ by positivity)
    (Fintype.card A) hc (show 0 < C * lam / 2 by positivity)] with N hN
  set T := (r / C + lam) * N
  have hT : 0 ≤ T := by positivity
  have hfin := ch.finite_setOf_duration_mem (bddAbove_Iic (a := T))
    fun w ↦ ch.runFrom q w = some q
  set L := hfin.toFinset
  have hL : c * Real.exp (C * T) ≤ #L := by
    have h := hlow T hT
    rwa [numPaths, Set.ncard_eq_toFinset_card _ hfin, ← Real.exp_mul] at h
  set m := ⌊Real.exp ((r + C * lam / 2) * N)⌋₊
  -- the numbers of times the symbols occur
  let cnt : List A → A → ℕ := fun w a ↦ w.count a
  let t : Finset (A → ℕ) := Fintype.piFinset fun _ ↦ range (⌊T / δ⌋₊ + 1)
  have hcnt : ∀ w ∈ L, cnt w ∈ t := fun w hw ↦ by
    refine Fintype.mem_piFinset.2 fun a ↦ ?_
    rw [mem_range, Nat.lt_succ_iff]
    refine List.count_le_length.trans (Nat.le_floor ?_)
    rw [le_div_iff₀ hδ]
    exact (ch.length_mul_le_duration hdur w).trans (hfin.mem_toFinset.1 hw).2
  have hcntdur : ∀ w, ch.duration w = ∑ a, (cnt w a : ℝ) * ch.dur a := fun w ↦ by
    induction w with
    | nil => simp [cnt]
    | cons b w ih =>
      rw [duration_cons, ih]
      have h : ∀ a, (cnt (b :: w) a : ℝ) * ch.dur a =
          (if a = b then ch.dur a else 0) + cnt w a * ch.dur a := fun a ↦ by
        simp only [cnt, List.count_cons, beq_iff_eq, eq_comm (a := b)]
        split_ifs <;> push_cast <;> ring
      simp [h, sum_add_distrib]
  have hcard : #t * m < #L := by
    have h1 : ((⌊T / δ⌋₊ : ℝ) + 1) ^ Fintype.card A * m < #L := by
      calc ((⌊T / δ⌋₊ : ℝ) + 1) ^ Fintype.card A * m ≤
            ((r / C + lam) / δ * N + 1) ^ Fintype.card A *
              Real.exp ((r + C * lam / 2) * N) := by
            have h2 : (⌊T / δ⌋₊ : ℝ) ≤ T / δ := Nat.floor_le (by positivity)
            have h3 : T / δ = (r / C + lam) / δ * N := by simp only [T]; ring
            have h4 : (m : ℝ) ≤ Real.exp ((r + C * lam / 2) * N) := Nat.floor_le (by positivity)
            have h5 := h2.trans_eq h3
            gcongr
        _ < c * Real.exp (C * lam / 2 * N) * Real.exp ((r + C * lam / 2) * N) := by gcongr
        _ = c * Real.exp (C * T) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2
            simp only [T]
            field_simp
            ring
        _ ≤ _ := hL
    rw [Fintype.card_piFinset, prod_const, card_univ, card_range]
    exact_mod_cast h1
  obtain ⟨n, hnt, hn⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hcnt hcard
  have hmem : ∀ w ∈ ({w ∈ L | cnt w = n} : Finset (List A)),
      ch.runFrom q w = some q ∧ ch.duration w = ∑ a, (n a : ℝ) * ch.dur a ∧ ch.duration w ≤ T := by
    intro w hw
    obtain ⟨hwL, hwn⟩ := mem_filter.1 hw
    refine ⟨(hfin.mem_toFinset.1 hwL).1, ?_, (hfin.mem_toFinset.1 hwL).2⟩
    rw [hcntdur, hwn]
  obtain ⟨w₀, hw₀⟩ := card_pos.1 ((Nat.zero_le m).trans_lt hn)
  exact ⟨∑ a, (n a : ℝ) * ch.dur a, {w ∈ L | cnt w = n}, (hmem w₀ hw₀).2.1 ▸ (hmem w₀ hw₀).2.2,
    Nat.lt_of_floor_lt hn, fun w hw ↦ ⟨(hmem w hw).1, (hmem w hw).2.1⟩⟩

omit [Fintype Q] [Fintype A] [DecidableEq Q] [Fintype α] in
/-- Two signals of the same duration are not both empty, so that duration is positive. -/
theorem duration_pos_of_one_lt_card {F : Finset (List A)} {T : ℝ}
    (hF : ∀ w ∈ F, ch.duration w = T) (hcard : 1 < #F) : 0 < T := by
  obtain ⟨w, hw, w', hw', hne⟩ := one_lt_card.1 hcard
  by_cases h : w = []
  · rw [← hF w' hw']
    exact ch.duration_pos fun h' ↦ hne (h.trans h'.symm)
  · rw [← hF w hw]
    exact ch.duration_pos h

omit [Fintype Q] [Fintype A] [DecidableEq Q] in
/-- **The code of the two groups of blocks.** The blocks of `G` are sent one to one as signals of
the duration `T`, and the others as other signals of one duration between two copies of a signal `s`
of duration `T` that is not used for `G`: the signal `s` tells the receiver that a block outside `G`
follows. -/
private theorem exists_twoGroupCode (p : (Fin N → α) → ℝ) (G : Finset (Fin N → α)) (q : Q)
    {T T₁ : ℝ} {F F₁ : Finset (List A)} (hF : ∀ w ∈ F, ch.runFrom q w = some q ∧ ch.duration w = T)
    (hF₁ : ∀ w ∈ F₁, ch.runFrom q w = some q ∧ ch.duration w = T₁) (hT : 0 < T) (hG : #G < #F)
    (hall : Fintype.card (Fin N → α) ≤ #F₁) :
    ∃ c : ch.BlockCode p, (∀ b, c.enc b ≠ []) ∧ (∀ b ∈ G, c.enc b ∈ F) ∧
      ∀ b, ∃ s ∈ F, ∃ w ∈ F₁, b ∉ G → c.enc b = s ++ (w ++ s) := by
  classical
  obtain ⟨g, hg, hginj⟩ : ∃ g : (Fin N → α) → List A, (∀ b ∈ G, g b ∈ F) ∧
      Set.InjOn g G := by
    obtain ⟨F', hF', hcard⟩ := exists_subset_card_eq hG.le
    let e := equivOfCardEq hcard.symm
    refine ⟨fun b ↦ if h : b ∈ G then e ⟨b, h⟩ else [], fun b hb ↦ ?_, fun b hb b' hb' h ↦ ?_⟩
    · simpa [hb] using hF' (e ⟨b, hb⟩).2
    · have hb1 : b ∈ G := hb
      have hb2 : b' ∈ G := hb'
      simp only [hb1, hb2, dite_eq_left] at h
      simpa using e.injective (Subtype.ext h)
  obtain ⟨s, hsF, hsG⟩ : ∃ s ∈ F, s ∉ G.image g := by
    by_contra! h
    exact absurd (card_le_card (show F ⊆ G.image g from h)) (not_le.2 (card_image_le.trans_lt hG))
  obtain ⟨h, hh⟩ : ∃ h : (Fin N → α) ↪ List A, ∀ b, h b ∈ F₁ := by
    have : Fintype.card (Fin N → α) ≤ Fintype.card F₁ := by simpa using hall
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le this
    exact ⟨e.trans (Function.Embedding.subtype _), fun b ↦ (e b).2⟩
  let enc : (Fin N → α) → List A := fun b ↦ if b ∈ G then g b else s ++ (h b ++ s)
  have hencG : ∀ b ∈ G, enc b = g b := fun b hb ↦ ite_eq_left hb
  have hencN : ∀ b, b ∉ G → enc b = s ++ (h b ++ s) := fun b hb ↦ ite_eq_right hb
  have hsT := (hF s hsF).2
  have hdurG : ∀ b ∈ G, ch.duration (enc b) = T := fun b hb ↦ by
    rw [hencG b hb, (hF _ (hg b hb)).2]
  have hdurN : ∀ b, b ∉ G → ch.duration (enc b) = T + (T₁ + T) := fun b hb ↦ by
    rw [hencN b hb, duration_append, duration_append, hsT, (hF₁ _ (hh b)).2]
  have hT₁ : ∀ _b : Fin N → α, 0 ≤ T₁ := fun b ↦ (hF₁ _ (hh b)).2 ▸ ch.duration_nonneg _
  have hne : ∀ b, enc b ≠ [] := fun b hb ↦ by
    have h1 := congrArg ch.duration hb
    rw [duration_nil] at h1
    by_cases hbG : b ∈ G
    · rw [hdurG b hbG] at h1
      linarith
    · rw [hdurN b hbG] at h1
      linarith [hT₁ b]
  refine ⟨ofPrefixFree p enc q (fun b _ ↦ ?_) (fun b _ ↦ hne b) fun b b' _ _ hbb ↦ ?_, hne,
    fun b hb ↦ (hencG b hb).symm ▸ hg b hb, fun b ↦ ⟨s, hsF, h b, hh b, hencN b⟩⟩
  · by_cases hbG : b ∈ G
    · rw [hencG b hbG]
      exact (hF _ (hg b hbG)).1
    · rw [hencN b hbG, ch.runFrom_append_of_eq (hF s hsF).1,
        ch.runFrom_append_of_eq (hF₁ _ (hh b)).1]
      exact (hF s hsF).1
  · by_cases hb : b ∈ G <;> by_cases hb' : b' ∈ G
    · have h1 := eq_of_prefix_of_duration_eq hbb List.prefix_rfl
        ((hdurG b hb).trans (hdurG b' hb').symm)
      rw [hencG b hb, hencG b' hb'] at h1
      exact hginj hb hb' h1
    · rw [hencG b hb, hencN b' hb'] at hbb
      have h1 := eq_of_prefix_of_duration_eq hbb (List.prefix_append s _)
        ((hF _ (hg b hb)).2.trans hsT.symm)
      exact absurd (mem_image.2 ⟨b, hb, h1⟩) hsG
    · obtain ⟨t, ht⟩ := hbb
      have h1 := congrArg ch.duration ht
      rw [duration_append, hdurN b hb, hdurG b' hb'] at h1
      linarith [ch.duration_nonneg t, hT₁ b]
    · have h1 := eq_of_prefix_of_duration_eq hbb List.prefix_rfl
        ((hdurN b hb).trans (hdurN b' hb').symm)
      rw [hencN b hb, hencN b' hb'] at h1
      exact h.injective (List.append_cancel_right (List.append_cancel_left h1))

/-- The blocks that are not typical have a small probability, and the typical blocks are at most
`e^{(H + η) N}`. -/
private theorem exists_typical [DecidableEq α] {S : Type*} [Fintype S] [DecidableEq S]
    (src : UnifilarSource S α) (hirr : src.stateMatrix.IsIrreducible) {π : S → ℝ}
    (hπ : MarkovChain.IsStationary src.stateMatrix π) {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ) :
    ∀ᶠ N : ℕ in atTop, ∃ G : Finset (Fin N → α),
      (#G : ℝ) ≤ Real.exp ((src.entropy π + η) * N) ∧
        ∑ b with b ∉ G, src.wordProb π b < τ := by
  filter_upwards [(src.isEquipartitioned_wordProb hirr hπ η hη).eventually_lt_const hτ,
    eventually_ge_atTop 1] with N hN hN1
  have hp := WordSum.isProb_wordProb src ⟨hπ.1, hπ.2.1⟩ N
  refine ⟨typicalSet (fun N (w : Fin N → α) ↦ src.wordProb π w) (src.entropy π) η N, ?_, ?_⟩
  · rw [mul_comm]
    exact card_typicalSet_le (p := fun N (w : Fin N → α) ↦ src.wordProb π w) hp.1 hp.2 hN1
  · refine lt_of_eq_of_lt (sum_congr ?_ fun _ _ ↦ rfl) hN
    ext b
    simp only [mem_filter]

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **The coding theorem for a noiseless channel.** For an irreducible unifilar source with
stationary law `π` and entropy `H > 0` per letter, and a channel of capacity `C > 0`, block codes
reach every rate below `C / H`. The typical blocks are sent one to one as signals of one
duration, at most `(H / C + lam) N`, and the other blocks as longer signals between
two copies of a signal that is not used for the typical blocks. -/
theorem exists_rate_ge (src : UnifilarSource S α) (hirr : src.stateMatrix.IsIrreducible)
    {π : S → ℝ} (hπ : MarkovChain.IsStationary src.stateMatrix π) (hH : 0 < src.entropy π)
    {C : ℝ} (hC : ch.HasCapacity C) (hCpos : 0 < C) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (c : ch.BlockCode fun b : Fin M → α ↦ src.wordProb π b),
      C / src.entropy π - ε ≤ c.rate := by
  classical
  set H := src.entropy π
  have hπ' : (∀ s, 0 ≤ π s) ∧ ∑ s, π s = 1 := ⟨hπ.1, hπ.2.1⟩
  -- the choice of the margin `lam`
  obtain ⟨lam, hrate, hlam⟩ : ∃ lam : ℝ, C / H - ε < 1 / (H / C + 2 * lam) ∧ 0 < lam := by
    have hcont : ContinuousAt (fun lam : ℝ ↦ 1 / (H / C + 2 * lam)) 0 := by
      refine continuousAt_const.div (by fun_prop) ?_
      simpa using (div_pos hH hCpos).ne'
    have h0 : C / H - ε < 1 / (H / C + 2 * 0) := by
      rw [mul_zero, add_zero, one_div_div]
      linarith
    exact ((hcont.eventually_const_lt h0).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  set r := Real.log (Fintype.card α)
  have hr : 0 ≤ r := Real.log_natCast_nonneg _
  set M := 2 * (H / C + lam) + (r / C + lam)
  have hM : 0 < M := by positivity
  obtain ⟨q, hq⟩ := exists_state_eventually_signals hC hCpos
  obtain ⟨κ, hκ, hhigh⟩ := hq H hH.le lam hlam
  obtain ⟨κ₁, hκ₁, hlow⟩ := hq r hr lam hlam
  obtain ⟨N, ⟨T, F, hT, hFcard, hF⟩, ⟨T₁, F₁, hT₁, hF₁card, hF₁⟩, ⟨G, hGcard, hGprob⟩, hN⟩ :=
    (hhigh.and (hlow.and ((exists_typical src hirr hπ hκ
      (show 0 < lam / M by positivity)).and (eventually_ge_atTop 1)))).exists
  have hN' : (0 : ℝ) < N := by positivity
  have hp := WordSum.isProb_wordProb src hπ' N
  have hTpos : 0 < T := by
    refine duration_pos_of_one_lt_card (fun w hw ↦ (hF w hw).2) ?_
    have h2 : (1 : ℝ) < #F := (Real.one_le_exp (by positivity)).trans_lt hFcard
    exact_mod_cast h2
  have hall : Fintype.card (Fin N → α) ≤ #F₁ := by
    have hα : 0 < Fintype.card α := by
      rw [Fintype.card_pos_iff]
      by_contra h
      rw [not_nonempty_iff] at h
      have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
      simpa using hp.2
    have h1 : (Fintype.card (Fin N → α) : ℝ) ≤ Real.exp ((r + κ₁) * N) := by
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, add_mul, Real.exp_add, mul_comm r,
        Real.exp_natCast_mul, Real.exp_log (by exact_mod_cast hα)]
      exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
    exact_mod_cast h1.trans hF₁card.le
  obtain ⟨c, hne, hcG, hcN⟩ := exists_twoGroupCode (fun b ↦ src.wordProb π b) G q hF hF₁ hTpos
    (by exact_mod_cast hGcard.trans_lt hFcard) hall
  refine ⟨N, c, hrate.le.trans ?_⟩
  have hd := c.meanDuration_pos hp fun b _ ↦ hne b
  -- the mean duration of a codeword
  have hdur : c.meanDuration ≤ (H / C + 2 * lam) * N := by
    have h1 : ∀ b, src.wordProb π b * ch.duration (c.enc b) ≤
        src.wordProb π b * ((H / C + lam) * N) +
          if b ∉ G then src.wordProb π b * (M * N) else 0 := by
      intro b
      by_cases hb : b ∈ G
      · simp only [hb, not_true_eq_false, ite_false, add_zero]
        exact mul_le_mul_of_nonneg_left ((hF _ (hcG b hb)).2.trans_le hT) (hp.1 b)
      · simp only [hb, not_false_eq_true, ite_true]
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (hp.1 b)
        obtain ⟨s, hs, w, hw, h⟩ := hcN b
        rw [h hb, duration_append, duration_append]
        have h2 := (hF s hs).2.trans_le hT
        have h3 := (hF₁ w hw).2.trans_le hT₁
        have h4 : 0 ≤ (H / C + lam) * N := by positivity
        simp only [M]
        linarith
    refine (sum_le_sum fun b _ ↦ h1 b).trans ?_
    rw [sum_add_distrib, ← sum_mul, hp.2, one_mul, ← sum_filter, ← sum_mul]
    have h2 : (∑ b with b ∉ G, src.wordProb π b) * (M * N) ≤ lam / M * (M * N) :=
      mul_le_mul_of_nonneg_right hGprob.le (by positivity)
    have h3 : lam / M * (M * N) = lam * N := by field_simp
    linarith
  rw [rate, div_le_div_iff₀ (by positivity) hd]
  linarith

end BlockCode

end ConstrainedChannel

end InformationTheory
