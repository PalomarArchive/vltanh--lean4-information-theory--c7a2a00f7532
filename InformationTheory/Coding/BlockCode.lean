module

public import InformationTheory.Constrained.SignalEntropy
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.InformationTheory.Coding.PrefixFree
public import InformationTheory.Constrained.Basic
public import InformationTheory.Entropy.Properties
public import InformationTheory.Sources.Unifilar

/-! # Block codes into a channel with constraints

A block code of length `N` sends each block of `N` letters of a source as a signal of a channel with
constraints. The blocks of the source are sent one after another, so the code must make every
concatenation of codewords an allowed signal (from a fixed state of the channel, `start`) and must
let the receiver recover the sequence of blocks from the concatenated signal: the code is uniquely
decodable. Its rate is `N` divided by the mean duration of a codeword, in letters of the source per
unit of time.

For a source of entropy `H` per letter and a channel of capacity `C` per unit of time, no block code
has a rate above `C / H`, and block codes of rates arbitrarily close to `C / H` exist (Shannon's
fundamental theorem for a noiseless channel, 1948).

The converse holds because the entropy per unit time of the input of the channel is at most the
capacity: when the blocks follow one another independently, the signal of `k` blocks has `k` times
the entropy and `k` times the mean duration of the signal of one block. The codes that approach
`C / H` divide the blocks into the typical ones, at most `e^{(H + η) N}`, and the others, of small
total probability; the typical blocks are sent one to one as signals of duration at most
`(H / C + lam) N`, and the others as longer signals between two copies of a signal not used for the
typical ones (Shannon 1948). The codewords of a uniquely decodable code also satisfy the inequality
`∑_b e^{-C d(b)} ≤ 1`, `d(b)` their durations (McMillan 1956, for channels with constraints
Csiszár 1969).

## Main definitions

* `ConstrainedChannel.BlockCode ch α N`
* `BlockCode.meanDuration c p`, `BlockCode.rate c p`
* `BlockCode.ofPrefixFree`: the code of codewords none of which is a prefix of another.

## Main results

* `BlockCode.entropyMap_enc`: the signal of a block has the entropy of the block.
* `BlockCode.sum_exp_neg_mul_duration_le_one`: the Kraft-McMillan inequality for the channel.
* `BlockCode.entropy_le_mul_meanDuration`: the entropy of the blocks is at most `C` times the mean
  duration.
* `BlockCode.rate_le`: no block code exceeds `C / H`.
* `BlockCode.exists_state_eventually_signals`: more than `e^{r N}` signals of the same number of
  symbols, from a state back to it, of duration at most `(r / C + lam) N`.
* `BlockCode.exists_rate_ge`: block codes reach rates arbitrarily close to `C / H`.
-/

@[expose] public section

open Filter Topology Finset

namespace InformationTheory

namespace ConstrainedChannel

variable {Q A : Type*}

/-- A uniquely decodable block code of length `N`, from the letters `α` into the channel `ch`: each
block `b` of `N` letters is sent as the signal `enc b`; every concatenation of codewords may be sent
from the state `start`; and distinct sequences of blocks give distinct concatenations. -/
structure BlockCode (ch : ConstrainedChannel Q A) (α : Type*) (N : ℕ) where
  /-- The codeword of a block. -/
  enc : (Fin N → α) → List A
  /-- The state of the channel in which transmission starts. -/
  start : Q
  isAllowedFrom_flatMap : ∀ L : List (Fin N → α), ch.IsAllowedFrom start (L.flatMap enc)
  injective_flatMap : Function.Injective fun L : List (Fin N → α) ↦ L.flatMap enc

namespace BlockCode

variable {ch : ConstrainedChannel Q A} {α : Type*} [Fintype α] {N : ℕ}

/-- The mean duration of a codeword when the blocks have the law `p`. -/
noncomputable def meanDuration (c : ch.BlockCode α N) (p : (Fin N → α) → ℝ) : ℝ :=
  ∑ b, p b * ch.duration (c.enc b)

/-- The rate of the code when the blocks have the law `p`: `N` letters per mean duration of a
codeword, in letters per unit of time. -/
noncomputable def rate (c : ch.BlockCode α N) (p : (Fin N → α) → ℝ) : ℝ :=
  N / c.meanDuration p

omit [Fintype α] in
theorem injective_enc (c : ch.BlockCode α N) : Function.Injective c.enc := fun b b' h ↦ by
  have := c.injective_flatMap (a₁ := [b]) (a₂ := [b']) (by simpa using h)
  simpa using this

/-- A code whose codewords lead from a state back to it, are not empty, and none of which is a
prefix of another, is uniquely decodable. -/
def ofPrefixFree (enc : (Fin N → α) → List A) (q : Q) (hq : ∀ b, ch.runFrom q (enc b) = some q)
    (hne : ∀ b, enc b ≠ []) (hpre : ∀ b b', enc b <+: enc b' → b = b') : ch.BlockCode α N where
  enc := enc
  start := q
  isAllowedFrom_flatMap L := by
    have h : ch.runFrom q (L.flatMap enc) = some q := by
      induction L with
      | nil => rfl
      | cons b L ih => rw [List.flatMap_cons, ch.runFrom_append_of_eq (hq b), ih]
    rw [IsAllowedFrom, h]
    rfl
  injective_flatMap L L' h := by
    have hinj : Function.Injective enc := fun b b' h ↦ hpre b b' (h ▸ List.prefix_rfl)
    have hS : IsPrefixFree (Set.range enc) := by
      rintro _ ⟨b, rfl⟩ _ ⟨b', rfl⟩ h
      rw [hpre b b' h]
    refine hinj.list_map (hS.isUniquelyDecodable ?_ (L.map enc) (L'.map enc) ?_ ?_ ?_)
    · rintro ⟨b, hb⟩
      exact hne b hb
    · simp
    · simp
    · simpa [List.flatMap_def] using h

/-- The mean duration of the codewords is positive when no codeword is empty. -/
theorem meanDuration_pos (c : ch.BlockCode α N) {p : (Fin N → α) → ℝ}
    (hp : (∀ b, 0 ≤ p b) ∧ ∑ b, p b = 1) (hne : ∀ b, c.enc b ≠ []) : 0 < c.meanDuration p := by
  refine (sum_nonneg fun b _ ↦ mul_nonneg (hp.1 b) (ch.duration_nonneg _)).lt_of_ne fun h ↦ ?_
  have h0 := (sum_eq_zero_iff_of_nonneg fun b _ ↦
    mul_nonneg (hp.1 b) (ch.duration_nonneg (c.enc b))).1 h.symm
  have : ∑ b, p b = 0 := sum_eq_zero fun b hb ↦
    (mul_eq_zero.1 (h0 b hb)).resolve_right (ch.duration_pos (hne b)).ne'
  linarith [hp.2]

/-- The codewords of a block code are distinct, so the signal of a block has the entropy of the
block, for every law `p` of the blocks. -/
theorem entropyMap_enc [DecidableEq A] (c : ch.BlockCode α N) (p : (Fin N → α) → ℝ) :
    entropyMap p c.enc = entropy p := by
  exact entropyMap.of_injective p c.injective_enc

variable [Fintype Q] [Fintype A] [DecidableEq Q]

/-- **Kraft-McMillan inequality for a channel with constraints.** If the channel has capacity `C`,
the durations `d(b)` of the codewords of a uniquely decodable code satisfy `∑_b e^{-C d(b)} ≤ 1`.
McMillan's argument: for `y > C`, the powers of `∑_b e^{-y d(b)}` are sums over distinct signals,
and are bounded. -/
theorem sum_exp_neg_mul_duration_le_one {C : ℝ} (hC : ch.HasCapacity C) (c : ch.BlockCode α N) :
    ∑ b, Real.exp (-(C * ch.duration (c.enc b))) ≤ 1 := by
  classical
  -- powers of the sum are sums over concatenations of codewords
  have key : ∀ y > C, ∑ b, Real.exp y ^ (-ch.duration (c.enc b)) ≤ 1 := by
    intro y hy
    obtain ⟨K, hK, hsum⟩ := ch.exists_sum_rpow_neg_duration_le (Real.exp_pos y)
      (hC.perronRoot_lt_one (Real.exp_lt_exp.2 hy))
    have hpow : ∀ k : ℕ, (∑ b, Real.exp y ^ (-ch.duration (c.enc b))) ^ k ≤ K := by
      intro k
      have hinj : Function.Injective fun f : Fin k → Fin N → α ↦ (List.ofFn f).flatMap c.enc :=
        c.injective_flatMap.comp List.ofFn_injective
      have h1 : ∀ f : Fin k → Fin N → α, ∏ i, Real.exp y ^ (-ch.duration (c.enc (f i))) =
          Real.exp y ^ (-ch.duration ((List.ofFn f).flatMap c.enc)) := fun f ↦ by
        rw [duration_flatMap, List.map_ofFn, List.sum_ofFn, ← sum_neg_distrib,
          Real.rpow_sum_of_pos (Real.exp_pos y)]
        rfl
      rw [Fintype.sum_pow]
      simp only [h1]
      rw [← sum_image (f := fun w ↦ Real.exp y ^ (-ch.duration w)) hinj.injOn]
      refine hsum c.start _ fun w hw ↦ ?_
      obtain ⟨f, -, rfl⟩ := mem_image.1 hw
      exact c.isAllowedFrom_flatMap _
    by_contra! h
    obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt h).eventually_gt_atTop K).exists
    exact (hpow k).not_gt hk
  have hlim : Tendsto (fun y ↦ ∑ b, Real.exp (-(y * ch.duration (c.enc b)))) (𝓝[>] C)
      (𝓝 (∑ b, Real.exp (-(C * ch.duration (c.enc b))))) :=
    ((show Continuous fun y : ℝ ↦ ∑ b, Real.exp (-(y * ch.duration (c.enc b))) by
      fun_prop).tendsto C).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim (eventually_of_mem self_mem_nhdsWithin fun y hy ↦ ?_)
  refine (sum_congr rfl fun b _ ↦ ?_).trans_le (key y hy)
  rw [← Real.exp_mul]
  ring_nf

/-- The entropy of the blocks is at most `C` times the mean duration of a codeword, for every law
`p` of the blocks: the entropy per unit time of the input of the channel, when the blocks follow one
another independently with the law `p`, is at most the capacity. -/
theorem entropy_le_mul_meanDuration {C : ℝ} (hC : ch.HasCapacity C) (c : ch.BlockCode α N)
    {p : (Fin N → α) → ℝ} (hp : (∀ b, 0 ≤ p b) ∧ ∑ b, p b = 1) :
    entropy p ≤ C * c.meanDuration p := by
  -- the blocks are the letters of a source with one state, which produces them independently
  let src : UnifilarSource Unit (Fin N → α) :=
    { prob := fun _ ↦ p, prob_nonneg := fun _ ↦ hp.1, sum_prob := fun _ ↦ hp.2,
      next := fun _ _ ↦ () }
  have hπ : MarkovChain.IsStationary src.stateMatrix fun _ ↦ 1 := by
    refine ⟨fun _ ↦ zero_le_one, by simp, funext fun _ ↦ ?_⟩
    simp [Matrix.vecMul, dotProduct, UnifilarSource.stateMatrix, src, hp.2]
  have h := entropy_le_mul_meanDuration_letter hC src hπ c.enc
    (fun k w _ ↦ ⟨c.start, c.isAllowedFrom_flatMap _⟩)
    fun k ↦ c.injective_flatMap.comp List.ofFn_injective
  simpa [UnifilarSource.entropy, src, meanDuration] using h

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **Converse of the coding theorem.** For a unifilar source with stationary law `π` and entropy
`H > 0` per letter, and a channel of capacity `C`, every block code of length `N ≥ 1` has a rate at
most `C / H`. -/
theorem rate_le (src : UnifilarSource S α) {π : S → ℝ}
    (hπ : MarkovChain.IsStationary src.stateMatrix π) (hH : 0 < src.entropy π) {C : ℝ}
    (hC : ch.HasCapacity C) (hN : 1 ≤ N) (c : ch.BlockCode α N) :
    c.rate (src.wordProb π) ≤ C / src.entropy π := by
  have hN' : (0 : ℝ) < N := by positivity
  have hπ' : (∀ s, 0 ≤ π s) ∧ ∑ s, π s = 1 := ⟨hπ.1, hπ.2.1⟩
  have h1 := c.entropy_le_mul_meanDuration hC (WordSum.isProb_wordProb src hπ' N)
  rw [WordSum.entropy_wordProb src hπ'] at h1
  have h2 : N * src.entropy π ≤ C * c.meanDuration (src.wordProb π) :=
    (mul_le_mul_of_nonneg_left (src.entropy_le_blockEntropy hπ hN) hN'.le).trans h1
  have h3 : 0 < C * c.meanDuration (src.wordProb π) := (mul_pos hN' hH).trans_le h2
  have hd : 0 < c.meanDuration (src.wordProb π) := pos_of_mul_pos_right h3 hC.nonneg
  rwa [rate, div_le_div_iff₀ hd hH]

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

omit [Fintype α] in
/-- **Enough signals of a fixed number of symbols.** For a channel of capacity `C > 0`, some state
`q` has, for every `r ≥ 0`, `lam > 0` and all large `N`, more than `e^{r N}` signals of the same
number of symbols that lead from `q` back to `q` and have a duration at most `(r / C + lam) N`. The
number of signals of duration at most `T` from `q` to `q` grows like `e^{C T}`, and their numbers of
symbols take at most `T / δ + 1` values, `δ` the least duration of a symbol. -/
theorem exists_state_eventually_signals {C : ℝ} (hC : ch.HasCapacity C) (hCpos : 0 < C) :
    ∃ q : Q, ∀ r : ℝ, 0 ≤ r → ∀ lam : ℝ, 0 < lam → ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ N : ℕ in atTop,
      ∃ (n : ℕ) (F : Finset (List A)), Real.exp ((r + κ) * N) < #F ∧
        ∀ w ∈ F, ch.runFrom q w = some q ∧ w.length = n ∧ ch.duration w ≤ (r / C + lam) * N := by
  classical
  obtain ⟨q, c, hc, hlow⟩ := ch.exists_le_numPaths_self (Real.one_le_exp hC.nonneg)
    (hC.perronRoot_exp (hC.hasCycle hCpos)).ge
  obtain ⟨δ, hδ, hdur⟩ := ch.exists_pos_le_dur
  refine ⟨q, fun r hr lam hlam ↦ ⟨C * lam / 2, by positivity, ?_⟩⟩
  filter_upwards [eventually_linear_lt_exp ((r / C + lam) / δ) hc
    (show 0 < C * lam / 2 by positivity)] with N hN
  set T := (r / C + lam) * N
  have hT : 0 ≤ T := by positivity
  have hfin := ch.finite_setOf_duration_mem (bddAbove_Iic (a := T))
    fun w ↦ ch.runFrom q w = some q
  set L := hfin.toFinset
  have hL : c * Real.exp (C * T) ≤ #L := by
    have h := hlow T hT
    rwa [numPaths, Set.ncard_eq_toFinset_card _ hfin, ← Real.exp_mul] at h
  set m := ⌊Real.exp ((r + C * lam / 2) * N)⌋₊
  have hlen : ∀ w ∈ L, w.length ∈ range (⌊T / δ⌋₊ + 1) := fun w hw ↦ by
    rw [mem_range, Nat.lt_succ_iff]
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hδ]
    exact (ch.length_mul_le_duration hdur w).trans (hfin.mem_toFinset.1 hw).2
  have hcard : #(range (⌊T / δ⌋₊ + 1)) * m < #L := by
    have h1 : ((⌊T / δ⌋₊ : ℝ) + 1) * m < #L := by
      calc ((⌊T / δ⌋₊ : ℝ) + 1) * m ≤
            ((r / C + lam) / δ * N + 1) * Real.exp ((r + C * lam / 2) * N) := by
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
    rw [card_range]
    exact_mod_cast h1
  obtain ⟨n, -, hn⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hlen hcard
  refine ⟨n, {w ∈ L | w.length = n}, Nat.lt_of_floor_lt hn, fun w hw ↦ ?_⟩
  obtain ⟨hwL, hwn⟩ := mem_filter.1 hw
  exact ⟨(hfin.mem_toFinset.1 hwL).1, hwn, (hfin.mem_toFinset.1 hwL).2⟩

omit [Fintype Q] [Fintype A] [DecidableEq Q] in
/-- **The code of the two groups of blocks.** The blocks of `G` are sent one to one as signals of
`n` symbols, and the others as other signals of a fixed number of symbols between two copies of a
signal `s` of `n` symbols that is not used for `G`: the signal `s` tells the receiver that a block
outside `G` follows. -/
private theorem exists_twoGroupCode (G : Finset (Fin N → α)) (q : Q) {n n₁ : ℕ}
    {F F₁ : Finset (List A)} (hF : ∀ w ∈ F, ch.runFrom q w = some q ∧ w.length = n)
    (hF₁ : ∀ w ∈ F₁, ch.runFrom q w = some q ∧ w.length = n₁) (hn : 0 < n) (hG : #G < #F)
    (hall : Fintype.card (Fin N → α) ≤ #F₁) :
    ∃ c : ch.BlockCode α N, (∀ b, c.enc b ≠ []) ∧ (∀ b ∈ G, c.enc b ∈ F) ∧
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
  have hsn := (hF s hsF).2
  have hne : ∀ b, enc b ≠ [] := fun b hb ↦ by
    have h1 := congrArg List.length hb
    by_cases hbG : b ∈ G
    · rw [hencG b hbG, (hF _ (hg b hbG)).2] at h1
      simp at h1
      omega
    · rw [hencN b hbG] at h1
      simp [hsn] at h1
      omega
  refine ⟨ofPrefixFree enc q (fun b ↦ ?_) hne fun b b' hbb ↦ ?_, hne,
    fun b hb ↦ (hencG b hb).symm ▸ hg b hb, fun b ↦ ⟨s, hsF, h b, hh b, hencN b⟩⟩
  · by_cases hbG : b ∈ G
    · rw [hencG b hbG]
      exact (hF _ (hg b hbG)).1
    · rw [hencN b hbG, ch.runFrom_append_of_eq (hF s hsF).1,
        ch.runFrom_append_of_eq (hF₁ _ (hh b)).1]
      exact (hF s hsF).1
  · have hlen := hbb.length_le
    by_cases hb : b ∈ G <;> by_cases hb' : b' ∈ G
    · rw [hencG b hb, hencG b' hb'] at hbb
      exact hginj hb hb' (hbb.eq_of_length (by rw [(hF _ (hg b hb)).2, (hF _ (hg b' hb')).2]))
    · rw [hencG b hb, hencN b' hb'] at hbb
      have h1 := (List.prefix_of_prefix_length_le hbb (List.prefix_append s _)
        (by rw [(hF _ (hg b hb)).2, hsn])).eq_of_length (by rw [(hF _ (hg b hb)).2, hsn])
      exact absurd (mem_image.2 ⟨b, hb, h1⟩) hsG
    · rw [hencN b hb, hencG b' hb', (hF _ (hg b' hb')).2] at hlen
      simp [hsn] at hlen
      omega
    · rw [hencN b hb, hencN b' hb'] at hbb
      have h1 := hbb.eq_of_length (by simp [(hF₁ _ (hh b)).2, (hF₁ _ (hh b')).2])
      exact h.injective (List.append_cancel_right (List.append_cancel_left h1))

/-- The blocks that are not typical have a small probability, and the typical blocks are at most
`e^{(H + η) N}`. -/
private theorem exists_typical [DecidableEq α] (src : UnifilarSource S α)
    (hirr : src.stateMatrix.IsIrreducible) {π : S → ℝ}
    (hπ : MarkovChain.IsStationary src.stateMatrix π) {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ) :
    ∀ᶠ N : ℕ in atTop, ∃ G : Finset (Fin N → α),
      (#G : ℝ) ≤ Real.exp ((src.entropy π + η) * N) ∧
        ∑ b with b ∉ G, src.wordProb π b < τ := by
  classical
  filter_upwards [(src.tendsto_sum_wordProb_not_typical hirr hπ hη).eventually_lt_const hτ,
    eventually_ge_atTop 1] with N hN hN1
  have hN' : (0 : ℝ) < N := by positivity
  have hp := WordSum.isProb_wordProb src ⟨hπ.1, hπ.2.1⟩ N
  refine ⟨({w | 0 < src.wordProb π w ∧
    |Real.log (src.wordProb π w)⁻¹ / N - src.entropy π| < η} : Finset (Fin N → α)), ?_, ?_⟩
  · set G := ({w | 0 < src.wordProb π w ∧
      |Real.log (src.wordProb π w)⁻¹ / N - src.entropy π| < η} : Finset (Fin N → α))
    have h1 : ∀ w ∈ G, Real.exp (-((src.entropy π + η) * N)) ≤ src.wordProb π w := by
      intro w hw
      obtain ⟨-, h0, h⟩ := mem_filter.1 hw
      have h2 := (abs_lt.1 h).2
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hN', Real.log_inv] at h2
      rw [← Real.le_log_iff_exp_le h0]
      linarith
    have h2 := (card_nsmul_le_sum G _ _ h1).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ G) fun w _ _ ↦ hp.1 w)
    rwa [hp.2, nsmul_eq_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at h2
  · simpa using hN

/-- **The coding theorem for a noiseless channel.** For an irreducible unifilar source with
stationary law `π` and entropy `H > 0` per letter, and a channel of capacity `C > 0`, block codes
reach every rate below `C / H`. The typical blocks are sent one to one as signals of one number of
symbols and of duration at most `(H / C + lam) N`, and the other blocks as longer signals between
two copies of a signal that is not used for the typical blocks. -/
theorem exists_rate_ge (src : UnifilarSource S α) (hirr : src.stateMatrix.IsIrreducible)
    {π : S → ℝ} (hπ : MarkovChain.IsStationary src.stateMatrix π) (hH : 0 < src.entropy π)
    {C : ℝ} (hC : ch.HasCapacity C) (hCpos : 0 < C) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (c : ch.BlockCode α M), C / src.entropy π - ε ≤ c.rate (src.wordProb π) := by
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
  obtain ⟨N, ⟨n, F, hFcard, hF⟩, ⟨n₁, F₁, hF₁card, hF₁⟩, ⟨G, hGcard, hGprob⟩, hN⟩ :=
    (hhigh.and (hlow.and ((exists_typical src hirr hπ hκ
      (show 0 < lam / M by positivity)).and (eventually_ge_atTop 1)))).exists
  have hN' : (0 : ℝ) < N := by positivity
  have hp := WordSum.isProb_wordProb src hπ' N
  have hn : 0 < n := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    have h1 : #F ≤ 1 := card_le_one.2 fun w hw w' hw' ↦ by
      rw [List.eq_nil_of_length_eq_zero ((hF w hw).2.1.trans h0),
        List.eq_nil_of_length_eq_zero ((hF w' hw').2.1.trans h0)]
    have h2 : (1 : ℝ) < #F := (Real.one_le_exp (by positivity)).trans_lt hFcard
    exact absurd (Nat.one_lt_cast.1 h2) (not_lt.2 h1)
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
  obtain ⟨c, hne, hcG, hcN⟩ := exists_twoGroupCode G q (fun w hw ↦ ⟨(hF w hw).1, (hF w hw).2.1⟩)
    (fun w hw ↦ ⟨(hF₁ w hw).1, (hF₁ w hw).2.1⟩) hn
    (by exact_mod_cast hGcard.trans_lt hFcard) hall
  refine ⟨N, c, hrate.le.trans ?_⟩
  have hd := c.meanDuration_pos hp hne
  -- the mean duration of a codeword
  have hdur : c.meanDuration (src.wordProb π) ≤ (H / C + 2 * lam) * N := by
    have h1 : ∀ b, src.wordProb π b * ch.duration (c.enc b) ≤
        src.wordProb π b * ((H / C + lam) * N) +
          if b ∉ G then src.wordProb π b * (M * N) else 0 := by
      intro b
      by_cases hb : b ∈ G
      · simp only [hb, not_true_eq_false, ite_false, add_zero]
        exact mul_le_mul_of_nonneg_left (hF _ (hcG b hb)).2.2 (hp.1 b)
      · simp only [hb, not_false_eq_true, ite_true]
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (hp.1 b)
        obtain ⟨s, hs, w, hw, h⟩ := hcN b
        rw [h hb, duration_append, duration_append]
        have h2 := (hF s hs).2.2
        have h3 := (hF₁ w hw).2.2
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
