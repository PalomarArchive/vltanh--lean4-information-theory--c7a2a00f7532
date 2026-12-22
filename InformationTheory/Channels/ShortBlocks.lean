module

public import InformationTheory.Channels.Fano
public import InformationTheory.Channels.MemoryCode
public import InformationTheory.Channels.Memoryless
public import InformationTheory.Channels.MemorylessProduct
public import Mathlib.Data.Fin.Tuple.Take

/-! # Codes with short blocks make errors

Let any two inputs of a memoryless channel be possible causes of the same output (as when all its
transition probabilities are positive). Two different messages, sent as any two blocks of at most
`n` symbols, are then received as the same block with a probability that is at least a constant
`ε > 0`, which depends on the channel and on `n` alone, and one of them is decoded wrongly
(`MemorylessChannel.exists_pos_le_error`).

So a code that sends a source of positive entropy block after block, in blocks of at most `n`
symbols, has a frequency of errors at least a constant `ε > 0`, whatever the number of letters of a
block, the memory of the transmitter and the number of blocks
(`MemoryCode.exists_pos_le_errorFreq`): a small frequency of errors needs long blocks. The receiver
decodes each block by itself. For each letter of a block and each state of the memory of the
transmitter, all the values of the letter but one are received wrongly with a probability at least
`w ^ n`. This value is a guess of the letter from the blocks before, and by Fano's inequality every
such guess is wrong with a probability bounded below, since the entropy of the letter given all the
letters before it is at least the entropy of the source.

## Main results

* `MemorylessChannel.exists_pos_le_error`
* `MemoryCode.exists_pos_le_errorFreq`
-/

@[expose] public section

open Filter Topology Finset

namespace InformationTheory

namespace MemorylessChannel

variable {X Y : Type*} [Finite X] [Fintype Y] (ch : MemorylessChannel X Y)

/-- A common lower bound of the probabilities with which two inputs are received as a common
output. -/
private theorem exists_pos_le_prob (hconf : ∀ i i', ∃ j, 0 < ch.prob i j ∧ 0 < ch.prob i' j) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 ∧ ∀ i i', ∃ j, w ≤ ch.prob i j ∧ w ≤ ch.prob i' j := by
  choose f hf hf' using hconf
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨1, one_pos, le_rfl, fun i ↦ hX.elim i⟩
  obtain ⟨z, hz⟩ := Finite.exists_min fun z : X × X ↦
    min (ch.prob z.1 (f z.1 z.2)) (ch.prob z.2 (f z.1 z.2))
  refine ⟨min (min (ch.prob z.1 (f z.1 z.2)) (ch.prob z.2 (f z.1 z.2))) 1,
    lt_min (lt_min (hf _ _) (hf' _ _)) one_pos, min_le_right _ _, fun i i' ↦ ⟨f i i', ?_, ?_⟩⟩
  · exact (min_le_left _ _).trans ((hz (i, i')).trans (min_le_left _ _))
  · exact (min_le_left _ _).trans ((hz (i, i')).trans (min_le_right _ _))

omit [Finite X] in
/-- Of two blocks of `n` inputs for which a receiver should take different decisions, one leads it
to a wrong decision with a probability at least `w ^ n`. -/
private theorem pow_le_error {w : ℝ} (hw : 0 < w)
    (hconf : ∀ i i', ∃ j, w ≤ ch.prob i j ∧ w ≤ ch.prob i' j) {ι : Type*} [DecidableEq ι] {n : ℕ}
    (g : (Fin n → Y) → ι) (x x' : Fin n → X) {a a' : ι} (ha : a ≠ a') :
    w ^ n ≤ ∑ y with g y ≠ a, ch.blockProb x y ∨ w ^ n ≤ ∑ y with g y ≠ a', ch.blockProb x' y := by
  choose f hf hf' using hconf
  have hpow : ∀ (z : Fin n → X) (y : Fin n → Y), (∀ k, w ≤ ch.prob (z k) (y k)) →
      w ^ n ≤ ch.blockProb z y := fun z y h ↦ by
    simpa [MemorylessChannel.blockProb] using Finset.prod_le_prod₀ (s := univ)
      (f := fun _ : Fin n ↦ w) (fun _ _ ↦ hw.le) fun k _ ↦ h k
  have hsum : ∀ (z : Fin n → X) (b : ι) (y : Fin n → Y), g y ≠ b →
      ch.blockProb z y ≤ ∑ y with g y ≠ b, ch.blockProb z y := fun z b y hy ↦
    single_le_sum (f := fun y ↦ ch.blockProb z y)
      (fun y _ ↦ prod_nonneg fun k _ ↦ ch.prob_nonneg _ _) (by simpa using hy)
  by_cases h : g (fun k ↦ f (x k) (x' k)) = a
  · exact .inr ((hpow _ _ fun k ↦ hf' _ _).trans (hsum _ _ _ (h ▸ ha)))
  · exact .inl ((hpow _ _ fun k ↦ hf _ _).trans (hsum _ _ _ h))

/-- **Two messages sent as short blocks.** If any two inputs of a memoryless channel can be received
as the same output, there is for each `n` a constant `ε > 0` such that of any two messages of a code
whose blocks have at most `n` symbols, one at least is decoded wrongly with a probability at least
`ε`: with a positive probability the two blocks sent are received as the same block. -/
theorem exists_pos_le_error (hconf : ∀ i i', ∃ j, 0 < ch.prob i j ∧ 0 < ch.prob i' j) (n : ℕ) :
    ∃ ε > 0, ∀ (n' M : ℕ) (c : Fin M → Fin n' → X) (g : (Fin n' → Y) → Fin M), n' ≤ n →
      ∀ m m', m ≠ m' →
        ε ≤ ∑ y with g y ≠ m, ch.blockProb (c m) y ∨
          ε ≤ ∑ y with g y ≠ m', ch.blockProb (c m') y := by
  obtain ⟨w, hw, hw1, h⟩ := ch.exists_pos_le_prob hconf
  exact ⟨w ^ n, pow_pos hw n, fun n' M c g hn m m' hm ↦
    (ch.pow_le_error hw h g (c m) (c m') hm).imp (pow_le_pow_of_le_one hw.le hw1 hn).trans
      (pow_le_pow_of_le_one hw.le hw1 hn).trans⟩

end MemorylessChannel

section Guess

variable {A : Type*} [Fintype A] [DecidableEq A] {p : (N : ℕ) → (Fin N → A) → ℝ}

/-- Fano's inequality for a guess `G` of a letter from the letters before it: the entropy per letter
of a stationary sequence is at most `h(e) + e log (|A| - 1)`, `e` the probability that the guess is
wrong. -/
private theorem IsStationaryLaw.le_fano (hp : IsStationaryLaw p) {H : ℝ}
    (hH : Tendsto (lawBlockEntropy p) atTop (𝓝 H)) {t : ℕ} (G : (Fin t → A) → A) {e : ℝ}
    (he : ∑ B : Fin t → A, ∑ a, p (t + 1) (Fin.snoc B a) * (if a ≠ G B then 1 else 0) = e) :
    H ≤ Real.binEntropy e + e * Real.log (Fintype.card A - 1) := by
  have h1 : H ≤ lawCondEntropy p (t + 1) := by
    obtain ⟨H', h2, h3⟩ := hp.exists_tendsto
    rw [tendsto_nhds_unique hH h3]
    exact le_of_tendsto h2 ((eventually_ge_atTop (t + 1)).mono fun M hM ↦
      hp.antitone_lawCondEntropy (by omega) hM)
  set q : (Fin t → A) × (Fin 1 → A) → ℝ := fun w ↦ p (t + 1) (Fin.snoc w.1 (w.2 0)) with hq
  have hsum1 : ∀ f : A → ℝ, ∑ v : Fin 1 → A, f (v 0) = ∑ a, f a := fun f ↦
    (Equiv.funUnique (Fin 1) A).sum_comp f
  have h2 : condEntropy q = lawCondEntropy p (t + 1) := by
    have hm : ∀ B, marginalFst q B = ∑ a, p (t + 1) (Fin.snoc B a) := fun B ↦
      hsum1 fun a ↦ p (t + 1) (Fin.snoc B a)
    rw [condEntropy, lawCondEntropy, condEntropy, Fintype.sum_prod_type, Fintype.sum_prod_type]
    congr 1
    refine sum_congr rfl fun B _ ↦ ?_
    simp only [hm]
    exact hsum1 fun a ↦ p (t + 1) (Fin.snoc B a) *
      Real.log (p (t + 1) (Fin.snoc B a) / ∑ a, p (t + 1) (Fin.snoc B a))
  have hqp : (∀ w, 0 ≤ q w) ∧ ∑ w, q w = 1 := by
    refine ⟨fun w ↦ hp.nonneg _ _, ?_⟩
    rw [Fintype.sum_prod_type, ← hp.sum_eq_one (t + 1), sum_block_snoc]
    exact sum_congr rfl fun B _ ↦ hsum1 fun a ↦ p (t + 1) (Fin.snoc B a)
  have h3 := condEntropy_le_fano hqp (fun B _ ↦ G B) (e := e) (by
    rw [Fintype.sum_prod_type, Nat.cast_one, one_mul, ← he]
    refine sum_congr rfl fun B _ ↦ ?_
    rw [← hsum1]
    refine sum_congr rfl fun v _ ↦ ?_
    congr 1
    by_cases h : v 0 = G B
    · simp [h]
    · have h' : ¬G B = v 0 := fun h'' ↦ h h''.symm
      simp [h, h', Finset.filter_singleton])
  rw [h2, Nat.cast_one, one_mul] at h3
  exact h1.trans h3

/-- The probability of a wrong guess is bounded below when the entropy is positive. -/
private theorem exists_pos_le_of_le_fano {H : ℝ} (hH : 0 < H) (L : ℝ) :
    ∃ e₀ > 0, ∀ e : ℝ, 0 ≤ e → H ≤ Real.binEntropy e + e * L → e₀ ≤ e := by
  have hc : Continuous fun e : ℝ ↦ Real.binEntropy e + e * L :=
    Real.binEntropy_continuous.add (continuous_id.mul continuous_const)
  have h0 : ∀ᶠ e in 𝓝 (0 : ℝ), Real.binEntropy e + e * L < H :=
    (hc.tendsto 0).eventually (gt_mem_nhds (by simpa using hH))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 h0
  refine ⟨r, hr, fun e he h ↦ ?_⟩
  by_contra! hlt
  exact (hball (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg he])).not_ge h

end Guess

private theorem flattenBlocks_mk {α : Type*} {b k : ℕ} (w : Fin b → Fin k → α) (i : Fin b)
    (j : Fin k) (h : (i : ℕ) * k + j < b * k) : flattenBlocks w ⟨i * k + j, h⟩ = w i j := by
  have h' : finProdFinEquiv.symm ⟨i * k + j, h⟩ = (i, j) := by
    rw [Equiv.symm_apply_eq]
    ext
    simp only [finProdFinEquiv_apply_val]
    ring
  simp only [flattenBlocks, h']

/-- A memoryless channel acts independently on the blocks of a signal. -/
private theorem MemorylessChannel.blockProb_flattenBlocks {X Y : Type*} [Fintype Y]
    (ch : MemorylessChannel X Y) {b n : ℕ} (x : Fin b → Fin n → X) (y : Fin b → Fin n → Y) :
    ch.blockProb (flattenBlocks x) (flattenBlocks y) = ∏ i, ch.blockProb (x i) (y i) := by
  simp only [MemorylessChannel.blockProb, flattenBlocks]
  rw [finProdFinEquiv.symm.prod_comp fun q : Fin b × Fin n ↦ ch.prob (x q.1 q.2) (y q.1 q.2),
    Fintype.prod_prod_type]

namespace MemoryCode

universe u

variable {S E A X Y : Type*} [Fintype S] [Fintype E] [Fintype A] [Fintype X] [Fintype Y]
  [DecidableEq S] [DecidableEq A]

/-- The probability that the letter `j` of a block is not decoded as `a` when the block `x` is
sent. -/
private noncomputable def letterError {M : Type*} {k n : ℕ} (c : MemoryCode M A X Y k n)
    (ch : MemorylessChannel X Y) (x : Fin n → X) (j : Fin k) (a : A) : ℝ :=
  ∑ y with c.dec y j ≠ a, ch.blockProb x y

omit [Fintype X] in
/-- The frequency of errors is the mean over the letters of the probabilities of their errors. -/
private theorem errorFreq_eq_sum_letterError {M : Type*} {k n : ℕ} (c : MemoryCode M A X Y k n)
    (ch : MemorylessChannel X Y) (F : FiniteStateSource S E A) (μ : S → ℝ) (b : ℕ) :
    c.errorFreq ch.toFiniteStateChannel F μ () b =
      (∑ q : Fin b × Fin k, ∑ w : Fin b → Fin k → A, F.letterLaw μ (flattenBlocks w) *
        c.letterError ch (c.signals w q.1) q.2 (w q.1 q.2)) / (b * k) := by
  have h : ∀ (x : Fin b → Fin n → X) (i : Fin b) (f : (Fin n → Y) → ℝ),
      ∑ y : Fin b → Fin n → Y, (∏ i, ch.blockProb (x i) (y i)) * f (y i) =
        ∑ z, ch.blockProb (x i) z * f z := fun x i f ↦
    sum_prod_law_mul_apply (fun i ↦ (ch.blockChannel n).sum_prob (x i)) i f
  rw [errorFreq, ← sum_div]
  congr 1
  simp only [messageLaw, MemorylessChannel.blockProb_toFiniteStateChannel,
    MemorylessChannel.blockProb_flattenBlocks, card_filter, Nat.cast_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun w _ ↦ ?_
  simp only [mul_assoc, ← mul_sum]
  rw [h (c.signals w) q.1 fun z ↦ ((if c.dec z q.2 ≠ w q.1 q.2 then 1 else 0 : ℕ) : ℝ),
    letterError, sum_filter]
  congr 1
  exact sum_congr rfl fun z _ ↦ by split_ifs <;> simp

omit [Fintype X] in
/-- **Short blocks make errors.** Let any two inputs of a memoryless channel be possible causes of
the same output, and let a finite-state source have a stationary law and a positive entropy. For
each `n` there is a constant `ε > 0` such that every code whose blocks have at most `n` symbols has
a frequency of errors at least `ε`, over any number of blocks: whatever the number of letters of a
block and the memory of the transmitter, which may be infinite. -/
theorem exists_pos_le_errorFreq [Finite X] (ch : MemorylessChannel X Y)
    (hconf : ∀ i i', ∃ j, 0 < ch.prob i j ∧ 0 < ch.prob i' j) (F : FiniteStateSource S E A)
    {μ : S → ℝ} (hμ : MarkovChain.IsStationary F.stateMatrix μ) {H : ℝ}
    (hH : Tendsto (F.blockEntropy μ) atTop (𝓝 H)) (hH₀ : 0 < H) (n : ℕ) :
    ∃ ε > 0, ∀ (M : Type u) (k n' b : ℕ) (c : MemoryCode M A X Y k n'), n' ≤ n → 0 < k → 0 < b →
      ε ≤ c.errorFreq ch.toFiniteStateChannel F μ () b := by
  obtain ⟨w, hw, hw1, hcommon⟩ := ch.exists_pos_le_prob hconf
  have hp := F.isStationaryLaw_letterLaw hμ
  set p : (N : ℕ) → (Fin N → A) → ℝ := fun N x ↦ F.letterLaw μ x with hpdef
  have hHp : Tendsto (lawBlockEntropy p) atTop (𝓝 H) :=
    hH.congr fun N ↦ (F.lawBlockEntropy_letterLaw μ N).symm
  obtain ⟨e₀, he₀, hfano⟩ := exists_pos_le_of_le_fano hH₀ (Real.log (Fintype.card A - 1))
  have : Nonempty A := by
    by_contra hA
    rw [not_nonempty_iff] at hA
    have h1 := hp.sum_eq_one 1
    simp at h1
  refine ⟨w ^ n * e₀, mul_pos (pow_pos hw n) he₀, fun M k n' b c hn hk hb ↦ ?_⟩
  have herr₀ : ∀ x j a, 0 ≤ c.letterError ch x j a := fun x j a ↦
    sum_nonneg fun y _ ↦ prod_nonneg fun _ _ ↦ ch.prob_nonneg _ _
  -- in a state of the memory, all the values of a letter but one are often received wrongly
  have hguess : ∀ m j, ∃ a, ∀ u : Fin k → A, u j ≠ a →
      w ^ n ≤ c.letterError ch (c.enc m u) j (u j) := fun m j ↦ by
    by_cases h : ∃ u : Fin k → A, c.letterError ch (c.enc m u) j (u j) < w ^ n
    · obtain ⟨u, hu⟩ := h
      refine ⟨u j, fun u' hu' ↦ ?_⟩
      have hnn := pow_le_pow_of_le_one hw.le hw1 hn
      rcases ch.pow_le_error hw hcommon (fun y ↦ c.dec y j) (c.enc m u') (c.enc m u) hu' with
        h1 | h1
      · exact hnn.trans h1
      · exact absurd (hnn.trans h1) hu.not_ge
    · push Not at h
      exact ⟨Classical.arbitrary A, fun u _ ↦ h u⟩
  choose g hg using hguess
  have hterm : ∀ q : Fin b × Fin k, w ^ n * e₀ ≤ ∑ x : Fin b → Fin k → A,
      F.letterLaw μ (flattenBlocks x) * c.letterError ch (c.signals x q.1) q.2 (x q.1 q.2) := by
    rintro ⟨i, j⟩
    have hik : (i : ℕ) * k + j < b * k := by
      calc (i : ℕ) * k + j < (i + 1) * k := by rw [Nat.add_mul, one_mul]; omega
        _ ≤ b * k := Nat.mul_le_mul_right _ i.2
    have hpre : ∀ (i' : Fin i) (j' : Fin k), (i' : ℕ) * k + j' < i * k + j := fun i' j' ↦ by
      calc (i' : ℕ) * k + j' < (i' + 1) * k := by rw [Nat.add_mul, one_mul]; omega
        _ ≤ i * k := Nat.mul_le_mul_right _ i'.2
        _ ≤ _ := Nat.le_add_right _ _
    -- the guess of the letter from the letters before it
    set G : (Fin (i * k + j) → A) → A := fun B ↦
      g ((List.ofFn fun (i' : Fin i) (j' : Fin k) ↦ B ⟨i' * k + j', hpre i' j'⟩).foldl
        c.next c.start) j with hG
    set f : (Fin (i * k + j + 1) → A) → ℝ := fun v ↦
      if v (Fin.last _) ≠ G (Fin.init v) then 1 else 0 with hf
    have hmem : ∀ x : Fin b → Fin k → A,
        f (fun l ↦ flattenBlocks x ⟨0 + l, by omega⟩) =
          if x i j ≠ g (c.memoryAt x i) j then 1 else 0 := fun x ↦ by
      have h1 : flattenBlocks x ⟨0 + (i * k + j), by omega⟩ = x i j := by
        simpa only [Nat.zero_add] using flattenBlocks_mk x i j hik
      have h2 : (List.ofFn x).take i = List.ofFn fun (i' : Fin i) (j' : Fin k) ↦
          flattenBlocks x ⟨0 + (i' * k + j'), by have := hpre i' j'; omega⟩ := by
        rw [← Fin.ofFn_take_eq_take_ofFn i.2.le]
        congr 1
        funext i' j'
        have := flattenBlocks_mk x (Fin.castLE i.2.le i') j' ((hpre i' j').trans hik)
        simp only [Nat.zero_add]
        exact this.symm
      simp only [hf, hG, memoryAt, h2, Fin.val_last, h1, Fin.init, Fin.val_castSucc]
    calc w ^ n * e₀ ≤ w ^ n * ∑ B : Fin (i * k + j) → A, ∑ a,
          p (i * k + j + 1) (Fin.snoc B a) * (if a ≠ G B then 1 else 0) := by
          refine mul_le_mul_of_nonneg_left (hfano _ ?_ (hp.le_fano hHp G rfl)) (pow_pos hw n).le
          exact sum_nonneg fun B _ ↦ sum_nonneg fun a _ ↦
            mul_nonneg (hp.nonneg _ _) (by split_ifs <;> norm_num)
      _ = w ^ n * ∑ x : Fin b → Fin k → A, p (b * k) (flattenBlocks x) *
          (if x i j ≠ g (c.memoryAt x i) j then 1 else 0) := by
          congr 1
          have h1 := hp.sum_mul_window (n := i * k + j + 1) (M := b * k) 0 (by omega) f
          rw [← sum_comp_flattenBlocks, sum_block_snoc] at h1
          simp only [hmem] at h1
          rw [h1]
          simp [hf]
      _ ≤ _ := by
          rw [mul_sum]
          refine sum_le_sum fun x _ ↦ ?_
          rw [mul_left_comm]
          refine mul_le_mul_of_nonneg_left ?_ (hp.nonneg _ _)
          split_ifs with h
          · rw [mul_one]
            exact hg _ _ _ h
          · simpa using herr₀ _ _ _
  have hbk : (0 : ℝ) < b * k := by positivity
  rw [errorFreq_eq_sum_letterError, le_div_iff₀ hbk]
  calc _ = ∑ _q : Fin b × Fin k, w ^ n * e₀ := by simp; ring
    _ ≤ _ := sum_le_sum fun q _ ↦ hterm q

end MemoryCode

end InformationTheory
