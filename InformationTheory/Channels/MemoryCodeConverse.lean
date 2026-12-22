module

public import InformationTheory.Channels.MemoryCode
public import InformationTheory.Channels.Memoryless
public import InformationTheory.Channels.SourceChannel

/-! # The converse for codes with a finite memory

What a code with a finite memory sends, applied to a finite-state source, is a finite-state source
of inputs of the channel, as for every transducer (Shannon 1948, p. 400): its states are the pairs
(state of the memory, state of the source) at the start of a block, together with the place in the
block. The rate of transmission of this source is at most the capacity `C`. The equivocation of the
message is its entropy less this rate, so that it is at least `r H - C` per unit of time, in the
limit of long messages: "there is no method of encoding which gives an equivocation less than
`H - C`" (Shannon 1948, p. 411). For the transducers that do not send blocks of a fixed length, see
`Transducer.le_liminf_equivocation`.

The source of the inputs is read off the joint kernel of the code, of the source and of a noiseless
channel: the signal received through it is the signal sent.

Over a memoryless channel the equivocation is at least `r H - C` per unit of time for every number
of blocks, with no limit, since `N` uses of the channel carry at most `N C`.

## Main results

* `MemoryCode.equivocationFrom_le_log_card`
* `MemoryCode.le_liminf_equivocationFrom`: the converse for every channel, for long messages.
* `MemoryCode.le_equivocation_of_memoryless`: the converse for a memoryless channel.
-/

@[expose] public section

open Filter Topology Finset

namespace InformationTheory

namespace MemoryCode

variable {M S E Q A X Y : Type*} [Fintype M] [Fintype S] [Fintype E] [Fintype Q] [Fintype A]
  [Fintype X] [Fintype Y] [DecidableEq M] [DecidableEq S] [DecidableEq Q] [DecidableEq A]
  [DecidableEq X] {k n : ℕ}

/-- The channel that receives each symbol as it is sent. -/
private noncomputable def noiseless (X : Type*) [Fintype X] [DecidableEq X] :
    FiniteStateChannel Unit X X where
  prob _ x _ y := if y = x then 1 else 0
  prob_nonneg _ x _ y := by split_ifs <;> norm_num
  sum_prob _ x := by simp

private theorem outputProbFrom_noiseless (x y : List X) :
    (noiseless X).outputProbFrom () x y = if y = x then 1 else 0 := by
  induction x generalizing y with
  | nil => cases y <;> simp [FiniteStateChannel.outputProbFrom]
  | cons i x ih =>
    cases y with
    | nil => simp [FiniteStateChannel.outputProbFrom]
    | cons j y =>
      have hprob : ∀ β, (noiseless X).prob () i β j = if j = i then 1 else 0 := fun _ ↦ rfl
      simp only [FiniteStateChannel.outputProbFrom, hprob, List.cons.injEq, univ_unique,
        sum_singleton]
      rw [show (default : Unit) = () from rfl, ih]
      by_cases h1 : j = i <;> by_cases h2 : y = x <;> simp [h1, h2]

/-- The blocks sent by a code, received through the noiseless channel, are the letters of a hidden
Markov kernel. -/
private theorem law_kernel_noiseless (c : MemoryCode M A X X k n) (F : FiniteStateSource S E A)
    (μ : S → ℝ) {b : ℕ} (x : Fin b → Fin n → X) :
    ((c.kernel (noiseless X) F.hmmKernel).map Prod.snd).law (c.initLaw μ fun _ ↦ 1) b x =
      ∑ w with flattenBlocks (c.signals w) = flattenBlocks x, F.letterLaw μ (flattenBlocks w) := by
  have h1 := congrFun ((c.kernel (noiseless X) F.hmmKernel).marginalSnd_pairLaw
    (c.initLaw μ fun _ ↦ 1) b) x
  rw [← c.sum_messageLaw_eq_pairLaw (noiseless X) F μ (fun _ ↦ 1) b] at h1
  rw [← h1, sum_filter]
  refine sum_congr rfl fun w _ ↦ ?_
  simp only [univ_unique, sum_singleton, one_mul, messageLaw, FiniteStateChannel.blockProb]
  rw [outputProbFrom_noiseless]
  by_cases h : flattenBlocks (c.signals w) = flattenBlocks x
  · simp [h]
  · have h' : ¬ List.ofFn (flattenBlocks x) = List.ofFn (flattenBlocks (c.signals w)) := fun h0 ↦
      h (List.ofFn_injective h0).symm
    simp [h, h']

variable (ch : FiniteStateChannel Q X Y) (F : FiniteStateSource S E A)

omit [Fintype M] [Fintype X] [DecidableEq M] [DecidableEq Q] [DecidableEq X] in
/-- The equivocation per letter is at most `log |A|`. -/
theorem equivocationFrom_le_log_card (c : MemoryCode M A X Y k n) {μ : S → ℝ}
    (hμ : (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1) {ρ : Q → ℝ} (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) (b : ℕ) :
    c.equivocationFrom ch F μ ρ b ≤ Real.log (Fintype.card A) := by
  have hm := fun α ↦ c.messageLaw_isProb ch F α b hμ
  have hq : (∀ wy, 0 ≤ ∑ α, ρ α * c.messageLaw ch F μ α b wy) ∧
      ∑ wy, ∑ α, ρ α * c.messageLaw ch F μ α b wy = 1 := by
    refine ⟨fun wy ↦ sum_nonneg fun α _ ↦ mul_nonneg (hρ.1 α) ((hm α).1 wy), ?_⟩
    rw [Finset.sum_comm]
    simp_rw [← mul_sum, (hm _).2, mul_one]
    exact hρ.2
  have h1 := mutualInfo_nonneg hq
  have h2 := (entropy_le_log_card (marginalFst_isProb hq)).1
  rw [mutualInfo] at h1
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h2
  have hA : 0 ≤ Real.log (Fintype.card A) := Real.log_natCast_nonneg _
  rw [equivocationFrom]
  rcases Nat.eq_zero_or_pos (b * k) with h0 | h0
  · have : (b : ℝ) * k = 0 := by exact_mod_cast h0
    rw [this, div_zero]
    exact hA
  · have h0' : (0 : ℝ) < b * k := by exact_mod_cast h0
    rw [div_le_iff₀ h0']
    nlinarith

omit [DecidableEq Q] in
/-- **The converse for codes with a finite memory.** For every channel of capacity `C` from the law
`ρ` of its initial state, every source of entropy `H` per letter with stationary law `μ`, producing
`r > 0` letters per symbol, and every code with a finite memory from `k` letters to `n ≥ 1` symbols
with `r n ≤ k`, the equivocation per unit of time of the code over `b` blocks is, in the limit of
long messages, at least `r H - C`. -/
theorem le_liminf_equivocationFrom {ρ : Q → ℝ} (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) {C : ℝ}
    (hC : ch.IsCapacityFromAll ρ C) {μ : S → ℝ} (hμ : MarkovChain.IsStationary F.stateMatrix μ)
    {H : ℝ} (hH : Tendsto (F.blockEntropy μ) atTop (𝓝 H)) {r : ℝ} (hr : 0 < r) {k n : ℕ}
    (c : MemoryCode M A X Y k n) (hn : 0 < n) (hkn : r * n ≤ k) :
    r * H - C ≤ r * liminf (fun b : ℕ ↦ c.equivocationFrom ch F μ ρ b) atTop := by
  classical
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hnr : (0 : ℝ) < (n' + 1 : ℕ) := by positivity
  have hk : (0 : ℝ) < k := lt_of_lt_of_le (mul_pos hr hnr) hkn
  have hlaw := fun N ↦ F.hmmKernel.law_isProb (μ := μ) ⟨hμ.1, hμ.2.1⟩ N
  simp_rw [← F.letterLaw_eq_law] at hlaw
  have hA : Nonempty A := by
    by_contra hA
    rw [not_nonempty_iff] at hA
    have := (hlaw 1).2
    simp at this
  -- the code applied to the source makes a finite-state source `G` of inputs of the channel
  let c' : MemoryCode M A X X k (n' + 1) := ⟨c.enc, c.next, c.start, fun _ _ ↦ hA.some⟩
  set K₀ := (c'.kernel (noiseless X) F.hmmKernel).map Prod.snd with hK₀
  set ν₀ : M × S × Unit → ℝ := c'.initLaw μ fun _ ↦ 1 with hν₀
  set G := K₀.unblock.toSource
  set μG := K₀.unblockInit ν₀
  have hμG := K₀.unblockInit_isProb (c'.initLaw_isProb (μ := μ) ⟨hμ.1, hμ.2.1⟩ (ρ := fun _ ↦ 1)
    ⟨fun _ ↦ zero_le_one, by simp⟩)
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
      fun w ↦ flattenBlocks (c.signals w) with hφ
    have hmsg : (fun wy ↦ ∑ α, ρ α * c.messageLaw ch F μ α b wy) =
        fun wy ↦ P wy.1 * K (φ wy.1) wy.2 := by
      funext wy
      simp only [messageLaw, hP, hK, hφ, mul_sum]
      exact sum_congr rfl fun α _ ↦ by ring
    rw [hmsg, condEntropy_swap_channel hPp φ hK0 hK1]
    -- the law of the inputs is that of the first `b (n' + 1)` letters of `G`
    have hPx : ∀ x, (∑ w with φ w = x, P w) = G.letterLaw μG x := fun x ↦ by
      obtain ⟨y, rfl⟩ := (flattenEquiv X b (n' + 1)).surjective x
      rw [flattenEquiv_apply, HMMKernel.letterLaw_toSource, HMMKernel.law_unblock,
        c'.law_kernel_noiseless F μ y]
      rfl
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
  have hle := equivocationFrom_le_log_card ch F c ⟨hμ.1, hμ.2.1⟩ hρ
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

/-- **The converse for a memoryless channel.** For a memoryless channel of capacity `C` and a source
of entropy `H` per letter with stationary law `μ`, producing `r > 0` letters per symbol, every code
with a memory from `k` letters to `n ≥ 1` symbols with `r n ≤ k` has an equivocation per unit of
time at least `r H - C`, over any number `b ≥ 1` of blocks: `b n` uses of the channel carry at most
`b n C`, whatever the law of the inputs. The states of the memory need not be finite in number. -/
theorem le_equivocation_of_memoryless {M S E A X Y : Type*} [Fintype S] [Fintype E] [Fintype A]
    [Fintype X] [Fintype Y] [DecidableEq S] [DecidableEq A] (F : FiniteStateSource S E A)
    (ch : MemorylessChannel X Y) {C : ℝ}
    (hC : ch.toFiniteStateChannel.IsCapacityFrom (fun _ ↦ 1) C) {μ : S → ℝ}
    (hμ : MarkovChain.IsStationary F.stateMatrix μ) {H : ℝ}
    (hH : Tendsto (F.blockEntropy μ) atTop (𝓝 H)) {r : ℝ} (hr : 0 < r) {k n : ℕ}
    (c : MemoryCode M A X Y k n) (hkn : r * n ≤ k) (hn : 0 < n) {b : ℕ} (hb : 0 < b) :
    r * H - C ≤ r * c.equivocation ch.toFiniteStateChannel F μ () b := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (0 : ℝ) < k := lt_of_lt_of_le (mul_pos hr hn') hkn
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hlaw := fun N ↦ F.hmmKernel.law_isProb (μ := μ) ⟨hμ.1, hμ.2.1⟩ N
  simp_rw [← F.letterLaw_eq_law] at hlaw
  -- the inputs are not empty, so the channel has a capacity attained by a law of its input
  have : Nonempty A := by
    by_contra hA
    rw [not_nonempty_iff] at hA
    have := (hlaw 1).2
    simp at this
  have : Nonempty X := ⟨c.enc c.start (fun _ ↦ Classical.arbitrary A) ⟨0, hn⟩⟩
  have hgr := (ch.isCapacityFrom_iff_isGreatest).1 hC
  obtain ⟨P₀, hP₀, hP₁, hP₀C⟩ := hgr.1
  have hC0 : 0 ≤ C := by
    rw [hP₀C, MemorylessChannel.mutualInfoOf]
    refine mutualInfo_nonneg ⟨fun ij ↦ mul_nonneg (hP₀ _) (ch.prob_nonneg _ _), ?_⟩
    simp [MemorylessChannel.jointOf, Fintype.sum_prod_type, ← mul_sum, ch.sum_prob, hP₁]
  -- the equivocation is the entropy of the message less the rate of transmission of the inputs
  set P : (Fin b → Fin k → A) → ℝ := fun w ↦ F.letterLaw μ (flattenBlocks w) with hP
  have hPp : (∀ w, 0 ≤ P w) ∧ ∑ w, P w = 1 :=
    ⟨fun w ↦ (hlaw _).1 _, by
      rw [hP, sum_comp_flattenBlocks (fun x ↦ F.letterLaw μ x)]; exact (hlaw _).2⟩
  set K : (Fin (b * n) → X) → (Fin b → Fin n → Y) → ℝ := fun x y ↦ ch.blockProb x (flattenBlocks y)
    with hK
  have hK0 : ∀ x y, 0 ≤ K x y := fun x y ↦ (ch.blockChannel (b * n)).prob_nonneg x _
  have hK1 : ∀ x, ∑ y, K x y = 1 := fun x ↦ by
    rw [hK, sum_comp_flattenBlocks (fun y ↦ ch.blockProb x y)]
    exact (ch.blockChannel (b * n)).sum_prob x
  set φ : (Fin b → Fin k → A) → Fin (b * n) → X := fun w ↦ flattenBlocks (c.signals w)
  have hmsg : c.messageLaw ch.toFiniteStateChannel F μ () b =
      fun wy ↦ P wy.1 * K (φ wy.1) wy.2 := by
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

end MemoryCode

end InformationTheory
