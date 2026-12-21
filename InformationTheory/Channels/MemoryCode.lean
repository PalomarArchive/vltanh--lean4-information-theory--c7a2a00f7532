module

public import InformationTheory.Channels.CodingBlockCode
public import InformationTheory.Channels.LargeNumbers

/-! # Codes with a finite memory

A code with a finite memory sends a long message block after block, and what it sends for a block of
`k` letters depends on the letters before only through the state of a finite memory: in the state
`m : M` the block `u` is sent as the `n` inputs `enc m u`, and the state becomes `next m u`. The
first block is sent in the state `start`. This is a finite-state transducer in the sense of Shannon
(1948, Section 8), used block after block. The receiver has no memory: it decodes each block of `n`
outputs as a block of `k` letters (`dec`). A block code used again and again is the case of one state
of the memory (`BlockCode.toMemoryCode`).

The message source, the memory of the code and the channel form one hidden Markov kernel
(`MemoryCode.kernel`): its states are the triples (state of the memory, state of the source, state of
the channel) at the start of a block, and it emits the pairs (block of the message, block received).
The message and the signal received over `b` blocks have the law of its first `b` letters
(`MemoryCode.sum_messageLaw_eq_pairLaw`).

The probability that the channel, started in the state `α`, receives the inputs `x` as the outputs
`y` and is left in the state `β` is `FiniteStateChannel.outputProbTo ch α x y β`.

## Main definitions

* `FiniteStateChannel.outputProbTo`
* `InformationTheory.MemoryCode M A X Y k n`, `MemoryCode.signals`
* `MemoryCode.messageLaw`, `MemoryCode.errorFreq`, `MemoryCode.equivocation`,
  `MemoryCode.errorFreqFrom`, `MemoryCode.equivocationFrom`
* `BlockCode.toMemoryCode`: a block code used again and again.
* `MemoryCode.firstCode`: the block code that sends the first block.
* `MemoryCode.kernel`

## Main results

* `BlockCode.errorFreqFrom_toMemoryCode`, `BlockCode.equivocationFrom_toMemoryCode`: the bridge.
* `MemoryCode.errorFreqFrom_firstCode`, `MemoryCode.equivocationFrom_firstCode`: over one block a
  code with a memory is a block code.
* `MemoryCode.sum_messageLaw_eq_pairLaw`
-/

@[expose] public section

open Finset

namespace InformationTheory

namespace FiniteStateChannel

variable {Q X Y : Type*} [Fintype Q] [Fintype Y] [DecidableEq Q] (ch : FiniteStateChannel Q X Y)

/-- The probability that the channel, started in the state `α`, receives the inputs `x` as the
outputs `y` and is then in the state `β`; zero if the lengths differ. -/
noncomputable def outputProbTo (ch : FiniteStateChannel Q X Y) : Q → List X → List Y → Q → ℝ
  | α, [], [], β => if α = β then 1 else 0
  | α, i :: x, j :: y, β => ∑ γ, ch.prob α i γ j * ch.outputProbTo γ x y β
  | _, [], _ :: _, _ => 0
  | _, _ :: _, [], _ => 0

theorem outputProbTo_nonneg (α : Q) (x : List X) (y : List Y) (β : Q) :
    0 ≤ ch.outputProbTo α x y β := by
  induction x generalizing α y with
  | nil =>
    cases y with
    | nil => simp only [outputProbTo]; split_ifs <;> norm_num
    | cons j y => simp [outputProbTo]
  | cons i x ih =>
    cases y with
    | nil => simp [outputProbTo]
    | cons j y => exact sum_nonneg fun γ _ ↦ mul_nonneg (ch.prob_nonneg _ _ _ _) (ih _ _)

/-- The channel on two successive blocks: the second starts in the state where the first ends. -/
theorem outputProbFrom_append (α : Q) (x x' : List X) (y y' : List Y) (h : x.length = y.length) :
    ch.outputProbFrom α (x ++ x') (y ++ y') =
      ∑ β, ch.outputProbTo α x y β * ch.outputProbFrom β x' y' := by
  induction x generalizing α y with
  | nil =>
    cases y with
    | nil => simp [outputProbTo]
    | cons j y => simp at h
  | cons i x ih =>
    cases y with
    | nil => simp at h
    | cons j y =>
      simp only [List.length_cons, add_left_inj] at h
      simp only [List.cons_append, outputProbFrom, outputProbTo, ih _ _ h, mul_sum, sum_mul]
      rw [Finset.sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

theorem outputProbFrom_eq_sum_outputProbTo (α : Q) (x : List X) (y : List Y)
    (h : x.length = y.length) :
    ch.outputProbFrom α x y = ∑ β, ch.outputProbTo α x y β := by
  simpa [outputProbFrom] using ch.outputProbFrom_append α x [] y [] h

end FiniteStateChannel

/-- A code with the finite memory `M` from `k` letters to `n` symbols: in the state `m` of the memory
a block of `k` letters of the source is sent as the block `enc m` of `n` inputs of the channel, and
the state moves by `next`; the first block is sent in the state `start`. A block of `n` outputs is
decoded as the block `dec` of `k` letters, without memory. -/
structure MemoryCode (M A X Y : Type*) (k n : ℕ) where
  /-- The block of inputs sent for a block of letters in a state of the memory. -/
  enc : M → (Fin k → A) → Fin n → X
  /-- The state of the memory after a block of letters. -/
  next : M → (Fin k → A) → M
  /-- The state of the memory in which the first block is sent. -/
  start : M
  /-- The decoder. -/
  dec : (Fin n → Y) → Fin k → A

/-- A block code used again and again is a code whose memory has one state. -/
def BlockCode.toMemoryCode {A X Y : Type*} {k n : ℕ} (c : BlockCode A X Y k n) :
    MemoryCode Unit A X Y k n where
  enc _ := c.enc
  next _ _ := ()
  start := ()
  dec := c.dec

namespace MemoryCode

section Signals

variable {M A X Y : Type*} {k n : ℕ} (c : MemoryCode M A X Y k n)

/-- The code started in the state `m` of its memory. -/
def startAt (m : M) : MemoryCode M A X Y k n where
  enc := c.enc
  next := c.next
  start := m
  dec := c.dec

/-- The block code that sends the first block. -/
def firstCode : BlockCode A X Y k n where
  enc := c.enc c.start
  dec := c.dec

/-- The state of the memory at the start of the block `i` of the message `w`. -/
def memoryAt {b : ℕ} (w : Fin b → Fin k → A) (i : Fin b) : M :=
  ((List.ofFn w).take i).foldl c.next c.start

/-- The blocks of inputs sent for the `b` blocks of the message `w`. -/
def signals {b : ℕ} (w : Fin b → Fin k → A) : Fin b → Fin n → X :=
  fun i ↦ c.enc (c.memoryAt w i) (w i)

theorem signals_zero {b : ℕ} (w : Fin (b + 1) → Fin k → A) :
    c.signals w 0 = c.enc c.start (w 0) := by
  simp [signals, memoryAt]

theorem tail_signals {b : ℕ} (w : Fin (b + 1) → Fin k → A) :
    Fin.tail (c.signals w) = (c.startAt (c.next c.start (w 0))).signals (Fin.tail w) := by
  funext i
  simp only [signals, memoryAt, startAt, Fin.tail, List.ofFn_succ, Fin.val_succ, List.take_succ_cons,
    List.foldl_cons]
  rfl

theorem _root_.InformationTheory.BlockCode.signals_toMemoryCode (c : BlockCode A X Y k n) {b : ℕ}
    (w : Fin b → Fin k → A) : c.toMemoryCode.signals w = fun j ↦ c.enc (w j) :=
  rfl

/-- A code whose memory has one state is its first block code used again and again. -/
theorem toMemoryCode_firstCode (c : MemoryCode Unit A X Y k n) : c.firstCode.toMemoryCode = c :=
  rfl

end Signals

section Laws

variable {M S E Q A X Y : Type*} [Fintype S] [Fintype E] [Fintype Q] [Fintype A] [Fintype X]
  [Fintype Y] [DecidableEq S] [DecidableEq A] {k n : ℕ}

/-- The joint law of the message (`b` blocks of `k` letters) and of the received signal (`b` blocks
of `n` symbols), when the finite-state source `F` starts with the law `μ` of its state, the message
is sent by `c` and the channel starts in the state `α`. -/
noncomputable def messageLaw (c : MemoryCode M A X Y k n) (ch : FiniteStateChannel Q X Y)
    (F : FiniteStateSource S E A) (μ : S → ℝ) (α : Q) (b : ℕ) :
    (Fin b → Fin k → A) × (Fin b → Fin n → Y) → ℝ :=
  fun wy ↦ F.letterLaw μ (flattenBlocks wy.1) *
    ch.blockProb α (flattenBlocks (c.signals wy.1)) (flattenBlocks wy.2)

/-- The frequency of errors of the code over `b` blocks: the expected fraction of the `b k` letters
of the message that are decoded wrongly. -/
noncomputable def errorFreq (c : MemoryCode M A X Y k n) (ch : FiniteStateChannel Q X Y)
    (F : FiniteStateSource S E A) (μ : S → ℝ) (α : Q) (b : ℕ) : ℝ :=
  ∑ wy, c.messageLaw ch F μ α b wy *
    ((#{p : Fin b × Fin k | c.dec (wy.2 p.1) p.2 ≠ wy.1 p.1 p.2} : ℕ) : ℝ) / (b * k)

/-- The equivocation of the code over `b` blocks: the conditional entropy of the message when the
received signal is known, per letter. -/
noncomputable def equivocation (c : MemoryCode M A X Y k n) (ch : FiniteStateChannel Q X Y)
    (F : FiniteStateSource S E A) (μ : S → ℝ) (α : Q) (b : ℕ) : ℝ :=
  condEntropy (swapDist (c.messageLaw ch F μ α b)) / (b * k)

/-- The frequency of errors of the code over `b` blocks, the initial state of the channel having
the law `ρ`. -/
noncomputable def errorFreqFrom (c : MemoryCode M A X Y k n) (ch : FiniteStateChannel Q X Y)
    (F : FiniteStateSource S E A) (μ : S → ℝ) (ρ : Q → ℝ) (b : ℕ) : ℝ :=
  ∑ α, ρ α * c.errorFreq ch F μ α b

/-- The equivocation of the code over `b` blocks, per letter, the initial state of the channel
having the law `ρ`. -/
noncomputable def equivocationFrom (c : MemoryCode M A X Y k n) (ch : FiniteStateChannel Q X Y)
    (F : FiniteStateSource S E A) (μ : S → ℝ) (ρ : Q → ℝ) (b : ℕ) : ℝ :=
  condEntropy (swapDist fun wy ↦ ∑ α, ρ α * c.messageLaw ch F μ α b wy) / (b * k)

variable (ch : FiniteStateChannel Q X Y) (F : FiniteStateSource S E A) (μ : S → ℝ) (α : Q)
  (ρ : Q → ℝ) (b : ℕ)

omit [Fintype A] [Fintype X] in
/-- A block code used again and again, as a code with a memory of one state, has the same joint law
of the message and of the received signal. -/
theorem _root_.InformationTheory.BlockCode.messageLaw_toMemoryCode (c : BlockCode A X Y k n) :
    c.toMemoryCode.messageLaw ch F μ α b = c.messageLaw ch F μ α b :=
  rfl

omit [Fintype X] in
/-- The frequency of errors of a block code is that of the code with a memory of one state. -/
theorem _root_.InformationTheory.BlockCode.errorFreq_toMemoryCode (c : BlockCode A X Y k n) :
    c.toMemoryCode.errorFreq ch F μ α b = c.errorFreq ch F μ α b :=
  rfl

omit [Fintype X] in
/-- The equivocation of a block code is that of the code with a memory of one state. -/
theorem _root_.InformationTheory.BlockCode.equivocation_toMemoryCode (c : BlockCode A X Y k n) :
    c.toMemoryCode.equivocation ch F μ α b = c.equivocation ch F μ α b :=
  rfl

omit [Fintype X] in
/-- The frequency of errors of a block code is that of the code with a memory of one state, the
initial state of the channel having the law `ρ`. -/
theorem _root_.InformationTheory.BlockCode.errorFreqFrom_toMemoryCode (c : BlockCode A X Y k n) :
    c.toMemoryCode.errorFreqFrom ch F μ ρ b = c.errorFreqFrom ch F μ ρ b :=
  rfl

omit [Fintype X] in
/-- The equivocation of a block code is that of the code with a memory of one state, the initial
state of the channel having the law `ρ`. -/
theorem _root_.InformationTheory.BlockCode.equivocationFrom_toMemoryCode (c : BlockCode A X Y k n) :
    c.toMemoryCode.equivocationFrom ch F μ ρ b = c.equivocationFrom ch F μ ρ b :=
  rfl

omit [Fintype A] [Fintype X] in
/-- Over one block a code with a memory is the block code that sends the first block. -/
theorem messageLaw_firstCode (c : MemoryCode M A X Y k n) :
    c.firstCode.messageLaw ch F μ α 1 = c.messageLaw ch F μ α 1 := by
  funext wy
  have h : (fun j ↦ c.firstCode.enc (wy.1 j)) = c.signals wy.1 := by
    funext j
    rw [Fin.fin_one_eq_zero j, signals_zero]
    rfl
  simp only [messageLaw, BlockCode.messageLaw, h]

omit [Fintype X] in
/-- Over one block a code with a memory has the frequency of errors of the block code that sends the
first block. -/
theorem errorFreqFrom_firstCode (c : MemoryCode M A X Y k n) :
    c.firstCode.errorFreqFrom ch F μ ρ 1 = c.errorFreqFrom ch F μ ρ 1 := by
  simp only [errorFreqFrom, BlockCode.errorFreqFrom, errorFreq, BlockCode.errorFreq,
    messageLaw_firstCode]
  rfl

omit [Fintype X] in
/-- Over one block a code with a memory has the equivocation of the block code that sends the first
block. -/
theorem equivocationFrom_firstCode (c : MemoryCode M A X Y k n) :
    c.firstCode.equivocationFrom ch F μ ρ 1 = c.equivocationFrom ch F μ ρ 1 := by
  simp only [equivocationFrom, BlockCode.equivocationFrom, messageLaw_firstCode]

omit [Fintype X] in
/-- The message and the received signal have a probability law. -/
theorem messageLaw_isProb (c : MemoryCode M A X Y k n) {μ : S → ℝ}
    (hμ : (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1) :
    (∀ wy, 0 ≤ c.messageLaw ch F μ α b wy) ∧ ∑ wy, c.messageLaw ch F μ α b wy = 1 := by
  have hlaw := fun N ↦ F.hmmKernel.law_isProb hμ N
  simp_rw [← F.letterLaw_eq_law] at hlaw
  refine ⟨fun wy ↦ mul_nonneg ((hlaw _).1 _) (ch.blockProb_nonneg _ _ _), ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [messageLaw, ← mul_sum]
  calc ∑ w : Fin b → Fin k → A, F.letterLaw μ (flattenBlocks w) *
        ∑ y : Fin b → Fin n → Y, ch.blockProb α (flattenBlocks (c.signals w)) (flattenBlocks y)
      = ∑ w : Fin b → Fin k → A, F.letterLaw μ (flattenBlocks w) := sum_congr rfl fun w _ ↦ by
        rw [sum_comp_flattenBlocks (fun y ↦ ch.blockProb α (flattenBlocks (c.signals w)) y),
          ch.sum_blockProb, mul_one]
    _ = 1 := by rw [sum_comp_flattenBlocks (fun x ↦ F.letterLaw μ x)]; exact (hlaw _).2

end Laws

section Kernel

variable {M S E Q A X Y : Type*} [Fintype M] [Fintype S] [Fintype E] [Fintype Q] [Fintype A]
  [Fintype Y] [DecidableEq M] [DecidableEq S] [DecidableEq Q] [DecidableEq A] {k n : ℕ}

omit [DecidableEq A] in
private theorem sum_kernel_aux (c : MemoryCode M A X Y k n) (ch : FiniteStateChannel Q X Y)
    (G : HMMKernel S A) (z : M × S × Q) (l : (Fin k → A) × (Fin n → Y)) :
    (∑ z' : M × S × Q, if c.next z.1 l.1 = z'.1 then G.emitTo z.2.1 (List.ofFn l.1) z'.2.1 *
      ch.outputProbTo z.2.2 (List.ofFn (c.enc z.1 l.1)) (List.ofFn l.2) z'.2.2 else 0) =
      G.emitFrom z.2.1 (List.ofFn l.1) * ch.blockProb z.2.2 (c.enc z.1 l.1) l.2 := by
  rw [Fintype.sum_prod_type, sum_eq_single (c.next z.1 l.1)
    (fun m' _ hm' ↦ sum_eq_zero fun p _ ↦ ite_eq_right hm'.symm) (by simp)]
  simp only [ite_true]
  rw [FiniteStateChannel.blockProb, ch.outputProbFrom_eq_sum_outputProbTo _ _ _ (by simp),
    G.emitFrom_eq_sum_emitTo, sum_mul_sum, Fintype.sum_prod_type]

/-- The message source `G`, the memory of the code and the channel as one hidden Markov kernel: from
the triple `(m, s, α)` of their states at the start of a block, the pair (block `u` of the message,
block `y` received) is emitted and the triple moves to `(m', s', β)` with the probability that `G`
emits `u` from `s` and ends in `s'`, times the probability that the channel receives `enc m u` as
`y` from `α` and is left in `β`, when `m'` is the state of the memory after `u`. -/
noncomputable def kernel (c : MemoryCode M A X Y k n) (ch : FiniteStateChannel Q X Y)
    (G : HMMKernel S A) : HMMKernel (M × S × Q) ((Fin k → A) × (Fin n → Y)) where
  prob z l z' := if c.next z.1 l.1 = z'.1 then G.emitTo z.2.1 (List.ofFn l.1) z'.2.1 *
    ch.outputProbTo z.2.2 (List.ofFn (c.enc z.1 l.1)) (List.ofFn l.2) z'.2.2 else 0
  prob_nonneg z l z' := by
    split_ifs
    · exact mul_nonneg (G.emitTo_nonneg _ _ _) (ch.outputProbTo_nonneg _ _ _ _)
    · exact le_rfl
  sum_prob z := by
    simp_rw [sum_kernel_aux c ch G z, Fintype.sum_prod_type, ← mul_sum, ch.sum_blockProb, mul_one]
    exact G.sum_emitFrom _ _

variable (c : MemoryCode M A X Y k n) (ch : FiniteStateChannel Q X Y)

omit [DecidableEq A] in
/-- The probability of a block of the message and of a block received, from the triple of states. -/
theorem sum_kernel_prob (G : HMMKernel S A) (z : M × S × Q) (l : (Fin k → A) × (Fin n → Y)) :
    ∑ z', (c.kernel ch G).prob z l z' =
      G.emitFrom z.2.1 (List.ofFn l.1) * ch.blockProb z.2.2 (c.enc z.1 l.1) l.2 :=
  sum_kernel_aux c ch G z l

omit [DecidableEq A] in
/-- Over `b` blocks the kernel emits the message `w` and the received signal `y` with the
probability that the source emits `w`, times the probability that the channel receives what the code
sends for `w` as `y`. -/
theorem emitFrom_kernel (G : HMMKernel S A) {b : ℕ} (m : M) (s : S) (α : Q)
    (w : Fin b → Fin k → A) (y : Fin b → Fin n → Y) :
    (c.kernel ch G).emitFrom (m, s, α) (List.ofFn fun j ↦ (w j, y j)) =
      G.emitFrom s (List.ofFn (flattenBlocks w)) *
        ch.blockProb α (flattenBlocks ((c.startAt m).signals w)) (flattenBlocks y) := by
  induction b generalizing m s α with
  | zero =>
    have h1 : List.ofFn (flattenBlocks w) = [] := by rw [ofFn_flattenBlocks]; simp
    have h2 : List.ofFn (flattenBlocks ((c.startAt m).signals w)) = [] := by
      rw [ofFn_flattenBlocks]; simp
    have h3 : List.ofFn (flattenBlocks y) = [] := by rw [ofFn_flattenBlocks]; simp
    rw [FiniteStateChannel.blockProb, h1, h2, h3]
    simp [HMMKernel.emitFrom, FiniteStateChannel.outputProbFrom]
  | succ b ih =>
    have h1 : c.startAt m = c.startAt m := rfl
    rw [FiniteStateChannel.blockProb, ofFn_flattenBlocks_succ, ofFn_flattenBlocks_succ,
      ofFn_flattenBlocks_succ, G.emitFrom_append, ch.outputProbFrom_append _ _ _ _ _ (by simp),
      tail_signals, signals_zero, List.ofFn_succ, HMMKernel.emitFrom, Fintype.sum_prod_type,
      sum_eq_single (c.next m (w 0)) (fun m' _ hm' ↦ sum_eq_zero fun p _ ↦ by
        simp [kernel, hm'.symm]) (by simp), Fintype.sum_prod_type, sum_mul_sum]
    refine sum_congr rfl fun s' _ ↦ sum_congr rfl fun β _ ↦ ?_
    have := ih (c.next m (w 0)) s' β (Fin.tail w) (Fin.tail y)
    rw [show (List.ofFn fun i : Fin b ↦ (w i.succ, y i.succ)) =
      List.ofFn fun j ↦ (Fin.tail w j, Fin.tail y j) from rfl, this]
    simp only [kernel, ite_true, FiniteStateChannel.blockProb, startAt]
    ring

/-- The law of the triple of states at the start of the message: the memory in its state `start`,
the source and the channel with the independent laws `μ` and `ρ`. -/
def initLaw (μ : S → ℝ) (ρ : Q → ℝ) : M × S × Q → ℝ :=
  fun z ↦ if z.1 = c.start then μ z.2.1 * ρ z.2.2 else 0

omit [Fintype A] [Fintype Y] [DecidableEq S] [DecidableEq Q] [DecidableEq A] in
theorem initLaw_isProb {μ : S → ℝ} (hμ : (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1) {ρ : Q → ℝ}
    (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) :
    (∀ z, 0 ≤ c.initLaw μ ρ z) ∧ ∑ z, c.initLaw μ ρ z = 1 := by
  refine ⟨fun z ↦ ?_, ?_⟩
  · simp only [initLaw]
    split_ifs
    · exact mul_nonneg (hμ.1 _) (hρ.1 _)
    · exact le_rfl
  · rw [Fintype.sum_prod_type, sum_eq_single c.start (fun m _ hm ↦ by simp [initLaw, hm]) (by simp)]
    simp [initLaw, Fintype.sum_prod_type, ← mul_sum, hρ.2, hμ.2]

/-- **The message and the received signal over `b` blocks have the law of the first `b` letters of
the kernel.** -/
theorem sum_messageLaw_eq_pairLaw (F : FiniteStateSource S E A) (μ : S → ℝ) (ρ : Q → ℝ) (b : ℕ) :
    (fun wy ↦ ∑ α, ρ α * c.messageLaw ch F μ α b wy) =
      (c.kernel ch F.hmmKernel).pairLaw (c.initLaw μ ρ) b := by
  funext wy
  rw [HMMKernel.pairLaw, HMMKernel.law, Fintype.sum_prod_type,
    sum_eq_single c.start (fun m _ hm ↦ by simp [initLaw, hm]) (by simp)]
  simp only [initLaw, ite_true, emitFrom_kernel, Fintype.sum_prod_type, messageLaw,
    F.letterLaw_eq_law, HMMKernel.law, sum_mul, mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun α _ ↦ ?_
  have h : c.startAt c.start = c := rfl
  rw [h]
  ring

end Kernel

end MemoryCode

end InformationTheory
