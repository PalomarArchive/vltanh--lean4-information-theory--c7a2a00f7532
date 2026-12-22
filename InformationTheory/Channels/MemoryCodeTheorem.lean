module

public import InformationTheory.Channels.CodingExistence
public import InformationTheory.Channels.CodingZeroEntropy
public import InformationTheory.Channels.MemoryCodeRates
public import InformationTheory.Channels.SourceChannel

/-! # The fundamental theorem for codes with a finite memory

Let the capacity `C` of a finite-state channel, from the law `ρ` of its initial state, be approached
by sources whose joint process with the channel is ergodic
(`FiniteStateChannel.HasNearCapacitySources`). An ergodic source of entropy `H` per letter produces
`r > 0` letters per symbol of the channel. By codes with a finite memory, used block after block,
it is sent with a frequency of errors and an equivocation as small as desired if `r H ≤ C`, and with
an equivocation per unit of time below `r H - C + ε` if `r H > C`, over any number of blocks. This
is the direct half of Shannon's fundamental theorem for a discrete channel with noise (1948,
p. 411).

## The argument

The steps are those of Shannon (1948, pp. 411-413), for blocks of `n` symbols. A source `S₀` whose
rate of transmission is close to `C` is used as input. The inputs, the outputs and the pairs fall
into groups of high probability, and each probable output has a fan of reasonable causes. The
probable messages are associated at random with equally likely members of a high probability group
of the inputs, and an output is decoded as the message whose input lies in its fan. The probability
that no other message lies in the fan is a product, close to one by Bernoulli's inequality, so that
the error averaged over the associations is small, and some association is as good as the average.

What is added to these steps:

* *The group.* It leaves out the inputs whose output is outside its fan with a probability that is
  not small, since the total probability of such cases is small, and not their probability for each
  input.
* *The memory.* Shannon considers the sequences of one long duration `T`, and does not say in which
  state the channel starts, nor what happens in the next period. Here the memory of the code is the
  state of `S₀`: a block of the message is sent, in the state `v`, as the input associated with it
  in the codebook of `v`, one of those that `S₀` can emit from `v`, and the memory moves to the
  state in which the path of `S₀` that emits this input ends. So the pair (state of `S₀`, state of
  the channel) at the start of a block is one of the pairs that the joint process of `S₀` and the
  channel can reach. They are finitely many, and one choice of the codebooks is good from all of
  them (`FiniteStateChannel.eventually_exists_codebooks`). A code without memory would not do for a
  channel that remembers its initial state: the first block leaves the channel in a state that the
  joint process may never reach together with the initial state of `S₀`.
* *The fraction of the letters left out.* The average over the associations needs a rate below that
  of `S₀`, itself below `C`. A fraction `θ` of the letters is sent, `θ r H < C`: a little less than
  all of them when `r H ≤ C`, which gives the case `r H = C`, and a little less than `C / (r H)`
  when `r H > C`, where Shannon sends `C` units per second of the information of the source and
  neglects the rest.
* *Zero entropy.* When `r H = C = 0` no positive fraction has `θ r H < C`. A source of zero entropy
  whose cycles have greatest common divisor 1 repeats one letter, and needs nothing sent. This is
  the only use of the assumption on the cycles.

## Main results

* `FiniteStateChannel.feedKernel_emitTo`
* `MemoryCode.exists_sendsFraction`
* `MemoryCode.eventually_exists_errorFreqFrom_lt`,
  `MemoryCode.eventually_exists_equivocationFrom_lt`
-/

@[expose] public section

open Filter Topology Finset

namespace InformationTheory

namespace FiniteStateChannel

variable {V Q X Y : Type*} [Fintype V] [Fintype Q] [Fintype X] [Fintype Y] [DecidableEq V]
  [DecidableEq Q]

/-- The probability that a source feeding the channel emits `x`, received as `y`, and that the pair
of states is then `z'`: the product of the probability that the source emits `x` and ends in `z'.1`
and of the probability that the channel receives `x` as `y` and is left in `z'.2`. -/
theorem feedKernel_emitTo (ch : FiniteStateChannel Q X Y) (K : HMMKernel V X) (z z' : V × Q)
    {N : ℕ} (x : Fin N → X) (y : Fin N → Y) :
    (ch.feedKernel K).emitTo z (List.ofFn fun k ↦ (x k, y k)) z' =
      K.emitTo z.1 (List.ofFn x) z'.1 * ch.outputProbTo z.2 (List.ofFn x) (List.ofFn y) z'.2 := by
  induction N generalizing z with
  | zero =>
    obtain ⟨v, α⟩ := z
    obtain ⟨v', β⟩ := z'
    by_cases h1 : v = v' <;> by_cases h2 : α = β <;>
      simp [HMMKernel.emitTo, outputProbTo, h1, h2]
  | succ N ih =>
    simp only [List.ofFn_succ, HMMKernel.emitTo, outputProbTo, ih _ (fun k ↦ x k.succ)
      (fun k ↦ y k.succ), Fintype.sum_prod_type, sum_mul_sum]
    refine sum_congr rfl fun u _ ↦ sum_congr rfl fun β _ ↦ ?_
    simp only [feedKernel]
    ring

/-- A path of the source and a path of the channel with the same inputs lead the pair of states from
one end to the other. -/
theorem feedKernel_pow_pos (ch : FiniteStateChannel Q X Y) (K : HMMKernel V X) {z z' : V × Q}
    {N : ℕ} {x : Fin N → X} {y : Fin N → Y} (h1 : 0 < K.emitTo z.1 (List.ofFn x) z'.1)
    (h2 : 0 < ch.outputProbTo z.2 (List.ofFn x) (List.ofFn y) z'.2) :
    0 < ((ch.feedKernel K).stateMatrix ^ N) z z' := by
  rw [← (ch.feedKernel K).sum_emitTo]
  refine lt_of_lt_of_le (mul_pos h1 h2) ?_
  rw [← ch.feedKernel_emitTo K]
  exact single_le_sum (f := fun u : Fin N → X × Y ↦ (ch.feedKernel K).emitTo z (List.ofFn u) z')
    (fun u _ ↦ (ch.feedKernel K).emitTo_nonneg _ _ _) (mem_univ fun k ↦ (x k, y k))

end FiniteStateChannel

namespace MemoryCode

open FiniteStateChannel (indepLaw)

/-- The number of letters sent, `⌊θ ⌈r n⌉⌋`, tends to infinity. -/
theorem tendsto_floor_mul_ceil {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) :
    Tendsto (fun n : ℕ ↦ ⌊θ * ⌈r * n⌉₊⌋₊) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_natCast_atTop_atTop.comp (tendsto_nat_ceil_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hr))).const_mul_atTop hθ)

/-- The number of letters sent times `h` is at most `n c` for large `n`, when `θ r h < c`. -/
theorem eventually_floor_mul_ceil_le {r θ h c : ℝ} (hr : 0 < r) (hθ : 0 ≤ θ) (hh : 0 ≤ h)
    (hc : θ * (r * h) < c) :
    ∀ᶠ n : ℕ in atTop, (⌊θ * ⌈r * n⌉₊⌋₊ : ℝ) * h ≤ n * c := by
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (c - θ * (r * h))) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by linarith)
  filter_upwards [hlim.eventually (eventually_ge_atTop (θ * h))] with n hn
  have h1 : (⌊θ * ⌈r * n⌉₊⌋₊ : ℝ) ≤ θ * ⌈r * n⌉₊ := Nat.floor_le (by positivity)
  have h2 : (⌈r * n⌉₊ : ℝ) < r * n + 1 := Nat.ceil_lt_add_one (by positivity)
  calc (⌊θ * ⌈r * n⌉₊⌋₊ : ℝ) * h ≤ θ * (r * n + 1) * h :=
        mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left h2.le hθ)) hh
    _ ≤ n * c := by nlinarith

variable {S E Q A X Y : Type*} [Fintype S] [Fintype E] [Fintype Q] [Fintype A] [Fintype X]
  [Fintype Y] [DecidableEq S] [DecidableEq A] [DecidableEq Q] [DecidableEq X]
  (ch : FiniteStateChannel Q X Y) (F : FiniteStateSource S E A)

/-- **Codes whose memory is the state of a source that approaches the capacity.** For an ergodic
source of entropy `H` per letter producing `r` letters per symbol and a fraction `θ` with
`θ r H < C`, some finite memory suffices to send the fraction `θ` of the letters. -/
theorem exists_sendsFraction {ρ : Q → ℝ} (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) {C : ℝ}
    (hgood : ch.HasNearCapacitySources ρ C) (hF : F.stateMatrix.IsIrreducible) {μ : S → ℝ}
    (hμ : MarkovChain.IsStationary F.stateMatrix μ) {H : ℝ}
    (hH : Tendsto (F.blockEntropy μ) atTop (𝓝 H)) {r θ : ℝ} (hr : 0 < r) (hθ₀ : 0 < θ)
    (hθ₁ : θ ≤ 1) (hθC : θ * (r * H) < C) :
    ∃ m : ℕ, SendsFraction (Fin m) ch F μ r θ {ρ} := by
  classical
  have hH0 : 0 ≤ H := F.entropy_nonneg_of_tendsto ⟨hμ.1, hμ.2.1⟩ hH
  set g := C - θ * (r * H) with hg
  have hg0 : 0 < g := by linarith
  obtain ⟨m, m', F₀, μ₀, R, hμ₀, hone, hR, hCR⟩ := hgood (g / 2) (by linarith)
  refine ⟨m, fun η hη ↦ ?_⟩
  set K := F₀.hmmKernel with hK
  set P := (ch.feedKernel K).stateMatrix with hP
  have hν₀ : (∀ z, 0 ≤ indepLaw μ₀ ρ z) ∧ ∑ z, indepLaw μ₀ ρ z = 1 :=
    ⟨fun z ↦ mul_nonneg (hμ₀.1 _) (hρ.1 _), by
      simp [indepLaw, Fintype.sum_prod_type, ← mul_sum, hρ.2, hμ₀.2]⟩
  rw [← ch.feedKernel_hmmKernel_stateMatrix, ← hK, ← hP] at hone
  simp only [ch.jointLawFS_eq_pairLaw] at hR
  -- the pairs that the joint process reaches
  set 𝓡 : Finset (Fin m × Q) :=
    {z | ∃ z₀ t, 0 < indepLaw μ₀ ρ z₀ ∧ 0 < (P ^ t) z₀ z} with h𝓡
  have hinit : ∀ z, 0 < indepLaw μ₀ ρ z → z ∈ 𝓡 := fun z hz ↦
    mem_filter.2 ⟨mem_univ z, z, 0, hz, by simp⟩
  obtain ⟨z₁, -, hz₁⟩ := exists_ne_zero_of_sum_ne_zero (hν₀.2.trans_ne one_ne_zero)
  obtain ⟨v₀, -, hv₀⟩ := exists_ne_zero_of_sum_ne_zero (hμ₀.2.trans_ne one_ne_zero)
  obtain ⟨s₁, -, -⟩ := exists_ne_zero_of_sum_ne_zero (hμ.2.1.trans_ne one_ne_zero)
  obtain ⟨a₀⟩ := F.hmmKernel.nonempty_letters s₁
  -- the number of letters sent is below what the source `F₀` carries
  set δ := g / (4 * (θ * r + 4)) with hδ
  have hθr : 0 < θ * r := mul_pos hθ₀ hr
  have hδ0 : 0 < δ := by positivity
  have hδg : δ * (θ * r + 4) = g / 4 := by rw [hδ]; field_simp
  have hκ := eventually_floor_mul_ceil_le (r := r) (θ := θ) (h := H + δ) (c := R - 4 * δ) hr
    hθ₀.le (by positivity) (by nlinarith)
  have hcode := ch.eventually_exists_codebooks K hν₀ hone hR (𝓡 := 𝓡)
    ⟨z₁, hinit z₁ ((hν₀.1 z₁).lt_of_ne' hz₁)⟩ (fun ν _ hν z hz ↦ by
      obtain ⟨z₂, hz₂, t, ht⟩ := hν z hz
      obtain ⟨z₀, t₀, h0, ht₀⟩ := (mem_filter.1 hz₂).2
      exact ⟨z₀, t₀ + t, h0, (ch.feedKernel K).pow_add_pos ht₀ ht⟩)
    F hF hμ hH (tendsto_floor_mul_ceil hr hθ₀) hδ0 hκ hη
  filter_upwards [hcode] with n hn
  obtain ⟨enc, dec, hpos, herr⟩ := hn
  have hk : ⌊θ * ⌈r * n⌉₊⌋₊ ≤ ⌈r * n⌉₊ :=
    Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hθ₁)
  refine ⟨ofPrefix hk a₀ (fun v w ↦ (enc v w).1) (fun v w ↦ (enc v w).2) v₀ dec,
    {z | (z.1, z.2.2) ∈ 𝓡}, fun z hz l z' hz' ↦ ?_, fun ρ' hρ' z hz ↦ ?_, fun z hz ↦ ?_⟩
  · -- the triples are never left
    obtain ⟨hnext, h2⟩ := of_kernel_prob_pos hz'
    have h1 := hpos _ hz fun i ↦ l.1 (Fin.castLE hk i)
    obtain ⟨z₀, t₀, h0, ht₀⟩ := (mem_filter.1 hz).2
    refine mem_filter.2 ⟨mem_univ _, z₀, t₀ + n, h0, (ch.feedKernel K).pow_add_pos ht₀ ?_⟩
    exact ch.feedKernel_pow_pos K (z := (z.1, z.2.2)) (z' := (z'.1, z'.2.2)) (hnext ▸ h1) h2
  · -- the first block starts in the state `v₀`
    rw [Set.mem_singleton_iff.1 hρ', initLaw] at hz
    split_ifs at hz with hstart
    · have h1 : 0 < ρ z.2.2 := (hρ.1 _).lt_of_ne' (right_ne_zero_of_mul hz.ne')
      refine hinit _ (mul_pos ?_ h1)
      rw [hstart]
      exact (hμ₀.1 v₀).lt_of_ne' hv₀
    · exact absurd hz (lt_irrefl _)
  · rw [nextMean_wrong_ofPrefix]
    exact herr (z.1, z.2.2) hz z.2.1

/-- **The fundamental theorem for codes with a finite memory, `r H ≤ C`.** Let the capacity `C` of
the channel from the law `ρ` of its initial state be approached by sources whose joint process with
the channel is ergodic. For an ergodic finite-state source of entropy `H` per letter, with
stationary law `μ`, producing `r > 0` letters per symbol of the channel, if `r H ≤ C` then for every
`ε > 0` there is a finite memory with which, for every long enough duration `n`, a code from `k`
letters to `n` symbols, `r n ≤ k < r n + 1`, has a frequency of errors and an equivocation per unit
of time below `ε` for every number of blocks. Shannon's proof (1948, pp. 411-413), with a memory
that follows the state of the source that approaches the capacity, and a small fraction of the
letters left out so that the case `r H = C` is covered. -/
theorem eventually_exists_errorFreqFrom_lt {ρ : Q → ℝ} (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1)
    {C : ℝ} (hgood : ch.HasNearCapacitySources ρ C)
    (hF : F.stateMatrix.IsIrreducible ∧ F.stateMatrix.IsCircuitGcd 1) {μ : S → ℝ}
    (hμ : MarkovChain.IsStationary F.stateMatrix μ) {H : ℝ}
    (hH : Tendsto (F.blockEntropy μ) atTop (𝓝 H)) {r : ℝ} (hr : 0 < r) (hrH : r * H ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, r * n ≤ k ∧ (k : ℝ) < r * n + 1 ∧
      ∃ c : MemoryCode (Fin m) A X Y k n, ∀ b : ℕ,
        c.errorFreqFrom ch F μ ρ b < ε ∧ r * c.equivocationFrom ch F μ ρ b < ε := by
  have hH0 : 0 ≤ H := F.entropy_nonneg_of_tendsto ⟨hμ.1, hμ.2.1⟩ hH
  obtain ⟨θ, hθ₀, hθ₁, hθ, hθε, hθε'⟩ := exists_fraction_of_le hr hH0 hrH hε
  obtain ⟨m, hm⟩ : ∃ m : ℕ, SendsFraction (Fin m) ch F μ r θ {ρ} := by
    rcases hθ with ⟨rfl, rfl⟩ | ⟨hθ, hθC⟩
    · obtain ⟨a, ha⟩ := F.exists_letter_of_entropy_eq_zero hF hμ hH
      obtain ⟨m, m', F₀, μ₀, -, hμ₀, -⟩ := hgood 1 one_pos
      obtain ⟨v₀, -, -⟩ := exists_ne_zero_of_sum_ne_zero (hμ₀.2.trans_ne one_ne_zero)
      have := F₀.hmmKernel.nonempty_letters v₀
      exact ⟨1, sendsFraction_one_of_letter ha⟩
    · exact exists_sendsFraction ch F hρ hgood hF.1 hμ hH hr hθ hθ₁ hθC
  refine ⟨m, ?_⟩
  filter_upwards [hm.eventually_exists_lt (by simpa using hρ) hμ hH hr hθ₁ (half_pos hε)]
    with n hn
  obtain ⟨c, hc⟩ := hn
  refine ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity), c, fun b ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hc ρ rfl b
  exact ⟨by linarith, by linarith⟩

/-- **The fundamental theorem for codes with a finite memory, `r H > C`.** Under the hypotheses of
`MemoryCode.eventually_exists_errorFreqFrom_lt`, if `r H > C`, then for every `ε > 0` there is a
finite memory with which, for every long enough duration `n`, a code from `k` letters to `n`
symbols, `r n ≤ k < r n + 1`, has an equivocation per unit of time below `r H - C + ε` for every
number of blocks. As in Shannon (1948, p. 413), a part of the letters, of entropy a little less than
`C` per unit of time, is sent, and the rest is neglected. -/
theorem eventually_exists_equivocationFrom_lt {ρ : Q → ℝ} (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1)
    {C : ℝ} (hgood : ch.HasNearCapacitySources ρ C) (hF : F.stateMatrix.IsIrreducible)
    {μ : S → ℝ} (hμ : MarkovChain.IsStationary F.stateMatrix μ) {H : ℝ}
    (hH : Tendsto (F.blockEntropy μ) atTop (𝓝 H)) {r : ℝ} (hr : 0 < r) (hrH : C < r * H)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, r * n ≤ k ∧ (k : ℝ) < r * n + 1 ∧
      ∃ c : MemoryCode (Fin m) A X Y k n, ∀ b : ℕ,
        r * c.equivocationFrom ch F μ ρ b < r * H - C + ε := by
  obtain ⟨θ, hθ₀, hθ₁, hθ, hθε⟩ := exists_fraction_of_lt hrH hε
  obtain ⟨m, hm⟩ : ∃ m : ℕ, SendsFraction (Fin m) ch F μ r θ {ρ} := by
    rcases hθ with rfl | ⟨hθ, hθC⟩
    · obtain ⟨m, m', F₀, μ₀, -, hμ₀, -⟩ := hgood 1 one_pos
      obtain ⟨v₀, -, -⟩ := exists_ne_zero_of_sum_ne_zero (hμ₀.2.trans_ne one_ne_zero)
      obtain ⟨s₁, -, -⟩ := exists_ne_zero_of_sum_ne_zero (hμ.2.1.trans_ne one_ne_zero)
      have := F₀.hmmKernel.nonempty_letters v₀
      have := F.hmmKernel.nonempty_letters s₁
      exact ⟨1, sendsFraction_zero⟩
    · exact exists_sendsFraction ch F hρ hgood hF hμ hH hr hθ hθ₁ hθC
  refine ⟨m, ?_⟩
  filter_upwards [hm.eventually_exists_lt (by simpa using hρ) hμ hH hr hθ₁ (half_pos hε)]
    with n hn
  obtain ⟨c, hc⟩ := hn
  refine ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity), c, fun b ↦ ?_⟩
  have h2 := (hc ρ rfl b).2
  linarith

end MemoryCode

end InformationTheory
