module

public import InformationTheory.Channels.MemoryCodeBounds

/-! # Sending a fraction of the letters without errors

A code that sends only the first `k'` of the `k` letters of a block, and has them decoded without
errors but for a small probability, has a frequency of errors of at most about `1 - k' / k` and an
equivocation of at most about `H (1 - k' / k)` per letter: the letters that are not sent are those
that remain uncertain. This is how Shannon (1948, p. 413) obtains the equivocation `H - C + ε` for a
source of entropy `H > C`: "we could merely send `C` bits per second from the source, completely
neglecting the remainder of the information generated". The same device covers the case where the
rate of the source is equal to the capacity, by leaving out a small fraction of the letters.

`MemoryCode.SendsFraction ch F μ r θ 𝓛` states that codes with the memory `M` send the fraction `θ`
of the letters over `n` symbols, for `⌈r n⌉` letters and all large `n`, with a probability of error
as small as desired in every block, for every initial law of the channel in `𝓛`.

## Main definitions

* `MemoryCode.ofPrefix`: a code for blocks of `k'` letters used on blocks of `k` letters
* `MemoryCode.SendsFraction`

## Main results

* `MemoryCode.nextMean_wrong_ofPrefix`
* `MemoryCode.SendsFraction.eventually_exists_lt`
* `MemoryCode.sendsFraction_zero`, `MemoryCode.sendsFraction_one_of_letter`
-/

@[expose] public section

open Filter Topology Finset

namespace InformationTheory

namespace MemoryCode

section Prefix

variable {M S Q A X Y : Type*} {k k' n : ℕ}

/-- A code for blocks of `k'` letters used on blocks of `k ≥ k'` letters: the first `k'` letters of
a block are sent, and the others are decoded as the letter `a₀`. -/
def ofPrefix (hk : k' ≤ k) (a₀ : A) (enc : M → (Fin k' → A) → Fin n → X)
    (next : M → (Fin k' → A) → M) (start : M) (dec : (Fin n → Y) → Fin k' → A) :
    MemoryCode M A X Y k n where
  enc m w := enc m fun i ↦ w (Fin.castLE hk i)
  next m w := next m fun i ↦ w (Fin.castLE hk i)
  start := start
  dec y i := if h : (i : ℕ) < k' then dec y ⟨i, h⟩ else a₀

variable [Fintype M] [Fintype S] [Fintype Q] [Fintype A] [Fintype Y] [DecidableEq M]
  [DecidableEq S] [DecidableEq Q] [DecidableEq A]

omit [DecidableEq A] in
/-- A transition of the kernel of a code moves the memory by `next`, and the state of the channel
along a path on which the input sent is received as the output. -/
theorem of_kernel_prob_pos {c : MemoryCode M A X Y k n} {ch : FiniteStateChannel Q X Y}
    {G : HMMKernel S A} {z z' : M × S × Q} {l : (Fin k → A) × (Fin n → Y)}
    (h : 0 < (c.kernel ch G).prob z l z') : c.next z.1 l.1 = z'.1 ∧
      0 < ch.outputProbTo z.2.2 (List.ofFn (c.enc z.1 l.1)) (List.ofFn l.2) z'.2.2 := by
  by_cases hnext : c.next z.1 l.1 = z'.1
  · refine ⟨hnext, (ch.outputProbTo_nonneg _ _ _ _).lt_of_ne' fun h0 ↦ ?_⟩
    simp [kernel, h0] at h
  · simp [kernel, hnext] at h

/-- The probability of an error among the first `k'` letters of a block is that of the code for
blocks of `k'` letters. -/
theorem nextMean_wrong_ofPrefix (hk : k' ≤ k) (a₀ : A) (enc : M → (Fin k' → A) → Fin n → X)
    (next : M → (Fin k' → A) → M) (start : M) (dec : (Fin n → Y) → Fin k' → A)
    (ch : FiniteStateChannel Q X Y) (G : HMMKernel S A) (z : M × S × Q) :
    ((ofPrefix hk a₀ enc next start dec).kernel ch G).nextMean
        ((ofPrefix hk a₀ enc next start dec).wrong k') z =
      ∑ u : Fin k' → A, G.emitFrom z.2.1 (List.ofFn u) *
        ∑ y, ch.blockProb z.2.2 (enc z.1 u) y * (if dec y = u then 0 else 1) := by
  set τ : (Fin k → A) → Fin k' → A := fun w i ↦ w (Fin.castLE hk i) with hτ
  have hwrong : ∀ w y, (ofPrefix hk a₀ enc next start dec).wrong k' (w, y) =
      if dec y = τ w then 0 else 1 := fun w y ↦ by
    refine if_congr ⟨fun h ↦ funext fun i ↦ ?_, fun h i hi ↦ ?_⟩ rfl rfl
    · have := h (Fin.castLE hk i) i.2
      simpa [ofPrefix] using this
    · simp only [ofPrefix, dite_eq_left hi, h, hτ]
      rfl
  have hlaw : ∀ {N : ℕ} (w : Fin N → A),
      G.law (Pi.single z.2.1 1) N w = G.emitFrom z.2.1 (List.ofFn w) := fun w ↦ by
    simp [HMMKernel.law, Pi.single_apply]
  rw [nextMean_kernel, ← sum_fiberwise univ τ]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [← hlaw u, ← G.sum_law_filter_castLE (Pi.single z.2.1 1) hk u, sum_mul]
  refine sum_congr rfl fun w hw ↦ ?_
  have hw' : τ w = u := (mem_filter.1 hw).2
  rw [hlaw w]
  refine congrArg₂ _ rfl (sum_congr rfl fun y _ ↦ ?_)
  rw [hwrong, hw']
  subst hw'
  rfl

end Prefix

section Fraction

variable {M S E Q A X Y : Type*} [Fintype M] [Fintype S] [Fintype E] [Fintype Q] [Fintype A]
  [Fintype Y] [DecidableEq M] [DecidableEq S] [DecidableEq Q] [DecidableEq A]
  {ch : FiniteStateChannel Q X Y} {F : FiniteStateSource S E A} {μ : S → ℝ} {r θ : ℝ}
  {𝓛 : Set (Q → ℝ)}

variable (M ch F μ r θ 𝓛) in
/-- Codes with the memory `M` send the fraction `θ` of the letters of the source `F`, which produces
`r` letters per symbol of the channel: for every `η > 0` and every large `n` there is a code from
`k = ⌈r n⌉` letters to `n` symbols that decodes the first `⌊θ k⌋` letters of a block with a
probability of error at most `η` from every triple of states (of the memory, of the source, of the
channel) in a set `G` that contains the starting triples, for the initial laws of the channel in
`𝓛`, and is never left. -/
def SendsFraction : Prop :=
  ∀ η > 0, ∀ᶠ n : ℕ in atTop, ∃ (c : MemoryCode M A X Y ⌈r * n⌉₊ n) (G : Set (M × S × Q)),
    (∀ z ∈ G, ∀ l z', 0 < (c.kernel ch F.hmmKernel).prob z l z' → z' ∈ G) ∧
    (∀ ρ ∈ 𝓛, ∀ z, 0 < c.initLaw μ ρ z → z ∈ G) ∧
    ∀ z ∈ G, (c.kernel ch F.hmmKernel).nextMean (c.wrong ⌊θ * ⌈r * n⌉₊⌋₊) z ≤ η

/-- The entropy per letter of a source is nonnegative. -/
theorem _root_.InformationTheory.FiniteStateSource.entropy_nonneg_of_tendsto
    (hμ : (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1) {H : ℝ}
    (hH : Tendsto (F.blockEntropy μ) atTop (𝓝 H)) : 0 ≤ H :=
  ge_of_tendsto' hH fun N ↦ by
    have := F.hmmKernel.law_isProb hμ N
    simp_rw [← F.letterLaw_eq_law] at this
    rw [F.blockEntropy_eq]
    exact div_nonneg (entropy_nonneg this) (Nat.cast_nonneg _)

/-- The bounds on the frequency of errors and on the equivocation when the fraction `θ` of the `k`
letters is decoded with a probability of error at most `η`. -/
private theorem lt_of_fraction {k n : ℕ} (hk0 : 0 < k) (c : MemoryCode M A X Y k n)
    {G : Set (M × S × Q)} (hG : ∀ z ∈ G, ∀ l z', 0 < (c.kernel ch F.hmmKernel).prob z l z' → z' ∈ G)
    {ρ : Q → ℝ} (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) (hinit : ∀ z, 0 < c.initLaw μ ρ z → z ∈ G)
    {η : ℝ} (hη₀ : 0 ≤ η)
    (herr : ∀ z ∈ G, (c.kernel ch F.hmmKernel).nextMean (c.wrong ⌊θ * k⌋₊) z ≤ η)
    (hμ : MarkovChain.IsStationary F.stateMatrix μ) {H : ℝ}
    (hH : Tendsto (F.blockEntropy μ) atTop (𝓝 H)) (hr : 0 < r) (hθ₁ : θ ≤ 1)
    {ε : ℝ} (hη₁ : η ≤ ε / 2) (hη₂ : r * (η * Real.log (Fintype.card A)) ≤ ε / 4)
    (hk₁ : (1 : ℝ) / k < ε / 2) (hk₂ : r * Real.log 2 * ((1 : ℝ) / k) +
      r * (F.blockEntropy μ k - H) + r * H * ((1 : ℝ) / k) < ε / 2) (hε : 0 < ε) (b : ℕ) :
    c.errorFreqFrom ch F μ ρ b < 1 - θ + ε ∧
      r * c.equivocationFrom ch F μ ρ b < (1 - θ) * (r * H) + ε := by
  have hμp : (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1 := ⟨hμ.1, hμ.2.1⟩
  have hH0 : 0 ≤ H := F.entropy_nonneg_of_tendsto hμp hH
  have hℓ0 : 0 ≤ Real.log (Fintype.card A) := Real.log_natCast_nonneg _
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hk'k : ⌊θ * k⌋₊ ≤ k := Nat.floor_le_of_le (mul_le_of_le_one_left hkR.le hθ₁)
  have hfl : θ * k - 1 < ⌊θ * k⌋₊ := Nat.sub_one_lt_floor _
  generalize ⌊θ * k⌋₊ = k' at herr hk'k hfl
  have hk'k' : (k' : ℝ) ≤ k := by exact_mod_cast hk'k
  have hfrac : ((k : ℝ) - k') / k ≤ 1 - θ + 1 / k := by
    rw [div_le_iff₀ hkR, add_mul, one_div, inv_mul_cancel₀ hkR.ne']
    linarith
  refine ⟨?_, ?_⟩
  · have h1 := c.errorFreqFrom_le ch hμp hρ hG hinit hk'k herr b
    linarith
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have h0 : c.equivocationFrom ch F μ ρ 0 = 0 := by simp [equivocationFrom]
    rw [h0, mul_zero]
    have : 0 ≤ (1 - θ) * (r * H) := mul_nonneg (by linarith) (mul_nonneg hr.le hH0)
    linarith
  have h1 := c.equivocationFrom_le ch hμ hρ hG hinit hk'k herr hb
  have h2 := F.mul_le_entropy_letterLaw hμ hH k'
  have h3 : entropy (fun x : Fin k → A ↦ F.letterLaw μ x) = F.blockEntropy μ k * k := by
    rw [F.blockEntropy_eq, div_mul_cancel₀ _ hkR.ne']
  rw [h3] at h1
  generalize Real.log (Fintype.card A) = ℓ at *
  generalize entropy (fun x : Fin k' → A ↦ F.letterLaw μ x) = h' at *
  generalize F.blockEntropy μ k = g at *
  generalize c.equivocationFrom ch F μ ρ b = q at *
  have h4 : q ≤ Real.log 2 * (1 / k) + η * ℓ + (g - H) + H * (1 - θ + 1 / k) := by
    refine h1.trans ?_
    rw [div_le_iff₀ hkR]
    have e1 : (Real.log 2 * (1 / k) + η * ℓ + (g - H) + H * (1 - θ + 1 / k)) * k =
        Real.log 2 + η * (k * ℓ) + (g * k - H * k) + H * ((1 - θ + 1 / k) * k) := by field_simp
    have e2 : (k : ℝ) - k' ≤ (1 - θ + 1 / k) * k := (div_le_iff₀ hkR).1 hfrac
    have e3 := mul_le_mul_of_nonneg_left e2 hH0
    have e4 : η * (k' * ℓ) ≤ η * (k * ℓ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk'k' hℓ0) hη₀
    rw [e1]
    linarith
  calc r * q ≤ r * (Real.log 2 * (1 / k) + η * ℓ + (g - H) + H * (1 - θ + 1 / k)) :=
        mul_le_mul_of_nonneg_left h4 hr.le
    _ = (r * Real.log 2 * (1 / k) + r * (g - H) + r * H * (1 / k)) + r * (η * ℓ) +
        (1 - θ) * (r * H) := by ring
    _ < _ := by linarith

/-- **The letters that are not sent are those that remain uncertain.** When codes send the fraction
`θ` of the letters, for every `ε > 0` and every large `n` there is a code from `k = ⌈r n⌉` letters
to `n` symbols whose frequency of errors is below `1 - θ + ε` and whose equivocation per unit of
time is below `(1 - θ) r H + ε`, for every number of blocks. -/
theorem SendsFraction.eventually_exists_lt (h : SendsFraction M ch F μ r θ 𝓛)
    (hlaws : ∀ ρ ∈ 𝓛, (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1)
    (hμ : MarkovChain.IsStationary F.stateMatrix μ) {H : ℝ}
    (hH : Tendsto (F.blockEntropy μ) atTop (𝓝 H)) (hr : 0 < r) (hθ₁ : θ ≤ 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ c : MemoryCode M A X Y ⌈r * n⌉₊ n, ∀ ρ ∈ 𝓛, ∀ b : ℕ,
      c.errorFreqFrom ch F μ ρ b < 1 - θ + ε ∧
        r * c.equivocationFrom ch F μ ρ b < (1 - θ) * (r * H) + ε := by
  have hℓ0 : 0 ≤ Real.log (Fintype.card A) := Real.log_natCast_nonneg _
  obtain ⟨η, hη0, hη1, hη2⟩ : ∃ η > 0, η ≤ ε / 2 ∧ r * (η * Real.log (Fintype.card A)) ≤ ε / 4 := by
    generalize Real.log (Fintype.card A) = ℓ at hℓ0
    have hrℓ : 0 < r * ℓ + 1 := by positivity
    refine ⟨min (ε / 2) (ε / (4 * (r * ℓ + 1))), lt_min (by positivity) (by positivity),
      min_le_left _ _, ?_⟩
    have h1 := (le_div_iff₀ (by positivity)).1 (min_le_right (ε / 2) (ε / (4 * (r * ℓ + 1))))
    have h2 : 0 < min (ε / 2) (ε / (4 * (r * ℓ + 1))) := lt_min (by positivity) (by positivity)
    nlinarith
  -- the number of letters grows
  have hk : Tendsto (fun n : ℕ ↦ ⌈r * n⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hr)
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (⌈r * n⌉₊ : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp hk
  have hrest : Tendsto (fun n : ℕ ↦ r * Real.log 2 * ((1 : ℝ) / (⌈r * n⌉₊ : ℝ)) +
      r * (F.blockEntropy μ ⌈r * n⌉₊ - H) + r * H * ((1 : ℝ) / (⌈r * n⌉₊ : ℝ))) atTop (𝓝 0) := by
    have h1 := ((hinv.const_mul (r * Real.log 2)).add
      (((hH.comp hk).sub_const H).const_mul r)).add (hinv.const_mul (r * H))
    simpa using h1
  filter_upwards [h η hη0, hinv.eventually (gt_mem_nhds (half_pos hε)),
    hrest.eventually (gt_mem_nhds (half_pos hε)), hk.eventually (eventually_gt_atTop 0)]
    with n hc hn1 hn2 hk0
  obtain ⟨c, G, hG, hinit, herr⟩ := hc
  exact ⟨c, fun ρ hρ b ↦ lt_of_fraction hk0 c hG (hlaws ρ hρ) (hinit ρ hρ) hη0.le herr hμ hH hr hθ₁
    hη1 hη2 hn1 hn2 hε b⟩

/-- Sending nothing. -/
theorem sendsFraction_zero [Nonempty M] [Nonempty X] [Nonempty A] :
    SendsFraction M ch F μ r 0 𝓛 := fun η hη ↦ Eventually.of_forall fun n ↦ by
  obtain ⟨m₀⟩ := ‹Nonempty M›
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨a₀⟩ := ‹Nonempty A›
  refine ⟨⟨fun _ _ _ ↦ x₀, fun m _ ↦ m, m₀, fun _ _ ↦ a₀⟩, Set.univ, fun _ _ _ _ _ ↦ Set.mem_univ _,
    fun _ _ _ _ ↦ Set.mem_univ _, fun z _ ↦ le_trans (le_of_eq ?_) hη.le⟩
  simp [HMMKernel.nextMean, wrong]

/-- A source that produces only the letter `a` needs nothing sent. -/
theorem sendsFraction_one_of_letter [Nonempty M] [Nonempty X] {a : A}
    (ha : ∀ s l s', 0 < F.hmmKernel.prob s l s' → l = a) :
    SendsFraction M ch F μ r 1 𝓛 := fun η hη ↦ Eventually.of_forall fun n ↦ by
  obtain ⟨m₀⟩ := ‹Nonempty M›
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ⟨⟨fun _ _ _ ↦ x₀, fun m _ ↦ m, m₀, fun _ _ ↦ a⟩, Set.univ, fun _ _ _ _ _ ↦ Set.mem_univ _,
    fun _ _ _ _ ↦ Set.mem_univ _, fun z _ ↦ le_trans (le_of_eq ?_) hη.le⟩
  -- a block of positive probability repeats the letter `a`
  have hrep : ∀ (w : List A) (s : S), F.hmmKernel.emitFrom s w ≠ 0 → ∀ l ∈ w, l = a := by
    intro w
    induction w with
    | nil => simp
    | cons l w ih =>
      intro s hs l' hl'
      rw [HMMKernel.emitFrom] at hs
      obtain ⟨s', -, hs'⟩ := exists_ne_zero_of_sum_ne_zero hs
      rcases List.mem_cons.1 hl' with rfl | h'
      · exact ha s _ s' ((F.hmmKernel.prob_nonneg _ _ _).lt_of_ne' (left_ne_zero_of_mul hs'))
      · exact ih s' (right_ne_zero_of_mul hs') l' h'
  rw [nextMean_kernel]
  refine sum_eq_zero fun w _ ↦ ?_
  by_cases hw : F.hmmKernel.emitFrom z.2.1 (List.ofFn w) = 0
  · rw [hw, zero_mul]
  · refine mul_eq_zero_of_right _ (sum_eq_zero fun y _ ↦ mul_eq_zero_of_right _ ?_)
    exact ite_eq_left fun i _ ↦ (hrep _ _ hw (w i) (List.mem_ofFn.2 ⟨i, rfl⟩)).symm

end Fraction

section Choice

variable {r H C ε : ℝ}

/-- A fraction of the letters for a source of rate at most the capacity: a little less than all of
them, or all of them when the source has zero entropy. -/
theorem exists_fraction_of_le (hr : 0 < r) (hH : 0 ≤ H) (hrH : r * H ≤ C) (hε : 0 < ε) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ (θ = 1 ∧ H = 0 ∨ 0 < θ ∧ θ * (r * H) < C) ∧ 1 - θ ≤ ε / 2 ∧
      (1 - θ) * (r * H) ≤ ε / 2 := by
  rcases hH.eq_or_lt with h | h
  · exact ⟨1, zero_le_one, le_rfl, Or.inl ⟨rfl, h.symm⟩, by linarith, by rw [← h]; linarith⟩
  have hrH0 : 0 < r * H := mul_pos hr h
  set t := min (1 / 2) (ε / (2 * (1 + r * H))) with ht
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t ≤ 1 / 2 := min_le_left _ _
  have ht2 : t * (2 * (1 + r * H)) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  refine ⟨1 - t, by linarith, by linarith, Or.inr ⟨by linarith, ?_⟩, ?_, ?_⟩ <;> nlinarith

/-- A fraction of the letters for a source of rate above the capacity: a little less than
`C / (r H)`, or none when the capacity is zero. -/
theorem exists_fraction_of_lt (hrH : C < r * H) (hε : 0 < ε) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ (θ = 0 ∨ 0 < θ ∧ θ * (r * H) < C) ∧
      (1 - θ) * (r * H) ≤ r * H - C + ε / 2 := by
  rcases le_or_gt C 0 with h | h
  · exact ⟨0, le_rfl, zero_le_one, Or.inl rfl, by linarith⟩
  have hrH0 : 0 < r * H := h.trans hrH
  set t := min (1 / 2) (ε / (2 * C)) with ht
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t ≤ 1 / 2 := min_le_left _ _
  have ht2 : t * (2 * C) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hmul : (1 - t) * C / (r * H) * (r * H) = (1 - t) * C := div_mul_cancel₀ _ hrH0.ne'
  have hpos : 0 < (1 - t) * C / (r * H) := div_pos (mul_pos (by linarith) h) hrH0
  refine ⟨(1 - t) * C / (r * H), hpos.le, ?_, Or.inr ⟨hpos, ?_⟩, ?_⟩
  · rw [div_le_one hrH0]
    nlinarith
  · rw [hmul]
    nlinarith
  · rw [sub_mul, hmul]
    nlinarith

end Choice

end MemoryCode

end InformationTheory
