module

public import InformationTheory.Coding.EntropyMap
public import InformationTheory.Coding.WordSums
public import InformationTheory.Constrained.Basic

/-! # The entropy of a random signal

A random signal of a channel of capacity `C`, of mean duration `d`, has an entropy at most
`y d + K`, for every `y > C` and a constant `K` that depends on the channel and on `y` only
(`ConstrainedChannel.exists_entropyMap_le`). The argument is Shannon's comparison with equally
likely signals (1948): the signals are classed by the integer part `k` of their duration; in a class
the entropy is largest when all the signals are equally likely, and is then the logarithm of their
number, which is at most the number `N(k + 1)` of the signals of duration at most `k + 1`, hence
`C k + o(k)`. The class itself, an integer of mean at most `d`, has an entropy `o(d)`.

Applied to long sequences of letters, it shows that the entropy per unit time of the input of the
channel does not exceed the capacity: if the letters `a` of a unifilar source are sent as signals
`e a` that can be recovered from their concatenation, the entropy of the source per letter is at
most `C` times the mean duration of the signal of a letter
(`ConstrainedChannel.entropy_le_mul_meanDuration_letter`).

## Main results

* `InformationTheory.entropy_le_add_log`: Gibbs' inequality for weights that do not sum to one.
* `InformationTheory.ConstrainedChannel.exists_numSignals_le_exp`: the number of signals of duration
  at most `T` is at most `K e^{y T}`.
* `InformationTheory.ConstrainedChannel.exists_entropyMap_le`
* `InformationTheory.ConstrainedChannel.entropy_le_mul_meanDuration_letter`
-/

@[expose] public section

open Finset

namespace InformationTheory

/-- **Gibbs' inequality for weights.** For a probability vector `p` and weights `q ≥ 0` of total at
most `K`, positive where `p` is, `H(p) ≤ -∑ pₐ log qₐ + log K`. -/
theorem entropy_le_add_log {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1) (hq : ∀ a, 0 ≤ q a) (hpq : ∀ a, q a = 0 → p a = 0)
    {K : ℝ} (hK : ∑ a, q a ≤ K) :
    entropy p ≤ -∑ a, p a * Real.log (q a) + Real.log K := by
  set Z := ∑ a, q a
  have hZ : 0 < Z := by
    refine (sum_nonneg fun a _ ↦ hq a).lt_of_ne fun h ↦ ?_
    have h0 := (sum_eq_zero_iff_of_nonneg fun a _ ↦ hq a).1 h.symm
    have : ∑ a, p a = 0 := sum_eq_zero fun a ha ↦ hpq a (h0 a ha)
    linarith [hp.2]
  have h := (entropy_le_neg_sum_mul_log hp (q := fun a ↦ q a / Z)
    ⟨fun a ↦ div_nonneg (hq a) hZ.le, by rw [← sum_div, div_self hZ.ne']⟩
    fun a h ↦ hpq a ((div_eq_zero_iff.1 h).resolve_right hZ.ne')).1
  have h1 : ∑ a, p a * Real.log (q a / Z) = ∑ a, p a * Real.log (q a) - Real.log Z := by
    have : Real.log Z = ∑ a, p a * Real.log Z := by rw [← sum_mul, hp.2, one_mul]
    rw [this, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ ↦ ?_
    by_cases h0 : q a = 0
    · simp [hpq a h0]
    · rw [Real.log_div h0 hZ.ne', mul_sub]
  have := Real.log_le_log hZ hK
  linarith

/-- **Equally likely is best, in a class.** Nonnegative weights `r` of total `R` on a set of at most
`M` elements satisfy `-∑ r log r ≤ -R log R + R log M`. -/
private theorem sum_negMulLog_le {ι : Type*} (s : Finset ι) {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) {M : ℝ}
    (hs : s.Nonempty) (hM : (#s : ℝ) ≤ M) :
    ∑ i ∈ s, Real.negMulLog (r i) ≤
      Real.negMulLog (∑ i ∈ s, r i) + (∑ i ∈ s, r i) * Real.log M := by
  set R := ∑ i ∈ s, r i
  rcases (sum_nonneg fun i (_ : i ∈ s) ↦ hr i).eq_or_lt with h0 | h0
  · have h1 := (sum_eq_zero_iff_of_nonneg fun i (_ : i ∈ s) ↦ hr i).1 h0.symm
    rw [show R = 0 from h0.symm, sum_eq_zero fun i hi ↦ by rw [h1 i hi, Real.negMulLog_zero]]
    simp
  · have h1 : ∑ i : s, r i / R = 1 := by
      rw [sum_coe_sort s fun i ↦ r i / R, ← sum_div, div_self h0.ne']
    have h2 := (entropy_le_log_card (p := fun i : s ↦ r i / R)
      ⟨fun i ↦ div_nonneg (hr i) h0.le, h1⟩).1
    rw [entropy, sum_coe_sort s fun i ↦ Real.negMulLog (r i / R), Fintype.card_coe] at h2
    have h3 : ∑ i ∈ s, Real.negMulLog (r i) =
        Real.negMulLog R + R * ∑ i ∈ s, Real.negMulLog (r i / R) := by
      have h4 : ∀ i, Real.negMulLog (r i) =
          r i / R * Real.negMulLog R + R * Real.negMulLog (r i / R) := fun i ↦ by
        rw [← Real.negMulLog_mul, mul_div_cancel₀ _ h0.ne']
      rw [sum_congr rfl fun i _ ↦ h4 i, sum_add_distrib, ← sum_mul, ← sum_div, div_self h0.ne',
        one_mul, ← mul_sum]
    rw [h3]
    have hcard : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
    have := mul_le_mul_of_nonneg_left (h2.trans (Real.log_le_log hcard hM)) h0.le
    linarith

namespace ConstrainedChannel

variable {Q A : Type*} [Fintype A]

/-- By the definition of the capacity `C`, for every `y > C` the number of signals of duration at
most `T` is at most `K e^{y T}`, for a constant `K`. -/
theorem exists_numSignals_le_exp {ch : ConstrainedChannel Q A} {C : ℝ} (hC : ch.HasCapacity C)
    {y : ℝ} (hy : C < y) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ T, 0 ≤ T → (ch.numSignals T : ℝ) ≤ K * Real.exp (y * T) := by
  have hy0 : 0 < y := hC.nonneg.trans_lt hy
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 (hC.eventually_lt_const hy)
  have hmono : ∀ {T T' : ℝ}, T ≤ T' → ch.numSignals T ≤ ch.numSignals T' := fun h ↦
    Set.ncard_le_ncard (fun _ hw ↦ ⟨hw.1, hw.2.trans h⟩)
      ((ch.finite_setOf_duration_le _).subset fun _ hw ↦ hw.2)
  refine ⟨max 1 (ch.numSignals (max T₀ 1) : ℝ), le_max_left _ _, fun T hT ↦ ?_⟩
  rcases le_total T (max T₀ 1) with h | h
  · calc (ch.numSignals T : ℝ) ≤ ch.numSignals (max T₀ 1) := by exact_mod_cast hmono h
      _ ≤ max 1 (ch.numSignals (max T₀ 1) : ℝ) * 1 := by rw [mul_one]; exact le_max_right _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity)) (by positivity)
  · have hT0 : 0 < T := one_pos.trans_le ((le_max_right T₀ 1).trans h)
    have h1 := (div_lt_iff₀ hT0).1 (hT₀ T ((le_max_left T₀ 1).trans h))
    have h2 : (ch.numSignals T : ℝ) ≤ Real.exp (y * T) := by
      rcases (ch.numSignals T).eq_zero_or_pos with h0 | h0
      · rw [h0, Nat.cast_zero]
        positivity
      · exact ((Real.log_lt_iff_lt_exp (by exact_mod_cast h0)).1 h1).le
    exact h2.trans (le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _))

/-- **The entropy of a random signal.** For a channel of capacity `C` and `y > C`, there is a
constant `K` such that every random signal `f a`, `a` having any law `p` on a finite type, has an
entropy at most `y` times its mean duration, plus `K`. Shannon's comparison: among the signals of
nearly the same duration the entropy is largest when they are equally likely, and it is then the
logarithm of their number. -/
theorem exists_entropyMap_le [DecidableEq A] {ch : ConstrainedChannel Q A} {C : ℝ}
    (hC : ch.HasCapacity C) {y : ℝ} (hy : C < y) :
    ∃ K : ℝ, ∀ {α : Type*} [Fintype α] (p : α → ℝ) (f : α → List A),
      (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1 → (∀ a, p a ≠ 0 → ch.IsAllowed (f a)) →
        entropyMap p f ≤ y * ∑ a, p a * ch.duration (f a) + K := by
  classical
  obtain ⟨z, hz, hzy⟩ := exists_between hy
  obtain ⟨M, hM, hN⟩ := exists_numSignals_le_exp hC hz
  have hz0 : 0 < z := hC.nonneg.trans_lt hz
  have hy0 : 0 < y := hz0.trans hzy
  have hM0 : 0 < M := one_pos.trans_le hM
  -- the weights of the classes
  have hx0 : 0 ≤ Real.exp (-(y - z)) := (Real.exp_pos _).le
  have hx1 : Real.exp (-(y - z)) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  refine ⟨Real.log M + z + Real.log (1 - Real.exp (-(y - z)))⁻¹, fun {α} _ p f hp hf ↦ ?_⟩
  let P : List A → ℝ := fun c ↦ ∑ a with f a = c, p a
  have hP0 : ∀ c, 0 ≤ P c := fun c ↦ sum_nonneg fun a _ ↦ hp.1 a
  let J : Finset (List A) := {c ∈ univ.image f | P c ≠ 0}
  let κ : List A → ℕ := fun c ↦ ⌊ch.duration c⌋₊
  let R : ℕ → ℝ := fun k ↦ ∑ c ∈ J with κ c = k, P c
  have hR0 : ∀ k, 0 ≤ R k := fun k ↦ sum_nonneg fun c _ ↦ hP0 c
  have hmaps : ∀ c ∈ J, κ c ∈ J.image κ := fun c hc ↦ mem_image_of_mem κ hc
  have hsumJ : ∀ g : List A → ℝ, ∑ c ∈ J, P c * g c = ∑ a, p a * g (f a) := fun g ↦ by
    rw [sum_filter_of_ne fun c _ h ↦ left_ne_zero_of_mul h,
      ← sum_fiberwise_of_maps_to (fun a _ ↦ mem_image_of_mem f (mem_univ a)) fun a ↦ p a * g (f a)]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [sum_mul]
    exact sum_congr rfl fun a ha ↦ by rw [(mem_filter.1 ha).2]
  have hsumR : ∑ k ∈ J.image κ, R k = 1 := by
    have h := hsumJ fun _ ↦ 1
    simp only [mul_one] at h
    rw [sum_fiberwise_of_maps_to hmaps, h, hp.2]
  -- the mean of the class is at most the mean duration
  set E := ∑ k ∈ J.image κ, R k * k
  have hE : E ≤ ∑ a, p a * ch.duration (f a) := by
    rw [← hsumJ ch.duration]
    calc E = ∑ k ∈ J.image κ, ∑ c ∈ J with κ c = k, P c * κ c :=
          sum_congr rfl fun k _ ↦ by
            rw [sum_mul]
            exact sum_congr rfl fun c hc ↦ by rw [(mem_filter.1 hc).2]
      _ = ∑ c ∈ J, P c * κ c := sum_fiberwise_of_maps_to hmaps _
      _ ≤ _ := sum_le_sum fun c _ ↦
          mul_le_mul_of_nonneg_left (Nat.floor_le (ch.duration_nonneg c)) (hP0 c)
  -- in a class, equally likely signals are best
  have h1 : entropyMap p f ≤
      ∑ k ∈ J.image κ, (Real.negMulLog (R k) + R k * (Real.log M + z * (k + 1))) := by
    have h2 : entropyMap p f = ∑ c ∈ J, Real.negMulLog (P c) := by
      have h3 : ∀ c ∈ univ.image f, Real.negMulLog (P c) ≠ 0 → P c ≠ 0 := fun c _ h h0 ↦
        h (by rw [h0, Real.negMulLog_zero])
      exact (sum_filter_of_ne h3).symm
    rw [h2, ← sum_fiberwise_of_maps_to hmaps]
    refine sum_le_sum fun k hk ↦ ?_
    obtain ⟨c₀, hc₀, hk₀⟩ := mem_image.1 hk
    have hcard : (#{c ∈ J | κ c = k} : ℝ) ≤ M * Real.exp (z * (k + 1)) := by
      refine le_trans ?_ (hN (k + 1) (by positivity))
      rw [← Set.ncard_coe_finset]
      refine Nat.cast_le.2 (Set.ncard_le_ncard (fun c hc ↦ ?_)
        ((ch.finite_setOf_duration_le _).subset fun _ hw ↦ hw.2))
      obtain ⟨hcJ, hck⟩ := mem_filter.1 (mem_coe.1 hc)
      obtain ⟨-, hc0⟩ := mem_filter.1 hcJ
      obtain ⟨a, ha, ha0⟩ := exists_ne_zero_of_sum_ne_zero hc0
      refine ⟨(mem_filter.1 ha).2 ▸ hf a ha0, ?_⟩
      rw [← hck]
      exact (Nat.lt_floor_add_one _).le
    have h3 := sum_negMulLog_le {c ∈ J | κ c = k} hP0 ⟨c₀, mem_filter.2 ⟨hc₀, hk₀⟩⟩ hcard
    rwa [Real.log_mul hM0.ne' (Real.exp_pos _).ne', Real.log_exp] at h3
  -- the entropy of the class
  have h4 : ∑ k ∈ J.image κ, Real.negMulLog (R k) ≤
      (y - z) * E + Real.log (1 - Real.exp (-(y - z)))⁻¹ := by
    have h5 := entropy_le_add_log (p := fun k : J.image κ ↦ R k)
      (q := fun k : J.image κ ↦ Real.exp (-(y - z)) ^ (k : ℕ))
      ⟨fun k ↦ hR0 k, by rw [sum_coe_sort (J.image κ) R, hsumR]⟩ (fun k ↦ pow_nonneg hx0 _)
      (fun k h ↦ absurd h (pow_pos (Real.exp_pos _) _).ne') (K := (1 - Real.exp (-(y - z)))⁻¹) (by
        rw [sum_coe_sort (J.image κ) fun k ↦ Real.exp (-(y - z)) ^ k,
          ← tsum_geometric_of_lt_one hx0 hx1]
        exact (summable_geometric_of_lt_one hx0 hx1).sum_le_tsum _ fun k _ ↦ pow_nonneg hx0 k)
    rw [entropy, sum_coe_sort (J.image κ) fun k ↦ Real.negMulLog (R k),
      sum_coe_sort (J.image κ) fun k ↦ R k * Real.log (Real.exp (-(y - z)) ^ k)] at h5
    refine h5.trans_eq ?_
    congr 1
    rw [mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [Real.log_pow, Real.log_exp]
    ring
  have h6 : ∑ k ∈ J.image κ, R k * (Real.log M + z * (k + 1)) = Real.log M + z + z * E := by
    have h7 : ∀ k : ℕ, R k * (Real.log M + z * (k + 1)) =
        R k * (Real.log M + z) + z * (R k * k) := fun k ↦ by ring
    rw [sum_congr rfl fun k _ ↦ h7 k, sum_add_distrib, ← sum_mul, hsumR, one_mul, ← mul_sum]
  rw [sum_add_distrib, h6] at h1
  have h8 := mul_le_mul_of_nonneg_left hE hy0.le
  linarith

theorem duration_flatMap {Q A α : Type*} (ch : ConstrainedChannel Q A) (e : α → List A)
    (l : List α) : ch.duration (l.flatMap e) = (l.map fun a ↦ ch.duration (e a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- **The entropy of the channel input per unit time is at most the capacity.** Let the letters of a
unifilar source with stationary law `π` be sent as the signals `e a`, such that the signal of every
sequence of letters of positive probability is allowed, and determines the sequence among those of
the same length and of positive probability. Then the entropy of the source per letter is at most
`C` times the mean duration of the signal of a letter. The signal of `N` letters has the entropy
`N G_N ≥ N H` and the mean duration `N d`, so that `N H ≤ y N d + K` for every `y > C`. -/
theorem entropy_le_mul_meanDuration_letter {ch : ConstrainedChannel Q A} {C : ℝ}
    (hC : ch.HasCapacity C) {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S]
    (src : UnifilarSource S α) {π : S → ℝ} (hπ : MarkovChain.IsStationary src.stateMatrix π)
    (e : α → List A)
    (hallowed : ∀ (N : ℕ) (w : Fin N → α), src.wordProb π w ≠ 0 →
      ch.IsAllowed ((List.ofFn w).flatMap e))
    (hinj : ∀ N : ℕ, Set.InjOn (fun w : Fin N → α ↦ (List.ofFn w).flatMap e)
      {w | src.wordProb π w ≠ 0}) :
    src.entropy π ≤ C * ∑ s, π s * ∑ a, src.prob s a * ch.duration (e a) := by
  classical
  set d := ∑ s, π s * ∑ a, src.prob s a * ch.duration (e a)
  have hπ' : (∀ s, 0 ≤ π s) ∧ ∑ s, π s = 1 := ⟨hπ.1, hπ.2.1⟩
  have key : ∀ y > C, src.entropy π ≤ y * d := by
    intro y hy
    obtain ⟨K, hK⟩ := exists_entropyMap_le hC hy
    have h1 : ∀ N : ℕ, N * src.entropy π ≤ N * (y * d) + K := by
      intro N
      have h2 := hK (fun w : Fin N → α ↦ src.wordProb π w) (fun w ↦ (List.ofFn w).flatMap e)
        (WordSum.isProb_wordProb src hπ' N) (hallowed N)
      rw [entropyMap.of_injOn (WordSum.isProb_wordProb src hπ' N).1 (hinj N),
        WordSum.entropy_wordProb _ hπ'] at h2
      simp only [duration_flatMap] at h2
      rw [WordSum.sum_wordProb_mul_sum _ hπ (fun a ↦ ch.duration (e a)) N] at h2
      have h4 : (N : ℝ) * src.entropy π ≤ N * src.blockEntropy π N := by
        rcases N.eq_zero_or_pos with rfl | hN
        · simp
        · exact mul_le_mul_of_nonneg_left (src.entropy_le_blockEntropy hπ hN) (Nat.cast_nonneg N)
      linarith
    by_contra! hlt
    obtain ⟨N, hN⟩ := exists_nat_gt (K / (src.entropy π - y * d))
    rw [div_lt_iff₀ (by linarith)] at hN
    linarith [h1 N]
  have hlim : Filter.Tendsto (fun y ↦ y * d) (nhdsWithin C (Set.Ioi C)) (nhds (C * d)) :=
    ((continuous_id.mul continuous_const).tendsto C).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin key)

end ConstrainedChannel

end InformationTheory
