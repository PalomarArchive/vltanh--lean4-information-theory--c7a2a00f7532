module

public import InformationTheory.Coding.EntropyMap
public import InformationTheory.Coding.WordSums
public import InformationTheory.Constrained.Basic

/-! # The entropy of a random signal

A random signal of a channel of capacity `C`, of mean duration `d`, has an entropy at most
`y d + K`, for every `y > C` and a constant `K` that depends on the channel and on `y` only
(`ConstrainedChannel.exists_entropyMap_le`). Among the laws on the signals of a given mean duration,
the entropy is largest for a law proportional to `e ^ {-y T(w)}`, `T(w)` the duration of `w`; the
sum of these weights over the signals is finite for `y > C`, and the bound is Gibbs' inequality for
this law.

Applied to long sequences of letters, it shows that the entropy per unit time of the input of the
channel does not exceed the capacity: if the letters `a` of a unifilar source are sent as signals
`e a` that can be recovered from their concatenation, the entropy of the source per letter is at
most `C` times the mean duration of the signal of a letter
(`ConstrainedChannel.entropy_le_mul_meanDuration_letter`).

## Main results

* `InformationTheory.entropy_le_add_log`: Gibbs' inequality for weights that do not sum to one.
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

private theorem sum_biUnion_le {ι β : Type*} [DecidableEq β] (s : Finset ι) (t : ι → Finset β)
    {g : β → ℝ} (hg : ∀ b, 0 ≤ g b) : ∑ b ∈ s.biUnion t, g b ≤ ∑ i ∈ s, ∑ b ∈ t i, g b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi]
    have h := sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := g)
    have h0 : 0 ≤ ∑ b ∈ t i ∩ s.biUnion t, g b := sum_nonneg fun b _ ↦ hg b
    linarith

namespace ConstrainedChannel

variable {Q A : Type*} [Fintype Q] [Fintype A] [DecidableEq Q]

/-- **The entropy of a random signal.** For a channel of capacity `C` and `y > C`, there is a
constant `K` such that every random signal `f a`, `a` having any law `p` on a finite type, has an
entropy at most `y` times its mean duration, plus `K`. -/
theorem exists_entropyMap_le [DecidableEq A] {ch : ConstrainedChannel Q A} {C : ℝ}
    (hC : ch.HasCapacity C) {y : ℝ} (hy : C < y) :
    ∃ K : ℝ, ∀ {α : Type*} [Fintype α] (p : α → ℝ) (f : α → List A),
      (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1 → (∀ a, p a ≠ 0 → ch.IsAllowed (f a)) →
        entropyMap p f ≤ y * ∑ a, p a * ch.duration (f a) + K := by
  classical
  have hx : Real.exp C < Real.exp y := Real.exp_lt_exp.2 hy
  obtain ⟨M, hM, hsum⟩ :=
    ch.exists_sum_rpow_neg_duration_le (Real.exp_pos y) (hC.perronRoot_lt_one hx)
  refine ⟨Real.log (∑ _q : Q, M), fun {α} _ p f hp hf ↦ ?_⟩
  set I := univ.image f
  let P : I → ℝ := fun c ↦ ∑ a with f a = c, p a
  let w : List A → ℝ := fun c ↦ if ch.IsAllowed c then Real.exp y ^ (-ch.duration c) else 0
  have hmaps : ∀ a ∈ (univ : Finset α), f a ∈ I := fun a ha ↦ mem_image_of_mem f ha
  have hP : (∀ c, 0 ≤ P c) ∧ ∑ c, P c = 1 := by
    refine ⟨fun c ↦ sum_nonneg fun a _ ↦ hp.1 a, ?_⟩
    rw [sum_coe_sort I fun c ↦ ∑ a with f a = c, p a, sum_fiberwise_of_maps_to hmaps, hp.2]
  have hPw : ∀ c : I, ¬ ch.IsAllowed (c : List A) → P c = 0 := fun c hc ↦
    sum_eq_zero fun a ha ↦ by
      by_contra h0
      exact hc ((mem_filter.1 ha).2 ▸ hf a h0)
  have hw0 : ∀ c, 0 ≤ w c := fun c ↦ by
    simp only [w]
    split_ifs
    exacts [Real.rpow_nonneg (Real.exp_pos y).le _, le_rfl]
  have hwsum : ∑ c : I, w c ≤ ∑ _q : Q, M := by
    rw [sum_coe_sort I w]
    simp only [w]
    rw [← sum_filter]
    calc _ ≤ ∑ c ∈ univ.biUnion fun q ↦ {c ∈ I | ch.IsAllowedFrom q c},
          Real.exp y ^ (-ch.duration c) := by
          refine sum_le_sum_of_subset_of_nonneg (fun c hc ↦ ?_)
            fun c _ _ ↦ Real.rpow_nonneg (Real.exp_pos y).le _
          obtain ⟨hcI, q, hq⟩ := mem_filter.1 hc
          exact mem_biUnion.2 ⟨q, mem_univ q, mem_filter.2 ⟨hcI, hq⟩⟩
      _ ≤ ∑ q : Q, ∑ c ∈ I with ch.IsAllowedFrom q c, Real.exp y ^ (-ch.duration c) :=
          sum_biUnion_le _ _ fun c ↦ Real.rpow_nonneg (Real.exp_pos y).le _
      _ ≤ _ := sum_le_sum fun q _ ↦ hsum q _ fun c hc ↦ (mem_filter.1 hc).2
  have h1 : entropyMap p f = entropy P := by
    rw [entropyMap, entropy]
    exact (sum_coe_sort I fun c ↦ Real.negMulLog (∑ a with f a = c, p a)).symm
  have h2 := entropy_le_add_log hP (q := fun c : I ↦ w c) (fun c ↦ hw0 c) (fun c hc ↦ hPw c ?_)
    hwsum
  · rw [h1]
    refine h2.trans_eq ?_
    congr 1
    have h3 : ∀ c : I, P c * Real.log (w c) =
        -(y * ∑ a with f a = c, p a * ch.duration (f a)) := fun c ↦ by
      by_cases hc : ch.IsAllowed (c : List A)
      · have h4 : ∑ a with f a = c, p a * ch.duration (f a) = P c * ch.duration c := by
          rw [sum_mul]
          exact sum_congr rfl fun a ha ↦ by rw [(mem_filter.1 ha).2]
        simp only [w, ite_eq_left hc]
        rw [h4, Real.log_rpow (Real.exp_pos y), Real.log_exp]
        ring
      · rw [hPw c hc, zero_mul, sum_eq_zero, mul_zero, neg_zero]
        intro a ha
        have : p a = 0 := by
          by_contra h0
          exact hc ((mem_filter.1 ha).2 ▸ hf a h0)
        rw [this, zero_mul]
    simp only [h3, sum_neg_distrib, neg_neg, ← mul_sum]
    rw [sum_coe_sort I fun c ↦ ∑ a with f a = c, p a * ch.duration (f a),
      sum_fiberwise_of_maps_to hmaps]
  · intro hc'
    simp only [w, ite_eq_left hc'] at hc
    exact (Real.rpow_pos_of_pos (Real.exp_pos y) _).ne' hc

theorem duration_flatMap {Q A α : Type*} (ch : ConstrainedChannel Q A) (e : α → List A)
    (l : List α) : ch.duration (l.flatMap e) = (l.map fun a ↦ ch.duration (e a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- **The entropy of the channel input per unit time is at most the capacity.** Let the letters of a
unifilar source with stationary law `π` be sent as the signals `e a`, such that the signal of every
sequence of letters of positive probability is allowed, and determines the sequence among those of
the same length. Then the entropy of the source per letter is at most `C` times the mean duration of
the signal of a letter. The signal of `N` letters has the entropy `N G_N ≥ N H` and the mean
duration `N d`, so that `N H ≤ y N d + K` for every `y > C`. -/
theorem entropy_le_mul_meanDuration_letter {ch : ConstrainedChannel Q A} {C : ℝ}
    (hC : ch.HasCapacity C) {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S]
    (src : UnifilarSource S α) {π : S → ℝ} (hπ : MarkovChain.IsStationary src.stateMatrix π)
    (e : α → List A)
    (hallowed : ∀ (N : ℕ) (w : Fin N → α), src.wordProb π w ≠ 0 →
      ch.IsAllowed ((List.ofFn w).flatMap e))
    (hinj : ∀ N : ℕ, Function.Injective fun w : Fin N → α ↦ (List.ofFn w).flatMap e) :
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
      rw [entropyMap.of_injective _ (hinj N), WordSum.entropy_wordProb _ hπ'] at h2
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
