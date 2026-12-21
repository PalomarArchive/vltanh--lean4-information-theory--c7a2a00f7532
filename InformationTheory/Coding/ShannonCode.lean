module

public import InformationTheory.Entropy.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.InformationTheory.Coding.PrefixFree

/-! # The Shannon code

Arrange `n` messages in order of decreasing probability, `p₀ ≥ p₁ ≥ ⋯ ≥ pₙ₋₁ > 0`, and let
`Pₛ = ∑_{i < s} pᵢ` be the cumulative probability up to, but not including, `pₛ`. The codeword of
the message `s` is the expansion of `Pₛ` as a binary number, carried out to `mₛ` places, where `mₛ`
is the integer with `log₂ (1/pₛ) ≤ mₛ < 1 + log₂ (1/pₛ)`. Since `2^{-mₛ} ≤ pₛ`, the codeword of `s`
differs from the first `mₛ` binary digits of every `Pₜ` with `t > s`, and the code is prefix-free;
its mean length lies between the entropy in bits and the entropy plus one (Shannon 1948).

## Main definitions

* `InformationTheory.cumProb p s`: `Pₛ`.
* `InformationTheory.shannonLength p s`: `mₛ`.
* `InformationTheory.shannonCodeword p s`: the first `mₛ` binary digits of `Pₛ`.

## Main results

* `InformationTheory.shannonLength_spec`, `InformationTheory.two_pow_le_and_lt`
* `InformationTheory.not_isPrefix_shannonCodeword`, `InformationTheory.isPrefixFree_shannonCodeword`
* `InformationTheory.sum_shannonLength_mul_le`: the mean length.
* `InformationTheory.entropy_le_sum_shannonLength_mul`: the mean length and the entropy.
-/

@[expose] public section

open Finset

namespace InformationTheory

variable {n : ℕ}

/-- The cumulative probability `Pₛ = ∑_{i < s} pᵢ`, up to but not including `pₛ`. -/
def cumProb (p : Fin n → ℝ) (s : Fin n) : ℝ :=
  ∑ i with i < s, p i

/-- `mₛ = ⌈log₂ (1/pₛ)⌉`, the integer with `log₂ (1/pₛ) ≤ mₛ < 1 + log₂ (1/pₛ)` when
`0 < pₛ ≤ 1`. -/
noncomputable def shannonLength (p : Fin n → ℝ) (s : Fin n) : ℕ :=
  ⌈Real.logb 2 (1 / p s)⌉₊

/-- The codeword of the message `s`: the first `mₛ` binary digits of `Pₛ`, the `k`-th of them
(from `0`) being the digit of weight `2^{-(k+1)}` in the binary expansion of `Pₛ`, that is the bit
of weight `2^{mₛ - 1 - k}` of `⌊Pₛ 2^{mₛ}⌋`. -/
noncomputable def shannonCodeword (p : Fin n → ℝ) (s : Fin n) : List Bool :=
  List.ofFn fun k : Fin (shannonLength p s) ↦
    Nat.testBit ⌊cumProb p s * 2 ^ shannonLength p s⌋₊ (shannonLength p s - 1 - k)

/-- `log₂ (1/pₛ) ≤ mₛ < 1 + log₂ (1/pₛ)`. -/
theorem shannonLength_spec {p : Fin n → ℝ} {s : Fin n} (hp₀ : 0 < p s) (hp₁ : p s ≤ 1) :
    Real.logb 2 (1 / p s) ≤ shannonLength p s ∧
      (shannonLength p s : ℝ) < 1 + Real.logb 2 (1 / p s) := by
  have h : 0 ≤ Real.logb 2 (1 / p s) := Real.logb_nonneg one_lt_two ((one_le_div hp₀).2 hp₁)
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one h).trans_eq (add_comm _ _)⟩

/-- `1 / 2^{mₛ} ≤ pₛ < 1 / 2^{mₛ - 1}`. -/
theorem two_pow_le_and_lt {p : Fin n → ℝ} {s : Fin n} (hp₀ : 0 < p s) (hp₁ : p s ≤ 1) :
    1 / (2 : ℝ) ^ shannonLength p s ≤ p s ∧
      p s < 1 / (2 : ℝ) ^ ((shannonLength p s : ℤ) - 1) := by
  obtain ⟨h1, h2⟩ := shannonLength_spec hp₀ hp₁
  have h0 : 0 < 1 / p s := one_div_pos.2 hp₀
  have hb : Real.logb 2 (p s) = -Real.logb 2 (1 / p s) := by rw [one_div, Real.logb_inv, neg_neg]
  constructor
  · rw [one_div, inv_le_comm₀ (by positivity) hp₀, ← one_div]
    rw [Real.logb_le_iff_le_rpow one_lt_two h0, Real.rpow_natCast] at h1
    exact h1
  · rw [one_div, ← zpow_neg, ← Real.rpow_intCast, ← Real.logb_lt_iff_lt_rpow one_lt_two hp₀, hb]
    push_cast
    linarith

/-- The messages of high probability have short codewords. -/
private theorem shannonLength_le_of_antitone {p : Fin n → ℝ} (hp : ∀ s, 0 < p s)
    (hanti : Antitone p) {s t : Fin n} (hst : s ≤ t) : shannonLength p s ≤ shannonLength p t :=
  Nat.ceil_le_ceil (Real.logb_le_logb_of_le one_lt_two (one_div_pos.2 (hp s))
    (one_div_le_one_div_of_le (hp t) (hanti hst)))

private theorem cumProb_add_le {p : Fin n → ℝ} (hp : ∀ s, 0 < p s) (s : Fin n)
    (T : Finset (Fin n)) (hT : ∀ i, i < s → i ∈ T) (hs : s ∈ T) :
    cumProb p s + p s ≤ ∑ i ∈ T, p i := by
  rw [cumProb, add_comm, ← sum_insert (by simp)]
  refine sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) fun i _ _ ↦ (hp i).le
  rcases mem_insert.1 hi with rfl | hi
  · exact hs
  · exact hT i (by simpa using hi)

/-- For messages in order of decreasing positive probability, of total probability one, the
codeword of `s` differs from that of every later message `t` in one or more of its `mₛ` places:
it is not a prefix of it. -/
theorem not_isPrefix_shannonCodeword {p : Fin n → ℝ} (hp : ∀ s, 0 < p s) (hsum : ∑ s, p s = 1)
    (hanti : Antitone p) {s t : Fin n} (hst : s < t) :
    ¬ shannonCodeword p s <+: shannonCodeword p t := by
  intro h
  set m := shannonLength p s
  set M := shannonLength p t
  have hmM : m ≤ M := shannonLength_le_of_antitone hp hanti hst.le
  have hple : ∀ i, p i ≤ 1 := fun i ↦ hsum ▸ single_le_sum (fun j _ ↦ (hp j).le) (mem_univ i)
  have hPlt : ∀ i, cumProb p i < 1 := fun i ↦ by
    have := cumProb_add_le hp i (univ.filter fun j ↦ j < i ∨ j = i) 
      (fun j hj ↦ by simp [hj]) (by simp)
    have h' : ∑ j with (j < i ∨ j = i), p j ≤ ∑ j, p j :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ ↦ (hp j).le
    linarith [hp i]
  have hP0 : ∀ i, 0 ≤ cumProb p i := fun i ↦ sum_nonneg fun j _ ↦ (hp j).le
  have hstep : cumProb p s + p s ≤ cumProb p t :=
    cumProb_add_le hp s _ (fun j hj ↦ by simpa using hj.trans hst) (by simpa using hst)
  -- the first `m` digits of `P_t` form the integer `⌊P_t 2 ^ m⌋`
  have hfl : ⌊cumProb p t * 2 ^ M⌋₊ / 2 ^ (M - m) = ⌊cumProb p t * 2 ^ m⌋₊ := by
    have := Nat.floor_div_natCast (cumProb p t * 2 ^ M) (2 ^ (M - m))
    rw [← this]
    congr 1
    push_cast
    rw [div_eq_iff (by positivity), mul_assoc, ← pow_add, Nat.add_sub_cancel' hmM]
  have hlt : ∀ i, ⌊cumProb p i * 2 ^ m⌋₊ < 2 ^ m := fun i ↦ by
    rw [Nat.floor_lt (by have := hP0 i; positivity)]
    push_cast
    exact mul_lt_of_lt_one_left (by positivity) (hPlt i)
  have hbits : ⌊cumProb p s * 2 ^ m⌋₊ = ⌊cumProb p t * 2 ^ m⌋₊ := by
    refine Nat.eq_of_testBit_eq fun j ↦ ?_
    by_cases hj : j < m
    · have hk : m - 1 - j < m := by lia
      have hk1 : m - 1 - j < (shannonCodeword p s).length := by simpa [shannonCodeword] using hk
      have hg := h.getElem hk1
      simp only [shannonCodeword, List.getElem_ofFn] at hg
      rw [← hfl, Nat.testBit_div_two_pow]
      convert hg using 2 <;> lia
    · rw [Nat.testBit_lt_two_pow ((hlt s).trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 hj))),
        Nat.testBit_lt_two_pow ((hlt t).trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 hj)))]
  have h2 := (two_pow_le_and_lt (hp s) (hple s)).1
  have hge : cumProb p s * 2 ^ m + 1 ≤ cumProb p t * 2 ^ m := by
    have h3 : 1 ≤ p s * 2 ^ m := by rwa [div_le_iff₀ (by positivity)] at h2
    nlinarith [pow_pos (two_pos (α := ℝ)) m]
  have h4 := Nat.floor_le_floor hge
  rw [Nat.floor_add_one (by have := hP0 s; positivity)] at h4
  lia

/-- The Shannon code is injective and prefix-free, so the message can be recovered from its code,
and a sequence of messages from the concatenation of their codes. -/
theorem isPrefixFree_shannonCodeword {p : Fin n → ℝ} (hp : ∀ s, 0 < p s) (hsum : ∑ s, p s = 1)
    (hanti : Antitone p) :
    Function.Injective (shannonCodeword p) ∧ IsPrefixFree (Set.range (shannonCodeword p)) := by
  have key : ∀ s t, shannonCodeword p s <+: shannonCodeword p t → s = t := by
    intro s t h
    rcases lt_trichotomy s t with hst | hst | hst
    · exact absurd h (not_isPrefix_shannonCodeword hp hsum hanti hst)
    · exact hst
    · have heq := h.eq_of_length_le (by
        simpa [shannonCodeword] using shannonLength_le_of_antitone hp hanti hst.le)
      exact absurd (heq ▸ List.prefix_rfl) (not_isPrefix_shannonCodeword hp hsum hanti hst)
  refine ⟨fun s t h ↦ key s t (h ▸ List.prefix_rfl), ?_⟩
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ h
  rw [key s t h]

/-- **The mean length of the Shannon code.** `∑ pₛ log₂ (1/pₛ) ≤ ∑ mₛ pₛ < 1 + ∑ pₛ log₂ (1/pₛ)`. -/
theorem sum_shannonLength_mul_le {p : Fin n → ℝ} (hp : ∀ s, 0 < p s) (hsum : ∑ s, p s = 1) :
    ∑ s, p s * Real.logb 2 (1 / p s) ≤ ∑ s, (shannonLength p s : ℝ) * p s ∧
      ∑ s, (shannonLength p s : ℝ) * p s < 1 + ∑ s, p s * Real.logb 2 (1 / p s) := by
  have hple : ∀ i, p i ≤ 1 := fun i ↦ hsum ▸ single_le_sum (fun j _ ↦ (hp j).le) (mem_univ i)
  have hne : (univ : Finset (Fin n)).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    simp [h] at hsum
  constructor
  · refine sum_le_sum fun s _ ↦ ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (shannonLength_spec (hp s) (hple s)).1 (hp s).le
  · calc ∑ s, (shannonLength p s : ℝ) * p s < ∑ s, (1 + Real.logb 2 (1 / p s)) * p s :=
          sum_lt_sum_of_nonempty hne fun s _ ↦
            mul_lt_mul_of_pos_right (shannonLength_spec (hp s) (hple s)).2 (hp s)
      _ = 1 + ∑ s, p s * Real.logb 2 (1 / p s) := by
          simp only [add_mul, one_mul, sum_add_distrib, hsum, mul_comm (p _)]

/-- **The mean length of the Shannon code and the entropy.** Let `e` arrange the values of positive
probability of a chance variable with the law `p`. The mean length of the Shannon code is at least
the entropy in bits, and less than the entropy in bits plus one. -/
theorem entropy_le_sum_shannonLength_mul {β : Type*} [Fintype β] {p : β → ℝ}
    (hp : (∀ b, 0 ≤ p b) ∧ ∑ b, p b = 1) (e : Fin n ≃ {b // 0 < p b}) :
    entropy p / Real.log 2 ≤ ∑ s, (shannonLength (fun s ↦ p (e s).1) s : ℝ) * p (e s).1 ∧
      ∑ s, (shannonLength (fun s ↦ p (e s).1) s : ℝ) * p (e s).1 <
        entropy p / Real.log 2 + 1 := by
  classical
  -- a sum over the values of positive probability is a sum over all the values
  have hsum : ∀ f : ℝ → ℝ, f 0 = 0 → ∑ s, f (p (e s).1) = ∑ b, f (p b) := fun f hf ↦ by
    rw [e.sum_comp fun b ↦ f (p b.1), ← sum_filter_of_ne (p := fun b ↦ 0 < p b)]
    · exact (sum_subtype _ (by simp) fun b ↦ f (p b)).symm
    · exact fun b _ hb ↦ (hp.1 b).lt_of_ne fun h ↦ hb (by rw [← h, hf])
  have h := sum_shannonLength_mul_le (p := fun s ↦ p (e s).1) (fun s ↦ (e s).2)
    ((hsum id rfl).trans hp.2)
  have h1 : ∑ s, p (e s).1 * Real.logb 2 (1 / p (e s).1) = entropy p / Real.log 2 := by
    rw [entropy, ← hsum Real.negMulLog Real.negMulLog_zero, sum_div]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [Real.logb, one_div, Real.log_inv, Real.negMulLog]
    ring
  rw [h1, add_comm] at h
  exact h

end InformationTheory
