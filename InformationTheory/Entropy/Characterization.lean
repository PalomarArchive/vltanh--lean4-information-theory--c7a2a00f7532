module

public import InformationTheory.Entropy.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Shannon's characterization of the entropy

A measure of choice is a family `H n : (Fin n → ℝ) → ℝ` of functions of the probability vectors of
each length. Shannon (1948) asks of it three properties:

1. `H n` is continuous on the probability vectors;
2. `A(n) = H(1/n, …, 1/n)` is an increasing function of `n`;
3. if a choice is broken down into two successive choices, the original `H` is the weighted sum of
   the individual values of `H` (`InformationTheory.SatisfiesGrouping`);

and proves that the only such `H` are `H = -K ∑ pᵢ log pᵢ` with a constant `K > 0`.

The grouping property is stated for a first choice among `n` possibilities with probabilities
`pᵢ`, followed, when the `i`-th occurs, by a choice among `mᵢ` possibilities with probabilities
`qᵢⱼ`; the `∑ mᵢ` outcomes are listed group by group (`finSigmaFinEquiv`). The property says
nothing about other orderings of the outcomes: invariance under relabelling is not assumed.

## Main definitions

* `InformationTheory.SatisfiesGrouping H`

## Main results

* `InformationTheory.eq_neg_mul_sum_log_of_satisfiesGrouping`: the characterization.
* `InformationTheory.satisfiesGrouping_neg_mul_sum_log`: the converse, that `-K ∑ pᵢ log pᵢ` has
  the three properties.
-/

@[expose] public section

open Real Finset Filter Topology

namespace InformationTheory

/-- The grouping property of a measure of choice `H`: a choice among `n` possibilities with
probabilities `pᵢ`, followed, when the `i`-th occurs, by a choice among `mᵢ` possibilities with
probabilities `qᵢⱼ`, is a choice among `∑ mᵢ` possibilities with probabilities `pᵢ qᵢⱼ`, listed
group by group, and its `H` is `H(p) + ∑ᵢ pᵢ H(qᵢ)`. -/
def SatisfiesGrouping (H : (n : ℕ) → (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℕ) (p : Fin n → ℝ) (q : (i : Fin n) → Fin (m i) → ℝ),
    (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → (∀ i j, 0 ≤ q i j) → (∀ i, ∑ j, q i j = 1) →
      H (∑ i, m i) (fun k ↦ p (finSigmaFinEquiv.symm k).1 *
          q (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2) =
        H n p + ∑ i, p i * H (m i) (q i)

/-- A choice among `s t` equally likely possibilities, broken down into a choice among `s` followed
by one among `t`: `A(s t) = A(s) + A(t)`. -/
private theorem uniform_mul {H : (n : ℕ) → (Fin n → ℝ) → ℝ} (hgroup : SatisfiesGrouping H)
    {s t : ℕ} (hs : 0 < s) (ht : 0 < t) :
    H (s * t) (fun _ ↦ 1 / ((s * t : ℕ) : ℝ)) =
      H s (fun _ ↦ 1 / (s : ℝ)) + H t (fun _ ↦ 1 / (t : ℝ)) := by
  have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have h := hgroup s (fun _ ↦ t) (fun _ ↦ 1 / (s : ℝ)) (fun _ _ ↦ 1 / (t : ℝ))
    (fun _ ↦ by positivity) (by simp [hs0]) (fun _ _ ↦ by positivity) (fun _ ↦ by simp [ht0])
  have hcast : ∀ {a b : ℕ} (_ : a = b) (c : ℝ), H a (fun _ ↦ c) = H b (fun _ ↦ c) := by
    rintro a _ rfl c
    rfl
  rw [hcast (show ∑ _i : Fin s, t = s * t by simp)] at h
  rw [show (1 / ((s * t : ℕ) : ℝ)) = 1 / (s : ℝ) * (1 / (t : ℝ)) by push_cast; field_simp, h,
    ← sum_mul]
  simp [hs0]

/-- If `A` is monotone and `A(s ^ m) = m A(s)` for every `s ≥ 1`, then `A(t) / A(s) = log t / log s`
for every `s ≥ 2` with `A(s) > 0`: with `s ^ m ≤ t ^ n < s ^ (m + 1)`, both ratios lie between
`m / n` and `(m + 1) / n`, for every `n`. -/
private theorem uniform_div_eq {A : ℕ → ℝ} (hmono : ∀ a b, 1 ≤ a → a ≤ b → A a ≤ A b)
    (hpow : ∀ {s : ℕ}, 0 < s → ∀ m : ℕ, A (s ^ m) = m * A s) {s : ℕ} (hs : 2 ≤ s) (hAs : 0 < A s)
    {t : ℕ} (ht : 0 < t) : A t / A s = log t / log s := by
  have hs0 : 0 < s := by omega
  have hs0' : (0 : ℝ) < s := by exact_mod_cast hs0
  have hls : 0 < log s := log_pos (by exact_mod_cast hs)
  have key : ∀ n : ℕ, 0 < n → |A t / A s - log t / log s| ≤ 1 / n := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    set m := Nat.log s (t ^ n)
    have h1 : s ^ m ≤ t ^ n := Nat.pow_log_le_self s (pow_pos ht n).ne'
    have h3 : t ^ n < s ^ (m + 1) := Nat.lt_pow_succ_log_self hs _
    have a1 : (m : ℝ) * A s ≤ n * A t := by
      rw [← hpow hs0, ← hpow ht]
      exact hmono _ _ (Nat.one_le_pow _ _ hs0) h1
    have a2 : (n : ℝ) * A t ≤ (m + 1) * A s := by
      rw [← hpow ht]
      refine (hmono _ _ (pow_pos ht n) h3.le).trans_eq ?_
      rw [hpow hs0]
      push_cast
      rfl
    have b1 : (m : ℝ) * log s ≤ n * log t := by
      rw [← log_pow, ← log_pow]
      exact log_le_log (by positivity) (by exact_mod_cast h1)
    have b2 : (n : ℝ) * log t ≤ (m + 1) * log s := by
      have : log ((t : ℝ) ^ n) ≤ log ((s : ℝ) ^ (m + 1)) :=
        log_le_log (by positivity) (by exact_mod_cast h3.le)
      rw [log_pow, log_pow] at this
      push_cast at this
      exact this
    have c1 : (m : ℝ) / n ≤ A t / A s := by rw [div_le_div_iff₀ hn' hAs]; linarith
    have c2 : A t / A s ≤ (m + 1) / n := by rw [div_le_div_iff₀ hAs hn']; linarith
    have d1 : (m : ℝ) / n ≤ log t / log s := by rw [div_le_div_iff₀ hn' hls]; linarith
    have d2 : log t / log s ≤ (m + 1) / n := by rw [div_le_div_iff₀ hls hn']; linarith
    rw [add_div] at c2 d2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h0 : |A t / A s - log t / log s| ≤ 0 :=
    ge_of_tendsto (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      ((eventually_gt_atTop 0).mono key)
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)

private theorem continuous_neg_mul_sum_mul_log (K : ℝ) (n : ℕ) :
    Continuous fun p : Fin n → ℝ ↦ -K * ∑ i, p i * log (p i) :=
  continuous_const.mul (continuous_finsetSum _ fun i _ ↦
    continuous_mul_log.comp (continuous_apply i))

/-- **Shannon's characterization of the entropy.** If `H` is continuous on the probability vectors,
`A(n) = H(1/n, …, 1/n)` is strictly increasing in `n ≥ 1`, and `H` has the grouping property, then
`H = -K ∑ pᵢ log pᵢ` on the probability vectors of every length, for a constant `K > 0`
(Shannon 1948).

The proof is Shannon's. A choice among `s ^ m` equally likely possibilities is a series of `m`
choices among `s`, so `A(s ^ m) = m A(s)`; comparing `s ^ m ≤ t ^ n < s ^ (m + 1)` with the
monotonicity of `A` gives `A(t) / A(s) = log t / log s` for all `s ≥ 2`, hence `A(t) = K log t`. For
commensurable probabilities `pᵢ = nᵢ / ∑ nⱼ`, a choice among `∑ nⱼ` equally likely possibilities is
a choice with the probabilities `pᵢ` followed by a choice among `nᵢ`, so
`K log ∑ nⱼ = H(p) + K ∑ pᵢ log nᵢ`. Every probability vector, also one with zero entries, is a
limit of vectors `nᵢ / ∑ nⱼ` with all `nᵢ > 0`. -/
theorem eq_neg_mul_sum_log_of_satisfiesGrouping (H : (n : ℕ) → (Fin n → ℝ) → ℝ)
    (hcont : ∀ n, ContinuousOn (H n) {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1})
    (hmono : StrictMono fun n : ℕ ↦ H (n + 1) fun _ ↦ 1 / ((n : ℝ) + 1))
    (hgroup : SatisfiesGrouping H) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (p : Fin n → ℝ), (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
      H n p = -K * ∑ i, p i * log (p i) := by
  set A : ℕ → ℝ := fun n ↦ H n fun _ ↦ 1 / (n : ℝ) with hA
  have hAmono : ∀ {a b : ℕ}, 1 ≤ a → a < b → A a < A b := by
    intro a b ha hab
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' ha
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' (ha.trans hab.le)
    simpa [hA] using hmono (show a < b by lia)
  have hA1 : A 1 = 0 := by
    have := uniform_mul hgroup one_pos one_pos
    simp only [mul_one] at this
    change A 1 = A 1 + A 1 at this
    linarith
  have hApos : ∀ {a : ℕ}, 2 ≤ a → 0 < A a := fun ha ↦ hA1 ▸ hAmono le_rfl ha
  have hApow : ∀ {s : ℕ}, 0 < s → ∀ m : ℕ, A (s ^ m) = m * A s := by
    intro s hs m
    induction m with
    | zero => simpa using hA1
    | succ m ih =>
      have := uniform_mul hgroup (pow_pos hs m) hs
      rw [pow_succ]
      push_cast
      linarith
  have hAlog : ∀ {t : ℕ}, 0 < t → A t = A 2 / log 2 * log t := by
    intro t ht
    have h := uniform_div_eq (A := A) (fun a b ha hab ↦ hab.eq_or_lt.elim (fun h ↦ h ▸ le_rfl)
      fun h ↦ (hAmono ha h).le) hApow le_rfl (hApos le_rfl) ht
    push_cast at h
    have h2 : A 2 ≠ 0 := (hApos le_rfl).ne'
    rw [div_eq_iff h2] at h
    rw [h]
    ring
  have hK : 0 < A 2 / log 2 := div_pos (hApos le_rfl) (log_pos one_lt_two)
  refine ⟨A 2 / log 2, hK, fun n p hp hp1 ↦ ?_⟩
  set K := A 2 / log 2
  -- commensurable probabilities
  have hcomm : ∀ k : Fin n → ℕ, (∀ i, 0 < k i) → 0 < ∑ i, k i →
      H n (fun i ↦ (k i : ℝ) / (∑ j, k j : ℕ)) =
        -K * ∑ i, (k i : ℝ) / (∑ j, k j : ℕ) * log ((k i : ℝ) / (∑ j, k j : ℕ)) := by
    intro k hk hN
    set N := ∑ j, k j
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    have hk0 : ∀ i, (k i : ℝ) ≠ 0 := fun i ↦ by exact_mod_cast (hk i).ne'
    have hsum : ∑ i, (k i : ℝ) / N = 1 := by
      rw [← sum_div, ← Nat.cast_sum, div_self hN0]
    have h := hgroup n k (fun i ↦ (k i : ℝ) / N) (fun i _ ↦ 1 / (k i : ℝ))
      (fun i ↦ by positivity) hsum (fun i _ ↦ by positivity) (fun i ↦ by simp [hk0 i])
    have hl : (fun j : Fin (∑ i, k i) ↦ (k (finSigmaFinEquiv.symm j).1 : ℝ) / N *
        (1 / (k (finSigmaFinEquiv.symm j).1 : ℝ))) = fun _ ↦ 1 / (N : ℝ) := by
      funext j
      have := hk0 (finSigmaFinEquiv.symm j).1
      field_simp
    rw [hl] at h
    have h1 : K * log N = H n (fun i ↦ (k i : ℝ) / N) + ∑ i, (k i : ℝ) / N * (K * log (k i)) := by
      rw [← hAlog hN]
      refine h.trans (congrArg _ (sum_congr rfl fun i _ ↦ ?_))
      rw [← hAlog (hk i)]
    have h2 : ∑ i, (k i : ℝ) / N * log ((k i : ℝ) / N) =
        (∑ i, (k i : ℝ) / N * log (k i)) - log N := by
      simp only [log_div (hk0 _) hN0, mul_sub, sum_sub_distrib, ← sum_mul, hsum, one_mul]
    have h3 : ∑ i, (k i : ℝ) / N * (K * log (k i)) = K * ∑ i, (k i : ℝ) / N * log (k i) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ ↦ by ring
    rw [h2]
    rw [h3] at h1
    linarith
  -- incommensurable probabilities, by continuity
  have hn : Nonempty (Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hp1
  let k : ℕ → Fin n → ℕ := fun M i ↦ ⌊p i * M⌋₊ + 1
  have hkpos : ∀ M, 0 < ∑ i, k M i := fun M ↦
    sum_pos (fun i _ ↦ Nat.succ_pos _) univ_nonempty
  have hkM : ∀ i, Tendsto (fun M : ℕ ↦ (k M i : ℝ) / M) atTop (𝓝 (p i)) := fun i ↦ by
    have h1 := (tendsto_nat_floor_mul_div_atTop (hp i)).comp tendsto_natCast_atTop_atTop
    have h2 := h1.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [add_zero] at h2
    refine h2.congr fun M ↦ ?_
    simp [k, add_div]
  have hNM : Tendsto (fun M : ℕ ↦ ((∑ i, k M i : ℕ) : ℝ) / M) atTop (𝓝 1) := by
    rw [← hp1]
    refine (tendsto_finsetSum univ fun i _ ↦ hkM i).congr fun M ↦ ?_
    rw [← sum_div, Nat.cast_sum]
  have hlim : Tendsto (fun M : ℕ ↦ fun i ↦ (k M i : ℝ) / (∑ j, k M j : ℕ)) atTop (𝓝 p) := by
    refine tendsto_pi_nhds.2 fun i ↦ ?_
    have h := (hkM i).div hNM one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with M hM
    have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    exact div_div_div_cancel_right₀ this _ _
  have hmem : ∀ M, (fun i ↦ (k M i : ℝ) / (∑ j, k M j : ℕ)) ∈
      {p : Fin n → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1} := fun M ↦
    ⟨fun i ↦ by positivity, by
      beta_reduce
      rw [← sum_div, ← Nat.cast_sum, div_self (by exact_mod_cast (hkpos M).ne')]⟩
  have hL := (hcont n p ⟨hp, hp1⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hmem⟩)
  have hR := ((continuous_neg_mul_sum_mul_log K n).tendsto p).comp hlim
  exact tendsto_nhds_unique hL (hR.congr fun M ↦
    (hcomm (k M) (fun i ↦ Nat.succ_pos _) (hkpos M)).symm)

/-- For every `K > 0`, `H = -K ∑ pᵢ log pᵢ` is continuous, increasing on the uniform laws, and has
the grouping property. -/
theorem satisfiesGrouping_neg_mul_sum_log {K : ℝ} (hK : 0 < K) :
    (∀ n, ContinuousOn (fun p : Fin n → ℝ ↦ -K * ∑ i, p i * log (p i))
        {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}) ∧
      StrictMono (fun n : ℕ ↦
        -K * ∑ _i : Fin (n + 1), 1 / ((n : ℝ) + 1) * log (1 / ((n : ℝ) + 1))) ∧
      SatisfiesGrouping fun _ p ↦ -K * ∑ i, p i * log (p i) := by
  refine ⟨fun n ↦ (continuous_neg_mul_sum_mul_log K n).continuousOn, fun a b hab ↦ ?_, ?_⟩
  · have h : ∀ n : ℕ, -K * ∑ _i : Fin (n + 1), 1 / ((n : ℝ) + 1) * log (1 / ((n : ℝ) + 1)) =
        K * log ((n : ℝ) + 1) := fun n ↦ by
      have : (n : ℝ) + 1 ≠ 0 := by positivity
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, one_div, log_inv]
      push_cast
      field_simp
    simp only [h]
    have hab' : (a : ℝ) < b := by exact_mod_cast hab
    exact mul_lt_mul_of_pos_left (log_lt_log (by positivity) (by linarith)) hK
  · intro n m p q _ _ _ hq
    have h1 : ∑ k : Fin (∑ i, m i), p (finSigmaFinEquiv.symm k).1 *
          q (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2 *
        log (p (finSigmaFinEquiv.symm k).1 *
          q (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2) =
        ∑ i, ∑ j, p i * q i j * log (p i * q i j) := by
      rw [← Fintype.sum_sigma']
      exact finSigmaFinEquiv.symm.sum_comp fun s : (i : Fin n) × Fin (m i) ↦
        p s.1 * q s.1 s.2 * log (p s.1 * q s.1 s.2)
    have h2 : ∀ i, ∑ j, p i * q i j * log (p i * q i j) =
        p i * log (p i) + p i * ∑ j, q i j * log (q i j) := fun i ↦ by
      have h3 : ∀ j, p i * q i j * log (p i * q i j) =
          q i j * (p i * log (p i)) + p i * (q i j * log (q i j)) := fun j ↦ by
        have := negMulLog_mul (p i) (q i j)
        simp only [negMulLog] at this
        linarith
      simp only [h3, sum_add_distrib, ← sum_mul, ← mul_sum, hq i, one_mul]
    simp only [h1, h2, sum_add_distrib, mul_add]
    congr 1
    rw [mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring

end InformationTheory
