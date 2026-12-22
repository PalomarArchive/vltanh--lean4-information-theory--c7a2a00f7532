module

public import InformationTheory.Channels.MemorylessRandomCode
public import Mathlib.Algebra.Order.Ring.Pow

/-! # Random codebooks decoded by the fans of the reasonable causes

A codebook associates with each entry `j : ι` an input `c j : U` of a channel; the entry `j` stands
for the message `τ j : W`. An entry is a message when there is one codebook; it is a pair (codebook,
message) when the transmitter has several codebooks and the receiver does not know which one is in
use. Only the entries of a set `A`, those of the high probability messages, are ever decoded.

With each output `y : V` goes a set `F y` of inputs, the fan of its reasonable causes. The receiver
looks for an entry of `A` whose input lies in the fan of `y` and decodes its message
(`fanDecoder`). It is right when the input sent is in the fan and the input of no entry of another
message is.

The inputs of the entries are chosen at random, independently, the input of `j` with the law `p j`.
The probability that none of the entries of a set `J` has its input in the fan of `y` is then the
product `∏ (1 - p j (F y))` over `J` (`sum_prod_law_mul_avoid`). This is the quantity
`[1 - 2^{T (R - H(x))}] ^ 2^{T H_y(x)}` of Shannon (1948), who takes the product over the points of
the fan, as if they were messages independently of each other; for messages placed independently the
product over the messages is exact. When every fan has a probability at most `β`, Bernoulli's
inequality bounds it below by `1 - |J| β`, as it does Shannon's expression. The average of the
probability of error over all the codebooks is therefore at most the probability that an input is
not among the reasonable causes of its output, plus `|A| β` (`sum_codebook_mul_fanError_le`), and
some codebook is as good as the average, for finitely many channels and laws of the messages at
once (`exists_codebook_fanError_le`).

Shannon associates the messages with the inputs of a high probability group, all counted alike. The
probability `ζ` that an input is not among the causes of its output is small on average over the
inputs, and not for each of them. By Markov's inequality the inputs for which it exceeds `√ζ` have a
total probability at most `√ζ` (`sub_sqrt_le_sum_group`). The group leaves them out, and keeps a
probability of at least `1/2`. If its members have probabilities at most `a`, it has at least
`1 / (2 a)` of them, so that a fan of `M` causes has a probability at most `2 a M` among its equally
likely members (`exists_codebook_groupError_le`).

## Main definitions

* `InformationTheory.fanDecoder F A τ w₀ c`
* `InformationTheory.uniformLaw G`: the members of `G` are equally likely.

## Main results

* `InformationTheory.sum_prod_law_mul_avoid`, `InformationTheory.one_sub_le_prod_one_sub`: Shannon's
  product and its bound.
* `InformationTheory.sum_codebook_mul_fanError_le`
* `InformationTheory.exists_codebook_fanError_le`
* `InformationTheory.sub_sqrt_le_sum_group`, `InformationTheory.exists_codebook_groupError_le`: the
  codebooks with inputs in a group of high probability.
* `InformationTheory.sum_prod_uniformLaw_mul`: the average over these codebooks.
* `InformationTheory.codeError_le_of_decoder`
-/

@[expose] public section

open Finset

namespace InformationTheory

variable {ι W U V : Type*}

open Classical in
/-- The receiver of the fans: from the output `y` it decodes the message `τ j` of an entry `j` of
`A` whose input `c j` is in the fan `F y` of the reasonable causes of `y`, and the message `w₀` if
there is none. -/
noncomputable def fanDecoder (F : V → Finset U) (A : Finset ι) (τ : ι → W) (w₀ : W) (c : ι → U)
    (y : V) : W :=
  if h : ∃ j ∈ A, c j ∈ F y then τ h.choose else w₀

/-- The receiver of the fans is right when the input sent is in the fan of the output and no input
of another message is. -/
theorem fanDecoder_eq {F : V → Finset U} {A : Finset ι} {τ : ι → W} {w₀ : W} {c : ι → U} {y : V}
    {j₀ : ι} (hj₀ : j₀ ∈ A) (hF : c j₀ ∈ F y) (h : ∀ j ∈ A, τ j ≠ τ j₀ → c j ∉ F y) :
    fanDecoder F A τ w₀ c y = τ j₀ := by
  have hex : ∃ j ∈ A, c j ∈ F y := ⟨j₀, hj₀, hF⟩
  rw [fanDecoder, dite_eq_left hex]
  by_contra hne
  exact h _ hex.choose_spec.1 hne hex.choose_spec.2

section Average

variable [Fintype ι] [DecidableEq ι] [Fintype U] [Fintype V]

open Classical in
/-- **The probability that no input of a set `J` of entries lies in a set `G`**, the inputs being
chosen independently with the laws `p j`: the product of the probabilities `1 - p j (G)`, also when
it is weighted by a function of the input of an entry outside `J`. -/
theorem sum_prod_law_mul_avoid {p : ι → U → ℝ} (hp : ∀ j, ∑ u, p j u = 1) {j₀ : ι} {J : Finset ι}
    (hj₀ : j₀ ∉ J) (f : U → ℝ) (G : Finset U) :
    ∑ c : ι → U, (∏ j, p j (c j)) * (f (c j₀) * if ∀ j ∈ J, c j ∉ G then 1 else 0) =
      (∑ u, p j₀ u * f u) * ∏ j ∈ J, (1 - ∑ u ∈ G, p j u) := by
  have h := sum_prod_apply (fun j u ↦ p j u *
    ((if j = j₀ then f u else 1) * if j ∈ J then (if u ∉ G then (1 : ℝ) else 0) else 1))
  have h1 : ∀ c : ι → U, ∏ j, (if j ∈ J then (if c j ∉ G then (1 : ℝ) else 0) else 1) =
      if ∀ j ∈ J, c j ∉ G then 1 else 0 := fun c ↦ by
    rw [prod_ite_mem, univ_inter, prod_ite_zero]
    simp
  simp only [prod_mul_distrib, prod_ite_eq', mem_univ, ite_true, h1] at h
  rw [h, ← mul_prod_erase univ _ (mem_univ j₀)]
  congr 1
  · simp [hj₀]
  · have hsub : J ⊆ univ.erase j₀ := fun j hj ↦
      mem_erase.2 ⟨fun h ↦ hj₀ (by rwa [h] at hj), mem_univ j⟩
    rw [← prod_subset hsub]
    · refine prod_congr rfl fun j hj ↦ ?_
      have hne : j ≠ j₀ := fun h ↦ hj₀ (by rwa [h] at hj)
      simp only [hne, hj, ite_true, ite_false, mul_ite, mul_one, mul_zero]
      rw [← hp j, ← sum_filter, ← sum_filter_add_sum_filter_not univ (· ∈ G) (p j)]
      simp
    · intro j hj hjJ
      simp [ne_of_mem_erase hj, hjJ, hp]

omit [Fintype ι] [DecidableEq ι] in
/-- **Bernoulli's inequality for the fans**: when the set `G` has a probability at most `β` under
each of the laws `p j`, the probability that none of the inputs of `J` lies in `G` is at least
`1 - |J| β`. -/
theorem one_sub_le_prod_one_sub {p : ι → U → ℝ} (hp₀ : ∀ j u, 0 ≤ p j u)
    (hp : ∀ j, ∑ u, p j u = 1) (J : Finset ι) (G : Finset U) {β : ℝ}
    (hβ : ∀ j, ∑ u ∈ G, p j u ≤ β) :
    1 - #J * β ≤ ∏ j ∈ J, (1 - ∑ u ∈ G, p j u) := by
  have h1 : ∀ j, ∑ u ∈ G, p j u ≤ 1 := fun j ↦ by
    rw [← hp j]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ ↦ hp₀ j u
  set γ := min β 1 with hγ
  have hγ1 : γ ≤ 1 := min_le_right _ _
  calc 1 - #J * β ≤ 1 - #J * γ := by
        have := mul_le_mul_of_nonneg_left (min_le_left β 1) (Nat.cast_nonneg (α := ℝ) #J)
        linarith
    _ = 1 + #J * (-γ) := by ring
    _ ≤ (1 + -γ) ^ #J := one_add_mul_le_pow (by linarith) _
    _ = ∏ _j ∈ J, (1 + -γ) := by rw [prod_const]
    _ ≤ _ := prod_le_prod₀ (fun _ _ ↦ by linarith) fun j _ ↦ by
        have : ∑ u ∈ G, p j u ≤ γ := le_min (hβ j) (h1 j)
        linarith

variable [DecidableEq W]

open Classical in
/-- **The average over the random codebooks** (Shannon 1948). The inputs of the entries are chosen
independently, the input of `j` with the law `p j`; the entry `j₀` of `A` is sent over the channel
`K`; every fan has a probability at most `β` under each of the laws. The average over the codebooks
of the probability that the receiver of the fans is wrong is at most the probability that an input
of law `p j₀` is not in the fan of its output, plus `|A| β`. -/
theorem sum_codebook_mul_fanError_le {p : ι → U → ℝ} (hp₀ : ∀ j u, 0 ≤ p j u)
    (hp : ∀ j, ∑ u, p j u = 1) {K : U → V → ℝ} (hK₀ : ∀ u y, 0 ≤ K u y)
    (hK : ∀ u, ∑ y, K u y = 1) (F : V → Finset U) {β : ℝ} (hβ : ∀ j y, ∑ u ∈ F y, p j u ≤ β)
    (A : Finset ι) (τ : ι → W) (w₀ : W) {j₀ : ι} (hj₀ : j₀ ∈ A) :
    ∑ c : ι → U, (∏ j, p j (c j)) *
        ∑ y, K (c j₀) y * (if fanDecoder F A τ w₀ c y = τ j₀ then 0 else 1) ≤
      ∑ u, p j₀ u * ∑ y with u ∉ F y, K u y + #A * β := by
  set J := A.filter fun j ↦ τ j ≠ τ j₀ with hJ
  have hj₀J : j₀ ∉ J := by simp [hJ]
  -- an error: the input is not in the fan, or the input of another message is
  have hpt : ∀ (c : ι → U) (y : V), (if fanDecoder F A τ w₀ c y = τ j₀ then (0 : ℝ) else 1) ≤
      (if c j₀ ∉ F y then 1 else 0) + (1 - if ∀ j ∈ J, c j ∉ F y then 1 else 0) := fun c y ↦ by
    by_cases h1 : c j₀ ∈ F y
    · by_cases h2 : ∀ j ∈ J, c j ∉ F y
      · have h3 : fanDecoder F A τ w₀ c y = τ j₀ :=
          fanDecoder_eq hj₀ h1 fun j hj hne ↦ h2 j (mem_filter.2 ⟨hj, hne⟩)
        rw [ite_eq_left h3, ite_eq_right (not_not.2 h1), ite_eq_left h2]
        norm_num
      · rw [ite_eq_right h2]
        split_ifs <;> norm_num
    · rw [ite_eq_left h1]
      split_ifs <;> norm_num
  have hprod₀ : ∀ c : ι → U, 0 ≤ ∏ j, p j (c j) := fun c ↦ prod_nonneg fun j _ ↦ hp₀ j _
  -- the average of the second term, for each output
  have hsecond : ∀ y, ∑ c : ι → U, (∏ j, p j (c j)) *
      (K (c j₀) y * (1 - if ∀ j ∈ J, c j ∉ F y then 1 else 0)) ≤
        (∑ u, p j₀ u * K u y) * (#A * β) := fun y ↦ by
    have h1 := sum_prod_law_mul_avoid hp hj₀J (fun u ↦ K u y) (F y)
    have h2 := sum_prod_law_mul_apply hp j₀ fun u ↦ K u y
    have h3 := one_sub_le_prod_one_sub hp₀ hp J (F y) fun j ↦ hβ j y
    have h4 : (0 : ℝ) ≤ ∑ u, p j₀ u * K u y := sum_nonneg fun u _ ↦ mul_nonneg (hp₀ _ _) (hK₀ _ _)
    have hβ0 : 0 ≤ β := (sum_nonneg fun u _ ↦ hp₀ j₀ u).trans (hβ j₀ y)
    have h5 : (#J : ℝ) * β ≤ #A * β :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _) hβ0
    calc _ = ∑ c : ι → U, ((∏ j, p j (c j)) * K (c j₀) y - (∏ j, p j (c j)) *
          (K (c j₀) y * if ∀ j ∈ J, c j ∉ F y then 1 else 0)) :=
          sum_congr rfl fun c _ ↦ by ring
      _ = (∑ u, p j₀ u * K u y) * (1 - ∏ j ∈ J, (1 - ∑ u ∈ F y, p j u)) := by
          rw [sum_sub_distrib, h1, h2]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) h4
  calc _ ≤ ∑ c : ι → U, (∏ j, p j (c j)) * ∑ y, K (c j₀) y *
        ((if c j₀ ∉ F y then 1 else 0) + (1 - if ∀ j ∈ J, c j ∉ F y then 1 else 0)) :=
        sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (sum_le_sum fun y _ ↦
          mul_le_mul_of_nonneg_left (hpt c y) (hK₀ _ _)) (hprod₀ c)
    _ = (∑ c : ι → U, (∏ j, p j (c j)) * ∑ y with c j₀ ∉ F y, K (c j₀) y) +
        ∑ y, ∑ c : ι → U, (∏ j, p j (c j)) *
          (K (c j₀) y * (1 - if ∀ j ∈ J, c j ∉ F y then 1 else 0)) := by
        rw [sum_comm (s := (univ : Finset V)), ← sum_add_distrib]
        refine sum_congr rfl fun c _ ↦ ?_
        rw [← mul_sum, ← mul_add, sum_filter, ← sum_add_distrib]
        congr 1
        refine sum_congr rfl fun y _ ↦ ?_
        rw [mul_add]
        congr 1
        split_ifs <;> simp
    _ ≤ ∑ u, p j₀ u * ∑ y with u ∉ F y, K u y + ∑ y, (∑ u, p j₀ u * K u y) * (#A * β) := by
        refine add_le_add (le_of_eq ?_) (sum_le_sum fun y _ ↦ hsecond y)
        exact sum_prod_law_mul_apply hp j₀ fun u ↦ ∑ y with u ∉ F y, K u y
    _ = _ := by
        rw [← sum_mul, sum_comm]
        simp only [← mul_sum, hK, mul_one, hp, one_mul]

open Classical in
/-- **A codebook as good as the average.** The transmitter has the codebooks `i : I`, the input of
the message `w` in the codebook `i` being `c (i, w)`; finitely many situations `z` have each a
codebook `σ z`, a law `q z` of the message and a channel `K z`. When every fan has a probability at
most `β` under each law `p i`, some codebook `c`, whose inputs all have a positive probability, and
some receiver `g` have, in every situation at once, a probability of error at most the sum over the
situations of: the probability of a message outside the set `B` of the high probability messages,
the probability that an input is not in the fan of its output, and `|I| |B| β`. -/
theorem exists_codebook_fanError_le {I Z : Type*} [Fintype I] [DecidableEq I] [Fintype Z]
    [Fintype W] [Nonempty W] {p : I → U → ℝ} (hp₀ : ∀ i u, 0 ≤ p i u) (hp : ∀ i, ∑ u, p i u = 1)
    (F : V → Finset U) {β : ℝ} (hβ : ∀ i y, ∑ u ∈ F y, p i u ≤ β) (B : Finset W) (σ : Z → I)
    {q : Z → W → ℝ} (hq₀ : ∀ z w, 0 ≤ q z w) (hq : ∀ z, ∑ w, q z w = 1) {K : Z → U → V → ℝ}
    (hK₀ : ∀ z u y, 0 ≤ K z u y) (hK : ∀ z u, ∑ y, K z u y = 1) :
    ∃ (c : I × W → U) (g : V → W), (∀ j, 0 < p j.1 (c j)) ∧
      ∀ z, ∑ w, q z w * ∑ y, K z (c (σ z, w)) y * (if g y = w then 0 else 1) ≤
        ∑ z, (∑ w with w ∉ B, q z w + ∑ u, p (σ z) u * ∑ y with u ∉ F y, K z u y +
          Fintype.card I * #B * β) := by
  set w₀ : W := Classical.arbitrary W
  set P : (I × W → U) → ℝ := fun c ↦ ∏ j, p j.1 (c j) with hP
  have hP₀ : ∀ c, 0 ≤ P c := fun c ↦ prod_nonneg fun j _ ↦ hp₀ _ _
  have hP₁ : ∑ c, P c = 1 := sum_prod_law (p := fun j : I × W ↦ p j.1) fun j ↦ hp j.1
  set A : Finset (I × W) := univ ×ˢ B with hA
  set g : (I × W → U) → V → W := fun c ↦ fanDecoder F A Prod.snd w₀ c with hg
  set e : Z → (I × W → U) → ℝ := fun z c ↦
    ∑ w, q z w * ∑ y, K z (c (σ z, w)) y * (if g c y = w then 0 else 1) with he
  have hin₀ : ∀ z c w, 0 ≤ ∑ y, K z (c (σ z, w)) y * (if g c y = w then (0 : ℝ) else 1) :=
    fun z c w ↦ sum_nonneg fun y _ ↦ mul_nonneg (hK₀ _ _ _) (by split_ifs <;> norm_num)
  have hin₁ : ∀ z c w, ∑ y, K z (c (σ z, w)) y * (if g c y = w then (0 : ℝ) else 1) ≤ 1 :=
    fun z c w ↦ by
      refine le_trans ?_ (hK z (c (σ z, w))).le
      exact sum_le_sum fun y _ ↦ by
        have := hK₀ z (c (σ z, w)) y
        split_ifs <;> linarith
  have he₀ : ∀ z c, 0 ≤ e z c := fun z c ↦ sum_nonneg fun w _ ↦ mul_nonneg (hq₀ z w) (hin₀ z c w)
  -- the average of the error in the situation `z`
  have hmean : ∀ z, ∑ c, P c * e z c ≤ ∑ w with w ∉ B, q z w +
      ∑ u, p (σ z) u * ∑ y with u ∉ F y, K z u y + Fintype.card I * #B * β := by
    intro z
    set a := ∑ u, p (σ z) u * ∑ y with u ∉ F y, K z u y + Fintype.card I * #B * β with ha
    have hcard : (#A : ℝ) = Fintype.card I * #B := by simp [hA, card_product]
    have hw : ∀ w ∈ B, ∑ c, P c * ∑ y, K z (c (σ z, w)) y * (if g c y = w then (0 : ℝ) else 1) ≤
        a := fun w hw ↦ by
      have := sum_codebook_mul_fanError_le (p := fun j : I × W ↦ p j.1) (fun j ↦ hp₀ j.1)
        (fun j ↦ hp j.1) (hK₀ z) (hK z) F (fun j ↦ hβ j.1) A Prod.snd w₀ (j₀ := (σ z, w))
        (by simp [hA, hw])
      rw [hcard] at this
      exact this
    have hw' : ∀ w, ∑ c, P c * ∑ y, K z (c (σ z, w)) y * (if g c y = w then (0 : ℝ) else 1) ≤ 1 :=
      fun w ↦ by
        refine le_trans ?_ hP₁.le
        exact sum_le_sum fun c _ ↦ mul_le_of_le_one_right (hP₀ c) (hin₁ z c w)
    have hswap : ∑ c, P c * e z c = ∑ w, q z w *
        ∑ c, P c * ∑ y, K z (c (σ z, w)) y * (if g c y = w then (0 : ℝ) else 1) := by
      simp only [he, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun w _ ↦ sum_congr rfl fun c _ ↦ sum_congr rfl fun y _ ↦ by ring
    have ha0 : 0 ≤ a := by
      refine add_nonneg (sum_nonneg fun u _ ↦ mul_nonneg (hp₀ _ _)
        (sum_nonneg fun y _ ↦ hK₀ _ _ _)) ?_
      by_cases hV : Nonempty V
      · obtain ⟨y⟩ := hV
        exact mul_nonneg (by positivity)
          ((sum_nonneg fun u _ ↦ hp₀ (σ z) u).trans (hβ (σ z) y))
      · exfalso
        rw [not_nonempty_iff] at hV
        have hU : Nonempty U := by
          by_contra h
          rw [not_nonempty_iff] at h
          simpa using hp (σ z)
        obtain ⟨u⟩ := hU
        simpa using hK z u
    rw [hswap, ← sum_filter_add_sum_filter_not univ (· ∉ B), add_assoc]
    refine add_le_add (sum_le_sum fun w _ ↦ mul_le_of_le_one_right (hq₀ z w) (hw' w)) ?_
    calc _ ≤ ∑ w with ¬ w ∉ B, q z w * a := sum_le_sum fun w hwB ↦
          mul_le_mul_of_nonneg_left (hw w (not_not.1 (mem_filter.1 hwB).2)) (hq₀ z w)
      _ ≤ ∑ w, q z w * a := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun w _ _ ↦ mul_nonneg (hq₀ z w) ha0
      _ = a := by rw [← sum_mul, hq, one_mul]
  set T := ∑ z, (∑ w with w ∉ B, q z w + ∑ u, p (σ z) u * ∑ y with u ∉ F y, K z u y +
    Fintype.card I * #B * β) with hT
  have htot : ∑ c, P c * ∑ z, e z c ≤ T := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_le_sum fun z _ ↦ hmean z
  -- some codebook of positive probability is not worse than the average
  obtain ⟨c, hc, hcT⟩ : ∃ c, 0 < P c ∧ ∑ z, e z c ≤ T := by
    by_contra! hne
    have hlt : ∑ c, P c * T < ∑ c, P c * ∑ z, e z c := by
      obtain ⟨c, -, hc⟩ := (sum_pos_iff_of_nonneg fun c _ ↦ hP₀ c).1
        (by rw [hP₁]; exact zero_lt_one : 0 < ∑ c, P c)
      refine sum_lt_sum (fun c _ ↦ ?_) ⟨c, mem_univ c, mul_lt_mul_of_pos_left (hne c hc) hc⟩
      rcases (hP₀ c).eq_or_lt with h | h
      · rw [← h, zero_mul, zero_mul]
      · exact (mul_lt_mul_of_pos_left (hne c h) h).le
    rw [← sum_mul, hP₁, one_mul] at hlt
    exact absurd htot (not_le.2 hlt)
  refine ⟨c, g c, fun j ↦ (hp₀ _ _).lt_of_ne' (prod_ne_zero_iff.1 hc.ne' j (mem_univ j)),
    fun z ↦ (single_le_sum (f := fun z ↦ e z c) (fun z _ ↦ he₀ z c) (mem_univ z)).trans hcT⟩

end Average

section Group

/-- The uniform law on a finite set. -/
noncomputable def uniformLaw {Z : Type*} [DecidableEq Z] (𝓡 : Finset Z) (z : Z) : ℝ :=
  if z ∈ 𝓡 then (#𝓡 : ℝ)⁻¹ else 0

theorem uniformLaw_nonneg {Z : Type*} [DecidableEq Z] (𝓡 : Finset Z) (z : Z) :
    0 ≤ uniformLaw 𝓡 z := by
  rw [uniformLaw]
  split_ifs <;> positivity

theorem uniformLaw_isProb {Z : Type*} [Fintype Z] [DecidableEq Z] {𝓡 : Finset Z}
    (h𝓡 : 𝓡.Nonempty) : (∀ z, 0 ≤ uniformLaw 𝓡 z) ∧ ∑ z, uniformLaw 𝓡 z = 1 := by
  have h : (#𝓡 : ℝ) ≠ 0 := by exact_mod_cast h𝓡.card_pos.ne'
  exact ⟨uniformLaw_nonneg 𝓡, by simp [uniformLaw, sum_ite_mem, h]⟩

theorem uniformLaw_pos {Z : Type*} [DecidableEq Z] {𝓡 : Finset Z} {z : Z} :
    0 < uniformLaw 𝓡 z ↔ z ∈ 𝓡 := by
  rw [uniformLaw]
  split_ifs with h
  · have : 0 < #𝓡 := card_pos.2 ⟨z, h⟩
    exact ⟨fun _ ↦ h, fun _ ↦ by positivity⟩
  · exact ⟨fun h0 ↦ absurd h0 (lt_irrefl _), fun h0 ↦ absurd h0 h⟩

/-- Among equally likely members of a set `G` of probability at least `1/2` for a law of values at
most `a` on `G`, a set of at most `M` points has a probability at most `2 a M`. -/
theorem sum_uniformLaw_le [DecidableEq U] {p : U → ℝ} {G F : Finset U} {a M : ℝ}
    (hG : 1 / 2 ≤ ∑ u ∈ G, p u) (ha : ∀ u ∈ G, p u ≤ a) (hF : #F ≤ M) :
    ∑ u ∈ F, uniformLaw G u ≤ 2 * a * M := by
  have h1 : 1 / 2 ≤ #G * a := hG.trans ((sum_le_sum ha).trans_eq (by simp))
  have hc : (0 : ℝ) < #G := by
    rcases (Nat.cast_nonneg (α := ℝ) #G).eq_or_lt with h | h
    · rw [← h] at h1; norm_num at h1
    · exact h
  have h2 : (#G : ℝ)⁻¹ ≤ 2 * a := by
    rw [inv_le_iff_one_le_mul₀ hc]; linarith
  have h2a : 0 ≤ 2 * a := (inv_nonneg.2 hc.le).trans h2
  calc _ ≤ ∑ _u ∈ F, 2 * a := sum_le_sum fun u _ ↦ by
        rw [uniformLaw]
        split_ifs
        exacts [h2, h2a]
    _ = #F * (2 * a) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ M * (2 * a) := mul_le_mul_of_nonneg_right hF h2a
    _ = _ := by ring

open Classical in
/-- **The inputs whose output is likely to be outside its fan are few.** The input `u` has the
probability `p u`, and `bad u` is the probability of an unwanted event given `u`, whose total
probability is at most `ζ`. A set `T` of inputs loses a probability of at most `√ζ` when the inputs
with `bad u > √ζ`, and those of probability zero, are left out. -/
theorem sub_sqrt_le_sum_group [Fintype U] {p bad : U → ℝ} (hp₀ : ∀ u, 0 ≤ p u)
    (hb₀ : ∀ u, 0 ≤ bad u) {ζ : ℝ} (hζ : ∑ u, p u * bad u ≤ ζ) (T : Finset U) :
    ∑ u ∈ T, p u - √ζ ≤ ∑ u ∈ T with 0 < p u ∧ bad u ≤ √ζ, p u := by
  rw [← sum_filter_add_sum_filter_not T (fun u ↦ 0 < p u ∧ bad u ≤ √ζ) p]
  suffices h : ∑ u ∈ T with ¬(0 < p u ∧ bad u ≤ √ζ), p u ≤ √ζ by linarith
  have hpb : ∀ u, 0 ≤ p u * bad u := fun u ↦ mul_nonneg (hp₀ u) (hb₀ u)
  have hζ0 : 0 ≤ ζ := (sum_nonneg fun u _ ↦ hpb u).trans hζ
  have hlt : ∀ u, ¬(0 < p u ∧ bad u ≤ √ζ) → p u = 0 ∨ √ζ < bad u := fun u hu ↦ by
    rcases (hp₀ u).eq_or_lt with h | h
    · exact .inl h.symm
    · exact .inr (not_le.1 fun h' ↦ hu ⟨h, h'⟩)
  rcases (Real.sqrt_nonneg ζ).eq_or_lt with hs | hs
  · -- no input of positive probability is left out
    refine (sum_eq_zero fun u hu ↦ ?_).trans_le (Real.sqrt_nonneg ζ)
    rcases hlt u (mem_filter.1 hu).2 with h | h
    · exact h
    · have h0 : ζ = 0 := (Real.sqrt_eq_zero hζ0).1 hs.symm
      have h1 : p u * bad u = 0 := (sum_eq_zero_iff_of_nonneg fun u _ ↦ hpb u).1
        (le_antisymm (hζ.trans h0.le) (sum_nonneg fun u _ ↦ hpb u)) u (mem_univ u)
      exact (mul_eq_zero.1 h1).resolve_right (hs.trans_lt h).ne'
  · refine le_of_mul_le_mul_left ?_ hs
    rw [Real.mul_self_sqrt hζ0, mul_sum]
    refine (sum_le_sum fun u hu ↦ ?_).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun u _ _ ↦ hpb u).trans hζ)
    rcases hlt u (mem_filter.1 hu).2 with h | h
    · simp [h]
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left h.le (hp₀ u)

/-- The average of `f` over the codebooks with inputs chosen independently, equally likely in `G`,
is its average over the codebooks with inputs in `G`, all counted alike. -/
theorem sum_prod_uniformLaw_mul [Fintype ι] [DecidableEq ι] [Fintype U] [DecidableEq U]
    (G : Finset U) (f : (ι → U) → ℝ) :
    ∑ c : ι → U, (∏ j, uniformLaw G (c j)) * f c =
      (∑ c ∈ Fintype.piFinset fun _ : ι ↦ G, f c) / #(Fintype.piFinset fun _ : ι ↦ G) := by
  have h : ∀ c : ι → U, (∏ j, uniformLaw G (c j)) * f c =
      if c ∈ Fintype.piFinset fun _ : ι ↦ G then
        f c / #(Fintype.piFinset fun _ : ι ↦ G) else 0 := fun c ↦ by
    split_ifs with hc
    · rw [prod_congr rfl fun j _ ↦ show uniformLaw G (c j) = (#G : ℝ)⁻¹ from
        ite_eq_left (Fintype.mem_piFinset.1 hc j), Fintype.card_piFinset]
      simp [div_eq_inv_mul]
    · obtain ⟨j, hj⟩ : ∃ j, c j ∉ G := by
        by_contra! h
        exact hc (Fintype.mem_piFinset.2 h)
      rw [prod_eq_zero (mem_univ j) (ite_eq_right hj), zero_mul]
  simp only [h]
  rw [sum_ite_mem, univ_inter, sum_div]

variable [Fintype U] [Fintype V] [DecidableEq W]

open Classical in
/-- **A codebook with inputs in groups of high probability.** The situations `z` are those of
`exists_codebook_fanError_le`, and `p i` is a law of the inputs. The set `T i` of high probability
inputs has probability at least `1/2 + √ζ`, each of its members at most `a`; every fan has at most
`M` causes; and `ζ` bounds the probability, under each `p i`, of the inputs outside the fan of their
output, summed over the situations. The group of `i` is `T i` without the inputs for which this
event has a probability above `√ζ` given the input. With inputs chosen equally likely in the groups,
some codebook `c`, whose inputs all have a positive probability, and some receiver `g` have, in
every situation at once, a probability of error at most the sum over the situations of: the
probability of a message outside `B`, `√ζ`, and `|I| |B| 2 a M`. -/
theorem exists_codebook_groupError_le {I Z : Type*} [Fintype I] [DecidableEq I] [Fintype Z]
    [Fintype W] [Nonempty W] {p : I → U → ℝ} (hp₀ : ∀ i u, 0 ≤ p i u) (F : V → Finset U)
    (B : Finset W) (σ : Z → I) {q : Z → W → ℝ} (hq₀ : ∀ z w, 0 ≤ q z w)
    (hq : ∀ z, ∑ w, q z w = 1) {K : Z → U → V → ℝ} (hK₀ : ∀ z u y, 0 ≤ K z u y)
    (hK : ∀ z u, ∑ y, K z u y = 1) (T : I → Finset U) {a M ζ : ℝ} (hTa : ∀ i, ∀ u ∈ T i, p i u ≤ a)
    (hF : ∀ y, #(F y) ≤ M)
    (hζ : ∀ i, ∑ u, p i u * ∑ z with σ z = i, ∑ y with u ∉ F y, K z u y ≤ ζ)
    (hT : ∀ i, 1 / 2 + √ζ ≤ ∑ u ∈ T i, p i u) :
    ∃ (c : I × W → U) (g : V → W), (∀ j, c j ∈ T j.1 ∧ 0 < p j.1 (c j)) ∧
      ∀ z, ∑ w, q z w * ∑ y, K z (c (σ z, w)) y * (if g y = w then 0 else 1) ≤
        ∑ z, (∑ w with w ∉ B, q z w + √ζ + Fintype.card I * #B * (2 * a * M)) := by
  set bad : I → U → ℝ := fun i u ↦ ∑ z with σ z = i, ∑ y with u ∉ F y, K z u y with hbad
  have hb₀ : ∀ i u, 0 ≤ bad i u := fun i u ↦
    sum_nonneg fun z _ ↦ sum_nonneg fun y _ ↦ hK₀ _ _ _
  set G : I → Finset U := fun i ↦ (T i).filter fun u ↦ 0 < p i u ∧ bad i u ≤ √ζ with hG
  have hG1 : ∀ i, 1 / 2 ≤ ∑ u ∈ G i, p i u := fun i ↦ by
    have := sub_sqrt_le_sum_group (hp₀ i) (hb₀ i) (hζ i) (T i)
    linarith [hT i]
  have hGne : ∀ i, (G i).Nonempty := fun i ↦ by
    by_contra h
    have := hG1 i
    rw [not_nonempty_iff_eq_empty.1 h, sum_empty] at this
    norm_num at this
  have hp' := fun i ↦ uniformLaw_isProb (hGne i)
  obtain ⟨c, g, hc, hcg⟩ := exists_codebook_fanError_le (fun i ↦ (hp' i).1) (fun i ↦ (hp' i).2) F
    (fun i y ↦ sum_uniformLaw_le (hG1 i) (fun u hu ↦ hTa i u (mem_filter.1 hu).1) (hF y))
    B σ hq₀ hq hK₀ hK
  have hcG : ∀ j, c j ∈ G j.1 := fun j ↦ uniformLaw_pos.1 (hc j)
  refine ⟨c, g, fun j ↦ ⟨(mem_filter.1 (hcG j)).1, (mem_filter.1 (hcG j)).2.1⟩, fun z ↦
    (hcg z).trans (sum_le_sum fun z _ ↦ add_le_add (add_le_add le_rfl ?_) le_rfl)⟩
  calc _ ≤ ∑ u, uniformLaw (G (σ z)) u * √ζ := sum_le_sum fun u _ ↦ by
        by_cases hu : u ∈ G (σ z)
        · refine mul_le_mul_of_nonneg_left (le_trans ?_ (mem_filter.1 hu).2.2) ((hp' _).1 u)
          exact single_le_sum (f := fun z ↦ ∑ y with u ∉ F y, K z u y)
            (fun z _ ↦ sum_nonneg fun y _ ↦ hK₀ _ _ _) (mem_filter.2 ⟨mem_univ z, rfl⟩)
        · rw [uniformLaw, ite_eq_right hu, zero_mul, zero_mul]
    _ = √ζ := by rw [← sum_mul, (hp' _).2, one_mul]

end Group

/-- The receiver that selects the most probable cause errs at most as often as any other receiver,
the messages being equally probable. -/
theorem codeError_le_of_decoder [Fintype V] {K : U → V → ℝ}
    (hK : ∀ u, ∑ y, K u y = 1) {M : ℕ} (hM : 0 < M) (c : Fin M → U) (g : V → Fin M) :
    codeError K c ≤ (∑ m, ∑ y, K (c m) y * (if g y = m then 0 else 1)) / M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [codeError, le_div_iff₀ hM', sub_mul, div_mul_cancel₀ _ hM'.ne', one_mul]
  have h1 : ∑ m : Fin M, ∑ y, K (c m) y * (if g y = m then (0 : ℝ) else 1) =
      M - ∑ y, K (c (g y)) y := by
    have h2 : ∀ m y, K (c m) y * (if g y = m then (0 : ℝ) else 1) =
        K (c m) y - if g y = m then K (c m) y else 0 := fun m y ↦ by split_ifs <;> simp
    simp only [h2, sum_sub_distrib, hK]
    rw [sum_comm]
    simp
  rw [h1]
  exact sub_le_sub_left (sum_le_sum fun y _ ↦
    le_ciSup (f := fun m ↦ K (c m) y) (Set.finite_range _).bddAbove (g y)) _

end InformationTheory
