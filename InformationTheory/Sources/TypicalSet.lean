module

public import InformationTheory.Sources.MostProbable
public import InformationTheory.Sources.StationaryLaw

/-! # Typical sets of sequences

A family of laws `p N` of the sequences of `N` letters is equipartitioned at the entropy `H`
(`IsEquipartitioned`) when, for every `δ > 0`, the sequences `w` with `0 < p N w` and
`|log (p N w)⁻¹ / N - H| < δ`, the typical ones, have a total probability that tends to one. The
bounds `exp (-N (H + δ)) < p N w < exp (-N (H - δ))` on the typical sequences count them, and give
the number of sequences needed to accumulate a given probability and the entropy of a block.

The same counts, made component by component, treat a mixture `∑ αᵢ pᵢ` of such families: the most
probable sequences are those of the components of least entropy, so the number needed to accumulate
the probability `q` grows like `exp (N φ(q))` for a non-decreasing step function `φ`.

## Main definitions

* `InformationTheory.typicalSet p H δ N`, `InformationTheory.IsEquipartitioned p H`
* `InformationTheory.mixedLaw α p`: the law `∑ αᵢ pᵢ`.

## Main results

* `InformationTheory.tendsto_log_numToAccumulate_mixedLaw`
* `IsEquipartitioned.tendsto_log_numToAccumulate`
* `IsEquipartitioned.tendsto_lawBlockEntropy`: `G_N` tends to `H`.
* `InformationTheory.tendsto_lawBlockEntropy_mixedLaw`: for a mixture, `G_N` tends to `∑ αᵢ Hᵢ`.
-/

@[expose] public section

open Filter Topology Finset

namespace InformationTheory

variable {A : Type*} [Fintype A]

open Classical in
/-- The sequences `w` of `N` letters with `0 < p N w` and `|log (p N w)⁻¹ / N - H| < δ`. -/
noncomputable def typicalSet (p : (N : ℕ) → (Fin N → A) → ℝ) (H δ : ℝ) (N : ℕ) :
    Finset (Fin N → A) :=
  {w | 0 < p N w ∧ |Real.log (p N w)⁻¹ / N - H| < δ}

open Classical in
/-- For every `δ > 0`, the probability of the sequences that are not typical tends to zero. -/
def IsEquipartitioned (p : (N : ℕ) → (Fin N → A) → ℝ) (H : ℝ) : Prop :=
  ∀ δ > 0, Tendsto (fun N : ℕ ↦ ∑ w with w ∉ typicalSet p H δ N, p N w) atTop (𝓝 0)

theorem mem_typicalSet {p : (N : ℕ) → (Fin N → A) → ℝ} {H δ : ℝ} {N : ℕ} {w : Fin N → A} :
    w ∈ typicalSet p H δ N ↔ 0 < p N w ∧ |Real.log (p N w)⁻¹ / N - H| < δ := by
  simp [typicalSet]

/-- The bounds on the probability of a typical sequence. -/
theorem exp_lt_of_mem_typicalSet {p : (N : ℕ) → (Fin N → A) → ℝ} {H δ : ℝ} {N : ℕ} (hN : 0 < N)
    {w : Fin N → A} (hw : w ∈ typicalSet p H δ N) :
    Real.exp (-(N * (H + δ))) < p N w ∧ p N w < Real.exp (-(N * (H - δ))) := by
  obtain ⟨h0, h⟩ := mem_typicalSet.1 hw
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Real.log_inv, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ hN',
    div_lt_iff₀ hN'] at h
  rw [← Real.lt_log_iff_exp_lt h0, ← Real.log_lt_iff_lt_exp h0]
  constructor <;> nlinarith [h.1, h.2]

/-- There are at most `exp (N (H + δ))` typical sequences. -/
theorem card_typicalSet_le {p : (N : ℕ) → (Fin N → A) → ℝ} {N : ℕ} (h0 : ∀ w, 0 ≤ p N w)
    (h1 : ∑ w, p N w = 1) {H δ : ℝ} (hN : 0 < N) :
    (#(typicalSet p H δ N) : ℝ) ≤ Real.exp (N * (H + δ)) := by
  have h := card_nsmul_le_sum (typicalSet p H δ N) (p N) (Real.exp (-(N * (H + δ))))
    fun w hw ↦ (exp_lt_of_mem_typicalSet hN hw).1.le
  have h2 : ∑ w ∈ typicalSet p H δ N, p N w ≤ 1 :=
    h1 ▸ sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ ↦ h0 w
  rw [nsmul_eq_mul, Real.exp_neg, ← div_eq_mul_inv] at h
  exact (div_le_one (Real.exp_pos _)).1 (h.trans h2)

/-- `a N / N` tends to `H` when, for every `δ > 0`, `a N` is eventually between
`C + N (H - δ)` and `C' + N (H + δ)` for some constants. -/
theorem tendsto_div_of_forall_bounds {a : ℕ → ℝ} {H : ℝ}
    (hup : ∀ δ > 0, ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, a N ≤ C + N * (H + δ))
    (hlo : ∀ δ > 0, ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, C + N * (H - δ) ≤ a N) :
    Tendsto (fun N : ℕ ↦ a N / N) atTop (𝓝 H) := by
  have hC : ∀ C : ℝ, Tendsto (fun N : ℕ ↦ C / (N : ℝ)) atTop (𝓝 0) := fun C ↦
    tendsto_const_div_atTop_nhds_zero_nat C
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨C, h⟩ := hlo ((H - b) / 2) (by linarith)
    filter_upwards [h, eventually_gt_atTop 0,
      (tendsto_order.1 (hC C)).1 (-((H - b) / 2)) (by linarith)] with N h1 hN h2
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [lt_div_iff₀ hN'] at h2 ⊢
    nlinarith
  · obtain ⟨C, h⟩ := hup ((b - H) / 2) (by linarith)
    filter_upwards [h, eventually_gt_atTop 0,
      (tendsto_order.1 (hC C)).2 ((b - H) / 2) (by linarith)] with N h1 hN h2
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [div_lt_iff₀ hN'] at h2 ⊢
    nlinarith

section Mixture

variable {ι : Type*} [Fintype ι]

/-- The mixture `∑ αᵢ pᵢ` of families of laws. -/
def mixedLaw (α : ι → ℝ) (p : ι → (N : ℕ) → (Fin N → A) → ℝ) (N : ℕ) (w : Fin N → A) : ℝ :=
  ∑ i, α i * p i N w

variable {α : ι → ℝ} {p : ι → (N : ℕ) → (Fin N → A) → ℝ} {H : ι → ℝ}

omit [Fintype A] in
theorem sum_mixedLaw (N : ℕ) (s : Finset (Fin N → A)) :
    ∑ w ∈ s, mixedLaw α p N w = ∑ i, α i * ∑ w ∈ s, p i N w := by
  simp only [mixedLaw, mul_sum]
  exact sum_comm

/-- The typical sequences of the components in `U`, of entropies at most `H₀`, accumulate every
probability `q < ∑_{i ∈ U} αᵢ`, and there are at most `|U| exp (N (H₀ + δ))` of them. -/
theorem eventually_exists_card_le_mixedLaw (hα : ∀ i, 0 ≤ α i)
    (hp : ∀ i N w, 0 ≤ p i N w) (hp1 : ∀ i N, ∑ w, p i N w = 1)
    (hH : ∀ i, IsEquipartitioned (p i) (H i)) {H₀ q δ : ℝ} (hδ : 0 < δ) {U : Finset ι}
    (hU : ∀ i ∈ U, H i ≤ H₀) (hq : q < ∑ i ∈ U, α i) :
    ∀ᶠ N : ℕ in atTop, ∃ T : Finset (Fin N → A), q ≤ ∑ w ∈ T, mixedLaw α p N w ∧
      (#T : ℝ) ≤ #U * Real.exp (N * (H₀ + δ)) := by
  classical
  have hcompl : ∀ i N, ∑ w ∈ typicalSet (p i) (H i) δ N, p i N w =
      1 - ∑ w with w ∉ typicalSet (p i) (H i) δ N, p i N w := fun i N ↦ by
    rw [← hp1 i N, ← sum_filter_add_sum_filter_not univ (· ∈ typicalSet (p i) (H i) δ N),
      filter_mem_eq_inter, univ_inter]
    ring
  have hlim : Tendsto (fun N : ℕ ↦ ∑ i ∈ U, α i * ∑ w ∈ typicalSet (p i) (H i) δ N, p i N w)
      atTop (𝓝 (∑ i ∈ U, α i)) := by
    have := tendsto_finsetSum U fun i _ ↦ ((hH i δ hδ).const_sub 1).const_mul (α i)
    simp only [sub_zero, mul_one] at this
    refine this.congr fun N ↦ sum_congr rfl fun i _ ↦ ?_
    rw [hcompl]
  filter_upwards [(tendsto_order.1 hlim).1 q hq, eventually_gt_atTop 0] with N h1 hN
  refine ⟨U.biUnion fun i ↦ typicalSet (p i) (H i) δ N, ?_, ?_⟩
  · rw [sum_mixedLaw]
    refine h1.le.trans ((sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg
        (subset_biUnion_of_mem (fun i ↦ typicalSet (p i) (H i) δ N) hi) fun w _ _ ↦ hp i N w)
      (hα i)).trans (sum_le_sum_of_subset_of_nonneg (subset_univ U) fun i _ _ ↦
        mul_nonneg (hα i) (sum_nonneg fun w _ ↦ hp i N w)))
  · calc (#(U.biUnion fun i ↦ typicalSet (p i) (H i) δ N) : ℝ)
        ≤ ∑ i ∈ U, (#(typicalSet (p i) (H i) δ N) : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _i ∈ U, Real.exp (N * (H₀ + δ)) := sum_le_sum fun i hi ↦
          (card_typicalSet_le (hp i N) (hp1 i N) hN).trans (Real.exp_le_exp.2 (by
            have := hU i hi
            gcongr))
      _ = _ := by simp

/-- When the components outside `V` have entropies at least `H₀`, a set of sequences of probability
at least `q > ∑_{i ∈ V} αᵢ` has at least `c exp (N (H₀ - δ))` elements, with
`c = (q - ∑_{i ∈ V} αᵢ) / 2`. -/
theorem eventually_forall_le_card_mixedLaw (hα : ∀ i, 0 ≤ α i) (hαsum : ∑ i, α i = 1)
    (hp : ∀ i N w, 0 ≤ p i N w) (hp1 : ∀ i N, ∑ w, p i N w = 1)
    (hH : ∀ i, IsEquipartitioned (p i) (H i)) {H₀ q δ : ℝ} (hδ : 0 < δ) {V : Finset ι}
    (hV : ∀ i ∉ V, H₀ ≤ H i) (hq : ∑ i ∈ V, α i < q) :
    ∀ᶠ N : ℕ in atTop, ∀ s : Finset (Fin N → A), q ≤ ∑ w ∈ s, mixedLaw α p N w →
      (q - ∑ i ∈ V, α i) / 2 ≤ #s * Real.exp (-(N * (H₀ - δ))) := by
  classical
  have hc0 : 0 < (q - ∑ i ∈ V, α i) / 2 := by linarith
  have hlim : Tendsto (fun N : ℕ ↦
      ∑ i, α i * ∑ w with w ∉ typicalSet (p i) (H i) δ N, p i N w) atTop (𝓝 0) := by
    have := tendsto_finsetSum univ fun i (_ : i ∈ univ) ↦ (hH i δ hδ).const_mul (α i)
    simp only [mul_zero, sum_const_zero] at this
    refine this.congr fun N ↦ sum_congr rfl fun i _ ↦ ?_
    congr!
  filter_upwards [(tendsto_order.1 hlim).2 _ hc0, eventually_gt_atTop 0] with N h1 hN s hqs
  set E := Real.exp (-(N * (H₀ - δ)))
  have hE : 0 < E := Real.exp_pos _
  have hbound : ∀ i, α i * ∑ w ∈ s, p i N w ≤ (if i ∈ V then α i else 0) +
      (α i * ∑ w with w ∉ typicalSet (p i) (H i) δ N, p i N w + α i * (#s * E)) := by
    intro i
    have hn : 0 ≤ ∑ w with w ∉ typicalSet (p i) (H i) δ N, p i N w :=
      sum_nonneg fun w _ ↦ hp i N w
    split_ifs with hi
    · have h2 : ∑ w ∈ s, p i N w ≤ 1 :=
        hp1 i N ▸ sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ ↦ hp i N w
      have h3 := mul_le_mul_of_nonneg_left h2 (hα i)
      have h4 := mul_nonneg (hα i) hn
      have h5 : 0 ≤ α i * (#s * E) := mul_nonneg (hα i) (by positivity)
      linarith
    · rw [zero_add, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (hα i)
      rw [← sum_filter_add_sum_filter_not s (· ∉ typicalSet (p i) (H i) δ N)]
      refine add_le_add (sum_le_sum_of_subset_of_nonneg
        (filter_subset_filter _ (subset_univ _)) fun w _ _ ↦ hp i N w) ?_
      refine (sum_le_card_nsmul _ _ E fun w hw ↦ ?_).trans ?_
      · refine (exp_lt_of_mem_typicalSet hN (not_not.1 (mem_filter.1 hw).2)).2.le.trans
          (Real.exp_le_exp.2 ?_)
        have := hV i hi
        gcongr
      · rw [nsmul_eq_mul]
        gcongr
        exact filter_subset _ _
  have h2 := hqs.trans ((sum_mixedLaw N s).trans_le (sum_le_sum fun i _ ↦ hbound i))
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, hαsum, one_mul] at h2
  simp only [sum_ite_mem, univ_inter] at h2
  linarith

/-- **The number of probable sequences of a mixture.** Let the components `pᵢ` of the mixture
`∑ αᵢ pᵢ` be equipartitioned at the entropies `Hᵢ`. If the entropies of the components in `U` are at
most `H₀`, those of the components outside `V` at least `H₀`, and `∑_{i ∈ V} αᵢ < q < ∑_{i ∈ U} αᵢ`,
then the number of sequences of `N` letters that must be taken, in order of decreasing probability,
to accumulate the probability `q` grows like `exp (N H₀)`. Proof: the typical sequences of the
components in `U` accumulate the probability `q`; and a set of probability `q` has a probability
bounded below in some component outside `V`, whose typical sequences have small probabilities. -/
theorem tendsto_log_numToAccumulate_mixedLaw (hα : ∀ i, 0 ≤ α i) (hαsum : ∑ i, α i = 1)
    (hp : ∀ i N w, 0 ≤ p i N w) (hp1 : ∀ i N, ∑ w, p i N w = 1)
    (hH : ∀ i, IsEquipartitioned (p i) (H i)) {H₀ q : ℝ} {U V : Finset ι}
    (hU : ∀ i ∈ U, H i ≤ H₀) (hV : ∀ i ∉ V, H₀ ≤ H i) (hq₁ : ∑ i ∈ V, α i < q)
    (hq₂ : q < ∑ i ∈ U, α i) (e : (N : ℕ) → Fin (Fintype.card (Fin N → A)) ≃ (Fin N → A))
    (he : ∀ N, Antitone (mixedLaw α p N ∘ e N)) :
    Tendsto (fun N : ℕ ↦ Real.log (numToAccumulate (mixedLaw α p N) (e N) q) / N)
      atTop (𝓝 H₀) := by
  have hq₀ : 0 < q := (sum_nonneg fun i _ ↦ hα i).trans_lt hq₁
  have hm1 : ∀ N, ∑ w, mixedLaw α p N w = 1 := fun N ↦ by simp [sum_mixedLaw, hp1, hαsum]
  have hle1 : q ≤ 1 := hq₂.le.trans
    (hαsum ▸ sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ ↦ hα i)
  obtain ⟨k, hk⟩ : ∃ k : ℕ → ℕ, ∀ N, k N = numToAccumulate (mixedLaw α p N) (e N) q :=
    ⟨_, fun _ ↦ rfl⟩
  simp only [← hk]
  have hkle : ∀ N (s : Finset (Fin N → A)), q ≤ ∑ w ∈ s, mixedLaw α p N w → k N ≤ #s :=
    fun N s hs ↦ by
      rw [hk, numToAccumulate_eq_sInf_card _ (he N)]
      exact Nat.sInf_le ⟨s, rfl, hs⟩
  have hkmem : ∀ N, ∃ s : Finset (Fin N → A), #s = k N ∧ q ≤ ∑ w ∈ s, mixedLaw α p N w :=
    fun N ↦ by
      rw [hk, numToAccumulate_eq_sInf_card _ (he N)]
      exact Nat.sInf_mem (s := {k | ∃ s : Finset (Fin N → A), #s = k ∧
        q ≤ ∑ w ∈ s, mixedLaw α p N w}) ⟨_, univ, rfl, hle1.trans_eq (hm1 N).symm⟩
  have hkpos : ∀ N, (0 : ℝ) < k N := fun N ↦ by
    obtain ⟨s, hs, hqs⟩ := hkmem N
    rw [← hs, Nat.cast_pos, card_pos, ← ne_empty_iff_nonempty]
    rintro rfl
    simp only [sum_empty] at hqs
    exact hqs.not_gt hq₀
  refine tendsto_div_of_forall_bounds (fun δ hδ ↦ ⟨Real.log #U, ?_⟩) fun δ hδ ↦
    ⟨Real.log ((q - ∑ i ∈ V, α i) / 2), ?_⟩
  · have hUne : (0 : ℝ) < #U := by
      rw [Nat.cast_pos, card_pos, ← ne_empty_iff_nonempty]
      rintro rfl
      simp only [sum_empty] at hq₂
      exact hq₂.not_gt hq₀
    filter_upwards [eventually_exists_card_le_mixedLaw hα hp hp1 hH hδ hU hq₂] with N ⟨T, hT, hc⟩
    have hcard : (k N : ℝ) ≤ #U * Real.exp (N * (H₀ + δ)) :=
      (Nat.cast_le.2 (hkle N T hT)).trans hc
    have := Real.log_le_log (hkpos N) hcard
    rwa [Real.log_mul hUne.ne' (Real.exp_ne_zero _), Real.log_exp] at this
  · filter_upwards [eventually_forall_le_card_mixedLaw hα hαsum hp hp1 hH hδ hV hq₁] with N h
    obtain ⟨s, hs, hqs⟩ := hkmem N
    have h3 := h s hqs
    rw [hs] at h3
    have h4 := Real.log_le_log (by linarith) h3
    rw [Real.log_mul (hkpos N).ne' (Real.exp_ne_zero _), Real.log_exp] at h4
    linarith

/-- For a mixture of families of laws whose entropies per letter converge, the entropy per letter
tends to the mixture of the limits: the entropy of the mixture differs from the mixture of the
entropies by at most the entropy of the weights. -/
theorem tendsto_lawBlockEntropy_mixedLaw (hα : ∀ i, 0 ≤ α i) (hαsum : ∑ i, α i = 1)
    (hp : ∀ i N w, 0 ≤ p i N w) (hp1 : ∀ i N, ∑ w, p i N w = 1)
    (hH : ∀ i, Tendsto (lawBlockEntropy (p i)) atTop (𝓝 (H i))) :
    Tendsto (lawBlockEntropy (mixedLaw α p)) atTop (𝓝 (∑ i, α i * H i)) := by
  have hbd : ∀ N, ∑ i, α i * entropy (p i N) ≤ entropy (mixedLaw α p N) ∧
      entropy (mixedLaw α p N) ≤ ∑ i, α i * entropy (p i N) + entropy α := by
    intro N
    set j : ι × (Fin N → A) → ℝ := fun x ↦ α x.1 * p x.1 N x.2 with hj
    have hj0 : ∀ x, 0 ≤ j x := fun x ↦ mul_nonneg (hα _) (hp _ _ _)
    have h1 : marginalFst j = α := funext fun i ↦ by
      simp [marginalFst, hj, ← mul_sum, hp1]
    have h2 : marginalSnd j = mixedLaw α p N := rfl
    have hj1 : ∑ x, j x = 1 := by
      rw [Fintype.sum_prod_type]
      simp [hj, ← mul_sum, hp1, hαsum]
    have h3 : entropy j = ∑ i, α i * entropy (p i N) + entropy α := by
      simp only [entropy, hj, Fintype.sum_prod_type, Real.negMulLog_mul, sum_add_distrib,
        ← mul_sum, ← sum_mul, hp1, one_mul]
      ring
    have h4 := (entropy_le_entropy_marginalFst_add ⟨hj0, hj1⟩).1
    have h5 := condEntropy_nonneg (p := swapDist j) fun x ↦ hj0 _
    rw [condEntropy_eq_entropy_sub (p := swapDist j) fun x ↦ hj0 _, entropy_swapDist,
      marginalFst_swapDist, h2] at h5
    rw [h1, h2] at h4
    constructor <;> linarith
  have hlim : Tendsto (fun N ↦ ∑ i, α i * lawBlockEntropy (p i) N) atTop
      (𝓝 (∑ i, α i * H i)) := tendsto_finsetSum _ fun i _ ↦ (hH i).const_mul (α i)
  have hlim2 := hlim.add (tendsto_const_div_atTop_nhds_zero_nat (entropy α))
  rw [add_zero] at hlim2
  have heq : ∀ N : ℕ, ∑ i, α i * lawBlockEntropy (p i) N =
      (∑ i, α i * entropy (p i N)) / N := fun N ↦ by
    simp only [lawBlockEntropy, sum_div, mul_div_assoc]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim hlim2 (fun N ↦ ?_) fun N ↦ ?_
  · simp only [heq]
    exact div_le_div_of_nonneg_right (hbd N).1 (Nat.cast_nonneg _)
  · simp only [heq, ← add_div]
    exact div_le_div_of_nonneg_right (hbd N).2 (Nat.cast_nonneg _)

end Mixture

namespace IsEquipartitioned

variable {p : (N : ℕ) → (Fin N → A) → ℝ} {H : ℝ}

/-- **The number of probable sequences.** For `0 < q < 1`, the number of sequences of `N` letters
that must be taken, in order of decreasing probability, to accumulate the probability `q` grows like
`exp (N H)`. The bounds on the probability of a typical sequence bound this number on both sides. -/
theorem tendsto_log_numToAccumulate (hH : IsEquipartitioned p H) (hp : ∀ N w, 0 ≤ p N w)
    (hp1 : ∀ N, ∑ w, p N w = 1) {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (e : (N : ℕ) → Fin (Fintype.card (Fin N → A)) ≃ (Fin N → A))
    (he : ∀ N, Antitone (p N ∘ e N)) :
    Tendsto (fun N : ℕ ↦ Real.log (numToAccumulate (p N) (e N) q) / N) atTop (𝓝 H) := by
  have hm : mixedLaw (fun _ : Unit ↦ 1) (fun _ ↦ p) = p := by
    funext N w
    simp [mixedLaw]
  have h := tendsto_log_numToAccumulate_mixedLaw (α := fun _ : Unit ↦ 1) (p := fun _ ↦ p)
    (H := fun _ ↦ H) (H₀ := H) (q := q) (U := univ) (V := ∅) (by simp) (by simp) (fun _ ↦ hp)
    (fun _ ↦ hp1) (fun _ ↦ hH) (by simp) (by simp) (by simpa using hq₀) (by simpa using hq₁) e
    (by rwa [hm])
  rwa [hm] at h

/-- For an equipartitioned family, the entropy of a block per letter tends to `H`: the typical
sequences contribute `H` up to `δ`, and the others, of total probability `P`, at most
`P log |A| + 1 / N`. -/
theorem tendsto_lawBlockEntropy (hH : IsEquipartitioned p H) (hp : ∀ N w, 0 ≤ p N w)
    (hp1 : ∀ N, ∑ w, p N w = 1) : Tendsto (lawBlockEntropy p) atTop (𝓝 H) := by
  classical
  set P : ℝ → ℕ → ℝ := fun δ N ↦ ∑ w with w ∉ typicalSet p H δ N, p N w with hP
  have hlimP : ∀ δ > 0, Tendsto (P δ) atTop (𝓝 0) := fun δ hδ ↦ by
    simpa only [hP] using hH δ hδ
  have hsplit : ∀ δ N (f : (Fin N → A) → ℝ), ∑ w, f w =
      ∑ w ∈ typicalSet p H δ N, f w + ∑ w with w ∉ typicalSet p H δ N, f w := fun δ N f ↦ by
    rw [← sum_filter_add_sum_filter_not univ (· ∈ typicalSet p H δ N), filter_mem_eq_inter,
      univ_inter]
  have hle1 : ∀ N w, p N w ≤ 1 := fun N w ↦
    hp1 N ▸ single_le_sum (fun w _ ↦ hp N w) (mem_univ w)
  have hmass : ∀ δ N, ∑ w ∈ typicalSet p H δ N, p N w = 1 - P δ N := fun δ N ↦ by
    rw [← hp1 N, hsplit δ N (p N)]
    simp [hP]
  -- the contribution of the typical sequences
  have htyp : ∀ δ N, ∀ w ∈ typicalSet p H δ N,
      p N w * (H - δ) ≤ Real.negMulLog (p N w) / N ∧
        Real.negMulLog (p N w) / N ≤ p N w * (H + δ) := by
    intro δ N w hw
    obtain ⟨h0, h⟩ := mem_typicalSet.1 hw
    rw [Real.log_inv, abs_lt] at h
    have : Real.negMulLog (p N w) / N = p N w * (-Real.log (p N w) / N) := by
      rw [Real.negMulLog]; ring
    rw [this]
    constructor <;> refine mul_le_mul_of_nonneg_left ?_ h0.le <;> linarith [h.1, h.2]
  -- the contribution of the other sequences
  have hrest : ∀ δ N, ∑ w with w ∉ typicalSet p H δ N, Real.negMulLog (p N w) ≤
      P δ N * (N * Real.log (Fintype.card A)) + 1 := by
    intro δ N
    rcases isEmpty_or_nonempty (Fin N → A) with hE | hE
    · simp [hP]
    set M : ℝ := (Fintype.card (Fin N → A) : ℝ) with hM
    have hM0 : 0 < M := by rw [hM]; exact_mod_cast Fintype.card_pos
    have hlogM : Real.log M = N * Real.log (Fintype.card A) := by
      rw [hM, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
    have hpt : ∀ w, Real.negMulLog (p N w) ≤ p N w * Real.log M + 1 / M := by
      intro w
      rcases (hp N w).eq_or_lt with h | h
      · rw [← h]; simp [hM0.le]
      · have h1 := Real.one_sub_inv_le_log_of_pos (mul_pos h hM0)
        rw [Real.log_mul h.ne' hM0.ne'] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 h.le
        have h3 : p N w * (1 - (p N w * M)⁻¹) = p N w - 1 / M := by field_simp
        rw [h3] at h2
        rw [Real.negMulLog]
        nlinarith
    calc ∑ w with w ∉ typicalSet p H δ N, Real.negMulLog (p N w)
        ≤ ∑ w with w ∉ typicalSet p H δ N, (p N w * Real.log M + 1 / M) :=
          sum_le_sum fun w _ ↦ hpt w
      _ = P δ N * Real.log M + #{w | w ∉ typicalSet p H δ N} * (1 / M) := by
          rw [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          rw [hlogM]
          have : (#{w | w ∉ typicalSet p H δ N} : ℝ) ≤ M := by
            rw [hM]; exact_mod_cast card_le_univ _
          have : (#{w | w ∉ typicalSet p H δ N} : ℝ) * (1 / M) ≤ 1 := by
            rw [mul_one_div]; exact div_le_one_of_le₀ this hM0.le
          linarith
  have hneg : ∀ N w, 0 ≤ Real.negMulLog (p N w) := fun N w ↦
    Real.negMulLog_nonneg (hp N w) (hle1 N w)
  have hup : ∀ δ, ∀ N : ℕ, 0 < N → lawBlockEntropy p N ≤
      (1 - P δ N) * (H + δ) + (P δ N * Real.log (Fintype.card A) + 1 / N) := by
    intro δ N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [lawBlockEntropy, entropy, hsplit δ N, add_div, sum_div]
    refine add_le_add ?_ ?_
    · refine (sum_le_sum fun w hw ↦ (htyp δ N w hw).2).trans ?_
      rw [← sum_mul, hmass]
    · rw [div_le_iff₀ hN']
      refine (hrest δ N).trans (le_of_eq ?_)
      field_simp
  have hlo : ∀ δ, ∀ N : ℕ, (1 - P δ N) * (H - δ) ≤ lawBlockEntropy p N := by
    intro δ N
    rw [lawBlockEntropy, entropy, hsplit δ N, add_div, sum_div]
    refine le_add_of_le_of_nonneg ?_ (div_nonneg (sum_nonneg fun w _ ↦ hneg N w)
      (Nat.cast_nonneg _))
    refine le_trans ?_ (sum_le_sum fun w hw ↦ (htyp δ N w hw).1)
    rw [← sum_mul, hmass]
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · have hδ : 0 < (H - b) / 2 := by linarith
    have hl := ((hlimP _ hδ).const_sub 1).mul_const (H - (H - b) / 2)
    filter_upwards [(tendsto_order.1 hl).1 b (by linarith)] with N h
    exact h.trans_le (hlo _ N)
  · have hδ : 0 < (b - H) / 2 := by linarith
    have hl := (((hlimP _ hδ).const_sub 1).mul_const (H + (b - H) / 2)).add
      (((hlimP _ hδ).mul_const (Real.log (Fintype.card A))).add
        (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)))
    filter_upwards [eventually_gt_atTop 0, (tendsto_order.1 hl).2 b (by linarith)] with N hN h
    exact (hup _ N hN).trans_lt h

end IsEquipartitioned

end InformationTheory
