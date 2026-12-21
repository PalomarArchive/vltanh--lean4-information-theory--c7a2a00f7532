module

public import InformationTheory.Channels.MemorylessRandomCode
public import InformationTheory.ContinuousChannel.CodingMemoryless
public import Mathlib.MeasureTheory.Integral.Average

/-! # Codes for a memoryless channel from the division of the samples into cells

The coding theorem for memoryless channels with a continuous alphabet by the reduction to a
discrete channel of Shannon (1948). The spaces of the sample sent and of the sample received are
divided into finitely many cells, for which the rate is near the capacity. The cells taken as
distinct points are the letters of a discrete memoryless channel, and the probability that the cell
`i` is received as the cell `j` is the average of the probabilities of the cell `j` over the samples
of the cell `i`, with the input law.

For the discrete channel the messages are associated at random with blocks of input cells. With each
block of output cells goes the fan of its reasonable causes: about `exp (n H_y(x))` blocks among the
`exp (n H(x))` probable ones, so that another message lies in the fan with probability about
`exp (-n (H(x) - H_y(x)))`, and at a rate below `H(x) - H_y(x)` the average of the probability of
error over the codes tends to `0`.

The signals are drawn from the input law, and the receiver sees only the cells. The average over the
signals of the probability of error is then the average over the codes of the discrete channel: a
signal drawn in its cell is received in the cell `j` with the probability of the discrete channel.
So some choice of the signals has a small probability of error; it does so for at least half of the
messages, whose signals also satisfy the constraint.

## Main statements

* `InformationTheory.tendsto_average_codeError`: random association for the discrete channel.
* `InformationTheory.lintegral_cellError`: the average over the signals is the average over the
  codes between cells.
* `InformationTheory.eventually_exists_codewords_of_cells`: codes for a memoryless channel.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal

namespace InformationTheory

section Discrete

open Finset

variable {U V : Type*} [Fintype U] [Fintype V]

open Classical in
/-- The fan of an output block: its reasonable causes, the input blocks `x` of probability at most
`exp (-n (H(x) - δ))` whose probability when `y` is received is at least `exp (-n (H_y(x) + δ))`. -/
private noncomputable def cellFan (J : U × V → ℝ) (δ : ℝ) (n : ℕ) (y : Fin n → V) :
    Finset (Fin n → U) :=
  univ.filter fun x ↦ ∏ i, marginalFst J (x i) ≤ exp (-(n * (entropy (marginalFst J) - δ))) ∧
    exp (-(n * (condEntropy (swapDist J) + δ))) * ∏ i, marginalSnd J (y i) ≤ ∏ i, J (x i, y i) ∧
    0 < ∏ i, marginalSnd J (y i)

/-- The fan has at most `exp (n (H_y(x) + δ))` members, each of probability at most
`exp (-n (H(x) - δ))`. -/
private theorem sum_cellFan_le {J : U × V → ℝ} (hJ : ∀ a, 0 ≤ J a) (δ : ℝ) (n : ℕ)
    (y : Fin n → V) : ∑ x ∈ cellFan J δ n y, ∏ i, marginalFst J (x i) ≤
      exp (-(n * (mutualInfo J - 2 * δ))) := by
  set F := cellFan J δ n y with hF
  have hmem : ∀ x ∈ F, _ := fun x hx ↦ (mem_filter.1 hx).2
  have hcard : (#F : ℝ) ≤ exp (n * (condEntropy (swapDist J) + δ)) := by
    by_cases hq : 0 < ∏ i, marginalSnd J (y i)
    · have h1 : (#F : ℝ) * (exp (-(n * (condEntropy (swapDist J) + δ))) *
          ∏ i, marginalSnd J (y i)) ≤ ∏ i, marginalSnd J (y i) := by
        rw [← nsmul_eq_mul]
        calc _ ≤ ∑ x ∈ F, ∏ i, J (x i, y i) := card_nsmul_le_sum _ _ _ fun x hx ↦ (hmem x hx).2.1
          _ ≤ ∑ x : Fin n → U, ∏ i, J (x i, y i) :=
              sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ ↦
                prod_nonneg fun i _ ↦ hJ _
          _ = _ := sum_prod_apply fun i a ↦ J (a, y i)
      rw [← mul_assoc] at h1
      have h2 := le_of_mul_le_mul_right (h1.trans_eq (one_mul _).symm) hq
      rwa [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)] at h2
    · have : F = ∅ := eq_empty_of_forall_notMem fun x hx ↦ hq (hmem x hx).2.2
      rw [this]
      simpa using (exp_pos _).le
  calc _ ≤ #F * exp (-(n * (entropy (marginalFst J) - δ))) := by
        rw [← nsmul_eq_mul]
        exact sum_le_card_nsmul _ _ _ fun x hx ↦ (hmem x hx).1
    _ ≤ exp (n * (condEntropy (swapDist J) + δ)) *
          exp (-(n * (entropy (marginalFst J) - δ))) := by gcongr
    _ = _ := by
        rw [← exp_add, mutualInfo]
        congr 1
        ring

private theorem sum_mul_neg_log_marginalFst (J : U × V → ℝ) :
    ∑ a, J a * -log (marginalFst J a.1) = entropy (marginalFst J) := by
  rw [Fintype.sum_prod_type, entropy]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only
  rw [← sum_mul, negMulLog, marginalFst]
  ring

private theorem sum_mul_neg_log_div (J : U × V → ℝ) :
    ∑ a, J a * -log (J a / marginalSnd J a.2) = condEntropy (swapDist J) := by
  rw [condEntropy, marginalFst_swapDist, ← sum_neg_distrib]
  refine Fintype.sum_equiv (Equiv.prodComm U V) _ _ fun a ↦ ?_
  simp [swapDist]

open Classical in
/-- The probability that an input block is not in the fan of its output block, by the law of large
numbers for the letters of the two blocks. -/
private theorem sum_not_mem_cellFan_le {J : U × V → ℝ} (hJ : ∀ a, 0 ≤ J a) (hJ1 : ∑ a, J a = 1)
    {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℝ, ∀ n : ℕ, 0 < n →
      ∑ x : Fin n → U, ∑ y with x ∉ cellFan J δ n y, ∏ i, J (x i, y i) ≤ K / n := by
  classical
  set f₁ : U × V → ℝ := fun a ↦ -log (marginalFst J a.1) with hf₁
  set f₂ : U × V → ℝ := fun a ↦ -log (J a / marginalSnd J a.2) with hf₂
  set H := entropy (marginalFst J) with hH
  set E := condEntropy (swapDist J) with hE
  set V₁ := ∑ a, J a * (f₁ a - H) ^ 2
  set V₂ := ∑ a, J a * (f₂ a - E) ^ 2
  refine ⟨(V₁ + V₂) / δ ^ 2, fun n hn ↦ ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := sum_prod_law_deviation_le (ι := Fin n) (p := fun _ ↦ J) (fun _ ↦ hJ) (fun _ ↦ hJ1)
    (fun _ ↦ f₁) (m := fun _ ↦ H) (fun _ ↦ sum_mul_neg_log_marginalFst J) (V := V₁)
    (fun _ ↦ le_rfl) hδ
  have h2 := sum_prod_law_deviation_le (ι := Fin n) (p := fun _ ↦ J) (fun _ ↦ hJ) (fun _ ↦ hJ1)
    (fun _ ↦ f₂) (m := fun _ ↦ E) (fun _ ↦ sum_mul_neg_log_div J) (V := V₂)
    (fun _ ↦ le_rfl) hδ
  simp only [Fintype.card_fin, sum_const, card_univ, nsmul_eq_mul] at h1 h2
  rw [sum_filter] at h1 h2
  have h3 : ∑ x : Fin n → U, ∑ y with x ∉ cellFan J δ n y, ∏ i, J (x i, y i) =
      ∑ w : Fin n → U × V, if (fun i ↦ (w i).1) ∉ cellFan J δ n (fun i ↦ (w i).2) then
        ∏ i, J (w i) else 0 := by
    simp only [sum_filter]
    rw [← Fintype.sum_prod_type' (f := fun (x : Fin n → U) (y : Fin n → V) ↦
      if x ∉ cellFan J δ n y then ∏ i, J (x i, y i) else 0)]
    exact (Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ U) (fun _ ↦ V)) _ _
      fun w ↦ rfl).symm
  rw [h3]
  calc _ ≤ ∑ w : Fin n → U × V, ((if n * δ ≤ |∑ k, f₁ (w k) - n * H| then ∏ k, J (w k) else 0) +
        if n * δ ≤ |∑ k, f₂ (w k) - n * E| then ∏ k, J (w k) else 0) := by
        refine sum_le_sum fun w _ ↦ ?_
        have hnn : 0 ≤ ∏ k, J (w k) := prod_nonneg fun k _ ↦ hJ _
        rcases hnn.eq_or_lt with h0 | h0
        · simp [← h0]
        have hJk : ∀ k, 0 < J (w k) := fun k ↦
          (hJ _).lt_of_ne' (prod_ne_zero_iff.1 h0.ne' k (mem_univ k))
        have hpk : ∀ k, 0 < marginalFst J (w k).1 := fun k ↦ (hJk k).trans_le
          (single_le_sum (f := fun b ↦ J ((w k).1, b)) (fun b _ ↦ hJ _) (mem_univ (w k).2))
        have hqk : ∀ k, 0 < marginalSnd J (w k).2 := fun k ↦ (hJk k).trans_le
          (single_le_sum (f := fun a ↦ J (a, (w k).2)) (fun a _ ↦ hJ _) (mem_univ (w k).1))
        have hp : 0 < ∏ k, marginalFst J (w k).1 := prod_pos fun k _ ↦ hpk k
        have hq : 0 < ∏ k, marginalSnd J (w k).2 := prod_pos fun k _ ↦ hqk k
        have s1 : ∑ k, f₁ (w k) = -log (∏ k, marginalFst J (w k).1) := by
          rw [log_prod fun k _ ↦ (hpk k).ne', ← sum_neg_distrib]
        have s2 : ∑ k, f₂ (w k) = -log ((∏ k, J (w k)) / ∏ k, marginalSnd J (w k).2) := by
          rw [← prod_div_distrib, log_prod fun k _ ↦ (div_pos (hJk k) (hqk k)).ne',
            ← sum_neg_distrib]
        have r1 : (0 : ℝ) ≤ if n * δ ≤ |∑ k, f₁ (w k) - n * H| then ∏ k, J (w k) else 0 := by
          split_ifs <;> simp [hnn]
        have r2 : (0 : ℝ) ≤ if n * δ ≤ |∑ k, f₂ (w k) - n * E| then ∏ k, J (w k) else 0 := by
          split_ifs <;> simp [hnn]
        by_cases hF : (fun i ↦ (w i).1) ∈ cellFan J δ n (fun i ↦ (w i).2)
        · rw [ite_eq_right (not_not.2 hF)]
          exact add_nonneg r1 r2
        rw [ite_eq_left hF]
        by_cases c1 : ∏ k, marginalFst J (w k).1 ≤ exp (-(n * (H - δ)))
        · have c2 : (∏ k, J (w k)) < exp (-(n * (E + δ))) * ∏ k, marginalSnd J (w k).2 := by
            by_contra hcon
            exact hF (mem_filter.2 ⟨mem_univ _, c1, not_lt.1 hcon, hq⟩)
          rw [← div_lt_iff₀ hq, ← log_lt_iff_lt_exp (div_pos h0 hq)] at c2
          have : n * δ ≤ |∑ k, f₂ (w k) - n * E| := by
            rw [s2]
            exact le_abs.2 (Or.inl (by linarith))
          rw [ite_eq_left (c := n * δ ≤ |∑ k, f₂ (w k) - n * E|) this]
          linarith
        · rw [not_le, ← lt_log_iff_exp_lt hp] at c1
          have : n * δ ≤ |∑ k, f₁ (w k) - n * H| := by
            rw [s1]
            exact le_abs.2 (Or.inr (by linarith))
          rw [ite_eq_left (c := n * δ ≤ |∑ k, f₁ (w k) - n * H|) this]
          linarith
    _ ≤ V₁ / (n * δ ^ 2) + V₂ / (n * δ ^ 2) := by
        rw [sum_add_distrib]
        exact add_le_add h1 h2
    _ = _ := by field_simp

/-- **Random association of messages and input blocks for a discrete memoryless channel** (Shannon
1948). For a law `p` of the input letters and the probabilities `W` of the channel, of joint law
`J`, and a rate `R` below `H(x) - H_y(x)`, the average of the probability of error over the codes of
`⌈exp (n R)⌉` blocks chosen independently with the law of independent letters tends to `0`. -/
theorem tendsto_average_codeError {J : U × V → ℝ} (hJ : ∀ a, 0 ≤ J a) (hJ1 : ∑ a, J a = 1)
    {W : U → V → ℝ} (hW : ∀ x y, 0 ≤ W x y) (hW1 : ∀ x, ∑ y, W x y = 1)
    (hJW : ∀ x y, J (x, y) = marginalFst J x * W x y) {R : ℝ} (hR : R < mutualInfo J) :
    Tendsto (fun n : ℕ ↦ ∑ c : Fin ⌈exp (n * R)⌉₊ → Fin n → U,
      (∏ m, ∏ i, marginalFst J (c m i)) *
        codeError (fun (x : Fin n → U) (y : Fin n → V) ↦ ∏ i, W (x i) (y i)) c) atTop (𝓝 0) := by
  classical
  set δ := (mutualInfo J - R) / 4 with hδdef
  have hδ : 0 < δ := by simp only [hδdef]; linarith
  obtain ⟨K, hK⟩ := sum_not_mem_cellFan_le hJ hJ1 hδ
  have hp0 : ∀ x, 0 ≤ marginalFst J x := fun x ↦ sum_nonneg fun y _ ↦ hJ _
  have hp1 : ∑ x, marginalFst J x = 1 := by
    rw [← hJ1, Fintype.sum_prod_type]; rfl
  have hμ₀ : ∀ {n : ℕ} (x : Fin n → U), 0 ≤ ∏ i, marginalFst J (x i) := fun x ↦
    prod_nonneg fun i _ ↦ hp0 _
  have hWn₀ : ∀ {n : ℕ} (x : Fin n → U) (y : Fin n → V), 0 ≤ ∏ i, W (x i) (y i) := fun x y ↦
    prod_nonneg fun i _ ↦ hW _ _
  have hWn₁ : ∀ {n : ℕ} (x : Fin n → U), ∑ y : Fin n → V, ∏ i, W (x i) (y i) = 1 := fun x ↦
    sum_prod_law fun i ↦ hW1 (x i)
  have hlim : Tendsto (fun n : ℕ ↦ K / n + exp (-(2 * δ * n))) atTop (𝓝 (0 + 0)) :=
    (tendsto_const_div_atTop_nhds_zero_nat K).add (tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)))
  rw [add_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun n ↦ sum_nonneg fun c _ ↦
    mul_nonneg (prod_nonneg fun m _ ↦ hμ₀ _) (codeError_nonneg hWn₀ hWn₁ c)) ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hM : 0 < ⌈exp (n * R)⌉₊ := Nat.ceil_pos.2 (exp_pos _)
  have h := sum_law_mul_codeError_le hWn₀ hWn₁ hμ₀ (sum_prod_law fun _ : Fin n ↦ hp1)
    (cellFan J δ n) (sum_cellFan_le hJ δ n) hM
  have hfirst : ∑ x : Fin n → U, (∏ i, marginalFst J (x i)) *
      ∑ y with x ∉ cellFan J δ n y, ∏ i, W (x i) (y i) ≤ K / n := by
    refine le_trans (le_of_eq ?_) (hK n hn)
    refine sum_congr rfl fun x _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ ↦ (hJW _ _).symm
  have hsecond : ((⌈exp (n * R)⌉₊ : ℝ) - 1) * exp (-(n * (mutualInfo J - 2 * δ))) ≤
      exp (-(2 * δ * n)) := by
    have h1 := (Nat.ceil_lt_add_one (exp_pos (n * R)).le).le
    calc _ ≤ exp (n * R) * exp (-(n * (mutualInfo J - 2 * δ))) :=
          mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
      _ = _ := by
          rw [← exp_add]
          congr 1
          simp only [hδdef]
          ring
  refine le_trans (le_of_eq ?_) (h.trans (add_le_add (le_trans (le_of_eq ?_) hfirst) hsecond))
  · exact sum_congr rfl fun c _ ↦ by congr!
  · exact sum_congr rfl fun c _ ↦ by congr!

end Discrete

section Signals

/-- The receiver that sees the output cell `b` and selects the most probable cause among the input
cells `c m`. -/
theorem exists_cellDecoder {A B : Type*} {M : ℕ} (w : A → B → ℝ) (hM : 0 < M) (c : Fin M → A) :
    ∃ φ : B → Fin M, ∀ b, w (c (φ b)) b = ⨆ m, w (c m) b := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  choose φ hφ using fun b ↦ exists_eq_ciSup_of_finite (f := fun m ↦ w (c m) b)
  exact ⟨φ, hφ⟩

variable {X Y A B : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype A] [Fintype B]
  [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B] [MeasurableSingletonClass B]
  {M : ℕ}

open Classical in
/-- **The average over the signals is the average over the codes between cells.** The signals
`x m` are drawn independently with the law `ν`, `f` and `g` give the cells of a signal sent and of a
signal received, `p` is the law of the input cell and `w a b` the probability that a signal drawn in
the cell `a` is received in the cell `b`. For the code of the cells of the signals, decoded by the
most probable cause between cells, the average of the sum of the probabilities of error of the
messages is `M` times the average of `codeError w`. -/
theorem lintegral_cellError (ν : Measure X) [IsProbabilityMeasure ν] (κ : Kernel X Y)
    [IsMarkovKernel κ] {f : X → A} (hf : Measurable f) {g : Y → B} (hg : Measurable g)
    {p : A → ℝ} (hp : ∀ a, 0 ≤ p a) (hpν : ∀ a, ν (f ⁻¹' {a}) = ENNReal.ofReal (p a))
    {w : A → B → ℝ} (hw : ∀ a b, 0 ≤ w a b) (hw1 : ∀ a, ∑ b, w a b = 1)
    (hJ : ∀ a b, (ν ⊗ₘ κ) ((f ⁻¹' {a}) ×ˢ (g ⁻¹' {b})) = ENNReal.ofReal (p a * w a b))
    (hM : 0 < M) {φ : (Fin M → A) → B → Fin M}
    (hφ : ∀ (c : Fin M → A) b, w (c (φ c b)) b = ⨆ m, w (c m) b) :
    Measurable (fun x : Fin M → X ↦ ∑ m, κ (x m) {y | φ (f ∘ x) (g y) ≠ m}) ∧
      ∫⁻ x, ∑ m, κ (x m) {y | φ (f ∘ x) (g y) ≠ m} ∂Measure.pi (fun _ : Fin M ↦ ν) =
        ENNReal.ofReal (M * ∑ c : Fin M → A, (∏ m, p (c m)) * codeError w c) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hEm : ∀ c m, MeasurableSet {y | φ c (g y) ≠ m} := fun c m ↦
    hg (.of_discrete (s := {b | φ c b ≠ m}))
  -- the factors of the integrand when the cells of the signals are `c`
  set h : (Fin M → A) → Fin M → Fin M → X → ℝ≥0∞ := fun c m m' x ↦
    (f ⁻¹' {c m'}).indicator (fun x ↦ if m' = m then κ x {y | φ c (g y) ≠ m} else 1) x with hh
  have hhm : ∀ c m m', Measurable (h c m m') := by
    intro c m m'
    refine Measurable.indicator ?_ (hf (measurableSet_singleton _))
    by_cases hmm : m' = m
    · simpa [hmm] using κ.measurable_coe (hEm c m)
    · simp [hmm]
  have hprod : ∀ c m (x : Fin M → X), ∏ m', h c m m' (x m') =
      if c = f ∘ x then κ (x m) {y | φ c (g y) ≠ m} else 0 := by
    intro c m x
    by_cases hc : c = f ∘ x
    · rw [ite_eq_left hc]
      have : ∀ m', h c m m' (x m') = if m' = m then κ (x m) {y | φ c (g y) ≠ m} else 1 := by
        intro m'
        have hmem : x m' ∈ f ⁻¹' {c m'} := by simp [hc]
        simp only [hh, Set.indicator_of_mem hmem]
        by_cases hmm : m' = m
        · simp [hmm]
        · simp [hmm]
      simp [this]
    · rw [ite_eq_right hc]
      obtain ⟨m', hm'⟩ : ∃ m', c m' ≠ f (x m') := by
        by_contra! hall
        exact hc (funext hall)
      refine Finset.prod_eq_zero (Finset.mem_univ m') (Set.indicator_of_notMem ?_ _)
      exact fun hx ↦ hm' (Set.mem_singleton_iff.1 hx).symm
  have hT : (fun x : Fin M → X ↦ ∑ m, κ (x m) {y | φ (f ∘ x) (g y) ≠ m}) =
      fun x ↦ ∑ m, ∑ c : Fin M → A, ∏ m', h c m m' (x m') := by
    funext x
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [hprod]
    rw [Finset.sum_ite_eq' Finset.univ (f ∘ x)]
    simp
  have hterm : ∀ c m, Measurable fun x : Fin M → X ↦ ∏ m', h c m m' (x m') := fun c m ↦
    Finset.measurable_prod _ fun m' _ ↦ (hhm c m m').comp (measurable_pi_apply m')
  have hcm : ∀ m, Measurable fun x : Fin M → X ↦ ∑ c : Fin M → A, ∏ m', h c m m' (x m') :=
    fun m ↦ Finset.measurable_sum _ fun c _ ↦ hterm c m
  -- a signal drawn in the cell `a` is received in a set of cells with the probability between cells
  have hcell : ∀ (a : A) (E : Finset B), ∫⁻ x in f ⁻¹' {a}, κ x (g ⁻¹' E) ∂ν =
      ENNReal.ofReal (p a * ∑ b ∈ E, w a b) := by
    intro a E
    have hg' : ∀ b, MeasurableSet (g ⁻¹' {b}) := fun b ↦ hg (measurableSet_singleton b)
    have h1 : ∀ x, κ x (g ⁻¹' E) = ∑ b ∈ E, κ x (g ⁻¹' {b}) := by
      intro x
      rw [← measure_biUnion_finset _ fun b _ ↦ hg' b]
      · congr 1
        ext y; simp
      · intro b _ b' _ hbb
        exact Set.disjoint_left.2 fun y hy hy' ↦ hbb (hy.symm.trans hy')
    simp only [h1]
    rw [lintegral_finsetSum _ fun b _ ↦ κ.measurable_coe (hg' b), Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg fun b _ ↦ mul_nonneg (hp a) (hw a b)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← hJ, Measure.compProd_apply_prod (hf (measurableSet_singleton a)) (hg' b)]
  have hint : ∀ c m, ∫⁻ x, ∏ m', h c m m' (x m') ∂Measure.pi (fun _ : Fin M ↦ ν) =
      ENNReal.ofReal ((∏ m', p (c m')) * ∑ b with φ c b ≠ m, w (c m) b) := by
    intro c m
    rw [lintegral_pi_prod_eval (fun _ : Fin M ↦ ν) (hhm c m)]
    have hfac : ∀ m', ∫⁻ x, h c m m' x ∂ν =
        ENNReal.ofReal (p (c m') * if m' = m then ∑ b with φ c b ≠ m, w (c m) b else 1) := by
      intro m'
      simp only [hh]
      rw [lintegral_indicator (hf (measurableSet_singleton _))]
      by_cases hmm : m' = m
      · subst hmm
        simp only [ite_true]
        rw [← hcell]
        refine lintegral_congr fun x ↦ ?_
        congr 1
        ext y; simp
      · simp [hmm, hpν]
    simp only [hfac]
    rw [← ENNReal.ofReal_prod_of_nonneg fun m' _ ↦ mul_nonneg (hp _) (by
      split_ifs
      exacts [Finset.sum_nonneg fun b _ ↦ hw _ _, zero_le_one]), Finset.prod_mul_distrib]
    simp
  refine ⟨hT ▸ Finset.measurable_sum _ fun m _ ↦ hcm m, ?_⟩
  rw [hT, lintegral_finsetSum _ fun m _ ↦ hcm m]
  simp only [lintegral_finsetSum _ fun c _ ↦ hterm c _, hint]
  have hnn : ∀ c : Fin M → A, 0 ≤ ∏ m, p (c m) := fun c ↦ Finset.prod_nonneg fun m _ ↦ hp _
  have hnn' : ∀ c m, 0 ≤ (∏ m', p (c m')) * ∑ b with φ c b ≠ m, w (c m) b := fun c m ↦
    mul_nonneg (hnn c) (Finset.sum_nonneg fun b _ ↦ hw _ _)
  simp only [← ENNReal.ofReal_sum_of_nonneg fun c _ ↦ hnn' c _]
  rw [← ENNReal.ofReal_sum_of_nonneg fun m _ ↦ Finset.sum_nonneg fun c _ ↦ hnn' c m]
  congr 1
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Finset.mul_sum]
  -- the frequency of errors of the most probable cause is `codeError`
  have herr : ∑ m, ∑ b with φ c b ≠ m, w (c m) b = M * codeError w c := by
    have h1 : ∀ m, ∑ b with φ c b ≠ m, w (c m) b = 1 - ∑ b, if φ c b = m then w (c m) b else 0 := by
      intro m
      rw [← hw1 (c m), Finset.sum_filter, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ ↦ by by_cases hb : φ c b = m <;> simp [hb]
    simp only [h1]
    rw [Finset.sum_sub_distrib, Finset.sum_comm, codeError]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, hφ]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp
  rw [herr]
  ring

/-- **Signals from a good average between cells.** If the average of the probability of error of the
codes between cells is at most `η`, and a signal drawn with the law `ν` is not in `G` with
probability at most `η`, with `4 η < 1`, there are signals in `G` for at least half of the `M`
messages, with disjoint decoding sets and error probabilities at most `4 η`. -/
theorem exists_codewords_of_average_le (ν : Measure X) [IsProbabilityMeasure ν] (κ : Kernel X Y)
    [IsMarkovKernel κ] {f : X → A} (hf : Measurable f) {g : Y → B} (hg : Measurable g)
    {p : A → ℝ} (hp : ∀ a, 0 ≤ p a) (hpν : ∀ a, ν (f ⁻¹' {a}) = ENNReal.ofReal (p a))
    {w : A → B → ℝ} (hw : ∀ a b, 0 ≤ w a b) (hw1 : ∀ a, ∑ b, w a b = 1)
    (hJ : ∀ a b, (ν ⊗ₘ κ) ((f ⁻¹' {a}) ×ˢ (g ⁻¹' {b})) = ENNReal.ofReal (p a * w a b))
    (hM : 0 < M) {G : Set X} (hG : MeasurableSet G) {η : ℝ} (hη : 0 < η) (hη1 : 4 * η < 1)
    (havg : ∑ c : Fin M → A, (∏ m, p (c m)) * codeError w c ≤ η)
    (hGν : ν Gᶜ ≤ ENNReal.ofReal η) :
    ∃ (M' : ℕ) (x : Fin M' → X) (D : Fin M' → Set Y), (M : ℝ) / 2 ≤ M' ∧
      (∀ m, MeasurableSet (D m)) ∧ Pairwise (Function.onFun Disjoint D) ∧ (∀ m, x m ∈ G) ∧
      ∀ m, κ (x m) (D m)ᶜ ≤ ENNReal.ofReal (4 * η) := by
  classical
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  choose φ hφ using exists_cellDecoder w hM
  obtain ⟨hTm, hTint⟩ := lintegral_cellError ν κ hf hg hp hpν hw hw1 hJ hM hφ
  set bad : X → ℝ≥0∞ := Gᶜ.indicator fun _ ↦ 1 with hbad
  have hbadm : Measurable bad := measurable_const.indicator hG.compl
  have hbadm' : ∀ m : Fin M, Measurable fun x : Fin M → X ↦ bad (x m) := fun m ↦
    hbadm.comp (measurable_pi_apply m)
  -- the average of the errors and of the signals outside `G`
  have hint : ∫⁻ x, (∑ m, κ (x m) {y | φ (f ∘ x) (g y) ≠ m} + ∑ m, bad (x m))
      ∂Measure.pi (fun _ : Fin M ↦ ν) ≤ ENNReal.ofReal (2 * η * M) := by
    rw [lintegral_add_left hTm, hTint, lintegral_finsetSum _ fun m _ ↦ hbadm' m]
    have h1 : ∀ m : Fin M, ∫⁻ x, bad (x m) ∂Measure.pi (fun _ : Fin M ↦ ν) ≤ ENNReal.ofReal η := by
      intro m
      have h2 := (measurePreserving_eval (fun _ : Fin M ↦ ν) m).lintegral_comp hbadm
      refine le_trans (le_of_eq h2) ?_
      rw [hbad, lintegral_indicator hG.compl]
      simpa using hGν
    calc _ ≤ ENNReal.ofReal (M * η) + ∑ _m : Fin M, ENNReal.ofReal η := by
          gcongr with m _
          exact h1 m
      _ = ENNReal.ofReal (M * η) + ENNReal.ofReal (M * η) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul hM'.le, ENNReal.ofReal_natCast]
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  -- some choice of the signals is as good as the average
  obtain ⟨x, hx⟩ := exists_le_lintegral
    (hTm.add (Finset.measurable_sum _ fun m _ ↦ hbadm' m)).aemeasurable
    (μ := Measure.pi fun _ : Fin M ↦ ν)
  have hx := hx.trans hint
  simp only [Pi.add_apply] at hx
  set t : Fin M → ℝ≥0∞ := fun m ↦ κ (x m) {y | φ (f ∘ x) (g y) ≠ m} + bad (x m) with ht
  have hsum : ∑ m, t m ≤ ENNReal.ofReal (2 * η * M) := by
    simp only [ht, Finset.sum_add_distrib]
    exact hx
  -- at least half of the messages have less than twice the average
  set S := Finset.univ.filter fun m ↦ t m ≤ ENNReal.ofReal (4 * η) with hS
  have hcard : (M : ℝ) / 2 ≤ S.card := by
    have h1 : ((Finset.univ.filter fun m ↦ ¬ t m ≤ ENNReal.ofReal (4 * η)).card : ℝ≥0∞) *
        ENNReal.ofReal (4 * η) ≤ ENNReal.ofReal (2 * η * M) := by
      refine le_trans ?_ hsum
      rw [← nsmul_eq_mul]
      refine (Finset.card_nsmul_le_sum _ t _ fun m hm ↦ ?_).trans
        (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
      exact (not_le.1 (Finset.mem_filter.1 hm).2).le
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    have h2 : (S.card : ℝ) + (Finset.univ.filter fun m ↦ ¬ t m ≤ ENNReal.ofReal (4 * η)).card =
        M := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M)))
        fun m ↦ t m ≤ ENNReal.ofReal (4 * η)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    have h3 : ((Finset.univ.filter fun m ↦ ¬ t m ≤ ENNReal.ofReal (4 * η)).card : ℝ) ≤ M / 2 := by
      refine le_of_mul_le_mul_right (h1.trans_eq ?_) (by positivity : 0 < 4 * η)
      ring
    linarith
  have hgood : ∀ i, t (S.orderEmbOfFin rfl i) ≤ ENNReal.ofReal (4 * η) := fun i ↦
    (Finset.mem_filter.1 (S.orderEmbOfFin_mem rfl i)).2
  refine ⟨S.card, fun i ↦ x (S.orderEmbOfFin rfl i),
    fun i ↦ {y | φ (f ∘ x) (g y) = S.orderEmbOfFin rfl i}, hcard, fun i ↦ ?_, fun i j hij ↦ ?_,
    fun i ↦ ?_, fun i ↦ ?_⟩
  · exact hg (.of_discrete (s := {b | φ (f ∘ x) b = S.orderEmbOfFin rfl i}))
  · exact Set.disjoint_left.2 fun y hy hy' ↦
      hij ((S.orderEmbOfFin rfl).injective (hy.symm.trans hy'))
  · by_contra hcon
    have h1 : bad (x (S.orderEmbOfFin rfl i)) = 1 := Set.indicator_of_mem hcon _
    have h2 := (le_add_self.trans (hgood i) : bad (x (S.orderEmbOfFin rfl i)) ≤ _)
    rw [h1, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    linarith
  · exact le_self_add.trans (hgood i)

end Signals

section Memoryless

variable {κ₁ : Kernel ℝ ℝ} [IsMarkovKernel κ₁]
  {κ : (n : ℕ) → Kernel (Fin n → ℝ) (Fin n → ℝ)} [∀ n, IsMarkovKernel (κ n)]

/-- The probabilities of the cells of a block of independent pairs are the products of those of the
cells of a sample. -/
private theorem compProd_pi_cells {n : ℕ} (hκ : IsMemorylessKernel κ₁ (κ n)) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {k l : ℕ} {f : ℝ → Fin k} (hf : Measurable f) {g : ℝ → Fin l}
    (hg : Measurable g) (a : Fin n → Fin k) (b : Fin n → Fin l) :
    (Measure.pi (fun _ : Fin n ↦ μ) ⊗ₘ κ n)
        (((fun x : Fin n → ℝ ↦ fun i ↦ f (x i)) ⁻¹' {a}) ×ˢ
          ((fun y : Fin n → ℝ ↦ fun i ↦ g (y i)) ⁻¹' {b})) =
      ENNReal.ofReal (∏ i, cellDist (μ ⊗ₘ κ₁) f g (a i, b i)) := by
  have hfn : Measurable fun x : Fin n → ℝ ↦ fun i ↦ f (x i) := by fun_prop
  have hgn : Measurable fun y : Fin n → ℝ ↦ fun i ↦ g (y i) := by fun_prop
  rw [map_pi_compProd_eq (fun _ ↦ μ) (fun _ ↦ κ₁) hκ, Measure.map_apply (by fun_prop)
    ((hfn (measurableSet_singleton a)).prod (hgn (measurableSet_singleton b)))]
  have h : (fun z : Fin n → ℝ × ℝ ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2)) ⁻¹'
      (((fun x : Fin n → ℝ ↦ fun i ↦ f (x i)) ⁻¹' {a}) ×ˢ
        ((fun y : Fin n → ℝ ↦ fun i ↦ g (y i)) ⁻¹' {b})) =
      Set.univ.pi fun i ↦ (f ⁻¹' {a i}) ×ˢ (g ⁻¹' {b i}) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, funext_iff, Set.mem_pi,
      Set.mem_univ, true_implies]
    exact forall_and.symm
  rw [h, Measure.pi_pi, ENNReal.ofReal_prod_of_nonneg
    (f := fun i ↦ cellDist (μ ⊗ₘ κ₁) f g (a i, b i)) fun i _ ↦ measureReal_nonneg]
  exact Finset.prod_congr rfl fun i _ ↦ (ofReal_measureReal (measure_ne_top _ _)).symm

/-- **The coding theorem for memoryless channels, by the division into cells** (Shannon 1948). For a
memoryless channel and a rate `r` per sample below the capacity under the cost `b(x) ≤ β`, and
`ε > 0`, for all large `n` there are at least `exp (n r) / 2` blocks of `n` samples of cost at most
`n β`, with disjoint decoding sets that are unions of cells and error probabilities at most `ε`. -/
theorem eventually_exists_codewords_of_cells (hκ : ∀ n, IsMemorylessKernel κ₁ (κ n)) {b : ℝ → ℝ}
    (hb : Measurable b) {β r : ℝ} (hr0 : 0 ≤ r)
    (hr : ENNReal.ofReal r < channelCapacity κ₁ (costConstraint b β)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ (M : ℕ) (x : Fin M → Fin n → ℝ) (D : Fin M → Set (Fin n → ℝ)),
      exp (n * r) / 2 ≤ M ∧ (∀ m, MeasurableSet (D m)) ∧ Pairwise (Function.onFun Disjoint D) ∧
      (∀ m, ∑ i, b (x m i) ≤ n * β) ∧ ∀ m, κ n (x m) (D m)ᶜ ≤ ENNReal.ofReal ε := by
  classical
  obtain ⟨μ, hμ, hI, hcost⟩ := exists_input_law_of_lt_channelCapacity κ₁ hb hr
  have hprob : IsProbabilityMeasure μ := hμ.1
  -- the division into cells
  rw [← iSupPartitionMutualInfo_eq, iSupPartitionMutualInfo] at hI
  simp only [lt_iSup_iff] at hI
  obtain ⟨k, l, f, g, hf, hg, hI⟩ := hI
  have hI' : r < partitionMutualInfo (μ ⊗ₘ κ₁) f g :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr0).1 hI
  set J := cellDist (μ ⊗ₘ κ₁) f g with hJdef
  have hJ : ∀ a, 0 ≤ J a := fun a ↦ measureReal_nonneg
  have hcells : ∀ i, MeasurableSet (f ⁻¹' {i}) := fun i ↦ hf (measurableSet_singleton i)
  have hcells' : ∀ j, MeasurableSet (g ⁻¹' {j}) := fun j ↦ hg (measurableSet_singleton j)
  have hfst : ∀ i, marginalFst J i = μ.real (f ⁻¹' {i}) := by
    intro i
    have h1 : (μ ⊗ₘ κ₁).real ((f ⁻¹' {i}) ×ˢ Set.univ) = μ.real (f ⁻¹' {i}) := by
      rw [measureReal_def, Measure.compProd_apply_prod (hcells i) .univ]
      simp [measureReal_def]
    rw [← h1, marginalFst]
    simp only [hJdef, cellDist]
    rw [← measureReal_biUnion_finset]
    · congr 1
      ext z; simp
    · intro j _ j' _ hjj
      exact Set.disjoint_left.2 fun z hz hz' ↦ hjj (hz.2.symm.trans hz'.2)
    · exact fun j _ ↦ (hcells i).prod (hcells' j)
  have hp1 : ∑ i, marginalFst J i = 1 := by
    simp only [hfst]
    rw [← measureReal_biUnion_finset]
    · have : ⋃ i ∈ (Finset.univ : Finset (Fin k)), f ⁻¹' {i} = Set.univ := by ext z; simp
      rw [this, probReal_univ]
    · intro j _ j' _ hjj
      exact Set.disjoint_left.2 fun z hz hz' ↦ hjj (hz.symm.trans hz')
    · exact fun j _ ↦ hcells j
  have hJ1 : ∑ a, J a = 1 := by rw [← hp1, Fintype.sum_prod_type]; rfl
  have hp0 : ∀ i, 0 ≤ marginalFst J i := fun i ↦ Finset.sum_nonneg fun j _ ↦ hJ _
  -- the discrete channel between the cells
  set W : Fin k → Fin l → ℝ := fun i j ↦
    if marginalFst J i = 0 then marginalSnd J j else J (i, j) / marginalFst J i with hW
  have hW0 : ∀ i j, 0 ≤ W i j := by
    intro i j
    simp only [hW]
    split_ifs
    exacts [Finset.sum_nonneg fun i _ ↦ hJ _, div_nonneg (hJ _) (hp0 i)]
  have hW1 : ∀ i, ∑ j, W i j = 1 := by
    intro i
    by_cases h : marginalFst J i = 0
    · simp only [hW, h, ite_true]
      rw [← hJ1, Fintype.sum_prod_type_right]
      rfl
    · simp only [hW, h, ite_false]
      rw [← Finset.sum_div]
      exact div_self h
  have hJW : ∀ i j, J (i, j) = marginalFst J i * W i j := by
    intro i j
    by_cases h : marginalFst J i = 0
    · rw [h, zero_mul]
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hJ (i, j)).1 h j (Finset.mem_univ j)
    · simp only [hW, h, ite_false]
      field_simp
  -- the proof of the discrete case
  have hdisc := tendsto_average_codeError hJ hJ1 hW0 hW1 hJW (R := r) hI'
  set η := min ε (1 / 2) / 4 with hη
  have hη0 : 0 < η := by positivity
  have hη1 : 4 * η < 1 := by
    have := min_le_right ε (1 / 2)
    simp only [hη]; linarith
  have hηε : 4 * η ≤ ε := by
    have := min_le_left ε (1 / 2)
    simp only [hη]; linarith
  filter_upwards [hdisc.eventually_lt_const hη0,
    hcost.eventually_lt_const (ENNReal.ofReal_pos.2 hη0)] with n h1 h2
  have hbn : MeasurableSet {x : Fin n → ℝ | ∑ i, b (x i) ≤ n * β} :=
    measurableSet_le (Finset.measurable_sum _ fun i _ ↦ hb.comp (measurable_pi_apply i))
      measurable_const
  obtain ⟨M', x, D, h3, h4, h5, h6, h7⟩ := exists_codewords_of_average_le
    (Measure.pi fun _ : Fin n ↦ μ) (κ n)
    (f := fun x : Fin n → ℝ ↦ fun i ↦ f (x i)) (by fun_prop)
    (g := fun y : Fin n → ℝ ↦ fun i ↦ g (y i)) (by fun_prop)
    (p := fun a ↦ ∏ i, marginalFst J (a i)) (fun a ↦ Finset.prod_nonneg fun i _ ↦ hp0 _)
    (fun a ↦ by
      have h : (fun x : Fin n → ℝ ↦ fun i ↦ f (x i)) ⁻¹' {a} =
          Set.univ.pi fun i ↦ f ⁻¹' {a i} := by
        ext x; simp [funext_iff]
      rw [h, Measure.pi_pi, ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hp0 _]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [hfst, ofReal_measureReal])
    (w := fun a b ↦ ∏ i, W (a i) (b i)) (fun a b ↦ Finset.prod_nonneg fun i _ ↦ hW0 _ _)
    (fun a ↦ sum_prod_law fun i ↦ hW1 (a i))
    (fun a b ↦ by
      rw [compProd_pi_cells (hκ n) μ hf hg a b, ← Finset.prod_mul_distrib]
      congr 1
      exact Finset.prod_congr rfl fun i _ ↦ hJW _ _)
    (M := ⌈exp (n * r)⌉₊) (Nat.ceil_pos.2 (exp_pos _)) hbn hη0 hη1 h1.le h2.le
  refine ⟨M', x, D, le_trans ?_ h3, h4, h5, h6, fun m ↦ (h7 m).trans
    (ENNReal.ofReal_le_ofReal hηε)⟩
  gcongr
  exact Nat.le_ceil _

end Memoryless

end InformationTheory
