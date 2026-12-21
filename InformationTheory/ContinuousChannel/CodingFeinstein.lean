module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Feinstein's lemma

For a channel `κ` and an input law `μ` with output law `κ ∘ₘ μ`, let `B` be a set of pairs
`(x, y)` such that each section `B_x` has probability at most `g` under the output law. As long
as `μ Aᶜ + (μ ⊗ₘ κ) Bᶜ + M g < ε`, there are `M` codewords in `A` with disjoint decoding sets
and error probabilities at most `ε`: the codewords are chosen one after the other, the decoding set
of a codeword being its section of `B` less the decoding sets already chosen, and the choice cannot
stop before `M` codewords (Feinstein 1954). With `B` the pairs of information density above `γ` one
may take `g = exp (-γ)`.

## Main statements

* `InformationTheory.exists_codewords_of_testSet`: Feinstein's lemma.
* `InformationTheory.ae_comp_section_llr_le`: the sections of large information density.
* `InformationTheory.eventually_exists_codewords_of_testSet`: codes on the blocks of `⌊2WT⌋`
  samples.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal

namespace InformationTheory

section Feinstein

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Feinstein's lemma** (Feinstein 1954), for a set `B` of pairs whose sections have probability
at most `g` under the output law. -/
theorem exists_codewords_of_testSet (κ : Kernel X Y) [IsMarkovKernel κ] (μ : Measure X)
    [IsProbabilityMeasure μ] {A : Set X} (hA : MeasurableSet A) {B : Set (X × Y)}
    (hB : MeasurableSet B) {g ε : ℝ≥0∞} (hε : ε ≤ 1)
    (hg : ∀ x ∈ A, (κ ∘ₘ μ) (Prod.mk x ⁻¹' B) ≤ g) (M : ℕ)
    (h : μ Aᶜ + (μ ⊗ₘ κ) Bᶜ + M * g < ε) :
    ∃ (c : Fin M → X) (D : Fin M → Set Y), (∀ m, MeasurableSet (D m)) ∧
      Pairwise (Function.onFun Disjoint D) ∧ (∀ m, c m ∈ A) ∧ ∀ m, κ (c m) (D m)ᶜ ≤ ε := by
  have hsec : ∀ x, MeasurableSet (Prod.mk x ⁻¹' B) := fun x ↦ measurable_prodMk_left hB
  have hne : Nonempty X := by
    by_contra hX
    rw [not_nonempty_iff] at hX
    have h1 : μ Set.univ = 1 := measure_univ
    rw [Set.eq_empty_of_isEmpty Set.univ, measure_empty] at h1
    exact zero_ne_one h1
  suffices H : ∀ k ≤ M, ∃ (c : ℕ → X) (D : ℕ → Set Y), (∀ m, MeasurableSet (D m)) ∧
      (∀ m < k, ∀ m' < k, m ≠ m' → Disjoint (D m) (D m')) ∧
      (∀ m < k, c m ∈ A) ∧ (∀ m < k, D m ⊆ Prod.mk (c m) ⁻¹' B) ∧
      ∀ m < k, κ (c m) (D m)ᶜ ≤ ε by
    obtain ⟨c, D, h1, h2, h3, -, h5⟩ := H M le_rfl
    exact ⟨fun m ↦ c m, fun m ↦ D m, fun m ↦ h1 m,
      fun m m' hm ↦ h2 m m.2 m' m'.2 (fun e ↦ hm (Fin.ext e)), fun m ↦ h3 m m.2,
      fun m ↦ h5 m m.2⟩
  intro k
  induction k with
  | zero =>
    exact fun _ ↦ ⟨fun _ ↦ hne.some, fun _ ↦ ∅, fun _ ↦ .empty, by simp, by simp, by simp, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨c, D, h1, h2, h3, h4, h5⟩ := ih (Nat.le_of_succ_le hk)
    set U : Set Y := ⋃ m ∈ Finset.range k, D m with hU
    have hUm : MeasurableSet U := Finset.measurableSet_biUnion _ fun m _ ↦ h1 m
    have hUg : (κ ∘ₘ μ) U ≤ k * g := by
      refine (measure_biUnion_finset_le _ _).trans ?_
      calc ∑ m ∈ Finset.range k, (κ ∘ₘ μ) (D m) ≤ ∑ _m ∈ Finset.range k, g :=
            Finset.sum_le_sum fun m hm ↦ (measure_mono (h4 m (Finset.mem_range.1 hm))).trans
              (hg _ (h3 m (Finset.mem_range.1 hm)))
        _ = k * g := by simp
    obtain ⟨x, hxA, hx⟩ : ∃ x ∈ A, κ x (Prod.mk x ⁻¹' B \ U)ᶜ ≤ ε := by
      by_contra hcon
      push Not at hcon
      have hle : ε * μ A ≤ (μ ⊗ₘ κ) Bᶜ + k * g := by
        calc ε * μ A = ∫⁻ _ in A, ε ∂μ := by rw [setLIntegral_const]
          _ ≤ ∫⁻ x in A, (κ x (Prod.mk x ⁻¹' Bᶜ) + κ x U) ∂μ := by
              refine setLIntegral_mono' hA fun x hx ↦ (hcon x hx).le.trans ?_
              rw [Set.sdiff_eq, Set.compl_inter, compl_compl]
              exact measure_union_le _ _
          _ ≤ ∫⁻ x, (κ x (Prod.mk x ⁻¹' Bᶜ) + κ x U) ∂μ := setLIntegral_le_lintegral _ _
          _ = (μ ⊗ₘ κ) Bᶜ + (κ ∘ₘ μ) U := by
              rw [lintegral_add_right _ (κ.measurable_coe hUm), Measure.compProd_apply hB.compl,
                Measure.bind_apply hUm κ.aemeasurable]
          _ ≤ _ := by gcongr
      have h6 : ε ≤ μ Aᶜ + ε * μ A := by
        calc ε = ε * (μ A + μ Aᶜ) := by rw [measure_add_measure_compl hA, measure_univ, mul_one]
          _ = ε * μ A + ε * μ Aᶜ := mul_add _ _ _
          _ ≤ ε * μ A + 1 * μ Aᶜ := by gcongr
          _ = _ := by rw [one_mul, add_comm]
      have h7 : (k : ℝ≥0∞) * g ≤ M * g := by
        gcongr
        exact Nat.le_of_succ_le hk
      refine absurd h (not_lt.2 ?_)
      calc ε ≤ μ Aᶜ + ε * μ A := h6
        _ ≤ μ Aᶜ + ((μ ⊗ₘ κ) Bᶜ + k * g) := by gcongr
        _ ≤ μ Aᶜ + ((μ ⊗ₘ κ) Bᶜ + M * g) := by gcongr
        _ = _ := by rw [add_assoc]
    have hD' : ∀ m < k, Disjoint (D m) (Prod.mk x ⁻¹' B \ U) := fun m hm ↦
      Set.disjoint_left.2 fun y hy hy' ↦
        hy'.2 (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hm)) hy)
    refine ⟨Function.update c k x, Function.update D k (Prod.mk x ⁻¹' B \ U), ?_, ?_, ?_, ?_, ?_⟩
    · intro m
      by_cases hm : m = k
      · subst hm
        simpa using (hsec x).diff hUm
      · simpa [hm] using h1 m
    · intro m hm m' hm' hmm'
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h | rfl <;>
        rcases Nat.lt_succ_iff_lt_or_eq.1 hm' with h' | rfl
      · simpa [h.ne, h'.ne] using h2 m h m' h' hmm'
      · simpa [h.ne] using hD' m h
      · simpa [h'.ne] using (hD' m' h').symm
      · exact absurd rfl hmm'
    all_goals
      intro m hm
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h | rfl
    · simpa [h.ne] using h3 m h
    · simpa using hxA
    · simpa [h.ne] using h4 m h
    · simp
    · simpa [h.ne] using h5 m h
    · simpa using hx

/-- The likelihood ratio of a joint law with respect to `μ × q`, with `μ` its first marginal, has
integral at most `1` in the second variable, for almost every value of the first. -/
theorem ae_lintegral_rnDeriv_prod_le_one (P : Measure (X × Y)) [IsProbabilityMeasure P]
    (μ : Measure X) [IsProbabilityMeasure μ] (hμ : P.fst = μ) (q : Measure Y)
    [IsProbabilityMeasure q] (hac : P ≪ μ.prod q) :
    ∀ᵐ x ∂μ, ∫⁻ y, P.rnDeriv (μ.prod q) (x, y) ∂q ≤ 1 := by
  set r := P.rnDeriv (μ.prod q) with hr
  have hrm : Measurable r := Measure.measurable_rnDeriv _ _
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hrm.lintegral_prod_right'
    fun s hs _ ↦ ?_
  have h2 : ∫⁻ x in s, ∫⁻ y, r (x, y) ∂q ∂μ = P (s ×ˢ Set.univ) := by
      rw [← Measure.setLIntegral_rnDeriv hac, ← Measure.prod_restrict, Measure.restrict_univ,
        lintegral_prod _ hrm.aemeasurable]
  rw [h2, setLIntegral_const, one_mul, ← hμ, Measure.fst_apply hs]
  exact measure_mono fun z hz ↦ hz.1

/-- For almost every `x`, the section at `x` of the pairs of information density above `γ ≥ 0`
has probability at most `exp (-γ)` under the output law. -/
theorem ae_comp_section_llr_le (P : Measure (X × Y)) [IsProbabilityMeasure P] (μ : Measure X)
    [IsProbabilityMeasure μ] (hμ : P.fst = μ) (q : Measure Y) [IsProbabilityMeasure q]
    (hac : P ≪ μ.prod q) {γ : ℝ} (hγ : 0 ≤ γ) :
    ∀ᵐ x ∂μ, q (Prod.mk x ⁻¹' {z | γ < llr P (μ.prod q) z}) ≤ ENNReal.ofReal (exp (-γ)) := by
  set r := P.rnDeriv (μ.prod q) with hr
  have hrm : Measurable r := Measure.measurable_rnDeriv _ _
  filter_upwards [ae_lintegral_rnDeriv_prod_le_one P μ hμ q hac] with x hx
  have hsub : Prod.mk x ⁻¹' {z | γ < llr P (μ.prod q) z} ⊆
      {y | ENNReal.ofReal (exp γ) ≤ r (x, y)} := by
    intro y hy
    have hy' : γ < log (r (x, y)).toReal := hy
    have hpos : 0 < (r (x, y)).toReal := by
      by_contra h0
      rw [le_antisymm (not_lt.1 h0) ENNReal.toReal_nonneg, log_zero] at hy'
      exact absurd hγ (not_le.2 hy')
    exact ENNReal.ofReal_le_of_le_toReal ((lt_log_iff_exp_lt hpos).1 hy').le
  have h3 := mul_meas_ge_le_lintegral₀ (μ := q) (f := fun y ↦ r (x, y))
    (hrm.comp measurable_prodMk_left).aemeasurable (ENNReal.ofReal (exp γ))
  calc q (Prod.mk x ⁻¹' {z | γ < llr P (μ.prod q) z})
      ≤ q {y | ENNReal.ofReal (exp γ) ≤ r (x, y)} := measure_mono hsub
    _ = ENNReal.ofReal (exp (-γ)) *
          (ENNReal.ofReal (exp γ) * q {y | ENNReal.ofReal (exp γ) ≤ r (x, y)}) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; simp
    _ ≤ ENNReal.ofReal (exp (-γ)) * 1 := by gcongr; exact h3.trans hx
    _ = _ := mul_one _

/-- If the probabilities of correct decoding of `M` messages have a sum at most `η M`, their
frequency of errors is at least `1 - η`. -/
theorem ofReal_one_sub_le_error_of_sum_correct_le (κ : Kernel X Y) [IsMarkovKernel κ] {M : ℕ}
    (hM : 0 < M) {c : Fin M → X} {D : Fin M → Set Y} (hD : ∀ m, MeasurableSet (D m)) {η : ℝ}
    (hη : 0 ≤ η) (h : ∑ m, κ (c m) (D m) ≤ ENNReal.ofReal (η * M)) :
    ENNReal.ofReal (1 - η) ≤ (∑ m, κ (c m) (D m)ᶜ) / M := by
  have h1 : ∑ m, κ (c m) (D m)ᶜ + ∑ m, κ (c m) (D m) = M := by
    rw [← Finset.sum_add_distrib]
    calc _ = ∑ _m : Fin M, (1 : ℝ≥0∞) := Finset.sum_congr rfl fun m _ ↦ by
          rw [add_comm, measure_add_measure_compl (hD m), measure_univ]
      _ = _ := by simp
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hM.ne'))
    (Or.inl (ENNReal.natCast_ne_top _))]
  have h2 : ENNReal.ofReal (1 - η) * M + ENNReal.ofReal (η * M) ≤
      ∑ m, κ (c m) (D m)ᶜ + ENNReal.ofReal (η * M) := by
    rcases le_total η 1 with h3 | h3
    · calc _ = (M : ℝ≥0∞) := by
            rw [← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_mul (by linarith),
              ← ENNReal.ofReal_add (by have := sub_nonneg.2 h3; positivity) (by positivity)]
            congr 1; ring
        _ ≤ _ := by rw [← h1]; gcongr
    · rw [ENNReal.ofReal_of_nonpos (by linarith), zero_mul, zero_add]
      exact le_add_self
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h2

end Feinstein

section Blocks

/-- With `2W` samples per unit of time, `⌊2WT⌋ → ∞` as `T → ∞`. -/
theorem tendsto_floor_two_mul_mul_atTop {W : ℝ} (hW : 0 < W) :
    Tendsto (fun T : ℝ ↦ ⌊2 * W * T⌋₊) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop (by positivity))

/-- With `2W` samples per unit of time, `⌊2WT⌋ / T → 2W` as `T → ∞`. -/
theorem tendsto_floor_two_mul_mul_div {W : ℝ} (hW : 0 < W) :
    Tendsto (fun T : ℝ ↦ (⌊2 * W * T⌋₊ : ℝ) / T) atTop (𝓝 (2 * W)) :=
  tendsto_nat_floor_mul_div_atTop (by positivity)

variable {κ : (n : ℕ) → Kernel (Fin n → ℝ) (Fin n → ℝ)} [∀ n, IsMarkovKernel (κ n)] {W C : ℝ}

/-- Codes on the blocks of `⌊2WT⌋` samples from Feinstein's lemma: if for every `0 < R < C` there
are input laws `μ n` with `μ n (A n)ᶜ → 0` and sets `B n` of pairs, of joint probability tending
to `1`, whose sections have probability at most `exp (-(R / 2W) n)` under the output law, then
every rate `R < C` is attained with codewords in `A n` and maximal error probability tending to
`0`. -/
theorem eventually_exists_codewords_of_testSet {A : (n : ℕ) → Set (Fin n → ℝ)} (hW : 0 < W)
    (hne : ∀ᶠ n in atTop, (A n).Nonempty)
    (hstab : ∀ R, 0 < R → R < C → ∃ μ : (n : ℕ) → Measure (Fin n → ℝ),
      (∀ n, IsProbabilityMeasure (μ n)) ∧ Tendsto (fun n : ℕ ↦ μ n (A n)ᶜ) atTop (𝓝 0) ∧
      ∃ B : (n : ℕ) → Set ((Fin n → ℝ) × (Fin n → ℝ)), (∀ n, MeasurableSet (B n)) ∧
        (∀ n, ∀ᵐ x ∂μ n, (κ n ∘ₘ μ n) (Prod.mk x ⁻¹' B n) ≤
          ENNReal.ofReal (exp (-(R / (2 * W) * n)))) ∧
        Tendsto (fun n : ℕ ↦ (μ n ⊗ₘ κ n) (B n)ᶜ) atTop (𝓝 0))
    {R : ℝ} (hR : R < C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∃ (M : ℕ) (c : Fin M → Fin ⌊2 * W * T⌋₊ → ℝ)
        (D : Fin M → Set (Fin ⌊2 * W * T⌋₊ → ℝ)),
      exp (R * T) ≤ M ∧ (∀ m, MeasurableSet (D m)) ∧ Pairwise (Function.onFun Disjoint D) ∧
      (∀ m, c m ∈ A ⌊2 * W * T⌋₊) ∧ ∀ m, κ ⌊2 * W * T⌋₊ (c m) (D m)ᶜ ≤ ENNReal.ofReal ε := by
  have hfl := tendsto_floor_two_mul_mul_atTop hW
  rcases le_or_gt R 0 with hR0 | hR0
  · filter_upwards [hfl.eventually hne, eventually_ge_atTop 0] with T ⟨x, hx⟩ hT
    refine ⟨1, fun _ ↦ x, fun _ ↦ Set.univ, ?_, fun _ ↦ .univ, ?_, fun _ ↦ hx, by simp⟩
    · simpa using mul_nonpos_of_nonpos_of_nonneg hR0 hT
    · exact fun m m' h ↦ absurd (Subsingleton.elim m m') h
  obtain ⟨R', hR1, hR2⟩ := exists_between hR
  have hR'0 : 0 < R' := hR0.trans hR1
  obtain ⟨μ, hμ, hμA, B, hB, hg, hPB⟩ := hstab R' hR'0 hR2
  set ε' : ℝ := min ε 1 with hε'
  have hε'0 : 0 < ε' := lt_min hε one_pos
  have hlim : Tendsto (fun T : ℝ ↦ 2 * exp (R' / (2 * W)) * exp (-((R' - R) * T))) atTop
      (𝓝 0) := by
    rw [← mul_zero (2 * exp (R' / (2 * W)))]
    refine Tendsto.const_mul _ (tendsto_exp_neg_atTop_nhds_zero.comp ?_)
    exact tendsto_id.const_mul_atTop (sub_pos.2 hR1)
  have hlim' := ENNReal.tendsto_ofReal hlim
  rw [ENNReal.ofReal_zero] at hlim'
  have hsum := ((hμA.comp hfl).add (hPB.comp hfl)).add hlim'
  simp only [add_zero] at hsum
  filter_upwards [hsum.eventually_lt_const (ENNReal.ofReal_pos.2 hε'0), eventually_ge_atTop 0]
    with T hT hT0
  set n := ⌊2 * W * T⌋₊ with hn
  set M := ⌈exp (R * T)⌉₊ with hM
  have hn1 : 2 * W * T - 1 ≤ n := (Nat.sub_one_lt_floor _).le
  have hMle : (M : ℝ) ≤ 2 * exp (R * T) := by
    have h1 : (M : ℝ) < exp (R * T) + 1 := Nat.ceil_lt_add_one (exp_pos _).le
    have h2 : 1 ≤ exp (R * T) := one_le_exp (by positivity)
    linarith
  have hMg : (M : ℝ≥0∞) * ENNReal.ofReal (exp (-(R' / (2 * W) * n))) ≤
      ENNReal.ofReal (2 * exp (R' / (2 * W)) * exp (-((R' - R) * T))) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : R' * T - R' / (2 * W) ≤ R' / (2 * W) * n := by
      calc R' * T - R' / (2 * W) = R' / (2 * W) * (2 * W * T - 1) := by field_simp
        _ ≤ _ := by gcongr
    calc (M : ℝ) * exp (-(R' / (2 * W) * n))
        ≤ 2 * exp (R * T) * exp (R' / (2 * W) - R' * T) := by
          gcongr
          linarith
      _ = _ := by
          rw [mul_assoc, mul_assoc, ← exp_add, ← exp_add]
          ring_nf
  -- the codewords are taken in a measurable subset of `A n` that meets the condition everywhere
  have hae := hg n
  rw [ae_iff] at hae
  set N := toMeasurable (μ n) ((A n)ᶜ) ∪ toMeasurable (μ n) {x | ¬(κ n ∘ₘ μ n)
    (Prod.mk x ⁻¹' B n) ≤ ENNReal.ofReal (exp (-(R' / (2 * W) * n)))} with hN
  have hNm : MeasurableSet N := (measurableSet_toMeasurable _ _).union
    (measurableSet_toMeasurable _ _)
  have hNμ : μ n N ≤ μ n (A n)ᶜ := by
    refine (measure_union_le _ _).trans ?_
    rw [measure_toMeasurable, measure_toMeasurable, hae, add_zero]
  obtain ⟨c, D, h1, h2, h3, h4⟩ := exists_codewords_of_testSet (κ n) (μ n) hNm.compl (hB n)
    (g := ENNReal.ofReal (exp (-(R' / (2 * W) * n)))) (ε := ENNReal.ofReal ε')
    (ENNReal.ofReal_le_one.2 (min_le_right _ _))
    (fun x hx ↦ by
      by_contra hcon
      exact hx (Or.inr (subset_toMeasurable _ _ hcon))) M
    (lt_of_le_of_lt (by rw [compl_compl]; exact add_le_add (add_le_add_left hNμ _) hMg) hT)
  refine ⟨M, c, D, Nat.le_ceil _, h1, h2, fun m ↦ ?_, fun m ↦ (h4 m).trans
    (ENNReal.ofReal_le_ofReal (min_le_left _ _))⟩
  by_contra hcon
  exact h3 m (Or.inl (subset_toMeasurable _ _ hcon))

end Blocks

end InformationTheory
