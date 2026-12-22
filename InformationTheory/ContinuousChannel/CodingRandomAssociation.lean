module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! # Random association of messages and signals

The coding theorem for a channel `κ` from `X` to `Y` by random association (Shannon 1948). An input
law `μ` and a set `B` of pairs `(x, y)` are given: the signals `x` with `(x, y) ∈ B` are the
possible causes of the received signal `y`. The codewords of `M` messages are drawn independently
from `μ`, and a received signal is decoded as the message whose codeword is its only possible cause.
When a message is sent, an error needs one of two events:

* the codeword sent is not a possible cause of the received signal, which has the mean probability
  `(μ ⊗ₘ κ) Bᶜ`;
* the codeword of another message is one. This codeword is independent of the received signal, which
  has the output law `κ ∘ₘ μ`, so the mean probability is at most `M g`, if the sections `B_x` have
  probability at most `g` under the output law.

Let `A` be the set of the signals allowed as codewords. The mean, over the choice of the codewords,
of the frequency of errors plus the proportion of codewords outside `A` is at most
`μ Aᶜ + (μ ⊗ₘ κ) Bᶜ + M g`. Some code does as well as the mean, and the better half of its messages
has error probabilities at most twice as large.

With `B` the pairs of information density `log d(μ ⊗ₘ κ) / d(μ × (κ ∘ₘ μ))` above `γ ≥ 0` one may
take `g = exp (-γ)`, and the bound is `μ Aᶜ + P(density ≤ γ) + M exp (-γ)`; when every signal is
allowed, it is the bound of Shannon (1957).

## Main definitions

* `InformationTheory.onlyCauseSet`: the received signals with one codeword as only possible cause.

## Main statements

* `InformationTheory.ae_comp_section_llr_le`: the sections of large information density.
* `InformationTheory.lintegral_sum_onlyCauseSet_compl_le`: the mean of the errors over the choice of
  the codewords.
* `InformationTheory.exists_half_le_two_mul`: the better half of the messages.
* `InformationTheory.exists_codewords_of_random_association`: codes for one use of the channel.
* `InformationTheory.eventually_exists_codewords_of_testSet`: codes on the blocks of `⌊2WT⌋`
  samples.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal

namespace InformationTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

section Density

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

end Density

section Association

variable {M : ℕ}

/-- The received signals decoded as the message `m` for the codewords `c` and the set `B` of the
pairs of a signal and one of its possible effects: `c m` is a possible cause of `y`, and no other
codeword is. -/
def onlyCauseSet (B : Set (X × Y)) (c : Fin M → X) (m : Fin M) : Set Y :=
  {y | (c m, y) ∈ B ∧ ∀ m', m' ≠ m → (c m', y) ∉ B}

theorem measurableSet_onlyCauseSet {B : Set (X × Y)} (hB : MeasurableSet B) (c : Fin M → X)
    (m : Fin M) : MeasurableSet (onlyCauseSet B c m) := by
  have h : onlyCauseSet B c m =
      Prod.mk (c m) ⁻¹' B ∩ ⋂ m', ⋂ (_ : m' ≠ m), (Prod.mk (c m') ⁻¹' B)ᶜ := by
    ext y; simp [onlyCauseSet]
  rw [h]
  exact (measurable_prodMk_left hB).inter
    (.iInter fun m' ↦ .iInter fun _ ↦ (measurable_prodMk_left hB).compl)

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem pairwise_disjoint_onlyCauseSet (B : Set (X × Y)) (c : Fin M → X) :
    Pairwise (Function.onFun Disjoint (onlyCauseSet B c)) := fun _ _ h ↦
  Set.disjoint_left.2 fun _ hy hy' ↦ hy'.2 _ h hy.1

/-- The probability of error of a message, as a function of the codewords. -/
theorem measurable_onlyCauseSet_compl (κ : Kernel X Y) [IsMarkovKernel κ] {B : Set (X × Y)}
    (hB : MeasurableSet B) (m : Fin M) :
    Measurable fun c : Fin M → X ↦ κ (c m) (onlyCauseSet B c m)ᶜ := by
  have h : MeasurableSet {z : (Fin M → X) × Y | z.2 ∈ onlyCauseSet B z.1 m} := by
    have h1 : {z : (Fin M → X) × Y | z.2 ∈ onlyCauseSet B z.1 m} =
        (fun z : (Fin M → X) × Y ↦ (z.1 m, z.2)) ⁻¹' B ∩
          ⋂ m', ⋂ (_ : m' ≠ m), ((fun z : (Fin M → X) × Y ↦ (z.1 m', z.2)) ⁻¹' B)ᶜ := by
      ext z; simp [onlyCauseSet]
    have h2 : ∀ m', Measurable fun z : (Fin M → X) × Y ↦ (z.1 m', z.2) := fun m' ↦ by fun_prop
    rw [h1]
    exact (h2 m hB).inter (.iInter fun m' ↦ .iInter fun _ ↦ (h2 m' hB).compl)
  exact Kernel.measurable_kernel_prodMk_left
    (κ := κ.comap (fun c : Fin M → X ↦ c m) (measurable_pi_apply m)) h.compl

omit [MeasurableSpace X] in
/-- An error needs the codeword sent not to be a possible cause of the received signal, or another
codeword to be one. -/
theorem onlyCauseSet_compl_le (B : Set (X × Y)) (c : Fin M → X) (m : Fin M) (ν : Measure Y) :
    ν (onlyCauseSet B c m)ᶜ ≤ ν (Prod.mk (c m) ⁻¹' Bᶜ) +
      ∑ m' ∈ Finset.univ.erase m, ν (Prod.mk (c m') ⁻¹' B) := by
  have hsub : (onlyCauseSet B c m)ᶜ ⊆ Prod.mk (c m) ⁻¹' Bᶜ ∪
      ⋃ m' ∈ Finset.univ.erase m, Prod.mk (c m') ⁻¹' B := by
    intro y hy
    by_cases h : (c m, y) ∈ B
    · simp only [onlyCauseSet, Set.mem_compl_iff, Set.mem_ofPred_eq, h, true_and, not_forall,
        not_not] at hy
      obtain ⟨m', hm', h'⟩ := hy
      exact Or.inr (Set.mem_biUnion (x := m') (by simp [hm']) h')
    · exact Or.inl h
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add_right (measure_biUnion_finset_le _ _) _))

/-- The probability, when `x` is sent, that `x'` is a possible cause of the received signal is a
measurable function of the two signals. -/
theorem measurable_apply_section (κ : Kernel X Y) [IsMarkovKernel κ] {B : Set (X × Y)}
    (hB : MeasurableSet B) : Measurable fun p : X × X ↦ κ p.1 (Prod.mk p.2 ⁻¹' B) :=
  Kernel.measurable_kernel_prodMk_left (κ := κ.comap (Prod.fst : X × X → X) measurable_fst)
    (t := (fun z : (X × X) × Y ↦ (z.1.2, z.2)) ⁻¹' B)
    ((by fun_prop : Measurable fun z : (X × X) × Y ↦ (z.1.2, z.2)) hB)

/-- The mean, over two independent signals `U` and `U'` of law `μ`, of the probability that `U'` is
a possible cause of the signal received when `U` is sent. -/
theorem lintegral_apply_section_le (κ : Kernel X Y) [IsMarkovKernel κ] {μ : Measure X}
    [IsProbabilityMeasure μ] {B : Set (X × Y)} (hB : MeasurableSet B) {g : ℝ≥0∞}
    (hg : ∀ᵐ x ∂μ, (κ ∘ₘ μ) (Prod.mk x ⁻¹' B) ≤ g) {Ω : Type*} [MeasurableSpace Ω]
    {prob : Measure Ω} [IsProbabilityMeasure prob] {U U' : Ω → X} (hU : Measurable U)
    (hU' : Measurable U') (hind : IndepFun U U' prob) (hlaw : prob.map U = μ)
    (hlaw' : prob.map U' = μ) :
    ∫⁻ ω, κ (U ω) (Prod.mk (U' ω) ⁻¹' B) ∂prob ≤ g := by
  have hm := measurable_apply_section κ hB
  have hpair : prob.map (fun ω ↦ (U ω, U' ω)) = μ.prod μ := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hU'.aemeasurable).1 hind, hlaw,
      hlaw']
  calc ∫⁻ ω, κ (U ω) (Prod.mk (U' ω) ⁻¹' B) ∂prob
      = ∫⁻ p, κ p.1 (Prod.mk p.2 ⁻¹' B) ∂μ.prod μ := by
        rw [← hpair, lintegral_map hm (hU.prodMk hU')]
    _ = ∫⁻ x', ∫⁻ x, κ x (Prod.mk x' ⁻¹' B) ∂μ ∂μ := lintegral_prod_symm' _ hm
    _ = ∫⁻ x', (κ ∘ₘ μ) (Prod.mk x' ⁻¹' B) ∂μ := lintegral_congr fun x' ↦
        (Measure.bind_apply (measurable_prodMk_left hB) κ.aemeasurable).symm
    _ ≤ ∫⁻ _, g ∂μ := lintegral_mono_ae hg
    _ = g := by simp

/-- **The mean of the errors over the random association of messages and signals** (Shannon 1948).
For `M` codewords drawn independently from `μ`, each received signal being decoded as its only
possible cause, the mean of the sum of the error probabilities of the messages is at most
`M ((μ ⊗ₘ κ) Bᶜ + M g)`. -/
theorem lintegral_sum_onlyCauseSet_compl_le (κ : Kernel X Y) [IsMarkovKernel κ] (μ : Measure X)
    [IsProbabilityMeasure μ] {B : Set (X × Y)} (hB : MeasurableSet B) {g : ℝ≥0∞}
    (hg : ∀ᵐ x ∂μ, (κ ∘ₘ μ) (Prod.mk x ⁻¹' B) ≤ g) (M : ℕ) :
    ∫⁻ c, ∑ m, κ (c m) (onlyCauseSet B c m)ᶜ ∂Measure.pi (fun _ : Fin M ↦ μ) ≤
      M * ((μ ⊗ₘ κ) Bᶜ + M * g) := by
  have hlaw : ∀ m : Fin M, (Measure.pi fun _ : Fin M ↦ μ).map (fun c ↦ c m) = μ := fun m ↦
    (measurePreserving_eval (fun _ : Fin M ↦ μ) m).map_eq
  have hind : iIndepFun (fun (m : Fin M) (c : Fin M → X) ↦ c m) (Measure.pi fun _ ↦ μ) :=
    iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hterm : ∀ m : Fin M, ∫⁻ c, κ (c m) (onlyCauseSet B c m)ᶜ ∂Measure.pi (fun _ : Fin M ↦ μ) ≤
      (μ ⊗ₘ κ) Bᶜ + M * g := by
    intro m
    have hsent : Measurable fun x ↦ κ x (Prod.mk x ⁻¹' Bᶜ) :=
      Kernel.measurable_kernel_prodMk_left hB.compl
    have hsent' : Measurable fun c : Fin M → X ↦ κ (c m) (Prod.mk (c m) ⁻¹' Bᶜ) :=
      hsent.comp (measurable_pi_apply m)
    calc _ ≤ ∫⁻ c, (κ (c m) (Prod.mk (c m) ⁻¹' Bᶜ) +
          ∑ m' ∈ Finset.univ.erase m, κ (c m) (Prod.mk (c m') ⁻¹' B))
            ∂Measure.pi (fun _ : Fin M ↦ μ) :=
          lintegral_mono fun c ↦ onlyCauseSet_compl_le B c m _
      _ = (μ ⊗ₘ κ) Bᶜ + ∑ m' ∈ Finset.univ.erase m,
            ∫⁻ c, κ (c m) (Prod.mk (c m') ⁻¹' B) ∂Measure.pi (fun _ : Fin M ↦ μ) := by
          rw [lintegral_add_left hsent', lintegral_finsetSum]
          · congr 1
            rw [Measure.compProd_apply hB.compl]
            conv_rhs => rw [← hlaw m]
            rw [lintegral_map hsent (measurable_pi_apply m)]
          · intro m' _
            exact (measurable_apply_section κ hB).comp
              (by fun_prop : Measurable fun c : Fin M → X ↦ (c m, c m'))
      _ ≤ (μ ⊗ₘ κ) Bᶜ + ∑ _m' ∈ Finset.univ.erase m, g := by
          gcongr with m' hm'
          exact lintegral_apply_section_le κ hB hg (measurable_pi_apply m) (measurable_pi_apply m')
            (hind.indepFun (Finset.ne_of_mem_erase hm').symm) (hlaw m) (hlaw m')
      _ ≤ (μ ⊗ₘ κ) Bᶜ + M * g := by
          rw [Finset.sum_const, nsmul_eq_mul]
          gcongr
          exact (Finset.card_erase_le).trans_eq (by simp)
  rw [lintegral_finsetSum _ fun m _ ↦ measurable_onlyCauseSet_compl κ hB m]
  calc _ ≤ ∑ _m : Fin M, ((μ ⊗ₘ κ) Bᶜ + M * g) := Finset.sum_le_sum fun m _ ↦ hterm m
    _ = _ := by simp [mul_add]

/-- **The better half**: if the mean of `M` nonnegative numbers is at most `η`, at least half of
them are at most `2 η`. -/
theorem exists_half_le_two_mul (t : Fin M → ℝ≥0∞) {η : ℝ≥0∞} (hη : η ≠ ⊤)
    (h : ∑ m, t m ≤ M * η) :
    ∃ (M' : ℕ) (φ : Fin M' ↪ Fin M), M ≤ 2 * M' ∧ ∀ i, t (φ i) ≤ 2 * η := by
  classical
  set S := Finset.univ.filter fun m ↦ t m ≤ 2 * η with hS
  refine ⟨S.card, (S.orderEmbOfFin rfl).toEmbedding, ?_, fun i ↦
    (Finset.mem_filter.1 (S.orderEmbOfFin_mem rfl i)).2⟩
  set S' := Finset.univ.filter fun m ↦ ¬ t m ≤ 2 * η with hS'
  have hcard : S.card + S'.card = M := by
    rw [hS, hS', Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hle : 2 * S'.card ≤ M := by
    rcases eq_or_ne η 0 with h0 | h0
    · have : S' = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun m _ ↦ not_not.2 ?_
        rw [h0, mul_zero, nonpos_iff_eq_zero, Finset.sum_eq_zero_iff] at h
        rw [h m (Finset.mem_univ m)]
        exact zero_le
      simp [this]
    · have h1 : (S'.card : ℝ≥0∞) * (2 * η) ≤ M * η := by
        refine le_trans ?_ h
        rw [← nsmul_eq_mul]
        refine (Finset.card_nsmul_le_sum _ t _ fun m hm ↦ ?_).trans
          (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
        exact (not_le.1 (Finset.mem_filter.1 hm).2).le
      rw [← mul_assoc, ENNReal.mul_le_mul_iff_left h0 hη] at h1
      have h2 : ((S'.card * 2 : ℕ) : ℝ≥0∞) ≤ (M : ℕ) := by push_cast; exact h1
      have := Nat.cast_le.1 h2
      omega
  omega

/-- **Codes from the random association of messages and signals** (Shannon 1948). Let the sections
of `B` have probability at most `g` under the output law, and let `μ Aᶜ + (μ ⊗ₘ κ) Bᶜ + M g ≤ η`,
with `2 η < 1`. Then at least half of `M` messages have codewords in `A` with disjoint decoding sets
and error probabilities at most `2 η`. Proof: the mean, over the codewords drawn independently from
`μ`, of the frequency of errors plus the proportion of codewords outside `A` is at most `η`; some
choice of the codewords does as well, and its better half is kept. -/
theorem exists_codewords_of_random_association (κ : Kernel X Y) [IsMarkovKernel κ] (μ : Measure X)
    [IsProbabilityMeasure μ] {A : Set X} {B : Set (X × Y)} (hB : MeasurableSet B) {g η : ℝ≥0∞}
    (hg : ∀ᵐ x ∂μ, (κ ∘ₘ μ) (Prod.mk x ⁻¹' B) ≤ g) (hη : 2 * η < 1) {M : ℕ}
    (h : μ Aᶜ + (μ ⊗ₘ κ) Bᶜ + M * g ≤ η) :
    ∃ (M' : ℕ) (c : Fin M' → X) (D : Fin M' → Set Y), M ≤ 2 * M' ∧ (∀ m, MeasurableSet (D m)) ∧
      Pairwise (Function.onFun Disjoint D) ∧ (∀ m, c m ∈ A) ∧ ∀ m, κ (c m) (D m)ᶜ ≤ 2 * η := by
  have hηtop : η ≠ ⊤ := by
    rintro rfl
    simp at hη
  set N := toMeasurable μ Aᶜ with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  set bad : X → ℝ≥0∞ := N.indicator fun _ ↦ 1 with hbad
  have hbadm : Measurable bad := measurable_const.indicator hNm
  have hbadm' : ∀ m : Fin M, Measurable fun c : Fin M → X ↦ bad (c m) := fun m ↦
    hbadm.comp (measurable_pi_apply m)
  have herr : Measurable fun c : Fin M → X ↦ ∑ m, κ (c m) (onlyCauseSet B c m)ᶜ :=
    Finset.measurable_sum _ fun m _ ↦ measurable_onlyCauseSet_compl κ hB m
  -- the mean of the errors and of the codewords outside `A`
  have hmean : ∫⁻ c, (∑ m, κ (c m) (onlyCauseSet B c m)ᶜ + ∑ m, bad (c m))
      ∂Measure.pi (fun _ : Fin M ↦ μ) ≤ M * η := by
    have h1 : ∀ m : Fin M, ∫⁻ c, bad (c m) ∂Measure.pi (fun _ : Fin M ↦ μ) = μ Aᶜ := fun m ↦ by
      rw [(measurePreserving_eval (fun _ : Fin M ↦ μ) m).lintegral_comp hbadm, hbad,
        lintegral_indicator hNm]
      simp [hN]
    rw [lintegral_add_left herr, lintegral_finsetSum _ fun m _ ↦ hbadm' m]
    simp only [h1]
    calc _ ≤ M * ((μ ⊗ₘ κ) Bᶜ + M * g) + ∑ _m : Fin M, μ Aᶜ := by
          gcongr
          exact lintegral_sum_onlyCauseSet_compl_le κ μ hB hg M
      _ = M * (μ Aᶜ + (μ ⊗ₘ κ) Bᶜ + M * g) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ _ := by gcongr
  -- some choice of the codewords is as good as the mean
  obtain ⟨c, hc⟩ := exists_le_lintegral
    (herr.add (Finset.measurable_sum _ fun m _ ↦ hbadm' m)).aemeasurable
    (μ := Measure.pi fun _ : Fin M ↦ μ)
  have hc := hc.trans hmean
  simp only [Pi.add_apply] at hc
  rw [← Finset.sum_add_distrib] at hc
  -- its better half
  obtain ⟨M', φ, hM', hφ⟩ := exists_half_le_two_mul _ hηtop hc
  refine ⟨M', c ∘ φ, fun i ↦ onlyCauseSet B c (φ i), hM', fun i ↦ measurableSet_onlyCauseSet hB c _,
    fun i j hij ↦ pairwise_disjoint_onlyCauseSet B c (φ.injective.ne hij), fun i ↦ ?_,
    fun i ↦ le_self_add.trans (hφ i)⟩
  by_contra hcon
  have h1 : bad (c (φ i)) = 1 := Set.indicator_of_mem (subset_toMeasurable _ _ hcon) _
  have h2 := (le_add_self.trans (hφ i) : bad (c (φ i)) ≤ _)
  rw [h1] at h2
  exact absurd hη (not_lt.2 h2)

end Association

section Correct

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

end Correct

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

/-- Codes on the blocks of `⌊2WT⌋` samples by random association: if for every `0 < R < C` there are
input laws `μ n` with `μ n (A n)ᶜ → 0` and sets `B n` of pairs, of joint probability tending to `1`,
whose sections have probability at most `exp (-(R / 2W) n)` under the output law, then every rate
`R < C` is attained with codewords in `A n` and maximal error probability tending to `0`. Twice as
many messages as needed are associated at random with signals, and the better half is kept. -/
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
  set ε' : ℝ := min ε (1 / 2) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'1 : ε' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have h2 : 2 * ENNReal.ofReal (ε' / 2) = ENNReal.ofReal ε' := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  have hlim : Tendsto (fun T : ℝ ↦ 4 * exp (R' / (2 * W)) * exp (-((R' - R) * T))) atTop
      (𝓝 0) := by
    rw [← mul_zero (4 * exp (R' / (2 * W)))]
    refine Tendsto.const_mul _ (tendsto_exp_neg_atTop_nhds_zero.comp ?_)
    exact tendsto_id.const_mul_atTop (sub_pos.2 hR1)
  have hlim' := ENNReal.tendsto_ofReal hlim
  rw [ENNReal.ofReal_zero] at hlim'
  have hsum := ((hμA.comp hfl).add (hPB.comp hfl)).add hlim'
  simp only [add_zero] at hsum
  filter_upwards [hsum.eventually_lt_const (ENNReal.ofReal_pos.2 (half_pos hε'0)),
    eventually_ge_atTop 0] with T hT hT0
  set n := ⌊2 * W * T⌋₊ with hn
  set M := ⌈exp (R * T)⌉₊ with hM
  have hn1 : 2 * W * T - 1 ≤ n := (Nat.sub_one_lt_floor _).le
  have hMle : ((2 * M : ℕ) : ℝ) ≤ 4 * exp (R * T) := by
    have h1 : (M : ℝ) < exp (R * T) + 1 := Nat.ceil_lt_add_one (exp_pos _).le
    have h3 : 1 ≤ exp (R * T) := one_le_exp (by positivity)
    push_cast
    linarith
  have hMg : ((2 * M : ℕ) : ℝ≥0∞) * ENNReal.ofReal (exp (-(R' / (2 * W) * n))) ≤
      ENNReal.ofReal (4 * exp (R' / (2 * W)) * exp (-((R' - R) * T))) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : R' * T - R' / (2 * W) ≤ R' / (2 * W) * n := by
      calc R' * T - R' / (2 * W) = R' / (2 * W) * (2 * W * T - 1) := by field_simp
        _ ≤ _ := by gcongr
    calc ((2 * M : ℕ) : ℝ) * exp (-(R' / (2 * W) * n))
        ≤ 4 * exp (R * T) * exp (R' / (2 * W) - R' * T) := by
          gcongr
          linarith
      _ = _ := by
          rw [mul_assoc, mul_assoc, ← exp_add, ← exp_add]
          ring_nf
  obtain ⟨M', c, D, h3, h4, h5, h6, h7⟩ := exists_codewords_of_random_association (κ n) (μ n)
    (A := A n) (hB n) (hg n) (η := ENNReal.ofReal (ε' / 2)) (M := 2 * M)
    (by rw [h2]; exact ENNReal.ofReal_lt_one.2 hε'1) ((add_le_add_right hMg _).trans hT.le)
  refine ⟨M', c, D, (Nat.le_ceil _).trans (by exact_mod_cast (by omega : M ≤ M')), h4, h5, h6,
    fun m ↦ (h7 m).trans ?_⟩
  rw [h2]
  exact ENNReal.ofReal_le_ofReal (min_le_left _ _)

end Blocks

end InformationTheory
