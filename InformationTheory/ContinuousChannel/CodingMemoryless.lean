module

public import InformationTheory.ContinuousChannel.Basic
public import InformationTheory.ContinuousChannel.CodingProduct
public import InformationTheory.ContinuousChannel.CodingRandomAssociation
public import InformationTheory.MutualInfo.InputLaw

/-! # Memoryless channels are information stable

For a memoryless channel with a finite capacity `c` per sample under the cost `b(x) ≤ β`, and a rate
`r < c`, some input law for one sample gives a mutual information above `r` and, used
independently for the `n` samples, blocks of cost at most `n β` with probability tending to `1`:
an input law of mean cost at most `β` is mixed with a small weight of a letter of cost below `β`,
or, if there is no such letter, has the cost `β` almost surely. By the law of large numbers the
information density of the block, a sum of independent terms, exceeds `n r` with probability
tending to `1`.

## Main statements

* `InformationTheory.exists_input_law_of_lt_channelCapacity`
* `InformationTheory.exists_testSet_of_isMemorylessKernel`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal

namespace InformationTheory

section Input

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Below the capacity under the cost `b(x) ≤ β` there are input laws for one sample whose blocks of
independent samples have cost at most `n β` with probability tending to `1`. -/
theorem exists_input_law_of_lt_channelCapacity (κ₁ : Kernel X Y) [IsMarkovKernel κ₁] {b : X → ℝ}
    (hb : Measurable b) {β : ℝ} {r : ℝ≥0∞}
    (hr : r < channelCapacity κ₁ (costConstraint b β)) :
    ∃ μ ∈ costConstraint b β, r < mutualInfoMeasure (μ ⊗ₘ κ₁) ∧
      Tendsto (fun n : ℕ ↦ Measure.pi (fun _ : Fin n ↦ μ) {x | ∑ i, b (x i) ≤ n * β}ᶜ) atTop
        (𝓝 0) := by
  rw [channelCapacity, lt_iSup_iff] at hr
  obtain ⟨μ, hr⟩ := hr
  rw [lt_iSup_iff] at hr
  obtain ⟨hμ, hr⟩ := hr
  obtain ⟨hprob, hbint, hble⟩ := id hμ
  by_cases hx : ∃ x₀, b x₀ < β
  · obtain ⟨x₀, hx₀⟩ := hx
    obtain ⟨μ', hp, hint, hval, h2⟩ := exists_input_mean_lt κ₁ μ hb hbint hble hx₀ hr
    refine ⟨μ', ⟨hp, hint, hval.le⟩, h2, ?_⟩
    have h3 := tendsto_pi_sum_lt_zero μ' hb.neg hint.neg (m := -β) (by
      simp only [Pi.neg_apply]
      rw [integral_neg]
      linarith)
    refine h3.congr fun n ↦ ?_
    congr 1
    ext x
    simp only [Pi.neg_apply, Finset.sum_neg_distrib, Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
    constructor <;> intro h <;> linarith
  · push Not at hx
    refine ⟨μ, hμ, hr, ?_⟩
    have hae : ∀ᵐ x ∂μ, b x = β := by
      have h1 : 0 ≤ᵐ[μ] fun x ↦ b x - β := Eventually.of_forall fun x ↦ sub_nonneg.2 (hx x)
      have h2 : ∫ x, (b x - β) ∂μ = 0 := by
        refine le_antisymm ?_ (integral_nonneg_of_ae h1)
        rw [integral_sub hbint (integrable_const _)]
        simpa using hble
      have h3 := (integral_eq_zero_iff_of_nonneg_ae h1 (hbint.sub (integrable_const _))).1 h2
      filter_upwards [h3] with x hx
      exact sub_eq_zero.1 hx
    refine tendsto_const_nhds.congr fun n ↦ ?_
    have h4 : ∀ᵐ x ∂Measure.pi fun _ : Fin n ↦ μ, ∀ i, b (x i) = β :=
      eventually_all.2 fun i ↦ (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ μ) i).ae hae
    exact (ae_iff.1 (h4.mono fun x hx ↦ show ∑ i, b (x i) ≤ n * β by simp [hx])).symm

end Input

/-- **Information stability of memoryless channels**: for a memoryless channel of finite capacity
`c` per sample under the cost `b(x) ≤ β` and `0 ≤ r < c`, input laws with independent samples of the
same law, and sets of pairs of blocks, of joint probability tending to `1`, whose sections have
probability at most `exp (-r n)` under the output law, as in
`InformationTheory.eventually_exists_codewords_of_testSet`. -/
theorem exists_testSet_of_isMemorylessKernel {κ₁ : Kernel ℝ ℝ} [IsMarkovKernel κ₁]
    {κ : (n : ℕ) → Kernel (Fin n → ℝ) (Fin n → ℝ)} [∀ n, IsMarkovKernel (κ n)]
    (hκ : ∀ n, IsMemorylessKernel κ₁ (κ n)) {b : ℝ → ℝ} (hb : Measurable b) {β : ℝ}
    (hfin : channelCapacity κ₁ (costConstraint b β) ≠ ⊤) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : ENNReal.ofReal r < channelCapacity κ₁ (costConstraint b β)) :
    ∃ μ : (n : ℕ) → Measure (Fin n → ℝ), (∀ n, IsProbabilityMeasure (μ n)) ∧
      Tendsto (fun n : ℕ ↦ μ n {x | ∑ i, b (x i) ≤ n * β}ᶜ) atTop (𝓝 0) ∧
      ∃ B : (n : ℕ) → Set ((Fin n → ℝ) × (Fin n → ℝ)), (∀ n, MeasurableSet (B n)) ∧
        (∀ n, ∀ᵐ x ∂μ n, (κ n ∘ₘ μ n) (Prod.mk x ⁻¹' B n) ≤ ENNReal.ofReal (exp (-(r * n)))) ∧
        Tendsto (fun n : ℕ ↦ (μ n ⊗ₘ κ n) (B n)ᶜ) atTop (𝓝 0) := by
  obtain ⟨μ, hμ, hI, hcost⟩ := exists_input_law_of_lt_channelCapacity κ₁ hb hr
  have hprob : IsProbabilityMeasure μ := hμ.1
  have hItop : mutualInfoMeasure (μ ⊗ₘ κ₁) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (le_iSup₂ (f := fun μ (_ : μ ∈ costConstraint b β) ↦
      mutualInfoMeasure (μ ⊗ₘ κ₁)) μ hμ)
  set P := μ ⊗ₘ κ₁ with hP
  set q := κ₁ ∘ₘ μ with hq
  have hmut : mutualInfoMeasure P = klDiv P (μ.prod q) := by
    rw [mutualInfoMeasure, hP, Measure.fst_compProd, Measure.snd_compProd]
  rw [hmut] at hI hItop
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.1 hItop
  have hmean : r < ∫ z, llr P (μ.prod q) z ∂P := by
    rw [← toReal_klDiv_of_measure_eq hac (by simp)]
    exact (ENNReal.ofReal_lt_iff_lt_toReal hr0 hItop).1 hI
  set ρ := P.rnDeriv (μ.prod q) with hρ
  have hρm : Measurable ρ := Measure.measurable_rnDeriv _ _
  have h1 : ∀ᵐ x ∂μ, ∫⁻ y, ρ (x, y) ∂q ≤ 1 :=
    ae_lintegral_rnDeriv_prod_le_one P μ (Measure.fst_compProd _ _) q hac
  have hpos : ∀ᵐ z ∂P, 0 < ρ z ∧ ρ z < ⊤ :=
    (Measure.rnDeriv_pos hac).and (hac.ae_le (Measure.rnDeriv_lt_top P (μ.prod q)))
  refine ⟨fun n ↦ Measure.pi fun _ ↦ μ, fun n ↦ inferInstance, hcost,
    fun n ↦ {z | ENNReal.ofReal (exp (r * n)) ≤ ∏ i, ρ (z.1 i, z.2 i)}, fun n ↦ ?_, fun n ↦ ?_, ?_⟩
  · exact measurableSet_le measurable_const (Finset.measurable_prod _ fun i _ ↦
      hρm.comp (by fun_prop))
  · rw [comp_pi_eq (fun _ ↦ μ) (fun _ ↦ κ₁) (hκ n)]
    exact ae_pi_section_le (fun _ ↦ μ) (fun _ ↦ q) (fun _ ↦ hρm) (fun _ ↦ h1) (r * n)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pi_sum_lt_zero P (measurable_llr _ _) hint hmean) (fun _ ↦ zero_le) fun n ↦ ?_
    have hBm : MeasurableSet {z : (Fin n → ℝ) × (Fin n → ℝ) |
        ENNReal.ofReal (exp (r * n)) ≤ ∏ i, ρ (z.1 i, z.2 i)} :=
      measurableSet_le measurable_const (Finset.measurable_prod _ fun i _ ↦
        hρm.comp (by fun_prop))
    change (Measure.pi (fun _ : Fin n ↦ μ) ⊗ₘ κ n) _ ≤ _
    rw [map_pi_compProd_eq (fun _ ↦ μ) (fun _ ↦ κ₁) (hκ n),
      Measure.map_apply (by fun_prop) hBm.compl]
    have hall : ∀ᵐ z ∂Measure.pi fun _ : Fin n ↦ P, ∀ i, 0 < ρ (z i) ∧ ρ (z i) < ⊤ :=
      eventually_all.2 fun i ↦ (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ P) i).ae hpos
    refine measure_mono_ae ?_
    filter_upwards [hall] with z hz hzB
    have hzB' : ¬ ENNReal.ofReal (exp (r * n)) ≤ ∏ i, ρ (z i) := hzB
    change ∑ i, llr P (μ.prod q) (z i) < r * n
    rw [not_le] at hzB'
    have h2 : ∏ i, ρ (z i) = ENNReal.ofReal (exp (∑ i, llr P (μ.prod q) (z i))) := by
      rw [exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (exp_pos _).le]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [llr, exp_log (ENNReal.toReal_pos (hz i).1.ne' (hz i).2.ne),
        ENNReal.ofReal_toReal (hz i).2.ne]
    rw [h2, ENNReal.ofReal_lt_ofReal_iff (exp_pos _)] at hzB'
    exact exp_lt_exp.1 hzB'

end InformationTheory
