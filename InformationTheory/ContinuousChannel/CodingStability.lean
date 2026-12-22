module

public import InformationTheory.ContinuousChannel.Coding

/-! # Codes and information stability

A family of channels `κ n` on the blocks of `n` samples, with the signals `A n` allowed as
codewords, is information stable from below up to `C` when for every `R < C` there are input laws
`μ n`, concentrated on `A n`, under which the information density
`log d(μ n ⊗ₘ κ n) / d(μ n × (κ n ∘ₘ μ n))` exceeds `(R / 2W) n` with probability tending to `1`.
This is sufficient for codes at every rate below `C`
(`InformationTheory.eventually_exists_channelCode_of_informationStable`), and it is necessary: under
the uniform law on the codewords of a code of `M` messages and maximal error probability `ε`, the
information density is at most `γ` with probability at most `ε + e^γ / M`. Indeed the pairs of a
codeword and a signal decoded as its message have a probability at least `1 - ε` under the joint
law, and at most `1 / M` when the codeword and the received signal are independent.

Codes at every rate below `C` also give a lower bound for the capacity: if `C` is the capacity per
unit of time under some constraint, such as an average power, that all the laws carried by `A n`
satisfy, then `C` is the capacity per unit of time under the laws carried by `A n`, by Fano's
inequality.

## Main statements

* `InformationTheory.exists_informationStable_of_channelCode`: codes at every rate below `C` make
  the channels information stable from below up to `C`.
* `InformationTheory.hasCapacityPerTime_of_channelCode`: the capacity over the laws carried by the
  signals allowed as codewords.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal

namespace InformationTheory

/-- The probability under `P` that the logarithm of `dP / dQ` is at most `γ` is at most
`P Bᶜ + e^γ Q B`, for every set `B`. -/
private theorem measure_llr_le_add {α : Type*} [MeasurableSpace α] {P Q : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hac : P ≪ Q) (B : Set α) (γ : ℝ) :
    P {z | llr P Q z ≤ γ} ≤ P Bᶜ + ENNReal.ofReal (exp γ) * Q B := by
  set L := {z | llr P Q z ≤ γ}
  have hL : MeasurableSet L := measurableSet_le (measurable_llr P Q) measurable_const
  have h1 : P (L ∩ B) ≤ ENNReal.ofReal (exp γ) * Q B := by
    calc P (L ∩ B) ≤ P (L ∩ toMeasurable Q B) := measure_mono (by
          gcongr; exact subset_toMeasurable Q B)
      _ = ∫⁻ z in L ∩ toMeasurable Q B, P.rnDeriv Q z ∂Q :=
          (Measure.setLIntegral_rnDeriv hac _).symm
      _ ≤ ∫⁻ _ in L ∩ toMeasurable Q B, ENNReal.ofReal (exp γ) ∂Q := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_of_ae (Measure.rnDeriv_lt_top P Q),
            ae_restrict_mem (hL.inter (measurableSet_toMeasurable Q B))] with z hz hzL
          rcases eq_or_ne (P.rnDeriv Q z) 0 with h0 | h0
          · rw [h0]; exact zero_le
          · have hpos := ENNReal.toReal_pos h0 hz.ne
            have h2 : log (P.rnDeriv Q z).toReal ≤ γ := hzL.1
            rw [← ENNReal.ofReal_toReal hz.ne]
            exact ENNReal.ofReal_le_ofReal ((log_le_iff_le_exp hpos).1 h2)
      _ ≤ ENNReal.ofReal (exp γ) * Q (toMeasurable Q B) := by
          rw [setLIntegral_const]
          gcongr
          exact Set.inter_subset_right
      _ = _ := by rw [measure_toMeasurable]
  calc P L ≤ P (Bᶜ ∪ (L ∩ B)) := measure_mono fun z hz ↦ by
        by_cases h : z ∈ B
        · exact Or.inr ⟨hz, h⟩
        · exact Or.inl h
    _ ≤ _ := (measure_union_le _ _).trans (by gcongr)

/-- Under the uniform law on the codewords of a code of `M` messages, distinct codewords and maximal
error probability at most `ε`, the information density is at most `γ` with probability at most
`ε + e^γ / M`. -/
private theorem compProd_llr_le_of_channelCode {X Y : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] {M : ℕ} (hM : 0 < M)
    (κ : Kernel X Y) [IsMarkovKernel κ] (code : ChannelCode X Y M)
    (hD : ∀ m, MeasurableSet (code.decodingSet m)) {ε : ℝ≥0∞} (hε : code.maxErrorProb κ ≤ ε)
    (hinj : Function.Injective code.codeword) (γ : ℝ) :
    let μ := (uniformMessage M).map code.codeword
    μ ⊗ₘ κ ≪ μ.prod (κ ∘ₘ μ) ∧
      (μ ⊗ₘ κ) {z | llr (μ ⊗ₘ κ) (μ.prod (κ ∘ₘ μ)) z ≤ γ} ≤
        ε + ENNReal.ofReal (exp γ) / M := by
  intro μ
  have hu := isProbabilityMeasure_uniformMessage hM
  have hc : Measurable code.codeword := measurable_of_countable _
  have hμ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 inferInstance
  have hM0 : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast hM.ne'
  have hMt : (M : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  -- the laws of the received signal
  have hq : ∀ s, MeasurableSet s → (κ ∘ₘ μ) s = (∑ m, κ (code.codeword m) s) / M := fun s hs ↦ by
    rw [Measure.bind_apply hs κ.aemeasurable, lintegral_map (κ.measurable_coe hs) hc,
      lintegral_uniformMessage]
  have hle : ∀ m s, MeasurableSet s → κ (code.codeword m) s ≤ M * (κ ∘ₘ μ) s := fun m s hs ↦ by
    rw [hq s hs, ENNReal.mul_div_cancel hM0 hMt]
    exact Finset.single_le_sum (f := fun m ↦ κ (code.codeword m) s) (fun _ _ ↦ zero_le)
      (Finset.mem_univ m)
  have hac : μ ⊗ₘ κ ≪ μ.prod (κ ∘ₘ μ) := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
    rw [Measure.prod_apply hs, lintegral_map (measurable_measure_prodMk_left hs) hc,
      lintegral_uniformMessage, ENNReal.div_eq_zero_iff] at h0
    rw [Measure.compProd_apply hs,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hc, lintegral_uniformMessage,
      ENNReal.div_eq_zero_iff]
    refine Or.inl (Finset.sum_eq_zero fun m hm ↦ ?_)
    have h1 := (Finset.sum_eq_zero_iff.1 (h0.resolve_right hMt)) m hm
    have h2 := hle m _ (measurable_prodMk_left (x := code.codeword m) hs)
    rw [h1, mul_zero] at h2
    exact le_antisymm h2 zero_le
  refine ⟨hac, ?_⟩
  set B : Set (X × Y) := ⋃ m, {code.codeword m} ×ˢ code.decodingSet m with hB
  have hBm : MeasurableSet B := .iUnion fun m ↦ (measurableSet_singleton _).prod (hD m)
  have hsec : ∀ m, Prod.mk (code.codeword m) ⁻¹' B = code.decodingSet m := fun m ↦ by
    ext y
    simp only [hB, Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
    exact ⟨fun ⟨m', h, hy⟩ ↦ hinj h ▸ hy, fun hy ↦ ⟨m, rfl, hy⟩⟩
  have h1 : (μ ⊗ₘ κ) Bᶜ ≤ ε := by
    rw [Measure.compProd_apply hBm.compl,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hBm.compl) hc, lintegral_uniformMessage]
    refine ENNReal.div_le_of_le_mul ?_
    calc _ ≤ ∑ _m : Fin M, ε := Finset.sum_le_sum fun m _ ↦ by
          rw [Set.preimage_compl, hsec]
          exact (le_iSup (fun m ↦ code.errorProb κ m) m).trans hε
      _ = ε * M := by simp [mul_comm]
  have h2 : (μ.prod (κ ∘ₘ μ)) B ≤ 1 / M := by
    rw [Measure.prod_apply hBm, lintegral_map (measurable_measure_prodMk_left hBm) hc,
      lintegral_uniformMessage]
    gcongr
    simp only [hsec]
    have h3 : ∑ m, (κ ∘ₘ μ) (code.decodingSet m) = (κ ∘ₘ μ) (⋃ m, code.decodingSet m) := by
      rw [measure_iUnion code.pairwise_disjoint hD, tsum_fintype]
    rw [h3]
    exact prob_le_one
  refine (measure_llr_le_add hac B γ).trans ?_
  gcongr
  calc _ ≤ ENNReal.ofReal (exp γ) * (1 / M) := by gcongr
    _ = _ := by rw [mul_one_div]

/-- The codewords of a code of maximal error probability less than `1/2` are distinct. -/
private theorem injective_codeword_of_maxErrorProb_lt {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {M : ℕ} (κ : Kernel X Y) [IsMarkovKernel κ] (code : ChannelCode X Y M)
    (h : code.maxErrorProb κ < 2⁻¹) : Function.Injective code.codeword := by
  intro m m' hmm
  by_contra hne
  have h1 : ∀ m, κ (code.codeword m) (code.decodingSet m)ᶜ < 2⁻¹ := fun m ↦
    (le_iSup (fun m ↦ code.errorProb κ m) m).trans_lt h
  have h2 : (1 : ℝ≥0∞) ≤ κ (code.codeword m) (code.decodingSet m)ᶜ +
      κ (code.codeword m) (code.decodingSet m')ᶜ := by
    rw [← measure_univ (μ := κ (code.codeword m))]
    refine (measure_mono fun y _ ↦ ?_).trans (measure_union_le _ _)
    by_cases hy : y ∈ code.decodingSet m
    · exact Or.inr (Set.disjoint_left.1 (code.pairwise_disjoint hne) hy)
    · exact Or.inl hy
  have h3 := ENNReal.add_lt_add (h1 m) (h1 m')
  rw [ENNReal.inv_two_add_inv_two, ← hmm] at h3
  exact absurd h3 (not_lt.2 h2)

/-- **Codes make the channels information stable.** If for every rate `R < C` and `ε > 0`, for all
large `T`, there is a code of the `⌊2WT⌋` samples of the time `T` with at least `exp (RT)` codewords
in `A ⌊2WT⌋` and a maximal error probability at most `ε`, then for every `R < C` there are input
laws `μ n`, with `μ n (A n)ᶜ → 0`, under which the information density is at most `(R / 2W) n` with
probability tending to `0`. The laws are nearly those of the best codes of `n` samples: the uniform
laws on their codewords. This is the converse of
`InformationTheory.eventually_exists_channelCode_of_informationStable`. -/
theorem exists_informationStable_of_channelCode
    {κ : (n : ℕ) → Kernel (Fin n → ℝ) (Fin n → ℝ)} [∀ n, IsMarkovKernel (κ n)]
    {A : (n : ℕ) → Set (Fin n → ℝ)} {W C : ℝ} (hW : 0 < W)
    (hcodes : ∀ R < C, ∀ ε > 0, ∀ᶠ T in atTop, ∃ (M : ℕ)
      (code : ChannelCode (Fin ⌊2 * W * T⌋₊ → ℝ) (Fin ⌊2 * W * T⌋₊ → ℝ) M),
      exp (R * T) ≤ M ∧ (∀ m, MeasurableSet (code.decodingSet m)) ∧
      (∀ m, code.codeword m ∈ A ⌊2 * W * T⌋₊) ∧
      code.maxErrorProb (κ ⌊2 * W * T⌋₊) ≤ ENNReal.ofReal ε) :
    ∀ R < C, ∃ μ : (n : ℕ) → Measure (Fin n → ℝ), (∀ n, IsProbabilityMeasure (μ n)) ∧
      Tendsto (fun n : ℕ ↦ μ n (A n)ᶜ) atTop (𝓝 0) ∧
      (∀ n, μ n ⊗ₘ κ n ≪ (μ n).prod (κ n ∘ₘ μ n)) ∧
      Tendsto (fun n : ℕ ↦ (μ n ⊗ₘ κ n)
        {z | llr (μ n ⊗ₘ κ n) ((μ n).prod (κ n ∘ₘ μ n)) z ≤ R / (2 * W) * n}) atTop (𝓝 0) := by
  intro R hR
  have h2W : 0 < 2 * W := by positivity
  obtain ⟨R', hRR', hR'⟩ := exists_between hR
  -- the laws with a density, and what has to be small
  let G : (n : ℕ) → Set (Measure (Fin n → ℝ)) := fun n ↦
    {μ | IsProbabilityMeasure μ ∧ μ ⊗ₘ κ n ≪ μ.prod (κ n ∘ₘ μ)}
  let f : (n : ℕ) → Measure (Fin n → ℝ) → ℝ≥0∞ := fun n μ ↦ μ (A n)ᶜ + (μ ⊗ₘ κ n)
    {z | llr (μ ⊗ₘ κ n) (μ.prod (κ n ∘ₘ μ)) z ≤ R / (2 * W) * n}
  -- a code gives such a law
  have hcode : ∀ (n M : ℕ) (code : ChannelCode (Fin n → ℝ) (Fin n → ℝ) M) (ε : ℝ≥0∞), 0 < M →
      (∀ m, MeasurableSet (code.decodingSet m)) → (∀ m, code.codeword m ∈ A n) →
      code.maxErrorProb (κ n) ≤ ε → ε < 2⁻¹ →
      ⨅ μ ∈ G n, f n μ ≤ ε + ENNReal.ofReal (exp (R / (2 * W) * n)) / M := by
    intro n M code ε hM hD hA herr hε
    obtain ⟨h1, h2⟩ := compProd_llr_le_of_channelCode hM (κ n) code hD herr
      (injective_codeword_of_maxErrorProb_lt (κ n) code (herr.trans_lt hε)) (R / (2 * W) * n)
    have hu := isProbabilityMeasure_uniformMessage hM
    have hc : Measurable code.codeword := measurable_of_countable _
    have hμ : IsProbabilityMeasure ((uniformMessage M).map code.codeword) :=
      (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 inferInstance
    refine (iInf₂_le _ (show _ ∈ G n from ⟨hμ, h1⟩)).trans ?_
    have h3 : (uniformMessage M).map code.codeword (A n)ᶜ = 0 := by
      refine measure_mono_null (Set.compl_subset_compl.2 (Set.range_subset_iff.2 hA)) ?_
      rw [Measure.map_apply hc (Set.finite_range _).measurableSet.compl]
      have : code.codeword ⁻¹' (Set.range code.codeword)ᶜ = ∅ := by ext m; simp
      rw [this, measure_empty]
    simp only [f, h3, zero_add]
    exact h2
  -- so the infimum tends to zero
  have hinf : Tendsto (fun n ↦ ⨅ μ ∈ G n, f n μ) atTop (𝓝 0) := by
    have hT : Tendsto (fun n : ℕ ↦ (n : ℝ) / (2 * W)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_div_const h2W
    have he : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (exp (-((R' - R) * ((n : ℝ) / (2 * W))))))
        atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (tendsto_exp_neg_atTop_nhds_zero.comp
        (hT.const_mul_atTop (sub_pos.2 hRR')))
    refine ENNReal.tendsto_nhds_zero.2 fun η hη ↦ ?_
    obtain ⟨ε, hε, hεη⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε < min (η / 2) 2⁻¹ := by
      have : 0 < min (η / 2) 2⁻¹ := lt_min (ENNReal.half_pos hη.ne') (by simp)
      obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 this
      exact ⟨r, by exact_mod_cast hr0, by simpa using hr⟩
    filter_upwards [hT.eventually (hcodes R' hR' ε hε),
      ENNReal.tendsto_nhds_zero.1 he (η / 2) (ENNReal.half_pos hη.ne')] with n hn hn'
    have e : ⌊2 * W * ((n : ℝ) / (2 * W))⌋₊ = n := by
      rw [mul_div_cancel₀ _ h2W.ne', Nat.floor_natCast]
    rw [e] at hn
    obtain ⟨M, code, hM, hD, hA, herr⟩ := hn
    have hM0' : (0 : ℝ) < M := (exp_pos _).trans_le hM
    refine (hcode n M code _ (by exact_mod_cast hM0') hD hA herr
      (hεη.trans_le (min_le_right _ _))).trans ?_
    calc _ ≤ η / 2 + η / 2 := by
          refine add_le_add (hεη.le.trans (min_le_left _ _)) ?_
          · refine le_trans ?_ hn'
            rw [← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_div_of_pos hM0']
            refine ENNReal.ofReal_le_ofReal ?_
            rw [div_le_iff₀ hM0']
            calc exp (R / (2 * W) * n) =
                exp (-((R' - R) * (n / (2 * W)))) * exp (R' * (n / (2 * W))) := by
                  rw [← exp_add]; congr 1; ring
              _ ≤ _ := by gcongr
      _ = η := ENNReal.add_halves η
  -- laws that nearly attain the infimum
  have hne : ∀ n, ∃ μ ∈ G n, f n μ ≤ (⨅ μ ∈ G n, f n μ) + (n + 1 : ℝ≥0∞)⁻¹ := by
    intro n
    have h0 : ⨅ μ ∈ G n, f n μ ≠ ⊤ := by
      let triv : ChannelCode (Fin n → ℝ) (Fin n → ℝ) 1 :=
        ⟨fun _ ↦ 0, fun _ ↦ Set.univ, fun a b h ↦ absurd (Subsingleton.elim a b) h⟩
      obtain ⟨h1, -⟩ := compProd_llr_le_of_channelCode (ε := 1) one_pos (κ n) triv (fun _ ↦ .univ)
        (iSup_le fun _ ↦ prob_le_one) (Function.injective_of_subsingleton _) 0
      have hu := isProbabilityMeasure_uniformMessage one_pos
      have hμ : IsProbabilityMeasure ((uniformMessage 1).map triv.codeword) :=
        (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2
          inferInstance
      refine ne_top_of_le_ne_top (b := 1 + 1) (by simp) ((iInf₂_le _ (show _ ∈ G n from
        ⟨hμ, h1⟩)).trans ?_)
      exact add_le_add prob_le_one prob_le_one
    have h1 : ⨅ μ ∈ G n, f n μ < (⨅ μ ∈ G n, f n μ) + (n + 1 : ℝ≥0∞)⁻¹ :=
      ENNReal.lt_add_right h0 (by simp)
    simp only [iInf_lt_iff] at h1
    obtain ⟨μ, hμ, h⟩ := h1
    exact ⟨μ, hμ, h.le⟩
  choose μ hμ hμf using hne
  have hlim : Tendsto (fun n ↦ f n (μ n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (⨅ μ ∈ G n, f n μ) + (n + 1 : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
        ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
      push_cast at h2
      simpa using hinf.add h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le) hμf
  exact ⟨μ, fun n ↦ (hμ n).1,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
      fun n ↦ le_self_add, fun n ↦ (hμ n).2,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
      fun n ↦ le_add_self⟩

/-- **The capacity over the signals allowed as codewords.** Let `C` be the capacity per unit of time
under the constraints `S n`, which contain every law carried by `A n`. If for every rate `R < C` and
`ε > 0`, for all large `T`, there is a code of the `⌊2WT⌋` samples of the time `T` with at least
`exp (RT)` codewords in `A ⌊2WT⌋` and a maximal error probability at most `ε`, then `C` is also the
capacity per unit of time over the laws carried by `A n`. Proof: the uniform law on the codewords
is carried by `A ⌊2WT⌋`, and by Fano's inequality its rate is at least `(1 - ε) R T - log 2`. -/
theorem hasCapacityPerTime_of_channelCode {κ : (n : ℕ) → Kernel (Fin n → ℝ) (Fin n → ℝ)}
    [∀ n, IsMarkovKernel (κ n)] {A : (n : ℕ) → Set (Fin n → ℝ)}
    {S : (n : ℕ) → Set (Measure (Fin n → ℝ))} {W C : ℝ}
    (hS : ∀ n, {μ | IsProbabilityMeasure μ ∧ μ (A n)ᶜ = 0} ⊆ S n) (hC : HasCapacityPerTime κ S W C)
    (hcodes : ∀ R < C, ∀ ε > 0, ∀ᶠ T in atTop, ∃ (M : ℕ)
      (code : ChannelCode (Fin ⌊2 * W * T⌋₊ → ℝ) (Fin ⌊2 * W * T⌋₊ → ℝ) M),
      exp (R * T) ≤ M ∧ (∀ m, MeasurableSet (code.decodingSet m)) ∧
      (∀ m, code.codeword m ∈ A ⌊2 * W * T⌋₊) ∧
      code.maxErrorProb (κ ⌊2 * W * T⌋₊) ≤ ENNReal.ofReal ε) :
    HasCapacityPerTime κ (fun n ↦ {μ | IsProbabilityMeasure μ ∧ μ (A n)ᶜ = 0}) W C := by
  have hle : ∀ T : ℝ, channelCapacity (κ ⌊2 * W * T⌋₊)
      {μ | IsProbabilityMeasure μ ∧ μ (A ⌊2 * W * T⌋₊)ᶜ = 0} / ENNReal.ofReal T ≤
        channelCapacity (κ ⌊2 * W * T⌋₊) (S ⌊2 * W * T⌋₊) / ENNReal.ofReal T := fun T ↦
    ENNReal.div_le_div_right (biSup_mono fun μ hμ ↦ hS _ hμ) _
  refine ⟨hC.1, tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩⟩
  swap
  · filter_upwards [hC.2.eventually_lt_const ha] with T hT using (hle T).trans_lt hT
  -- a rate `r < C` above `a`, a rate `R` between `r` and `C`, and codes at the rate `R`
  obtain ⟨r, hr0, har, hrC⟩ := ENNReal.lt_iff_exists_real_btwn.1 ha
  have hrC' : r < C := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr0).1 hrC
  obtain ⟨R, hrR, hRC⟩ := exists_between hrC'
  have hR0 : 0 < R := hr0.trans_lt hrR
  set ε := (1 - r / R) / 2 with hε
  have hrR1 : r / R < 1 := (div_lt_one hR0).2 hrR
  have hε0 : 0 < ε := by simp only [hε]; linarith
  have hε1 : ε ≤ 1 := by
    have : 0 ≤ r / R := by positivity
    simp only [hε]; linarith
  have hgap : 0 < (1 - ε) * R - r := by
    have : r = r / R * R := by field_simp
    have h2 : (1 - ε) * R - r = (R - r) / 2 := by simp only [hε]; field_simp; ring
    rw [h2]; linarith
  filter_upwards [hcodes R hRC ε hε0, eventually_gt_atTop 0,
    (tendsto_id.const_mul_atTop hgap).eventually_ge_atTop (log 2),
    hC.2.eventually_lt_const ENNReal.ofReal_lt_top] with T ⟨M, code, hM, hD, hA, herr⟩ hT0 hT hfin
  have hTp : 0 < ENNReal.ofReal T := ENNReal.ofReal_pos.2 hT0
  have hM0' : (0 : ℝ) < M := (exp_pos _).trans_le hM
  have hM0 : 0 < M := by exact_mod_cast hM0'
  have hu := isProbabilityMeasure_uniformMessage hM0
  have hc : Measurable code.codeword := measurable_of_countable _
  set A' := A ⌊2 * W * T⌋₊
  -- the uniform law on the codewords is carried by the allowed signals
  have hmem : (uniformMessage M).map code.codeword ∈
      {μ : Measure (Fin ⌊2 * W * T⌋₊ → ℝ) | IsProbabilityMeasure μ ∧ μ A'ᶜ = 0} := by
    refine ⟨(Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 inferInstance,
      measure_mono_null (Set.compl_subset_compl.2 (Set.range_subset_iff.2 hA)) ?_⟩
    rw [Measure.map_apply hc (Set.finite_range _).measurableSet.compl]
    have : code.codeword ⁻¹' (Set.range code.codeword)ᶜ = ∅ := by ext m; simp
    rw [this, measure_empty]
  have hcap : channelCapacity (κ ⌊2 * W * T⌋₊)
      {μ | IsProbabilityMeasure μ ∧ μ A'ᶜ = 0} ≠ ⊤ := fun h ↦ by
    have h1 := (hle T).trans_lt hfin
    rw [h, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top] at h1
    exact absurd h1 (by simp)
  have hF := one_sub_mul_log_le_channelCapacity (κ ⌊2 * W * T⌋₊) hM0 hD code.pairwise_disjoint hmem
    hcap
  have he : ((∑ m, κ ⌊2 * W * T⌋₊ (code.codeword m) (code.decodingSet m)ᶜ) / (M : ℝ≥0∞)).toReal ≤
      ε := by
    refine ENNReal.toReal_le_of_le_ofReal hε0.le (ENNReal.div_le_of_le_mul ?_)
    calc _ ≤ ∑ _m : Fin M, ENNReal.ofReal ε := Finset.sum_le_sum fun m _ ↦
          (le_iSup (fun m ↦ code.errorProb (κ ⌊2 * W * T⌋₊) m) m).trans herr
      _ = ENNReal.ofReal ε * M := by simp [mul_comm]
  have hlog : R * T ≤ log M := (le_log_iff_exp_le hM0').2 hM
  have h1 : (1 - ε) * (R * T) ≤ (1 - ((∑ m, κ ⌊2 * W * T⌋₊ (code.codeword m)
      (code.decodingSet m)ᶜ) / (M : ℝ≥0∞)).toReal) * log M :=
    mul_le_mul (by linarith) hlog (by positivity) (by linarith)
  have h2 : r * T ≤ (channelCapacity (κ ⌊2 * W * T⌋₊)
      {μ | IsProbabilityMeasure μ ∧ μ A'ᶜ = 0}).toReal := by
    simp only [id] at hT
    nlinarith
  refine har.trans_le ?_
  rw [ENNReal.le_div_iff_mul_le (Or.inl hTp.ne') (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul hr0]
  exact (ENNReal.ofReal_le_iff_le_toReal hcap).2 h2

end InformationTheory
