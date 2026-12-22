module

public import InformationTheory.RateDistortion.CodingFans

/-! # Source codes for a stationary ergodic source and an average distance

The coding theorem for concentrated systems (`eventually_exists_sourceCode_of_concentrated`) is
applied to the systems of `eventually_exists_concentrated_system`: from a system of transmission of
the blocks of `n` samples, of mutual information `I` and evaluation `v`, it gives codes of the long
messages at every rate above `I / n` per sample whose evaluation is near `v`
(`eventually_exists_code_of_kernel`). The messages in none of the fans are recovered as the
reference letter, and add little to the evaluation because the distance of a sample from the
reference letter is integrable and has the same law at every time
(`exists_forall_setIntegral_blockDistortion_le`).

A source of rate `R` per unit of time for the fidelity `v` has, for some long block, a system whose
rate is within a small amount of the greatest lower bound `R`
(`exists_kernel_lt_of_hasRatePerTime`), and so concentrated systems at the rate `R` for all long
durations (`eventually_exists_concentrated_system_of_hasRatePerTime`). When `R` equals the capacity
`C > 0`, the code is used for a proportion `1 - s` of the samples only, near `1`, and the other
samples are recovered as the reference letter: the rate is below `C`, and the evaluation changes by
at most `s` times the average distance from the reference letter
(`exists_lt_eventually_exists_sourceCode`).

## Main statements

* `InformationTheory.exists_forall_setIntegral_blockDistortion_le`
* `InformationTheory.eventually_exists_code_of_kernel`
* `InformationTheory.exists_kernel_lt_of_hasRatePerTime`
* `InformationTheory.eventually_exists_concentrated_system_of_hasRatePerTime`
* `InformationTheory.exists_lt_eventually_exists_sourceCode`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal

namespace InformationTheory

/-- The part of an integrable nonnegative function above a high level has a small integral. -/
theorem exists_integral_max_sub_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {a : X → ℝ}
    (ha : Integrable a μ) (ha₀ : ∀ x, 0 ≤ a x) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℕ, ∫ x, max (a x - H) 0 ∂μ ≤ ε := by
  have h : Tendsto (fun H : ℕ ↦ ∫ x, max (a x - H) 0 ∂μ) atTop (𝓝 (∫ _, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence a (fun H ↦ ?_) ha (fun H ↦ ?_) ?_
    · exact ((ha.1.sub aestronglyMeasurable_const).sup aestronglyMeasurable_const)
    · refine ae_of_all _ fun x ↦ ?_
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [(Nat.cast_nonneg H : (0 : ℝ) ≤ H)]) (ha₀ x)
    · refine ae_of_all _ fun x ↦ tendsto_const_nhds.congr' ?_
      obtain ⟨m, hm⟩ := exists_nat_ge (a x)
      filter_upwards [eventually_ge_atTop m] with H hH
      have : (m : ℝ) ≤ H := by exact_mod_cast hH
      exact (max_eq_right (by linarith)).symm
  rw [integral_zero] at h
  exact (h.eventually (ge_mem_nhds hε)).exists

variable {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
  {X : ℤ → Ω → ℝ} {d : ℝ → ℝ → ℝ}

/-- **The messages of small probability**, recovered as the reference letter, have a small part in
the evaluation, uniformly in the length of the messages: the distance of a sample from the reference
letter is integrable and has the same law at every time. -/
theorem exists_forall_setIntegral_blockDistortion_le (hX : ∀ k, Measurable (X k))
    (hstat : IsStationarySequence X prob) (hd : Measurable (Function.uncurry d))
    (hd₀ : ∀ x y, 0 ≤ d x y) {y₀ : ℝ} (href : Integrable (fun ω ↦ d (X 0 ω) y₀) prob) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ξ > 0, ∀ (N : ℕ) (U : Set (Fin N → ℝ)), MeasurableSet U →
      (prob.map (sampleBlock X N)).real U ≤ ξ →
        ∫ x in U, blockDistortion d x (fun _ ↦ y₀) ∂(prob.map (sampleBlock X N)) ≤ ε := by
  have hprob := isProbabilityMeasure_map_sampleBlock (prob := prob) hX
  let a : ℝ → ℝ := fun t ↦ d t y₀
  have ha₀ : ∀ t, 0 ≤ a t := fun t ↦ hd₀ t y₀
  have ham : Measurable a := hd.comp measurable_prodMk_right
  have hai : Integrable a (prob.map (X 0)) :=
    (integrable_map_measure ham.aestronglyMeasurable (hX 0).aemeasurable).2 href
  have hprob0 : IsProbabilityMeasure (prob.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).2 inferInstance
  obtain ⟨H, hH⟩ := exists_integral_max_sub_le hai ha₀ (ε := ε / 2) (by positivity)
  refine ⟨ε / (2 * (H + 1)), by positivity, fun N U hU hUξ ↦ ?_⟩
  set νN := prob.map (sampleBlock X N) with hνN
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0
    simp [blockDistortion, hε.le]
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hxi : ∀ i : Fin N, Integrable (fun x : Fin N → ℝ ↦ a (x i)) νN := fun i ↦
    (measurePreserving_sample hX hstat i).integrable_comp_of_integrable hai
  have hmi : Integrable (fun t ↦ max (a t - H) 0) (prob.map (X 0)) :=
    (hai.sub (integrable_const _)).sup (integrable_const _)
  have hxm : ∀ i : Fin N, Integrable (fun x : Fin N → ℝ ↦ max (a (x i) - H) 0) νN := fun i ↦
    (measurePreserving_sample hX hstat i).integrable_comp_of_integrable hmi
  have h1 : ∀ i : Fin N, ∫ x in U, a (x i) ∂νN ≤ ε := fun i ↦ by
    calc ∫ x in U, a (x i) ∂νN ≤ ∫ x in U, (max (a (x i) - H) 0 + H) ∂νN :=
          integral_mono (hxi i).integrableOn
            ((hxm i).integrableOn.add (integrable_const _)) fun x ↦ by
              linarith [le_max_left (a (x i) - H) 0]
      _ = ∫ x in U, max (a (x i) - H) 0 ∂νN + νN.real U * H := by
          rw [integral_add (hxm i).integrableOn (integrable_const _)]
          simp
      _ ≤ ε / 2 + ε / (2 * (H + 1)) * H := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_right hUξ (Nat.cast_nonneg _))
          refine (setIntegral_le_integral (hxm i) (ae_of_all _ fun x ↦ le_max_right _ _)).trans ?_
          refine le_trans (le_of_eq ?_) hH
          exact integral_comp_of_preserving (measurePreserving_sample hX hstat i)
            (f := fun t ↦ max (a t - H) 0) hmi.1
      _ ≤ ε := by
          have h2 : ε / (2 * (H + 1)) * H ≤ ε / 2 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [(Nat.cast_nonneg H : (0 : ℝ) ≤ H)]
          linarith
  calc ∫ x in U, blockDistortion d x (fun _ ↦ y₀) ∂νN
      = (∑ i, ∫ x in U, a (x i) ∂νN) / N := by
        simp only [blockDistortion]
        rw [integral_div, integral_finsetSum _ fun i _ ↦ (hxi i).integrableOn]
    _ ≤ (∑ _i : Fin N, ε) / N := by gcongr; exact h1 _
    _ = ε := by simp [hN'.ne']

/-- **Codes from the fans.** For a system of transmission `κ` of the blocks of `n` samples of a
stationary ergodic source, of finite mutual information `I` and finite evaluation `v`, for a
continuous nonnegative distance with a reference letter: for every `ε > 0` and every large `N`,
there is a code of the messages of `N` samples into at most `exp (N (I / n + ε))` numbers whose
evaluation is at most `v + ε`, all its recovered letters lying in a finite set `F` that does not
depend on `N`. -/
theorem eventually_exists_code_of_kernel (hX : ∀ k, Measurable (X k))
    (herg : IsErgodicSequence X prob) (hd : Continuous (Function.uncurry d))
    (hd₀ : ∀ x y, 0 ≤ d x y) {y₀ : ℝ} (href : Integrable (fun ω ↦ d (X 0 ω) y₀) prob) {n : ℕ}
    (hn : 0 < n) {κ : Kernel (Fin n → ℝ) (Fin n → ℝ)} [IsMarkovKernel κ]
    (hκ : Integrable (fun z ↦ blockDistortion d z.1 z.2) (prob.map (sampleBlock X n) ⊗ₘ κ))
    (hI : mutualInfoMeasure (prob.map (sampleBlock X n) ⊗ₘ κ) ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset ℝ, ∀ᶠ N : ℕ in atTop,
      ∃ (M : ℕ) (f : (Fin N → ℝ) → Fin M) (g : Fin M → Fin N → ℝ),
      (M : ℝ) ≤
        exp (N * ((mutualInfoMeasure (prob.map (sampleBlock X n) ⊗ₘ κ)).toReal / n + ε)) ∧
      Measurable f ∧ (∀ m i, g m i ∈ F) ∧
      Integrable (fun x ↦ blockDistortion d x (g (f x))) (prob.map (sampleBlock X N)) ∧
      ∫ x, blockDistortion d x (g (f x)) ∂(prob.map (sampleBlock X N)) ≤
        ∫ z, blockDistortion d z.1 z.2 ∂(prob.map (sampleBlock X n) ⊗ₘ κ) + ε := by
  have hprob := isProbabilityMeasure_map_sampleBlock (prob := prob) hX
  have hstat : IsStationarySequence X prob := herg.toMeasurePreserving
  obtain ⟨F, hyF, hsys⟩ := eventually_exists_concentrated_system hX herg hd hd₀ href hn hκ hI
    (half_pos hε)
  refine ⟨F, ?_⟩
  have hai : Integrable (fun t ↦ d t y₀) (prob.map (X 0)) :=
    (integrable_map_measure (hd.comp (Continuous.prodMk_left y₀)).aestronglyMeasurable
      (hX 0).aemeasurable).2 href
  have h := eventually_exists_sourceCode_of_concentrated (τ := fun N : ℕ ↦ (N : ℝ))
    tendsto_natCast_atTop_atTop (μ := fun N ↦ prob.map (sampleBlock X N))
    (ρ := fun N ↦ blockDistortion d) (fun N ↦ measurable_uncurry_blockDistortion hd N)
    (fun N x y ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦ hd₀ _ _) (Nat.cast_nonneg _))
    (S := fun N ↦ {y | ∀ i, y i ∈ F}) (fun N ↦ by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i ↦ (Finset.measurableSet _).preimage (measurable_pi_apply i))
    (y₀ := fun N _ ↦ y₀) (fun N _ ↦ hyF)
    (Eventually.of_forall fun N ↦ (integrable_finsetSum _ fun i _ ↦
      (measurePreserving_sample hX hstat i).integrable_comp_of_integrable hai).div_const _)
    (fun ε hε ↦ by
      obtain ⟨ξ, hξ, h⟩ := exists_forall_setIntegral_blockDistortion_le hX hstat hd.measurable hd₀
        href hε
      exact ⟨ξ, hξ, Eventually.of_forall h⟩)
    hsys (add_nonneg (div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)) (half_pos hε).le)
    (add_lt_add_right (half_lt_self hε) _) (half_pos hε)
  filter_upwards [h] with N hN
  obtain ⟨M, f, g, hM, hf, hg, hi, hle⟩ := hN
  exact ⟨M, f, g, by rwa [mul_comm] at hM, hf, hg, hi, hle.trans_eq (by ring)⟩

/-- A source of rate `R` per unit of time for the fidelity `v` has, for some long block, a system of
fidelity `v` whose rate is within `ε` of `R`. -/
theorem exists_kernel_lt_of_hasRatePerTime {ν : (n : ℕ) → Measure (Fin n → ℝ)}
    {ρ : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ} {W v R : ℝ} (hW : 0 < W)
    (hR : HasRatePerTime ν ρ W v R) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (_ : 0 < n) (κ : Kernel (Fin n → ℝ) (Fin n → ℝ)) (_ : IsMarkovKernel κ)
      (_ : Integrable (fun z ↦ ρ n z.1 z.2) (ν n ⊗ₘ κ)) (_ : ∫ z, ρ n z.1 z.2 ∂(ν n ⊗ₘ κ) = v),
      mutualInfoMeasure (ν n ⊗ₘ κ) < ENNReal.ofReal ((R + ε) * (n / (2 * W))) := by
  have h2W : 0 < 2 * W := by positivity
  have hTn : Tendsto (fun n : ℕ ↦ (n : ℝ) / (2 * W)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const h2W
  have h1 := hR.2.comp hTn
  have h2 : ENNReal.ofReal R < ENNReal.ofReal (R + ε) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith [hR.1])).2 (by linarith)
  obtain ⟨n, h3, hn⟩ := ((h1.eventually (gt_mem_nhds h2)).and (eventually_gt_atTop 0)).exists
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hfl : ⌊2 * W * ((n : ℝ) / (2 * W))⌋₊ = n := by
    rw [mul_div_cancel₀ _ h2W.ne', Nat.floor_natCast]
  simp only [Function.comp_apply] at h3
  rw [hfl] at h3
  have hT0 : 0 < (n : ℝ) / (2 * W) := by positivity
  rw [ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.2 hT0).ne')
    (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul (by linarith [hR.1])] at h3
  simp only [rateAtFidelity, iInf_lt_iff] at h3
  obtain ⟨κ, hκM, hκi, hκv, hκI⟩ := h3
  exact ⟨n, hn, κ, hκM, hκi, hκv, hκI⟩

/-- **The systems of a source of rate `R` are concentrated.** For a stationary ergodic source of
rate `R` per unit of time for the fidelity `v`, with a continuous nonnegative distance and a
reference letter: for every `ε > 0` and all large `T` there is a system of transmission of the
`⌊2WT⌋` samples of the time `T` whose information density exceeds `(R + ε) T`, and whose evaluation
exceeds `v + ε`, with probabilities at most `ε`. -/
theorem eventually_exists_concentrated_system_of_hasRatePerTime (hX : ∀ k, Measurable (X k))
    (herg : IsErgodicSequence X prob) (hd : Continuous (Function.uncurry d))
    (hd₀ : ∀ x y, 0 ≤ d x y) (href : ∃ y₀, Integrable (fun ω ↦ d (X 0 ω) y₀) prob) {W v R : ℝ}
    (hW : 0 < W)
    (hR : HasRatePerTime (fun n ↦ prob.map (sampleBlock X n)) (fun _ ↦ blockDistortion d) W v R)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∃ κ : Kernel (Fin ⌊2 * W * T⌋₊ → ℝ) (Fin ⌊2 * W * T⌋₊ → ℝ), IsMarkovKernel κ ∧
      prob.map (sampleBlock X ⌊2 * W * T⌋₊) ⊗ₘ κ ≪ (prob.map (sampleBlock X ⌊2 * W * T⌋₊)).prod
        (κ ∘ₘ prob.map (sampleBlock X ⌊2 * W * T⌋₊)) ∧
      (prob.map (sampleBlock X ⌊2 * W * T⌋₊) ⊗ₘ κ).real {z | (R + ε) * T <
        llr (prob.map (sampleBlock X ⌊2 * W * T⌋₊) ⊗ₘ κ)
          ((prob.map (sampleBlock X ⌊2 * W * T⌋₊)).prod
            (κ ∘ₘ prob.map (sampleBlock X ⌊2 * W * T⌋₊))) z} ≤ ε ∧
      (prob.map (sampleBlock X ⌊2 * W * T⌋₊) ⊗ₘ κ).real {z |
        v + ε < blockDistortion d z.1 z.2} ≤ ε := by
  obtain ⟨y₀, href⟩ := href
  have h2W : 0 < 2 * W := by positivity
  obtain ⟨n, hn, κ, hκM, hκi, hκv, hκI⟩ := exists_kernel_lt_of_hasRatePerTime hW hR (half_pos hε)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set I := (mutualInfoMeasure (prob.map (sampleBlock X n) ⊗ₘ κ)).toReal with hIdef
  have hIR : I / n ≤ (R + ε / 2) / (2 * W) := by
    have h1 : I ≤ (R + ε / 2) * (n / (2 * W)) :=
      ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by linarith [hR.1]) (by positivity)) hκI.le
    rw [div_le_iff₀ hn']
    exact h1.trans_eq (by ring)
  set η := min (ε / 2) (ε / (8 * W)) with hη'
  have hη : 0 < η := by positivity
  have hη1 : η ≤ ε / 2 := min_le_left _ _
  have hη2 : η * (4 * W) ≤ ε / 2 := by
    calc η * (4 * W) ≤ ε / (8 * W) * (4 * W) := by gcongr; exact min_le_right _ _
      _ = ε / 2 := by field_simp; ring
  obtain ⟨F, -, hF⟩ := eventually_exists_concentrated_system hX herg hd hd₀ href hn hκi
    (hκI.trans ENNReal.ofReal_lt_top).ne hη
  have hNT : Tendsto (fun T : ℝ ↦ ⌊2 * W * T⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop h2W)
  filter_upwards [hNT.eventually (hF η hη), eventually_ge_atTop 0] with T hT hT0
  obtain ⟨κN, hκN, hac, -, hI, hv⟩ := hT
  have hprob := isProbabilityMeasure_map_sampleBlock (prob := prob) hX
  refine ⟨κN, hκN, hac, (measureReal_mono fun z hz ↦ ?_).trans (hI.trans (by linarith)),
    (measureReal_mono fun z hz ↦ ?_).trans (hv.trans (by linarith))⟩
  · rw [Set.mem_ofPred_eq] at hz ⊢
    refine lt_of_le_of_lt ?_ hz
    have h1 : (⌊2 * W * T⌋₊ : ℝ) ≤ 2 * W * T := Nat.floor_le (by positivity)
    have h2 : 0 ≤ (R + ε / 2) / (2 * W) := div_nonneg (by linarith [hR.1]) h2W.le
    calc (I / n + η + η) * ⌊2 * W * T⌋₊ ≤ ((R + ε / 2) / (2 * W) + η + η) * (2 * W * T) := by
          gcongr
      _ = (R + ε / 2 + η * (4 * W)) * T := by field_simp; ring
      _ ≤ (R + ε) * T := mul_le_mul_of_nonneg_right (by linarith) hT0
  · rw [Set.mem_ofPred_eq] at hz ⊢
    rw [hκv]
    linarith

/-- **Codes at a rate below the capacity.** For a stationary ergodic source of rate `R` per unit of
time for the fidelity `v`, with a continuous nonnegative distance and a reference letter, and
`0 < C` with `R ≤ C`: for every `δ > 0` there is `C' < C` such that, for all large `T`, a code of
the messages of the time `T` into at most `exp (C' T)` numbers has an evaluation at most `v + δ`.
The recovered letters of these codes lie in a finite set `F` that does not depend on `T`. -/
theorem exists_lt_eventually_exists_sourceCode (hX : ∀ k, Measurable (X k))
    (herg : IsErgodicSequence X prob) (hd : Continuous (Function.uncurry d))
    (hd₀ : ∀ x y, 0 ≤ d x y) (href : ∃ y₀, Integrable (fun ω ↦ d (X 0 ω) y₀) prob) {W v R C : ℝ}
    (hW : 0 < W)
    (hR : HasRatePerTime (fun n ↦ prob.map (sampleBlock X n)) (fun _ ↦ blockDistortion d) W v R)
    (hC : 0 < C) (hRC : R ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C' < C, ∃ F : Finset ℝ, ∀ᶠ T in atTop, ∃ (M : ℕ) (f : (Fin ⌊2 * W * T⌋₊ → ℝ) → Fin M)
      (g : Fin M → Fin ⌊2 * W * T⌋₊ → ℝ),
      (M : ℝ) ≤ exp (C' * T) ∧ Measurable f ∧ (∀ m i, g m i ∈ F) ∧
      Integrable (fun x ↦ blockDistortion d x (g (f x))) (prob.map (sampleBlock X ⌊2 * W * T⌋₊)) ∧
      ∫ x, blockDistortion d x (g (f x)) ∂(prob.map (sampleBlock X ⌊2 * W * T⌋₊)) ≤ v + δ := by
  classical
  obtain ⟨y₀, href⟩ := href
  have hprob := isProbabilityMeasure_map_sampleBlock (prob := prob) hX
  have hstat : IsStationarySequence X prob := herg.toMeasurePreserving
  have h2W : 0 < 2 * W := by positivity
  let a : ℝ → ℝ := fun t ↦ d t y₀
  have ha₀ : ∀ t, 0 ≤ a t := fun t ↦ hd₀ t y₀
  have ham : Measurable a := (hd.comp (Continuous.prodMk_left y₀)).measurable
  have hai : Integrable a (prob.map (X 0)) :=
    (integrable_map_measure ham.aestronglyMeasurable (hX 0).aemeasurable).2 href
  set A := ∫ t, a t ∂(prob.map (X 0)) with hA
  have hA0 : 0 ≤ A := integral_nonneg ha₀
  -- the proportion of the samples that are recovered as the reference letter
  obtain ⟨s, hs0, hs1, hsA⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ s * A ≤ δ / 4 := by
    refine ⟨min (1 / 2) (δ / (4 * (A + 1))), lt_min (by norm_num) (by positivity),
      (min_le_left _ _).trans_lt (by norm_num), ?_⟩
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hA0).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨ε, hε, hεδ, hεC⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ / 2 ∧
      (1 - s) * (R + ε + 2 * W * ε) < C := by
    have h1 : (1 - s) * R < C := by
      have : (1 - s) * R ≤ (1 - s) * C := mul_le_mul_of_nonneg_left hRC (by linarith)
      nlinarith
    have h2 : Tendsto (fun ε : ℝ ↦ (1 - s) * (R + ε + 2 * W * ε)) (𝓝[>] 0)
        (𝓝 ((1 - s) * R)) := by
      have h3 : Continuous fun ε : ℝ ↦ (1 - s) * (R + ε + 2 * W * ε) := by fun_prop
      have h4 := (h3.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using h4
    obtain ⟨ε, h3, h4, h5⟩ := ((h2.eventually (gt_mem_nhds h1)).and
      ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).and
        (nhdsWithin_le_nhds (ge_mem_nhds (by positivity : 0 < δ / 2))))).exists
    exact ⟨ε, h4, h5, h3⟩
  -- a system of transmission of a long block whose rate is near the greatest lower bound
  obtain ⟨n, hn, κ, hκM, hκi, hκv, hκI⟩ := exists_kernel_lt_of_hasRatePerTime hW hR hε
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hI : mutualInfoMeasure (prob.map (sampleBlock X n) ⊗ₘ κ) ≠ ⊤ :=
    (hκI.trans ENNReal.ofReal_lt_top).ne
  obtain ⟨F, hcode⟩ := eventually_exists_code_of_kernel hX herg hd hd₀ href hn hκi hI hε
  rw [hκv] at hcode
  set I := (mutualInfoMeasure (prob.map (sampleBlock X n) ⊗ₘ κ)).toReal with hIdef
  have hIR : I / n ≤ (R + ε) / (2 * W) := by
    have h1 : I ≤ (R + ε) * (n / (2 * W)) :=
      ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by linarith [hR.1]) (by positivity)) hκI.le
    rw [div_le_iff₀ hn']
    exact h1.trans_eq (by ring)
  have hv0 : 0 ≤ v := by
    rw [← hκv]
    exact integral_nonneg fun z ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦ hd₀ _ _) hn'.le
  refine ⟨(1 - s) * (R + ε + 2 * W * ε), hεC, insert y₀ F, ?_⟩
  have hNT : Tendsto (fun T : ℝ ↦ ⌊2 * W * T⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop h2W)
  have hN'T : Tendsto (fun N : ℕ ↦ ⌊(1 - s) * N⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith : 0 < 1 - s))
  have hlarge : ∀ᶠ N : ℕ in atTop, A / N ≤ δ / 4 :=
    (tendsto_const_div_atTop_nhds_zero_nat _).eventually (ge_mem_nhds (by positivity))
  filter_upwards [hNT.eventually (hN'T.eventually hcode), hNT.eventually hlarge,
    hNT.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with T hT hTA hTN hT0
  set N := ⌊2 * W * T⌋₊ with hNdef
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hTN
  set N' := ⌊(1 - s) * N⌋₊ with hN'def
  have hsN : 0 ≤ (1 - s) * (N : ℝ) := mul_nonneg (by linarith) hN'.le
  have hN'le : (N' : ℝ) ≤ (1 - s) * N := Nat.floor_le hsN
  have hN'ge : (1 - s) * N - 1 < N' := Nat.sub_one_lt_floor _
  have hN'N : N' ≤ N := by
    have : (N' : ℝ) ≤ N := hN'le.trans (by nlinarith)
    exact_mod_cast this
  obtain ⟨M, f, g, hM, hf, hgF, hint, hval⟩ := hT
  -- the first `N'` samples
  let p : (Fin N → ℝ) → Fin N' → ℝ := fun x j ↦ x (Fin.castLE hN'N j)
  have hpm : Measurable p := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hp : MeasurePreserving p (prob.map (sampleBlock X N)) (prob.map (sampleBlock X N')) := by
    refine ⟨hpm, ?_⟩
    rw [Measure.map_map hpm (measurable_sampleBlock hX N)]
    rfl
  let g' : Fin M → Fin N → ℝ := fun m i ↦ if h : (i : ℕ) < N' then g m ⟨i, h⟩ else y₀
  let J : Finset (Fin N) := Finset.univ.filter fun i ↦ ¬ (i : ℕ) < N'
  have hsum : ∀ (m : Fin M) (x : Fin N → ℝ), ∑ i, d (x i) (g' m i) =
      ∑ j, d (p x j) (g m j) + ∑ i ∈ J, a (x i) := fun m x ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ fun i : Fin N ↦ (i : ℕ) < N']
    congr 1
    · refine (Finset.sum_bij (fun j _ ↦ Fin.castLE hN'N j) (fun j _ ↦ ?_) (fun j _ j' _ h ↦ ?_)
        (fun i hi ↦ ?_) fun j _ ↦ ?_).symm
      · simp
      · exact Fin.castLE_injective hN'N h
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
      · simp [g', p]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have : ¬ (i : ℕ) < N' := (Finset.mem_filter.1 hi).2
      simp [g', this, a]
  have hJ : (J.card : ℝ) ≤ s * N + 1 := by
    have h1 : J.card + N' = N := by
      have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
        fun i ↦ (i : ℕ) < N'
      have h3 : (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < N').card = N' := by
        rw [Fin.card_filter_val_lt]
        exact min_eq_right hN'N
      rw [h3, Finset.card_univ, Fintype.card_fin] at h2
      simp only [J]
      omega
    have h4 : (J.card : ℝ) + N' = N := by exact_mod_cast h1
    linarith
  have hxi : ∀ i : Fin N, Integrable (fun x : Fin N → ℝ ↦ a (x i))
      (prob.map (sampleBlock X N)) := fun i ↦
    (measurePreserving_sample hX hstat i).integrable_comp_of_integrable hai
  have hJi : Integrable (fun x : Fin N → ℝ ↦ ∑ i ∈ J, a (x i)) (prob.map (sampleBlock X N)) :=
    integrable_finsetSum _ fun i _ ↦ hxi i
  have hJA : ∫ x, ∑ i ∈ J, a (x i) ∂(prob.map (sampleBlock X N)) = J.card * A := by
    rw [integral_finsetSum _ fun i _ ↦ hxi i, Finset.sum_congr rfl fun i _ ↦
      integral_comp_of_preserving (measurePreserving_sample hX hstat i) hai.1]
    rw [Finset.sum_const, nsmul_eq_mul]
  have hsum' : ∀ (m : Fin M) (x : Fin N → ℝ), blockDistortion d x (g' m) =
      N' / N * blockDistortion d (p x) (g m) + (∑ i ∈ J, a (x i)) / N := fun m x ↦ by
    rw [blockDistortion, hsum, add_div, blockDistortion]
    congr 1
    rcases Nat.eq_zero_or_pos N' with h0 | h0
    · have : ∑ j, d (p x j) (g m j) = 0 := by
        have : IsEmpty (Fin N') := by rw [h0]; infer_instance
        exact Finset.sum_of_isEmpty _
      rw [this]; simp
    · have h0' : (N' : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
      field_simp
  have hi1 : Integrable (fun x ↦ (N' : ℝ) / N * blockDistortion d (p x) (g (f (p x))))
      (prob.map (sampleBlock X N)) :=
    (hp.integrable_comp_of_integrable hint).const_mul _
  have hgF' : ∀ m i, g' m i ∈ insert y₀ F := fun m i ↦ by
    simp only [g']
    split_ifs with h
    · exact Finset.mem_insert_of_mem (hgF _ _)
    · exact Finset.mem_insert_self _ _
  refine ⟨M, fun x ↦ f (p x), g', ?_, hf.comp hpm, hgF', ?_, ?_⟩
  · refine hM.trans (exp_le_exp.2 ?_)
    have h1 : I / n + ε ≤ (R + ε + 2 * W * ε) / (2 * W) := by
      refine (add_le_add_left hIR ε).trans_eq ?_
      field_simp
    have h2 : (N' : ℝ) ≤ (1 - s) * (2 * W * T) :=
      hN'le.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by linarith))
    have h3 : 0 ≤ I / n + ε := add_nonneg (div_nonneg ENNReal.toReal_nonneg hn'.le) hε.le
    calc (N' : ℝ) * (I / n + ε) ≤ (1 - s) * (2 * W * T) * ((R + ε + 2 * W * ε) / (2 * W)) :=
          mul_le_mul h2 h1 h3 (mul_nonneg (by linarith) (by positivity))
      _ = (1 - s) * (R + ε + 2 * W * ε) * T := by field_simp
  · simp only [hsum']
    exact hi1.add (hJi.div_const _)
  · simp only [hsum']
    rw [integral_add hi1 (hJi.div_const _), integral_const_mul, integral_div, hJA]
    have h1 : ∫ x, blockDistortion d (p x) (g (f (p x))) ∂(prob.map (sampleBlock X N)) ≤ v + ε := by
      rw [integral_comp_of_preserving hp (f := fun x ↦ blockDistortion d x (g (f x))) hint.1]
      exact hval
    have h2 : (N' : ℝ) / N ≤ 1 := by
      rw [div_le_one hN']; exact_mod_cast hN'N
    have h3 : (N' : ℝ) / N * ∫ x, blockDistortion d (p x) (g (f (p x)))
        ∂(prob.map (sampleBlock X N)) ≤ v + ε := by
      calc _ ≤ (N' : ℝ) / N * (v + ε) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ 1 * (v + ε) := mul_le_mul_of_nonneg_right h2 (by linarith)
        _ = v + ε := one_mul _
    have h4 : (J.card : ℝ) * A / N ≤ s * A + A / N := by
      calc (J.card : ℝ) * A / N ≤ (s * N + 1) * A / N := by gcongr
        _ = s * A + A / N := by field_simp
    linarith

end InformationTheory
