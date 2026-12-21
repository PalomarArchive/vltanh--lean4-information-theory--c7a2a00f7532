module

public import InformationTheory.ContinuousChannel.Basic
public import InformationTheory.ContinuousChannel.CodingFeinstein
public import InformationTheory.RateDistortion.Divergence

/-! # Fano's inequality for codes

A code of `M` equally likely messages with codewords `c m` and disjoint decoding sets `D m` gives
an input law, the uniform law on the codewords. By data processing the mutual information between
the message and the received signal is at most the capacity `C` of the channel under a constraint
that this input law satisfies, and by Fano's inequality the frequency of errors `e` satisfies
`(1 - e) log M ≤ C + log 2`.

## Main statements

* `InformationTheory.one_sub_mul_log_le_channelCapacity`: Fano's inequality for a code.
* `InformationTheory.exists_pos_le_error_of_hasCapacityPerTime`: above the capacity per unit of
  time the frequency of errors stays above a positive constant.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal

namespace InformationTheory

section Fano

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {M : ℕ}

/-- The uniform law on the messages `0, …, M - 1`. -/
noncomputable def uniformMessage (M : ℕ) : Measure (Fin M) := (M : ℝ≥0∞)⁻¹ • Measure.count

theorem isProbabilityMeasure_uniformMessage (hM : 0 < M) :
    IsProbabilityMeasure (uniformMessage M) := by
  refine ⟨?_⟩
  have h : (Measure.count : Measure (Fin M)) Set.univ = M := by
    rw [Measure.count_apply_finite _ Set.finite_univ]; simp
  rw [uniformMessage, smul_apply, h, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hM.ne') (by simp)

theorem lintegral_uniformMessage (f : Fin M → ℝ≥0∞) :
    ∫⁻ m, f m ∂uniformMessage M = (∑ m, f m) / M := by
  rw [uniformMessage, lintegral_smul_measure, lintegral_count, tsum_fintype, smul_eq_mul,
    ENNReal.div_eq_inv_mul]

theorem integral_uniformMessage (f : Fin M → ℝ) :
    ∫ m, f m ∂uniformMessage M = (∑ m, f m) / M := by
  rw [uniformMessage, integral_smul_measure, integral_count, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, div_eq_inv_mul]

/-- **Fano's inequality for a code**: if the uniform law on the codewords satisfies the constraint
`S`, the frequency of errors `e` satisfies `(1 - e) log M ≤ C + log 2`, with `C` the capacity of the
channel under `S`. -/
theorem one_sub_mul_log_le_channelCapacity (κ : Kernel X Y) [IsMarkovKernel κ]
    {S : Set (Measure X)} (hM : 0 < M) {c : Fin M → X} {D : Fin M → Set Y}
    (hD : ∀ m, MeasurableSet (D m)) (hdisj : Pairwise (Function.onFun Disjoint D))
    (hS : (uniformMessage M).map c ∈ S) (hcap : channelCapacity κ S ≠ ⊤) :
    (1 - ((∑ m, κ (c m) (D m)ᶜ) / M).toReal) * log M ≤ (channelCapacity κ S).toReal + log 2 := by
  have hu := isProbabilityMeasure_uniformMessage hM
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hc : Measurable c := measurable_of_countable c
  set enc : Kernel (Fin M) X := Kernel.deterministic c hc with henc
  set P : Measure (Fin M × Y) := uniformMessage M ⊗ₘ (κ ∘ₖ enc) with hP
  set q : Measure Y := P.snd with hq
  have hPfst : P.fst = uniformMessage M := Measure.fst_compProd _ _
  have hIle : mutualInfoMeasure P ≤ channelCapacity κ S := by
    have h1 := mutualInfoMeasure_compProd_comp_le (uniformMessage M) enc κ Kernel.id
    rw [Kernel.id_comp, henc, Measure.deterministic_comp_eq_map] at h1
    exact h1.trans (le_iSup₂ (f := fun μ (_ : μ ∈ S) ↦ mutualInfoMeasure (μ ⊗ₘ κ)) _ hS)
  have hI : klDiv P ((uniformMessage M).prod q) ≠ ⊤ := by
    have := ne_top_of_le_ne_top hcap hIle
    rwa [mutualInfoMeasure, hPfst] at this
  set E : Set (Fin M × Y) := {z | z.2 ∈ D z.1} with hE
  have hEm : MeasurableSet E := by
    have : E = ⋃ m, {m} ×ˢ D m := by ext ⟨m, y⟩; simp [hE]
    rw [this]
    exact .iUnion fun m ↦ (measurableSet_singleton m).prod (hD m)
  have hPE : P Eᶜ = (∑ m, κ (c m) (D m)ᶜ) / M := by
    rw [hP, Measure.compProd_apply hEm.compl, ← lintegral_uniformMessage]
    refine lintegral_congr fun m ↦ ?_
    rw [Kernel.comp_apply' _ _ _ (measurable_prodMk_left hEm.compl), henc,
      Kernel.lintegral_deterministic' _ (κ.measurable_coe (measurable_prodMk_left hEm.compl))]
    rfl
  have hQE : ((uniformMessage M).prod q).real E ≤ 1 / M := by
    have h1 : (uniformMessage M).prod q E ≤ 1 / M := by
      rw [Measure.prod_apply hEm, lintegral_uniformMessage]
      gcongr
      calc ∑ m, q (Prod.mk m ⁻¹' E) = ∑ m, q (D m) := rfl
        _ = q (⋃ m, D m) := by
            rw [measure_iUnion hdisj hD, tsum_fintype]
        _ ≤ 1 := prob_le_one
    have h2 := ENNReal.toReal_mono (by simp [hM.ne']) h1
    simpa [measureReal_def] using h2
  have hlogM : 0 ≤ log M := log_nonneg hM1
  have hF := integral_le_klDiv_add_log_integral_exp hI
    (F := E.indicator fun _ ↦ log M) ((integrable_const _).indicator hEm) (by
      refine Integrable.of_bound (C := exp (log M)) ?_ (Eventually.of_forall fun z ↦ ?_)
      · exact (measurable_exp.comp (measurable_const.indicator hEm)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_exp]
        exact exp_le_exp.2 (Set.indicator_le_self' (fun _ _ ↦ hlogM) z))
  have hexp : (fun z ↦ exp (E.indicator (fun _ ↦ log M) z)) =
      fun z ↦ 1 + E.indicator (fun _ ↦ (M : ℝ) - 1) z := by
    funext z
    by_cases hz : z ∈ E
    · simp [hz, exp_log hM']
    · simp [hz]
  rw [integral_indicator_const _ hEm, hexp,
    integral_add (integrable_const _) ((integrable_const _).indicator hEm),
    integral_indicator_const _ hEm] at hF
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at hF
  have h2 : log (1 + ((uniformMessage M).prod q).real E * (M - 1)) ≤ log 2 := by
    refine log_le_log ?_ ?_
    · have : 0 ≤ ((uniformMessage M).prod q).real E * (M - 1) :=
        mul_nonneg measureReal_nonneg (by linarith)
      linarith
    · have : ((uniformMessage M).prod q).real E * (M - 1) ≤ 1 / M * M :=
        mul_le_mul hQE (by linarith) (by linarith) (by positivity)
      rw [one_div_mul_cancel hM'.ne'] at this
      linarith
  have h3 : P.real E = 1 - ((∑ m, κ (c m) (D m)ᶜ) / M).toReal := by
    rw [← hPE, ← measureReal_def, probReal_compl_eq_one_sub hEm]; ring
  have h4 : (klDiv P ((uniformMessage M).prod q)).toReal ≤ (channelCapacity κ S).toReal := by
    refine ENNReal.toReal_mono hcap ?_
    rwa [mutualInfoMeasure, hPfst] at hIle
  rw [← h3]
  linarith

end Fano

section Blocks

variable {κ : (n : ℕ) → Kernel (Fin n → ℝ) (Fin n → ℝ)} [∀ n, IsMarkovKernel (κ n)] {W C : ℝ}

/-- For a family of channels on the blocks of `n = ⌊2WT⌋` samples with capacity `C` per unit of
time under the constraints `S n`, at a rate `R > C` the frequency of errors stays above a positive
constant, for codes whose uniform law on the codewords satisfies the constraint. -/
theorem exists_pos_le_error_of_hasCapacityPerTime {S : (n : ℕ) → Set (Measure (Fin n → ℝ))}
    (hC : HasCapacityPerTime κ S W C) {R : ℝ} (hR : C < R) :
    ∃ δ > 0, ∀ᶠ T in atTop, ∀ (M : ℕ) (c : Fin M → Fin ⌊2 * W * T⌋₊ → ℝ)
        (D : Fin M → Set (Fin ⌊2 * W * T⌋₊ → ℝ)),
      exp (R * T) ≤ M → (∀ m, MeasurableSet (D m)) → Pairwise (Function.onFun Disjoint D) →
      (uniformMessage M).map c ∈ S ⌊2 * W * T⌋₊ →
      ENNReal.ofReal δ ≤ (∑ m, κ ⌊2 * W * T⌋₊ (c m) (D m)ᶜ) / M := by
  obtain ⟨hC0, hlim⟩ := hC
  obtain ⟨R₁, h1, h2⟩ := exists_between hR
  have hR0 : 0 < R := hC0.trans_lt hR
  have hR10 : 0 < R₁ := hC0.trans_lt h1
  have hδ : 0 < (1 - R₁ / R) / 2 := by
    have : R₁ / R < 1 := (div_lt_one hR0).2 h2
    linarith
  refine ⟨(1 - R₁ / R) / 2, hδ, ?_⟩
  have h3 : Tendsto (fun T : ℝ ↦ log 2 / (R * T)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop hR0)
  filter_upwards [hlim.eventually_lt_const ((ENNReal.ofReal_lt_ofReal_iff hR10).2 h1),
    eventually_gt_atTop 0, h3.eventually_lt_const hδ] with T hT hT0 hT2 M c D hM hD hdisj hS
  have hM0 : 0 < M := by exact_mod_cast (exp_pos _).trans_le hM
  have hcap : channelCapacity (κ ⌊2 * W * T⌋₊) (S ⌊2 * W * T⌋₊) ≤ ENNReal.ofReal (R₁ * T) := by
    rw [ENNReal.ofReal_mul hR10.le]
    exact ((ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.2 hT0).ne')
      (Or.inl ENNReal.ofReal_ne_top)).1 hT).le
  have hF := one_sub_mul_log_le_channelCapacity (κ ⌊2 * W * T⌋₊) hM0 hD hdisj hS
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hcap)
  have hcap' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcap
  rw [ENNReal.toReal_ofReal (by positivity)] at hcap'
  set e := (∑ m, κ ⌊2 * W * T⌋₊ (c m) (D m)ᶜ) / (M : ℝ≥0∞) with he
  have hu := isProbabilityMeasure_uniformMessage hM0
  have he1 : e ≤ 1 := by
    rw [he, ← lintegral_uniformMessage]
    calc _ ≤ ∫⁻ _, 1 ∂uniformMessage M := lintegral_mono fun m ↦ prob_le_one
      _ = 1 := by simp
  have hetop : e ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top he1
  have he1' : e.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top he1
  rw [← ENNReal.ofReal_toReal hetop]
  refine ENNReal.ofReal_le_ofReal ?_
  have hRT : 0 < R * T := by positivity
  have hlogM : R * T ≤ log M := (le_log_iff_exp_le (by exact_mod_cast hM0)).2 hM
  have h5 : (1 - e.toReal) * (R * T) ≤ R₁ * T + log 2 :=
    (mul_le_mul_of_nonneg_left hlogM (by linarith)).trans (by linarith)
  have h6 : 1 - e.toReal ≤ R₁ / R + log 2 / (R * T) := by
    rw [← mul_le_mul_iff_left₀ hRT]
    refine h5.trans (le_of_eq ?_)
    field_simp
  linarith

end Blocks

end InformationTheory
