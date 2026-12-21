module

public import InformationTheory.Ensembles.GaussianDuality
public import InformationTheory.Ensembles.SingularSequence

/-! # Entropy bounds and singular components

Let `w` be a square integrable random variable on a probability space with an action of `ℤ`, and
suppose that `∫ f(w₀, …, w_{N-1}) ≤ N c` for all `N ≥ 1` and all bounded measurable `f` on `ℝᴺ` with
`∫ γ e^f ≤ 1`, `γ` the standard Gaussian density (`HasGaussBound`). If `s` is a singular sequence
(`IsSingularSequence`), the same bound holds for functions `F(w₀, …, w_{N-1}; s₀, …, s_{N-1})`, with
the normalization `∫ γ(y) e^{F(y, a)} dy ≤ 1` for each value `a` of the second block
(`HasGaussBound.integral_le_of_singular`): `s` carries no entropy per term, hence no information per
term on `w`.

Consequently, if `x = w + s` has block densities `p n` of finite entropy, then
`H(p N) ≥ N ((1/2) log 2π + E w² / 2 - c)` for every `N ≥ 1` (`HasGaussBound.le_diffEntropy`): the
density `p N (y + a) / γ(y)` is normalized for each `a`.

## Main definitions

* `InformationTheory.HasGaussBound`

## Main statements

* `InformationTheory.HasGaussBound.integral_le_of_wordCells`
* `InformationTheory.HasGaussBound.le_diffEntropy`
-/

@[expose] public section

open MeasureTheory Real Filter Topology
open scoped BoundedContinuousFunction

namespace InformationTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {σ : ℤ → Ω → Ω} {w s : Ω → ℝ} {c : ℝ}

/-- `∫ f(w₀, …, w_{N-1}) ≤ N c` for all `N ≥ 1` and all bounded measurable `f` on `ℝᴺ` with
`∫ γ e^f ≤ 1`. -/
def HasGaussBound (T : Ω → Ω) (w : Ω → ℝ) (c : ℝ) (μ : Measure Ω) : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ f : (Fin N → ℝ) → ℝ, Measurable f → (∃ C, ∀ v, |f v| ≤ C) →
    ∫⁻ v, ENNReal.ofReal (gaussBlock f v) ≤ 1 → ∫ ω, f (orbitBlock T w N ω) ∂μ ≤ N * c

section StdGauss

variable {N : ℕ}

theorem gaussBlock_zero (v : Fin N → ℝ) : gaussBlock (fun _ ↦ 0) v = ∏ i, stdGauss (v i) := by
  simp [gaussBlock]

/-- The standard Gaussian law on `ℝᴺ`. -/
noncomputable def stdGaussLaw (N : ℕ) : Measure (Fin N → ℝ) :=
  volume.withDensity fun v ↦ ENNReal.ofReal (∏ i, stdGauss (v i))

theorem measurable_prod_stdGauss : Measurable fun v : Fin N → ℝ ↦ ∏ i, stdGauss (v i) :=
  Finset.measurable_fun_prod _ fun i _ ↦ measurable_stdGauss.comp (measurable_pi_apply i)

theorem prod_stdGauss_pos (v : Fin N → ℝ) : 0 < ∏ i, stdGauss (v i) :=
  Finset.prod_pos fun _ _ ↦ stdGauss_pos _

instance : IsProbabilityMeasure (stdGaussLaw N) := by
  have h1 : IsProbabilityMeasure (volume.withDensity fun t ↦ ENNReal.ofReal (stdGauss t)) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, lintegral_stdGauss]⟩
  rw [stdGaussLaw, ← pi_withDensity_ofReal N (fun t ↦ (stdGauss_pos t).le)
    (ProbabilityTheory.integrable_gaussianPDFReal 0 1)]
  infer_instance

theorem lintegral_stdGaussLaw {F : (Fin N → ℝ) → ENNReal} (hF : Measurable F) :
    ∫⁻ v, F v ∂stdGaussLaw N = ∫⁻ v, ENNReal.ofReal (∏ i, stdGauss (v i)) * F v := by
  rw [stdGaussLaw, lintegral_withDensity_eq_lintegral_mul _ measurable_prod_stdGauss.ennreal_ofReal hF]
  rfl

theorem lintegral_gaussBlock {f : (Fin N → ℝ) → ℝ} (hf : Measurable f) :
    ∫⁻ v, ENNReal.ofReal (gaussBlock f v) = ∫⁻ v, ENNReal.ofReal (exp (f v)) ∂stdGaussLaw N := by
  have hm : Measurable fun v ↦ ENNReal.ofReal (exp (f v)) :=
    (measurable_exp.comp hf).ennreal_ofReal
  rw [lintegral_stdGaussLaw hm]
  refine lintegral_congr fun v ↦ ?_
  rw [gaussBlock, ENNReal.ofReal_mul (prod_stdGauss_pos v).le]

theorem integral_exp_stdGaussLaw_le {f : (Fin N → ℝ) → ℝ} (hf : Measurable f)
    (h : ∫⁻ v, ENNReal.ofReal (gaussBlock f v) ≤ 1) : ∫ v, exp (f v) ∂stdGaussLaw N ≤ 1 := by
  rw [lintegral_gaussBlock hf] at h
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (exp_pos _).le)
    (measurable_exp.comp hf).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h)

theorem lintegral_gaussBlock_le {f : (Fin N → ℝ) → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ v, |f v| ≤ C) (h : ∫ v, exp (f v) ∂stdGaussLaw N ≤ 1) :
    ∫⁻ v, ENNReal.ofReal (gaussBlock f v) ≤ 1 := by
  have hi : Integrable (fun v ↦ exp (f v)) (stdGaussLaw N) :=
    Integrable.of_bound (measurable_exp.comp hf).aestronglyMeasurable (exp C) (ae_of_all _ fun v ↦ by
      rw [Real.norm_eq_abs, abs_exp]; exact exp_le_exp.2 ((le_abs_self _).trans (hC v)))
  rw [lintegral_gaussBlock hf, ← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun _ ↦ (exp_pos _).le), ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal h

end StdGauss

section Words

variable [IsProbabilityMeasure μ] {K : Type*} [Fintype K] [DecidableEq K] [MeasurableSpace K]
  [MeasurableSingletonClass K] {ξ : Ω → K} {T : Ω → Ω} {N : ℕ}

omit [Fintype K] [DecidableEq K] [MeasurableSpace K] [MeasurableSingletonClass K] in
/-- For a random variable `Y` with finitely many values, of probabilities `P`: the probabilities sum
to `1`, `P(Y) > 0` almost surely, and `E log P(Y) = ∑ P log P`. -/
private theorem finite_law_facts {A : Type*} [Fintype A] [DecidableEq A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {Y : Ω → A} (hY : Measurable Y) :
    (∑ α, μ.real (Y ⁻¹' {α}) = 1) ∧ (∀ᵐ ω ∂μ, 0 < μ.real (Y ⁻¹' {Y ω})) ∧
      Integrable (fun ω ↦ log (μ.real (Y ⁻¹' {Y ω}))) μ ∧
      ∫ ω, log (μ.real (Y ⁻¹' {Y ω})) ∂μ = -∑ α, negMulLog (μ.real (Y ⁻¹' {α})) := by
  have hAm : ∀ α, MeasurableSet (Y ⁻¹' {α}) := fun α ↦ hY (measurableSet_singleton α)
  have hlogP : ∀ ω, log (μ.real (Y ⁻¹' {Y ω})) =
      ∑ α, (Y ⁻¹' {α}).indicator (fun _ ↦ log (μ.real (Y ⁻¹' {α}))) ω := by
    intro ω
    rw [Finset.sum_eq_single (Y ω)]
    · exact (Set.indicator_of_mem (s := Y ⁻¹' {Y ω}) (a := ω) rfl
        fun _ ↦ log (μ.real (Y ⁻¹' {Y ω}))).symm
    · intro α _ hα
      exact Set.indicator_of_notMem (s := Y ⁻¹' {α}) (a := ω) (fun hω : Y ω = α ↦ hα hω.symm)
        fun _ ↦ log (μ.real (Y ⁻¹' {α}))
    · simp
  have hi : ∀ α ∈ (Finset.univ : Finset A),
      Integrable ((Y ⁻¹' {α}).indicator fun _ ↦ log (μ.real (Y ⁻¹' {α}))) μ := fun α _ ↦
    (integrable_const _).indicator (hAm α)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← measureReal_biUnion_finset (fun α _ β _ hαβ ↦ Set.disjoint_left.2 fun ω h5 h6 ↦
      hαβ (Eq.trans (Eq.symm h5) h6)) fun α _ ↦ hAm α]
    have : (⋃ α ∈ (Finset.univ : Finset A), Y ⁻¹' {α}) = Set.univ := by ext ω; simp
    rw [this, probReal_univ]
  · have h2 : ∀ᵐ ω ∂μ, ∀ α, μ.real (Y ⁻¹' {α}) = 0 → ω ∉ Y ⁻¹' {α} := ae_all_iff.2 fun α ↦ by
      by_cases hα : μ.real (Y ⁻¹' {α}) = 0
      · filter_upwards [measure_eq_zero_iff_ae_notMem.1
          ((measureReal_eq_zero_iff (measure_ne_top _ _)).1 hα)] with ω hω _ using hω
      · exact ae_of_all _ fun ω h ↦ absurd h hα
    filter_upwards [h2] with ω hω
    exact measureReal_nonneg.lt_of_ne fun h ↦ hω (Y ω) h.symm rfl
  · simp_rw [hlogP]
    exact integrable_finsetSum _ hi
  · simp_rw [hlogP]
    rw [integral_finsetSum _ hi, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [integral_indicator (hAm α), setIntegral_const, smul_eq_mul, negMulLog]
    ring

/-- The exponent of a word `α` of length `k N` in the mixture: the sum over the `k` blocks of the
values of `G`. -/
private noncomputable def wordExponent (G : (Fin N → ℝ) → (Fin N → K) → ℝ) (k : ℕ)
    (v : Fin (k * N) → ℝ) (α : Fin (k * N) → K) : ℝ :=
  ∑ a : Fin k, G (fun b ↦ v (finProdFinEquiv (a, b))) (fun b ↦ α (finProdFinEquiv (a, b)))

/-- The mixture over the words of length `k N`. -/
private noncomputable def wordMixture (G : (Fin N → ℝ) → (Fin N → K) → ℝ) (k : ℕ)
    (P : (Fin (k * N) → K) → ℝ) (v : Fin (k * N) → ℝ) : ℝ :=
  ∑ α, P α * exp (wordExponent G k v α)

omit [Fintype K] [DecidableEq K] [MeasurableSpace K] [MeasurableSingletonClass K] in
private theorem abs_wordExponent_le {G : (Fin N → ℝ) → (Fin N → K) → ℝ} {C : ℝ}
    (hC : ∀ v a, |G v a| ≤ C) (k : ℕ) (v : Fin (k * N) → ℝ) (α : Fin (k * N) → K) :
    |wordExponent G k v α| ≤ k * C := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ ↦ hC _ _).trans_eq ?_)
  simp

omit [DecidableEq K] [MeasurableSpace K] [MeasurableSingletonClass K] in
private theorem measurable_wordMixture {G : (Fin N → ℝ) → (Fin N → K) → ℝ}
    (hG : ∀ a, Measurable fun v ↦ G v a) (k : ℕ) (P : (Fin (k * N) → K) → ℝ) :
    Measurable (wordMixture G k P) :=
  Finset.measurable_fun_sum _ fun _ _ ↦ measurable_const.mul (measurable_exp.comp
    (Finset.measurable_fun_sum _ fun a _ ↦ (hG _).comp
      (Measurable.of_eval fun b ↦ measurable_pi_apply (finProdFinEquiv (a, b)))))

omit [DecidableEq K] [MeasurableSpace K] [MeasurableSingletonClass K] in
private theorem wordMixture_mem {G : (Fin N → ℝ) → (Fin N → K) → ℝ} {C : ℝ}
    (hC : ∀ v a, |G v a| ≤ C) {k : ℕ} {P : (Fin (k * N) → K) → ℝ} (hP0 : ∀ α, 0 ≤ P α)
    (hP1 : ∑ α, P α = 1) (v : Fin (k * N) → ℝ) :
    0 < wordMixture G k P v ∧ |log (wordMixture G k P v)| ≤ k * C := by
  have h1 : exp (-(k * C)) ≤ wordMixture G k P v := by
    calc exp (-(k * C)) = ∑ α, P α * exp (-(k * C)) := by rw [← Finset.sum_mul, hP1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_left
        (exp_le_exp.2 (neg_le_of_abs_le (abs_wordExponent_le hC k v α))) (hP0 α)
  have h2 : wordMixture G k P v ≤ exp (k * C) := by
    calc _ ≤ ∑ α, P α * exp (k * C) := Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_left
          (exp_le_exp.2 ((le_abs_self _).trans (abs_wordExponent_le hC k v α))) (hP0 α)
      _ = exp (k * C) := by rw [← Finset.sum_mul, hP1, one_mul]
  have h3 := (exp_pos _).trans_le h1
  exact ⟨h3, abs_le.2 ⟨(le_log_iff_exp_le h3).2 h1, (log_le_iff_le_exp h3).2 h2⟩⟩

/-- Renaming the coordinates does not change an integral. -/
private theorem lintegral_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    {F : (ι → ℝ) → ENNReal} (hF : Measurable F) :
    ∫⁻ v : κ → ℝ, F (fun i ↦ v (e i)) = ∫⁻ u, F u := by
  have h4 := volume_measurePreserving_piCongrLeft (fun _ : ι ↦ ℝ) e.symm
  rw [← h4.lintegral_comp hF]
  refine lintegral_congr fun v ↦ congrArg F (funext fun i ↦ ?_)
  have := Equiv.piCongrLeft_apply_apply (fun _ : ι ↦ ℝ) e.symm v (e i)
  rw [Equiv.symm_apply_apply] at this
  exact this.symm

omit [Fintype K] [DecidableEq K] [MeasurableSpace K] [MeasurableSingletonClass K] in
private theorem lintegral_blocks_le_one {k : ℕ} {f : Fin k → (Fin N → ℝ) → ℝ}
    (hf : ∀ a, Measurable (f a)) (hf1 : ∀ a, ∫⁻ v, ENNReal.ofReal (gaussBlock (f a) v) ≤ 1) :
    (Measurable fun v : Fin (k * N) → ℝ ↦ ENNReal.ofReal
      (∏ a : Fin k, gaussBlock (f a) fun b ↦ v (finProdFinEquiv (a, b)))) ∧
    ∫⁻ v : Fin (k * N) → ℝ, ENNReal.ofReal
      (∏ a : Fin k, gaussBlock (f a) fun b ↦ v (finProdFinEquiv (a, b))) ≤ 1 := by
  set H : (Fin k × Fin N → ℝ) → ENNReal := fun u ↦
    ENNReal.ofReal (∏ a : Fin k, gaussBlock (f a) fun b ↦ u (a, b)) with hH
  have hHm : Measurable H :=
    (Finset.measurable_fun_prod _ fun a _ ↦ (measurable_gaussBlock (hf a)).comp
      (Measurable.of_eval fun b ↦ measurable_pi_apply (a, b))).ennreal_ofReal
  have hr : Measurable fun (v : Fin (k * N) → ℝ) (i : Fin k × Fin N) ↦ v (finProdFinEquiv i) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (finProdFinEquiv i)
  have h1 : ∫⁻ u, H u ≤ 1 := lintegral_prod_blocks (fun a ↦ measurable_gaussBlock (hf a))
    (fun a y ↦ (gaussBlock_pos _ _).le) hf1
  have h2 := lintegral_comp_equiv (finProdFinEquiv (m := k) (n := N)) hHm
  have h3 := hHm.comp hr
  have h4 := h2.trans_le h1
  exact ⟨h3, h4⟩

omit [DecidableEq K] [MeasurableSpace K] [MeasurableSingletonClass K] in
private theorem lintegral_wordMixture_le {G : (Fin N → ℝ) → (Fin N → K) → ℝ}
    (hG : ∀ a, Measurable fun v ↦ G v a) {C : ℝ} (hC : ∀ v a, |G v a| ≤ C)
    (hG1 : ∀ a, ∫⁻ v, ENNReal.ofReal (gaussBlock (fun v ↦ G v a) v) ≤ 1) {k : ℕ}
    {P : (Fin (k * N) → K) → ℝ} (hP0 : ∀ α, 0 ≤ P α) (hP1 : ∑ α, P α = 1) :
    ∫⁻ v, ENNReal.ofReal (gaussBlock (fun v ↦ log (wordMixture G k P v)) v) ≤ 1 := by
  set B : (Fin (k * N) → K) → (Fin (k * N) → ℝ) → ℝ := fun α v ↦ ∏ a : Fin k,
    gaussBlock (fun y ↦ G y fun b ↦ α (finProdFinEquiv (a, b)))
      (fun b ↦ v (finProdFinEquiv (a, b))) with hB
  have hB0 : ∀ α v, 0 ≤ B α v := fun α v ↦ Finset.prod_nonneg fun a _ ↦ (gaussBlock_pos _ _).le
  have hB1 := fun α : Fin (k * N) → K ↦ lintegral_blocks_le_one (N := N) (k := k)
    (f := fun a y ↦ G y fun b ↦ α (finProdFinEquiv (a, b))) (fun a ↦ hG _) fun a ↦ hG1 _
  have e1 : ∀ v, gaussBlock (fun v ↦ log (wordMixture G k P v)) v = ∑ α, P α * B α v := by
    intro v
    have h0 : ∏ i, stdGauss (v i) =
        ∏ a : Fin k, ∏ b : Fin N, stdGauss (v (finProdFinEquiv (a, b))) := by
      rw [← (finProdFinEquiv (m := k) (n := N)).prod_comp, Fintype.prod_prod_type]
    rw [gaussBlock, exp_log (wordMixture_mem hC hP0 hP1 v).1, wordMixture, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [hB, gaussBlock, Finset.prod_mul_distrib]
    rw [wordExponent, exp_sum, h0]
    ring
  simp_rw [e1]
  calc _ = ∫⁻ v, ∑ α, ENNReal.ofReal (P α) * ENNReal.ofReal (B α v) :=
        lintegral_congr fun v ↦ by
          rw [ENNReal.ofReal_sum_of_nonneg fun α _ ↦ mul_nonneg (hP0 α) (hB0 α v)]
          exact Finset.sum_congr rfl fun α _ ↦ ENNReal.ofReal_mul (hP0 α)
    _ = ∑ α, ENNReal.ofReal (P α) * ∫⁻ v, ENNReal.ofReal (B α v) := by
        rw [lintegral_finsetSum _ fun α _ ↦ (hB1 α).1.const_mul _]
        exact Finset.sum_congr rfl fun α _ ↦ lintegral_const_mul _ (hB1 α).1
    _ ≤ ∑ α, ENNReal.ofReal (P α) * 1 :=
        Finset.sum_le_sum fun α _ ↦ mul_le_mul_right (hB1 α).2 _
    _ = 1 := by
        simp only [mul_one]
        rw [← ENNReal.ofReal_sum_of_nonneg fun α _ ↦ hP0 α, hP1, ENNReal.ofReal_one]

/-- The bound for `k` blocks. -/
private theorem HasGaussBound.mul_integral_le (hw : HasGaussBound T w c μ)
    (hT : MeasurePreserving T μ μ) (hwm : Measurable w) (hξ : Measurable ξ) (hN : 0 < N)
    {G : (Fin N → ℝ) → (Fin N → K) → ℝ} (hG : ∀ a, Measurable fun v ↦ G v a) {C : ℝ}
    (hC : ∀ v a, |G v a| ≤ C)
    (hG1 : ∀ a, ∫⁻ v, ENNReal.ofReal (gaussBlock (fun v ↦ G v a) v) ≤ 1)
    (hgi : Integrable (fun ω ↦ G (orbitBlock T w N ω) fun i ↦ ξ (T^[i] ω)) μ) {k : ℕ}
    (hk : 0 < k) : k * ∫ ω, G (orbitBlock T w N ω) (fun i ↦ ξ (T^[i] ω)) ∂μ ≤
      (k * N : ℕ) * c + wordEntropy T ξ (k * N) μ := by
  classical
  set Y : Ω → Fin (k * N) → K := fun ω i ↦ ξ (T^[i] ω) with hY
  have hYm : Measurable Y := Measurable.of_eval fun i ↦ hξ.comp (hT.measurable.iterate i)
  have hwb : Measurable (orbitBlock T w (k * N)) :=
    Measurable.of_eval fun i ↦ hwm.comp (hT.measurable.iterate i)
  set P : (Fin (k * N) → K) → ℝ := fun α ↦ μ.real (Y ⁻¹' {α}) with hP
  have hP0 : ∀ α, 0 ≤ P α := fun α ↦ measureReal_nonneg
  obtain ⟨hP1, hPpos, hlogPi, hlogPI⟩ := finite_law_facts (μ := μ) hYm
  have hwe : wordEntropy T ξ (k * N) μ = ∑ α, negMulLog (μ.real (Y ⁻¹' {α})) := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    congr 2
    ext ω
    simp [hY, funext_iff]
  rw [← hwe] at hlogPI
  have hUm := measurable_wordMixture hG k P
  have h1 := hw (k * N) (Nat.mul_pos hk hN) (fun v ↦ log (wordMixture G k P v))
    (measurable_log.comp hUm) ⟨_, fun v ↦ (wordMixture_mem hC hP0 hP1 v).2⟩
    (lintegral_wordMixture_le hG hC hG1 hP0 hP1)
  set g : Ω → ℝ := fun ω ↦ G (orbitBlock T w N ω) (fun i ↦ ξ (T^[i] ω)) with hg
  have hgk : ∀ a ∈ (Finset.univ : Finset (Fin k)), Integrable (fun ω ↦ g (T^[N * a] ω)) μ := fun a _ ↦
    (hT.iterate _).integrable_comp_of_integrable hgi
  have hle : ∀ᵐ ω ∂μ, ∑ a : Fin k, g (T^[N * a] ω) + log (μ.real (Y ⁻¹' {Y ω})) ≤
      log (wordMixture G k P (orbitBlock T w (k * N) ω)) := by
    filter_upwards [hPpos] with ω hω
    have h2 : wordExponent G k (orbitBlock T w (k * N) ω) (Y ω) = ∑ a : Fin k, g (T^[N * a] ω) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have e1 : (fun b : Fin N ↦ orbitBlock T w (k * N) ω (finProdFinEquiv (a, b))) =
          orbitBlock T w N (T^[N * a] ω) := by
        ext b
        simp only [orbitBlock, finProdFinEquiv_apply_val]
        rw [Function.iterate_add_apply]
      have e2 : (fun b : Fin N ↦ Y ω (finProdFinEquiv (a, b))) =
          fun b : Fin N ↦ ξ (T^[b] (T^[N * a] ω)) := by
        ext b
        simp only [hY, finProdFinEquiv_apply_val]
        rw [Function.iterate_add_apply]
      rw [e1, e2]
    have h3 : P (Y ω) * exp (wordExponent G k (orbitBlock T w (k * N) ω) (Y ω)) ≤
        wordMixture G k P (orbitBlock T w (k * N) ω) :=
      Finset.single_le_sum (f := fun α ↦ P α *
        exp (wordExponent G k (orbitBlock T w (k * N) ω) α))
        (fun α _ ↦ mul_nonneg (hP0 α) (exp_pos _).le) (Finset.mem_univ (Y ω))
    have h4 := log_le_log (mul_pos hω (exp_pos _)) h3
    rw [log_mul hω.ne' (exp_pos _).ne', log_exp, h2] at h4
    linarith
  have hUi : Integrable (fun ω ↦ log (wordMixture G k P (orbitBlock T w (k * N) ω))) μ :=
    Integrable.of_bound ((measurable_log.comp hUm).comp hwb).aestronglyMeasurable _
      (ae_of_all _ fun ω ↦ (wordMixture_mem hC hP0 hP1 _).2)
  have i1 : Integrable (fun ω ↦ ∑ a : Fin k, g (T^[N * a] ω)) μ := integrable_finsetSum _ hgk
  have h5 := integral_mono_ae (i1.add hlogPi) hUi hle
  simp only [Pi.add_apply] at h5
  rw [integral_add i1 hlogPi, integral_finsetSum _ hgk, hlogPI] at h5
  have h6 : ∀ a ∈ (Finset.univ : Finset (Fin k)), ∫ ω, g (T^[N * a] ω) ∂μ = ∫ ω, g ω ∂μ := fun a _ ↦
    integral_comp_of_preserving (hT.iterate _) hgi.aestronglyMeasurable
  rw [Finset.sum_congr rfl h6, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h5
  linarith

/-- The bound for functions of a block of `w` and of a word of symbols whose entropy per symbol is
zero. On `k` blocks one uses the mixture, over the words `α` of length `k N`, of the products of the
`e^{G(·, αₐ)}`, with the probabilities of the words as weights. -/
theorem HasGaussBound.integral_le_of_wordCells (hw : HasGaussBound T w c μ)
    (hT : MeasurePreserving T μ μ) (hwm : Measurable w) (hξ : Measurable ξ)
    (hent : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, wordEntropy T ξ n μ ≤ ε * n) (hN : 0 < N)
    {G : (Fin N → ℝ) → (Fin N → K) → ℝ} (hG : ∀ a, Measurable fun v ↦ G v a) {C : ℝ}
    (hC : ∀ v a, |G v a| ≤ C)
    (hG1 : ∀ a, ∫⁻ v, ENNReal.ofReal (gaussBlock (fun v ↦ G v a) v) ≤ 1) :
    ∫ ω, G (orbitBlock T w N ω) (fun i ↦ ξ (T^[i] ω)) ∂μ ≤ N * c := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hYm : Measurable fun ω (i : Fin N) ↦ ξ (T^[i] ω) :=
    Measurable.of_eval fun i ↦ hξ.comp (hT.measurable.iterate i)
  have hwb : Measurable (orbitBlock T w N) :=
    Measurable.of_eval fun i ↦ hwm.comp (hT.measurable.iterate i)
  have hgm : Measurable fun ω ↦ G (orbitBlock T w N ω) (fun i ↦ ξ (T^[i] ω)) := by
    have h1 : Measurable fun z : (Fin N → ℝ) × (Fin N → K) ↦ G z.1 z.2 :=
      measurable_from_prod_countable_left hG
    exact h1.comp (hwb.prodMk hYm)
  have hgi : Integrable (fun ω ↦ G (orbitBlock T w N ω) (fun i ↦ ξ (T^[i] ω))) μ :=
    Integrable.of_bound hgm.aestronglyMeasurable C (ae_of_all _ fun ω ↦ hC _ _)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h1 := (tendsto_id.atTop_mul_const' hN : Tendsto (fun k : ℕ ↦ k * N) atTop atTop).eventually
    (hent (ε / N) (by positivity))
  obtain ⟨k, h2, h3⟩ := (h1.and (eventually_gt_atTop 0)).exists
  have hk : (0 : ℝ) < k := by exact_mod_cast h3
  have h4 := hw.mul_integral_le hT hwm hξ hN hG hC hG1 hgi h3
  have h5 : ε / N * ((k * N : ℕ) : ℝ) = k * ε := by push_cast; field_simp
  rw [h5] at h2
  push_cast at h4
  refine le_of_mul_le_mul_left ?_ hk
  calc _ ≤ _ := h4
    _ ≤ k * N * c + k * ε := by linarith
    _ = _ := by ring

end Words

section Rounding

/-- The thresholds `-q + i / q`, `0 ≤ i ≤ 2q²`. -/
noncomputable def gridThreshold (q : ℕ) (i : Fin (2 * q ^ 2 + 1)) : ℝ :=
  -q + i / q

/-- A point near the cell of the line that `c` describes: `-q + (number of thresholds passed) / q`.
-/
noncomputable def cellPoint (q : ℕ) (c : Fin (2 * q ^ 2 + 1) → Bool) : ℝ :=
  -q + ((Finset.univ.filter fun i ↦ c i = true).card : ℝ) / q

theorem tendsto_cellPoint (t : ℝ) :
    Tendsto (fun q : ℕ ↦ cellPoint q (thresholdCell (gridThreshold q) t)) atTop (𝓝 t) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)))
  obtain ⟨q₀, hq₀⟩ := exists_nat_gt |t|
  filter_upwards [eventually_ge_atTop q₀, eventually_gt_atTop 0] with q hq hq0
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
  have ht : |t| < q := hq₀.trans_le (by exact_mod_cast hq)
  obtain ⟨ht1, ht2⟩ := abs_lt.1 ht
  set x := (t + q) * q with hx
  have hx0 : 0 ≤ x := by nlinarith
  have hx1 : x < 2 * q ^ 2 := by nlinarith
  have hcard : (Finset.univ.filter fun i ↦ thresholdCell (gridThreshold q) t i = true).card =
      ⌊x⌋₊ + 1 := by
    have h1 : (Finset.univ.filter fun i ↦ thresholdCell (gridThreshold q) t i = true).image
        (fun i : Fin (2 * q ^ 2 + 1) ↦ (i : ℕ)) = Finset.range (⌊x⌋₊ + 1) := by
      ext j
      simp only [Finset.mem_image, Finset.mem_range, thresholdCell, gridThreshold]
      have h2 : ∀ j : ℕ, (-(q : ℝ) + j / q ≤ t ↔ j < ⌊x⌋₊ + 1) := by
        intro j
        rw [Nat.lt_succ_iff, Nat.le_floor_iff hx0, hx, ← div_le_iff₀ hq']
        constructor <;> intro h <;> linarith
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact (h2 _).1 (by simpa using hi)
      · intro hj
        have h3 : ⌊x⌋₊ < 2 * q ^ 2 := by
          rw [Nat.floor_lt hx0]; exact_mod_cast hx1
        exact ⟨⟨j, by omega⟩, by simpa using (h2 j).2 hj, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, h1, Finset.card_range]
  rw [cellPoint, hcard, Real.norm_eq_abs]
  have h3 := Nat.floor_le hx0
  have h4 := Nat.lt_floor_add_one x
  have h5 : -(q : ℝ) + ((⌊x⌋₊ + 1 : ℕ) : ℝ) / q - t = ((⌊x⌋₊ : ℝ) + 1 - x) / q := by
    rw [hx]; push_cast; field_simp; ring
  rw [h5, abs_of_nonneg (div_nonneg (by linarith) hq'.le), div_eq_mul_inv]
  calc _ ≤ 1 * (q : ℝ)⁻¹ := by gcongr; linarith
    _ = _ := one_mul _

end Rounding

section Singular

variable [IsProbabilityMeasure μ]

/-- The bound for functions of a block of `w` and of the block of a singular sequence `s`. -/
theorem HasGaussBound.integral_le_of_singular (h : IsShiftAction σ μ)
    (hw : HasGaussBound (σ 1) w c μ) (hwm : Measurable w) (hs : MemLp s 2 μ) (hsm : Measurable s)
    (hsing : IsSingularSequence σ s μ) {N : ℕ} (hN : 0 < N)
    (F : ((Fin N → ℝ) × (Fin N → ℝ)) →ᵇ ℝ)
    (hF : ∫ z, exp (F z) ∂((stdGaussLaw N).prod (μ.map (orbitBlock (σ 1) s N))) ≤ 1) :
    ∫ ω, F (orbitBlock (σ 1) w N ω, orbitBlock (σ 1) s N ω) ∂μ ≤ N * c := by
  have hT := h.preserving 1
  have hwb : Measurable (orbitBlock (σ 1) w N) :=
    Measurable.of_eval fun i ↦ hwm.comp (hT.measurable.iterate i)
  have hsb : Measurable (orbitBlock (σ 1) s N) :=
    Measurable.of_eval fun i ↦ hsm.comp (hT.measurable.iterate i)
  have : IsProbabilityMeasure (μ.map (orbitBlock (σ 1) s N)) := inferInstance
  set C := ‖F‖ with hC
  have hFC : ∀ z, |F z| ≤ C := fun z ↦ F.norm_coe_le_norm z
  have hFe : ∀ z, |exp (F z)| ≤ exp C := fun z ↦ by
    rw [abs_exp]; exact exp_le_exp.2 ((le_abs_self _).trans (hFC z))
  -- the normalization for each value of the second block
  set Z : (Fin N → ℝ) → ℝ := fun a ↦ ∫ y, exp (F (y, a)) ∂stdGaussLaw N with hZ
  have hFi : ∀ a, Integrable (fun y ↦ exp (F (y, a))) (stdGaussLaw N) := fun a ↦
    Integrable.of_bound (by fun_prop : Continuous _).measurable.aestronglyMeasurable (exp C)
      (ae_of_all _ fun y ↦ hFe _)
  have hZc : Continuous Z := by
    refine continuous_of_dominated (bound := fun _ ↦ exp C)
      (fun a ↦ (by fun_prop : Continuous _).measurable.aestronglyMeasurable)
      (fun a ↦ ae_of_all _ fun y ↦ hFe _) (integrable_const _) (ae_of_all _ fun y ↦ by fun_prop)
  have hZlow : ∀ a, exp (-C) ≤ Z a := fun a ↦ by
    have h1 := integral_mono (integrable_const (exp (-C))) (hFi a)
      fun y ↦ exp_le_exp.2 (neg_le_of_abs_le (hFC (y, a)))
    simpa using h1
  have hZup : ∀ a, Z a ≤ exp C := fun a ↦ by
    have h1 := integral_mono (hFi a) (integrable_const (exp C))
      fun y ↦ exp_le_exp.2 ((le_abs_self _).trans (hFC (y, a)))
    simpa using h1
  have hZ0 : ∀ a, 0 < Z a := fun a ↦ (exp_pos _).trans_le (hZlow a)
  have hlogZ : ∀ a, |log (Z a)| ≤ C := fun a ↦
    abs_le.2 ⟨(le_log_iff_exp_le (hZ0 a)).2 (hZlow a), (log_le_iff_le_exp (hZ0 a)).2 (hZup a)⟩
  set Φ : (Fin N → ℝ) → (Fin N → ℝ) → ℝ := fun y a ↦ F (y, a) - log (Z a) with hΦ
  have hΦC : ∀ y a, |Φ y a| ≤ 2 * C := fun y a ↦ by
    refine (abs_sub _ _).trans ?_
    linarith [hFC (y, a), hlogZ a]
  have hΦc : Continuous fun z : (Fin N → ℝ) × (Fin N → ℝ) ↦ Φ z.1 z.2 :=
    F.continuous.sub ((hZc.log fun a ↦ (hZ0 a).ne').comp continuous_snd)
  -- the bound for each partition
  have hround : ∀ q : ℕ, ∫ ω, Φ (orbitBlock (σ 1) w N ω)
      (fun i ↦ cellPoint q (thresholdCell (gridThreshold q) (orbitBlock (σ 1) s N ω i))) ∂μ ≤
        N * c := by
    intro q
    have hξm : Measurable (thresholdCell (gridThreshold q) ∘ s) :=
      (measurable_thresholdCell _).comp hsm
    have h1 := hw.integral_le_of_wordCells hT hwm hξm
      (fun ε hε ↦ hsing.eventually_wordEntropy_le h hs hsm (gridThreshold q) hε) hN
      (G := fun y a ↦ Φ y fun i ↦ cellPoint q (a i))
      (fun a ↦ (hΦc.comp (by fun_prop : Continuous fun y : Fin N → ℝ ↦
        (y, fun i ↦ cellPoint q (a i)))).measurable) (fun y a ↦ hΦC _ _) (fun a ↦ by
        refine lintegral_gaussBlock_le (C := 2 * C) (hΦc.comp (by fun_prop :
          Continuous fun y : Fin N → ℝ ↦ (y, fun i ↦ cellPoint q (a i)))).measurable
          (fun v ↦ hΦC _ _) (le_of_eq ?_)
        simp only [hΦ, exp_sub, exp_log (hZ0 _)]
        rw [integral_div]
        exact div_self (hZ0 _).ne')
    exact h1
  -- the limit of finer partitions
  have hlim : Tendsto (fun q : ℕ ↦ ∫ ω, Φ (orbitBlock (σ 1) w N ω)
      (fun i ↦ cellPoint q (thresholdCell (gridThreshold q) (orbitBlock (σ 1) s N ω i))) ∂μ) atTop
      (𝓝 (∫ ω, Φ (orbitBlock (σ 1) w N ω) (orbitBlock (σ 1) s N ω) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * C) (fun q ↦ ?_)
      (integrable_const _) (fun q ↦ ae_of_all _ fun ω ↦ hΦC _ _) (ae_of_all _ fun ω ↦ ?_)
    · refine (hΦc.measurable.comp (hwb.prodMk (Measurable.of_eval fun i ↦ ?_))).aestronglyMeasurable
      exact ((measurable_of_finite (cellPoint q)).comp (measurable_thresholdCell _)).comp
        ((measurable_pi_apply i).comp hsb)
    · have h5 : Tendsto (fun q : ℕ ↦ (orbitBlock (σ 1) w N ω, fun i ↦
          cellPoint q (thresholdCell (gridThreshold q) (orbitBlock (σ 1) s N ω i)))) atTop
          (𝓝 (orbitBlock (σ 1) w N ω, orbitBlock (σ 1) s N ω)) :=
        tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.2 fun i ↦ tendsto_cellPoint _)
      exact (hΦc.tendsto _).comp h5
  have h2 := le_of_tendsto' hlim hround
  have i1 : Integrable (fun ω ↦ F (orbitBlock (σ 1) w N ω, orbitBlock (σ 1) s N ω)) μ :=
    Integrable.of_bound (F.continuous.measurable.comp (hwb.prodMk hsb)).aestronglyMeasurable C
      (ae_of_all _ fun ω ↦ hFC _)
  have hZm := hZc.measurable
  have i2 : Integrable (fun ω ↦ log (Z (orbitBlock (σ 1) s N ω))) μ :=
    Integrable.of_bound ((measurable_log.comp hZm).comp hsb).aestronglyMeasurable C
      (ae_of_all _ fun ω ↦ hlogZ _)
  have i3 : Integrable (fun ω ↦ Z (orbitBlock (σ 1) s N ω)) μ :=
    Integrable.of_bound (hZm.comp hsb).aestronglyMeasurable (exp C) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (hZ0 _)]; exact hZup _)
  simp only [hΦ] at h2
  rw [integral_sub i1 i2] at h2
  -- Jensen's inequality for the normalizations
  have h3 : ∫ ω, log (Z (orbitBlock (σ 1) s N ω)) ∂μ ≤ 0 := by
    have h4 := integral_mono i2 (i3.sub (integrable_const 1)) fun ω ↦ log_le_sub_one_of_pos (hZ0 _)
    simp only [Pi.sub_apply] at h4
    rw [integral_sub i3 (integrable_const _)] at h4
    have h5 : ∫ ω, Z (orbitBlock (σ 1) s N ω) ∂μ =
        ∫ z, exp (F z) ∂((stdGaussLaw N).prod (μ.map (orbitBlock (σ 1) s N))) := by
      have i4 : Integrable (fun z ↦ exp (F z))
          ((stdGaussLaw N).prod (μ.map (orbitBlock (σ 1) s N))) :=
        Integrable.of_bound (by fun_prop : Continuous _).measurable.aestronglyMeasurable (exp C)
          (ae_of_all _ fun y ↦ hFe _)
      rw [integral_prod_symm _ i4, integral_map hsb.aemeasurable]
      exact (hZm.aestronglyMeasurable)
    rw [h5] at h4
    simp only [integral_const, probReal_univ, one_smul] at h4
    linarith
  linarith

/-- If `x = w + s` has block densities of finite entropy, `w` has the bound `c` and `s` is singular,
then `H(p N) ≥ N ((1/2) log 2π + E w² / 2 - c)`. -/
theorem HasGaussBound.le_diffEntropy (h : IsShiftAction σ μ) (hw : HasGaussBound (σ 1) w c μ)
    (hw2 : MemLp w 2 μ) (hwm : Measurable w) (hs : MemLp s 2 μ) (hsm : Measurable s)
    (hsing : IsSingularSequence σ s μ) {x : Ω → ℝ} (hx : ∀ ω, x ω = w ω + s ω)
    {p : (n : ℕ) → (Fin n → ℝ) → ℝ} (hp : IsOrbitDensity (σ 1) x p μ) {N : ℕ} (hN : 0 < N) :
    N * (1 / 2 * log (2 * π) + (∫ ω, w ω ^ 2 ∂μ) / 2 - c) ≤ diffEntropy (p N) := by
  have hT := h.preserving 1
  have hwb : Measurable (orbitBlock (σ 1) w N) :=
    Measurable.of_eval fun i ↦ hwm.comp (hT.measurable.iterate i)
  have hsb : Measurable (orbitBlock (σ 1) s N) :=
    Measurable.of_eval fun i ↦ hsm.comp (hT.measurable.iterate i)
  have hxb : ∀ ω, orbitBlock (σ 1) w N ω + orbitBlock (σ 1) s N ω = orbitBlock (σ 1) x N ω :=
    fun ω ↦ by ext i; simp [orbitBlock, hx]
  set u : (Fin N → ℝ) × (Fin N → ℝ) → ℝ := fun z ↦ p N (z.1 + z.2) / ∏ i, stdGauss (z.1 i) with hu
  have hum : Measurable u :=
    ((hp.measurable N).comp (measurable_fst.add measurable_snd)).div
      (measurable_prod_stdGauss.comp measurable_fst)
  have hu0 : ∀ z, 0 ≤ u z := fun z ↦ div_nonneg (hp.nonneg N _) (prod_stdGauss_pos _).le
  have hlogu : ∀ᵐ ω ∂μ, 0 < u (orbitBlock (σ 1) w N ω, orbitBlock (σ 1) s N ω) ∧
      log (u (orbitBlock (σ 1) w N ω, orbitBlock (σ 1) s N ω)) =
        log (p N (orbitBlock (σ 1) x N ω)) +
          gaussCost (fun _ ↦ 0) (orbitBlock (σ 1) w N ω) := by
    filter_upwards [(hp.isDensityOf N).ae_pos (hp.measurable_orbitBlock N)] with ω hω
    simp only [hu, hxb]
    refine ⟨div_pos hω (prod_stdGauss_pos _), ?_⟩
    rw [log_div hω.ne' (prod_stdGauss_pos _).ne', ← neg_log_gaussBlock, gaussBlock_zero]
    ring
  have hci := integrable_gaussCost (N := N) (f := fun _ ↦ 0) hT hw2 hwm measurable_const (C := 0)
    (by simp)
  have hpi : Integrable (fun ω ↦ log (p N (orbitBlock (σ 1) x N ω))) μ := by
    have := (hp.integrable_cost N).neg
    simpa using this
  have hwsm : Measurable fun ω ↦ (orbitBlock (σ 1) w N ω, orbitBlock (σ 1) s N ω) := hwb.prodMk hsb
  have : IsProbabilityMeasure (μ.map fun ω ↦ (orbitBlock (σ 1) w N ω, orbitBlock (σ 1) s N ω)) :=
    inferInstance
  have : IsProbabilityMeasure (μ.map (orbitBlock (σ 1) s N)) := inferInstance
  have key := integral_log_le_of_forall_continuous
    (μ₁ := μ.map fun ω ↦ (orbitBlock (σ 1) w N ω, orbitBlock (σ 1) s N ω))
    (μ₂ := (stdGaussLaw N).prod (μ.map (orbitBlock (σ 1) s N))) (c := N * c)
    (fun F hF ↦ by
      rw [integral_map hwsm.aemeasurable F.continuous.measurable.aestronglyMeasurable]
      exact hw.integral_le_of_singular h hwm hs hsm hsing hN F hF)
    hum hu0 (by
      rw [lintegral_prod_symm _ hum.ennreal_ofReal.aemeasurable]
      have h1 : ∀ a : Fin N → ℝ, ∫⁻ y, ENNReal.ofReal (u (y, a)) ∂stdGaussLaw N ≤ 1 := by
        intro a
        have hm : Measurable fun y : Fin N → ℝ ↦ ENNReal.ofReal (u (y, a)) :=
          (hum.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
        rw [lintegral_stdGaussLaw hm]
        have h2 : ∀ y : Fin N → ℝ, ENNReal.ofReal (∏ i, stdGauss (y i)) * ENNReal.ofReal (u (y, a)) =
            ENNReal.ofReal (p N (y + a)) := fun y ↦ by
          rw [← ENNReal.ofReal_mul (prod_stdGauss_pos y).le]
          simp only [hu]
          rw [mul_div_cancel₀ _ (prod_stdGauss_pos y).ne']
        simp_rw [h2]
        rw [lintegral_add_right_eq_self (fun y ↦ ENNReal.ofReal (p N y)) a]
        exact hp.lintegral_le_one N
      calc _ ≤ ∫⁻ _, 1 ∂(μ.map (orbitBlock (σ 1) s N)) := lintegral_mono h1
        _ = 1 := by simp)
    ((ae_map_iff hwsm.aemeasurable (measurableSet_lt measurable_const hum)).2
      (hlogu.mono fun ω hω ↦ hω.1))
    ((integrable_map_measure (measurable_log.comp hum).aestronglyMeasurable
      hwsm.aemeasurable).2 ((hpi.add hci).congr (hlogu.mono fun ω hω ↦ hω.2.symm)))
  have hlm : Measurable fun z ↦ log (u z) := measurable_log.comp hum
  rw [integral_map hwsm.aemeasurable hlm.aestronglyMeasurable,
    integral_congr_ae (hlogu.mono fun ω hω ↦ hω.2), integral_add hpi hci,
    integral_gaussCost hT hw2 hwm measurable_const (C := 0) (by simp)] at key
  have h3 := (hp.isDensityOf N).diffEntropy_eq (hp.measurable_orbitBlock N)
  rw [integral_neg] at h3
  simp only [integral_zero, sub_zero] at key
  rw [h3]
  linarith

end Singular

section Limit

variable [IsProbabilityMeasure μ]

/-- The bound for one finite filter, in terms of the outputs shifted by `l`. -/
private theorem mul_le_integral_gaussCost (h : IsShiftAction σ μ) {x : Ω → ℝ}
    {p : (n : ℕ) → (Fin n → ℝ) → ℝ} (hp : IsOrbitDensity (σ 1) x p μ) (hx : MemLp x 2 μ)
    {A : Polynomial ℝ} (hA : NoZeroOnCircle A) (l : ℤ) {a J : ℝ} (hJ : J ≤ logGain A)
    (ha : ∃ᶠ n : ℕ in atTop, a ≤ diffEntropy (p n) / n) {N : ℕ} (hN : 0 < N)
    {F : (Fin N → ℝ) → ℝ} (hFm : Measurable F) {C : ℝ} (hFC : ∀ v, |F v| ≤ C)
    (hF1 : ∫⁻ v, ENNReal.ofReal (gaussBlock F v) ≤ 1) :
    N * (a + J) ≤ ∫ ω, gaussCost F
      (orbitBlock (σ 1) (fun ω ↦ finiteFilter (σ 1) x A (σ l ω)) N ω) ∂μ := by
  have hT := h.preserving 1
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hfm : Measurable (finiteFilter (σ 1) x A) :=
    measurable_finiteFilter hT.measurable hp.measurable_sample _
  have hi := integrable_gaussCost hT (memLp_finiteFilter hT hx A) hfm hFm hFC
  have e1 : ∀ ω, orbitBlock (σ 1) (fun ω ↦ finiteFilter (σ 1) x A (σ l ω)) N ω =
      orbitBlock (σ 1) (finiteFilter (σ 1) x A) N (σ l ω) := fun ω ↦ by
    ext i
    simp only [orbitBlock]
    congr 1
    rw [h.iterate, h.iterate, ← h.add, ← h.add, add_comm]
  have h2 : ∫ ω, gaussCost F (orbitBlock (σ 1) (fun ω ↦ finiteFilter (σ 1) x A (σ l ω)) N ω) ∂μ =
      ∫ ω, gaussCost F (orbitBlock (σ 1) (finiteFilter (σ 1) x A) N ω) ∂μ := by
    simp_rw [e1]
    exact integral_comp_of_preserving (h.preserving l) (f := fun ω ↦
      gaussCost F (orbitBlock (σ 1) (finiteFilter (σ 1) x A) N ω)) hi.aestronglyMeasurable
  rw [h2]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨n, h3, h4⟩ := (ha.and_eventually (eventually_diffEntropy_div_le_filter hp hx hA hN
    hFm hFC hF1 (div_pos hε hN'))).exists
  have h5 : a + J ≤ (∫ ω, gaussCost F (orbitBlock (σ 1)
      (finiteFilter (σ 1) x A) N ω) ∂μ) / N + ε / N := by linarith
  rw [← add_div, le_div_iff₀ hN'] at h5
  linarith

/-- The limits in `L²` of the outputs of finite filters of mean logarithmic gain at least `J` have
the bound that the entropy of the input gives. -/
theorem hasGaussBound_of_tendsto_filter (h : IsShiftAction σ μ) {x y' : Ω → ℝ}
    {p : (n : ℕ) → (Fin n → ℝ) → ℝ} (hp : IsOrbitDensity (σ 1) x p μ) (hx : MemLp x 2 μ)
    (hy' : MemLp y' 2 μ) (hy'm : Measurable y') {A : ℕ → Polynomial ℝ} {l : ℕ → ℤ}
    (hA : ∀ m, NoZeroOnCircle (A m))
    (hlim : Tendsto (fun m ↦ eLpNorm ((fun ω ↦ finiteFilter (σ 1) x (A m) (σ (l m) ω)) - y') 2 μ)
      atTop (𝓝 0)) {a J : ℝ} (hJ : ∀ m, J ≤ logGain (A m))
    (ha : ∃ᶠ n : ℕ in atTop, a ≤ diffEntropy (p n) / n) :
    HasGaussBound (σ 1) y'
      (1 / 2 * log (2 * π) + (∫ ω, y' ω ^ 2 ∂μ) / 2 - (a + J)) μ := by
  have hT := h.preserving 1
  have hzm : ∀ m, Measurable fun ω ↦ finiteFilter (σ 1) x (A m) (σ (l m) ω) := fun m ↦
    (measurable_finiteFilter hT.measurable hp.measurable_sample _).comp (h.preserving _).measurable
  have hzL : ∀ m, MemLp (fun ω ↦ finiteFilter (σ 1) x (A m) (σ (l m) ω)) 2 μ := fun m ↦
    (memLp_finiteFilter hT hx _).comp_measurePreserving (h.preserving _)
  intro N hN f hf hfC hf1
  obtain ⟨C, hC⟩ := hfC
  have hyb : Measurable (orbitBlock (σ 1) y' N) :=
    Measurable.of_eval fun i ↦ hy'm.comp (hT.measurable.iterate i)
  set c := 1 / 2 * log (2 * π) + (∫ ω, y' ω ^ 2 ∂μ) / 2 - (a + J) with hc
  have hcont : ∀ F : (Fin N → ℝ) →ᵇ ℝ, ∫ v, exp (F v) ∂stdGaussLaw N ≤ 1 →
      ∫ v, F v ∂(μ.map (orbitBlock (σ 1) y' N)) ≤ N * c := by
    intro F hF
    have hFm := F.continuous.measurable
    have hFC : ∀ v, |F v| ≤ ‖F‖ := fun v ↦ F.norm_coe_le_norm v
    have h6 := ge_of_tendsto' (tendsto_integral_gaussCost hT hzL hzm hy' hy'm hlim F) fun m ↦
      mul_le_integral_gaussCost h hp hx (hA m) (l m) (hJ m) ha hN hFm hFC
        (lintegral_gaussBlock_le hFm hFC hF)
    rw [integral_gaussCost hT hy' hy'm hFm hFC] at h6
    rw [integral_map hyb.aemeasurable hFm.aestronglyMeasurable, hc, mul_sub]
    linarith
  have : IsProbabilityMeasure (μ.map (orbitBlock (σ 1) y' N)) := inferInstance
  have h7 := integral_le_add_log_of_forall_continuous hcont hf hC
  rw [integral_map hyb.aemeasurable hf.aestronglyMeasurable] at h7
  have h8 := log_nonpos (integral_nonneg fun v ↦ (exp_pos (f v)).le)
    (integral_exp_stdGaussLaw_le hf hf1)
  linarith

/-- **Entropy of a limit of filters.** Let `x` have block densities `p n`, and suppose that
`H(p n) / n ≥ a` for infinitely many `n`. Let `y = y' + s` have block densities `q n`, where `s` is
singular and `y'` is the limit in `L²` of outputs of finite filters `A m`, without zeros on the
circle, of mean logarithmic gain at least `J`, up to shifts. Then `H(q N) ≥ N (a + J)` for every
`N ≥ 1`. -/
theorem le_diffEntropy_of_tendsto_filter (h : IsShiftAction σ μ) {x y y' : Ω → ℝ}
    {p q : (n : ℕ) → (Fin n → ℝ) → ℝ} (hp : IsOrbitDensity (σ 1) x p μ) (hx : MemLp x 2 μ)
    (hq : IsOrbitDensity (σ 1) y q μ) (hy : MemLp y 2 μ) (hy' : MemLp y' 2 μ) (hy'm : Measurable y')
    (hsing : IsSingularSequence σ (fun ω ↦ y ω - y' ω) μ) {A : ℕ → Polynomial ℝ} {l : ℕ → ℤ}
    (hA : ∀ m, NoZeroOnCircle (A m))
    (hlim : Tendsto (fun m ↦ eLpNorm ((fun ω ↦ finiteFilter (σ 1) x (A m) (σ (l m) ω)) - y') 2 μ)
      atTop (𝓝 0)) {a J : ℝ} (hJ : ∀ m, J ≤ logGain (A m))
    (ha : ∃ᶠ n : ℕ in atTop, a ≤ diffEntropy (p n) / n) {N : ℕ} (hN : 0 < N) :
    N * (a + J) ≤ diffEntropy (q N) := by
  have hbound := hasGaussBound_of_tendsto_filter h hp hx hy' hy'm hA hlim hJ ha
  have h9 := hbound.le_diffEntropy h hy' hy'm (s := fun ω ↦ y ω - y' ω) (hy.sub hy')
    (hq.measurable_sample.sub hy'm) hsing (fun ω ↦ by ring) hq hN
  refine le_trans (le_of_eq ?_) h9
  ring

/-- The entropy per sample of `x` is bounded by the power behind a finite filter: for a filter `A`
without zeros on the circle and `V > 0` a bound of the power of its output, up to `ε`,
`H(p n) / n ≤ (1/2) log 2πV + 1/2 - ∫₀¹ log |A|` for large `n`. -/
theorem eventually_diffEntropy_div_le_of_power {x : Ω → ℝ} {T : Ω → Ω}
    {p : (n : ℕ) → (Fin n → ℝ) → ℝ} (hp : IsOrbitDensity T x p μ) (hx : MemLp x 2 μ)
    {A : Polynomial ℝ} (hA : NoZeroOnCircle A) {V : ℝ}
    (hV : ∫ ω, finiteFilter T x A ω ^ 2 ∂μ ≤ V) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, diffEntropy (p n) / n ≤ 1 / 2 * log (2 * π) + V / 2 - logGain A + ε := by
  have hT := hp.preserving
  have h1 := eventually_diffEntropy_div_le_filter hp hx hA one_pos (f := fun _ ↦ 0) measurable_const
    (C := 0) (by simp) (by
      rw [lintegral_gaussBlock measurable_const]
      simp) hε
  filter_upwards [h1] with n hn
  rw [integral_gaussCost hT (memLp_finiteFilter hT hx A)
    (measurable_finiteFilter hT.measurable hp.measurable_sample A) measurable_const (C := 0)
    (by simp)] at hn
  simp only [Nat.cast_one, one_mul, integral_zero, sub_zero, div_one] at hn
  linarith

end Limit

end InformationTheory
