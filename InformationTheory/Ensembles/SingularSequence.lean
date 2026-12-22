module

public import InformationTheory.Ensembles.MeanErgodic
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.Martingale.Convergence

/-! # Sequences with singular spectrum have entropy zero

Let `σ` be an action of `ℤ` by maps that preserve a probability measure, and let `s` be square
integrable. The sequence `s ∘ σ j` is called singular (`IsSingularSequence`) if there are finite
combinations `∑ⱼ aⱼ s ∘ σ j`, arbitrarily small in `L²`, whose coefficients are arbitrarily close in
`ℓ²` to those of the single term `s`. This is the case when the spectral measure of the sequence is
singular with respect to Lebesgue measure.

Cut the line at finitely many thresholds, and let `ξ` be the cell of `s`. Then `ξ` is a function of
the cells of the strict past, up to a null set (`IsSingularSequence.exists_past`): with `𝒢` and `𝒢'`
the σ-algebras of the present and the past cells and of the strictly past ones,
`v = E[s | 𝒢] - E[s | 𝒢']` has orthogonal translates, so its inner products with the `s ∘ σ j` are
square summable (Bessel's inequality), and singularity makes the product with `s` itself vanish;
that product is `‖v‖²`. The conditional expectation `E[s | 𝒢]` lies in the cell of `s`.

A sequence of symbols of a finite alphabet that is determined by its strict past has entropy zero
per symbol (`exists_wordEntropy_le`): the symbols are predicted, with few errors, from finitely many
of the preceding ones, and a word is charged with the probability that the predictions give it.

## Main definitions

* `InformationTheory.IsShiftAction`, `InformationTheory.IsSingularSequence`
* `InformationTheory.wordEntropy`

## Main statements

* `InformationTheory.IsSingularSequence.exists_past`
* `InformationTheory.exists_wordEntropy_le`,
  `InformationTheory.IsSingularSequence.eventually_wordEntropy_le`
-/

@[expose] public section

open MeasureTheory Real Filter Topology

namespace InformationTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {σ : ℤ → Ω → Ω}

/-- An action of `ℤ` by maps that preserve `μ`. -/
structure IsShiftAction (σ : ℤ → Ω → Ω) (μ : Measure Ω) : Prop where
  zero : ∀ ω, σ 0 ω = ω
  add : ∀ a b ω, σ (a + b) ω = σ a (σ b ω)
  preserving : ∀ a, MeasurePreserving (σ a) μ μ

theorem IsShiftAction.iterate (h : IsShiftAction σ μ) (n : ℕ) (ω : Ω) : (σ 1)^[n] ω = σ n ω := by
  induction n with
  | zero => simp [h.zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, ← h.add]
    congr 1
    push_cast
    ring

/-- The sequence `s ∘ σ j` is singular: finite combinations of its terms, with coefficients
arbitrarily close in `ℓ²` to those of `s` alone, are arbitrarily small in `L²`. -/
def IsSingularSequence (σ : ℤ → Ω → Ω) (s : Ω → ℝ) (μ : Measure Ω) : Prop :=
  ∀ ε > 0, ∃ (F : Finset ℤ) (a : ℤ → ℝ), 0 ∈ F ∧
    eLpNorm (fun ω ↦ ∑ j ∈ F, a j * s (σ j ω)) 2 μ ≤ ENNReal.ofReal ε ∧
    ∑ j ∈ F, (a j - if j = 0 then 1 else 0) ^ 2 ≤ ε ^ 2

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Bessel's inequality for orthogonal vectors of the same norm. -/
private theorem sum_sq_inner_le {v : ℤ → E} (h0 : ∀ i j, i ≠ j → inner ℝ (v i) (v j) = 0)
    (hn : ∀ j, ‖v j‖ = ‖v 0‖) (s : E) (F : Finset ℤ) :
    ∑ j ∈ F, inner ℝ (v j) s ^ 2 ≤ ‖v 0‖ ^ 2 * ‖s‖ ^ 2 := by
  rcases eq_or_ne ‖v 0‖ 0 with hv | hv
  · have : ∀ j, v j = 0 := fun j ↦ norm_eq_zero.1 ((hn j).trans hv)
    simp [this]
  have ho : Orthonormal ℝ fun j ↦ ‖v 0‖⁻¹ • v j := by
    refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, hn j, inv_mul_cancel₀ hv]
    · change inner ℝ (‖v 0‖⁻¹ • v i) (‖v 0‖⁻¹ • v j) = 0
      rw [real_inner_smul_left, real_inner_smul_right, h0 i j hij, mul_zero, mul_zero]
  have h1 := ho.sum_inner_products_le (x := s) (s := F)
  simp only [real_inner_smul_left, Real.norm_eq_abs, sq_abs, mul_pow, ← Finset.mul_sum] at h1
  rw [inv_pow, inv_mul_le_iff₀ (by positivity)] at h1
  exact h1

/-- If combinations of the `s j`, with coefficients near those of `s 0` alone, are small, then `s 0`
is orthogonal to `v 0`, for `v` with orthogonal translates. -/
private theorem inner_eq_zero_of_singular {s v : ℤ → E}
    (hsv : ∀ j, inner ℝ (v 0) (s j) = inner ℝ (v (-j)) (s 0))
    (h0 : ∀ i j, i ≠ j → inner ℝ (v i) (v j) = 0) (hn : ∀ j, ‖v j‖ = ‖v 0‖)
    (hs : ∀ ε > 0, ∃ (F : Finset ℤ) (a : ℤ → ℝ), 0 ∈ F ∧ ‖∑ j ∈ F, a j • s j‖ ≤ ε ∧
      ∑ j ∈ F, (a j - if j = 0 then 1 else 0) ^ 2 ≤ ε ^ 2) : inner ℝ (v 0) (s 0) = 0 := by
  set K := ‖v 0‖ + ‖v 0‖ * ‖s 0‖ with hK
  have hK0 : 0 ≤ K := by positivity
  have key : ∀ ε > 0, |inner ℝ (v 0) (s 0)| ≤ ε * K := by
    intro ε hε
    obtain ⟨F, a, h0F, h1, h2⟩ := hs ε hε
    have h3 : inner ℝ (v 0) (∑ j ∈ F, a j • s j) = inner ℝ (v 0) (s 0) +
        ∑ j ∈ F, (a j - if j = 0 then 1 else 0) * inner ℝ (v (-j)) (s 0) := by
      rw [inner_sum]
      have e1 : ∀ j ∈ F, inner ℝ (v 0) (a j • s j) = (a j - if j = 0 then 1 else 0) *
          inner ℝ (v (-j)) (s 0) + (if j = 0 then inner ℝ (v 0) (s 0) else 0) := fun j _ ↦ by
        rw [real_inner_smul_right, hsv]
        by_cases hj : j = 0
        · subst hj; simp; ring
        · simp [hj]
      rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, Finset.sum_ite_eq' F 0, add_comm]
      simp [h0F]
    have h4 : |inner ℝ (v 0) (∑ j ∈ F, a j • s j)| ≤ ‖v 0‖ * ε :=
      (abs_real_inner_le_norm _ _).trans (by gcongr)
    have h5 : |∑ j ∈ F, (a j - if j = 0 then 1 else 0) * inner ℝ (v (-j)) (s 0)| ≤
        ε * (‖v 0‖ * ‖s 0‖) := by
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
      have h6 : ∑ j ∈ F, inner ℝ (v (-j)) (s 0) ^ 2 ≤ ‖v 0‖ ^ 2 * ‖s 0‖ ^ 2 := by
        have := sum_sq_inner_le h0 hn (s 0) (F.image fun j ↦ -j)
        rwa [Finset.sum_image fun i _ j _ h ↦ neg_injective h] at this
      calc _ ≤ ε ^ 2 * (‖v 0‖ ^ 2 * ‖s 0‖ ^ 2) := by gcongr
        _ = _ := by ring
    have h7 : inner ℝ (v 0) (s 0) = inner ℝ (v 0) (∑ j ∈ F, a j • s j) -
        ∑ j ∈ F, (a j - if j = 0 then 1 else 0) * inner ℝ (v (-j)) (s 0) := by linarith
    rw [h7]
    refine (abs_sub _ _).trans ?_
    rw [hK]
    linarith
  by_contra hne
  have hpos : 0 < |inner ℝ (v 0) (s 0)| := abs_pos.2 hne
  have h1 := key (|inner ℝ (v 0) (s 0)| / (2 * (K + 1))) (by positivity)
  have h2 : |inner ℝ (v 0) (s 0)| / (2 * (K + 1)) * K ≤ |inner ℝ (v 0) (s 0)| / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  linarith

end Hilbert

section Past

variable [IsProbabilityMeasure μ]

/-- The σ-algebra generated by the symbols `ξ ∘ σ (-j)`, `j ≥ m`. -/
@[instance_reducible]
def pastAlgebra {K : Type*} [MeasurableSpace K] (σ : ℤ → Ω → Ω) (ξ : Ω → K) (m : ℕ) :
    MeasurableSpace Ω :=
  ⨆ j : ℕ, MeasurableSpace.comap (fun ω ↦ ξ (σ (-(m + j : ℕ))  ω)) inferInstance

variable {K : Type*} [mK : MeasurableSpace K] {ξ : Ω → K}

omit [IsProbabilityMeasure μ] in
theorem pastAlgebra_le (h : IsShiftAction σ μ) (hξ : Measurable ξ) (m : ℕ) :
    pastAlgebra σ ξ m ≤ (inferInstance : MeasurableSpace Ω) :=
  iSup_le fun _ ↦ (hξ.comp (h.preserving _).measurable).comap_le

omit [MeasurableSpace Ω] in
theorem comap_le_pastAlgebra {m n : ℕ} (hmn : m ≤ n) :
    MeasurableSpace.comap (fun ω ↦ ξ (σ (-(n : ℤ)) ω)) mK ≤ pastAlgebra σ ξ m := by
  refine le_trans (le_of_eq ?_) (le_iSup (fun j : ℕ ↦
    MeasurableSpace.comap (fun ω ↦ ξ (σ (-(m + j : ℕ)) ω)) mK) (n - m))
  rw [Nat.add_sub_cancel' hmn]

omit [MeasurableSpace Ω] in
theorem pastAlgebra_anti {m n : ℕ} (hmn : m ≤ n) : pastAlgebra σ ξ n ≤ pastAlgebra σ ξ m :=
  iSup_le fun j ↦ comap_le_pastAlgebra (by omega)

omit [IsProbabilityMeasure μ] in
/-- Composing with the shift by `-n` moves the past by `n`. -/
theorem measurable_pastAlgebra_comp (h : IsShiftAction σ μ) (m n : ℕ) :
    @Measurable Ω Ω (pastAlgebra σ ξ (m + n)) (pastAlgebra σ ξ m) (σ (-(n : ℤ))) := by
  rw [measurable_iff_comap_le, pastAlgebra, MeasurableSpace.comap_iSup]
  refine iSup_le fun j ↦ ?_
  rw [MeasurableSpace.comap_comp]
  have : (fun ω ↦ ξ (σ (-(m + j : ℕ)) ω)) ∘ σ (-(n : ℤ)) =
      fun ω ↦ ξ (σ (-((m + n + j : ℕ) : ℤ)) ω) := by
    ext ω
    simp only [Function.comp_apply, ← h.add]
    congr 2
    push_cast
    ring
  rw [this]
  exact comap_le_pastAlgebra (by omega)

omit [MeasurableSpace Ω] in
/-- The set where a threshold is exceeded, if it belongs to a σ-algebra, is the set where the
conditional expectation exceeds the threshold. -/
theorem ae_le_iff_le_condExp {m : MeasurableSpace Ω} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
    [IsProbabilityMeasure μ] (hm : m ≤ m₀) {s : Ω → ℝ} (hs : Integrable s μ) {b : ℝ}
    (hb : MeasurableSet[m] {ω | b ≤ s ω}) : ∀ᵐ ω ∂μ, (b ≤ s ω ↔ b ≤ (μ[s | m]) ω) := by
  set V := μ[s | m] with hV
  have hVm : StronglyMeasurable[m] V := stronglyMeasurable_condExp
  have hVi : Integrable V μ := integrable_condExp
  have hset : ∀ A, MeasurableSet[m] A → ∫ ω in A, (V ω - b) ∂μ = ∫ ω in A, (s ω - b) ∂μ := by
    intro A hA
    rw [integral_sub hVi.integrableOn (integrable_const _).integrableOn,
      integral_sub hs.integrableOn (integrable_const _).integrableOn, setIntegral_condExp hm hs hA]
  have hlt : MeasurableSet[m] {ω | V ω < b} := hVm.measurableSet_lt stronglyMeasurable_const
  -- a set on which a function is positive with nonpositive integral is null
  have hnull : ∀ (A : Set Ω) (f : Ω → ℝ), MeasurableSet[m₀] A → Integrable f μ →
      (∀ ω ∈ A, 0 < f ω) → ∫ ω in A, f ω ∂μ ≤ 0 → ∀ᵐ ω ∂μ, ω ∉ A := by
    intro A f hA hf hpos hle
    have h0 : ∀ᵐ ω ∂μ.restrict A, 0 < f ω := (ae_restrict_iff' hA).2 (ae_of_all _ hpos)
    have h1 := (integral_eq_zero_iff_of_nonneg_ae (h0.mono fun ω hω ↦ hω.le) hf.integrableOn).1
      (le_antisymm hle (integral_nonneg_of_ae (h0.mono fun ω hω ↦ hω.le)))
    have h2 : ∀ᵐ _ω ∂μ.restrict A, False := by
      filter_upwards [h0, h1] with ω a1 a2
      exact absurd a2 a1.ne'
    exact (ae_restrict_iff' hA).1 h2
  have h1 : ∀ᵐ ω ∂μ, ω ∉ {ω | b ≤ s ω} ∩ {ω | V ω < b} := by
    refine hnull _ (fun ω ↦ b - V ω) (hm _ (hb.inter hlt)) ((integrable_const b).sub hVi)
      (fun ω hω ↦ sub_pos.2 hω.2) ?_
    have h2 := hset _ (hb.inter hlt)
    have h3 : 0 ≤ ∫ ω in {ω | b ≤ s ω} ∩ {ω | V ω < b}, (s ω - b) ∂μ :=
      setIntegral_nonneg (hm _ (hb.inter hlt)) fun ω hω ↦ sub_nonneg.2 hω.1
    have h4 : ∫ ω in {ω | b ≤ s ω} ∩ {ω | V ω < b}, (b - V ω) ∂μ =
        -∫ ω in {ω | b ≤ s ω} ∩ {ω | V ω < b}, (V ω - b) ∂μ := by
      rw [← integral_neg]; simp
    rw [h4, h2]
    linarith
  have h2 : ∀ᵐ ω ∂μ, ω ∉ {ω | b ≤ s ω}ᶜ ∩ {ω | V ω < b}ᶜ := by
    refine hnull _ (fun ω ↦ b - s ω) (hm _ (hb.compl.inter hlt.compl)) ((integrable_const b).sub hs)
      (fun ω hω ↦ sub_pos.2 (not_le.1 hω.1)) ?_
    have h2 := hset _ (hb.compl.inter hlt.compl)
    have h3 : 0 ≤ ∫ ω in {ω | b ≤ s ω}ᶜ ∩ {ω | V ω < b}ᶜ, (V ω - b) ∂μ :=
      setIntegral_nonneg (hm _ (hb.compl.inter hlt.compl)) fun ω hω ↦ sub_nonneg.2 (not_lt.1 hω.2)
    have h4 : ∫ ω in {ω | b ≤ s ω}ᶜ ∩ {ω | V ω < b}ᶜ, (b - s ω) ∂μ =
        -∫ ω in {ω | b ≤ s ω}ᶜ ∩ {ω | V ω < b}ᶜ, (s ω - b) ∂μ := by
      rw [← integral_neg]; simp
    rw [h4, ← h2]
    linarith
  filter_upwards [h1, h2] with ω a1 a2
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff, not_and, not_lt] at a1 a2
  exact ⟨a1, fun h ↦ by by_contra hcon; exact a2 hcon h⟩

/-- The cell of a real number among those cut by the thresholds `b`. -/
noncomputable def thresholdCell {ι : Type*} (b : ι → ℝ) (t : ℝ) : ι → Bool :=
  fun i ↦ decide (b i ≤ t)

theorem measurable_thresholdCell {ι : Type*} (b : ι → ℝ) : Measurable (thresholdCell b) :=
  Measurable.of_eval fun i ↦ measurable_to_bool (by
    have : (fun t ↦ thresholdCell b t i) ⁻¹' {true} = Set.Ici (b i) := by
      ext t; simp [thresholdCell]
    rw [this]; exact measurableSet_Ici)

/-- **A singular sequence is determined by its past.** The cell of `s` among those cut by countably
many thresholds is, up to a null set, a function of the cells of the terms of the strict past. -/
theorem IsSingularSequence.exists_past (h : IsShiftAction σ μ) {s : Ω → ℝ} (hs : MemLp s 2 μ)
    (hsm : Measurable s) (hsing : IsSingularSequence σ s μ) {ι : Type*} [Countable ι] (b : ι → ℝ) :
    ∃ ξ' : Ω → ι → Bool, Measurable[pastAlgebra σ (thresholdCell b ∘ s) 1] ξ' ∧
      thresholdCell b ∘ s =ᵐ[μ] ξ' := by
  set ξ := thresholdCell b ∘ s with hξ
  have hξm : Measurable ξ := (measurable_thresholdCell b).comp hsm
  have hle := pastAlgebra_le h hξm
  have hsi : Integrable s μ := hs.integrable one_le_two
  set V0 := μ[s | pastAlgebra σ ξ 0] with hV0
  set V1 := μ[s | pastAlgebra σ ξ 1] with hV1
  have hV0m : StronglyMeasurable[pastAlgebra σ ξ 0] V0 := stronglyMeasurable_condExp
  have hV1m : StronglyMeasurable[pastAlgebra σ ξ 1] V1 := stronglyMeasurable_condExp
  have hV0L : MemLp V0 2 μ := MemLp.condExp one_le_two hs
  have hV1L : MemLp V1 2 μ := MemLp.condExp one_le_two hs
  set v := V0 - V1 with hv
  have hvL : MemLp v 2 μ := hV0L.sub hV1L
  have hvi : Integrable v μ := hvL.integrable one_le_two
  have hvm : StronglyMeasurable[pastAlgebra σ ξ 0] v :=
    hV0m.sub (hV1m.mono (pastAlgebra_anti zero_le_one))
  -- `v` is orthogonal to the functions of the strict past
  have hv0 : μ[v | pastAlgebra σ ξ 1] =ᵐ[μ] 0 := by
    have h1 := condExp_sub (hV0L.integrable one_le_two) (hV1L.integrable one_le_two)
      (pastAlgebra σ ξ 1)
    have h2 : μ[V0 | pastAlgebra σ ξ 1] =ᵐ[μ] V1 :=
      condExp_condExp_of_le (pastAlgebra_anti zero_le_one) (hle 0)
    have h3 : μ[V1 | pastAlgebra σ ξ 1] = V1 :=
      condExp_of_stronglyMeasurable (hle 1) hV1m (hV1L.integrable one_le_two)
    filter_upwards [h1, h2] with ω a1 a2
    rw [a1, Pi.sub_apply, a2, h3]
    simp
  have horth : ∀ g : Ω → ℝ, StronglyMeasurable[pastAlgebra σ ξ 1] g → MemLp g 2 μ →
      ∫ ω, v ω * g ω ∂μ = 0 := by
    intro g hg hgL
    have h1 : Integrable (v * g) μ := hvL.integrable_mul hgL
    have h2 := condExp_mul_of_stronglyMeasurable_right hg h1 hvi
    have h3 := integral_condExp (μ := μ) (f := v * g) (hle 1)
    have h4 : ∫ ω, (μ[v * g | pastAlgebra σ ξ 1]) ω ∂μ = 0 := by
      rw [integral_congr_ae (g := fun _ ↦ 0)]
      · simp
      · filter_upwards [h2, hv0] with ω a1 a2
        rw [a1, Pi.mul_apply, a2]
        simp
    rw [h4] at h3
    exact h3.symm
  -- the vectors of `L²`
  have hcomp : ∀ {f : Ω → ℝ}, MemLp f 2 μ → ∀ j, MemLp (f ∘ σ j) 2 μ := fun hf j ↦
    hf.comp_measurePreserving (h.preserving j)
  have hinner : ∀ {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ),
      inner ℝ hf.toLp hg.toLp = ∫ ω, f ω * g ω ∂μ := by
    intro f g hf hg
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω a1 a2
    rw [a1, a2]
    simp [mul_comm]
  have hshift : ∀ (f g : Ω → ℝ), MemLp f 2 μ → MemLp g 2 μ → ∀ i j,
      ∫ ω, f (σ i ω) * g (σ j ω) ∂μ = ∫ ω, f (σ (i - j) ω) * g ω ∂μ := by
    intro f g hf hg i j
    rw [← integral_comp_of_preserving (h.preserving j) (f := fun ω ↦ f (σ (i - j) ω) * g ω)
      ((hcomp hf (i - j)).aestronglyMeasurable.mul hg.aestronglyMeasurable)]
    simp only [← h.add, sub_add_cancel]
  have horth' : ∀ n : ℕ, 0 < n → ∫ ω, v ω * v (σ (-(n : ℤ)) ω) ∂μ = 0 := by
    intro n hn
    refine horth _ ?_ (hcomp hvL _)
    have h1 := hvm.comp_measurable (measurable_pastAlgebra_comp h (ξ := ξ) 0 n)
    exact h1.mono (pastAlgebra_anti (by omega))
  have hzero := inner_eq_zero_of_singular (s := fun j ↦ (hcomp hs j).toLp)
    (v := fun j ↦ (hcomp hvL j).toLp)
    (fun j ↦ by
      rw [hinner, hinner]
      simp only [Function.comp_apply]
      rw [hshift v s hvL hs 0 j, hshift v s hvL hs (-j) 0]
      simp)
    (fun i j hij ↦ by
      rw [hinner]
      simp only [Function.comp_apply]
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · rw [hshift v v hvL hvL i j, show i - j = -((j - i).toNat : ℤ) by omega]
        simp_rw [mul_comm (v (σ _ _))]
        exact horth' _ (by omega)
      · simp_rw [mul_comm (v (σ i _))]
        rw [hshift v v hvL hvL j i, show j - i = -((i - j).toNat : ℤ) by omega]
        simp_rw [mul_comm (v (σ _ _))]
        exact horth' _ (by omega))
    (fun j ↦ by
      rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_comp_measurePreserving hvL.aestronglyMeasurable
        (h.preserving _), eLpNorm_comp_measurePreserving hvL.aestronglyMeasurable (h.preserving _)])
    (fun ε hε ↦ by
      obtain ⟨F, a, h1, h2, h3⟩ := hsing ε hε
      refine ⟨F, a, h1, ?_, h3⟩
      have h4 : ∑ j ∈ F, a j • (hcomp hs j).toLp =
          (memLp_finsetSum F fun j _ ↦ (hcomp hs j).const_mul (a j)).toLp := by
        refine Lp.ext ?_
        have h5 : ∀ᵐ ω ∂μ, ∀ j : ℤ, ((a j • (hcomp hs j).toLp : Lp ℝ 2 μ) : Ω → ℝ) ω =
            a j * s (σ j ω) := ae_all_iff.2 fun j ↦ by
          filter_upwards [Lp.coeFn_smul (a j) (hcomp hs j).toLp, (hcomp hs j).coeFn_toLp]
            with ω b1 b2
          rw [b1, Pi.smul_apply, b2, smul_eq_mul, Function.comp_apply]
        filter_upwards [Lp.coeFn_finsetSum F fun j ↦ a j • (hcomp hs j).toLp, h5,
          (memLp_finsetSum F fun j _ ↦ (hcomp hs j).const_mul (a j)).coeFn_toLp] with ω b1 b2 b3
        rw [b1, Finset.sum_apply, b3]
        exact Finset.sum_congr rfl fun j _ ↦ b2 j
      rw [h4, Lp.norm_toLp]
      exact ENNReal.toReal_le_of_le_ofReal hε.le h2)
  -- `v = 0`
  have hvs : ∫ ω, v ω * s ω ∂μ = ∫ ω, v ω * v ω ∂μ := by
    have h1 : Integrable (v * s) μ := hvL.integrable_mul hs
    have h2 := condExp_mul_of_stronglyMeasurable_left hvm h1 hsi
    have h3 := integral_condExp (μ := μ) (f := v * s) (hle 0)
    have h4 : ∫ ω, (μ[v * s | pastAlgebra σ ξ 0]) ω ∂μ = ∫ ω, (v ω * v ω + v ω * V1 ω) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [h2] with ω a1
      rw [a1, Pi.mul_apply]
      simp only [hv, Pi.sub_apply]
      ring
    have i1 : Integrable (fun ω ↦ v ω * v ω) μ := hvL.integrable_mul hvL
    have i2 : Integrable (fun ω ↦ v ω * V1 ω) μ := hvL.integrable_mul hV1L
    rw [h4, integral_add i1 i2, horth V1 hV1m hV1L,
      add_zero] at h3
    exact h3.symm
  have hvz : v =ᵐ[μ] 0 := by
    rw [hinner] at hzero
    simp only [Function.comp_apply, h.zero] at hzero
    rw [hvs] at hzero
    have h1 := (integral_eq_zero_iff_of_nonneg (fun ω ↦ mul_self_nonneg (v ω))
      (hvL.integrable_mul hvL)).1 hzero
    filter_upwards [h1] with ω hω
    exact mul_self_eq_zero.1 hω
  -- the cells of `s` are those of `E[s | past]`
  refine ⟨thresholdCell b ∘ V1, (measurable_thresholdCell b).comp hV1m.measurable, ?_⟩
  have h1 : ∀ᵐ ω ∂μ, ∀ i, (b i ≤ s ω ↔ b i ≤ V0 ω) := ae_all_iff.2 fun i ↦ by
    refine ae_le_iff_le_condExp (hle 0) hsi ?_
    have h2 : @Measurable Ω (ι → Bool) (pastAlgebra σ ξ 0) _ ξ := by
      have h3 := comap_le_pastAlgebra (σ := σ) (ξ := ξ) (le_refl 0)
      have h4 : (fun ω ↦ ξ (σ (-((0 : ℕ) : ℤ)) ω)) = ξ := by ext ω : 1; simp [h.zero]
      rw [h4] at h3
      exact measurable_iff_comap_le.2 h3
    have h5 : {ω | b i ≤ s ω} = ξ ⁻¹' {c | c i = true} := by
      ext ω; simp [hξ, thresholdCell]
    rw [h5]
    exact h2 (measurable_pi_apply (X := fun _ : ι ↦ Bool) i (measurableSet_singleton true))
  filter_upwards [h1, hvz] with ω a1 a2
  have a3 : V0 ω = V1 ω := sub_eq_zero.1 a2
  ext i
  simp only [hξ, Function.comp_apply, thresholdCell]
  rw [← a3]
  simp only [a1 i]

end Past

section Words

variable [IsProbabilityMeasure μ] {K : Type*} [Fintype K] [DecidableEq K] [MeasurableSpace K]
  [MeasurableSingletonClass K] {ξ : Ω → K}

/-- The entropy of the word `ξ (T^i ω)`, `i < n`. -/
noncomputable def wordEntropy (T : Ω → Ω) (ξ : Ω → K) (n : ℕ) (μ : Measure Ω) : ℝ :=
  ∑ α : Fin n → K, negMulLog (μ.real {ω | ∀ i : Fin n, ξ (T^[i] ω) = α i})

/-- The probability that a word gets from predictions `ϖ i` of its symbol `i` by the preceding
symbols: the predicted symbol has probability `1 - δ` and an equal share of `δ`, the others an equal
share of `δ`. -/
noncomputable def predictedProb (ϖ : ℕ → (ℕ → K) → K) (δ : ℝ) (n : ℕ) (w : ℕ → K) : ℝ :=
  ∏ i ∈ Finset.range n, ((if w i = ϖ i w then 1 - δ else 0) + δ / Fintype.card K)

omit [MeasurableSpace K] [MeasurableSingletonClass K] in
private theorem sum_predictedProb_le [Nonempty K] {ϖ : ℕ → (ℕ → K) → K}
    (hϖ : ∀ i w w', (∀ j < i, w j = w' j) → ϖ i w = ϖ i w') (δ : ℝ)
    (n : ℕ) (k₀ : K) : ∑ α : Fin n → K,
      predictedProb ϖ δ n (fun j ↦ if h : j < n then α ⟨j, h⟩ else k₀) ≤ 1 := by
  have hK : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  induction n with
  | zero => simp [predictedProb]
  | succ n ih =>
    have h1 : ∀ (z : K) (β : Fin n → K), predictedProb ϖ δ (n + 1)
        (fun j ↦ if h : j < n + 1 then (Fin.snoc β z : Fin (n + 1) → K) ⟨j, h⟩ else k₀) =
        predictedProb ϖ δ n (fun j ↦ if h : j < n then β ⟨j, h⟩ else k₀) *
          ((if z = ϖ n (fun j ↦ if h : j < n then β ⟨j, h⟩ else k₀) then 1 - δ else 0) +
            δ / Fintype.card K) := by
      intro z β
      have e1 : ∀ j, j < n →
          (if h : j < n + 1 then (Fin.snoc β z : Fin (n + 1) → K) ⟨j, h⟩ else k₀) =
            if h : j < n then β ⟨j, h⟩ else k₀ := fun j hj ↦ by
        rw [dite_eq_left (by omega : j < n + 1), dite_eq_left hj]
        exact Fin.snoc_castSucc (α := fun _ ↦ K) z β ⟨j, hj⟩
      have e2 : (if h : n < n + 1 then (Fin.snoc β z : Fin (n + 1) → K) ⟨n, h⟩ else k₀) = z := by
        rw [dite_eq_left (by omega : n < n + 1)]
        exact Fin.snoc_last (α := fun _ ↦ K) z β
      rw [predictedProb, Finset.prod_range_succ, predictedProb]
      congr 1
      · refine Finset.prod_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        rw [e1 i hi, hϖ i _ _ fun j hj ↦ e1 j (by omega)]
      · rw [e2, hϖ n _ _ fun j hj ↦ e1 j hj]
    rw [← (Fin.snocEquiv fun _ : Fin (n + 1) ↦ K).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine le_trans (Finset.sum_le_sum fun β _ ↦ ?_) ih
    have h2 : ∑ z : K,
        ((if z = ϖ n (fun j ↦ if h : j < n then β ⟨j, h⟩ else k₀) then 1 - δ else 0) +
          δ / Fintype.card K) = 1 := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ]
      simp only [Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
      ring
    refine le_of_eq ?_
    calc _ = ∑ z : K, predictedProb ϖ δ n (fun j ↦ if h : j < n then β ⟨j, h⟩ else k₀) *
          ((if z = ϖ n (fun j ↦ if h : j < n then β ⟨j, h⟩ else k₀) then 1 - δ else 0) +
            δ / Fintype.card K) := Finset.sum_congr rfl fun z _ ↦ h1 z β
      _ = _ := by rw [← Finset.mul_sum, h2, mul_one]

/-- A symbol that is, up to a null set, a function of the symbols of the strict past is a function
of finitely many of them, except on an event of small probability. -/
theorem exists_predictor [Nonempty K] (h : IsShiftAction σ μ) (hξ : Measurable ξ) {ξ' : Ω → K}
    (hξ' : Measurable[pastAlgebra σ ξ 1] ξ') (hξξ' : ξ =ᵐ[μ] ξ') {η : ℝ} (hη : 0 < η) :
    ∃ (M : ℕ) (ϖ : (Fin M → K) → K),
      μ.real {ω | ξ ω ≠ ϖ fun j ↦ ξ (σ (-((1 + j : ℕ) : ℤ)) ω)} ≤ η := by
  classical
  -- the filtration of the finite pasts
  set w : ℕ → Ω → ℕ → K := fun M ω j ↦ ξ (σ (-((1 + j : ℕ) : ℤ)) ω) with hw
  let 𝓕 : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
    { seq := fun M ↦ ⨆ j : Fin M,
        MeasurableSpace.comap (fun ω ↦ ξ (σ (-((1 + (j : ℕ) : ℕ) : ℤ)) ω)) inferInstance
      mono' := fun M M' hMM ↦ iSup_le fun j ↦ le_iSup (fun j : Fin M' ↦
        MeasurableSpace.comap (fun ω ↦ ξ (σ (-((1 + (j : ℕ) : ℕ) : ℤ)) ω)) inferInstance)
          ⟨j, j.2.trans_le hMM⟩
      le' := fun M ↦ iSup_le fun j ↦ (hξ.comp (h.preserving _).measurable).comap_le }
  have h𝓕 : pastAlgebra σ ξ 1 ≤ ⨆ M, 𝓕 M := by
    refine iSup_le fun j ↦ le_trans ?_ (le_iSup (fun M ↦ 𝓕 M) (j + 1))
    exact le_iSup (fun i : Fin (j + 1) ↦
      MeasurableSpace.comap (fun ω ↦ ξ (σ (-((1 + (i : ℕ) : ℕ) : ℤ)) ω)) inferInstance)
        ⟨j, j.lt_succ_self⟩
  -- the indicators of the symbols are limits of their conditional expectations
  set f : K → Ω → ℝ := fun k ↦ (ξ' ⁻¹' {k}).indicator fun _ ↦ 1 with hf
  have hle : pastAlgebra σ ξ 1 ≤ (inferInstance : MeasurableSpace Ω) := pastAlgebra_le h hξ 1
  have hfm : ∀ k, StronglyMeasurable[pastAlgebra σ ξ 1] (f k) := fun k ↦
    stronglyMeasurable_const.indicator (hξ' (measurableSet_singleton k))
  have hfi : ∀ k, Integrable (f k) μ := fun k ↦
    (integrable_const _).indicator (hle _ (hξ' (measurableSet_singleton k)))
  have hlim : ∀ k, TendstoInMeasure μ (fun M ↦ μ[f k | 𝓕 M]) atTop (f k) := fun k ↦
    tendstoInMeasure_of_tendsto_ae
      (fun M ↦ (stronglyMeasurable_condExp.mono (𝓕.le M)).aestronglyMeasurable)
      ((hfi k).tendsto_ae_condExp ((hfm k).mono h𝓕))
  have hsum : Tendsto (fun M ↦ ∑ k, μ.real {ω | 1 / 2 ≤ dist ((μ[f k | 𝓕 M]) ω) (f k ω)}) atTop
      (𝓝 0) := by
    have h0 : ∑ _k : K, (0 : ℝ) = 0 := Finset.sum_const_zero
    conv => arg 3; rw [← h0]
    refine tendsto_finsetSum _ fun k _ ↦ ?_
    have h1 := tendstoInMeasure_iff_dist.1 (hlim k) (1 / 2) (by norm_num)
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  obtain ⟨M, hM⟩ := (hsum.eventually (gt_mem_nhds hη)).exists
  -- the event `E[1_{ξ' = k} | past of length M] > 1/2` is an event of the word of the past
  have hset : ∀ k, ∃ B : Set (Fin M → K), {ω | 1 / 2 < (μ[f k | 𝓕 M]) ω} =
      {ω | (fun j : Fin M ↦ ξ (σ (-((1 + j : ℕ) : ℤ)) ω)) ∈ B} := by
    intro k
    have h1 : MeasurableSet[𝓕 M] {ω | 1 / 2 < (μ[f k | 𝓕 M]) ω} :=
      stronglyMeasurable_const.measurableSet_lt stronglyMeasurable_condExp
    have h2 : (𝓕 M : MeasurableSpace Ω) = MeasurableSpace.comap
        (fun ω (j : Fin M) ↦ ξ (σ (-((1 + j : ℕ) : ℤ)) ω)) MeasurableSpace.pi := by
      rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      simp_rw [MeasurableSpace.comap_comp]
      rfl
    have h3 : ∀ A : Set Ω, MeasurableSet[𝓕 M] A → ∃ B : Set (Fin M → K),
        A = {ω | (fun j : Fin M ↦ ξ (σ (-((1 + j : ℕ) : ℤ)) ω)) ∈ B} := by
      rw [h2]
      rintro A ⟨B, -, hB⟩
      exact ⟨B, hB.symm⟩
    exact h3 _ h1
  choose B hB using hset
  refine ⟨M, fun α ↦ if hα : ∃ k, α ∈ B k then hα.choose else Classical.arbitrary K, ?_⟩
  refine le_trans ?_ hM.le
  have hsub : ∀ᵐ ω ∂μ, ξ ω ≠ (fun α ↦ if hα : ∃ k, α ∈ B k then hα.choose else
      Classical.arbitrary K) (fun j : Fin M ↦ ξ (σ (-((1 + j : ℕ) : ℤ)) ω)) →
      ω ∈ ⋃ k, {ω | 1 / 2 ≤ dist ((μ[f k | 𝓕 M]) ω) (f k ω)} := by
    filter_upwards [hξξ'] with ω hω hne
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le, Real.dist_eq] at hcon
    have hmem : ∀ k, (fun j : Fin M ↦ ξ (σ (-((1 + j : ℕ) : ℤ)) ω)) ∈ B k ↔ ξ' ω = k := by
      intro k
      have h1 : ((fun j : Fin M ↦ ξ (σ (-((1 + j : ℕ) : ℤ)) ω)) ∈ B k) ↔
          1 / 2 < (μ[f k | 𝓕 M]) ω := by
        have := Set.ext_iff.1 (hB k) ω
        exact this.symm
      rw [h1]
      have h2 := abs_lt.1 (hcon k)
      by_cases hk : ξ' ω = k
      · have : f k ω = 1 := Set.indicator_of_mem (s := ξ' ⁻¹' {k}) hk _
        rw [this] at h2
        exact ⟨fun _ ↦ hk, fun _ ↦ by linarith [h2.1]⟩
      · have : f k ω = 0 := Set.indicator_of_notMem (s := ξ' ⁻¹' {k}) hk _
        rw [this] at h2
        exact ⟨fun h3 ↦ absurd h3 (not_lt.2 (by linarith [h2.2])), fun h3 ↦ absurd h3 hk⟩
    have hex : ∃ k, (fun j : Fin M ↦ ξ (σ (-((1 + j : ℕ) : ℤ)) ω)) ∈ B k := ⟨ξ' ω, (hmem _).2 rfl⟩
    refine hne ?_
    simp only [hex, dite_eq_left]
    rw [hω]
    exact (hmem _).1 hex.choose_spec
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)) ?_
  exact measureReal_iUnion_fintype_le _

/-- A sequence of symbols of a finite alphabet, each a function of the strict past up to a null set,
has entropy zero per symbol. -/
theorem exists_wordEntropy_le [Nonempty K] (h : IsShiftAction σ μ) (hξ : Measurable ξ) {ξ' : Ω → K}
    (hξ' : Measurable[pastAlgebra σ ξ 1] ξ') (hξξ' : ξ =ᵐ[μ] ξ') {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, wordEntropy (σ 1) ξ n μ ≤ ε * n := by
  classical
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hK1 : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos
  -- the parameters
  set δ := min (1 / 2) (ε / 8) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ2 : δ ≤ 1 / 2 := min_le_left _ _
  have hδε : δ ≤ ε / 8 := min_le_right _ _
  set L := log (Fintype.card K / δ) with hL
  have hL0 : 0 ≤ L := log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  obtain ⟨M, ϖ, hϖ⟩ := exists_predictor h hξ hξ' hξξ' (η := ε / (4 * (L + 1))) (by positivity)
  -- the predictions
  set ϖ' : ℕ → (ℕ → K) → K := fun i w ↦ ϖ fun j ↦
    if M ≤ i then w (i - (1 + j)) else Classical.arbitrary K with hϖ'
  have hϖ'c : ∀ i w w', (∀ j < i, w j = w' j) → ϖ' i w = ϖ' i w' := by
    intro i w w' hww
    simp only [hϖ']
    congr 1
    ext j
    by_cases hi : M ≤ i
    · simp only [hi, ite_true]
      exact hww _ (by have := j.2; omega)
    · simp only [hi, ite_false]
  set Q := predictedProb ϖ' δ with hQ
  have hfac : ∀ i w, δ / Fintype.card K ≤
      (if w i = ϖ' i w then 1 - δ else 0) + δ / Fintype.card K := fun i w ↦ by
    split_ifs <;> linarith
  have hdK : 0 < δ / Fintype.card K := by positivity
  have hQpos : ∀ n w, 0 < Q n w := fun n w ↦ Finset.prod_pos fun i _ ↦ hdK.trans_le (hfac i w)
  have hσm : ∀ i : ℕ, Measurable fun ω ↦ ξ ((σ 1)^[i] ω) := fun i ↦
    hξ.comp ((h.preserving 1).measurable.iterate i)
  -- the cost of a word
  set err : ℕ → Set Ω := fun i ↦ {ω | ξ ((σ 1)^[i] ω) ≠ ϖ' i fun j ↦ ξ ((σ 1)^[j] ω)} with herr
  have hϖ'm : ∀ i, Measurable fun ω ↦ ϖ' i fun j ↦ ξ ((σ 1)^[j] ω) := fun i ↦ by
    simp only [hϖ']
    refine (measurable_of_finite ϖ).comp (Measurable.of_eval fun j ↦ ?_)
    by_cases hi : M ≤ i
    · simp only [hi, ite_true]; exact hσm _
    · simp only [hi, ite_false]; exact measurable_const
  have herrm : ∀ i, MeasurableSet (err i) := fun i ↦
    (measurableSet_eq_fun (hσm i) (hϖ'm i)).compl
  have hcost : ∀ n ω, -log (Q n fun j ↦ ξ ((σ 1)^[j] ω)) ≤
      ∑ i ∈ Finset.range n, ((err i).indicator (fun _ ↦ L) ω + 2 * δ) := by
    intro n ω
    simp only [hQ, predictedProb]
    rw [log_prod (fun i _ ↦ (hdK.trans_le (hfac i fun j ↦ ξ ((σ 1)^[j] ω))).ne'),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : ω ∈ err i
    · rw [Set.indicator_of_mem hi]
      have h1 := log_le_log hdK (hfac i fun j ↦ ξ ((σ 1)^[j] ω))
      have h2 : log (δ / Fintype.card K) = -L := by rw [hL, ← log_inv, inv_div]
      rw [h2] at h1
      linarith
    · rw [Set.indicator_of_notMem hi]
      have h1 : ξ ((σ 1)^[i] ω) = ϖ' i fun j ↦ ξ ((σ 1)^[j] ω) := not_not.1 hi
      rw [ite_eq_left h1]
      have h2 : 1 - δ ≤ 1 - δ + δ / Fintype.card K := by linarith
      have h3 := log_le_log (by linarith : 0 < 1 - δ) h2
      have h4 : -(2 * δ) ≤ log (1 - δ) := by
        have h5 := one_sub_inv_le_log_of_pos (by linarith : 0 < 1 - δ)
        have h6 : (1 - δ)⁻¹ ≤ 1 + 2 * δ := by
          rw [inv_le_iff_one_le_mul₀ (by linarith)]
          nlinarith
        linarith
      linarith
  -- the probability of an error
  have herrp : ∀ i, M ≤ i → μ.real (err i) ≤ ε / (4 * (L + 1)) := by
    intro i hi
    have h1 : err i = σ i ⁻¹' {ω | ξ ω ≠ ϖ fun j ↦ ξ (σ (-((1 + j : ℕ) : ℤ)) ω)} := by
      ext ω
      simp only [herr, hϖ', hi, ite_true, Set.mem_ofPred_eq, Set.mem_preimage, h.iterate, ← h.add]
      have : (fun j : Fin M ↦ ξ (σ ((i - (1 + (j : ℕ)) : ℕ) : ℤ) ω)) =
          fun j : Fin M ↦ ξ (σ (-((1 + (j : ℕ) : ℕ) : ℤ) + i) ω) := by
        ext j
        congr 2
        have := j.2
        omega
      rw [this]
    have h2 : MeasurableSet {ω | ξ ω ≠ ϖ fun j ↦ ξ (σ (-((1 + j : ℕ) : ℤ)) ω)} :=
      (measurableSet_eq_fun hξ ((measurable_of_finite ϖ).comp (Measurable.of_eval fun j ↦
        hξ.comp (h.preserving _).measurable))).compl
    rw [h1, measureReal_def, (h.preserving i).measure_preimage h2.nullMeasurableSet]
    exact hϖ
  -- Gibbs's inequality for words
  have hgibbs : ∀ n, wordEntropy (σ 1) ξ n μ ≤ ∫ ω, -log (Q n fun j ↦ ξ ((σ 1)^[j] ω)) ∂μ := by
    intro n
    set k₀ := Classical.arbitrary K
    set W : (Fin n → K) → ℕ → K := fun α j ↦ if h : j < n then α ⟨j, h⟩ else k₀ with hW
    set A : (Fin n → K) → Set Ω := fun α ↦ {ω | ∀ i : Fin n, ξ ((σ 1)^[i] ω) = α i} with hA
    have hAm : ∀ α, MeasurableSet (A α) := fun α ↦ by
      have : A α = ⋂ i : Fin n, {ω | ξ ((σ 1)^[i] ω) = α i} := by ext; simp [hA]
      rw [this]
      exact MeasurableSet.iInter fun i ↦ hσm i (measurableSet_singleton _)
    have hQc : ∀ α ω, ω ∈ A α → Q n (fun j ↦ ξ ((σ 1)^[j] ω)) = Q n (W α) := by
      intro α ω hω
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have e1 : ∀ j < n, ξ ((σ 1)^[j] ω) = W α j := fun j hj ↦ by
        simp only [hW, hj, dite_eq_left]; exact hω ⟨j, hj⟩
      have e2 := hϖ'c i (fun j ↦ ξ ((σ 1)^[j] ω)) (W α) fun j hj ↦ e1 j (by omega)
      simp only [e2, e1 i hi]
    have h1 : ∀ ω, -log (Q n fun j ↦ ξ ((σ 1)^[j] ω)) =
        ∑ α, (A α).indicator (fun _ ↦ -log (Q n (W α))) ω := by
      intro ω
      rw [Finset.sum_eq_single (fun i : Fin n ↦ ξ ((σ 1)^[i] ω))]
      · have : ω ∈ A fun i : Fin n ↦ ξ ((σ 1)^[i] ω) := fun _ ↦ rfl
        rw [Set.indicator_of_mem this, hQc _ ω this]
      · intro α _ hα
        exact Set.indicator_of_notMem (fun hω ↦ hα (funext fun i ↦ (hω i).symm)) _
      · simp
    simp_rw [h1]
    rw [integral_finsetSum _ fun α _ ↦ (integrable_const _).indicator (hAm α)]
    simp_rw [integral_indicator (hAm _), setIntegral_const, smul_eq_mul]
    have h2 : ∀ α, negMulLog (μ.real (A α)) ≤ μ.real (A α) * -log (Q n (W α)) +
        (Q n (W α) - μ.real (A α)) := by
      intro α
      rcases (measureReal_nonneg (μ := μ) (s := A α)).eq_or_lt with h3 | h3
      · rw [← h3]; simp [(hQpos n _).le]
      · have h4 := log_le_sub_one_of_pos (div_pos (hQpos n (W α)) h3)
        rw [log_div (hQpos n _).ne' h3.ne'] at h4
        have h5 := mul_le_mul_of_nonneg_left h4 h3.le
        have h6 : μ.real (A α) * (Q n (W α) / μ.real (A α) - 1) = Q n (W α) - μ.real (A α) := by
          field_simp
        rw [h6] at h5
        rw [negMulLog]
        linarith
    refine (Finset.sum_le_sum fun α _ ↦ h2 α).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h3 : ∑ α, μ.real (A α) = 1 := by
      have h4 := measureReal_biUnion_finset (μ := μ) (s := (Finset.univ : Finset (Fin n → K)))
        (f := A) (fun α _ β _ hαβ ↦ Set.disjoint_left.2 fun ω h5 h6 ↦
          hαβ (funext fun i ↦ (h5 i).symm.trans (h6 i))) fun α _ ↦ hAm α
      rw [← h4]
      have : (⋃ α ∈ (Finset.univ : Finset (Fin n → K)), A α) = Set.univ := by
        ext ω
        simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_univ, iff_true]
        exact ⟨fun i ↦ ξ ((σ 1)^[i] ω), fun _ ↦ rfl⟩
      rw [this, probReal_univ]
    have h4 : ∑ α, Q n (W α) ≤ 1 :=
      sum_predictedProb_le hϖ'c δ n k₀
    linarith
  -- conclusion
  have hbound : ∀ n : ℕ, wordEntropy (σ 1) ξ n μ ≤ M * L + n * (ε / 4 + 2 * δ) := by
    intro n
    have hi1 : ∀ i ∈ Finset.range n,
        Integrable (fun ω ↦ (err i).indicator (fun _ ↦ L) ω + 2 * δ) μ :=
      fun i _ ↦ ((integrable_const _).indicator (herrm i)).add (integrable_const _)
    have hQi : Integrable (fun ω ↦ -log (Q n fun j ↦ ξ ((σ 1)^[j] ω))) μ := by
      have hm : Measurable fun ω ↦ Q n fun j ↦ ξ ((σ 1)^[j] ω) :=
        Finset.measurable_fun_prod _ fun i _ ↦
          (Measurable.ite (measurableSet_eq_fun (hσm i) (hϖ'm i)) measurable_const
            measurable_const).add measurable_const
      refine (integrable_finsetSum _ hi1).mono' (measurable_log.comp hm).neg.aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      have hQ1 : Q n (fun j ↦ ξ ((σ 1)^[j] ω)) ≤ 1 := by
        refine Finset.prod_le_one₀ (fun i _ ↦
          (hdK.trans_le (hfac i fun j ↦ ξ ((σ 1)^[j] ω))).le) fun i _ ↦ ?_
        have : δ / Fintype.card K ≤ δ := div_le_self hδ0.le hK1
        split_ifs <;> linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (neg_nonneg.2 (log_nonpos (hQpos n _).le hQ1))]
      exact hcost n ω
    refine (hgibbs n).trans ((integral_mono hQi (integrable_finsetSum _ hi1) (hcost n)).trans ?_)
    rw [integral_finsetSum _ hi1]
    have h1 : ∀ i ∈ Finset.range n, ∫ ω, ((err i).indicator (fun _ ↦ L) ω + 2 * δ) ∂μ ≤
        (if i < M then L else 0) + (ε / 4 + 2 * δ) := by
      intro i _
      rw [integral_add ((integrable_const _).indicator (herrm i)) (integrable_const _),
        integral_indicator (herrm i), setIntegral_const, integral_const, probReal_univ, one_smul,
        smul_eq_mul]
      by_cases hi : i < M
      · rw [ite_eq_left hi]
        have : μ.real (err i) * L ≤ 1 * L := by gcongr; exact measureReal_le_one
        linarith
      · rw [ite_eq_right hi]
        have h2 : μ.real (err i) * L ≤ ε / (4 * (L + 1)) * (L + 1) := by
          have := herrp i (not_lt.1 hi)
          gcongr
          linarith
        have h3 : ε / (4 * (L + 1)) * (L + 1) = ε / 4 := by field_simp
        linarith
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    gcongr
    calc _ ≤ (Finset.range M).card := Finset.card_le_card fun i hi ↦ by
          rw [Finset.mem_filter] at hi; exact Finset.mem_range.2 hi.2
      _ = M := Finset.card_range M
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (M * L / (ε / 2))
  filter_upwards [eventually_ge_atTop n₀] with n hn
  have h1 : M * L ≤ ε / 2 * n := by
    have h2 : M * L / (ε / 2) ≤ n := hn₀.le.trans (by exact_mod_cast hn)
    rwa [div_le_iff₀' (by positivity)] at h2
  have h3 : (n : ℝ) * (ε / 4 + 2 * δ) ≤ n * (ε / 2) := by gcongr; linarith
  linarith [hbound n]

/-- **A singular sequence has entropy zero**: for the cells of its terms among those cut by finitely
many thresholds, the entropy of the words of length `n` is `o(n)`. -/
theorem IsSingularSequence.eventually_wordEntropy_le (h : IsShiftAction σ μ) {s : Ω → ℝ}
    (hs : MemLp s 2 μ) (hsm : Measurable s) (hsing : IsSingularSequence σ s μ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, wordEntropy (σ 1) (thresholdCell b ∘ s) n μ ≤ ε * n := by
  obtain ⟨ξ', h1, h2⟩ := hsing.exists_past h hs hsm b
  exact exists_wordEntropy_le h ((measurable_thresholdCell b).comp hsm) h1 h2 hε

end Words

end InformationTheory
