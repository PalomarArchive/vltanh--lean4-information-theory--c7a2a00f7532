module

public import InformationTheory.Ensembles.SingularPart
public import InformationTheory.Ensembles.SymbolApprox

/-! # The entropy per sample behind a filter

Let `x` be square integrable on a probability space with an action `σ` of `ℤ`, and let `y` be the
output of a filter of characteristic `F` applied to the sequence `x ∘ σ j`: `F` is the symbol of `y`
(`HasSymbol`). If `x` and `y` have block densities `p n`, `q n` of finite entropy, `F` has almost no
zero and `log |F|` is integrable over the circle, then `H(p n) / n → H` implies
`H(q n) / n → H + ∫ log |F|` (`tendsto_diffEntropy_of_hasSymbol`). If `F` vanishes on a set of
positive measure, or `log |F|` is not integrable, then `H(q n) / n → -∞`
(`tendsto_atBot_diffEntropy_of_hasSymbol`).

The main step (`le_diffEntropy_of_hasSymbol`) is an inequality. Let `a` and `b` have the symbols
`Gₐ` and `G_b`, with `G_b = T Gₐ` outside a null set of the circle. The function `T` is a limit of
trigonometric polynomials without zeros, with convergence of the mean logarithmic modulus; so `b` is
a limit of outputs of finite filters applied to `a`, up to a sequence whose spectrum lies on a null
set, which is singular. Hence the entropy per sample of `b` is at least that of `a` plus `∫ log
|T|`. The theorem follows from this inequality for the filter and for the inverse filter: a limit of
finite filters can only increase the entropy per sample, and the inverse filter, a limit of finite
filters too, bounds the increase.

## Main statements

* `InformationTheory.exists_hasGaussBound_of_hasSymbol`,
  `InformationTheory.le_diffEntropy_of_hasSymbol`
* `InformationTheory.exists_hasGaussBound_output`
* `InformationTheory.exists_symbol_of_tendsto`
* `InformationTheory.tendsto_diffEntropy_of_hasSymbol`,
  `InformationTheory.tendsto_atBot_diffEntropy_of_hasSymbol`
-/

@[expose] public section

open MeasureTheory Real Filter Topology AddCircle
open scoped ComplexConjugate ENNReal

namespace InformationTheory

section Weights

/-- The norm of `f` in `L²` of the measure of density `|G|²` is that of `f G`. -/
theorem eLpNorm_withDensity_enorm_sq {α : Type*} [MeasurableSpace α] {ν : Measure α} {f G : α → ℂ}
    (hf : Measurable f) (hG : Measurable G) :
    eLpNorm f 2 (ν.withDensity fun θ ↦ ‖G θ‖ₑ ^ 2) = eLpNorm (fun θ ↦ f θ * G θ) 2 ν := by
  have hfG : AEStronglyMeasurable (fun θ ↦ f θ * G θ) ν := (hf.mul hG).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hf.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hfG,
    lintegral_withDensity_eq_lintegral_mul _ (hG.eNorm.pow_const 2) (hf.eNorm.pow_const _)]
  congr 1
  refine lintegral_congr fun θ ↦ ?_
  simp only [Pi.mul_apply, ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  rw [eNorm_mul, mul_pow, mul_comm]

theorem isFiniteMeasure_withDensity_enorm_sq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {G : α → ℂ} (hG : MemLp G 2 ν) : IsFiniteMeasure (ν.withDensity fun θ ↦ ‖G θ‖ₑ ^ 2) := by
  refine isFiniteMeasure_withDensity ?_
  have h := hG
  rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hG.aestronglyMeasurable] at h
  have h1 := (ENNReal.rpow_lt_top_iff_of_pos (by simp : (0 : ℝ) < 1 / (2 : ℝ≥0∞).toReal)).1 h
  simpa using h1.ne

/-- Parseval's identity for a trigonometric polynomial. -/
theorem integral_norm_sq_trigPoly (c : ℤ →₀ ℝ) :
    ∫ θ, ‖trigPoly c θ‖ ^ 2 ∂circleMeasure = ∑ j ∈ c.support, c j ^ 2 := by
  have h0 : ∀ m : ℤ, ∫ θ, (fourier m θ : ℂ).re ∂circleMeasure = if m = 0 then 1 else 0 := by
    intro m
    have h1 := integral_re_fourier_mul m 0
    simp only [fourier_zero, Complex.one_re, mul_one, neg_zero] at h1
    rw [h1]
    split_ifs <;> norm_num
  have hi : ∀ i j : ℤ, Integrable (fun θ ↦ c i * c j * (fourier (i - j) θ : ℂ).re) circleMeasure :=
    fun i j ↦ (integrable_re_fourier _ _).const_mul _
  simp_rw [norm_sq_trigPoly]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi i j]
  refine Finset.sum_congr rfl fun i hi' ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hi i j, Finset.sum_eq_single i]
  · rw [integral_const_mul, h0]; simp [sq]
  · intro j _ hj
    rw [integral_const_mul, h0, ite_eq_right (sub_ne_zero.2 hj.symm), mul_zero]
  · exact fun h ↦ absurd hi' h

end Weights

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {σ : ℤ → Ω → Ω} {x : Ω → ℝ} {ν : Measure UnitAddCircle} [IsFiniteMeasure ν]

omit [IsProbabilityMeasure μ] in
/-- **Singular spectrum.** A variable whose symbol vanishes outside a set of Lebesgue measure zero,
invariant under `θ ↦ -θ`, gives a singular sequence. -/
theorem isSingularSequence_of_hasSymbol (h : IsShiftAction σ μ) (hx : MemLp x 2 μ)
    (hν : IsSpectralMeasure σ x μ ν) {s : Ω → ℝ} {D : UnitAddCircle → ℂ} (hDm : Measurable D)
    (hs : HasSymbol σ x μ ν s D) {S : Set UnitAddCircle} (hS : MeasurableSet S)
    (hS0 : circleMeasure S = 0) (hSn : ∀ θ, -θ ∈ S ↔ θ ∈ S) (hD : ∀ θ ∉ S, D θ = 0) :
    IsSingularSequence σ s μ := by
  classical
  intro ε hε
  have hDL : MemLp D 2 ν := (hs.eLpNorm_eq hν h hx).2.1
  have := isFiniteMeasure_withDensity_enorm_sq hDL
  -- a function that is `1` outside `S` and small on `S`
  set K := (eLpNorm D 2 ν).toReal with hK
  have hK0 : 0 ≤ K := ENNReal.toReal_nonneg
  set δ := ε / (2 * (K + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  set T : UnitAddCircle → ℂ := fun θ ↦ if θ ∈ S then (δ : ℂ) else 1 with hT
  have hTm : Measurable T := Measurable.ite hS measurable_const measurable_const
  have hTae : ∀ᵐ θ ∂circleMeasure, T θ = 1 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hS0] with θ hθ
    simp [hT, hθ]
  have hTb : ∀ θ, ‖T θ‖ ≤ δ + 1 := fun θ ↦ by
    simp only [hT]
    split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0]; linarith
    · rw [norm_one]; linarith
  set ν' := ν.withDensity (fun θ ↦ ‖D θ‖ₑ ^ 2) + circleMeasure with hν'
  obtain ⟨q, -, hq, -⟩ := exists_trigPoly_close (ν := ν') hTm
    (fun θ ↦ by
      simp only [hT]
      split_ifs
      · exact_mod_cast hδ0.ne'
      · exact one_ne_zero)
    (fun θ ↦ by
      simp only [hT, hSn]
      split_ifs <;> simp)
    (fun θ _ ↦ by
      simp only [hT]
      split_ifs
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0]
      · simp)
    (MemLp.of_bound hTm.aestronglyMeasurable _ (ae_of_all _ hTb))
    ((integrable_zero _ _ _).congr (by
      filter_upwards [hTae] with θ hθ
      simp [hθ])) (half_pos hε)
  have hq1 : eLpNorm (trigPoly q - T) 2 (ν.withDensity fun θ ↦ ‖D θ‖ₑ ^ 2) ≤
      ENNReal.ofReal (ε / 2) :=
    (eLpNorm_mono_measure _ (Measure.le_add_right le_rfl)).trans hq
  have hq2 : eLpNorm (trigPoly q - T) 2 circleMeasure ≤ ENNReal.ofReal (ε / 2) :=
    (eLpNorm_mono_measure _ (Measure.le_add_left le_rfl)).trans hq
  refine ⟨insert 0 q.support, q, Finset.mem_insert_self _ _, ?_, ?_⟩
  · -- the combination of the `s ∘ σ j`
    have e1 : (fun ω ↦ ∑ j ∈ insert 0 q.support, q j * s (σ j ω)) = shiftSum σ s q := by
      ext ω
      rw [shiftSum, Finsupp.sum]
      refine (Finset.sum_subset (Finset.subset_insert _ _) fun j _ hj ↦ ?_).symm
      rw [Finsupp.notMem_support_iff.1 hj, zero_mul]
    have hqm : Measurable (trigPoly q) := (continuous_trigPoly q).measurable
    rw [e1, ((hs.shiftSum h hx q).eLpNorm_eq hν h hx).2.2, ← eLpNorm_withDensity_enorm_sq hqm hDm]
    have e2 : trigPoly q = (trigPoly q - T) + T := by simp
    rw [e2]
    refine (eLpNorm_add_le one_le_two).trans ?_
    have h1 : eLpNorm T 2 (ν.withDensity fun θ ↦ ‖D θ‖ₑ ^ 2) ≤ ENNReal.ofReal (ε / 2) := by
      rw [eLpNorm_withDensity_enorm_sq hTm hDm]
      refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := δ) (g := D)
        (hTm.mul hDm).aestronglyMeasurable (ae_of_all _ fun θ ↦ ?_) 2).trans ?_
      · change ‖T θ * D θ‖ ≤ δ * ‖D θ‖
        by_cases hθ : θ ∈ S
        · have : T θ = δ := by simp only [hT, hθ, ite_true]
          rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0]
        · rw [hD θ hθ]; simp
      · rw [← ENNReal.ofReal_toReal hDL.eLpNorm_ne_top, ← ENNReal.ofReal_mul hδ0.le]
        refine ENNReal.ofReal_le_ofReal ?_
        calc δ * K ≤ δ * (K + 1) := by gcongr; linarith
          _ = ε / 2 := by rw [hδ]; field_simp
    refine (add_le_add hq1 h1).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  · -- the coefficients
    set d : ℤ →₀ ℝ := q - Finsupp.single 0 1 with hd
    have hdj : ∀ j, d j = q j - if j = 0 then 1 else 0 := fun j ↦ by
      rw [hd, Finsupp.sub_apply, Finsupp.single_apply]
      simp only [eq_comm]
    have h1 : ∑ j ∈ insert 0 q.support, (q j - if j = 0 then 1 else 0) ^ 2 =
        ∑ j ∈ d.support, d j ^ 2 := by
      simp_rw [← hdj]
      refine (Finset.sum_subset (fun j hj ↦ ?_) fun j _ hj ↦ ?_).symm
      · by_contra hcon
        rw [Finset.mem_insert, not_or] at hcon
        rw [Finsupp.mem_support_iff, hdj, ite_eq_right hcon.1,
          Finsupp.notMem_support_iff.1 hcon.2, sub_zero] at hj
        exact hj rfl
      · rw [Finsupp.notMem_support_iff.1 hj]; ring
    rw [h1, ← integral_norm_sq_trigPoly]
    have h2 : eLpNorm (trigPoly d) 2 circleMeasure ≤ ENNReal.ofReal (ε / 2) := by
      refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) hq2
      filter_upwards [hTae] with θ hθ
      rw [hd, trigPoly_sub, Pi.sub_apply, hθ]
      congr 1
      simp [trigPoly]
    rw [(memLp_trigPoly d 2).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    simp only [ENNReal.toReal_ofNat, rpow_ofNat] at h2
    have h3 : 0 ≤ ∫ θ, ‖trigPoly d θ‖ ^ 2 ∂circleMeasure := integral_nonneg fun _ ↦ by positivity
    rw [← one_div, ← sqrt_eq_rpow, sqrt_le_left (by positivity)] at h2
    refine h2.trans ?_
    nlinarith

/-- **The bound for a limit of filters.** Let `a` have block densities `p n` and symbol `Gₐ`, and
let `b` have the symbol `G_b`, with `G_b = T Gₐ` outside a set of Lebesgue measure zero, for a
function `T` without zeros on the circle that satisfies the conditions of `exists_trigPoly_close`.
If `H(p n) / n ≥ r` for infinitely many `n`, then `b` is, up to a singular sequence, a limit `y'` of
outputs of finite filters, and `y'` has the bound that corresponds to the entropy
`r + ∫ log |T| - η` per sample, for every `η > 0`. No density of `b` is assumed. -/
theorem exists_hasGaussBound_of_hasSymbol (h : IsShiftAction σ μ) (hx : MemLp x 2 μ)
    (hν : IsSpectralMeasure σ x μ ν) {a b : Ω → ℝ} {p : (n : ℕ) → (Fin n → ℝ) → ℝ}
    (hp : IsOrbitDensity (σ 1) a p μ) {Ga Gb T : UnitAddCircle → ℂ}
    (hGam : Measurable Ga) (hGbm : Measurable Gb) (ha : HasSymbol σ x μ ν a Ga)
    (hb : HasSymbol σ x μ ν b Gb) (hTm : Measurable T) (hT0 : ∀ θ, T θ ≠ 0)
    (hTc : ∀ θ, T (-θ) = conj (T θ)) (hTr : ∀ θ, (fourier 1 θ : ℂ).im = 0 → T θ = ‖T θ‖)
    (hT2 : MemLp (fun θ ↦ T θ * Ga θ) 2 ν) (hlog : Integrable (fun θ ↦ log ‖T θ‖) circleMeasure)
    {S : Set UnitAddCircle} (hS : MeasurableSet S) (hS0 : circleMeasure S = 0)
    (hSn : ∀ θ, -θ ∈ S ↔ θ ∈ S) (hG : ∀ θ ∉ S, Gb θ = T θ * Ga θ) {r : ℝ}
    (hr : ∃ᶠ n : ℕ in atTop, r ≤ diffEntropy (p n) / n) {η : ℝ} (hη : 0 < η) :
    ∃ y' : Ω → ℝ, Measurable y' ∧ MemLp y' 2 μ ∧ IsSingularSequence σ (fun ω ↦ b ω - y' ω) μ ∧
      HasGaussBound (σ 1) y'
        (1 / 2 * log (2 * π) + (∫ ω, y' ω ^ 2 ∂μ) / 2 - (r + (meanLog T - η))) μ := by
  have haL := (ha.eLpNorm_eq hν h hx).1
  have hGaL := (ha.eLpNorm_eq hν h hx).2.1
  have := isFiniteMeasure_withDensity_enorm_sq hGaL
  -- trigonometric polynomials close to `T`
  have hT2' : MemLp T 2 (ν.withDensity fun θ ↦ ‖Ga θ‖ₑ ^ 2) := by
    rw [MemLp, eLpNorm_withDensity_enorm_sq hTm hGam]; exact hT2
  have hex : ∀ m : ℕ, ∃ c : ℤ →₀ ℝ, (∀ θ, trigPoly c θ ≠ 0) ∧
      eLpNorm (trigPoly c - T) 2 (ν.withDensity fun θ ↦ ‖Ga θ‖ₑ ^ 2) ≤
        ENNReal.ofReal (min η ((m : ℝ) + 1)⁻¹) ∧
      |meanLog (trigPoly c) - meanLog T| ≤ min η ((m : ℝ) + 1)⁻¹ := fun m ↦
    exists_trigPoly_close hTm hT0 hTc hTr hT2' hlog (by positivity)
  choose c hc0 hc1 hc2 using hex
  have hTGm : Measurable fun θ ↦ T θ * Ga θ := hTm.mul hGam
  have hlim : Tendsto (fun m ↦ eLpNorm ((fun θ ↦ trigPoly (c m) θ * Ga θ) - fun θ ↦ T θ * Ga θ) 2 ν)
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le)
      fun m ↦ ?_
    have e : ((fun θ ↦ trigPoly (c m) θ * Ga θ) - fun θ ↦ T θ * Ga θ) =
        fun θ ↦ (trigPoly (c m) - T) θ * Ga θ := by
      ext θ; simp only [Pi.sub_apply]; ring
    simp only [e]
    rw [← eLpNorm_withDensity_enorm_sq ((continuous_trigPoly _).measurable.sub hTm) hGam]
    exact (hc1 m).trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))
  -- the limit of the outputs of the finite filters
  obtain ⟨y', hy'm, hy's, hy'lim⟩ := exists_hasSymbol_of_tendsto hν h hx
    (fun m ↦ ha.shiftSum h hx (c m)) hTGm.aestronglyMeasurable hlim
  have hsing : IsSingularSequence σ (fun ω ↦ b ω - y' ω) μ :=
    isSingularSequence_of_hasSymbol h hx hν (hGbm.sub hTGm) (hb.sub hy's) hS hS0 hSn fun θ hθ ↦ by
      rw [Pi.sub_apply, hG θ hθ, sub_self]
  choose A l hA0 hA1 hA2 using fun m ↦ exists_finiteFilter_eq h a (hc0 m)
  exact ⟨y', hy'm, (hy's.eLpNorm_eq hν h hx).1, hsing,
    hasGaussBound_of_tendsto_filter h hp haL (hy's.eLpNorm_eq hν h hx).1 hy'm hA0 (l := l) (by
      refine hy'lim.congr fun m ↦ ?_
      congr 2
      ext ω
      exact hA2 m ω) (fun m ↦ by
        rw [hA1]
        have := (abs_le.1 ((hc2 m).trans (min_le_left _ _))).1
        linarith) hr⟩

/-- **The inequality for a limit of filters.** Under the conditions of
`exists_hasGaussBound_of_hasSymbol`, if `b` has the block densities `q n` of finite entropy, then
`H(q N) ≥ N (r + ∫ log |T|)` for every `N ≥ 1`. -/
theorem le_diffEntropy_of_hasSymbol (h : IsShiftAction σ μ) (hx : MemLp x 2 μ)
    (hν : IsSpectralMeasure σ x μ ν) {a b : Ω → ℝ} {p q : (n : ℕ) → (Fin n → ℝ) → ℝ}
    (hp : IsOrbitDensity (σ 1) a p μ) (hq : IsOrbitDensity (σ 1) b q μ)
    {Ga Gb T : UnitAddCircle → ℂ} (hGam : Measurable Ga) (hGbm : Measurable Gb)
    (ha : HasSymbol σ x μ ν a Ga) (hb : HasSymbol σ x μ ν b Gb) (hTm : Measurable T)
    (hT0 : ∀ θ, T θ ≠ 0) (hTc : ∀ θ, T (-θ) = conj (T θ))
    (hTr : ∀ θ, (fourier 1 θ : ℂ).im = 0 → T θ = ‖T θ‖)
    (hT2 : MemLp (fun θ ↦ T θ * Ga θ) 2 ν) (hlog : Integrable (fun θ ↦ log ‖T θ‖) circleMeasure)
    {S : Set UnitAddCircle} (hS : MeasurableSet S) (hS0 : circleMeasure S = 0)
    (hSn : ∀ θ, -θ ∈ S ↔ θ ∈ S) (hG : ∀ θ ∉ S, Gb θ = T θ * Ga θ) {r : ℝ}
    (hr : ∃ᶠ n : ℕ in atTop, r ≤ diffEntropy (p n) / n) {N : ℕ} (hN : 0 < N) :
    N * (r + meanLog T) ≤ diffEntropy (q N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨y', hy'm, hy'L, hsing, hbound⟩ := exists_hasGaussBound_of_hasSymbol h hx hν hp hGam hGbm
    ha hb hTm hT0 hTc hTr hT2 hlog hS hS0 hSn hG hr (div_pos hε hN')
  have h1 := hbound.le_diffEntropy_add h hy'L hy'm (hb.eLpNorm_eq hν h hx).1 hsing hq hN
  have h2 : (N : ℝ) * (ε / N) = ε := by field_simp
  nlinarith

omit [IsProbabilityMeasure μ] in
/-- The symbol of a limit of finite combinations. If the combinations of coefficients `c m` tend to
`y` in `L²(μ)`, and the trigonometric polynomials with these coefficients tend to `R` in `L²` of the
circle, then `y` has a symbol equal to `R` almost everywhere for the Lebesgue measure, a function
`F` with `F(-θ) = conj (F θ)`. -/
theorem exists_symbol_of_tendsto (h : IsShiftAction σ μ) (hx : MemLp x 2 μ)
    (hν : IsSpectralMeasure σ x μ ν) {y : Ω → ℝ} (hy : MemLp y 2 μ) {c : ℕ → ℤ →₀ ℝ}
    (hc : Tendsto (fun m ↦ eLpNorm (shiftSum σ x (c m) - y) 2 μ) atTop (𝓝 0))
    {R : UnitAddCircle → ℂ}
    (hR : Tendsto (fun m ↦ eLpNorm (trigPoly (c m) - R) 2 circleMeasure) atTop (𝓝 0)) :
    ∃ F : UnitAddCircle → ℂ, Measurable F ∧ (∀ θ, F (-θ) = conj (F θ)) ∧ F =ᵐ[circleMeasure] R ∧
      HasSymbol σ x μ ν y F := by
  classical
  set ρ : Measure UnitAddCircle := ν + circleMeasure with hρ
  have hadd : ∀ f : UnitAddCircle → ℂ, Continuous f →
      eLpNorm f 2 ρ ≤ eLpNorm f 2 ν + eLpNorm f 2 circleMeasure := fun f hf ↦ by
    have hm := hf.measurable.aestronglyMeasurable (μ := ρ)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hf.measurable.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hf.measurable.aestronglyMeasurable, hρ, lintegral_add_measure]
    exact ENNReal.rpow_add_le_add_rpow _ _ (by simp) (by simp; norm_num)
  have hcL : ∀ m, MemLp (trigPoly (c m)) 2 ρ := fun m ↦ memLp_trigPoly _ _
  -- the trigonometric polynomials are Cauchy in `L²(ν + λ)`
  have hyc : CauchySeq fun m ↦ (memLp_shiftSum h hx (c m)).toLp :=
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _
      (fun m ↦ memLp_shiftSum h hx (c m)) _ hy).2 hc).cauchySeq
  have hRL : MemLp R 2 circleMeasure :=
    (tendsto_eLpNorm_of_tendsto_sub hR fun m ↦ memLp_trigPoly _ _).1
  have hRc : CauchySeq fun m ↦ (memLp_trigPoly (ν := circleMeasure) (c m) 2).toLp :=
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun m ↦ memLp_trigPoly (c m) 2) _ hRL).2 hR).cauchySeq
  have hC : CauchySeq fun m ↦ (hcL m).toLp := by
    rw [Metric.cauchySeq_iff] at hyc hRc ⊢
    intro ε hε
    obtain ⟨M₁, hM₁⟩ := hyc (ε / 2) (half_pos hε)
    obtain ⟨M₂, hM₂⟩ := hRc (ε / 2) (half_pos hε)
    refine ⟨max M₁ M₂, fun m hm k hk ↦ ?_⟩
    have h1 := hM₁ m ((le_max_left _ _).trans hm) k ((le_max_left _ _).trans hk)
    have h2 := hM₂ m ((le_max_right _ _).trans hm) k ((le_max_right _ _).trans hk)
    rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp] at h1 h2 ⊢
    have e1 : shiftSum σ x (c m) - shiftSum σ x (c k) = shiftSum σ x (c m - c k) := by
      ext ω; rw [shiftSum_sub]; rfl
    have e2 : trigPoly (c m) - trigPoly (c k) = trigPoly (c m - c k) := by
      ext θ; rw [trigPoly_sub]; rfl
    rw [e1, ← hν.eLpNorm_eq h hx] at h1
    rw [e2] at h2 ⊢
    have h3 : eLpNorm (trigPoly (c m - c k)) 2 ν ≠ ⊤ := (memLp_trigPoly _ _).eLpNorm_ne_top
    have h4 : eLpNorm (trigPoly (c m - c k)) 2 circleMeasure ≠ ⊤ :=
      (memLp_trigPoly _ _).eLpNorm_ne_top
    have h5 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h3, h4⟩)
      (hadd _ (continuous_trigPoly (c m - c k)))
    rw [ENNReal.toReal_add h3 h4] at h5
    linarith
  obtain ⟨F₀, hF₀⟩ := cauchySeq_tendsto_of_complete hC
  have hF₀L := Lp.memLp F₀
  have hlim : Tendsto (fun m ↦ eLpNorm (trigPoly (c m) - (F₀ : UnitAddCircle → ℂ)) 2 ρ)
      atTop (𝓝 0) := by
    have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ F₀).1 hF₀
    refine h1.congr fun m ↦ eLpNorm_congr_ae ?_
    filter_upwards [(hcL m).coeFn_toLp] with θ a1
    rw [Pi.sub_apply, Pi.sub_apply, a1]
  obtain ⟨ns, -, hns⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hlim).exists_seq_tendsto_ae
  -- the pointwise limit along a subsequence
  set S : Set UnitAddCircle :=
    {θ | ∃ l, Tendsto (fun k ↦ trigPoly (c (ns k)) θ) atTop (𝓝 l)} with hS
  have hSm : MeasurableSet S := measurableSet_exists_tendsto fun k ↦
    (continuous_trigPoly _).measurable
  have hSn : ∀ θ l, Tendsto (fun k ↦ trigPoly (c (ns k)) θ) atTop (𝓝 l) →
      Tendsto (fun k ↦ trigPoly (c (ns k)) (-θ)) atTop (𝓝 (conj l)) := fun θ l hl ↦ by
    simp_rw [trigPoly_neg]
    exact (Complex.continuous_conj.tendsto _).comp hl
  set F : UnitAddCircle → ℂ := fun θ ↦ if hθ : θ ∈ S then hθ.choose else 1 with hF
  have hFl : ∀ θ l, Tendsto (fun k ↦ trigPoly (c (ns k)) θ) atTop (𝓝 l) → F θ = l := fun θ l hl ↦ by
    have hθ : θ ∈ S := ⟨l, hl⟩
    simp only [hF, hθ, dite_true]
    exact tendsto_nhds_unique hθ.choose_spec hl
  have hFm : Measurable F := by
    refine measurable_of_tendsto_metrizable
      (f := fun k θ ↦ if θ ∈ S then trigPoly (c (ns k)) θ else 1)
      (fun k ↦ Measurable.ite hSm (continuous_trigPoly _).measurable measurable_const)
      (tendsto_pi_nhds.2 fun θ ↦ ?_)
    by_cases hθ : θ ∈ S
    · obtain ⟨l, hl⟩ := hθ
      rw [hFl θ l hl]
      have : θ ∈ S := ⟨l, hl⟩
      simpa only [this, ite_true] using hl
    · simp only [hF, hθ, ite_false, dite_false]
      exact tendsto_const_nhds
  have hFc : ∀ θ, F (-θ) = conj (F θ) := fun θ ↦ by
    by_cases hθ : θ ∈ S
    · obtain ⟨l, hl⟩ := hθ
      rw [hFl θ l hl, hFl _ _ (hSn θ l hl)]
    · have hθ' : -θ ∉ S := fun ⟨l, hl⟩ ↦ hθ ⟨conj l, by simpa using hSn _ l hl⟩
      simp only [hF, hθ, hθ', dite_false, map_one]
  have hFF₀ : F =ᵐ[ρ] F₀ := by
    filter_upwards [hns] with θ hθ using hFl θ _ hθ
  have hlimF : Tendsto (fun m ↦ eLpNorm (trigPoly (c m) - F) 2 ρ) atTop (𝓝 0) :=
    hlim.congr fun m ↦ eLpNorm_congr_ae (by
      filter_upwards [hFF₀] with θ hθ
      rw [Pi.sub_apply, Pi.sub_apply, hθ])
  have hmono : ∀ ρ' : Measure UnitAddCircle, ρ' ≤ ρ →
      Tendsto (fun m ↦ eLpNorm (trigPoly (c m) - F) 2 ρ') atTop (𝓝 0) := fun ρ' hρ' ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlimF (fun _ ↦ zero_le)
      fun m ↦ eLpNorm_mono_measure _ hρ'
  refine ⟨F, hFm, hFc, ?_, hy.aestronglyMeasurable, hFm.aestronglyMeasurable, c, hc,
    hmono ν (Measure.le_add_right le_rfl)⟩
  -- `F = R` almost everywhere
  have h1 := (hmono circleMeasure (Measure.le_add_left le_rfl)).add hR
  rw [add_zero] at h1
  have h2 : eLpNorm (F - R) 2 circleMeasure = 0 := by
    refine le_antisymm (ge_of_tendsto' h1 fun m ↦ ?_) zero_le
    have e : F - R = (trigPoly (c m) - R) - (trigPoly (c m) - F) := by abel
    rw [e, add_comm]
    exact eLpNorm_sub_le one_le_two
  have h3 := (eLpNorm_eq_zero_iff two_ne_zero).1 h2
  filter_upwards [h3] with θ hθ
  exact sub_eq_zero.1 hθ

/-- The points `θ = -θ` of the circle form a set of measure zero. -/
theorem circleMeasure_im_eq_zero : circleMeasure {θ | (fourier 1 θ : ℂ).im = 0} = 0 := by
  have h1 : {θ : UnitAddCircle | (fourier 1 θ : ℂ).im = 0} ⊆
      toCircle ⁻¹' {1} ∪ toCircle ⁻¹' {-1} := by
    intro θ hθ
    have h2 : (toCircle θ : ℂ).im = 0 := by
      have : (fourier 1 θ : ℂ).im = 0 := hθ
      rwa [fourier_one] at this
    have h3 : ‖(toCircle θ : ℂ)‖ = 1 := Circle.norm_coe _
    have h4 : (toCircle θ : ℂ) = ((toCircle θ : ℂ).re : ℂ) := by
      apply Complex.ext <;> simp [h2]
    rw [h4, Complex.norm_real, Real.norm_eq_abs] at h3
    rcases eq_or_eq_neg_of_abs_eq h3 with h5 | h5
    · left
      exact Circle.ext (by rw [h4, h5]; simp)
    · right
      exact Circle.ext (by rw [h4, h5]; simp)
  have hinj : Function.Injective (toCircle (T := (1 : ℝ))) := injective_toCircle one_ne_zero
  have h2 : ∀ z : Circle, circleMeasure (toCircle ⁻¹' {z}) = 0 := fun z ↦ by
    have : (toCircle (T := (1 : ℝ)) ⁻¹' {z}).Subsingleton :=
      Set.subsingleton_singleton.preimage hinj
    exact this.measure_zero _
  exact measure_mono_null h1 (measure_union_null (h2 _) (h2 _))

/-- For a function `F` on the circle with `F(-θ) = conj (F θ)` and almost no zero: a set of measure
zero, invariant under `θ ↦ -θ`, that contains the zeros of `F` and the points `θ = -θ`. -/
theorem exists_exceptionalSet {F : UnitAddCircle → ℂ} (hFm : Measurable F)
    (hFc : ∀ θ, F (-θ) = conj (F θ)) (hF0 : ∀ᵐ θ ∂circleMeasure, F θ ≠ 0) :
    ∃ S : Set UnitAddCircle, MeasurableSet S ∧ circleMeasure S = 0 ∧ (∀ θ, -θ ∈ S ↔ θ ∈ S) ∧
      (∀ θ ∉ S, F θ ≠ 0) ∧ ∀ θ, (fourier 1 θ : ℂ).im = 0 → θ ∈ S := by
  have him : Measurable fun θ : UnitAddCircle ↦ (fourier 1 θ : ℂ).im :=
    (Complex.continuous_im.comp (fourier 1).continuous).measurable
  refine ⟨{θ | F θ = 0} ∪ {θ | (fourier 1 θ : ℂ).im = 0},
    (hFm (measurableSet_singleton 0)).union (him (measurableSet_singleton 0)),
    measure_union_null (measure_eq_zero_iff_ae_notMem.2 hF0) circleMeasure_im_eq_zero, fun θ ↦ ?_,
    fun θ hθ h0 ↦ hθ (Or.inl h0), fun θ hθ ↦ Or.inr hθ⟩
  have h1 : (fourier 1 (-θ) : ℂ) = conj (fourier 1 θ : ℂ) := by
    rw [← fourier_neg]; simp [fourier_apply]
  simp only [Set.mem_union, Set.mem_ofPred_eq, h1, hFc, Complex.conj_im, neg_eq_zero,
    map_eq_zero]

/-- **The bound for the output of a filter.** Let `x` have block densities `p n` with
`H(p n) / n ≥ r` for infinitely many `n`, and let `y` be the output of the filter of characteristic
`F`, with almost no zero and with `log |F|` integrable over the circle. Then `y` is, up to a
singular sequence, a variable `y'` with the bound that corresponds to the entropy
`r + ∫ log |F| - η` per sample, for every `η > 0`. No density of `y` is assumed. -/
theorem exists_hasGaussBound_output (h : IsShiftAction σ μ) (hx : MemLp x 2 μ)
    (hν : IsSpectralMeasure σ x μ ν) {y : Ω → ℝ} {p : (n : ℕ) → (Fin n → ℝ) → ℝ}
    (hp : IsOrbitDensity (σ 1) x p μ) {F : UnitAddCircle → ℂ} (hFm : Measurable F)
    (hFc : ∀ θ, F (-θ) = conj (F θ)) (hy : HasSymbol σ x μ ν y F)
    (hF0 : ∀ᵐ θ ∂circleMeasure, F θ ≠ 0) (hlog : Integrable (fun θ ↦ log ‖F θ‖) circleMeasure)
    {r : ℝ} (hr : ∃ᶠ n : ℕ in atTop, r ≤ diffEntropy (p n) / n) {η : ℝ} (hη : 0 < η) :
    ∃ y' : Ω → ℝ, Measurable y' ∧ MemLp y' 2 μ ∧ IsSingularSequence σ (fun ω ↦ y ω - y' ω) μ ∧
      HasGaussBound (σ 1) y'
        (1 / 2 * log (2 * π) + (∫ ω, y' ω ^ 2 ∂μ) / 2 - (r + (meanLog F - η))) μ := by
  classical
  have hFL : MemLp F 2 ν := (hy.eLpNorm_eq hν h hx).2.1
  obtain ⟨S, hSm, hS0, hSn, hSne, hSim⟩ := exists_exceptionalSet hFm hFc hF0
  set T : UnitAddCircle → ℂ := fun θ ↦ if θ ∈ S then 1 else F θ with hT
  have hTm : Measurable T := Measurable.ite hSm measurable_const hFm
  have hl : (fun θ ↦ log ‖T θ‖) =ᵐ[circleMeasure] fun θ ↦ log ‖F θ‖ := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hS0] with θ hθ
    simp [hT, hθ]
  have hm : meanLog T = meanLog F := integral_congr_ae hl
  rw [← hm]
  exact exists_hasGaussBound_of_hasSymbol h hx hν hp measurable_const hFm
    (hasSymbol_self (ν := ν) h hx) hy hTm
    (fun θ ↦ by
      by_cases hθ : θ ∈ S
      · simp [hT, hθ]
      · simpa [hT, hθ] using hSne θ hθ)
    (fun θ ↦ by
      by_cases hθ : θ ∈ S
      · simp [hT, hθ, (hSn θ).2 hθ]
      · simp [hT, hθ, mt (hSn θ).1 hθ, hFc])
    (fun θ hθ ↦ by simp [hT, hSim θ hθ])
    (by
      refine ((memLp_const (1 : ℝ)).add hFL.norm).mono
        (hTm.mul measurable_const).aestronglyMeasurable (ae_of_all _ fun θ ↦ ?_)
      rw [mul_one, Real.norm_eq_abs, Pi.add_apply, abs_of_nonneg (by positivity)]
      by_cases hθ : θ ∈ S
      · simp [hT, hθ]
      · simp [hT, hθ])
    (hlog.congr hl.symm) hSm hS0 hSn (fun θ hθ ↦ by simp [hT, hθ]) hr hη

/-- **The entropy per sample behind a filter.** Let `y` be the output of the filter of
characteristic `F` applied to `x`, both with block densities of finite entropy. If `F` has almost no
zero, `log |F|` is integrable over the circle, and `H(p n) / n → H`, then `H(q n) / n → H + ∫ log
|F|`. -/
theorem tendsto_diffEntropy_of_hasSymbol (h : IsShiftAction σ μ) (hx : MemLp x 2 μ)
    (hν : IsSpectralMeasure σ x μ ν) {y : Ω → ℝ} {p q : (n : ℕ) → (Fin n → ℝ) → ℝ}
    (hp : IsOrbitDensity (σ 1) x p μ) (hq : IsOrbitDensity (σ 1) y q μ) {F : UnitAddCircle → ℂ}
    (hFm : Measurable F) (hFc : ∀ θ, F (-θ) = conj (F θ)) (hy : HasSymbol σ x μ ν y F)
    (hF0 : ∀ᵐ θ ∂circleMeasure, F θ ≠ 0) (hlog : Integrable (fun θ ↦ log ‖F θ‖) circleMeasure)
    {H : ℝ} (hH : Tendsto (fun n : ℕ ↦ diffEntropy (p n) / n) atTop (𝓝 H)) :
    Tendsto (fun n : ℕ ↦ diffEntropy (q n) / n) atTop (𝓝 (H + meanLog F)) := by
  classical
  have hFL : MemLp F 2 ν := (hy.eLpNorm_eq hν h hx).2.1
  obtain ⟨S, hSm, hS0, hSn, hSne, hSim⟩ := exists_exceptionalSet hFm hFc hF0
  -- the characteristic of the inverse filter
  set T₂ : UnitAddCircle → ℂ := fun θ ↦ if θ ∈ S then 1 else (F θ)⁻¹ with hT₂
  have hT₂m : Measurable T₂ := Measurable.ite hSm measurable_const hFm.inv
  have hae : ∀ᵐ θ ∂circleMeasure, θ ∉ S := measure_eq_zero_iff_ae_notMem.1 hS0
  have hl₂ : (fun θ ↦ log ‖T₂ θ‖) =ᵐ[circleMeasure] fun θ ↦ -log ‖F θ‖ := by
    filter_upwards [hae] with θ hθ
    simp [hT₂, hθ]
  have hm₂ : meanLog T₂ = -meanLog F := (integral_congr_ae hl₂).trans (integral_neg _)
  have hself := hasSymbol_self (ν := ν) h hx
  have hbound : MemLp (fun θ ↦ 1 + ‖F θ‖) 2 ν := (memLp_const (1 : ℝ)).add hFL.norm
  -- lower bound
  have hlow : ∀ N : ℕ, 0 < N → H + meanLog F ≤ diffEntropy (q N) / N := by
    intro N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h1 : ∃ᶠ n : ℕ in atTop, H - ε / 2 ≤ diffEntropy (p n) / n :=
      ((hH.eventually (lt_mem_nhds (sub_lt_self H (half_pos hε)))).mono fun n hn ↦ hn.le).frequently
    obtain ⟨y', hy'm, hy'L, hsing, hbound⟩ :=
      exists_hasGaussBound_output h hx hν hp hFm hFc hy hF0 hlog h1 (half_pos hε)
    have h2 := hbound.le_diffEntropy_add h hy'L hy'm (hy.eLpNorm_eq hν h hx).1 hsing hq hN
    have h3 : H - ε / 2 + (meanLog F - ε / 2) ≤ diffEntropy (q N) / N := by
      rw [le_div_iff₀ hN']; linarith
    linarith
  -- upper bound, by the inverse filter
  have hup : ∀ r > H + meanLog F, ∀ᶠ n : ℕ in atTop, diffEntropy (q n) / n < r := by
    intro r hr
    by_contra hcon
    have h1 : ∃ᶠ n : ℕ in atTop, r ≤ diffEntropy (q n) / n := by
      rw [not_eventually] at hcon
      exact hcon.mono fun n hn ↦ not_lt.1 hn
    have h2 : ∀ N : ℕ, 0 < N → r - meanLog F ≤ diffEntropy (p N) / N := by
      intro N hN
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      have h3 := le_diffEntropy_of_hasSymbol h hx hν hq hp hFm measurable_const hy hself hT₂m
        (fun θ ↦ by
          by_cases hθ : θ ∈ S
          · simp [hT₂, hθ]
          · simpa [hT₂, hθ] using hSne θ hθ)
        (fun θ ↦ by
          by_cases hθ : θ ∈ S
          · simp [hT₂, hθ, (hSn θ).2 hθ]
          · simp [hT₂, hθ, mt (hSn θ).1 hθ, hFc])
        (fun θ hθ ↦ by simp [hT₂, hSim θ hθ])
        (by
          refine hbound.mono (hT₂m.mul hFm).aestronglyMeasurable (ae_of_all _ fun θ ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          by_cases hθ : θ ∈ S
          · simp [hT₂, hθ]
          · simp [hT₂, hθ, hSne θ hθ])
        (hlog.neg.congr hl₂.symm) hSm hS0 hSn (fun θ hθ ↦ by simp [hT₂, hθ, hSne θ hθ]) h1 hN
      rw [hm₂] at h3
      rw [le_div_iff₀ hN']
      linarith
    have h4 : r - meanLog F ≤ H := ge_of_tendsto hH
      ((eventually_gt_atTop 0).mono fun N hN ↦ h2 N hN)
    linarith
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, hup⟩
  filter_upwards [eventually_gt_atTop 0] with N hN using ha.trans_le (hlow N hN)

/-- **The entropy behind a filter that stops a set of frequencies.** Let `y` be the output of the
filter of characteristic `F` applied to `x`, with block densities of finite entropy. If `F` vanishes
on a set of positive measure, or if `log |F|` is not integrable over the circle, then `H(q n) / n →
-∞`. -/
theorem tendsto_atBot_diffEntropy_of_hasSymbol (h : IsShiftAction σ μ) (hx : MemLp x 2 μ)
    (hν : IsSpectralMeasure σ x μ ν) {y : Ω → ℝ} {q : (n : ℕ) → (Fin n → ℝ) → ℝ}
    (hq : IsOrbitDensity (σ 1) y q μ) {F : UnitAddCircle → ℂ}
    (hFm : Measurable F) (hFc : ∀ θ, F (-θ) = conj (F θ)) (hy : HasSymbol σ x μ ν y F)
    (hF1 : Integrable (fun θ ↦ ‖F θ‖) circleMeasure)
    (hF : ¬ ((∀ᵐ θ ∂circleMeasure, F θ ≠ 0) ∧ Integrable (fun θ ↦ log ‖F θ‖) circleMeasure)) :
    Tendsto (fun n : ℕ ↦ diffEntropy (q n) / n) atTop atBot := by
  have hyL := (hy.eLpNorm_eq hν h hx).1
  have hFL : MemLp F 2 ν := (hy.eLpNorm_eq hν h hx).2.1
  have := isFiniteMeasure_withDensity_enorm_sq hFL
  -- the logarithms of the truncated moduli have integrals that tend to `-∞`
  set g : ℕ → UnitAddCircle → ℝ := fun k θ ↦ log (max ‖F θ‖ ((k : ℝ) + 1)⁻¹) with hg
  have hk0 : ∀ k : ℕ, 0 < ((k : ℝ) + 1)⁻¹ := fun k ↦ by positivity
  have hk1 : ∀ k : ℕ, ((k : ℝ) + 1)⁻¹ ≤ 1 := fun k ↦ inv_le_one_of_one_le₀ (by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith)
  have hmax0 : ∀ (k : ℕ) θ, 0 < max ‖F θ‖ ((k : ℝ) + 1)⁻¹ := fun k θ ↦ lt_max_of_lt_right (hk0 k)
  have hgm : ∀ k, Measurable (g k) := fun k ↦ measurable_log.comp (hFm.norm.max measurable_const)
  have hgle : ∀ k θ, g k θ ≤ ‖F θ‖ := fun k θ ↦ by
    have h1 := log_le_sub_one_of_pos (hmax0 k θ)
    have h2 : max ‖F θ‖ ((k : ℝ) + 1)⁻¹ ≤ ‖F θ‖ + 1 :=
      max_le (by linarith) (by linarith [hk1 k, norm_nonneg (F θ)])
    simp only [hg]
    linarith
  have hglow : ∀ (k : ℕ) θ, log ((k : ℝ) + 1)⁻¹ ≤ g k θ := fun k θ ↦
    log_le_log (hk0 k) (le_max_right _ _)
  have hgi : ∀ k, Integrable (g k) circleMeasure := fun k ↦ by
    refine (hF1.add (integrable_const |log ((k : ℝ) + 1)⁻¹|)).mono' (hgm k).aestronglyMeasurable
      (ae_of_all _ fun θ ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    have h1 := neg_abs_le (log ((k : ℝ) + 1)⁻¹)
    have h2 := abs_nonneg (log ((k : ℝ) + 1)⁻¹)
    simp only [Pi.add_apply]
    exact ⟨by linarith [hglow k θ, norm_nonneg (F θ)], by linarith [hgle k θ]⟩
  have hsmall : ∀ K : ℝ, ∃ k, ∫ θ, g k θ ∂circleMeasure < K := by
    intro K
    by_contra hcon
    push Not at hcon
    refine hF ?_
    set G : ℕ → UnitAddCircle → ℝ≥0∞ := fun k θ ↦ ENNReal.ofReal (‖F θ‖ - g k θ) with hG
    have hGm : ∀ k, Measurable (G k) := fun k ↦ (hFm.norm.sub (hgm k)).ennreal_ofReal
    have hGI : ∀ k, ∫⁻ θ, G k θ ∂circleMeasure ≤
        ENNReal.ofReal (∫ θ, ‖F θ‖ ∂circleMeasure - K) := fun k ↦ by
      change ∫⁻ θ, ENNReal.ofReal (((fun θ ↦ ‖F θ‖) - g k) θ) ∂circleMeasure ≤ _
      rw [← ofReal_integral_eq_lintegral_ofReal (hF1.sub (hgi k))
        (ae_of_all _ fun θ ↦ sub_nonneg.2 (hgle k θ))]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [Pi.sub_apply]
      rw [integral_sub hF1 (hgi k)]
      linarith [hcon k]
    have hfatou : ∫⁻ θ, liminf (fun k ↦ G k θ) atTop ∂circleMeasure < ⊤ := by
      refine lt_of_le_of_lt (lintegral_liminf_le hGm) (lt_of_le_of_lt ?_
        (ENNReal.ofReal_lt_top (r := ∫ θ, ‖F θ‖ ∂circleMeasure - K)))
      exact (liminf_le_liminf (Eventually.of_forall hGI)).trans_eq (liminf_const _)
    have hfin : ∀ᵐ θ ∂circleMeasure, liminf (fun k ↦ G k θ) atTop < ⊤ :=
      ae_lt_top (Measurable.liminf hGm) hfatou.ne
    have hinvk : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
        (tendsto_const_nhds (x := (1 : ℝ))))
    -- where `F ≠ 0` the limit is `|F| - log |F|`
    have hlimG : ∀ θ, F θ ≠ 0 → Tendsto (fun k ↦ G k θ) atTop
        (𝓝 (ENNReal.ofReal (‖F θ‖ - log ‖F θ‖))) := fun θ hθ ↦ by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hinvk.eventually (gt_mem_nhds (norm_pos_iff.2 hθ))] with k hk
      simp only [hG, hg]
      rw [max_eq_left hk.le]
    have hF0 : ∀ᵐ θ ∂circleMeasure, F θ ≠ 0 := by
      filter_upwards [hfin] with θ hθ h0
      have h1 : Tendsto (fun k ↦ G k θ) atTop (𝓝 ⊤) := by
        have h2 : ∀ k : ℕ, G k θ = ENNReal.ofReal (log ((k : ℝ) + 1)) := fun k ↦ by
          simp only [hG, hg, h0, norm_zero]
          rw [max_eq_right (hk0 k).le, log_inv]
          simp
        simp_rw [h2]
        exact ENNReal.tendsto_ofReal_atTop.comp (tendsto_log_atTop.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
      rw [h1.liminf_eq] at hθ
      exact lt_irrefl _ hθ
    refine ⟨hF0, ?_⟩
    have hd : Integrable (fun θ ↦ ‖F θ‖ - log ‖F θ‖) circleMeasure := by
      refine ⟨(hFm.norm.sub (measurable_log.comp hFm.norm)).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun θ ↦ ?_)).2 ?_⟩
      · have := log_le_self (norm_nonneg (F θ))
        exact sub_nonneg.2 this
      · refine lt_of_le_of_lt (lintegral_mono_ae ?_) hfatou
        filter_upwards [hF0] with θ hθ
        exact (hlimG θ hθ).liminf_eq.ge
    refine (hF1.sub hd).congr (ae_of_all _ fun θ ↦ ?_)
    simp
  -- the filter of characteristic `1 / max (|F|, δ)` applied to `y`
  set V := ((eLpNorm (fun _ : UnitAddCircle ↦ (1 : ℂ)) 2 ν).toReal + 1) ^ 2 with hV
  refine tendsto_atBot.2 fun K ↦ ?_
  obtain ⟨k, hk⟩ := hsmall (K - (1 / 2 * log (2 * π) + V / 2 + 2))
  set T : UnitAddCircle → ℂ := fun θ ↦ (((max ‖F θ‖ ((k : ℝ) + 1)⁻¹)⁻¹ : ℝ) : ℂ) with hT
  have hTm : Measurable T := Complex.measurable_ofReal.comp (hFm.norm.max measurable_const).inv
  have hTn : ∀ θ, ‖T θ‖ = (max ‖F θ‖ ((k : ℝ) + 1)⁻¹)⁻¹ := fun θ ↦ by
    simp only [hT]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hmax0 k θ))]
  have hTlog : ∀ θ, log ‖T θ‖ = -g k θ := fun θ ↦ by rw [hTn, log_inv]
  have hTF : ∀ θ, ‖T θ * F θ‖ ≤ 1 := fun θ ↦ by
    rw [norm_mul, hTn, inv_mul_le_iff₀ (hmax0 k θ), mul_one]
    exact le_max_left _ _
  have hT2 : MemLp T 2 (ν.withDensity fun θ ↦ ‖F θ‖ₑ ^ 2) := by
    rw [MemLp, eLpNorm_withDensity_enorm_sq hTm hFm]
    exact MemLp.of_bound (hTm.mul hFm).aestronglyMeasurable 1 (ae_of_all _ hTF)
  obtain ⟨c, hc0, hc1, hc2⟩ := exists_trigPoly_close hTm
    (fun θ ↦ norm_pos_iff.1 (by rw [hTn]; exact inv_pos.2 (hmax0 k θ)))
    (fun θ ↦ by simp only [hT]; rw [hFc, Complex.norm_conj, Complex.conj_ofReal])
    (fun θ _ ↦ by rw [hTn]) hT2 ((hgi k).neg.congr (ae_of_all _ fun θ ↦ (hTlog θ).symm)) one_pos
  obtain ⟨A, l, hA0, hA1, hA2⟩ := exists_finiteFilter_eq h y hc0
  -- the power of its output
  have hpow : ∫ ω, finiteFilter (σ 1) y A ω ^ 2 ∂μ ≤ V := by
    have hfL : MemLp (finiteFilter (σ 1) y A) 2 μ := memLp_finiteFilter (h.preserving 1) hyL A
    have h1 : ∫ ω, finiteFilter (σ 1) y A ω ^ 2 ∂μ = ∫ ω, shiftSum σ y c ω ^ 2 ∂μ := by
      rw [← integral_comp_of_preserving (h.preserving l)
        (f := fun ω ↦ finiteFilter (σ 1) y A ω ^ 2) hfL.integrable_sq.aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by simp only [hA2])
    have hsL := memLp_shiftSum h hyL c
    have h2 : eLpNorm (shiftSum σ y c) 2 μ ≤
        ENNReal.ofReal ((eLpNorm (fun _ : UnitAddCircle ↦ (1 : ℂ)) 2 ν).toReal + 1) := by
      have hcm : Measurable (trigPoly c) := (continuous_trigPoly c).measurable
      rw [((hy.shiftSum h hx c).eLpNorm_eq hν h hx).2.2, ← eLpNorm_withDensity_enorm_sq hcm hFm]
      have e : trigPoly c = T + (trigPoly c - T) := by simp
      rw [e]
      refine (eLpNorm_add_le one_le_two).trans ?_
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one,
        ENNReal.ofReal_toReal (memLp_const (1 : ℂ)).eLpNorm_ne_top]
      refine add_le_add ?_ hc1
      rw [eLpNorm_withDensity_enorm_sq hTm hFm]
      exact eLpNorm_mono (hTm.mul hFm).aestronglyMeasurable fun θ ↦ by simpa using hTF θ
    rw [h1]
    rw [hsL.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    simp only [ENNReal.toReal_ofNat, rpow_ofNat, Real.norm_eq_abs, sq_abs] at h2
    rwa [← one_div, ← sqrt_eq_rpow, sqrt_le_left (by positivity)] at h2
  have hmean : meanLog T = -∫ θ, g k θ ∂circleMeasure := by
    rw [meanLog, ← integral_neg]
    exact integral_congr_ae (ae_of_all _ hTlog)
  filter_upwards [eventually_diffEntropy_div_le_of_power hq hyL hA0 hpow one_pos] with n hn
  have h3 := (abs_le.1 hc2).1
  rw [hA1] at hn
  rw [hmean] at h3
  linarith

end InformationTheory
