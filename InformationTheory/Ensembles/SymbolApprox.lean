module

public import InformationTheory.Ensembles.FiniteFilter
public import InformationTheory.Ensembles.SpectralMeasure

/-! # Approximation of a characteristic by finite filters without zeros

Let `T` be a function on the circle `ℝ / ℤ`, without zeros, with `T(-θ) = conj (T θ)`, positive at the
points `θ = -θ`, square integrable for a finite measure `ν`, and with `log |T|` integrable for the
Lebesgue measure. For every `ε > 0` there is a trigonometric polynomial with real coefficients and
without zeros that is within `ε` of `T` in `L²(ν)`, and whose mean logarithmic modulus is within `ε`
of that of `T` (`exists_trigPoly_close`). The measure `ν` may be singular.

First `|T|` is cut between two positive constants, so that `T = e^{u + iφ}` with `u` and `φ` bounded, `u`
even and `φ` odd. Then `u` and `φ` are approximated in `L¹(ν + ν' + λ)`, `ν'` the image of `ν` by
`θ ↦ -θ`, by continuous functions, even and odd, and the exponential is approximated uniformly by
trigonometric polynomials (Stone–Weierstrass).

A trigonometric polynomial with real coefficients is, up to a shift, a polynomial in the shift
(`exists_finiteFilter_eq`).

## Main statements

* `InformationTheory.exists_trigPoly_close`
* `InformationTheory.exists_finiteFilter_eq`
-/

@[expose] public section

open MeasureTheory Real Filter Topology AddCircle
open scoped ComplexConjugate ENNReal

namespace InformationTheory

/-- The Lebesgue measure of the circle `ℝ / ℤ`. -/
noncomputable abbrev circleMeasure : Measure UnitAddCircle := haarAddCircle

/-- The mean logarithmic modulus `∫ log |G| dθ` over the circle. -/
noncomputable def meanLog (G : UnitAddCircle → ℂ) : ℝ :=
  ∫ θ, log ‖G θ‖ ∂circleMeasure

section Approx

/-- A bounded measurable function is approximated in `L¹` by continuous functions with the same
bound. -/
private theorem exists_continuous_close {ρ : Measure UnitAddCircle} [IsFiniteMeasure ρ]
    {f : UnitAddCircle → ℝ} (hf : Measurable f) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ θ, |f θ| ≤ C) {δ : ℝ}
    (hδ : 0 < δ) : ∃ g : UnitAddCircle → ℝ, Continuous g ∧ (∀ θ, |g θ| ≤ C) ∧
      ∫ θ, |f θ - g θ| ∂ρ ≤ δ := by
  have hfL : MemLp f 1 ρ := MemLp.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
  obtain ⟨g₀, hg₀, -⟩ := hfL.exists_boundedContinuous_eLpNorm_sub_le ENNReal.one_ne_top
    (ε := ENNReal.ofReal δ) (by simpa using hδ)
  have hgf : ∀ θ, |f θ - max (-C) (min C (g₀ θ))| ≤ |f θ - g₀ θ| := fun θ ↦ by
    have h1 := abs_le.1 (hC θ)
    rcases le_total C (g₀ θ) with h2 | h2
    · rw [min_eq_left h2, max_eq_right (by linarith), abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_right h2]
      rcases le_total (-C) (g₀ θ) with h3 | h3
      · rw [max_eq_right h3]
      · rw [max_eq_left h3, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
  have hd : Integrable (f - (g₀ : UnitAddCircle → ℝ)) ρ :=
    (memLp_one_iff_integrable.1 hfL).sub (g₀.integrable _)
  have hle : ∫ θ, |f θ - g₀ θ| ∂ρ ≤ δ := by
    rw [eLpNorm_one_eq_lintegral_eNorm hd.aestronglyMeasurable] at hg₀
    have h1 := ofReal_integral_norm_eq_lintegral_eNorm hd
    rw [← h1, ENNReal.ofReal_le_ofReal_iff hδ.le] at hg₀
    exact hg₀
  refine ⟨fun θ ↦ max (-C) (min C (g₀ θ)), by fun_prop,
    fun θ ↦ abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, ?_⟩
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun θ ↦ abs_nonneg _) hd.abs
    (ae_of_all _ hgf)) hle

/-- The real parts of the coefficients of a trigonometric polynomial `g` are the coefficients of
`θ ↦ (g θ + conj (g (-θ))) / 2`. -/
private theorem trigPoly_re (a : ℤ →₀ ℂ) (θ : UnitAddCircle) :
    trigPoly (a.mapRange Complex.re Complex.zero_re) θ =
      ((a.sum fun j b ↦ b * fourier j θ) + conj (a.sum fun j b ↦ b * fourier j (-θ))) / 2 := by
  have e3 : ∀ j : ℤ, conj (fourier j (-θ) : ℂ) = fourier j θ := fun j ↦ by
    rw [← fourier_neg]; simp [fourier_apply]
  rw [trigPoly, Finsupp.sum_mapRange_index fun j ↦ by simp]
  unfold Finsupp.sum
  rw [map_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, e3, ← add_mul, Complex.add_conj]
  push_cast
  ring

/-- Uniform approximation by trigonometric polynomials (Stone–Weierstrass). -/
private theorem exists_complex_trigPoly_uniform (E : C(UnitAddCircle, ℂ)) {η : ℝ} (hη : 0 < η) :
    ∃ a : ℤ →₀ ℂ, ∀ θ, ‖(a.sum fun j b ↦ b * fourier j θ) - E θ‖ ≤ η := by
  have h1 : E ∈ (Submodule.span ℂ (Set.range (@fourier (1 : ℝ)))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]; trivial
  obtain ⟨g, hg, hgE⟩ := Metric.mem_closure_iff.1 h1 η hη
  obtain ⟨a, ha⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hg
  refine ⟨a, fun θ ↦ ?_⟩
  have h2 : (a.sum fun j b ↦ b * fourier j θ) = g θ := by
    rw [← ha, Finsupp.sum, Finsupp.sum, ContinuousMap.sum_apply]
    rfl
  rw [h2]
  rw [dist_comm, dist_eq_norm] at hgE
  exact ((g - E).norm_coe_le_norm θ).trans hgE.le

/-- Uniform approximation of a continuous function `E` with `E(-θ) = conj (E θ)` by trigonometric
polynomials with real coefficients. -/
private theorem exists_trigPoly_uniform {E : UnitAddCircle → ℂ} (hE : Continuous E)
    (hEc : ∀ θ, E (-θ) = conj (E θ)) {η : ℝ} (hη : 0 < η) :
    ∃ c : ℤ →₀ ℝ, ∀ θ, ‖trigPoly c θ - E θ‖ ≤ η := by
  obtain ⟨a, ha⟩ := exists_complex_trigPoly_uniform ⟨E, hE⟩ hη
  simp only [ContinuousMap.coe_mk] at ha
  refine ⟨a.mapRange Complex.re Complex.zero_re, fun θ ↦ ?_⟩
  rw [trigPoly_re]
  set g : UnitAddCircle → ℂ := fun θ ↦ a.sum fun j b ↦ b * fourier j θ with hg
  change ‖(g θ + conj (g (-θ))) / 2 - E θ‖ ≤ η
  have h3 : (g θ + conj (g (-θ))) / 2 - E θ = ((g θ - E θ) + conj (g (-θ) - E (-θ))) / 2 := by
    rw [map_sub, hEc, Complex.conj_conj]
    ring
  rw [h3, norm_div, Complex.norm_ofNat]
  have h4 := norm_add_le (g θ - E θ) (conj (g (-θ) - E (-θ)))
  rw [Complex.norm_conj] at h4
  have h5 : ‖g θ - E θ‖ ≤ η := ha θ
  have h6 : ‖g (-θ) - E (-θ)‖ ≤ η := ha (-θ)
  linarith

/-- `‖e^{u + iφ} - e^{u' + iφ'}‖ ≤ e^M (|u - u'| + |φ - φ'|)` for `u, u' ≤ M`. -/
private theorem norm_exp_sub_exp_le {u u' φ φ' M : ℝ} (hu : u ≤ M) (hu' : u' ≤ M) :
    ‖Complex.exp (u + φ * Complex.I) - Complex.exp (u' + φ' * Complex.I)‖ ≤
      exp M * (|u - u'| + |φ - φ'|) := by
  have h1 : ∀ t : ℝ, ‖Complex.exp (t * Complex.I) - 1‖ ≤ |t| := fun t ↦ by
    have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t)
    rw [mul_comm] at this
    simpa using this
  have h2 : ∀ a b : ℝ, a ≤ M → b ≤ M → |exp a - exp b| ≤ exp M * |a - b| := by
    have key : ∀ {a b : ℝ}, a ≤ M → b ≤ a → exp a - exp b ≤ exp M * (a - b) := by
      intro a b ha hab
      have h1 := add_one_le_exp (b - a)
      have h2 : exp b = exp a * exp (b - a) := by rw [← exp_add]; congr 1; ring
      rw [h2]
      have h3 : exp a ≤ exp M := exp_le_exp.2 ha
      have h4 := exp_pos a
      nlinarith [mul_le_mul_of_nonneg_right h3 (sub_nonneg.2 hab)]
    intro a b ha hb
    rcases le_total b a with h | h
    · rw [abs_of_nonneg (sub_nonneg.2 (exp_le_exp.2 h)), abs_of_nonneg (sub_nonneg.2 h)]
      exact key ha h
    · rw [abs_sub_comm, abs_sub_comm a, abs_of_nonneg (sub_nonneg.2 (exp_le_exp.2 h)),
        abs_of_nonneg (sub_nonneg.2 h)]
      exact key hb h
  have h3 : Complex.exp (u + φ * Complex.I) - Complex.exp (u' + φ' * Complex.I) =
      ((exp u - exp u' : ℝ) : ℂ) * Complex.exp (φ * Complex.I) +
        (exp u' : ℂ) * (Complex.exp (φ' * Complex.I) *
          (Complex.exp ((φ - φ' : ℝ) * Complex.I) - 1)) := by
    rw [mul_sub, ← Complex.exp_add, Complex.exp_add, Complex.exp_add]
    push_cast
    rw [show (φ' : ℂ) * Complex.I + (φ - φ') * Complex.I = φ * Complex.I by ring]
    ring
  rw [h3]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (exp_pos u'), mul_one, one_mul, mul_add]
  refine add_le_add (h2 u u' hu hu') ?_
  exact mul_le_mul (exp_le_exp.2 hu') (h1 _) (norm_nonneg _) (exp_pos _).le

/-- The approximation for a function `e^{u + iφ}` with `u` and `φ` bounded, `u` even and `φ` odd. -/
private theorem exists_trigPoly_close_of_bounded {ν : Measure UnitAddCircle} [IsFiniteMeasure ν]
    {u φ : UnitAddCircle → ℝ} (hu : Measurable u) (hφ : Measurable φ) {C : ℝ} (hC0 : 0 < C)
    (huC : ∀ θ, |u θ| ≤ C) (hφC : ∀ θ, |φ θ| ≤ C) (hue : ∀ θ, u (-θ) = u θ)
    (hφo : ∀ θ, φ (-θ) = -φ θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℤ →₀ ℝ, (∀ θ, trigPoly c θ ≠ 0) ∧
      eLpNorm (fun θ ↦ trigPoly c θ - Complex.exp (u θ + φ θ * Complex.I)) 2 ν ≤ ENNReal.ofReal ε ∧
      |meanLog (trigPoly c) - ∫ θ, u θ ∂circleMeasure| ≤ ε := by
  have hneg : Measurable fun θ : UnitAddCircle ↦ -θ := measurable_neg
  set ρ : Measure UnitAddCircle := ν + ν.map (fun θ ↦ -θ) + (circleMeasure + circleMeasure.map fun θ ↦ -θ)
    with hρ
  have hρf : IsFiniteMeasure ρ := by rw [hρ]; infer_instance
  -- the parameters
  set V := (ν Set.univ).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  obtain ⟨δ, hδ0, hδ1, hδ2⟩ : ∃ δ > 0, 2 * exp C * exp C * (2 * δ) ≤ (ε / 2) ^ 2 ∧ δ ≤ ε / 2 := by
    refine ⟨min ((ε / 2) ^ 2 / (4 * exp C * exp C)) (ε / 2), by positivity, ?_, min_le_right _ _⟩
    have := min_le_left ((ε / 2) ^ 2 / (4 * exp C * exp C)) (ε / 2)
    calc _ ≤ 2 * exp C * exp C * (2 * ((ε / 2) ^ 2 / (4 * exp C * exp C))) := by gcongr
      _ = _ := by field_simp; ring
  obtain ⟨u₁, hu₁c, hu₁C, hu₁⟩ := exists_continuous_close (ρ := ρ) hu hC0.le huC hδ0
  obtain ⟨φ₁, hφ₁c, hφ₁C, hφ₁⟩ := exists_continuous_close (ρ := ρ) hφ hC0.le hφC hδ0
  -- symmetrization
  set u₂ : UnitAddCircle → ℝ := fun θ ↦ (u₁ θ + u₁ (-θ)) / 2 with hu₂
  set φ₂ : UnitAddCircle → ℝ := fun θ ↦ (φ₁ θ - φ₁ (-θ)) / 2 with hφ₂
  have hu₂c : Continuous u₂ := by fun_prop
  have hφ₂c : Continuous φ₂ := by fun_prop
  have hu₂C : ∀ θ, |u₂ θ| ≤ C := fun θ ↦ by
    have h1 := abs_le.1 (hu₁C θ); have h2 := abs_le.1 (hu₁C (-θ))
    exact abs_le.2 ⟨by simp only [hu₂]; linarith, by simp only [hu₂]; linarith⟩
  have hbd : ∀ {f g : UnitAddCircle → ℝ}, Measurable f → Measurable g → (∀ θ, |f θ| ≤ C) →
      (∀ θ, |g θ| ≤ C) → ∀ (ρ' : Measure UnitAddCircle) [IsFiniteMeasure ρ'],
      Integrable (fun θ ↦ |f θ - g θ|) ρ' := fun hf hg hfC hgC ρ' _ ↦
    ((Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hfC)).sub
      (Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ hgC))).abs
  -- the errors of the symmetrized functions, for `ν` and for the Lebesgue measure
  have hsym : ∀ {f f₁ f₂ : UnitAddCircle → ℝ}, Measurable f → Measurable f₁ → Measurable f₂ →
      (∀ θ, |f θ| ≤ C) → (∀ θ, |f₁ θ| ≤ C) → (∀ θ, |f₂ θ| ≤ C) →
      (∀ θ, |f θ - f₂ θ| ≤ (|f θ - f₁ θ| + |f (-θ) - f₁ (-θ)|) / 2) →
      ∫ θ, |f θ - f₁ θ| ∂ρ ≤ δ →
      ∫ θ, |f θ - f₂ θ| ∂ν ≤ δ ∧ ∫ θ, |f θ - f₂ θ| ∂circleMeasure ≤ δ := by
    intro f f₁ f₂ hf hf₁ hf₂ hfC hf₁C hf₂C hle hint
    have key : ∀ (ρ' : Measure UnitAddCircle) [IsFiniteMeasure ρ'], ρ' ≤ ρ →
        ρ'.map (fun θ ↦ -θ) ≤ ρ → ∫ θ, |f θ - f₂ θ| ∂ρ' ≤ δ := by
      intro ρ' _ h1 h2
      have hfn : Integrable (fun θ ↦ |f (-θ) - f₁ (-θ)|) ρ' :=
        hbd (hf.comp hneg) (hf₁.comp hneg) (fun θ ↦ hfC _) (fun θ ↦ hf₁C _) ρ'
      have h3 : ∫ θ, |f (-θ) - f₁ (-θ)| ∂ρ' = ∫ θ, |f θ - f₁ θ| ∂(ρ'.map fun θ ↦ -θ) :=
        (integral_map hneg.aemeasurable
          (hbd hf hf₁ hfC hf₁C (ρ'.map fun θ ↦ -θ)).aestronglyMeasurable).symm
      have h4 : ∫ θ, |f θ - f₁ θ| ∂ρ' ≤ δ := (integral_mono_measure h1
        (ae_of_all _ fun θ ↦ abs_nonneg _) (hbd hf hf₁ hfC hf₁C ρ)).trans hint
      have h5 : ∫ θ, |f θ - f₁ θ| ∂(ρ'.map fun θ ↦ -θ) ≤ δ := (integral_mono_measure h2
        (ae_of_all _ fun θ ↦ abs_nonneg _) (hbd hf hf₁ hfC hf₁C ρ)).trans hint
      have h6 := integral_mono (hbd hf hf₂ hfC hf₂C ρ')
        (((hbd hf hf₁ hfC hf₁C ρ').add hfn).div_const 2) hle
      rw [integral_div] at h6
      simp only [Pi.add_apply] at h6
      rw [integral_add (hbd hf hf₁ hfC hf₁C ρ') hfn, h3] at h6
      linarith
    refine ⟨key ν ?_ ?_, key circleMeasure ?_ ?_⟩
    · exact Measure.le_add_right (Measure.le_add_right le_rfl)
    · exact Measure.le_add_right (Measure.le_add_left le_rfl)
    · exact Measure.le_add_left (Measure.le_add_right le_rfl)
    · exact Measure.le_add_left (Measure.le_add_left le_rfl)
  have hφ₂C : ∀ θ, |φ₂ θ| ≤ C := fun θ ↦ by
    have h1 := abs_le.1 (hφ₁C θ); have h2 := abs_le.1 (hφ₁C (-θ))
    exact abs_le.2 ⟨by simp only [hφ₂]; linarith, by simp only [hφ₂]; linarith⟩
  obtain ⟨hu3, hu4⟩ := hsym hu hu₁c.measurable hu₂c.measurable huC hu₁C hu₂C (fun θ ↦ by
    have : u θ - u₂ θ = ((u θ - u₁ θ) + (u (-θ) - u₁ (-θ))) / 2 := by
      simp only [hu₂]; rw [hue]; ring
    rw [this, abs_div, abs_two]
    gcongr
    exact abs_add_le _ _) hu₁
  obtain ⟨hφ3, -⟩ := hsym hφ hφ₁c.measurable hφ₂c.measurable hφC hφ₁C hφ₂C (fun θ ↦ by
    have : φ θ - φ₂ θ = ((φ θ - φ₁ θ) - (φ (-θ) - φ₁ (-θ))) / 2 := by
      simp only [hφ₂]; rw [hφo]; ring
    rw [this, abs_div, abs_two]
    gcongr
    exact abs_sub _ _) hφ₁
  -- the continuous approximation and the trigonometric polynomial
  set E : UnitAddCircle → ℂ := fun θ ↦ Complex.exp (u₂ θ + φ₂ θ * Complex.I) with hE
  have hEc : Continuous E := by fun_prop
  have hEn : ∀ θ, ‖E θ‖ = exp (u₂ θ) := fun θ ↦ by
    simp only [hE]
    rw [Complex.norm_exp]
    simp
  have hEconj : ∀ θ, E (-θ) = conj (E θ) := fun θ ↦ by
    simp only [hE]
    rw [← Complex.exp_conj, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_I]
    congr 1
    simp only [hu₂, hφ₂, neg_neg]
    push_cast
    ring
  set η := min (exp (-C) / 2) (min (ε / (2 * (V + 1))) (exp (-C) * ε / 4)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨c, hc⟩ := exists_trigPoly_uniform hEc hEconj hη0
  have hElow : ∀ θ, exp (-C) ≤ ‖E θ‖ := fun θ ↦ by
    rw [hEn]; exact exp_le_exp.2 (neg_le_of_abs_le (hu₂C θ))
  have hclow : ∀ θ, exp (-C) / 2 ≤ ‖trigPoly c θ‖ := fun θ ↦ by
    have h1 := norm_sub_norm_le (E θ) (trigPoly c θ)
    rw [norm_sub_rev] at h1
    have h2 := (hc θ).trans (min_le_left _ _)
    linarith [hElow θ]
  have hcne : ∀ θ, trigPoly c θ ≠ 0 := fun θ h0 ↦ by
    have := hclow θ
    rw [h0, norm_zero] at this
    linarith [exp_pos (-C)]
  refine ⟨c, hcne, ?_, ?_⟩
  · -- the norm in `L²(ν)`
    have e : (fun θ ↦ trigPoly c θ - Complex.exp (u θ + φ θ * Complex.I)) =
        (fun θ ↦ trigPoly c θ - E θ) + fun θ ↦ E θ - Complex.exp (u θ + φ θ * Complex.I) := by
      ext θ; simp
    rw [e]
    have hm2 : Measurable fun θ ↦ E θ - Complex.exp (u θ + φ θ * Complex.I) := by
      refine hEc.measurable.sub (Complex.measurable_exp.comp ?_)
      exact (Complex.measurable_ofReal.comp hu).add
        ((Complex.measurable_ofReal.comp hφ).mul measurable_const)
    refine (eLpNorm_add_le one_le_two).trans ?_
    have h1 : eLpNorm (fun θ ↦ trigPoly c θ - E θ) 2 ν ≤ ENNReal.ofReal (ε / 2) := by
      refine (eLpNorm_le_of_ae_bound (C := η) ((continuous_trigPoly c).sub hEc).aestronglyMeasurable
        (ae_of_all _ hc)).trans ?_
      have h2 : ν Set.univ = ENNReal.ofReal V := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      rw [h2, ENNReal.toReal_ofNat, ENNReal.ofReal_rpow_of_nonneg hV0 (by norm_num),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 : V ^ (2 : ℝ)⁻¹ ≤ V + 1 := by
        rw [← one_div, ← sqrt_eq_rpow]
        rw [sqrt_le_left (by linarith)]
        nlinarith
      have h4 : η ≤ ε / (2 * (V + 1)) := (min_le_right _ _).trans (min_le_left _ _)
      calc _ ≤ (V + 1) * (ε / (2 * (V + 1))) := by gcongr
        _ = ε / 2 := by field_simp
    have h2 : eLpNorm (fun θ ↦ E θ - Complex.exp (u θ + φ θ * Complex.I)) 2 ν ≤
        ENNReal.ofReal (ε / 2) := by
      have hb : ∀ θ, ‖E θ - Complex.exp (u θ + φ θ * Complex.I)‖ ≤ 2 * exp C := fun θ ↦ by
        refine (norm_sub_le _ _).trans ?_
        have h3 : ‖Complex.exp (u θ + φ θ * Complex.I)‖ = exp (u θ) := by
          rw [Complex.norm_exp]; simp
        rw [hEn, h3]
        have := exp_le_exp.2 ((le_abs_self _).trans (hu₂C θ))
        have := exp_le_exp.2 ((le_abs_self _).trans (huC θ))
        linarith
      have hL : MemLp (fun θ ↦ E θ - Complex.exp (u θ + φ θ * Complex.I)) 2 ν :=
        MemLp.of_bound hm2.aestronglyMeasurable _ (ae_of_all _ hb)
      rw [hL.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [ENNReal.toReal_ofNat, rpow_ofNat]
      have h3 : ∫ θ, ‖E θ - Complex.exp (u θ + φ θ * Complex.I)‖ ^ 2 ∂ν ≤ (ε / 2) ^ 2 := by
        have i1 := hbd hu hu₂c.measurable huC hu₂C ν
        have i2 := hbd hφ hφ₂c.measurable hφC hφ₂C ν
        have h4 : ∀ θ, ‖E θ - Complex.exp (u θ + φ θ * Complex.I)‖ ^ 2 ≤
            2 * exp C * exp C * (|u θ - u₂ θ| + |φ θ - φ₂ θ|) := fun θ ↦ by
          have h5 := norm_exp_sub_exp_le (φ := φ₂ θ) (φ' := φ θ) ((le_abs_self _).trans (hu₂C θ))
            ((le_abs_self _).trans (huC θ))
          rw [abs_sub_comm (u₂ θ), abs_sub_comm (φ₂ θ)] at h5
          calc _ = ‖E θ - Complex.exp (u θ + φ θ * Complex.I)‖ *
                ‖E θ - Complex.exp (u θ + φ θ * Complex.I)‖ := sq _
            _ ≤ 2 * exp C * (exp C * (|u θ - u₂ θ| + |φ θ - φ₂ θ|)) :=
              mul_le_mul (hb θ) h5 (norm_nonneg _) (by positivity)
            _ = _ := by ring
        refine (integral_mono ((memLp_two_iff_integrable_sq_norm
          hL.aestronglyMeasurable).1 hL) ((i1.add i2).const_mul _) h4).trans ?_
        rw [integral_const_mul]
        simp only [Pi.add_apply]
        rw [integral_add i1 i2]
        refine le_trans ?_ hδ1
        gcongr
        linarith
      calc _ ≤ ((ε / 2) ^ 2) ^ (2 : ℝ)⁻¹ := by
            refine rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) h3 (by norm_num)
        _ = ε / 2 := by
            rw [← one_div, ← sqrt_eq_rpow, sqrt_sq (by positivity)]
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  · -- the mean logarithmic modulus
    have hlogc : Continuous fun θ ↦ log ‖trigPoly c θ‖ :=
      (continuous_trigPoly c).norm.log fun θ ↦ norm_ne_zero_iff.2 (hcne θ)
    have i1 : Integrable (fun θ ↦ log ‖trigPoly c θ‖) circleMeasure :=
      hlogc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have i2 : Integrable u circleMeasure :=
      Integrable.of_bound hu.aestronglyMeasurable C (ae_of_all _ huC)
    have h1 : ∀ θ, |log ‖trigPoly c θ‖ - u θ| ≤ ε / 2 + |u θ - u₂ θ| := by
      intro θ
      have h2 : |log ‖trigPoly c θ‖ - u₂ θ| ≤ ε / 2 := by
        have hcp := norm_pos_iff.2 (hcne θ)
        have hEp : 0 < ‖E θ‖ := by rw [hEn]; exact exp_pos _
        have h3 : u₂ θ = log ‖E θ‖ := by rw [hEn, log_exp]
        have h4 : |‖trigPoly c θ‖ - ‖E θ‖| ≤ exp (-C) * ε / 4 := (abs_norm_sub_norm_le _ _).trans
          ((hc θ).trans ((min_le_right _ _).trans (min_le_right _ _)))
        rw [h3, ← log_div hcp.ne' hEp.ne', abs_le]
        obtain ⟨h5, h6⟩ := abs_le.1 h4
        constructor
        · have h7 := one_sub_inv_le_log_of_pos (div_pos hcp hEp)
          rw [inv_div] at h7
          have h8 : ‖E θ‖ / ‖trigPoly c θ‖ ≤ 1 + ε / 2 := by
            rw [div_le_iff₀ hcp]
            have := hclow θ
            nlinarith
          linarith
        · have h7 := log_le_sub_one_of_pos (div_pos hcp hEp)
          have h8 : ‖trigPoly c θ‖ / ‖E θ‖ ≤ 1 + ε / 2 := by
            rw [div_le_iff₀ hEp]
            have := hElow θ
            have := exp_pos (-C)
            nlinarith
          linarith
      have h3 : log ‖trigPoly c θ‖ - u θ = (log ‖trigPoly c θ‖ - u₂ θ) - (u θ - u₂ θ) := by ring
      rw [h3]
      exact (abs_sub _ _).trans (add_le_add_left h2 _)
    rw [meanLog, ← integral_sub i1 i2]
    refine (abs_integral_le_integral_abs).trans ?_
    have i3 := hbd hu hu₂c.measurable huC hu₂C circleMeasure
    refine (integral_mono (i1.sub i2).abs ((integrable_const (ε / 2)).add i3) h1).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) i3]
    simp only [integral_const, probReal_univ, one_smul]
    linarith

/-- **Approximation by trigonometric polynomials without zeros.** Let `T` have no zero on the circle,
with `T(-θ) = conj (T θ)`, `T > 0` where `θ = -θ`, `T` square integrable for the finite measure `ν`,
and `log |T|` integrable for the Lebesgue measure. For `ε > 0` there is a trigonometric polynomial
with real coefficients and without zeros within `ε` of `T` in `L²(ν)`, whose mean logarithmic modulus
is within `ε` of that of `T`. -/
theorem exists_trigPoly_close {ν : Measure UnitAddCircle} [IsFiniteMeasure ν]
    {T : UnitAddCircle → ℂ} (hTm : Measurable T) (hT0 : ∀ θ, T θ ≠ 0)
    (hTc : ∀ θ, T (-θ) = conj (T θ))
    (hTr : ∀ θ, (fourier 1 θ : ℂ).im = 0 → T θ = ‖T θ‖) (hT2 : MemLp T 2 ν)
    (hlog : Integrable (fun θ ↦ log ‖T θ‖) circleMeasure) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℤ →₀ ℝ, (∀ θ, trigPoly c θ ≠ 0) ∧ eLpNorm (trigPoly c - T) 2 ν ≤ ENNReal.ofReal ε ∧
      |meanLog (trigPoly c) - meanLog T| ≤ ε := by
  -- the argument of `T`, an odd function
  obtain ⟨ι, hι⟩ : ∃ ι : UnitAddCircle → ℝ, ι = fun θ ↦ (fourier 1 θ : ℂ).im := ⟨_, rfl⟩
  have him : Measurable ι := by
    rw [hι]; exact (Complex.continuous_im.comp (fourier 1).continuous).measurable
  have hTr' : ∀ θ, ι θ = 0 → T θ = ‖T θ‖ := fun θ hθ ↦ hTr θ (by rw [hι] at hθ; exact hθ)
  have himn : ∀ θ : UnitAddCircle, ι (-θ) = -ι θ := fun θ ↦ by
    simp only [hι]
    have : (fourier 1 (-θ) : ℂ) = conj (fourier 1 θ : ℂ) := by
      rw [← fourier_neg]; simp [fourier_apply]
    rw [this, Complex.conj_im]
  set φ : UnitAddCircle → ℝ := fun θ ↦ if 0 < ι θ then Complex.arg (T θ) else
    if ι θ < 0 then -Complex.arg (T (-θ)) else 0 with hφ
  have hφm : Measurable φ := Measurable.ite (measurableSet_lt measurable_const him)
    (Complex.measurable_arg.comp hTm) (Measurable.ite (measurableSet_lt him measurable_const)
      (Complex.measurable_arg.comp (hTm.comp measurable_neg)).neg measurable_const)
  have hφo : ∀ θ, φ (-θ) = -φ θ := fun θ ↦ by
    simp only [hφ, himn, neg_neg, Left.neg_pos_iff, Left.neg_neg_iff]
    rcases lt_trichotomy (ι θ) 0 with h | h | h
    · simp [h, h.not_gt]
    · simp [h]
    · simp [h, h.not_gt]
  have hφC : ∀ θ, |φ θ| ≤ π := fun θ ↦ by
    simp only [hφ]
    split_ifs
    · exact Complex.abs_arg_le_pi _
    · rw [abs_neg]; exact Complex.abs_arg_le_pi _
    · simpa using pi_pos.le
  have hTφ : ∀ θ, T θ = ‖T θ‖ * Complex.exp (φ θ * Complex.I) := fun θ ↦ by
    rcases lt_trichotomy (ι θ) 0 with h | h | h
    · have h1 : φ θ = -Complex.arg (T (-θ)) := by simp [hφ, h, h.not_gt]
      have h2 := Complex.norm_mul_exp_arg_mul_I (T (-θ))
      have h3 := congrArg conj h2
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I, ← hTc, neg_neg, hTc, Complex.norm_conj] at h3
      rw [h1]
      push_cast
      rw [← hTc] at h3
      rw [neg_mul, ← mul_neg]
      exact h3.symm
    · have h1 : φ θ = 0 := by simp [hφ, h]
      rw [h1]
      simpa using hTr' θ h
    · have h1 : φ θ = Complex.arg (T θ) := by simp [hφ, h]
      rw [h1]
      exact (Complex.norm_mul_exp_arg_mul_I (T θ)).symm
  have hTp : ∀ θ, 0 < ‖T θ‖ := fun θ ↦ norm_pos_iff.2 (hT0 θ)
  -- truncation of the logarithm
  set u : ℕ → UnitAddCircle → ℝ := fun M θ ↦ max (-(M : ℝ)) (min (M : ℝ) (log ‖T θ‖)) with hu
  have hlogm : Measurable fun θ ↦ log ‖T θ‖ := measurable_log.comp hTm.norm
  have hum : ∀ M, Measurable (u M) := fun M ↦ measurable_const.max (measurable_const.min hlogm)
  have huM : ∀ M θ, |u M θ| ≤ M := fun M θ ↦ abs_le.2 ⟨le_max_left _ _,
    max_le (by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]) (min_le_left _ _)⟩
  have hue : ∀ M θ, u M (-θ) = u M θ := fun M θ ↦ by
    simp only [hu]; rw [hTc, Complex.norm_conj]
  have hu1 : ∀ M θ, |u M θ| ≤ |log ‖T θ‖| := fun M θ ↦ by
    have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    simp only [hu]
    rcases le_total 0 (log ‖T θ‖) with h | h
    · have h1 : -(M : ℝ) ≤ min (M : ℝ) (log ‖T θ‖) := le_min (by linarith) (by linarith)
      rw [max_eq_right h1, abs_of_nonneg (le_min hM h), abs_of_nonneg h]
      exact min_le_right _ _
    · rw [min_eq_right (h.trans hM), abs_of_nonpos (max_le (by linarith) h), abs_of_nonpos h]
      exact neg_le_neg (le_max_right _ _)
  have hulim : ∀ θ, ∀ᶠ M : ℕ in atTop, u M θ = log ‖T θ‖ := fun θ ↦ by
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt |log ‖T θ‖|
    filter_upwards [eventually_ge_atTop M₀] with M hM
    have h1 : |log ‖T θ‖| ≤ M := hM₀.le.trans (by exact_mod_cast hM)
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    simp only [hu]
    rw [min_eq_right h3, max_eq_right h2]
  have hlim1 : Tendsto (fun M ↦ ∫ θ, u M θ ∂circleMeasure) atTop (𝓝 (meanLog T)) :=
    tendsto_integral_of_dominated_convergence (fun θ ↦ |log ‖T θ‖|)
      (fun M ↦ (hum M).aestronglyMeasurable) hlog.abs (fun M ↦ ae_of_all _ (hu1 M))
      (ae_of_all _ fun θ ↦ tendsto_const_nhds.congr' ((hulim θ).mono fun M hM ↦ hM.symm))
  set TM : ℕ → UnitAddCircle → ℂ := fun M θ ↦ Complex.exp (u M θ + φ θ * Complex.I) with hTM
  have hTMm : ∀ M, Measurable (TM M) := fun M ↦ Complex.measurable_exp.comp
    ((Complex.measurable_ofReal.comp (hum M)).add
      ((Complex.measurable_ofReal.comp hφm).mul measurable_const))
  have hTMd : ∀ M θ, ‖TM M θ - T θ‖ = |exp (u M θ) - ‖T θ‖| := fun M θ ↦ by
    have : TM M θ - T θ = ((exp (u M θ) - ‖T θ‖ : ℝ) : ℂ) * Complex.exp (φ θ * Complex.I) := by
      conv_lhs => rw [hTφ θ]
      simp only [hTM]
      rw [Complex.exp_add]
      push_cast
      ring
    rw [this, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hTMb : ∀ M θ, |exp (u M θ) - ‖T θ‖| ≤ 1 + ‖T θ‖ := fun M θ ↦ by
    have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have h1 : exp (u M θ) ≤ 1 + ‖T θ‖ := by
      simp only [hu]
      rcases le_total (-(M : ℝ)) (min (M : ℝ) (log ‖T θ‖)) with h | h
      · rw [max_eq_right h]
        refine (exp_le_exp.2 (min_le_right _ _)).trans ?_
        rw [exp_log (hTp θ)]; linarith
      · rw [max_eq_left h]
        have := exp_le_one_iff.2 (by linarith : -(M : ℝ) ≤ 0)
        linarith [hTp θ]
    rw [abs_le]
    exact ⟨by linarith [exp_pos (u M θ)], by linarith [hTp θ]⟩
  have hdom : Integrable (fun θ ↦ (1 + ‖T θ‖) ^ 2) ν :=
    ((memLp_const (1 : ℝ)).add hT2.norm).integrable_sq
  have hlim2 : Tendsto (fun M ↦ ∫ θ, ‖TM M θ - T θ‖ ^ 2 ∂ν) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := ν) (fun θ ↦ (1 + ‖T θ‖) ^ 2)
      (F := fun M θ ↦ ‖TM M θ - T θ‖ ^ 2) (f := fun _ ↦ 0)
      (fun M ↦ (((hTMm M).sub hTm).norm.pow_const 2).aestronglyMeasurable) hdom
      (fun M ↦ ae_of_all _ fun θ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hTMd]
        exact pow_le_pow_left₀ (abs_nonneg _) (hTMb M θ) 2)
      (ae_of_all _ fun θ ↦ tendsto_const_nhds.congr' ((hulim θ).mono fun M hM ↦ by
        change 0 = ‖TM M θ - T θ‖ ^ 2
        rw [hTMd, hM, exp_log (hTp θ)]; simp))
    simpa using this
  obtain ⟨M, hM1, hM2, hM3⟩ := ((hlim2.eventually (gt_mem_nhds (by positivity :
    0 < (ε / 2) ^ 2))).and ((hlim1.eventually (Metric.ball_mem_nhds _ (by positivity :
      0 < ε / 2))).and (eventually_ge_atTop 4))).exists
  have hMπ : π ≤ M := pi_le_four.trans (by exact_mod_cast hM3)
  obtain ⟨c, hc0, hc1, hc2⟩ := exists_trigPoly_close_of_bounded (ν := ν) (hum M) hφm
    (pi_pos.trans_le hMπ) (huM M) (fun θ ↦ (hφC θ).trans hMπ) (hue M) hφo (half_pos hε)
  refine ⟨c, hc0, ?_, ?_⟩
  · have e : trigPoly c - T = (fun θ ↦ trigPoly c θ - Complex.exp (u M θ + φ θ * Complex.I)) +
        fun θ ↦ TM M θ - T θ := by ext θ; simp [hTM]
    rw [e]
    refine (eLpNorm_add_le one_le_two).trans ?_
    have h1 : eLpNorm (fun θ ↦ TM M θ - T θ) 2 ν ≤ ENNReal.ofReal (ε / 2) := by
      have hL : MemLp (fun θ ↦ TM M θ - T θ) 2 ν := by
        refine MemLp.mono (((memLp_const (1 : ℝ)).add hT2.norm : MemLp (fun θ ↦ 1 + ‖T θ‖) 2 ν))
          ((hTMm M).sub hTm).aestronglyMeasurable (ae_of_all _ fun θ ↦ ?_)
        rw [hTMd]
        exact (hTMb M θ).trans (le_abs_self _)
      rw [hL.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [ENNReal.toReal_ofNat, rpow_ofNat]
      calc _ ≤ ((ε / 2) ^ 2) ^ (2 : ℝ)⁻¹ :=
            rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hM1.le (by norm_num)
        _ = ε / 2 := by rw [← one_div, ← sqrt_eq_rpow, sqrt_sq (by positivity)]
    refine (add_le_add hc1 h1).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  · have h1 : |∫ θ, u M θ ∂circleMeasure - meanLog T| < ε / 2 := by
      rw [← Real.dist_eq]; exact hM2
    have h2 := abs_add_le (meanLog (trigPoly c) - ∫ θ, u M θ ∂circleMeasure)
      (∫ θ, u M θ ∂circleMeasure - meanLog T)
    rw [sub_add_sub_cancel] at h2
    linarith

end Approx

section Polynomial

open Polynomial

/-- A combination of the terms `x ∘ σ j` is a filter of finite response followed by a shift; the mean
logarithmic modulus of its trigonometric polynomial is the mean logarithmic gain of the filter. -/
theorem exists_finiteFilter_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {σ : ℤ → Ω → Ω}
    (h : IsShiftAction σ μ) (x : Ω → ℝ) {c : ℤ →₀ ℝ} (hc : ∀ θ, trigPoly c θ ≠ 0) :
    ∃ (A : ℝ[X]) (l : ℤ), NoZeroOnCircle A ∧ logGain A = meanLog (trigPoly c) ∧
      ∀ ω, shiftSum σ x c ω = finiteFilter (σ 1) x A (σ l ω) := by
  classical
  -- a shift that makes all indices nonnegative
  obtain ⟨L, hL⟩ : ∃ L : ℕ, ∀ j ∈ c.support, 0 ≤ j + L := by
    refine ⟨∑ j ∈ c.support, j.natAbs, fun j hj ↦ ?_⟩
    have h1 : j.natAbs ≤ ∑ j ∈ c.support, j.natAbs :=
      Finset.single_le_sum (f := fun j : ℤ ↦ j.natAbs) (fun _ _ ↦ Nat.zero_le _) hj
    have h2 : ((j.natAbs : ℕ) : ℤ) ≤ ((∑ j ∈ c.support, j.natAbs : ℕ) : ℤ) := by exact_mod_cast h1
    omega
  set A : ℝ[X] := ∑ j ∈ c.support, monomial (j + L).toNat (c j) with hA
  -- linear functionals of the coefficients
  have hlin : ∀ {M : Type} [AddCommMonoid M] (f : ℕ → ℝ →+ M),
      ∑ l ∈ Finset.range (A.natDegree + 1), f l (A.coeff l) =
        ∑ j ∈ c.support, f (j + L).toNat (c j) := by
    intro M _ f
    have h1 : ∀ B : ℝ[X], ∑ l ∈ Finset.range (B.natDegree + 1), f l (B.coeff l) =
        B.sum fun l a ↦ f l a := fun B ↦ (Polynomial.sum_over_range B fun l ↦ map_zero _).symm
    have h2 : ∀ s : Finset ℤ, (∑ j ∈ s, monomial (j + L).toNat (c j) : ℝ[X]).sum (fun l a ↦ f l a) =
        ∑ j ∈ s, f (j + L).toNat (c j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj, Polynomial.sum_add_index _ _ _
          (fun l ↦ (f l).map_zero) (fun l a b ↦ (f l).map_add a b), ih,
          Polynomial.sum_monomial_index _ _ (f _).map_zero]
    rw [h1, hA, h2]
  have haeval : ∀ ν : ℝ, aeval (Complex.exp (2 * π * Complex.I * ν)) A =
      Complex.exp (2 * π * Complex.I * ν) ^ L * trigPoly c (ν : UnitAddCircle) := by
    intro ν
    set z := Complex.exp (2 * π * Complex.I * ν) with hz
    have h1 := hlin fun l ↦ (AddMonoidHom.mulRight (z ^ l)).comp Complex.ofRealHom.toAddMonoidHom
    have h2 : aeval z A = ∑ l ∈ Finset.range (A.natDegree + 1), (A.coeff l : ℂ) * z ^ l := by
      rw [aeval_eq_sum_range]
      exact Finset.sum_congr rfl fun l _ ↦ Complex.real_smul
    rw [h2]
    refine h1.trans ?_
    rw [trigPoly, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    change (c j : ℂ) * z ^ (j + L).toNat = _
    have h3 : (fourier j (ν : UnitAddCircle) : ℂ) = z ^ j := by
      rw [fourier_coe_apply, hz, ← Complex.exp_intCast_mul]
      congr 1
      push_cast
      ring
    have hz0 : z ≠ 0 := Complex.exp_ne_zero _
    have h4 : z ^ (j + L).toNat = z ^ L * z ^ j := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (hL j hj), zpow_add₀ hz0, zpow_natCast, mul_comm]
    rw [h3, h4]
    ring
  have hnorm : ∀ ν : ℝ, ‖aeval (Complex.exp (2 * π * Complex.I * ν)) A‖ =
      ‖trigPoly c (ν : UnitAddCircle)‖ := fun ν ↦ by
    have : ‖Complex.exp (2 * π * Complex.I * ν)‖ = 1 := by
      rw [show 2 * π * Complex.I * ν = ((2 * π * ν : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [haeval, norm_mul, norm_pow, this, one_pow, one_mul]
  refine ⟨A, -(L : ℤ), fun ν h0 ↦ ?_, ?_, fun ω ↦ ?_⟩
  · have := hnorm ν
    rw [h0, norm_zero] at this
    exact hc _ (norm_eq_zero.1 this.symm)
  · rw [logGain, meanLog]
    simp_rw [hnorm]
    have h1 := UnitAddCircle.intervalIntegral_preimage 0 fun θ ↦ log ‖trigPoly c θ‖
    rw [zero_add] at h1
    rw [h1, circleMeasure, integral_haarAddCircle]
    simp
  · rw [finiteFilter]
    have h1 := hlin fun l ↦ AddMonoidHom.mulRight (x ((σ 1)^[l] (σ (-(L : ℤ)) ω)))
    refine Eq.trans ?_ h1.symm
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    change c j * _ = c j * _
    rw [h.iterate, ← h.add, Int.toNat_of_nonneg (hL j hj), add_neg_cancel_right]

end Polynomial

end InformationTheory
