module

public import InformationTheory.Ensembles.SingularSequence
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # The spectral measure of a stationary sequence

Let `σ` be an action of `ℤ` that preserves the probability measure `μ`, and let `x` be square
integrable. There is a finite measure `ν` on the circle `ℝ / ℤ`, the spectral measure of the
sequence `x ∘ σ j`, such that `‖∑ⱼ cⱼ x ∘ σ j‖ = ‖∑ⱼ cⱼ e^{2πij·}‖` for the norms of `L²(μ)` and
`L²(ν)` and for all finitely supported real coefficients (`exists_spectralMeasure`, by the theorem
of Herglotz (1911) on positive definite sequences). It is a limit of the measures of densities
`(n E x²)⁻¹ E |∑_{k<n} x ∘ σ k e^{2πik·}|²`, in the compact space of the probability measures on the
circle.

A function `G` on the circle is the symbol of a random variable `y` (`HasSymbol`) if finite
combinations of the `x ∘ σ j` tend to `y` in `L²(μ)` while the corresponding trigonometric
polynomials tend to `G` in `L²(ν)`: `y` is the output of the filter of characteristic `G`.

## Main definitions

* `InformationTheory.trigPoly`, `InformationTheory.shiftSum`
* `InformationTheory.IsSpectralMeasure`, `InformationTheory.HasSymbol`

## Main statements

* `InformationTheory.exists_spectralMeasure`
* `InformationTheory.HasSymbol.eLpNorm_eq`, `InformationTheory.HasSymbol.shiftSum`,
  `InformationTheory.exists_hasSymbol_of_tendsto`
-/

@[expose] public section

open MeasureTheory Real Filter Topology AddCircle
open scoped ComplexConjugate ENNReal

namespace InformationTheory

/-- The trigonometric polynomial `∑ⱼ cⱼ e^{2πijθ}` on the circle `ℝ / ℤ`, with real coefficients. -/
noncomputable def trigPoly (c : ℤ →₀ ℝ) (θ : UnitAddCircle) : ℂ :=
  c.sum fun j a ↦ (a : ℂ) * fourier j θ

/-- The combination `∑ⱼ cⱼ x ∘ σ j`. -/
noncomputable def shiftSum {Ω : Type*} (σ : ℤ → Ω → Ω) (x : Ω → ℝ) (c : ℤ →₀ ℝ) (ω : Ω) : ℝ :=
  c.sum fun j a ↦ a * x (σ j ω)

theorem continuous_trigPoly (c : ℤ →₀ ℝ) : Continuous (trigPoly c) := by
  unfold trigPoly Finsupp.sum
  fun_prop

theorem trigPoly_neg (c : ℤ →₀ ℝ) (θ : UnitAddCircle) : trigPoly c (-θ) = conj (trigPoly c θ) := by
  unfold trigPoly Finsupp.sum
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, Complex.conj_ofReal, ← fourier_neg]
  simp [fourier_apply]

theorem trigPoly_sub (c d : ℤ →₀ ℝ) (θ : UnitAddCircle) :
    trigPoly (c - d) θ = trigPoly c θ - trigPoly d θ := by
  unfold trigPoly
  exact Finsupp.sum_sub_index fun j a b ↦ by push_cast; ring

theorem shiftSum_sub {Ω : Type*} (σ : ℤ → Ω → Ω) (x : Ω → ℝ) (c d : ℤ →₀ ℝ) (ω : Ω) :
    shiftSum σ x (c - d) ω = shiftSum σ x c ω - shiftSum σ x d ω := by
  unfold shiftSum
  exact Finsupp.sum_sub_index fun j a b ↦ by ring

/-- `‖∑ⱼ cⱼ e^{2πijθ}‖² = ∑ᵢⱼ cᵢ cⱼ cos (2π (i - j) θ)`. -/
theorem norm_sq_trigPoly (c : ℤ →₀ ℝ) (θ : UnitAddCircle) :
    ‖trigPoly c θ‖ ^ 2 =
      ∑ i ∈ c.support, ∑ j ∈ c.support, c i * c j * (fourier (i - j) θ : ℂ).re := by
  have h1 : ((‖trigPoly c θ‖ ^ 2 : ℝ) : ℂ) = trigPoly c θ * conj (trigPoly c θ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 : trigPoly c θ * conj (trigPoly c θ) =
      ∑ i ∈ c.support, ∑ j ∈ c.support, ((c i * c j : ℝ) : ℂ) * fourier (i - j) θ := by
    unfold trigPoly Finsupp.sum
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, Complex.conj_ofReal, ← fourier_neg, sub_eq_add_neg, fourier_add]
    push_cast
    ring
  have h3 := congrArg Complex.re (h1.trans h2)
  rw [Complex.ofReal_re] at h3
  rw [h3, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Complex.re_ofReal_mul _ _

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {σ : ℤ → Ω → Ω} {x : Ω → ℝ}

theorem memLp_shiftSum (h : IsShiftAction σ μ) (hx : MemLp x 2 μ) (c : ℤ →₀ ℝ) :
    MemLp (shiftSum σ x c) 2 μ :=
  memLp_finsetSum _ fun j _ ↦ (hx.comp_measurePreserving (h.preserving j)).const_mul _

theorem measurable_shiftSum (h : IsShiftAction σ μ) (hx : Measurable x) (c : ℤ →₀ ℝ) :
    Measurable (shiftSum σ x c) :=
  Finset.measurable_fun_sum _ fun j _ ↦ measurable_const.mul (hx.comp (h.preserving j).measurable)

/-- The covariance `E x (x ∘ σ m)`. -/
noncomputable def covariance (σ : ℤ → Ω → Ω) (x : Ω → ℝ) (μ : Measure Ω) (m : ℤ) : ℝ :=
  ∫ ω, x ω * x (σ m ω) ∂μ

theorem integral_mul_shift (h : IsShiftAction σ μ) (hx : MemLp x 2 μ) (i j : ℤ) :
    ∫ ω, x (σ i ω) * x (σ j ω) ∂μ = covariance σ x μ (i - j) := by
  rw [covariance, ← integral_comp_of_preserving (h.preserving j)
    (f := fun ω ↦ x ω * x (σ (i - j) ω)) (hx.aestronglyMeasurable.mul
      (hx.comp_measurePreserving (h.preserving _)).aestronglyMeasurable)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp only [← h.add, sub_add_cancel]
  ring

theorem covariance_neg (h : IsShiftAction σ μ) (hx : MemLp x 2 μ) (m : ℤ) :
    covariance σ x μ (-m) = covariance σ x μ m := by
  have h1 := integral_mul_shift h hx 0 m
  have h2 := integral_mul_shift h hx m 0
  rw [zero_sub] at h1
  rw [sub_zero] at h2
  rw [← h1, ← h2]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ mul_comm _ _)

theorem integrable_mul_shift (h : IsShiftAction σ μ) (hx : MemLp x 2 μ) (i j : ℤ) :
    Integrable (fun ω ↦ x (σ i ω) * x (σ j ω)) μ :=
  (hx.comp_measurePreserving (h.preserving i)).integrable_mul
    (hx.comp_measurePreserving (h.preserving j))

/-- `E (∑ⱼ cⱼ x ∘ σ j)² = ∑ᵢⱼ cᵢ cⱼ E x (x ∘ σ (i - j))`. -/
theorem integral_shiftSum_sq (h : IsShiftAction σ μ) (hx : MemLp x 2 μ) (c : ℤ →₀ ℝ) :
    ∫ ω, shiftSum σ x c ω ^ 2 ∂μ =
      ∑ i ∈ c.support, ∑ j ∈ c.support, c i * c j * covariance σ x μ (i - j) := by
  have h1 : ∀ ω, shiftSum σ x c ω ^ 2 =
      ∑ i ∈ c.support, ∑ j ∈ c.support, c i * c j * (x (σ i ω) * x (σ j ω)) := fun ω ↦ by
    unfold shiftSum Finsupp.sum
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hi : ∀ i j, Integrable (fun ω ↦ c i * c j * (x (σ i ω) * x (σ j ω))) μ := fun i j ↦
    (integrable_mul_shift h hx i j).const_mul _
  simp_rw [h1]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hi i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_mul_shift h hx]

/-- `ν` is a spectral measure of the sequence `x ∘ σ j`: `∫ cos (2πmθ) dν = E x (x ∘ σ m)`. -/
def IsSpectralMeasure (σ : ℤ → Ω → Ω) (x : Ω → ℝ) (μ : Measure Ω) (ν : Measure UnitAddCircle) :
    Prop :=
  ∀ m : ℤ, ∫ θ, (fourier m θ : ℂ).re ∂ν = covariance σ x μ m

theorem continuous_re_fourier (m : ℤ) : Continuous fun θ : UnitAddCircle ↦ (fourier m θ : ℂ).re :=
  Complex.continuous_re.comp (fourier m).continuous

theorem integrable_re_fourier (ν : Measure UnitAddCircle) [IsFiniteMeasure ν] (m : ℤ) :
    Integrable (fun θ ↦ (fourier m θ : ℂ).re) ν :=
  (continuous_re_fourier m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The norms of the combinations of the sequence and of the trigonometric polynomials agree. -/
theorem IsSpectralMeasure.integral_eq {ν : Measure UnitAddCircle} [IsFiniteMeasure ν]
    (hν : IsSpectralMeasure σ x μ ν) (h : IsShiftAction σ μ) (hx : MemLp x 2 μ) (c : ℤ →₀ ℝ) :
    ∫ θ, ‖trigPoly c θ‖ ^ 2 ∂ν = ∫ ω, shiftSum σ x c ω ^ 2 ∂μ := by
  have hi : ∀ i j : ℤ, Integrable (fun θ ↦ c i * c j * (fourier (i - j) θ : ℂ).re) ν := fun i j ↦
    (integrable_re_fourier ν _).const_mul _
  simp_rw [norm_sq_trigPoly]
  rw [integral_shiftSum_sq h hx,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hi i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, hν]

/-- `∫ cos (2πaθ) cos (2πbθ) dθ` over the circle. -/
theorem integral_re_fourier_mul (a b : ℤ) :
    ∫ θ, (fourier a θ : ℂ).re * (fourier b θ : ℂ).re ∂(haarAddCircle (T := (1 : ℝ))) =
      1 / 2 * ((if a = b then 1 else 0) + if a = -b then 1 else 0) := by
  have h0 : ∀ m : ℤ, ∫ θ, (fourier m θ : ℂ).re ∂(haarAddCircle (T := (1 : ℝ))) =
      if m = 0 then 1 else 0 := by
    intro m
    have h1 : Integrable (fun θ : UnitAddCircle ↦ (fourier m θ : ℂ)) haarAddCircle :=
      (fourier m).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h2 := fourierCoeff_fourier (T := (1 : ℝ)) m
    have h3 := congrFun h2 0
    rw [fourierCoeff] at h3
    simp only [neg_zero, fourier_zero, one_smul] at h3
    have h4 := integral_re (𝕜 := ℂ) h1
    simp only [RCLike.re_eq_complex_re] at h4
    rw [h4, h3]
    by_cases hm : m = 0
    · subst hm; simp
    · rw [ite_eq_right hm, Pi.single_eq_of_ne (Ne.symm hm)]
      simp
  have h1 : ∀ θ : UnitAddCircle, (fourier a θ : ℂ).re * (fourier b θ : ℂ).re =
      1 / 2 * ((fourier (a - b) θ : ℂ).re + (fourier (a + b) θ : ℂ).re) := by
    intro θ
    rw [sub_eq_add_neg, fourier_add, fourier_add, fourier_neg]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  simp_rw [h1]
  rw [integral_const_mul,
    integral_add (integrable_re_fourier _ _) (integrable_re_fourier _ _), h0, h0]
  congr 2
  · simp only [sub_eq_zero]
  · simp only [add_eq_zero_iff_eq_neg]

/-- The periodogram `(n E x²)⁻¹ E |∑_{k<n} x ∘ σ k e^{2πikθ}|²`, a nonnegative trigonometric
polynomial. -/
private noncomputable def periodogram (γ : ℤ → ℝ) (n : ℕ) (θ : UnitAddCircle) : ℝ :=
  (n * γ 0)⁻¹ * ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
    γ (k - l) * (fourier ((k : ℤ) - l) θ : ℂ).re

private theorem periodogram_nonneg (h : IsShiftAction σ μ) (hx : MemLp x 2 μ) (n : ℕ)
    (θ : UnitAddCircle) : 0 ≤ periodogram (covariance σ x μ) n θ := by
  have h0 : 0 ≤ covariance σ x μ 0 := by
    refine integral_nonneg fun ω ↦ ?_
    simp only [h.zero]
    exact mul_self_nonneg _
  refine mul_nonneg (by positivity) ?_
  set Cs : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range n, x (σ k ω) * (fourier (k : ℤ) θ : ℂ).re with hCs
  set Sn : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range n, x (σ k ω) * (fourier (k : ℤ) θ : ℂ).im with hSn
  have h1 : ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
      covariance σ x μ (k - l) * (fourier ((k : ℤ) - l) θ : ℂ).re =
      ∫ ω, (Cs ω ^ 2 + Sn ω ^ 2) ∂μ := by
    have h2 : ∀ ω, Cs ω ^ 2 + Sn ω ^ 2 = ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
        x (σ k ω) * x (σ l ω) * (fourier ((k : ℤ) - l) θ : ℂ).re := by
      intro ω
      simp only [hCs, hSn, sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [sub_eq_add_neg, fourier_add, fourier_neg]
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have hi : ∀ k l : ℕ, Integrable (fun ω ↦
        x (σ k ω) * x (σ l ω) * (fourier ((k : ℤ) - l) θ : ℂ).re) μ := fun k l ↦
      (integrable_mul_shift h hx k l).mul_const _
    simp_rw [h2]
    rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hi k l]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum _ fun l _ ↦ hi k l]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_mul_const, integral_mul_shift h hx]
  rw [h1]
  exact integral_nonneg fun ω ↦ by positivity

private theorem continuous_periodogram (γ : ℤ → ℝ) (n : ℕ) : Continuous (periodogram γ n) :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ ↦ continuous_finsetSum _ fun _ _ ↦
    continuous_const.mul (continuous_re_fourier _))

private theorem card_diff (n : ℕ) (m : ℤ) : (∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
    if ((k : ℤ) - l) = m then (1 : ℝ) else 0) = (n - m.natAbs : ℕ) := by
  have h1 : ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
      (if ((k : ℤ) - l) = m then (1 : ℝ) else 0) =
      (((Finset.range n ×ˢ Finset.range n).filter fun kl ↦ ((kl.1 : ℤ) - kl.2) = m).card : ℝ) := by
    rw [← Finset.sum_product', Finset.sum_boole]
  rw [h1]
  congr 1
  rw [← Finset.card_range (n - m.natAbs)]
  refine (Finset.card_nbij' (fun i ↦ if 0 ≤ m then (i + m.natAbs, i) else (i, i + m.natAbs))
    (fun kl ↦ min kl.1 kl.2) ?_ ?_ ?_ ?_).symm
  · intro i hi
    simp only [Finset.coe_range, Set.mem_Iio] at hi
    by_cases hm : 0 ≤ m
    · simp only [hm, ite_true, Finset.coe_filter, Finset.mem_product, Finset.mem_range,
        Set.mem_ofPred_eq]
      omega
    · simp only [hm, ite_false, Finset.coe_filter, Finset.mem_product, Finset.mem_range,
        Set.mem_ofPred_eq]
      omega
  · rintro ⟨k, l⟩ hkl
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at hkl
    simp only [Finset.coe_range, Set.mem_Iio]
    omega
  · intro i _
    by_cases hm : 0 ≤ m
    · simp [hm]
    · simp [hm]
  · rintro ⟨k, l⟩ hkl
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at hkl
    by_cases hm : 0 ≤ m
    · simp only [hm, ite_true, Prod.mk.injEq]; omega
    · simp only [hm, ite_false, Prod.mk.injEq]; omega

private theorem integral_periodogram_mul {γ : ℤ → ℝ} (hγ : ∀ m, γ (-m) = γ m) (n : ℕ) (m : ℤ) :
    ∫ θ, periodogram γ n θ * (fourier m θ : ℂ).re ∂(haarAddCircle (T := (1 : ℝ))) =
      (n * γ 0)⁻¹ * ((n - m.natAbs : ℕ) * γ m) := by
  have hi : ∀ k l : ℕ, Integrable (fun θ : UnitAddCircle ↦
      γ (k - l) * ((fourier ((k : ℤ) - l) θ : ℂ).re * (fourier m θ : ℂ).re)) haarAddCircle :=
    fun k l ↦ (((continuous_re_fourier _).mul
      (continuous_re_fourier _)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul _
  have h1 : ∀ θ : UnitAddCircle, periodogram γ n θ * (fourier m θ : ℂ).re =
      (n * γ 0)⁻¹ * ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
        γ (k - l) * ((fourier ((k : ℤ) - l) θ : ℂ).re * (fourier m θ : ℂ).re) := fun θ ↦ by
    rw [periodogram, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [h1]
  rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hi k l]
  congr 1
  have h2 : ∀ k ∈ Finset.range n, ∫ θ, ∑ l ∈ Finset.range n,
      γ (k - l) * ((fourier ((k : ℤ) - l) θ : ℂ).re * (fourier m θ : ℂ).re)
        ∂(haarAddCircle (T := (1 : ℝ))) =
      ∑ l ∈ Finset.range n, (γ m / 2 * (if ((k : ℤ) - l) = m then 1 else 0) +
        γ m / 2 * if ((k : ℤ) - l) = -m then 1 else 0) := fun k _ ↦ by
    rw [integral_finsetSum _ fun l _ ↦ hi k l]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_const_mul, integral_re_fourier_mul]
    split_ifs with h1 h2 h2
    · rw [h1]; ring
    · rw [h1]; ring
    · rw [h2, hγ]; ring
    · ring
  rw [Finset.sum_congr rfl h2]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [card_diff, card_diff, Int.natAbs_neg]
  ring

/-- **The spectral measure**, by the theorem of Herglotz (1911) on positive definite sequences: the
covariances of a stationary sequence are the Fourier coefficients of a finite measure on the
circle. -/
theorem exists_spectralMeasure (h : IsShiftAction σ μ) (hx : MemLp x 2 μ) :
    ∃ ν : Measure UnitAddCircle, IsFiniteMeasure ν ∧ IsSpectralMeasure σ x μ ν := by
  set γ := covariance σ x μ with hγ
  have hγ0 : γ 0 = ∫ ω, x ω ^ 2 ∂μ := by
    simp only [hγ, covariance, h.zero, sq]
  rcases eq_or_ne (γ 0) 0 with h0 | h0
  · refine ⟨0, inferInstance, fun m ↦ ?_⟩
    have h1 := (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg (x ω)) hx.integrable_sq).1
      (hγ0.symm.trans h0)
    have h2 : covariance σ x μ m = 0 := by
      rw [covariance]
      refine (integral_congr_ae (g := fun _ ↦ 0) ?_).trans (by simp)
      filter_upwards [h1] with ω hω
      have : x ω = 0 := pow_eq_zero_iff two_ne_zero |>.1 hω
      simp [this]
    rw [h2]
    simp
  have hpos : 0 < γ 0 := (hγ0 ▸ integral_nonneg fun ω ↦ sq_nonneg (x ω) : 0 ≤ γ 0).lt_of_ne h0.symm
  have hint : ∀ n, Integrable (periodogram γ n) (haarAddCircle (T := (1 : ℝ))) := fun n ↦
    (continuous_periodogram γ n).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsymm := covariance_neg h hx
  have hone : ∀ n : ℕ, 0 < n → ∫ θ, periodogram γ n θ ∂(haarAddCircle (T := (1 : ℝ))) = 1 := by
    intro n hn
    have h1 := integral_periodogram_mul hsymm n 0
    simp only [fourier_zero, Complex.one_re, mul_one, Int.natAbs_zero, Nat.sub_zero] at h1
    rw [h1, inv_mul_cancel₀]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    positivity
  -- the probability measures of the periodograms
  set Q : ℕ → Measure UnitAddCircle := fun n ↦
    (haarAddCircle (T := (1 : ℝ))).withDensity fun θ ↦
      ENNReal.ofReal (periodogram γ (n + 1) θ) with hQ
  have hQp : ∀ n, IsProbabilityMeasure (Q n) := fun n ↦ ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hint _) (ae_of_all _ (periodogram_nonneg h hx _)),
      hone _ n.succ_pos, ENNReal.ofReal_one]⟩
  have hQm : ∀ (n : ℕ) (m : ℤ), ∫ θ, (fourier m θ : ℂ).re ∂(Q n) =
      (((n + 1 : ℕ) : ℝ) * γ 0)⁻¹ * ((n + 1 - m.natAbs : ℕ) * γ m) := by
    intro n m
    rw [← integral_periodogram_mul hsymm, hQ, integral_withDensity_eq_integral_toReal_smul
      (continuous_periodogram γ _).measurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (periodogram_nonneg h hx _ θ)]
  -- a cluster point
  set P : ℕ → ProbabilityMeasure UnitAddCircle := fun n ↦ ⟨Q n, hQp n⟩ with hP
  set U : Ultrafilter ℕ := hyperfilter ℕ with hU
  have hUle : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨ν₀, -, hν₀⟩ := isCompact_univ.ultrafilter_le_nhds (U.map P) (by simp)
  have hlim : Tendsto P U (𝓝 ν₀) := hν₀
  refine ⟨(ENNReal.ofReal (γ 0)) • (ν₀ : Measure UnitAddCircle),
    Measure.smul_finite _ ENNReal.ofReal_ne_top, fun m ↦ ?_⟩
  have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim)
    (BoundedContinuousFunction.mkOfCompact ⟨_, continuous_re_fourier m⟩)
  simp only [BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk] at h1
  have h2 : Tendsto (fun n ↦ ∫ θ, (fourier m θ : ℂ).re ∂(P n : Measure UnitAddCircle)) U
      (𝓝 ((γ 0)⁻¹ * γ m)) := by
    refine Tendsto.mono_left ?_ hUle
    have h3 : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ))⁻¹ * (n + 1 - m.natAbs : ℕ)) atTop (𝓝 1) := by
      have h4 : Tendsto (fun n : ℕ ↦ 1 - (m.natAbs : ℝ) * (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 1) := by
        have := (((tendsto_add_atTop_iff_nat 1).2
          (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))).const_mul (m.natAbs : ℝ)).const_sub 1
        rwa [mul_zero, sub_zero] at this
      refine h4.congr' ?_
      filter_upwards [eventually_ge_atTop m.natAbs] with n hn
      rw [Nat.cast_sub (by omega)]
      have : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    have h5 := (h3.mul_const ((γ 0)⁻¹ * γ m))
    rw [one_mul] at h5
    refine h5.congr fun n ↦ ?_
    change _ = ∫ θ, (fourier m θ : ℂ).re ∂(Q n)
    rw [hQm, mul_inv]
    ring
  have h6 := tendsto_nhds_unique h1 h2
  rw [integral_smul_measure, ENNReal.toReal_ofReal hpos.le, h6, smul_eq_mul,
    mul_inv_cancel_left₀ h0]

section Symbol

variable {ν : Measure UnitAddCircle}

/-- `G` is the symbol of `y`: finite combinations of the `x ∘ σ j` tend to `y` in `L²(μ)` while the
trigonometric polynomials with the same coefficients tend to `G` in `L²(ν)`. -/
def HasSymbol (σ : ℤ → Ω → Ω) (x : Ω → ℝ) (μ : Measure Ω) (ν : Measure UnitAddCircle) (y : Ω → ℝ)
    (G : UnitAddCircle → ℂ) : Prop :=
  AEStronglyMeasurable y μ ∧ AEStronglyMeasurable G ν ∧ ∃ c : ℕ → ℤ →₀ ℝ,
    Tendsto (fun m ↦ eLpNorm (shiftSum σ x (c m) - y) 2 μ) atTop (𝓝 0) ∧
    Tendsto (fun m ↦ eLpNorm (trigPoly (c m) - G) 2 ν) atTop (𝓝 0)

/-- The norms of a combination of the sequence and of its trigonometric polynomial. -/
theorem IsSpectralMeasure.eLpNorm_eq [IsFiniteMeasure ν] (hν : IsSpectralMeasure σ x μ ν)
    (h : IsShiftAction σ μ) (hx : MemLp x 2 μ) (c : ℤ →₀ ℝ) :
    eLpNorm (trigPoly c) 2 ν = eLpNorm (shiftSum σ x c) 2 μ := by
  have h1 : MemLp (trigPoly c) 2 ν := by
    obtain ⟨C, hC⟩ := (isCompact_range (continuous_trigPoly c)).isBounded.exists_norm_le
    exact MemLp.of_bound (continuous_trigPoly c).aestronglyMeasurable C
      (ae_of_all _ fun θ ↦ hC _ ⟨θ, rfl⟩)
  have h2 := memLp_shiftSum h hx c
  rw [h1.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    h2.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  have h3 := hν.integral_eq h hx c
  simp only [ENNReal.toReal_ofNat, rpow_ofNat, Real.norm_eq_abs, sq_abs]
  rw [h3]

theorem tendsto_eLpNorm_of_tendsto_sub {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {ρ : Measure α} {f : ℕ → α → E} {g : α → E}
    (h : Tendsto (fun m ↦ eLpNorm (f m - g) 2 ρ) atTop (𝓝 0)) (hfin : ∀ m, MemLp (f m) 2 ρ) :
    MemLp g 2 ρ ∧ Tendsto (fun m ↦ eLpNorm (f m) 2 ρ) atTop (𝓝 (eLpNorm g 2 ρ)) := by
  have hgL : MemLp g 2 ρ := by
    obtain ⟨m, hm⟩ := (h.eventually (gt_mem_nhds one_pos)).exists
    have h1 : MemLp (f m - g) 2 ρ := hm.trans ENNReal.one_lt_top
    have h2 := (hfin m).sub h1
    rwa [sub_sub_cancel] at h2
  refine ⟨hgL, ?_⟩
  have h3 : Tendsto (fun m ↦ (hfin m).toLp) atTop (𝓝 hgL.toLp) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hfin _ hgL).2 h
  have h4 := (ENNReal.continuous_ofReal.tendsto _).comp h3.norm
  refine (h4.congr fun m ↦ ?_).trans_eq ?_
  · simp only [Function.comp_apply, Lp.norm_toLp]
    exact ENNReal.ofReal_toReal (hfin m).eLpNorm_ne_top
  · rw [Lp.norm_toLp, ENNReal.ofReal_toReal hgL.eLpNorm_ne_top]

theorem memLp_trigPoly [IsFiniteMeasure ν] (c : ℤ →₀ ℝ) (r : ℝ≥0∞) : MemLp (trigPoly c) r ν := by
  obtain ⟨C, hC⟩ := (isCompact_range (continuous_trigPoly c)).isBounded.exists_norm_le
  exact MemLp.of_bound (continuous_trigPoly c).aestronglyMeasurable C
    (ae_of_all _ fun θ ↦ hC _ ⟨θ, rfl⟩)

/-- **The isometry**: the norm of `y` in `L²(μ)` is that of its symbol in `L²(ν)`. -/
theorem HasSymbol.eLpNorm_eq [IsFiniteMeasure ν] (hν : IsSpectralMeasure σ x μ ν)
    (h : IsShiftAction σ μ) (hx : MemLp x 2 μ) {y : Ω → ℝ} {G : UnitAddCircle → ℂ}
    (hy : HasSymbol σ x μ ν y G) : MemLp y 2 μ ∧ MemLp G 2 ν ∧ eLpNorm y 2 μ = eLpNorm G 2 ν := by
  obtain ⟨hym, hGm, c, h1, h2⟩ := hy
  have a1 := tendsto_eLpNorm_of_tendsto_sub h1
    fun m ↦ memLp_shiftSum h hx (c m)
  have a2 := tendsto_eLpNorm_of_tendsto_sub h2
    fun m ↦ memLp_trigPoly (c m) 2
  refine ⟨a1.1, a2.1, tendsto_nhds_unique a1.2 (a2.2.congr fun m ↦ hν.eLpNorm_eq h hx _)⟩

/-- The variable `x` has the symbol `1`. -/
theorem hasSymbol_self (h : IsShiftAction σ μ) (hx : MemLp x 2 μ) :
    HasSymbol σ x μ ν x fun _ ↦ 1 := by
  refine ⟨hx.aestronglyMeasurable, aestronglyMeasurable_const, fun _ ↦ Finsupp.single 0 1, ?_, ?_⟩
  · have : shiftSum σ x (Finsupp.single 0 1) - x = 0 := by
      ext ω; simp [shiftSum, h.zero]
    simp [this]
  · have : trigPoly (Finsupp.single 0 1) - (fun _ ↦ 1) = 0 := by
      ext θ; simp [trigPoly]
    simp [this]

theorem HasSymbol.sub
    {y z : Ω → ℝ} {G H : UnitAddCircle → ℂ}
    (hy : HasSymbol σ x μ ν y G) (hz : HasSymbol σ x μ ν z H) :
    HasSymbol σ x μ ν (y - z) (G - H) := by
  obtain ⟨hym, hGm, c, c1, c2⟩ := hy
  obtain ⟨hzm, hHm, d, d1, d2⟩ := hz
  refine ⟨hym.sub hzm, hGm.sub hHm, fun m ↦ c m - d m, ?_, ?_⟩
  · have h1 := c1.add d1
    rw [add_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le)
      fun m ↦ ?_
    have e : shiftSum σ x (c m - d m) - (y - z) =
        (shiftSum σ x (c m) - y) - (shiftSum σ x (d m) - z) := by
      ext ω; simp only [Pi.sub_apply, shiftSum_sub]; ring
    simp only [e]
    exact eLpNorm_sub_le one_le_two
  · have h1 := c2.add d2
    rw [add_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le)
      fun m ↦ ?_
    have e : trigPoly (c m - d m) - (G - H) = (trigPoly (c m) - G) - (trigPoly (d m) - H) := by
      ext θ; simp only [Pi.sub_apply, trigPoly_sub]; ring
    simp only [e]
    exact eLpNorm_sub_le one_le_two

/-- The product of two trigonometric polynomials, in terms of coefficients. -/
noncomputable def convCoeff (q c : ℤ →₀ ℝ) : ℤ →₀ ℝ :=
  q.sum fun i a ↦ c.sum fun j b ↦ Finsupp.single (i + j) (a * b)

theorem trigPoly_convCoeff (q c : ℤ →₀ ℝ) (θ : UnitAddCircle) :
    trigPoly (convCoeff q c) θ = trigPoly q θ * trigPoly c θ := by
  have h0 : ∀ j : ℤ, ((0 : ℝ) : ℂ) * (fourier j θ : ℂ) = 0 := fun j ↦ by simp
  have h1 : ∀ (j : ℤ) (a b : ℝ), ((a + b : ℝ) : ℂ) * (fourier j θ : ℂ) =
      (a : ℂ) * fourier j θ + (b : ℂ) * fourier j θ := fun j a b ↦ by push_cast; ring
  unfold trigPoly convCoeff
  rw [Finsupp.sum_sum_index h0 h1, Finsupp.sum_mul]
  refine Finsupp.sum_congr fun i _ ↦ ?_
  rw [Finsupp.sum_sum_index h0 h1, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun j _ ↦ ?_
  rw [Finsupp.sum_single_index (h0 _), fourier_add]
  push_cast
  ring

theorem shiftSum_convCoeff (h : IsShiftAction σ μ) (q c : ℤ →₀ ℝ) (ω : Ω) :
    shiftSum σ x (convCoeff q c) ω = shiftSum σ (shiftSum σ x c) q ω := by
  have h0 : ∀ j : ℤ, (0 : ℝ) * x (σ j ω) = 0 := fun j ↦ by simp
  have h1 : ∀ (j : ℤ) (a b : ℝ), (a + b) * x (σ j ω) = a * x (σ j ω) + b * x (σ j ω) :=
    fun j a b ↦ by ring
  unfold shiftSum convCoeff
  rw [Finsupp.sum_sum_index h0 h1]
  refine Finsupp.sum_congr fun i _ ↦ ?_
  rw [Finsupp.sum_sum_index h0 h1, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun j _ ↦ ?_
  rw [Finsupp.sum_single_index (h0 _), add_comm i j, h.add]
  ring

/-- The output of a finite filter `q` applied to a variable of symbol `G` has the symbol
`q · G`. -/
theorem HasSymbol.shiftSum (h : IsShiftAction σ μ) (hx : MemLp x 2 μ)
    {y : Ω → ℝ} {G : UnitAddCircle → ℂ} (hy : HasSymbol σ x μ ν y G) (q : ℤ →₀ ℝ) :
    HasSymbol σ x μ ν (InformationTheory.shiftSum σ y q) fun θ ↦ trigPoly q θ * G θ := by
  obtain ⟨hym, hGm, c, c1, c2⟩ := hy
  have hyc : ∀ j, AEStronglyMeasurable (fun ω ↦ y (σ j ω)) μ := fun j ↦
    hym.comp_measurePreserving (h.preserving j)
  refine ⟨Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ aestronglyMeasurable_const.mul (hyc j),
    (continuous_trigPoly q).aestronglyMeasurable.mul hGm, fun m ↦ convCoeff q (c m), ?_, ?_⟩
  · -- `L²(μ)`
    have h1 : Tendsto (fun m ↦ ∑ j ∈ q.support, ‖q j‖ₑ *
        eLpNorm (InformationTheory.shiftSum σ x (c m) - y) 2 μ) atTop (𝓝 0) := by
      have := tendsto_finsetSum q.support fun j _ ↦
        ENNReal.Tendsto.const_mul c1 (Or.inr (eNorm_ne_top (x := q j)))
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le)
      fun m ↦ ?_
    have hd : AEStronglyMeasurable (InformationTheory.shiftSum σ x (c m) - y) μ :=
      (memLp_shiftSum h hx _).aestronglyMeasurable.sub hym
    have e : InformationTheory.shiftSum σ x (convCoeff q (c m)) - InformationTheory.shiftSum σ y q =
        ∑ j ∈ q.support, q j • ((InformationTheory.shiftSum σ x (c m) - y) ∘ σ j) := by
      ext ω
      rw [Pi.sub_apply, shiftSum_convCoeff h, Finset.sum_apply]
      simp only [InformationTheory.shiftSum, Finsupp.sum, Pi.smul_apply, smul_eq_mul,
        Function.comp_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    simp only [e]
    refine (eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [eLpNorm_const_smul, eLpNorm_comp_measurePreserving hd (h.preserving j)]
  · -- `L²(ν)`
    obtain ⟨C, hC⟩ := (isCompact_range (continuous_trigPoly q)).isBounded.exists_norm_le
    have h1 := ENNReal.Tendsto.const_mul c2 (Or.inr (ENNReal.ofReal_ne_top (r := C)))
    rw [mul_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le)
      fun m ↦ ?_
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((continuous_trigPoly _).aestronglyMeasurable.sub
        ((continuous_trigPoly q).aestronglyMeasurable.mul hGm)) (ae_of_all _ fun θ ↦ ?_) 2
    simp only [Pi.sub_apply, Pi.mul_apply, trigPoly_convCoeff]
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC _ ⟨θ, rfl⟩) (norm_nonneg _)

/-- Symbols that converge in `L²(ν)` come from variables that converge in `L²(μ)`. -/
theorem exists_hasSymbol_of_tendsto [IsFiniteMeasure ν] (hν : IsSpectralMeasure σ x μ ν)
    (h : IsShiftAction σ μ) (hx : MemLp x 2 μ) {y : ℕ → Ω → ℝ} {G : ℕ → UnitAddCircle → ℂ}
    (hy : ∀ m, HasSymbol σ x μ ν (y m) (G m))
    {G' : UnitAddCircle → ℂ} (hG' : AEStronglyMeasurable G' ν)
    (hlim : Tendsto (fun m ↦ eLpNorm (G m - G') 2 ν) atTop (𝓝 0)) :
    ∃ y' : Ω → ℝ, Measurable y' ∧ HasSymbol σ x μ ν y' G' ∧
      Tendsto (fun m ↦ eLpNorm (y m - y') 2 μ) atTop (𝓝 0) := by
  have hyL := fun m ↦ (hy m).eLpNorm_eq hν h hx
  have hG'L : MemLp G' 2 ν := (tendsto_eLpNorm_of_tendsto_sub hlim
    fun m ↦ (hyL m).2.1).1
  have hiso : ∀ m k, eLpNorm (y m - y k) 2 μ = eLpNorm (G m - G k) 2 ν := fun m k ↦
    (((hy m).sub (hy k)).eLpNorm_eq hν h hx).2.2
  -- the sequence is Cauchy in `L²(μ)`
  have hGc : CauchySeq fun m ↦ (hyL m).2.1.toLp :=
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun m ↦ (hyL m).2.1) _ hG'L).2 hlim).cauchySeq
  have hyc : CauchySeq fun m ↦ (hyL m).1.toLp := by
    rw [Metric.cauchySeq_iff] at hGc ⊢
    intro ε hε
    obtain ⟨M, hM⟩ := hGc ε hε
    refine ⟨M, fun m hm k hk ↦ ?_⟩
    have := hM m hm k hk
    rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp] at this ⊢
    rwa [hiso]
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hyc
  have hgL := Lp.memLp g
  set y' : Ω → ℝ := hgL.aestronglyMeasurable.mk g with hy'
  have hy'm : Measurable y' := hgL.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hae : (g : Ω → ℝ) =ᵐ[μ] y' := hgL.aestronglyMeasurable.ae_eq_mk
  have hlim' : Tendsto (fun m ↦ eLpNorm (y m - y') 2 μ) atTop (𝓝 0) := by
    have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ g).1 hg
    refine h1.congr fun m ↦ eLpNorm_congr_ae ?_
    filter_upwards [(hyL m).1.coeFn_toLp, hae] with ω a1 a2
    rw [Pi.sub_apply, Pi.sub_apply, a1, a2]
  refine ⟨y', hy'm, ⟨hy'm.aestronglyMeasurable, hG', ?_⟩, hlim'⟩
  -- a diagonal sequence of coefficients
  have hdiag : ∀ m : ℕ, ∃ c : ℤ →₀ ℝ,
      eLpNorm (InformationTheory.shiftSum σ x c - y m) 2 μ ≤ ENNReal.ofReal ((m : ℝ) + 1)⁻¹ ∧
      eLpNorm (trigPoly c - G m) 2 ν ≤ ENNReal.ofReal ((m : ℝ) + 1)⁻¹ := by
    intro m
    obtain ⟨-, -, c, c1, c2⟩ := hy m
    have h0 : 0 < ENNReal.ofReal ((m : ℝ) + 1)⁻¹ := ENNReal.ofReal_pos.2 (by positivity)
    obtain ⟨k, h1, h2⟩ := ((c1.eventually (gt_mem_nhds h0)).and
      (c2.eventually (gt_mem_nhds h0))).exists
    exact ⟨c k, h1.le, h2.le⟩
  choose c hc1 hc2 using hdiag
  have h0 : Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    simpa using this
  refine ⟨c, ?_, ?_⟩
  · have h1 := h0.add hlim'
    rw [add_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le)
      fun m ↦ ?_
    have e : InformationTheory.shiftSum σ x (c m) - y' =
        (InformationTheory.shiftSum σ x (c m) - y m) + (y m - y') := by abel
    simp only [e]
    exact (eLpNorm_add_le one_le_two).trans (add_le_add_left (hc1 m) _)
  · have h1 := h0.add hlim
    rw [add_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le)
      fun m ↦ ?_
    have e : trigPoly (c m) - G' = (trigPoly (c m) - G m) + (G m - G') := by abel
    simp only [e]
    exact (eLpNorm_add_le one_le_two).trans (add_le_add_left (hc2 m) _)

end Symbol

end InformationTheory
