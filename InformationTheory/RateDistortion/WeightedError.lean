module

public import InformationTheory.RateDistortion.Tauberian
public import Mathlib.Analysis.Fourier.LpSpace

/-! # The energy of a filtered error

For a function `G` that is integrable and square integrable, the Fourier integral `𝓕 G` is square
integrable and `∫ ‖𝓕 G‖² = ∫ ‖G‖²` (`integral_norm_sq_fourier_eq`, Plancherel's theorem). An error
function `e = 𝓕⁻ E` passes through a filter with an integrable impulse response `k`: the output is
`∫ e(τ) k(t - τ) dτ = 𝓕⁻ (𝓕 k · E) (t)`, and its energy is `∫ ‖𝓕 k(f)‖² ‖E(f)‖² df`
(`integral_norm_sq_filter`). A spectrum `E` that is square integrable and vanishes outside a bounded
band is integrable, so every function of finite energy and bounded band is such an `𝓕⁻ E`.

Proof of Plancherel's theorem in this form. The Fourier transform `Ĝ` of the class of `G` in `L²`
satisfies `∫ φ Ĝ = ∫ (𝓕 φ) G` for every Schwartz function `φ`, and `∫ φ 𝓕 G = ∫ (𝓕 φ) G` by Fubini's
theorem. So `Ĝ = 𝓕 G` almost everywhere, and `‖Ĝ‖₂ = ‖G‖₂`.

## Main statements

* `InformationTheory.memLp_two_fourier`
* `InformationTheory.integral_norm_sq_fourier_eq`
* `InformationTheory.integral_norm_sq_filter`
-/

@[expose] public section

open MeasureTheory Real FourierTransform Filter

open scoped ENNReal ContDiff RealInnerProductSpace SchwartzMap

namespace InformationTheory

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- For `G` integrable and square integrable, the Fourier integral of `G` is almost everywhere the
Fourier transform of the class of `G` in `L²`. -/
theorem fourier_toLp_ae_eq {G : V → ℂ} (h₁ : Integrable G) (h₂ : MemLp G 2) :
    (𝓕 (h₂.toLp G) : Lp ℂ 2 (volume : Measure V)) =ᵐ[volume] 𝓕 G := by
  have hcont : Continuous (𝓕 G) :=
    VectorFourier.fourierIntegral_continuous continuous_fourierChar continuous_inner h₁
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num)) hcont.locallyIntegrable fun g hg hgs ↦ ?_
  have hgs' : HasCompactSupport fun x ↦ (g x : ℂ) :=
    hgs.comp_left (g := fun r : ℝ ↦ (r : ℂ)) Complex.ofReal_zero
  let φ : 𝓢(V, ℂ) := hgs'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
  have hφ : ∀ x, φ x = (g x : ℂ) := fun x ↦ rfl
  have h3 := congrArg (fun T : 𝓢'(V, ℂ) ↦ T φ)
    (Lp.fourier_toTemperedDistribution_eq (h₂.toLp G))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at h3
  have h4 : ∫ x, 𝓕 (φ : V → ℂ) x • G x = ∫ x, φ x • 𝓕 G x := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ V)
      continuous_fourierChar continuous_inner φ.integrable h₁
  calc ∫ x, g x • (𝓕 (h₂.toLp G) : Lp ℂ 2 (volume : Measure V)) x
      = ∫ x, φ x • (𝓕 (h₂.toLp G) : Lp ℂ 2 (volume : Measure V)) x := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        simp [hφ]
    _ = ∫ x, 𝓕 φ x • (h₂.toLp G) x := h3.symm
    _ = ∫ x, 𝓕 (φ : V → ℂ) x • G x := by
        refine integral_congr_ae ?_
        filter_upwards [h₂.coeFn_toLp] with x hx
        rw [hx, SchwartzMap.fourier_coe]
    _ = ∫ x, φ x • 𝓕 G x := h4
    _ = ∫ x, g x • 𝓕 G x := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        simp [hφ]

/-- The Fourier integral of an integrable and square integrable function is square integrable. -/
theorem memLp_two_fourier {G : V → ℂ} (h₁ : Integrable G) (h₂ : MemLp G 2) : MemLp (𝓕 G) 2 :=
  (memLp_congr_ae (fourier_toLp_ae_eq h₁ h₂)).1 (Lp.memLp _)

/-- Plancherel's theorem for an integrable and square integrable function: `∫ ‖𝓕 G‖² = ∫ ‖G‖²`. -/
theorem integral_norm_sq_fourier_eq {G : V → ℂ} (h₁ : Integrable G) (h₂ : MemLp G 2) :
    ∫ ξ, ‖𝓕 G ξ‖ ^ 2 = ∫ x, ‖G x‖ ^ 2 := by
  have key : ∀ f : Lp ℂ 2 (volume : Measure V), ∫ x, ‖f x‖ ^ 2 = ‖f‖ ^ 2 := fun f ↦ by
    have h := L2.inner_def (𝕜 := ℂ) f f
    have h' : (∫ x, ((‖f x‖ ^ 2 : ℝ) : ℂ)) = ((‖f‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K] at h
      push_cast
      rw [show ((‖f‖ : ℂ)) ^ 2 = ∫ x, inner ℂ (f x) (f x) from h]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp [inner_self_eq_norm_sq_to_K]
    rw [integral_complex_ofReal] at h'
    exact_mod_cast h'
  calc ∫ ξ, ‖𝓕 G ξ‖ ^ 2
      = ∫ ξ, ‖(𝓕 (h₂.toLp G) : Lp ℂ 2 (volume : Measure V)) ξ‖ ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [fourier_toLp_ae_eq h₁ h₂] with x hx
        rw [hx]
    _ = ‖h₂.toLp G‖ ^ 2 := by rw [key, Lp.norm_fourier_eq]
    _ = ∫ x, ‖G x‖ ^ 2 := by
        rw [← key]
        refine integral_congr_ae ?_
        filter_upwards [h₂.coeFn_toLp] with x hx
        rw [hx]

/-- Plancherel's theorem for the inverse Fourier integral. -/
theorem integral_norm_sq_fourierInv_eq {G : V → ℂ} (h₁ : Integrable G) (h₂ : MemLp G 2) :
    ∫ x, ‖𝓕⁻ G x‖ ^ 2 = ∫ ξ, ‖G ξ‖ ^ 2 := by
  rw [← integral_norm_sq_fourier_eq h₁ h₂, ← integral_neg_eq_self]
  simp only [fourierInv_eq_fourier_neg, neg_neg]

/-- **The energy of a filtered error.** For an integrable impulse response `k` and an integrable and
square integrable spectrum `E`, the output `∫ (𝓕⁻ E)(τ) k(t - τ) dτ` has the energy
`∫ ‖𝓕 k(f)‖² ‖E(f)‖² df`. -/
theorem integral_norm_sq_filter {k E : V → ℂ} (hk : Integrable k) (h₁ : Integrable E)
    (h₂ : MemLp E 2) :
    ∫ t, ‖∫ τ, 𝓕⁻ E τ * k (t - τ)‖ ^ 2 = ∫ f, ‖𝓕 k f‖ ^ 2 * ‖E f‖ ^ 2 := by
  have hcont : Continuous (𝓕 k) :=
    VectorFourier.fourierIntegral_continuous continuous_fourierChar continuous_inner hk
  have hb : ∀ f, ‖𝓕 k f‖ ≤ ∫ v, ‖k v‖ := fun f ↦ norm_fourier_le_integral_norm k f
  have g₁ : Integrable fun f ↦ 𝓕 k f * E f :=
    h₁.bdd_mul hcont.aestronglyMeasurable (Eventually.of_forall hb)
  have g₂ : MemLp (fun f ↦ 𝓕 k f * E f) 2 := by
    refine (h₂.const_mul ((∫ v, ‖k v‖ : ℝ) : ℂ)).mono
      (hcont.aestronglyMeasurable.mul h₂.aestronglyMeasurable) (Eventually.of_forall fun f ↦ ?_)
    rw [norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right ((hb f).trans ?_) (norm_nonneg _)
    rw [Complex.norm_real]
    exact le_norm_self _
  have h3 : ∀ t, ∫ τ, 𝓕⁻ E τ * k (t - τ) = 𝓕⁻ (fun f ↦ 𝓕 k f * E f) t := fun t ↦ by
    rw [← integral_mul_fourierInv hk h₁, ← integral_sub_left_eq_self _ _ t]
    refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
    simp only [sub_sub_cancel]
    ring
  simp_rw [h3]
  rw [integral_norm_sq_fourierInv_eq g₁ g₂]
  simp_rw [norm_mul, mul_pow]

end InformationTheory
