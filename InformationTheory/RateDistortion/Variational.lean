module

public import InformationTheory.RateDistortion.GibbsSystem
public import InformationTheory.RateDistortion.Tauberian

/-! # The systems of least rate for a given fidelity

The rate for a fidelity `v` is the least mutual information `I(μ ⊗ₘ κ)` over the systems `κ` with
`∫ ρ d(μ ⊗ₘ κ) = v`. With a multiplier `s > 0` for the constraint, a system that minimizes the
Lagrangian `I(μ ⊗ₘ κ) + s ∫ ρ d(μ ⊗ₘ κ)` has the least rate among the systems of its fidelity.

**The form of a minimizer** (Berger 1971; Csiszár 1974). Let `κ` minimize the Lagrangian with a
finite value, and let `q = κ ∘ₘ μ` be its output law and `Z(x) = ∫ e^{-s ρ(x, y)} q(dy)`. Then
`κ(x, dy) = e^{-s ρ(x, y)} q(dy) / Z(x)`: for every system `κ'`,
`I(μ ⊗ₘ κ') + s ∫ ρ ≤ D(μ ⊗ₘ κ' ‖ μ × q) + s ∫ ρ = D(μ ⊗ₘ κ' ‖ μ ⊗ₘ κ_q) - ∫ log Z dμ`, with
`κ_q` the kernel of this form for `q`, so a minimizer equals `κ_q`. With `B = 1 / Z`, the joint law
has the density `B(x) e^{-s ρ(x, y)}` with respect to `μ × q`, and the second marginal being `q`,
`∫ B(x) e^{-s ρ(x, y)} μ(dx) = 1` for `q`-almost every `y`. Moving a little of the output law to a
point `y` does not decrease the value `-∫ log Z dμ` of the minimizer, which gives
`∫ B(x) e^{-s ρ(x, y)} μ(dx) ≤ 1` for every `y`, a lower Lebesgue integral: it converges at every
`y`. For a source of density `p` on `ℝⁿ`, the conditional law of `x` given `y` has the density
`p(x) B(x) e^{-s ρ(x, y)}`.

**A distance depending on the difference.** If `ρ(x, y) = r(x - y)` on `ℝⁿ`, with `r` continuous and
`k = e^{-s r}` bounded by `K (1 + ‖z‖)^{-(n+1)}` with a Fourier transform without zeros, and if the
output law charges every nonempty open set, then `B` is a constant `α` almost everywhere and the
conditional density of `x` given `y` is `α e^{-s r(x - y)}`. Proof: the bound
`∫ B(x) k(x - y) dx ≤ 1` for every `y` makes `B dx` translation bounded; then
`y ↦ ∫ B(x) k(x - y) dx` is continuous, equal to `1` on a set of full output measure, which is
dense, hence everywhere; so `∫ (B(x) - α) k(x - y) dx = 0` for every `y`, with `α = 1 / ∫ k`, and a
form of Wiener's Tauberian theorem (`ae_eq_zero_of_correlation_eq_zero`) gives `B = α` almost
everywhere.

## Main definitions

* `InformationTheory.rateLagrangian`

## Main statements

* `InformationTheory.rateLagrangian_eq_klDiv_add_gibbsValue`
* `InformationTheory.exists_gibbs_form_of_isMinOn`: any source law.
* `InformationTheory.rateLagrangian_gibbsSystem_le_of_dual`: the conditions are sufficient.
* `InformationTheory.exists_posterior_density_of_isMinOn`: a source with a density.
* `InformationTheory.posterior_density_eq_const_of_isMinOn`: a distance depending on the
  difference.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real

open scoped ENNReal

namespace InformationTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The Lagrangian `I(μ ⊗ₘ κ) + s ∫ ρ d(μ ⊗ₘ κ)` of the rate for the multiplier `s`, in
`[0, ∞]`. -/
noncomputable def rateLagrangian (μ : Measure α) (ρ : α → β → ℝ) (s : ℝ) (κ : Kernel α β) :
    ℝ≥0∞ :=
  mutualInfoMeasure (μ ⊗ₘ κ) + ENNReal.ofReal s * ∫⁻ z, ENNReal.ofReal (ρ z.1 z.2) ∂(μ ⊗ₘ κ)

section Gibbs

variable {μ : Measure α} [IsProbabilityMeasure μ] {ρ : α → β → ℝ} {s : ℝ}

/-- The Lagrangian of a system of output law `q` is `D(μ ⊗ₘ κ ‖ μ ⊗ₘ κ_q) + W(q)`. -/
theorem rateLagrangian_eq_klDiv_add_gibbsValue (hρ : Measurable (Function.uncurry ρ))
    (hρ₀ : ∀ x y, 0 ≤ ρ x y) (hs : 0 < s) (κ : Kernel α β) [IsMarkovKernel κ] :
    rateLagrangian μ ρ s κ =
      klDiv (μ ⊗ₘ κ) (μ ⊗ₘ gibbsSystem ρ s (κ ∘ₘ μ)) + gibbsValue μ ρ s (κ ∘ₘ μ) := by
  rw [← klDiv_add_lintegral_eq hρ hρ₀ hs (κ ∘ₘ μ) (P := μ ⊗ₘ κ) (Measure.fst_compProd _ _),
    rateLagrangian, mutualInfoMeasure, Measure.fst_compProd, Measure.snd_compProd]

/-- The Lagrangian of the system `κ_r` is at most `W(r)`. -/
theorem rateLagrangian_gibbsSystem_le (hρ : Measurable (Function.uncurry ρ))
    (hρ₀ : ∀ x y, 0 ≤ ρ x y) (hs : 0 < s) (r : Measure β) [IsProbabilityMeasure r] :
    rateLagrangian μ ρ s (gibbsSystem ρ s r) ≤ gibbsValue μ ρ s r := by
  have := isMarkovKernel_gibbsSystem hρ hρ₀ hs r
  have h := klDiv_add_lintegral_eq hρ hρ₀ hs r (P := μ ⊗ₘ gibbsSystem ρ s r)
    (Measure.fst_compProd _ _)
  rw [klDiv_self, zero_add] at h
  rw [← h, rateLagrangian]
  gcongr
  have := mutualInfoMeasure_le_klDiv_prod (μ ⊗ₘ gibbsSystem ρ s r) r
  rwa [Measure.fst_compProd] at this

/-- Moving a little of the probability `r` to a point `y`: with `u(x) = e^{-s ρ(x, y)} / Z_r(x)`,
for the law `r' = (r + τ δ_y) / (1 + τ)`, `W(r') + ∫ log (1 + τ u) dμ = W(r) + log (1 + τ)`. -/
theorem gibbsValue_add_dirac (hρ : Measurable (Function.uncurry ρ)) (hρ₀ : ∀ x y, 0 ≤ ρ x y)
    (hs : 0 < s) (r : Measure β) [IsProbabilityMeasure r] (y : β) {τ : ℝ} (hτ : 0 < τ) :
    ∃ r' : Measure β, IsProbabilityMeasure r' ∧ gibbsValue μ ρ s r' +
      ∫⁻ x, ENNReal.ofReal (log (1 + τ * ((gibbsNorm ρ s r x)⁻¹ * exp (-s * ρ x y)))) ∂μ =
        gibbsValue μ ρ s r + ENNReal.ofReal (log (1 + τ)) := by
  have h1τ : 0 < 1 + τ := by linarith
  refine ⟨ENNReal.ofReal (1 + τ)⁻¹ • (r + ENNReal.ofReal τ • Measure.dirac y), ⟨?_⟩, ?_⟩
  · rw [smul_apply, add_apply, smul_apply, measure_univ, measure_univ, smul_eq_mul, smul_eq_mul,
      mul_one, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hτ.le,
      ← ENNReal.ofReal_mul (inv_nonneg.2 h1τ.le), inv_mul_cancel₀ h1τ.ne']
  have hr' : IsProbabilityMeasure (ENNReal.ofReal (1 + τ)⁻¹ •
      (r + ENNReal.ofReal τ • Measure.dirac y)) := ⟨by
    rw [smul_apply, add_apply, smul_apply, measure_univ, measure_univ, smul_eq_mul, smul_eq_mul,
      mul_one, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hτ.le,
      ← ENNReal.ofReal_mul (inv_nonneg.2 h1τ.le), inv_mul_cancel₀ h1τ.ne']⟩
  set r' := ENNReal.ofReal (1 + τ)⁻¹ • (r + ENNReal.ofReal τ • Measure.dirac y) with hr'def
  have hZ := gibbsNorm_pos hρ hρ₀ hs r
  have hZ1 := gibbsNorm_le_one hρ hρ₀ hs r
  have hZm := measurable_gibbsNorm (s := s) hρ r
  have hEy : ∀ x, Measurable fun y ↦ exp (-s * ρ x y) := fun x ↦
    (measurable_exp_neg_mul hρ).comp measurable_prodMk_left
  have hEx : Measurable fun x ↦ exp (-s * ρ x y) :=
    (measurable_exp_neg_mul hρ).comp measurable_prodMk_right
  have hZr' : ∀ x, gibbsNorm ρ s r' x =
      (1 + τ)⁻¹ * (gibbsNorm ρ s r x + τ * exp (-s * ρ x y)) := fun x ↦ by
    have hi := integrable_exp_neg_mul hρ hρ₀ hs r x
    have hi' : Integrable (fun y ↦ exp (-s * ρ x y)) (ENNReal.ofReal τ • Measure.dirac y) :=
      (integrable_exp_neg_mul hρ hρ₀ hs (Measure.dirac y) x).smul_measure ENNReal.ofReal_ne_top
    simp only [gibbsNorm, hr'def]
    rw [integral_smul_measure, integral_add_measure hi hi', integral_smul_measure,
      integral_dirac' _ _ (hEy x).stronglyMeasurable, ENNReal.toReal_ofReal hτ.le,
      ENNReal.toReal_ofReal (inv_nonneg.2 h1τ.le)]
    simp only [smul_eq_mul]
  have hu : ∀ x, 0 < (gibbsNorm ρ s r x)⁻¹ * exp (-s * ρ x y) := fun x ↦
    mul_pos (inv_pos.2 (hZ x)) (exp_pos _)
  have hlog : ∀ x, -log (gibbsNorm ρ s r' x) +
      log (1 + τ * ((gibbsNorm ρ s r x)⁻¹ * exp (-s * ρ x y))) =
        -log (gibbsNorm ρ s r x) + log (1 + τ) := fun x ↦ by
    have h1 : gibbsNorm ρ s r' x = (1 + τ)⁻¹ * (gibbsNorm ρ s r x *
        (1 + τ * ((gibbsNorm ρ s r x)⁻¹ * exp (-s * ρ x y)))) := by
      rw [hZr']
      have := (hZ x).ne'
      field_simp
    have h2 : 0 < 1 + τ * ((gibbsNorm ρ s r x)⁻¹ * exp (-s * ρ x y)) := by
      have := mul_pos hτ (hu x); linarith
    rw [h1, log_mul (inv_pos.2 h1τ).ne' (mul_pos (hZ x) h2).ne', log_mul (hZ x).ne' h2.ne', log_inv]
    ring
  have hm1 : Measurable fun x ↦ ENNReal.ofReal (-log (gibbsNorm ρ s r' x)) :=
    (measurable_gibbsNorm hρ r').log.neg.ennreal_ofReal
  have hm2 : Measurable fun x ↦ ENNReal.ofReal (-log (gibbsNorm ρ s r x)) :=
    hZm.log.neg.ennreal_ofReal
  have h3 : ENNReal.ofReal (log (1 + τ)) = ∫⁻ _, ENNReal.ofReal (log (1 + τ)) ∂μ := by simp
  rw [gibbsValue, gibbsValue, h3, ← lintegral_add_left hm1, ← lintegral_add_left hm2]
  refine lintegral_congr fun x ↦ ?_
  rw [← ENNReal.ofReal_add (neg_nonneg.2 (log_nonpos (gibbsNorm_pos hρ hρ₀ hs r' x).le
      (gibbsNorm_le_one hρ hρ₀ hs r' x))) (log_nonneg (by
        have := mul_pos hτ (hu x); linarith)), hlog, ENNReal.ofReal_add
    (neg_nonneg.2 (log_nonpos (hZ x).le (hZ1 x))) (log_nonneg (by linarith))]

/-- **The conditions of a minimizer are sufficient.** Let `B` be a positive function with
`B(x) ∫ e^{-s ρ(x, y)} q(dy) = 1` for `μ`-almost every `x` and `∫ B(x) e^{-s ρ(x, y)} μ(dx) ≤ 1` for
every `y`. Then the system `κ_q` minimizes the Lagrangian. Proof: for every output law `q'`,
`-log Z_q + 1 ≤ -log Z_{q'} + B Z_{q'}`, and the average of `B Z_{q'}` is at most `1`. -/
theorem rateLagrangian_gibbsSystem_le_of_dual (hρ : Measurable (Function.uncurry ρ))
    (hρ₀ : ∀ x y, 0 ≤ ρ x y) (hs : 0 < s) (q : Measure β) [IsProbabilityMeasure q] {B : α → ℝ}
    (hB : Measurable B) (hB0 : ∀ x, 0 < B x) (h₁ : ∀ᵐ x ∂μ, B x * gibbsNorm ρ s q x = 1)
    (h₂ : ∀ y, ∫⁻ x, ENNReal.ofReal (B x * exp (-s * ρ x y)) ∂μ ≤ 1) (κ' : Kernel α β)
    [IsMarkovKernel κ'] :
    rateLagrangian μ ρ s (gibbsSystem ρ s q) ≤ rateLagrangian μ ρ s κ' := by
  set q' := κ' ∘ₘ μ with hq'
  have hq'p : IsProbabilityMeasure q' := by rw [hq']; infer_instance
  have hZ := gibbsNorm_pos hρ hρ₀ hs q
  have hZ' := gibbsNorm_pos hρ hρ₀ hs q'
  have hZm := measurable_gibbsNorm (s := s) hρ q
  have hZm' := measurable_gibbsNorm (s := s) hρ q'
  have hE : Measurable fun z : α × β ↦ ENNReal.ofReal (B z.1 * exp (-s * ρ z.1 z.2)) :=
    ((hB.comp measurable_fst).mul (measurable_exp_neg_mul hρ)).ennreal_ofReal
  -- the average of `B Z_{q'}`
  have hBZ : ∫⁻ x, ENNReal.ofReal (B x * gibbsNorm ρ s q' x) ∂μ ≤ 1 := by
    calc ∫⁻ x, ENNReal.ofReal (B x * gibbsNorm ρ s q' x) ∂μ
        = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (B x * exp (-s * ρ x y)) ∂q' ∂μ := by
          refine lintegral_congr fun x ↦ ?_
          rw [gibbsNorm, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
            ((integrable_exp_neg_mul hρ hρ₀ hs q' x).const_mul _)
            (Filter.Eventually.of_forall fun y ↦ mul_nonneg (hB0 x).le (exp_pos _).le)]
      _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (B x * exp (-s * ρ x y)) ∂μ ∂q' :=
          lintegral_lintegral_swap hE.aemeasurable
      _ ≤ ∫⁻ _, 1 ∂q' := lintegral_mono h₂
      _ = 1 := by simp
  have hW : gibbsValue μ ρ s q ≤ gibbsValue μ ρ s q' := by
    have hm : Measurable fun x ↦ ENNReal.ofReal (-log (gibbsNorm ρ s q x)) :=
      hZm.log.neg.ennreal_ofReal
    have hm' : Measurable fun x ↦ ENNReal.ofReal (-log (gibbsNorm ρ s q' x)) :=
      hZm'.log.neg.ennreal_ofReal
    have h3 : gibbsValue μ ρ s q + 1 ≤ gibbsValue μ ρ s q' + 1 := by
      calc gibbsValue μ ρ s q + 1
          = ∫⁻ x, (ENNReal.ofReal (-log (gibbsNorm ρ s q x)) + 1) ∂μ := by
            rw [lintegral_add_left hm, gibbsValue]; simp
        _ ≤ ∫⁻ x, (ENNReal.ofReal (-log (gibbsNorm ρ s q' x)) +
              ENNReal.ofReal (B x * gibbsNorm ρ s q' x)) ∂μ := by
            refine lintegral_mono_ae (h₁.mono fun x hx ↦ ?_)
            have h4 : 0 ≤ -log (gibbsNorm ρ s q x) :=
              neg_nonneg.2 (log_nonpos (hZ x).le (gibbsNorm_le_one hρ hρ₀ hs q x))
            have h5 : 0 ≤ -log (gibbsNorm ρ s q' x) :=
              neg_nonneg.2 (log_nonpos (hZ' x).le (gibbsNorm_le_one hρ hρ₀ hs q' x))
            have h6 : 0 < B x * gibbsNorm ρ s q' x := mul_pos (hB0 x) (hZ' x)
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add h4 zero_le_one,
              ← ENNReal.ofReal_add h5 h6.le]
            refine ENNReal.ofReal_le_ofReal ?_
            have h7 := log_le_sub_one_of_pos h6
            have h8 : log (B x) = -log (gibbsNorm ρ s q x) := by
              rw [← log_inv, ← eq_inv_of_mul_eq_one_left hx]
            rw [log_mul (hB0 x).ne' (hZ' x).ne', h8] at h7
            linarith
        _ ≤ gibbsValue μ ρ s q' + 1 := by
            rw [lintegral_add_left hm']
            exact add_le_add_right hBZ _
    exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).1 h3
  calc rateLagrangian μ ρ s (gibbsSystem ρ s q) ≤ gibbsValue μ ρ s q :=
        rateLagrangian_gibbsSystem_le hρ hρ₀ hs q
    _ ≤ gibbsValue μ ρ s q' := hW
    _ ≤ rateLagrangian μ ρ s κ' := by
        rw [rateLagrangian_eq_klDiv_add_gibbsValue hρ hρ₀ hs κ']
        exact le_add_self

end Gibbs

/-- The systems of least rate in terms of the normalization `Z_q` of the output law `q`: the joint
law has the density `e^{-s ρ(x, y)} / Z_q(x)` with respect to `μ × q`, whose integral over `x` is
`1` for `q`-almost every `y` and at most `1` for every `y`. -/
theorem compProd_eq_withDensity_gibbsDensity_of_isMinOn (μ : Measure α) [IsProbabilityMeasure μ]
    {ρ : α → β → ℝ} (hρ : Measurable (Function.uncurry ρ)) (hρ₀ : ∀ x y, 0 ≤ ρ x y) {s : ℝ}
    (hs : 0 < s) {κ : Kernel α β} [IsMarkovKernel κ]
    (hmin : ∀ κ' : Kernel α β, IsMarkovKernel κ' → rateLagrangian μ ρ s κ ≤ rateLagrangian μ ρ s κ')
    (hfin : rateLagrangian μ ρ s κ ≠ ⊤) :
    μ ⊗ₘ κ = (μ.prod (κ ∘ₘ μ)).withDensity (fun z ↦ gibbsDensity ρ s (κ ∘ₘ μ) z.1 z.2) ∧
      (∀ᵐ y ∂(κ ∘ₘ μ), ∫⁻ x, gibbsDensity ρ s (κ ∘ₘ μ) x y ∂μ = 1) ∧
      ∀ y, ∫⁻ x, gibbsDensity ρ s (κ ∘ₘ μ) x y ∂μ ≤ 1 := by
  set q := κ ∘ₘ μ with hq
  have hκq := isMarkovKernel_gibbsSystem hρ hρ₀ hs q
  have hZ := gibbsNorm_pos hρ hρ₀ hs q
  have hZm := measurable_gibbsNorm (s := s) hρ q
  -- the value of the minimizer is `W(q)`, and it is the system `κ_q`
  have hL := rateLagrangian_eq_klDiv_add_gibbsValue (μ := μ) hρ hρ₀ hs κ
  have hWle : gibbsValue μ ρ s q ≤ rateLagrangian μ ρ s κ := by rw [hL]; exact le_add_self
  have hWfin : gibbsValue μ ρ s q ≠ ⊤ := ne_top_of_le_ne_top hfin hWle
  have hminW : ∀ r : Measure β, IsProbabilityMeasure r →
      gibbsValue μ ρ s q ≤ gibbsValue μ ρ s r := fun r hr ↦
    hWle.trans ((hmin _ (isMarkovKernel_gibbsSystem hρ hρ₀ hs r)).trans
      (rateLagrangian_gibbsSystem_le hρ hρ₀ hs r))
  have hD : klDiv (μ ⊗ₘ κ) (μ ⊗ₘ gibbsSystem ρ s q) = 0 := by
    have h := (hmin _ hκq).trans (rateLagrangian_gibbsSystem_le (μ := μ) hρ hρ₀ hs q)
    rw [hL] at h
    exact le_antisymm (ENNReal.le_of_add_le_add_right hWfin (by rwa [zero_add])) zero_le
  have hP : μ ⊗ₘ κ = (μ.prod q).withDensity fun z ↦ gibbsDensity ρ s q z.1 z.2 := by
    rw [klDiv_eq_zero_iff.1 hD, compProd_gibbsSystem hρ hρ₀ hs]
  have hd : Measurable fun z : α × β ↦ gibbsDensity ρ s q z.1 z.2 := measurable_gibbsDensity hρ q
  refine ⟨hP, ?_, fun y ↦ ?_⟩
  · -- the second marginal
    have hdy : Measurable fun y ↦ ∫⁻ x, gibbsDensity ρ s q x y ∂μ := hd.lintegral_prod_left'
    have h1 : ∀ᵐ y ∂q, ∫⁻ x, gibbsDensity ρ s q x y ∂μ = 1 := by
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hdy measurable_const fun A hA _ ↦ ?_
      have h2 : q A = (μ ⊗ₘ κ) (Set.univ ×ˢ A) := by
        rw [hq, ← Measure.snd_compProd, Measure.snd_apply hA, Set.univ_prod]
      rw [setLIntegral_const, one_mul, h2, hP, withDensity_apply _ (MeasurableSet.univ.prod hA),
        ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod_symm _ hd.aemeasurable]
    exact h1
  · -- moving a little of the output law to `y`
    set u : α → ℝ := fun x ↦ (gibbsNorm ρ s q x)⁻¹ * exp (-s * ρ x y) with hu
    have hum : Measurable u :=
      hZm.inv.mul ((measurable_exp_neg_mul hρ).comp measurable_prodMk_right)
    have hu0 : ∀ x, 0 < u x := fun x ↦ mul_pos (inv_pos.2 (hZ x)) (exp_pos _)
    have hbound : ∀ k : ℕ, ∫⁻ x, ENNReal.ofReal (((k : ℝ) + 1) * log (1 + ((k : ℝ) + 1)⁻¹ * u x)) ∂μ
        ≤ 1 := fun k ↦ by
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hτ : 0 < ((k : ℝ) + 1)⁻¹ := inv_pos.2 hk
      obtain ⟨r', hr', h⟩ := gibbsValue_add_dirac (μ := μ) hρ hρ₀ hs q y hτ
      have h2 : ∫⁻ x, ENNReal.ofReal (log (1 + ((k : ℝ) + 1)⁻¹ * u x)) ∂μ ≤
          ENNReal.ofReal (log (1 + ((k : ℝ) + 1)⁻¹)) := by
        refine ENNReal.le_of_add_le_add_left hWfin ?_
        rw [← h]
        gcongr
        exact hminW r' hr'
      calc _ = ENNReal.ofReal ((k : ℝ) + 1) *
            ∫⁻ x, ENNReal.ofReal (log (1 + ((k : ℝ) + 1)⁻¹ * u x)) ∂μ := by
            rw [← lintegral_const_mul _ (by fun_prop)]
            exact lintegral_congr fun x ↦ ENNReal.ofReal_mul hk.le
        _ ≤ ENNReal.ofReal ((k : ℝ) + 1) * ENNReal.ofReal (((k : ℝ) + 1)⁻¹) := by
            gcongr
            refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
            have := log_le_sub_one_of_pos (show 0 < 1 + ((k : ℝ) + 1)⁻¹ by positivity)
            linarith
        _ = 1 := by rw [← ENNReal.ofReal_mul hk.le, mul_inv_cancel₀ hk.ne', ENNReal.ofReal_one]
    have hlim : ∀ x, Filter.Tendsto (fun k : ℕ ↦
        ENNReal.ofReal (((k : ℝ) + 1) * log (1 + ((k : ℝ) + 1)⁻¹ * u x))) Filter.atTop
        (nhds (ENNReal.ofReal (u x))) := fun x ↦ by
      refine ENNReal.tendsto_ofReal ?_
      have h1 := (Real.tendsto_mul_log_one_add_div_atTop (u x)).comp
        (Filter.tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)
      refine h1.congr fun k ↦ ?_
      simp only [Function.comp, div_eq_inv_mul]
    calc ∫⁻ x, gibbsDensity ρ s q x y ∂μ = ∫⁻ x, Filter.liminf (fun k : ℕ ↦
          ENNReal.ofReal (((k : ℝ) + 1) * log (1 + ((k : ℝ) + 1)⁻¹ * u x))) Filter.atTop ∂μ :=
          lintegral_congr fun x ↦ (hlim x).liminf_eq.symm
      _ ≤ Filter.liminf (fun k : ℕ ↦ ∫⁻ x,
          ENNReal.ofReal (((k : ℝ) + 1) * log (1 + ((k : ℝ) + 1)⁻¹ * u x)) ∂μ) Filter.atTop :=
          lintegral_liminf_le fun k ↦ by fun_prop
      _ ≤ 1 := by
          refine (Filter.liminf_le_liminf (Filter.Eventually.of_forall hbound)).trans_eq ?_
          exact Filter.liminf_const _

/-- **The form of the systems of least rate** (Berger 1971; Csiszár 1974). For a source law `μ`, a
measurable nonnegative distance `ρ` and a multiplier `s > 0`, let the Markov kernel `κ`, of output
law `q = κ ∘ₘ μ`, minimize the Lagrangian with a finite value. Then there is a measurable `B > 0`
(the reciprocal of `∫ e^{-s ρ(x, y)} q(dy)`) such that the joint law has the density
`B(x) e^{-s ρ(x, y)}` with respect to `μ × q`, `B(x) ∫ e^{-s ρ(x, y)} q(dy) = 1` for `μ`-almost
every `x`, `∫ B(x) e^{-s ρ(x, y)} μ(dx) = 1` for `q`-almost every `y`, and the integral, in
`[0, ∞]`, is at most `1` for every `y`. -/
theorem exists_gibbs_form_of_isMinOn (μ : Measure α) [IsProbabilityMeasure μ] {ρ : α → β → ℝ}
    (hρ : Measurable (Function.uncurry ρ)) (hρ₀ : ∀ x y, 0 ≤ ρ x y) {s : ℝ} (hs : 0 < s)
    {κ : Kernel α β} [IsMarkovKernel κ]
    (hmin : ∀ κ' : Kernel α β, IsMarkovKernel κ' → rateLagrangian μ ρ s κ ≤ rateLagrangian μ ρ s κ')
    (hfin : rateLagrangian μ ρ s κ ≠ ⊤) :
    ∃ B : α → ℝ, Measurable B ∧ (∀ x, 0 < B x) ∧
      μ ⊗ₘ κ = (μ.prod (κ ∘ₘ μ)).withDensity
        (fun z ↦ ENNReal.ofReal (B z.1 * exp (-s * ρ z.1 z.2))) ∧
      (∀ᵐ x ∂μ, B x * ∫ y, exp (-s * ρ x y) ∂(κ ∘ₘ μ) = 1) ∧
      (∀ᵐ y ∂(κ ∘ₘ μ), ∫ x, B x * exp (-s * ρ x y) ∂μ = 1) ∧
      ∀ y, ∫⁻ x, ENNReal.ofReal (B x * exp (-s * ρ x y)) ∂μ ≤ 1 := by
  obtain ⟨hP, h1, h2⟩ := compProd_eq_withDensity_gibbsDensity_of_isMinOn μ hρ hρ₀ hs hmin hfin
  set q := κ ∘ₘ μ with hq
  have hZ := gibbsNorm_pos hρ hρ₀ hs q
  have hZm := measurable_gibbsNorm (s := s) hρ q
  have hreal : ∀ y, ∫ x, (gibbsNorm ρ s q x)⁻¹ * exp (-s * ρ x y) ∂μ =
      (∫⁻ x, gibbsDensity ρ s q x y ∂μ).toReal := fun y ↦
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun x ↦ mul_nonneg (inv_nonneg.2 (hZ x).le) (exp_pos _).le)
      (hZm.inv.mul ((measurable_exp_neg_mul hρ).comp measurable_prodMk_right)).aestronglyMeasurable
  refine ⟨fun x ↦ (gibbsNorm ρ s q x)⁻¹, hZm.inv, fun x ↦ inv_pos.2 (hZ x), hP,
    Filter.Eventually.of_forall fun x ↦ inv_mul_cancel₀ (hZ x).ne', ?_, h2⟩
  filter_upwards [h1] with y hy
  rw [hreal, hy, ENNReal.toReal_one]

/-- **The form of the systems of least rate, for a source with a density.** For a source of density
`p` on `ℝⁿ`, a measurable nonnegative distance `ρ`, and a multiplier `s > 0`, let the Markov kernel
`κ`, of output law `q`, minimize the Lagrangian with a finite value. Then there is a measurable
`B ≥ 0` such that the joint law of `(x, y)` has the density `B(x) e^{-s ρ(x, y)}` with respect to
`dx q(dy)`, the conditional density of `x` given `y` being `B(x) e^{-s ρ(x, y)}`;
`B(x) ∫ e^{-s ρ(x, y)} q(dy) = p(x)` for almost every `x`; and
`∫ B(x) e^{-s ρ(x, y)} dx = 1` for `q`-almost every `y`, the integral, in `[0, ∞]`, being at most
`1` for every `y`. It follows from `exists_gibbs_form_of_isMinOn`, with `p` times the reciprocal of
`∫ e^{-s ρ(x, y)} q(dy)`. -/
theorem exists_posterior_density_of_isMinOn {n : ℕ} {p : (Fin n → ℝ) → ℝ}
    (hp : IsProbDensity p) {ρ : (Fin n → ℝ) → β → ℝ} (hρ : Measurable (Function.uncurry ρ))
    (hρ₀ : ∀ x y, 0 ≤ ρ x y) {s : ℝ} (hs : 0 < s) {κ : Kernel (Fin n → ℝ) β} [IsMarkovKernel κ]
    (hmin : ∀ κ' : Kernel (Fin n → ℝ) β, IsMarkovKernel κ' →
      rateLagrangian (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) ρ s κ ≤
        rateLagrangian (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) ρ s κ')
    (hfin : rateLagrangian (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) ρ s κ ≠ ⊤) :
    ∃ B : (Fin n → ℝ) → ℝ, Measurable B ∧ (∀ x, 0 ≤ B x) ∧
      (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) ⊗ₘ κ =
        (volume.prod (κ ∘ₘ volume.withDensity fun x ↦ ENNReal.ofReal (p x))).withDensity
          (fun z ↦ ENNReal.ofReal (B z.1 * exp (-s * ρ z.1 z.2))) ∧
      (∀ᵐ x, B x * ∫ y, exp (-s * ρ x y)
        ∂(κ ∘ₘ volume.withDensity fun x ↦ ENNReal.ofReal (p x)) = p x) ∧
      (∀ᵐ y ∂(κ ∘ₘ volume.withDensity fun x ↦ ENNReal.ofReal (p x)),
        ∫ x, B x * exp (-s * ρ x y) = 1) ∧
      ∀ y, ∫⁻ x, ENNReal.ofReal (B x * exp (-s * ρ x y)) ≤ 1 := by
  set μ : Measure (Fin n → ℝ) := volume.withDensity fun x ↦ ENNReal.ofReal (p x) with hμ
  have hμp : IsProbabilityMeasure μ := hp.isProbabilityMeasure_withDensity
  obtain ⟨B, hBm, hB0, hP, hBq, hBy, hBy'⟩ := exists_gibbs_form_of_isMinOn μ hρ hρ₀ hs hmin hfin
  obtain ⟨p₀, hp₀m, hp₀, hpp₀⟩ := hp.exists_measurable
  have hμ₀ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (p₀ x) :=
    withDensity_congr_ae (hpp₀.mono fun x hx ↦ by simp only [hx])
  set q := κ ∘ₘ μ with hq
  have hint : ∀ y, ∫ x, B x * exp (-s * ρ x y) ∂μ = ∫ x, p₀ x * B x * exp (-s * ρ x y) := fun y ↦ by
    rw [hμ₀, integral_withDensity_ofReal hp₀m.aemeasurable hp₀.1]
    simp only [mul_assoc]
  have hint' : ∀ y, ∫⁻ x, ENNReal.ofReal (B x * exp (-s * ρ x y)) ∂μ =
      ∫⁻ x, ENNReal.ofReal (p₀ x * B x * exp (-s * ρ x y)) := fun y ↦ by
    have hm : Measurable fun x ↦ ENNReal.ofReal (B x * exp (-s * ρ x y)) :=
      (hBm.mul ((measurable_exp_neg_mul hρ).comp measurable_prodMk_right)).ennreal_ofReal
    rw [hμ₀, lintegral_withDensity_eq_lintegral_mul _ hp₀m.ennreal_ofReal hm]
    refine lintegral_congr fun x ↦ ?_
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hp₀.1 x), mul_assoc]
  refine ⟨fun x ↦ p₀ x * B x, hp₀m.mul hBm, fun x ↦ mul_nonneg (hp₀.1 x) (hB0 x).le, ?_, ?_, ?_,
    fun y ↦ (hint' y).symm.trans_le (hBy' y)⟩
  · have h1 : μ.prod q = (volume.prod q).withDensity fun z ↦ ENNReal.ofReal (p₀ z.1) := by
      rw [hμ₀, prod_withDensity_left hp₀m.ennreal_ofReal]
    have hm1 : Measurable fun z : (Fin n → ℝ) × β ↦ ENNReal.ofReal (p₀ z.1) :=
      (hp₀m.comp measurable_fst).ennreal_ofReal
    have hm2 : Measurable fun z : (Fin n → ℝ) × β ↦
        ENNReal.ofReal (B z.1 * exp (-s * ρ z.1 z.2)) :=
      ((hBm.comp measurable_fst).mul (measurable_exp_neg_mul hρ)).ennreal_ofReal
    rw [hP, h1, ← withDensity_mul _ hm1 hm2]
    congr 1
    funext z
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hp₀.1 _), mul_assoc]
  · rw [hμ₀, ae_withDensity_iff hp₀m.ennreal_ofReal] at hBq
    filter_upwards [hBq, hpp₀] with x hx hx0
    rw [hx0, mul_assoc]
    rcases (hp₀.1 x).eq_or_lt with h | h
    · rw [← h, zero_mul]
    · rw [hx (ENNReal.ofReal_pos.2 h).ne', mul_one]
  · exact hBy.mono fun y hy ↦ (hint y).symm.trans hy

/-- **The systems of least rate for a distance depending on the difference.** For a source of
density `p` on `ℝⁿ` and the distance `ρ(x, y) = r(x - y)`, with `r` continuous and nonnegative and
the kernel `k = e^{-s r}` bounded by `K (1 + ‖z‖)^{-(n+1)}` with a Fourier transform without zeros,
let the Markov kernel `κ` minimize the Lagrangian with a finite value, its output law charging every
nonempty open set. Then there is `α > 0` such that every measurable `B ≥ 0` giving the joint law the
density `B(x) e^{-s r(x - y)}` with respect to `dx q(dy)` is `α` almost everywhere, and the joint
law has the density `α e^{-s r(x - y)}`: the conditional density of `x` given `y` is
`α e^{-s r(x - y)}`. -/
theorem posterior_density_eq_const_of_isMinOn {n : ℕ} {p : (Fin n → ℝ) → ℝ}
    (hp : IsProbDensity p) {r : (Fin n → ℝ) → ℝ} (hr : Continuous r) (hr₀ : ∀ z, 0 ≤ r z)
    {s : ℝ} (hs : 0 < s)
    (hdecay : ∃ K, ∀ z, exp (-s * r z) ≤ K * (1 + ‖z‖) ^ (-((n : ℝ) + 1)))
    (hfourier : ∀ ξ : Fin n → ℝ,
      ∫ z, (exp (-s * r z) : ℂ) * Complex.exp (-(2 * π * Complex.I * ∑ i, (ξ i : ℂ) * z i)) ≠ 0)
    {κ : Kernel (Fin n → ℝ) (Fin n → ℝ)} [IsMarkovKernel κ]
    (hmin : ∀ κ' : Kernel (Fin n → ℝ) (Fin n → ℝ), IsMarkovKernel κ' →
      rateLagrangian (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) (fun x y ↦ r (x - y)) s κ ≤
        rateLagrangian (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) (fun x y ↦ r (x - y)) s
          κ')
    (hfin : rateLagrangian (volume.withDensity fun x ↦ ENNReal.ofReal (p x))
      (fun x y ↦ r (x - y)) s κ ≠ ⊤)
    (hsupp : ∀ U : Set (Fin n → ℝ), IsOpen U → U.Nonempty →
      0 < (κ ∘ₘ volume.withDensity fun x ↦ ENNReal.ofReal (p x)) U) :
    ∃ α > 0,
      (∀ B : (Fin n → ℝ) → ℝ, Measurable B → (∀ x, 0 ≤ B x) →
        (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) ⊗ₘ κ =
          (volume.prod (κ ∘ₘ volume.withDensity fun x ↦ ENNReal.ofReal (p x))).withDensity
            (fun z ↦ ENNReal.ofReal (B z.1 * exp (-s * r (z.1 - z.2)))) →
        ∀ᵐ x, B x = α) ∧
      (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) ⊗ₘ κ =
        (volume.prod (κ ∘ₘ volume.withDensity fun x ↦ ENNReal.ofReal (p x))).withDensity
          (fun z ↦ ENNReal.ofReal (α * exp (-s * r (z.1 - z.2)))) := by
  set μ : Measure (Fin n → ℝ) := volume.withDensity fun x ↦ ENNReal.ofReal (p x) with hμ
  have hμp : IsProbabilityMeasure μ := hp.isProbabilityMeasure_withDensity
  set ρ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun x y ↦ r (x - y) with hρdef
  have hρ : Measurable (Function.uncurry ρ) :=
    hr.measurable.comp (measurable_fst.sub measurable_snd)
  have hρ₀ : ∀ x y, 0 ≤ ρ x y := fun x y ↦ hr₀ _
  obtain ⟨hP, h1, h2⟩ := compProd_eq_withDensity_gibbsDensity_of_isMinOn μ hρ hρ₀ hs hmin hfin
  obtain ⟨p₀, hp₀m, hp₀, hpp₀⟩ := hp.exists_measurable
  have hμ₀ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (p₀ x) :=
    withDensity_congr_ae (hpp₀.mono fun x hx ↦ by simp only [hx])
  set q := κ ∘ₘ μ with hq
  have hqp : IsProbabilityMeasure q := by rw [hq]; infer_instance
  have hZ := gibbsNorm_pos hρ hρ₀ hs q
  have hZm := measurable_gibbsNorm (s := s) hρ q
  -- the kernel, and the function `B` of the minimizer
  set k : (Fin n → ℝ) → ℝ := fun z ↦ exp (-s * r z) with hk
  have hkc : Continuous k := by fun_prop
  have hk0 : ∀ z, 0 < k z := fun z ↦ exp_pos _
  set B₀ : (Fin n → ℝ) → ℝ := fun x ↦ p₀ x * (gibbsNorm ρ s q x)⁻¹ with hB₀
  have hB₀m : Measurable B₀ := hp₀m.mul hZm.inv
  have hB₀0 : ∀ x, 0 ≤ B₀ x := fun x ↦ mul_nonneg (hp₀.1 x) (inv_nonneg.2 (hZ x).le)
  have hd : ∀ x y, ENNReal.ofReal (p₀ x) * gibbsDensity ρ s q x y =
      ENNReal.ofReal (B₀ x) * ENNReal.ofReal (k (x - y)) := fun x y ↦ by
    rw [gibbsDensity, ← ENNReal.ofReal_mul (hp₀.1 x), ← ENNReal.ofReal_mul (hB₀0 x), ← mul_assoc]
  have hd' : ∀ y, ∫⁻ x, gibbsDensity ρ s q x y ∂μ =
      ∫⁻ x, ENNReal.ofReal (B₀ x) * ENNReal.ofReal (k (x - y)) := fun y ↦ by
    have hm : Measurable fun x ↦ gibbsDensity ρ s q x y :=
      (measurable_gibbsDensity hρ q).comp measurable_prodMk_right
    rw [hμ₀, lintegral_withDensity_eq_lintegral_mul _ hp₀m.ennreal_ofReal hm]
    exact lintegral_congr fun x ↦ hd x y
  simp only [hd'] at h1 h2
  have hP₀ : μ ⊗ₘ κ = (volume.prod q).withDensity
      (fun z ↦ ENNReal.ofReal (B₀ z.1 * exp (-s * r (z.1 - z.2)))) := by
    have h3 : μ.prod q = (volume.prod q).withDensity fun z ↦ ENNReal.ofReal (p₀ z.1) := by
      rw [hμ₀, prod_withDensity_left hp₀m.ennreal_ofReal]
    have hm1 : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ ENNReal.ofReal (p₀ z.1) :=
      (hp₀m.comp measurable_fst).ennreal_ofReal
    have hm2 : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ gibbsDensity ρ s q z.1 z.2 :=
      measurable_gibbsDensity hρ q
    rw [hP, h3, ← withDensity_mul _ hm1 hm2]
    congr 1
    funext z
    exact (hd z.1 z.2).trans (ENNReal.ofReal_mul (hB₀0 _)).symm
  -- `B dx` is translation bounded
  obtain ⟨m, hm0, hm⟩ : ∃ m > 0, ∀ v : Fin n → ℝ, ‖v‖ ≤ 1 → m ≤ k v := by
    obtain ⟨v₀, -, h⟩ := (isCompact_closedBall (0 : Fin n → ℝ) 1).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hkc.continuousOn
    exact ⟨k v₀, hk0 _, fun v hv ↦ h (by simpa using hv)⟩
  have hkw : ∃ K, 0 ≤ K ∧ ∀ z, k z ≤ K * polyWeight z := by
    obtain ⟨K, hK⟩ := hdecay
    refine ⟨max K 0, le_max_right _ _, fun z ↦ (hK z).trans ?_⟩
    have h3 : (1 + ‖z‖) ^ (-((n : ℝ) + 1)) = polyWeight z := by simp [polyWeight]
    rw [h3]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (polyWeight_pos z).le
  obtain ⟨K, hK0, hK⟩ := hkw
  obtain ⟨C, hC, hBw⟩ := exists_lintegral_mul_polyWeight_le (μ := volume)
    (b := fun x ↦ ENNReal.ofReal (B₀ x)) (κ := fun x ↦ ENNReal.ofReal (k x))
    hB₀m.ennreal_ofReal hkc.measurable.ennreal_ofReal (ENNReal.ofReal_pos.2 hm0).ne'
    ENNReal.ofReal_ne_top (fun v hv ↦ ENNReal.ofReal_le_ofReal (hm v hv)) h2
  have hwm : Measurable (polyWeight : (Fin n → ℝ) → ℝ) := continuous_polyWeight.measurable
  have hBwi : ∀ y, Integrable fun x ↦ B₀ x * polyWeight (x - y) := fun y ↦ by
    refine ⟨(hB₀m.mul (hwm.comp (measurable_id.sub_const y))).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x ↦
      mul_nonneg (hB₀0 x) (polyWeight_pos _).le)]
    simp only [ENNReal.ofReal_mul (hB₀0 _)]
    exact (hBw y).trans_lt hC.lt_top
  have hki : Integrable k :=
    (integrable_polyWeight.const_mul K).mono' hkc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ by rw [Real.norm_of_nonneg (hk0 z).le]; exact hK z)
  have hBki : ∀ y, Integrable fun x ↦ B₀ x * k (x - y) := fun y ↦ by
    refine ⟨(hB₀m.mul (hkc.measurable.comp (measurable_id.sub_const y))).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x ↦
      mul_nonneg (hB₀0 x) (hk0 _).le)]
    simp only [ENNReal.ofReal_mul (hB₀0 _)]
    exact (h2 y).trans_lt ENNReal.one_lt_top
  -- the normalization holds at every `y`, by continuity
  have hcont : Continuous fun y ↦ ∫ x, B₀ x * k (x - y) := by
    rw [continuous_iff_continuousAt]
    intro y₀
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ K * 2 ^ ((n : ℝ) + 1) * (B₀ x * polyWeight (x - y₀)))
      (Filter.Eventually.of_forall fun y ↦ (hBki y).aestronglyMeasurable) ?_
      ((hBwi y₀).const_mul _) (Filter.Eventually.of_forall fun x ↦ ?_)
    · filter_upwards [Metric.closedBall_mem_nhds y₀ one_pos] with y hy
      refine Filter.Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (hB₀0 x) (hk0 _).le)]
      have h3 := polyWeight_le (x - y) (y₀ - y)
      rw [show x - y - (y₀ - y) = x - y₀ by abel] at h3
      have h4 : ‖y₀ - y‖ ≤ 1 := by rw [norm_sub_rev]; exact mem_closedBall_iff_norm.1 hy
      have h5 : (1 + ‖y₀ - y‖) ^ ((Module.finrank ℝ (Fin n → ℝ) : ℝ) + 1) ≤ 2 ^ ((n : ℝ) + 1) := by
        rw [Module.finrank_fin_fun]
        gcongr
        linarith
      calc B₀ x * k (x - y) ≤ B₀ x * (K * (2 ^ ((n : ℝ) + 1) * polyWeight (x - y₀))) := by
            refine mul_le_mul_of_nonneg_left ((hK _).trans (mul_le_mul_of_nonneg_left (h3.trans
              (mul_le_mul_of_nonneg_right h5 (polyWeight_pos _).le)) hK0)) (hB₀0 x)
        _ = _ := by ring
    · exact (continuous_const.mul (hkc.comp (continuous_const.sub continuous_id))).tendsto y₀
  have hreal : ∀ y, ∫ x, B₀ x * k (x - y) =
      (∫⁻ x, ENNReal.ofReal (B₀ x) * ENNReal.ofReal (k (x - y))).toReal := fun y ↦ by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x ↦
      mul_nonneg (hB₀0 x) (hk0 _).le) (hBki y).aestronglyMeasurable]
    simp only [ENNReal.ofReal_mul (hB₀0 _)]
  have hone : ∀ y, ∫ x, B₀ x * k (x - y) = 1 := by
    by_contra! h
    obtain ⟨y, hy⟩ := h
    have hU : IsOpen {y | ∫ x, B₀ x * k (x - y) ≠ 1} := isOpen_ne_fun hcont continuous_const
    refine (hsupp _ hU ⟨y, hy⟩).ne' ?_
    have h3 : ∀ᵐ y ∂q, ∫ x, B₀ x * k (x - y) = 1 := by
      filter_upwards [h1] with y hy
      rw [hreal, hy, ENNReal.toReal_one]
    exact h3
  -- the constant
  have hkpos : 0 < ∫ z, k z := by
    rw [integral_pos_iff_support_of_nonneg (fun z ↦ (hk0 z).le) hki]
    have : Function.support k = Set.univ := Set.eq_univ_of_forall fun z ↦ (hk0 z).ne'
    rw [this]
    exact Measure.measure_univ_pos.2 (NeZero.ne _)
  set α := (∫ z, k z)⁻¹ with hα
  have hα0 : 0 < α := inv_pos.2 hkpos
  have hBα : ∀ᵐ x, B₀ x = α := by
    -- on the euclidean space
    have hmp : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ)) :=
      PiLp.volume_preserving_ofLp (Fin n)
    set D : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ B₀ x.ofLp - α with hD
    set k' : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ (k x.ofLp : ℂ) with hk'
    have hDm : Measurable D := (hB₀m.comp hmp.measurable).sub_const α
    have hk'm : Measurable k' := Complex.measurable_ofReal.comp (hkc.measurable.comp hmp.measurable)
    have hwle : ∀ x : EuclideanSpace ℝ (Fin n), polyWeight x ≤ polyWeight x.ofLp := fun x ↦ by
      have h3 : ‖x.ofLp‖ ≤ ‖x‖ := by
        refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_
        exact PiLp.norm_apply_le x i
      have h4 : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
      rw [polyWeight, polyWeight, h4, Module.finrank_fin_fun]
      rw [rpow_neg (by positivity), rpow_neg (by positivity)]
      gcongr
    have hDle : ∀ x : EuclideanSpace ℝ (Fin n),
        ‖D x‖ₑ ≤ ENNReal.ofReal (B₀ x.ofLp) + ENNReal.ofReal α := fun x ↦ by
      rw [← ofReal_norm, ← ENNReal.ofReal_add (hB₀0 _) hα0.le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> simp only [hD] <;> linarith [hB₀0 x.ofLp]
    -- a common bound for two kernels
    have hbd : ∀ (g : (Fin n → ℝ) → ℝ), Measurable g → ∀ (C₁ : ℝ≥0∞),
        (∀ z, ∫⁻ x, ENNReal.ofReal (B₀ x) * ENNReal.ofReal (g (x - z)) ≤ C₁) →
        ∀ z : EuclideanSpace ℝ (Fin n),
        ∫⁻ x : EuclideanSpace ℝ (Fin n), ‖D x‖ₑ * ENNReal.ofReal (g (x - z).ofLp) ≤
          C₁ + ENNReal.ofReal α * ∫⁻ x, ENNReal.ofReal (g x) := by
      intro g hg C₁ hC₁ z
      have hgz : Measurable fun x ↦ ENNReal.ofReal (g (x - z.ofLp)) :=
        (hg.comp (measurable_id.sub_const _)).ennreal_ofReal
      calc ∫⁻ x : EuclideanSpace ℝ (Fin n), ‖D x‖ₑ * ENNReal.ofReal (g (x - z).ofLp)
          ≤ ∫⁻ x : EuclideanSpace ℝ (Fin n), (fun y : Fin n → ℝ ↦
              (ENNReal.ofReal (B₀ y) + ENNReal.ofReal α) *
                ENNReal.ofReal (g (y - z.ofLp))) x.ofLp :=
            lintegral_mono fun x ↦ mul_le_mul_left (hDle x) _
        _ = ∫⁻ y : Fin n → ℝ, (ENNReal.ofReal (B₀ y) + ENNReal.ofReal α) *
              ENNReal.ofReal (g (y - z.ofLp)) :=
            hmp.lintegral_comp ((hB₀m.ennreal_ofReal.add_const _).mul hgz)
        _ = (∫⁻ y, ENNReal.ofReal (B₀ y) * ENNReal.ofReal (g (y - z.ofLp))) +
              ENNReal.ofReal α * ∫⁻ y, ENNReal.ofReal (g (y - z.ofLp)) := by
            simp only [add_mul]
            have hm3 : Measurable fun y ↦
                ENNReal.ofReal (B₀ y) * ENNReal.ofReal (g (y - z.ofLp)) :=
              hB₀m.ennreal_ofReal.mul hgz
            rw [lintegral_add_left hm3, lintegral_const_mul _ hgz]
        _ ≤ _ := by
            rw [lintegral_sub_right_eq_self (fun y ↦ ENNReal.ofReal (g y)) z.ofLp]
            gcongr
            exact hC₁ _
    have hI1 : ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (polyWeight x) ≠ ⊤ :=
      integrable_polyWeight.lintegral_lt_top.ne
    have hI2 : ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (k x) ≠ ⊤ := hki.lintegral_lt_top.ne
    set C₁ := C + ENNReal.ofReal α * ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (polyWeight x) with hC₁
    set C₂ := 1 + ENNReal.ofReal α * ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (k x) with hC₂
    have hC₁₂ : C₁ + C₂ ≠ ⊤ := ENNReal.add_ne_top.2
      ⟨ENNReal.add_ne_top.2 ⟨hC, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI1⟩,
        ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI2⟩⟩
    have hae : ∀ᵐ x : EuclideanSpace ℝ (Fin n), D x = 0 := by
      refine ae_eq_zero_of_correlation_eq_zero (k := k') hDm hC₁₂ (fun z ↦ ?_) ?_ hk'm (fun z ↦ ?_)
        (fun z ↦ ?_) fun ξ ↦ ?_
      · refine le_trans (lintegral_mono fun x ↦ ?_) ((hbd _ hwm C hBw z).trans le_self_add)
        gcongr
        exact hwle _
      · exact (hmp.integrable_comp_of_integrable hki).ofReal
      · refine le_trans (le_of_eq (lintegral_congr fun x ↦ ?_))
          ((hbd _ hkc.measurable 1 h2 z).trans le_add_self)
        rw [hk', ← ofReal_norm ((k (x - z).ofLp : ℝ) : ℂ), Complex.norm_real,
          Real.norm_of_nonneg (hk0 _).le]
      · have h3 : correlation D k' z =
            ((∫ x : EuclideanSpace ℝ (Fin n),
              (fun y : Fin n → ℝ ↦ (B₀ y - α) * k (y - z.ofLp)) x.ofLp : ℝ) : ℂ) := by
          rw [correlation]
          refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_))
            integral_complex_ofReal
          have h6 : (x - z).ofLp = x.ofLp - z.ofLp := rfl
          simp only [hD, hk', h6]
          push_cast
          ring
        have hme : MeasurableEmbedding (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ)) :=
          (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding
        rw [h3, hmp.integral_comp hme fun y : Fin n → ℝ ↦ (B₀ y - α) * k (y - z.ofLp)]
        simp only [sub_mul]
        rw [integral_sub (hBki _) ((hki.comp_sub_right _).const_mul α), hone, integral_const_mul,
          integral_sub_right_eq_self (fun y ↦ k y), hα, inv_mul_cancel₀ hkpos.ne', sub_self,
          Complex.ofReal_zero]
      · have hme : MeasurableEmbedding (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ)) :=
          (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding
        have h3 := hfourier ξ.ofLp
        rw [← hmp.integral_comp hme fun z : Fin n → ℝ ↦ (exp (-s * r z) : ℂ) *
          Complex.exp (-(2 * π * Complex.I * ∑ i, (ξ.ofLp i : ℂ) * z i))] at h3
        rw [Real.fourier_eq']
        refine fun h ↦ h3 (Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)) h)
        simp only [hk', smul_eq_mul, hk]
        rw [mul_comm]
        congr 1
        · congr 1
          rw [PiLp.inner_apply]
          simp only [RCLike.inner_apply, conj_trivial]
          push_cast
          ring
    have h4 := hmp.quasiMeasurePreserving
    have h5 : ∀ᵐ y : Fin n → ℝ, B₀ y - α = 0 := by
      rw [← hmp.map_eq, ae_map_iff hmp.measurable.aemeasurable
        (measurableSet_eq_fun (hB₀m.sub_const α) measurable_const)]
      exact hae
    exact h5.mono fun y hy ↦ sub_eq_zero.1 hy
  have hm₀ : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ k (z.1 - z.2) :=
    hkc.measurable.comp (measurable_fst.sub measurable_snd)
  refine ⟨α, hα0, fun B hB hB0 hPB ↦ ?_, ?_⟩
  · rw [hP₀] at hPB
    have hfinP : ∫⁻ z, ENNReal.ofReal (B₀ z.1 * exp (-s * r (z.1 - z.2))) ∂(volume.prod q) ≠ ⊤ := by
      have h3 : (μ ⊗ₘ κ) Set.univ = 1 := measure_univ
      rw [hP₀, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h3
      rw [h3]; exact ENNReal.one_ne_top
    have h3 := (withDensity_eq_iff
      (((hB₀m.comp measurable_fst).mul hm₀).ennreal_ofReal.aemeasurable)
      (((hB.comp measurable_fst).mul hm₀).ennreal_ofReal.aemeasurable) hfinP).1 hPB
    have h4 := Measure.ae_ae_of_ae_prod h3
    filter_upwards [h4, hBα] with x hx hx'
    obtain ⟨y, hy⟩ := hx.exists
    have h5 : (ENNReal.ofReal (B₀ x * k (x - y))).toReal =
        (ENNReal.ofReal (B x * k (x - y))).toReal := congrArg ENNReal.toReal hy
    rw [ENNReal.toReal_ofReal (mul_nonneg (hB₀0 x) (exp_pos _).le),
      ENNReal.toReal_ofReal (mul_nonneg (hB0 x) (exp_pos _).le)] at h5
    rw [← hx']
    exact (mul_right_cancel₀ (exp_pos _).ne' h5).symm
  · rw [hP₀]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hBα] with z hz
    rw [hz]

end InformationTheory
