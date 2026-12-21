module

public import InformationTheory.Ensembles.FiniteFilter
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Entropy bounds by bounded continuous functions

Two facts about bounds of the form `∫ f dμ₁ ≤ c` for all bounded functions `f` with
`∫ e^f dμ₂ ≤ 1` (the variational form of a bound of the relative entropy).

* If the bound holds for the bounded continuous `f`, it holds for `f = log u`, for every measurable
  `u ≥ 0` with `∫ u dμ₂ ≤ 1` and `log u` integrable (`integral_log_le_of_forall_continuous`).
* For a bounded continuous `f`, the expectation of `-log (γ e^f)` at a block of samples, `γ` the
  standard Gaussian density, is continuous for the convergence of the samples in `L²`
  (`tendsto_integral_gaussCost`).

## Main statements

* `InformationTheory.integral_log_le_of_forall_continuous`
* `InformationTheory.tendsto_integral_gaussCost`
-/

@[expose] public section

open MeasureTheory Real Filter Topology
open scoped BoundedContinuousFunction ENNReal

namespace InformationTheory

section Duality

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
  {μ₁ μ₂ : Measure E} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]

private theorem abs_exp_sub_exp_le {a b C : ℝ} (ha : a ≤ C) (hb : b ≤ C) :
    |exp a - exp b| ≤ exp C * |a - b| := by
  have key : ∀ {a b : ℝ}, a ≤ C → b ≤ a → exp a - exp b ≤ exp C * (a - b) := by
    intro a b ha hab
    have h1 := add_one_le_exp (b - a)
    have h2 : exp b = exp a * exp (b - a) := by rw [← exp_add]; congr 1; ring
    rw [h2]
    have h3 : exp a ≤ exp C := exp_le_exp.2 ha
    have h4 := exp_pos a
    nlinarith [mul_le_mul_of_nonneg_right h3 (sub_nonneg.2 hab)]
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 (exp_le_exp.2 h)), abs_of_nonneg (sub_nonneg.2 h)]
    exact key ha h
  · rw [abs_sub_comm, abs_sub_comm a, abs_of_nonneg (sub_nonneg.2 (exp_le_exp.2 h)),
      abs_of_nonneg (sub_nonneg.2 h)]
    exact key hb h

/-- If `∫ f dμ₁ ≤ c` for all bounded continuous `f` with `∫ e^f dμ₂ ≤ 1`, then
`∫ f dμ₁ ≤ c + log ∫ e^f dμ₂` for all bounded measurable `f`. -/
theorem integral_le_add_log_of_forall_continuous {c : ℝ}
    (h : ∀ f : E →ᵇ ℝ, ∫ x, exp (f x) ∂μ₂ ≤ 1 → ∫ x, f x ∂μ₁ ≤ c) {f : E → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) : ∫ x, f x ∂μ₁ ≤ c + log (∫ x, exp (f x) ∂μ₂) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (Classical.choice μ₁.nonempty_of_neZero))
  have hbi : ∀ (ν : Measure E) [IsProbabilityMeasure ν] (g : E → ℝ), Measurable g →
      (∀ x, |g x| ≤ C) → Integrable g ν ∧ Integrable (fun x ↦ exp (g x)) ν := by
    intro ν _ g hg hgC
    refine ⟨Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ hgC),
      Integrable.of_bound (measurable_exp.comp hg).aestronglyMeasurable (exp C)
        (ae_of_all _ fun x ↦ ?_)⟩
    rw [Real.norm_eq_abs, abs_exp]
    exact exp_le_exp.2 ((le_abs_self _).trans (hgC x))
  have hlow : ∀ g : E → ℝ, Measurable g → (∀ x, |g x| ≤ C) →
      exp (-C) ≤ ∫ x, exp (g x) ∂μ₂ := by
    intro g hg hgC
    have h1 := integral_mono (integrable_const (exp (-C))) (hbi μ₂ g hg hgC).2
      fun x ↦ exp_le_exp.2 (neg_le_of_abs_le (hgC x))
    simpa using h1
  -- the bound for continuous functions, without normalization
  have hcont : ∀ g : E →ᵇ ℝ, (∀ x, |g x| ≤ C) →
      ∫ x, g x ∂μ₁ ≤ c + log (∫ x, exp (g x) ∂μ₂) := by
    intro g hg
    set Z := ∫ x, exp (g x) ∂μ₂ with hZ
    have hZ0 : 0 < Z := (exp_pos _).trans_le (hlow g g.continuous.measurable hg)
    have h1 := h (g - BoundedContinuousFunction.const E (log Z)) (by
      simp only [FunLike.coe_sub, Pi.sub_apply, BoundedContinuousFunction.const_apply,
        exp_sub, exp_log hZ0]
      rw [integral_div, ← hZ, div_self hZ0.ne'])
    simp only [FunLike.coe_sub, Pi.sub_apply,
      BoundedContinuousFunction.const_apply] at h1
    rw [integral_sub (hbi μ₁ g g.continuous.measurable hg).1 (integrable_const _)] at h1
    simp only [integral_const, probReal_univ, one_smul] at h1
    linarith
  -- approximation in `L¹(μ₁ + μ₂)`
  have hfL : MemLp f 1 (μ₁ + μ₂) :=
    MemLp.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ := ε / (1 + exp C * exp C) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨g₀, hg₀, -⟩ := hfL.exists_boundedContinuous_eLpNorm_sub_le ENNReal.one_ne_top
    (ε := ENNReal.ofReal δ) (by simpa using hδ0)
  set g : E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ max (-C) (min C (g₀ x)))
    (by fun_prop) C (fun x ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩) with hg
  have hgC : ∀ x, |g x| ≤ C := fun x ↦
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hgf : ∀ x, |f x - g x| ≤ |f x - g₀ x| := fun x ↦ by
    have h1 := abs_le.1 (hC x)
    change |f x - max (-C) (min C (g₀ x))| ≤ _
    rcases le_total C (g₀ x) with h2 | h2
    · rw [min_eq_left h2, max_eq_right (by linarith), abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_right h2]
      rcases le_total (-C) (g₀ x) with h3 | h3
      · rw [max_eq_right h3]
      · rw [max_eq_left h3, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
  have hd : Integrable (fun x ↦ f x - g₀ x) (μ₁ + μ₂) :=
    (memLp_one_iff_integrable.1 hfL).sub (g₀.integrable _)
  have hle : ∫ x, |f x - g₀ x| ∂(μ₁ + μ₂) ≤ δ := by
    rw [eLpNorm_one_eq_lintegral_eNorm (f := f - (g₀ : E → ℝ)) hd.aestronglyMeasurable] at hg₀
    have h1 := ofReal_integral_norm_eq_lintegral_eNorm hd
    simp only [Pi.sub_apply] at hg₀
    rw [← h1, ENNReal.ofReal_le_ofReal_iff hδ0.le] at hg₀
    exact hg₀
  rw [integral_add_measure (hd.abs.mono_measure (Measure.le_add_right le_rfl))
    (hd.abs.mono_measure (Measure.le_add_left le_rfl))] at hle
  have hp1 : 0 ≤ ∫ x, |f x - g₀ x| ∂μ₁ := integral_nonneg fun _ ↦ abs_nonneg _
  have hp2 : 0 ≤ ∫ x, |f x - g₀ x| ∂μ₂ := integral_nonneg fun _ ↦ abs_nonneg _
  have hgm := g.continuous.measurable
  have a1 : ∫ x, f x ∂μ₁ ≤ ∫ x, g x ∂μ₁ + δ := by
    have i1 : Integrable (fun x ↦ |f x - g₀ x|) μ₁ :=
      hd.abs.mono_measure (Measure.le_add_right le_rfl)
    have h1 := integral_mono (hbi μ₁ f hf hC).1 ((hbi μ₁ g hgm hgC).1.add i1) fun x ↦ by
      have := (le_abs_self (f x - g x)).trans (hgf x)
      change f x ≤ g x + |f x - g₀ x|
      linarith
    simp only [Pi.add_apply] at h1
    rw [integral_add (hbi μ₁ g hgm hgC).1 i1] at h1
    linarith
  have a2 : ∫ x, exp (g x) ∂μ₂ ≤ ∫ x, exp (f x) ∂μ₂ + exp C * δ := by
    have i1 : Integrable (fun x ↦ exp C * |f x - g₀ x|) μ₂ :=
      (hd.abs.mono_measure (Measure.le_add_left le_rfl)).const_mul _
    have h1 := integral_mono (hbi μ₂ g hgm hgC).2 ((hbi μ₂ f hf hC).2.add i1) fun x ↦ by
      have h2 := abs_exp_sub_exp_le ((le_abs_self _).trans (hgC x)) ((le_abs_self _).trans (hC x))
      have h3 := (le_abs_self _).trans h2
      rw [abs_sub_comm (g x)] at h3
      have h4 := mul_le_mul_of_nonneg_left (hgf x) (exp_pos C).le
      change exp (g x) ≤ exp (f x) + exp C * |f x - g₀ x|
      linarith
    simp only [Pi.add_apply] at h1
    rw [integral_add (hbi μ₂ f hf hC).2 i1, integral_const_mul] at h1
    have := mul_le_mul_of_nonneg_left (by linarith : ∫ x, |f x - g₀ x| ∂μ₂ ≤ δ) (exp_pos C).le
    linarith
  have a3 := hcont g hgC
  have hZf := hlow f hf hC
  set Zf := ∫ x, exp (f x) ∂μ₂
  have hZf0 : 0 < Zf := (exp_pos _).trans_le hZf
  have a4 : log (∫ x, exp (g x) ∂μ₂) ≤ log Zf + exp C * exp C * δ := by
    have h1 := log_le_log ((exp_pos _).trans_le (hlow g hgm hgC)) a2
    have h2 : Zf + exp C * δ = Zf * (1 + exp C * δ / Zf) := by field_simp
    rw [h2, log_mul hZf0.ne' (by positivity)] at h1
    have h3 := log_le_sub_one_of_pos (x := 1 + exp C * δ / Zf) (by positivity)
    have h4 : exp C * δ / Zf ≤ exp C * exp C * δ := by
      rw [div_le_iff₀ hZf0]
      have : 1 ≤ exp C * Zf := by
        have := mul_le_mul_of_nonneg_left hZf (exp_pos C).le
        rwa [← exp_add, add_neg_cancel, exp_zero] at this
      nlinarith [mul_pos (exp_pos C) hδ0]
    linarith
  have a5 : δ + exp C * exp C * δ = ε := by rw [hδ]; field_simp
  linarith

/-- **Duality.** If `∫ f dμ₁ ≤ c` for all bounded continuous `f` with `∫ e^f dμ₂ ≤ 1`, then
`∫ log u dμ₁ ≤ c` for every measurable `u ≥ 0` with `∫ u dμ₂ ≤ 1`, positive `μ₁`-almost everywhere and
with `log u` integrable. -/
theorem integral_log_le_of_forall_continuous {c : ℝ}
    (h : ∀ f : E →ᵇ ℝ, ∫ x, exp (f x) ∂μ₂ ≤ 1 → ∫ x, f x ∂μ₁ ≤ c) {u : E → ℝ} (hu : Measurable u)
    (hu0 : ∀ x, 0 ≤ u x) (hu1 : ∫⁻ x, ENNReal.ofReal (u x) ∂μ₂ ≤ 1) (hpos : ∀ᵐ x ∂μ₁, 0 < u x)
    (hint : Integrable (fun x ↦ log (u x)) μ₁) : ∫ x, log (u x) ∂μ₁ ≤ c := by
  have hui : Integrable u μ₂ := ⟨hu.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hu0)).2 (hu1.trans_lt ENNReal.one_lt_top)⟩
  have hu1' : ∫ x, u x ∂μ₂ ≤ 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hu0) hu.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hu1)
  -- truncation between `1 / M` and `M`
  set t : ℕ → E → ℝ := fun M x ↦ max ((M : ℝ) + 1)⁻¹ (min ((M : ℝ) + 1) (u x)) with ht
  have ht0 : ∀ M x, 0 < t M x := fun M x ↦ lt_max_of_lt_left (by positivity)
  have htm : ∀ M, Measurable (t M) := fun M ↦ measurable_const.max (measurable_const.min hu)
  have hM1 : ∀ M : ℕ, ((M : ℝ) + 1)⁻¹ ≤ 1 := fun M ↦ inv_le_one_of_one_le₀ (by
    have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    linarith)
  have hM2 : ∀ M : ℕ, (1 : ℝ) ≤ M + 1 := fun M ↦ by
    have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    linarith
  have hlogt : ∀ M x, |log (t M x)| ≤ log (M + 1) := by
    intro M x
    rw [abs_le, ← log_inv]
    exact ⟨log_le_log (by positivity) (le_max_left _ _), log_le_log (ht0 M x)
      (max_le ((hM1 M).trans (hM2 M)) (min_le_left _ _))⟩
  have hbound : ∀ M : ℕ, ∫ x, log (t M x) ∂μ₁ ≤ c + ((M : ℝ) + 1)⁻¹ := by
    intro M
    have h1 := integral_le_add_log_of_forall_continuous h (measurable_log.comp (htm M)) (hlogt M)
    simp only [Function.comp_apply, exp_log (ht0 M _)] at h1
    have hti : Integrable (t M) μ₂ := Integrable.of_bound (htm M).aestronglyMeasurable (M + 1)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (ht0 M x)]
        exact max_le ((hM1 M).trans (hM2 M)) (min_le_left _ _))
    have h2 : ∫ x, t M x ∂μ₂ ≤ 1 + ((M : ℝ) + 1)⁻¹ := by
      have h3 := integral_mono hti (hui.add (integrable_const ((M : ℝ) + 1)⁻¹)) fun x ↦ by
        change max _ _ ≤ u x + ((M : ℝ) + 1)⁻¹
        refine max_le (by linarith [hu0 x]) ((min_le_right _ _).trans ?_)
        have : 0 ≤ ((M : ℝ) + 1)⁻¹ := by positivity
        linarith
      simp only [Pi.add_apply] at h3
      rw [integral_add hui (integrable_const _)] at h3
      simp only [integral_const, probReal_univ, one_smul] at h3
      linarith
    have h4 : 0 < ∫ x, t M x ∂μ₂ := by
      have h5 := integral_mono (integrable_const ((M : ℝ) + 1)⁻¹) hti fun x ↦ le_max_left _ _
      simp only [integral_const, probReal_univ, one_smul] at h5
      exact lt_of_lt_of_le (by positivity) h5
    have h6 := log_le_sub_one_of_pos h4
    linarith
  have hlim : Tendsto (fun M ↦ ∫ x, log (t M x) ∂μ₁) atTop (𝓝 (∫ x, log (u x) ∂μ₁)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ |log (u x)|)
      (fun M ↦ (measurable_log.comp (htm M)).aestronglyMeasurable) hint.abs (fun M ↦ ?_) ?_
    · filter_upwards [hpos] with x hx
      rw [Real.norm_eq_abs]
      simp only [ht]
      rcases le_total 1 (u x) with h1 | h1
      · have h2 : ((M : ℝ) + 1)⁻¹ ≤ min ((M : ℝ) + 1) (u x) := le_min ((hM1 M).trans (hM2 M))
          ((hM1 M).trans h1)
        rw [max_eq_right h2, abs_of_nonneg (log_nonneg (le_min (hM2 M) h1)),
          abs_of_nonneg (log_nonneg h1)]
        exact log_le_log (lt_min (by positivity) hx) (min_le_right _ _)
      · rw [min_eq_right (h1.trans (hM2 M)), abs_of_nonpos (log_nonpos (le_max_of_le_right hx.le)
          (max_le (hM1 M) h1)), abs_of_nonpos (log_nonpos hx.le h1)]
        exact neg_le_neg (log_le_log hx (le_max_right _ _))
    · filter_upwards [hpos] with x hx
      obtain ⟨M₀, hM₀⟩ := exists_nat_gt (max (u x) (u x)⁻¹)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop M₀] with M hM
      have h1 : (M₀ : ℝ) ≤ M := by exact_mod_cast hM
      have h2 : u x ≤ M + 1 := by linarith [(le_max_left _ _).trans hM₀.le]
      have h3 : (u x)⁻¹ ≤ M + 1 := by linarith [(le_max_right (u x) _).trans hM₀.le]
      simp only [ht]
      rw [min_eq_right h2, max_eq_right ((inv_le_comm₀ (by positivity) hx).2 h3)]
  have hr : Tendsto (fun M : ℕ ↦ c + ((M : ℝ) + 1)⁻¹) atTop (𝓝 (c + 0)) :=
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
      tendsto_const_nhds)).const_add _
  rw [add_zero] at hr
  exact le_of_tendsto_of_tendsto' hlim hr hbound

end Duality

section Limit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω}

theorem integral_gaussCost {N : ℕ} (hT : MeasurePreserving T μ μ) {w : Ω → ℝ}
    (hw : MemLp w 2 μ) (hwm : Measurable w) {f : (Fin N → ℝ) → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ v, |f v| ≤ C) : ∫ ω, gaussCost f (orbitBlock T w N ω) ∂μ =
      N * (1 / 2 * log (2 * π) + (∫ ω, w ω ^ 2 ∂μ) / 2) - ∫ ω, f (orbitBlock T w N ω) ∂μ := by
  have hb : Measurable (orbitBlock T w N) :=
    Measurable.of_eval fun i ↦ hwm.comp (hT.measurable.iterate i)
  have i1 : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      Integrable (fun ω ↦ 1 / 2 * log (2 * π) + orbitBlock T w N ω i ^ 2 / 2) μ := fun i _ ↦
    (integrable_const _).add
      (((hw.comp_measurePreserving (hT.iterate i)).integrable_sq).div_const _)
  have i2 : Integrable (fun ω ↦ f (orbitBlock T w N ω)) μ :=
    Integrable.of_bound (hf.comp hb).aestronglyMeasurable C (ae_of_all _ fun ω ↦ hC _)
  unfold gaussCost
  rw [integral_sub (integrable_finsetSum _ i1) i2, integral_finsetSum _ i1]
  have : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      ∫ ω, (1 / 2 * log (2 * π) + orbitBlock T w N ω i ^ 2 / 2) ∂μ =
        1 / 2 * log (2 * π) + (∫ ω, w ω ^ 2 ∂μ) / 2 := fun i _ ↦ by
    have i3 : Integrable (fun ω ↦ orbitBlock T w N ω i ^ 2 / 2) μ :=
      ((hw.comp_measurePreserving (hT.iterate i)).integrable_sq).div_const _
    rw [integral_add (integrable_const _) i3, integral_div, integral_const, probReal_univ, one_smul]
    congr 2
    exact integral_comp_of_preserving (hT.iterate i) (f := fun ω ↦ w ω ^ 2)
      hw.integrable_sq.aestronglyMeasurable
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- For a bounded continuous `f`, the expectation of `-log (γ e^f)` at a block of samples is
continuous for the convergence of the samples in `L²`. -/
theorem tendsto_integral_gaussCost {N : ℕ} (hT : MeasurePreserving T μ μ) {w : ℕ → Ω → ℝ}
    {y : Ω → ℝ} (hw : ∀ m, MemLp (w m) 2 μ) (hwm : ∀ m, Measurable (w m)) (hy : MemLp y 2 μ)
    (hym : Measurable y) (hlim : Tendsto (fun m ↦ eLpNorm (w m - y) 2 μ) atTop (𝓝 0))
    (f : (Fin N → ℝ) →ᵇ ℝ) :
    Tendsto (fun m ↦ ∫ ω, gaussCost f (orbitBlock T (w m) N ω) ∂μ) atTop
      (𝓝 (∫ ω, gaussCost f (orbitBlock T y N ω) ∂μ)) := by
  have hfC : ∀ v, |f v| ≤ ‖f‖ := fun v ↦ f.norm_coe_le_norm v
  have hfm := f.continuous.measurable
  simp_rw [integral_gaussCost hT (hw _) (hwm _) hfm hfC]
  rw [integral_gaussCost hT hy hym hfm hfC]
  refine Tendsto.sub (((Tendsto.div_const ?_ 2).const_add _).const_mul _) ?_
  · -- second moments
    have h1 : ∀ {g : Ω → ℝ} (hg : MemLp g 2 μ), ∫ ω, g ω ^ 2 ∂μ = ‖hg.toLp‖ ^ 2 := by
      intro g hg
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hg.coeFn_toLp] with ω hω
      rw [hω]
      simp [sq]
    have h2 : Tendsto (fun m ↦ (hw m).toLp) atTop (𝓝 hy.toLp) :=
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hw _ hy).2 hlim
    simp_rw [h1 (hw _)]
    rw [h1 hy]
    exact (h2.norm).pow 2
  · -- bounded continuous functions, by convergence in measure along subsequences
    refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    have hmeas : TendstoInMeasure μ (fun m ↦ w (ns m)) atTop y :=
      tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (hlim.comp hns)
    obtain ⟨ms, -, hms⟩ := hmeas.exists_seq_tendsto_ae
    refine ⟨ms, tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖) (fun m ↦ ?_)
      (integrable_const _) (fun m ↦ ae_of_all _ fun ω ↦ hfC _) ?_⟩
    · exact (hfm.comp (Measurable.of_eval fun i ↦
        (hwm _).comp (hT.measurable.iterate i))).aestronglyMeasurable
    · have h3 : ∀ᵐ ω ∂μ, ∀ i : Fin N, Tendsto (fun m ↦ w (ns (ms m)) (T^[i] ω)) atTop
          (𝓝 (y (T^[i] ω))) :=
        ae_all_iff.2 fun i ↦ (hT.iterate i).quasiMeasurePreserving.ae hms
      filter_upwards [h3] with ω hω
      exact (f.continuous.tendsto _).comp (tendsto_pi_nhds.2 hω)

end Limit

end InformationTheory
