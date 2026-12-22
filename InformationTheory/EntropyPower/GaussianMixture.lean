module

public import InformationTheory.EntropyPower.Basic
public import Mathlib.Probability.ConditionalProbability

/-! # White Gaussian noise plus an independent signal

For the density `g` of white Gaussian noise of variance `N` on `ℝⁿ` and a random vector `σ` under a
probability measure `ρ`, the density of noise plus `σ` is the mixture `x ↦ ∫ g(x - σ) dρ`. Its
entropy is at least that of the noise. If `σ` is bounded, with mean `c`, the entropy exceeds that of
the noise by `(2N)⁻¹ ∑ᵢ Var σᵢ` up to a term of the fourth order in `σ`: the relative entropy of
the mixture with respect to white noise about `c` is at most its `χ²` divergence, which is
`E exp (⟨σ - c, σ' - c⟩ / N) - 1` for an independent copy `σ'`.

## Main definitions

* `InformationTheory.whiteNoiseDensity`, `InformationTheory.mixtureDensity`

## Main statements

* `InformationTheory.integrable_and_integral_mixture`
* `InformationTheory.secondMoment_mixtureDensity`, `InformationTheory.crossMoments_mixtureDensity`
* `InformationTheory.diffEntropy_whiteNoiseDensity_le_mixture`
* `InformationTheory.le_diffEntropy_mixture_of_bounded`
* `InformationTheory.mul_le_diffEntropy_mixture_sub`: restriction to a part of the signal.
-/

@[expose] public section

open MeasureTheory Real ProbabilityTheory

open scoped ENNReal

namespace InformationTheory

variable {n : ℕ}

/-- The density of white Gaussian noise of variance `N` on `ℝⁿ`. -/
noncomputable def whiteNoiseDensity (N : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∏ i, gaussianPDFReal 0 N.toNNReal (x i)

/-- The mixture `x ↦ ∫ f(x - σ) dρ` of translates of `f`. -/
noncomputable def mixtureDensity {W : Type*} [MeasurableSpace W] (f : (Fin n → ℝ) → ℝ)
    (σ : W → (Fin n → ℝ)) (ρ : Measure W) (x : Fin n → ℝ) : ℝ :=
  ∫ w, f (x - σ w) ∂ρ

section Noise

variable {N : ℝ}

theorem isProbDensity_whiteNoiseDensity (hN : 0 < N) :
    IsProbDensity (whiteNoiseDensity (n := n) N) :=
  isProbDensity_prod_gaussianPDFReal hN 0

theorem whiteNoiseDensity_pos (hN : 0 < N) (x : Fin n → ℝ) : 0 < whiteNoiseDensity N x :=
  prod_gaussianPDFReal_pos hN 0 x

theorem measurable_whiteNoiseDensity (N : ℝ) : Measurable (whiteNoiseDensity (n := n) N) :=
  Finset.measurable_prod _ fun i _ ↦ (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply i)

theorem log_whiteNoiseDensity (hN : 0 < N) (x : Fin n → ℝ) :
    log (whiteNoiseDensity N x) = -(n / 2 * log (2 * π * N)) - (2 * N)⁻¹ * ∑ i, x i ^ 2 := by
  have h := log_prod_gaussianPDFReal hN 0 x
  simp only [Pi.zero_apply, sub_zero] at h
  exact h

theorem whiteNoiseDensity_le (hN : 0 < N) (x : Fin n → ℝ) :
    whiteNoiseDensity N x ≤ exp (-(n / 2 * log (2 * π * N))) := by
  rw [← exp_log (whiteNoiseDensity_pos hN x), log_whiteNoiseDensity hN]
  have : 0 ≤ (2 * N)⁻¹ * ∑ i, x i ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  exact exp_le_exp.2 (by linarith)

/-- The moments of white noise of variance `N`. -/
theorem moments_whiteNoiseDensity (hN : 0 < N) (i : Fin n) :
    Integrable (fun x : Fin n → ℝ ↦ x i ^ 2 * whiteNoiseDensity N x) ∧
      ∫ x : Fin n → ℝ, x i ^ 2 * whiteNoiseDensity N x = N ∧
      Integrable (fun x : Fin n → ℝ ↦ x i * whiteNoiseDensity N x) ∧
      ∫ x : Fin n → ℝ, x i * whiteNoiseDensity N x = 0 := by
  have h2 : ∀ i : Fin n, ∫ x : Fin n → ℝ, x i ^ 2 * whiteNoiseDensity N x = N := fun i ↦ by
    have hpos : (N⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
      Matrix.PosDef.one.smul (inv_pos.2 hN)
    have h := integral_mul_mul_gaussianDensity hpos i i
    rw [gaussianDensity_inv_smul_one hN] at h
    have hinv : (N⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = N • 1 := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hN.ne', one_smul, one_mul]
    rw [hinv] at h
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)) h
    simp only [whiteNoiseDensity]; ring
  have h1 : ∀ i : Fin n, Integrable fun x : Fin n → ℝ ↦ x i ^ 2 * whiteNoiseDensity N x := by
    intro i
    by_contra hc
    have := h2 i
    rw [integral_undef hc] at this
    exact hN.ne this
  have hs : Integrable fun x : Fin n → ℝ ↦ (∑ i, x i ^ 2) * whiteNoiseDensity N x := by
    simp_rw [Finset.sum_mul]; exact integrable_finsetSum _ fun i _ ↦ h1 i
  refine ⟨h1 i, h2 i, integrable_coord_mul (isProbDensity_whiteNoiseDensity hN) hs i, ?_⟩
  have h3 := integral_neg_eq_self (fun x : Fin n → ℝ ↦ x i * whiteNoiseDensity N x) volume
  have h4 : ∀ x : Fin n → ℝ, whiteNoiseDensity N (-x) = whiteNoiseDensity N x := fun x ↦ by
    simp [whiteNoiseDensity, gaussianPDFReal]
  simp only [h4, Pi.neg_apply, neg_mul] at h3
  rw [integral_neg] at h3
  linarith

/-- The coordinates of white noise of variance `N` are uncorrelated. -/
theorem crossMoments_whiteNoiseDensity (hN : 0 < N) (i j : Fin n) :
    Integrable (fun x : Fin n → ℝ ↦ x i * x j * whiteNoiseDensity N x) ∧
      ∫ x : Fin n → ℝ, x i * x j * whiteNoiseDensity N x =
        N * (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
  constructor
  · have h := ((moments_whiteNoiseDensity (n := n) hN i).1.add
      (moments_whiteNoiseDensity hN j).1)
    refine h.mono' (((measurable_pi_apply i).mul (measurable_pi_apply j)).mul
      (measurable_whiteNoiseDensity N)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    have hx := (whiteNoiseDensity_pos hN x).le
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx, abs_mul]
    simp only [Pi.add_apply]
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ hx
    nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j), sq_nonneg (x i),
      sq_nonneg (x j)]
  · have hpos : (N⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
      Matrix.PosDef.one.smul (inv_pos.2 hN)
    have h := integral_mul_mul_gaussianDensity hpos i j
    rw [gaussianDensity_inv_smul_one hN] at h
    have hinv : (N⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = N • 1 := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hN.ne', one_smul, one_mul]
    rw [hinv, Matrix.smul_apply, smul_eq_mul] at h
    exact h

theorem secondMoment_whiteNoiseDensity (hN : 0 < N) :
    Integrable (fun x : Fin n → ℝ ↦ (∑ i, x i ^ 2) * whiteNoiseDensity N x) ∧
      ∫ x : Fin n → ℝ, (∑ i, x i ^ 2) * whiteNoiseDensity N x = n * N := by
  simp_rw [Finset.sum_mul]
  refine ⟨integrable_finsetSum _ fun i _ ↦ (moments_whiteNoiseDensity hN i).1, ?_⟩
  rw [integral_finsetSum _ fun i _ ↦ (moments_whiteNoiseDensity hN i).1]
  simp [(moments_whiteNoiseDensity hN _).2.1]

/-- White Gaussian noise of variance `N` has the entropy `(n/2) log (2πN) + n/2`. -/
theorem diffEntropy_whiteNoiseDensity (hN : 0 < N) :
    Integrable (fun x : Fin n → ℝ ↦ negMulLog (whiteNoiseDensity N x)) ∧
      diffEntropy (whiteNoiseDensity (n := n) N) = n / 2 * log (2 * π * N) + n / 2 := by
  obtain ⟨h1, h2⟩ := secondMoment_whiteNoiseDensity (n := n) hN
  have hg := isProbDensity_whiteNoiseDensity (n := n) hN
  have he : (fun x : Fin n → ℝ ↦ negMulLog (whiteNoiseDensity N x)) = fun x ↦
      n / 2 * log (2 * π * N) * whiteNoiseDensity N x +
        (2 * N)⁻¹ * ((∑ i, x i ^ 2) * whiteNoiseDensity N x) := by
    funext x
    rw [negMulLog, log_whiteNoiseDensity hN]; ring
  have i1 := hg.2.1.const_mul (n / 2 * log (2 * π * N))
  have i2 := h1.const_mul (2 * N)⁻¹
  rw [diffEntropy, he]
  refine ⟨i1.add i2, ?_⟩
  rw [integral_add i1 i2, integral_const_mul, integral_const_mul, hg.2.2, h2]
  field_simp

/-- The entropy power of noise with entropy `h` above that of white noise of variance `N`. -/
theorem entropyPower_eq_mul_exp (hn : 0 < n) (hN : 0 < N) (p : (Fin n → ℝ) → ℝ) :
    entropyPower p =
      N * exp (2 / n * (diffEntropy p - diffEntropy (whiteNoiseDensity (n := n) N))) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [(diffEntropy_whiteNoiseDensity hN).2, entropyPower, entropyPowerOf]
  have h : 2 * (diffEntropy p / n) = log (2 * π * exp 1 * N) +
      2 / n * (diffEntropy p - (n / 2 * log (2 * π * N) + n / 2)) := by
    rw [show 2 * π * exp 1 * N = 2 * π * N * exp 1 by ring,
      log_mul (by positivity) (exp_pos 1).ne', log_exp]
    field_simp
    ring
  rw [h, exp_add, exp_log (by positivity)]
  field_simp

end Noise

section Mixture

variable {W : Type*} [MeasurableSpace W] {ρ : Measure W} {σ : W → (Fin n → ℝ)}

/-- Fubini's theorem for a translate of `f` at `σ` times a function of the signal. -/
theorem integrable_and_integral_mixture [SFinite ρ] (hσ : Measurable σ) {f : (Fin n → ℝ) → ℝ}
    (hf : Measurable f) (hfi : Integrable f) {E : W → ℝ} (hE : Integrable E ρ) :
    Integrable (fun z : (Fin n → ℝ) × W ↦ f (z.1 - σ z.2) * E z.2) (volume.prod ρ) ∧
      ∫ x, ∫ w, f (x - σ w) * E w ∂ρ = (∫ x, f x) * ∫ w, E w ∂ρ := by
  have hm : AEStronglyMeasurable (fun z : (Fin n → ℝ) × W ↦ f (z.1 - σ z.2) * E z.2)
      (volume.prod ρ) :=
    (hf.comp (measurable_fst.sub (hσ.comp measurable_snd))).aestronglyMeasurable.mul
      hE.1.comp_snd
  have hi : Integrable (fun z : (Fin n → ℝ) × W ↦ f (z.1 - σ z.2) * E z.2) (volume.prod ρ) := by
    rw [integrable_prod_iff' hm]
    refine ⟨Filter.Eventually.of_forall fun w ↦ ?_, ?_⟩
    · exact (hfi.comp_sub_right (σ w)).mul_const (E w)
    have h : ∀ w, ∫ x, ‖f (x - σ w) * E w‖ = (∫ x, ‖f x‖) * ‖E w‖ := fun w ↦ by
      simp_rw [norm_mul]
      rw [integral_mul_const, integral_sub_right_eq_self fun x ↦ ‖f x‖]
    simp_rw [h]
    exact hE.norm.const_mul _
  refine ⟨hi, ?_⟩
  rw [integral_integral_swap hi, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  simp only
  rw [integral_mul_const, integral_sub_right_eq_self f]

variable [IsProbabilityMeasure ρ]

theorem integrable_and_integral_mixtureDensity (hσ : Measurable σ) {f : (Fin n → ℝ) → ℝ}
    (hf : Measurable f) (hfi : Integrable f) :
    Integrable (mixtureDensity f σ ρ) ∧ ∫ x, mixtureDensity f σ ρ x = ∫ x, f x := by
  have h := integrable_and_integral_mixture hσ hf hfi (integrable_const (μ := ρ) (1 : ℝ))
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h
  exact ⟨h.1.integral_prod_left, h.2⟩

variable {N : ℝ}

theorem isProbDensity_mixtureDensity (hσ : Measurable σ) (hN : 0 < N) :
    IsProbDensity (mixtureDensity (whiteNoiseDensity N) σ ρ) := by
  have hg := isProbDensity_whiteNoiseDensity (n := n) hN
  have h := integrable_and_integral_mixtureDensity (ρ := ρ) hσ (measurable_whiteNoiseDensity N)
    hg.2.1
  exact ⟨fun x ↦ integral_nonneg fun w ↦ hg.1 _, h.1, h.2.trans hg.2.2⟩

/-- The density of white noise at `x - σ`, for a random vector `σ`, is integrable. -/
theorem integrable_whiteNoiseDensity_sub (hσ : Measurable σ) (hN : 0 < N) (x : Fin n → ℝ) :
    Integrable (fun w ↦ whiteNoiseDensity N (x - σ w)) ρ :=
  Integrable.of_bound ((measurable_whiteNoiseDensity N).comp
    (measurable_const.sub hσ)).aestronglyMeasurable (exp (-(n / 2 * log (2 * π * N))))
    (Filter.Eventually.of_forall fun w ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (whiteNoiseDensity_pos hN _)]
      exact whiteNoiseDensity_le hN _)

theorem mixtureDensity_pos (hσ : Measurable σ) (hN : 0 < N) (x : Fin n → ℝ) :
    0 < mixtureDensity (whiteNoiseDensity N) σ ρ x := by
  unfold mixtureDensity
  rw [integral_pos_iff_support_of_nonneg (fun w ↦ (whiteNoiseDensity_pos hN _).le)
    (integrable_whiteNoiseDensity_sub hσ hN x)]
  have : Function.support (fun w ↦ whiteNoiseDensity N (x - σ w)) = Set.univ :=
    Set.eq_univ_of_forall fun w ↦ (whiteNoiseDensity_pos hN _).ne'
  rw [this, measure_univ]; exact one_pos

theorem mixtureDensity_le (hσ : Measurable σ) (hN : 0 < N) (x : Fin n → ℝ) :
    mixtureDensity (whiteNoiseDensity N) σ ρ x ≤ exp (-(n / 2 * log (2 * π * N))) := by
  have h := integral_mono (integrable_whiteNoiseDensity_sub (ρ := ρ) hσ hN x)
    (integrable_const (exp (-(n / 2 * log (2 * π * N))))) fun w ↦ whiteNoiseDensity_le hN _
  simp only [integral_const, probReal_univ, one_smul] at h
  exact h

/-- The second moment of noise plus signal about `c`. -/
theorem secondMoment_mixtureDensity (hσ : Measurable σ) (hN : 0 < N)
    (h₂ : ∀ i, Integrable (fun w ↦ σ w i ^ 2) ρ) (c : Fin n → ℝ) :
    Integrable (fun x ↦ (∑ i, (x i - c i) ^ 2) * mixtureDensity (whiteNoiseDensity N) σ ρ x) ∧
      ∫ x, (∑ i, (x i - c i) ^ 2) * mixtureDensity (whiteNoiseDensity N) σ ρ x =
        n * N + ∑ i, ∫ w, (σ w i - c i) ^ 2 ∂ρ := by
  have hg := isProbDensity_whiteNoiseDensity (n := n) hN
  have hgm := measurable_whiteNoiseDensity (n := n) N
  have hσi : ∀ i, Measurable fun w ↦ σ w i := fun i ↦ (measurable_pi_apply i).comp hσ
  have hσ1 : ∀ i, Integrable (fun w ↦ σ w i) ρ := fun i ↦
    ((memLp_two_iff_integrable_sq (hσi i).aestronglyMeasurable).2 (h₂ i)).integrable one_le_two
  have hd1 : ∀ i, Integrable (fun w ↦ 2 * (σ w i - c i)) ρ := fun i ↦
    ((hσ1 i).sub (integrable_const _)).const_mul 2
  have hd2 : ∀ i, Integrable (fun w ↦ (σ w i - c i) ^ 2) ρ := fun i ↦ by
    have h := ((h₂ i).sub ((hσ1 i).const_mul (2 * c i))).add (integrable_const (μ := ρ) (c i ^ 2))
    exact h.congr (Filter.Eventually.of_forall fun w ↦ by
      simp only [Pi.add_apply, Pi.sub_apply]; ring)
  have key : ∀ i, Integrable (fun x ↦ (x i - c i) ^ 2 *
      mixtureDensity (whiteNoiseDensity N) σ ρ x) ∧
      ∫ x, (x i - c i) ^ 2 * mixtureDensity (whiteNoiseDensity N) σ ρ x =
        N + ∫ w, (σ w i - c i) ^ 2 ∂ρ := by
    intro i
    obtain ⟨m1, m2, m3, m4⟩ := moments_whiteNoiseDensity (n := n) hN i
    obtain ⟨a1, b1⟩ := integrable_and_integral_mixture hσ
      (f := fun x ↦ x i ^ 2 * whiteNoiseDensity N x)
      (((measurable_pi_apply i).pow_const 2).mul hgm) m1 (integrable_const (μ := ρ) (1 : ℝ))
    obtain ⟨a2, b2⟩ := integrable_and_integral_mixture hσ
      (f := fun x ↦ x i * whiteNoiseDensity N x) ((measurable_pi_apply i).mul hgm) m3 (hd1 i)
    obtain ⟨a3, b3⟩ := integrable_and_integral_mixture hσ hgm hg.2.1 (hd2 i)
    have hi := (a1.add a2).add a3
    have he : ∀ x, (x i - c i) ^ 2 * mixtureDensity (whiteNoiseDensity N) σ ρ x =
        ∫ w, (((x - σ w) i ^ 2 * whiteNoiseDensity N (x - σ w) * 1 +
          (x - σ w) i * whiteNoiseDensity N (x - σ w) * (2 * (σ w i - c i))) +
            whiteNoiseDensity N (x - σ w) * (σ w i - c i) ^ 2) ∂ρ := fun x ↦ by
      rw [mixtureDensity, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
      simp only [Pi.sub_apply]; ring
    simp_rw [he]
    refine ⟨hi.integral_prod_left, ?_⟩
    have h1 := integral_prod _ hi
    simp only [Pi.add_apply] at h1
    rw [← h1]
    have h2 := integral_add (a1.add a2) a3
    have h3 := integral_add a1 a2
    simp only [Pi.add_apply] at h2 h3
    rw [h2, h3, integral_prod _ a1, integral_prod _ a2, integral_prod _ a3]
    rw [b1, b2, b3, m2, m4, hg.2.2]
    simp
  simp_rw [Finset.sum_mul]
  refine ⟨integrable_finsetSum _ fun i _ ↦ (key i).1, ?_⟩
  rw [integral_finsetSum _ fun i _ ↦ (key i).1]
  simp_rw [fun i ↦ (key i).2]
  rw [Finset.sum_add_distrib]
  simp

/-- The matrix of second moments of noise plus signal about the mean `c` of the signal is the sum of
that of the noise, `N I`, and that of the signal. -/
theorem crossMoments_mixtureDensity (hσ : Measurable σ) (hN : 0 < N)
    (h₂ : ∀ i, Integrable (fun w ↦ σ w i ^ 2) ρ) {c : Fin n → ℝ}
    (hc : ∀ i, ∫ w, σ w i ∂ρ = c i) (i j : Fin n) :
    Integrable (fun x ↦ (x i - c i) * (x j - c j) *
        mixtureDensity (whiteNoiseDensity N) σ ρ x) ∧
      ∫ x, (x i - c i) * (x j - c j) * mixtureDensity (whiteNoiseDensity N) σ ρ x =
        N * (1 : Matrix (Fin n) (Fin n) ℝ) i j + ∫ w, (σ w i - c i) * (σ w j - c j) ∂ρ := by
  have hg := isProbDensity_whiteNoiseDensity (n := n) hN
  have hgm := measurable_whiteNoiseDensity (n := n) N
  have hL : ∀ i, MemLp (fun w ↦ σ w i) 2 ρ := fun i ↦
    (memLp_two_iff_integrable_sq
      ((measurable_pi_apply i).comp hσ).aestronglyMeasurable).2 (h₂ i)
  have hd : ∀ i, MemLp (fun w ↦ σ w i - c i) 2 ρ := fun i ↦ (hL i).sub (memLp_const _)
  have hd1 : ∀ i, Integrable (fun w ↦ σ w i - c i) ρ := fun i ↦ (hd i).integrable one_le_two
  have hd0 : ∀ i, ∫ w, (σ w i - c i) ∂ρ = 0 := fun i ↦ by
    rw [integral_sub ((hL i).integrable one_le_two) (integrable_const _), hc i]; simp
  have hd2 : Integrable (fun w ↦ (σ w i - c i) * (σ w j - c j)) ρ := (hd i).integrable_mul (hd j)
  obtain ⟨m1, m2⟩ := crossMoments_whiteNoiseDensity (n := n) hN i j
  obtain ⟨a1, b1⟩ := integrable_and_integral_mixture hσ
    (f := fun x ↦ x i * x j * whiteNoiseDensity N x)
    (((measurable_pi_apply i).mul (measurable_pi_apply j)).mul hgm) m1
    (integrable_const (μ := ρ) (1 : ℝ))
  obtain ⟨a2, b2⟩ := integrable_and_integral_mixture hσ
    (f := fun x ↦ x i * whiteNoiseDensity N x) ((measurable_pi_apply i).mul hgm)
    (moments_whiteNoiseDensity hN i).2.2.1 (hd1 j)
  obtain ⟨a3, b3⟩ := integrable_and_integral_mixture hσ
    (f := fun x ↦ x j * whiteNoiseDensity N x) ((measurable_pi_apply j).mul hgm)
    (moments_whiteNoiseDensity hN j).2.2.1 (hd1 i)
  obtain ⟨a4, b4⟩ := integrable_and_integral_mixture hσ hgm hg.2.1 hd2
  have hi := ((a1.add a2).add a3).add a4
  have he : ∀ x, (x i - c i) * (x j - c j) * mixtureDensity (whiteNoiseDensity N) σ ρ x =
      ∫ w, ((((x - σ w) i * (x - σ w) j * whiteNoiseDensity N (x - σ w) * 1 +
        (x - σ w) i * whiteNoiseDensity N (x - σ w) * (σ w j - c j)) +
          (x - σ w) j * whiteNoiseDensity N (x - σ w) * (σ w i - c i)) +
            whiteNoiseDensity N (x - σ w) * ((σ w i - c i) * (σ w j - c j))) ∂ρ := fun x ↦ by
    rw [mixtureDensity, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    simp only [Pi.sub_apply]; ring
  simp_rw [he]
  refine ⟨hi.integral_prod_left, ?_⟩
  have h1 := integral_prod _ hi
  have h2 := integral_add ((a1.add a2).add a3) a4
  have h3 := integral_add (a1.add a2) a3
  have h4 := integral_add a1 a2
  simp only [Pi.add_apply] at h1 h2 h3 h4
  rw [← h1, h2, h3, h4, integral_prod _ a1, integral_prod _ a2, integral_prod _ a3,
    integral_prod _ a4, b1, b2, b3, b4, m2, hd0, hd0, hg.2.2]
  simp

theorem integrable_negMulLog_mixtureDensity (hσ : Measurable σ) (hN : 0 < N)
    (h₂ : ∀ i, Integrable (fun w ↦ σ w i ^ 2) ρ) :
    Integrable fun x ↦ negMulLog (mixtureDensity (whiteNoiseDensity N) σ ρ x) := by
  have hG := isProbDensity_mixtureDensity (ρ := ρ) hσ hN
  have hs := (secondMoment_mixtureDensity hσ hN h₂ 0).1
  simp only [Pi.zero_apply, sub_zero] at hs
  refine integrable_negMulLog_of_integrable_max hG.1 hG.2.1.1 hs ?_
  refine Integrable.mono' (hG.2.1.mul_const |(n / 2 * log (2 * π * N))|)
    ((continuous_negMulLog.comp_aestronglyMeasurable hG.2.1.1).neg.sup
      aestronglyMeasurable_const) (Filter.Eventually.of_forall fun x ↦ ?_)
  have hx := mixtureDensity_pos (ρ := ρ) hσ hN x
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  refine max_le ?_ (mul_nonneg hx.le (abs_nonneg _))
  have h1 := (log_le_iff_le_exp hx).2 (mixtureDensity_le (ρ := ρ) hσ hN x)
  simp only [negMulLog, neg_mul, neg_neg]
  exact mul_le_mul_of_nonneg_left (h1.trans ((neg_le_abs _))) hx.le

/-- An independent signal does not decrease the entropy of the noise. -/
theorem diffEntropy_whiteNoiseDensity_le_mixture (hσ : Measurable σ) (hN : 0 < N)
    (h₂ : ∀ i, Integrable (fun w ↦ σ w i ^ 2) ρ) :
    diffEntropy (whiteNoiseDensity (n := n) N) ≤
      diffEntropy (mixtureDensity (whiteNoiseDensity N) σ ρ) := by
  have hgi := (diffEntropy_whiteNoiseDensity (n := n) hN).1
  have hm : Measurable fun x : Fin n → ℝ ↦ negMulLog (whiteNoiseDensity N x) :=
    continuous_negMulLog.measurable.comp (measurable_whiteNoiseDensity N)
  have h := integrable_and_integral_mixture hσ hm hgi (integrable_const (μ := ρ) (1 : ℝ))
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h
  rw [diffEntropy, ← h.2, diffEntropy]
  refine integral_mono_ae h.1.integral_prod_left (integrable_negMulLog_mixtureDensity hσ hN h₂) ?_
  filter_upwards [h.1.prod_right_ae] with x hx
  exact concaveOn_negMulLog.le_map_integral (μ := ρ)
    (f := fun w ↦ whiteNoiseDensity N (x - σ w)) continuous_negMulLog.continuousOn isClosed_Ici
    (Filter.Eventually.of_forall fun w ↦ (whiteNoiseDensity_pos hN _).le)
    (integrable_whiteNoiseDensity_sub hσ hN x) hx

private theorem whiteNoiseDensity_mul (hN : 0 < N) (x a b c : Fin n → ℝ) :
    whiteNoiseDensity N (x - a) * whiteNoiseDensity N (x - b) = whiteNoiseDensity N (x - c) *
      (whiteNoiseDensity N (x - (a + b - c)) * exp ((∑ i, (a i - c i) * (b i - c i)) / N)) := by
  have hN' := hN.ne'
  rw [Finset.sum_div, exp_sum]
  simp only [whiteNoiseDensity, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [gaussianPDFReal, coe_toNNReal _ hN.le, Pi.sub_apply, Pi.add_apply]
  set k := (√(2 * π * N))⁻¹
  have h : ∀ u v w : ℝ, k * exp u * (k * exp v * exp w) = k * k * exp (u + v + w) := by
    intro u v w; rw [exp_add, exp_add]; ring
  have h' : ∀ u v : ℝ, k * exp u * (k * exp v) = k * k * exp (u + v) := by
    intro u v; rw [exp_add]; ring
  rw [h, h']
  congr 2
  field_simp
  ring

/-- The entropy of noise plus a small bounded signal of mean `c`: it exceeds that of the noise by
`(2N)⁻¹` times the signal power about `c`, up to a term of the fourth order. -/
theorem le_diffEntropy_mixture_of_bounded (hσ : Measurable σ) (hN : 0 < N) {c : Fin n → ℝ} {B : ℝ}
    (hB : ∀ᵐ w ∂ρ, ∀ i, |σ w i - c i| ≤ B) (hc : ∀ i, ∫ w, σ w i ∂ρ = c i)
    (h1 : n * B ^ 2 / N ≤ 1) :
    diffEntropy (whiteNoiseDensity (n := n) N) + (2 * N)⁻¹ * ∑ i, ∫ w, (σ w i - c i) ^ 2 ∂ρ -
      (n * B ^ 2 / N) ^ 2 ≤ diffEntropy (mixtureDensity (whiteNoiseDensity N) σ ρ) := by
  have hg := isProbDensity_whiteNoiseDensity (n := n) hN
  have hgm := measurable_whiteNoiseDensity (n := n) N
  have hσi : ∀ i, Measurable fun w ↦ σ w i := fun i ↦ (measurable_pi_apply i).comp hσ
  have hdi : ∀ i, Integrable (fun w ↦ σ w i - c i) ρ := fun i ↦
    Integrable.of_bound ((hσi i).sub_const _).aestronglyMeasurable B
      (hB.mono fun w hw ↦ by simpa using hw i)
  have hσ1 : ∀ i, Integrable (fun w ↦ σ w i) ρ := fun i ↦
    ((hdi i).add (integrable_const (c i))).congr (Filter.Eventually.of_forall fun w ↦ by simp)
  have hd0 : ∀ i, ∫ w, (σ w i - c i) ∂ρ = 0 := fun i ↦ by
    rw [integral_sub (hσ1 i) (integrable_const _), hc i]; simp
  have h₂ : ∀ i, Integrable (fun w ↦ σ w i ^ 2) ρ := fun i ↦
    Integrable.of_bound ((hσi i).pow_const 2).aestronglyMeasurable ((B + |c i|) ^ 2)
      (hB.mono fun w hw ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        have h3 : |σ w i| ≤ B + |c i| := by
          calc |σ w i| = |(σ w i - c i) + c i| := by ring_nf
            _ ≤ |σ w i - c i| + |c i| := abs_add_le _ _
            _ ≤ _ := by linarith [hw i]
        exact pow_le_pow_left₀ (abs_nonneg _) h3 2)
  set G := mixtureDensity (whiteNoiseDensity N) σ ρ with hGdef
  have hG : IsProbDensity G := isProbDensity_mixtureDensity hσ hN
  have hGint : Integrable fun x ↦ negMulLog (G x) := integrable_negMulLog_mixtureDensity hσ hN h₂
  obtain ⟨hs1, hs2⟩ := secondMoment_mixtureDensity (ρ := ρ) hσ hN h₂ c
  rw [← hGdef] at hs1 hs2
  -- the `χ²` integral
  let u : W × W → ℝ := fun z ↦ (∑ i, (σ z.1 i - c i) * (σ z.2 i - c i)) / N
  have hum : Measurable u := by
    refine Measurable.div_const (Finset.measurable_sum _ fun i _ ↦ ?_) _
    exact (((hσi i).comp measurable_fst).sub_const _).mul
      (((hσi i).comp measurable_snd).sub_const _)
  have hub : ∀ᵐ z ∂(ρ.prod ρ), |u z| ≤ n * B ^ 2 / N := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hB,
      Measure.quasiMeasurePreserving_snd.ae hB] with z h2 h3
    simp only [u]
    rw [abs_div, abs_of_pos hN]
    gcongr
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |(σ z.1 i - c i) * (σ z.2 i - c i)| ≤ ∑ _i : Fin n, B ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul, sq]
          exact mul_le_mul (h2 i) (h3 i) (abs_nonneg _) ((abs_nonneg _).trans (h2 i))
      _ = n * B ^ 2 := by simp
  have hui : Integrable u (ρ.prod ρ) :=
    Integrable.of_bound hum.aestronglyMeasurable _ hub
  have hu0 : ∫ z, u z ∂(ρ.prod ρ) = 0 := by
    simp only [u]
    rw [integral_div, integral_finsetSum _ fun i _ ↦ (hdi i).mul_prod (hdi i)]
    simp_rw [fun i ↦ integral_prod_mul (μ := ρ) (ν := ρ) (fun w ↦ σ w i - c i)
      (fun w ↦ σ w i - c i), hd0]
    simp
  have hei : Integrable (fun z ↦ exp (u z)) (ρ.prod ρ) :=
    Integrable.of_bound (measurable_exp.comp hum).aestronglyMeasurable (exp (n * B ^ 2 / N))
      (hub.mono fun z hz ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
        exact exp_le_exp.2 ((le_abs_self _).trans hz))
  have heb : ∫ z, exp (u z) ∂(ρ.prod ρ) ≤ 1 + (n * B ^ 2 / N) ^ 2 := by
    have h2 : ∫ z, exp (u z) ∂(ρ.prod ρ) ≤
        ∫ z, (u z + (1 + (n * B ^ 2 / N) ^ 2)) ∂(ρ.prod ρ) := by
      refine integral_mono_ae hei (hui.add (integrable_const _)) ?_
      filter_upwards [hub] with z hz
      have h3 := abs_exp_sub_one_sub_id_le (hz.trans h1)
      have h4 : u z ^ 2 ≤ (n * B ^ 2 / N) ^ 2 := by
        rw [← sq_abs (u z)]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
      have := (abs_le.1 h3).2
      linarith
    rw [integral_add hui (integrable_const _), hu0] at h2
    simpa using h2
  have hshift : Measurable fun z : W × W ↦ σ z.1 + σ z.2 - c :=
    ((hσ.comp measurable_fst).add (hσ.comp measurable_snd)).sub_const _
  obtain ⟨hχ1, hχ2⟩ := integrable_and_integral_mixture (ρ := ρ.prod ρ) hshift hgm hg.2.1 hei
  rw [hg.2.2, one_mul] at hχ2
  let R : (Fin n → ℝ) → ℝ := fun x ↦
    ∫ z, whiteNoiseDensity N (x - (σ z.1 + σ z.2 - c)) * exp (u z) ∂(ρ.prod ρ)
  have hR : ∀ x, G x * G x = whiteNoiseDensity N (x - c) * R x := by
    intro x
    rw [hGdef, mixtureDensity, ← integral_prod_mul, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦
      whiteNoiseDensity_mul hN x (σ z.1) (σ z.2) c)
  have hRi : Integrable R := hχ1.integral_prod_left
  -- the pointwise inequality `log t ≤ t - 1`
  have hpt : ∀ x, n / 2 * log (2 * π * N) * G x + (2 * N)⁻¹ * ((∑ i, (x i - c i) ^ 2) * G x) +
      G x - R x ≤ negMulLog (G x) := by
    intro x
    have hx : 0 < G x := mixtureDensity_pos hσ hN x
    have hy := whiteNoiseDensity_pos hN (x - c)
    have h2 := log_le_sub_one_of_pos (div_pos hx hy)
    rw [log_div hx.ne' hy.ne', log_whiteNoiseDensity hN] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hx.le
    have h4 : G x * (G x / whiteNoiseDensity N (x - c) - 1) = R x - G x := by
      rw [mul_sub, ← mul_div_assoc, hR x, mul_div_cancel_left₀ _ hy.ne', mul_one]
    rw [h4] at h3
    simp only [Pi.sub_apply] at h3
    rw [negMulLog]
    linarith
  have j1 := hG.2.1.const_mul (n / 2 * log (2 * π * N))
  have j2 := hs1.const_mul (2 * N)⁻¹
  have h5 := integral_mono (((j1.add j2).add hG.2.1).sub hRi) hGint hpt
  have k1 := integral_sub ((j1.add j2).add hG.2.1) hRi
  have k2 := integral_add (j1.add j2) hG.2.1
  have k3 := integral_add j1 j2
  simp only [Pi.add_apply, Pi.sub_apply] at h5 k1 k2 k3
  rw [k1, k2, k3, integral_const_mul, integral_const_mul, hs2, hG.2.2, hχ2] at h5
  rw [(diffEntropy_whiteNoiseDensity hN).2]
  have h6 : (2 * N)⁻¹ * (n * N + ∑ i, ∫ w, (σ w i - c i) ^ 2 ∂ρ) =
      n / 2 + (2 * N)⁻¹ * ∑ i, ∫ w, (σ w i - c i) ^ 2 ∂ρ := by
    field_simp
  rw [h6] at h5
  change _ ≤ ∫ x, negMulLog (G x)
  linarith

/-- Integrals against a conditional probability. -/
theorem integral_cond_eq (ρ : Measure W) (A : Set W) (f : W → ℝ) :
    ∫ w, f w ∂(ProbabilityTheory.cond ρ A) = (ρ.real A)⁻¹ * ∫ w in A, f w ∂ρ := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  rfl

omit [IsProbabilityMeasure ρ] in
theorem integrable_cond {A : Set W} (hA : ρ A ≠ 0) {f : W → ℝ} (h : Integrable f ρ) :
    Integrable f (ProbabilityTheory.cond ρ A) :=
  h.restrict.smul_measure (ENNReal.inv_ne_top.2 hA)

/-- The entropy gained from the signal is at least the entropy gained from its part in `A`, times
the probability of `A`. -/
theorem mul_le_diffEntropy_mixture_sub (hσ : Measurable σ) (hN : 0 < N)
    (h₂ : ∀ i, Integrable (fun w ↦ σ w i ^ 2) ρ) {A : Set W} (hA : MeasurableSet A)
    (hA0 : ρ A ≠ 0) :
    ρ.real A * (diffEntropy (mixtureDensity (whiteNoiseDensity N) σ (ProbabilityTheory.cond ρ A)) -
        diffEntropy (whiteNoiseDensity (n := n) N)) ≤
      diffEntropy (mixtureDensity (whiteNoiseDensity N) σ ρ) -
        diffEntropy (whiteNoiseDensity (n := n) N) := by
  have hw : ρ.real A ≠ 0 := by rwa [Ne, measureReal_eq_zero_iff]
  by_cases hc0 : ρ Aᶜ = 0
  · have h1 : ρ.restrict A = ρ := by
      have h : ∀ᵐ w ∂ρ, w ∈ A := mem_ae_iff.2 hc0
      exact Measure.restrict_eq_self_of_ae_mem h
    have h2 : ρ A = 1 := (prob_compl_eq_zero_iff hA).1 hc0
    have h3 : ProbabilityTheory.cond ρ A = ρ := by
      rw [ProbabilityTheory.cond, h1, h2, inv_one, one_smul]
    rw [h3, Measure.real, h2, ENNReal.toReal_one, one_mul]
  have p1 : IsProbabilityMeasure (ProbabilityTheory.cond ρ A) := cond_isProbabilityMeasure hA0
  have p2 : IsProbabilityMeasure (ProbabilityTheory.cond ρ Aᶜ) := cond_isProbabilityMeasure hc0
  have hw' : ρ.real Aᶜ ≠ 0 := by rwa [Ne, measureReal_eq_zero_iff]
  have hsum : ρ.real A + ρ.real Aᶜ = 1 := by rw [measureReal_compl hA]; simp
  have a1 : ∀ i, Integrable (fun w ↦ σ w i ^ 2) (ProbabilityTheory.cond ρ A) := fun i ↦
    integrable_cond hA0 (h₂ i)
  have a2 : ∀ i, Integrable (fun w ↦ σ w i ^ 2) (ProbabilityTheory.cond ρ Aᶜ) := fun i ↦
    integrable_cond hc0 (h₂ i)
  have hmix : ∀ x, mixtureDensity (whiteNoiseDensity N) σ ρ x =
      ρ.real A * mixtureDensity (whiteNoiseDensity N) σ (ProbabilityTheory.cond ρ A) x +
        ρ.real Aᶜ * mixtureDensity (whiteNoiseDensity N) σ (ProbabilityTheory.cond ρ Aᶜ) x := by
    intro x
    simp only [mixtureDensity]
    rw [integral_cond_eq, integral_cond_eq, mul_inv_cancel_left₀ hw, mul_inv_cancel_left₀ hw',
      integral_add_compl hA (integrable_whiteNoiseDensity_sub hσ hN x)]
  have i1 := (integrable_negMulLog_mixtureDensity hσ hN a1).const_mul (ρ.real A)
  have i2 := (integrable_negMulLog_mixtureDensity hσ hN a2).const_mul (ρ.real Aᶜ)
  have h := integral_mono (i1.add i2) (integrable_negMulLog_mixtureDensity hσ hN h₂) fun x ↦ by
    have h3 := concaveOn_negMulLog.2
      (mixtureDensity_pos (ρ := ProbabilityTheory.cond ρ A) hσ hN x).le
      (mixtureDensity_pos (ρ := ProbabilityTheory.cond ρ Aᶜ) hσ hN x).le
      (measureReal_nonneg (μ := ρ) (s := A)) (measureReal_nonneg (μ := ρ) (s := Aᶜ)) hsum
    simp only [smul_eq_mul, ← hmix x] at h3
    exact h3
  have k := integral_add i1 i2
  simp only [Pi.add_apply] at h k
  rw [k, integral_const_mul, integral_const_mul] at h
  have h4 := mul_le_mul_of_nonneg_left (diffEntropy_whiteNoiseDensity_le_mixture hσ hN a2)
    (measureReal_nonneg (μ := ρ) (s := Aᶜ))
  simp only [diffEntropy] at h h4 ⊢
  have h5 : ρ.real Aᶜ = 1 - ρ.real A := by linarith
  rw [h5] at h h4
  linarith

end Mixture

end InformationTheory
