module

public import InformationTheory.ContinuousChannel.LowSignal
public import InformationTheory.ContinuousChannel.LowSignalErgodic
public import InformationTheory.Ensembles.FilterDensity
public import Mathlib.Dynamics.Ergodic.AddCircleAdd
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-! # Noise made of a sinusoid of random phase and white noise

The noise `z_k = √(2a) cos 2π(θk + U) + g_k`, with `U` uniform on a period, `θ` irrational and `g`
white Gaussian noise of power `N₀` independent of `U`, is stationary and ergodic, has mean zero and
the power `a + N₀`. The sinusoid is known once its phase is, so it takes nothing from the capacity
and adds nothing to the entropy per sample: the entropy power is `N₀`, and the capacity under the
average power `P` is `W log ((P + N₀) / N₀)` for every `P`, that of the white noise alone.

## Main statements

* `InformationTheory.channelCapacity_additiveNoiseKernel_conv_le`: an additional independent noise
  does not increase the capacity.
* `InformationTheory.isErgodicSequence_randomPhase`: the noise is stationary and ergodic.
* `InformationTheory.integral_randomPhase`: its mean is `0` and its power `a + N₀`.
* `InformationTheory.hasBlockDensities_randomPhase`,
  `InformationTheory.hasDiffEntropyRate_randomPhase`: its densities and its entropy per sample.
* `InformationTheory.hasCapacityPerTime_randomPhase`: the capacity.
* `InformationTheory.exists_uniform_phase_white_noise`: such `U` and `g` exist.

## Proofs

*Ergodicity.* The noise is a function of the pair of the phase, a point of the circle, and the
sequence `g`. The shift of the noise comes from the product of the rotation of the circle by `θ`,
ergodic for irrational `θ`, and the shift of the independent samples `g_k`.

*Entropy.* The covariance matrix of `n` samples is `N₀ (I + V Vᵀ)`, `V` with two columns, whose
determinant `N₀ⁿ det (I + Vᵀ V)` is at most `N₀ⁿ (1 + na/N₀)²`. The Gaussian density of this
covariance has the largest entropy, so the entropy of `n` samples exceeds that of white noise by at
most `log (1 + na/N₀)`, which is `o(n)`.

*Capacity.* The channel is the channel of the white noise followed by the addition of the sinusoid,
an operation on the received signal, which does not increase the rate. The lower bound
`W log ((P + N₀) / N₀)` is that of any noise of entropy power `N₀`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal

namespace InformationTheory

variable {n : ℕ}

section DataProcessing

/-- Two independent noises added one after the other are the noise of law `ν₁ ∗ ν₂`. -/
theorem additiveNoiseKernel_comp_additiveNoiseKernel (ν₁ ν₂ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    additiveNoiseKernel ν₂ ∘ₖ additiveNoiseKernel ν₁ = additiveNoiseKernel (ν₁ ∗ ν₂) := by
  ext1 x
  have h : ∀ (ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure ν],
      additiveNoiseKernel ν x = Measure.dirac x ∗ ν := fun ν _ ↦ by
    rw [additiveNoiseKernel_apply, Measure.dirac_conv]
  rw [Kernel.comp_apply, additiveNoiseKernel_comp_eq_conv, h, h, Measure.conv_assoc]

/-- An additional independent noise does not increase the capacity. -/
theorem channelCapacity_additiveNoiseKernel_conv_le (ν₁ ν₂ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] {S : Set (Measure (Fin n → ℝ))}
    (hS : ∀ μ ∈ S, IsProbabilityMeasure μ) :
    channelCapacity (additiveNoiseKernel (ν₁ ∗ ν₂)) S ≤
      channelCapacity (additiveNoiseKernel ν₁) S := by
  refine iSup₂_le fun μ hμ ↦ ?_
  have := hS μ hμ
  have h := mutualInfoMeasure_compProd_comp_le μ Kernel.id (additiveNoiseKernel ν₁)
    (additiveNoiseKernel ν₂)
  rw [Kernel.comp_id, additiveNoiseKernel_comp_additiveNoiseKernel, Measure.id_comp] at h
  exact h.trans (le_biSup (fun μ ↦ mutualInfoMeasure (μ ⊗ₘ additiveNoiseKernel ν₁)) hμ)

end DataProcessing

section Sinusoid

/-- The sample of index `k` of the sinusoid of power `a`, of frequency `θ` per sample and of phase
`u`: `√(2a) cos 2π(θk + u)`. -/
noncomputable def phaseSinusoid (a θ : ℝ) (k : ℤ) (u : ℝ) : ℝ :=
  √(2 * a) * cos (2 * π * (θ * k + u))

variable {a θ : ℝ}

theorem continuous_phaseSinusoid (k : ℤ) : Continuous (phaseSinusoid a θ k) := by
  unfold phaseSinusoid; fun_prop

private theorem abs_phaseSinusoid_le (k : ℤ) (u : ℝ) : |phaseSinusoid a θ k u| ≤ √(2 * a) := by
  rw [phaseSinusoid, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  exact mul_le_of_le_one_right (sqrt_nonneg _) (abs_cos_le_one _)

private instance : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
  ⟨by simp⟩

private theorem integral_cos_add_eq_zero {m : ℤ} (hm : m ≠ 0) (φ : ℝ) :
    ∫ u in Set.Ioc (0 : ℝ) 1, cos (2 * π * m * u + φ) = 0 := by
  have hc : 2 * π * m ≠ 0 := mul_ne_zero (by positivity) (by exact_mod_cast hm)
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_add (fun x ↦ cos x) hc, integral_cos]
  rw [show 2 * π * m * 1 + φ = φ + m * (2 * π) by ring, sin_add_int_mul_two_pi]
  simp

theorem integral_phaseSinusoid (k : ℤ) :
    ∫ u in Set.Ioc (0 : ℝ) 1, phaseSinusoid a θ k u = 0 := by
  have h := integral_cos_add_eq_zero one_ne_zero (2 * π * (θ * k))
  have e : ∀ u : ℝ, phaseSinusoid a θ k u =
      √(2 * a) * cos (2 * π * (1 : ℤ) * u + 2 * π * (θ * k)) := fun u ↦ by
    rw [phaseSinusoid]
    congr 2
    push_cast
    ring
  simp_rw [e]
  rw [integral_const_mul, h, mul_zero]

theorem integral_phaseSinusoid_mul (ha : 0 ≤ a) (k l : ℤ) :
    ∫ u in Set.Ioc (0 : ℝ) 1, phaseSinusoid a θ k u * phaseSinusoid a θ l u =
      a * cos (2 * π * (θ * k) - 2 * π * (θ * l)) := by
  have h := integral_cos_add_eq_zero two_ne_zero (2 * π * (θ * k + θ * l))
  have e : ∀ u : ℝ, phaseSinusoid a θ k u * phaseSinusoid a θ l u =
      a * cos (2 * π * (θ * k) - 2 * π * (θ * l)) +
        a * cos (2 * π * (2 : ℤ) * u + 2 * π * (θ * k + θ * l)) := fun u ↦ by
    have h1 : √(2 * a) * √(2 * a) = 2 * a := mul_self_sqrt (by positivity)
    have h2 := cos_sub (2 * π * (θ * k + u)) (2 * π * (θ * l + u))
    have h3 := cos_add (2 * π * (θ * k + u)) (2 * π * (θ * l + u))
    rw [show 2 * π * (θ * k + u) - 2 * π * (θ * l + u) = 2 * π * (θ * k) - 2 * π * (θ * l) by
      ring] at h2
    rw [show 2 * π * (θ * k + u) + 2 * π * (θ * l + u) =
      2 * π * (2 : ℤ) * u + 2 * π * (θ * k + θ * l) by push_cast; ring] at h3
    rw [h2, h3, phaseSinusoid, phaseSinusoid]
    linear_combination (cos (2 * π * (θ * k + u)) * cos (2 * π * (θ * l + u))) * h1
  simp_rw [e]
  rw [integral_add (integrable_const _), integral_const_mul, integral_const_mul, h]
  · simp
  · refine (Continuous.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
    fun_prop

private theorem integrable_sq_phaseSinusoid (k : ℤ) :
    Integrable (fun u ↦ phaseSinusoid a θ k u ^ 2) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
  Integrable.of_bound ((continuous_phaseSinusoid k).pow 2).aestronglyMeasurable (√(2 * a) ^ 2)
    (ae_of_all _ fun u ↦ by
      rw [norm_pow, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_phaseSinusoid_le k u) 2)

/-- `n` successive samples of the sinusoid of phase `u`. -/
private noncomputable def phaseBlock (a θ : ℝ) (n : ℕ) (u : ℝ) : Fin n → ℝ :=
  fun i ↦ phaseSinusoid a θ (i : ℕ) u

private theorem measurable_phaseBlock (a θ : ℝ) (n : ℕ) : Measurable (phaseBlock a θ n) :=
  Measurable.of_eval fun _ ↦ (continuous_phaseSinusoid _).measurable

/-- The density of `n` successive samples of the sinusoid of random phase plus white noise of power
`N`. -/
noncomputable def randomPhaseDensity (a θ N : ℝ) (n : ℕ) : (Fin n → ℝ) → ℝ :=
  mixtureDensity (whiteNoiseDensity N) (fun u i ↦ phaseSinusoid a θ (i : ℕ) u)
    (volume.restrict (Set.Ioc (0 : ℝ) 1))

variable {N : ℝ}

theorem integrable_negMulLog_randomPhaseDensity (hN : 0 < N) (n : ℕ) :
    Integrable fun x ↦ negMulLog (randomPhaseDensity a θ N n x) :=
  integrable_negMulLog_mixtureDensity (measurable_phaseBlock a θ n) hN fun _ ↦
    integrable_sq_phaseSinusoid _

/-- The entropy of `n` samples of the sinusoid of random phase plus white noise exceeds that of the
white noise by at most `log (1 + n a / N)`. -/
theorem diffEntropy_randomPhaseDensity_mem_Icc (ha : 0 ≤ a) (hN : 0 < N) (n : ℕ) :
    diffEntropy (randomPhaseDensity a θ N n) ∈
      Set.Icc (diffEntropy (whiteNoiseDensity (n := n) N))
        (diffEntropy (whiteNoiseDensity (n := n) N) + log (1 + n * (a / N))) := by
  have hσ := measurable_phaseBlock a θ n
  have h₂ : ∀ i, Integrable (fun u ↦ phaseBlock a θ n u i ^ 2)
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) := fun _ ↦ integrable_sq_phaseSinusoid _
  refine ⟨diffEntropy_whiteNoiseDensity_le_mixture hσ hN h₂, ?_⟩
  set r := √(a / N) with hr
  have hr2 : r * r = a / N := mul_self_sqrt (by positivity)
  -- the covariance matrix
  set V : Matrix (Fin n) (Fin 2) ℝ := Matrix.of fun i ↦
    ![r * cos (2 * π * (θ * (i : ℕ))), r * sin (2 * π * (θ * (i : ℕ)))] with hV
  set A : Matrix (Fin n) (Fin n) ℝ := N • (1 + V * V.transpose) with hA
  have hAij : ∀ i j, A i j = N * (1 : Matrix (Fin n) (Fin n) ℝ) i j +
      a * cos (2 * π * (θ * (i : ℕ)) - 2 * π * (θ * (j : ℕ))) := fun i j ↦ by
    simp only [hA, hV, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, cos_sub]
    have : N * (r * r) = a := by rw [hr2]; field_simp
    linear_combination (cos (2 * π * (θ * (i : ℕ))) * cos (2 * π * (θ * (j : ℕ))) +
      sin (2 * π * (θ * (i : ℕ))) * sin (2 * π * (θ * (j : ℕ)))) * this
  have hApos : A.PosDef := by
    have h := Matrix.posSemidef_self_mul_conjTranspose V
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact (Matrix.PosDef.one.add_posSemidef h).smul hN
  have hcross := fun i j ↦ crossMoments_mixtureDensity (c := 0) hσ hN h₂
    (fun i ↦ integral_phaseSinusoid _) i j
  simp only [Pi.zero_apply, sub_zero] at hcross
  have hmax := diffEntropy_le_diffEntropy_gaussianDensity (A := A)
    (isProbDensity_mixtureDensity (ρ := volume.restrict (Set.Ioc (0 : ℝ) 1)) hσ hN)
    (integrable_negMulLog_mixtureDensity hσ hN h₂) (fun i j ↦ (hcross i j).1) fun i j ↦ by
      rw [(hcross i j).2, hAij]
      congr 1
      have h := integral_phaseSinusoid_mul (θ := θ) ha ((i : ℕ) : ℤ) ((j : ℕ) : ℤ)
      simp only [Int.cast_natCast] at h
      exact h
  refine (show diffEntropy (randomPhaseDensity a θ N n) ≤ _ from hmax).trans ?_
  -- its determinant
  have hdetpos := hApos.det_pos
  have hdet : A.det ≤ N ^ n * (1 + n * (a / N)) ^ 2 := by
    rw [hA, Matrix.det_smul, Fintype.card_fin, Matrix.det_one_add_mul_comm, Matrix.det_fin_two]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hN.le n)
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne zero_ne_one, Matrix.one_apply_ne one_ne_zero, zero_add]
    have hsum : ∀ f : Fin n → ℝ, (∀ i, |f i| ≤ 1) →
        0 ≤ ∑ i, r * f i * (r * f i) ∧ ∑ i, r * f i * (r * f i) ≤ n * (a / N) := fun f hf ↦ by
      refine ⟨Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _, ?_⟩
      calc _ ≤ ∑ _i : Fin n, a / N := Finset.sum_le_sum fun i _ ↦ by
            have h1 : f i * f i ≤ 1 := by
              rw [← abs_mul_abs_self]
              exact (mul_le_mul (hf i) (hf i) (abs_nonneg _) zero_le_one).trans (one_mul 1).le
            calc r * f i * (r * f i) = r * r * (f i * f i) := by ring
              _ ≤ r * r * 1 := mul_le_mul_of_nonneg_left h1 (mul_self_nonneg r)
              _ = a / N := by rw [mul_one, hr2]
        _ = _ := by simp
    obtain ⟨h1, h2⟩ := hsum (fun i ↦ cos (2 * π * (θ * (i : ℕ)))) fun i ↦ abs_cos_le_one _
    obtain ⟨h3, h4⟩ := hsum (fun i ↦ sin (2 * π * (θ * (i : ℕ)))) fun i ↦ abs_sin_le_one _
    have e0 : ∀ i, V i 0 = r * cos (2 * π * (θ * (i : ℕ))) := fun i ↦ rfl
    have e1 : ∀ i, V i 1 = r * sin (2 * π * (θ * (i : ℕ))) := fun i ↦ rfl
    have e2 : ∑ i, V i 1 * V i 0 = ∑ i, V i 0 * V i 1 :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [e2]
    simp only [e0, e1]
    set x := ∑ i : Fin n, r * cos (2 * π * (θ * (i : ℕ))) * (r * cos (2 * π * (θ * (i : ℕ))))
    set y := ∑ i : Fin n, r * sin (2 * π * (θ * (i : ℕ))) * (r * sin (2 * π * (θ * (i : ℕ))))
    set z := ∑ i : Fin n, r * cos (2 * π * (θ * (i : ℕ))) * (r * sin (2 * π * (θ * (i : ℕ))))
    have h5 : (1 + x) * (1 + y) ≤ (1 + n * (a / N)) * (1 + n * (a / N)) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    nlinarith [mul_self_nonneg z]
  have h1n : 0 < 1 + n * (a / N) := by positivity
  have hlog : log A.det ≤ n * log N + 2 * log (1 + n * (a / N)) := by
    refine (log_le_log hdetpos hdet).trans_eq ?_
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow]
    push_cast
    ring
  rw [diffEntropy_gaussianDensity hApos.inv, (diffEntropy_whiteNoiseDensity hN).2,
    Matrix.det_nonsing_inv, Ring.inverse_eq_inv', log_mul (by positivity) (by positivity),
    log_rpow (by positivity), log_rpow (by positivity), log_inv,
    log_mul (by positivity) (exp_pos 1).ne', log_exp, log_mul (by positivity) hN.ne']
  linarith

/-- The entropy per sample of the sinusoid of random phase plus white noise of power `N` is that of
the white noise, `(1/2) log 2πeN`. -/
theorem hasDiffEntropyRate_randomPhase (ha : 0 ≤ a) (θ : ℝ) (hN : 0 < N) :
    HasDiffEntropyRate (randomPhaseDensity a θ N) (1 / 2 * log (2 * π * exp 1 * N)) := by
  have hw : ∀ n : ℕ, 0 < n → diffEntropy (whiteNoiseDensity (n := n) N) / n =
      1 / 2 * log (2 * π * exp 1 * N) := fun n hn ↦ by
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [(diffEntropy_whiteNoiseDensity hN).2, show 2 * π * exp 1 * N = 2 * π * N * exp 1 by ring,
      log_mul (by positivity) (exp_pos 1).ne', log_exp]
    field_simp
  have hlog : ∀ n : ℕ, 0 < n → log (1 + n * (a / N)) / n ≤ 2 * √(a / N) / √n := fun n hn ↦ by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    set s := √(n * (a / N)) with hs
    have hs0 : 0 ≤ s := sqrt_nonneg _
    have hs2 : s ^ 2 = n * (a / N) := sq_sqrt (by positivity)
    have h1 : log (1 + n * (a / N)) ≤ 2 * s := by
      calc log (1 + n * (a / N)) ≤ log ((1 + s) ^ 2) :=
            log_le_log (by positivity) (by nlinarith)
        _ = 2 * log (1 + s) := by rw [log_pow]; norm_num
        _ ≤ 2 * s := by linarith [log_le_sub_one_of_pos (show 0 < 1 + s by positivity)]
    rw [div_le_div_iff₀ hn' (sqrt_pos.2 hn')]
    calc log (1 + n * (a / N)) * √n ≤ 2 * s * √n :=
          mul_le_mul_of_nonneg_right h1 (sqrt_nonneg _)
      _ = 2 * √(a / N) * (√n * √n) := by rw [hs, sqrt_mul hn'.le]; ring
      _ = 2 * √(a / N) * n := by rw [mul_self_sqrt hn'.le]
  have hz : Tendsto (fun n : ℕ ↦ 1 / 2 * log (2 * π * exp 1 * N) + 2 * √(a / N) / √n) atTop
      (𝓝 (1 / 2 * log (2 * π * exp 1 * N))) := by
    have h := (tendsto_const_nhds (x := 2 * √(a / N))).div_atTop
      (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using h.const_add (1 / 2 * log (2 * π * exp 1 * N))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [← hw n hn]
    exact div_le_div_of_nonneg_right (diffEntropy_randomPhaseDensity_mem_Icc ha hN n).1
      (Nat.cast_nonneg n)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    calc diffEntropy (randomPhaseDensity a θ N n) / n
        ≤ (diffEntropy (whiteNoiseDensity (n := n) N) + log (1 + n * (a / N))) / n :=
          div_le_div_of_nonneg_right (diffEntropy_randomPhaseDensity_mem_Icc ha hN n).2
            (Nat.cast_nonneg n)
      _ = 1 / 2 * log (2 * π * exp 1 * N) + log (1 + n * (a / N)) / n := by rw [add_div, hw n hn]
      _ ≤ _ := add_le_add le_rfl (hlog n hn)

end Sinusoid

section Noise

variable {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
  {U : Ω → ℝ} {G : ℤ → Ω → ℝ} {a θ N : ℝ}

/-- The joint law of the phase and of the white noise. -/
private theorem map_phase_noise_eq (hU : HasLaw U (volume.restrict (Set.Ioc 0 1)) prob)
    (hGm : ∀ k, Measurable (G k)) (hG : ∀ k, HasLaw (G k) (gaussianReal 0 N.toNNReal) prob)
    (hind : iIndepFun G prob) (hUG : IndepFun U (fun ω k ↦ G k ω) prob) :
    prob.map (fun ω ↦ (U ω, fun k ↦ G k ω)) =
      (volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (gaussianSequence N) := by
  have hGm' : Measurable fun ω k ↦ G k ω := Measurable.of_eval hGm
  rw [(indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hGm'.aemeasurable).1 hUG, hU.map_eq,
    (iIndepFun_iff_map_fun_eq_infinitePi_map hGm).1 hind]
  simp_rw [(hG _).map_eq]
  rfl

/-- The sinusoid of random phase plus white noise is a stationary and ergodic sequence. -/
theorem isErgodicSequence_randomPhase (hθ : Irrational θ) (hUm : Measurable U)
    (hU : HasLaw U (volume.restrict (Set.Ioc 0 1)) prob)
    (hGm : ∀ k, Measurable (G k)) (hG : ∀ k, HasLaw (G k) (gaussianReal 0 N.toNNReal) prob)
    (hind : iIndepFun G prob) (hUG : IndepFun U (fun ω k ↦ G k ω) prob) :
    IsStationarySequence (fun k ω ↦ phaseSinusoid a θ k (U ω) + G k ω) prob ∧
      IsErgodicSequence (fun k ω ↦ phaseSinusoid a θ k (U ω) + G k ω) prob := by
  suffices h : IsErgodicSequence (fun k ω ↦ phaseSinusoid a θ k (U ω) + G k ω) prob from
    ⟨h.toMeasurePreserving, h⟩
  -- the noise as a function of a point of the circle and of the white noise
  set F : UnitAddCircle × (ℤ → ℝ) → ℤ → ℝ := fun p k ↦
    √(2 * a) * (fourier 1 (p.1 + ((θ * k : ℝ) : UnitAddCircle)) : ℂ).re + p.2 k with hF
  have hFm : Measurable F := Measurable.of_eval fun k ↦ by
    have hc : Continuous fun x : UnitAddCircle ↦
        √(2 * a) * (fourier 1 (x + ((θ * k : ℝ) : UnitAddCircle)) : ℂ).re := by fun_prop
    exact (hc.measurable.comp measurable_fst).add ((measurable_pi_apply k).comp measurable_snd)
  have hvol : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    ⟨by simp [AddCircle.measure_univ]⟩
  set T : UnitAddCircle → UnitAddCircle := (· + (θ : UnitAddCircle)) with hT
  have hrot : Ergodic T volume := by
    refine AddCircle.ergodic_add_right.2 (AddCircle.denseRange_zsmul_iff.1 ?_)
    exact AddCircle.denseRange_zsmul_coe_iff.2 (by simpa using hθ)
  have hprod := ergodic_prodMap_iid_shift (gaussianReal 0 N.toNNReal) hrot
  have hmk := UnitAddCircle.measurePreserving_mk 0
  rw [zero_add] at hmk
  have hlaw : sampleLaw (fun k ω ↦ phaseSinusoid a θ k (U ω) + G k ω) prob =
      ((volume : Measure UnitAddCircle).prod (gaussianSequence N)).map F := by
    have hid : MeasurePreserving (id : (ℤ → ℝ) → ℤ → ℝ) (gaussianSequence N)
      (gaussianSequence N) := MeasurePreserving.id _
    have hpair : Measurable fun ω ↦ (U ω, fun k ↦ G k ω) := hUm.prodMk (Measurable.of_eval hGm)
    rw [← (hmk.prod hid).map_eq, ← map_phase_noise_eq hU hGm hG hind hUG,
      Measure.map_map hFm (hmk.prod hid).measurable,
      Measure.map_map (hFm.comp (hmk.prod hid).measurable) hpair, sampleLaw]
    congr 1
    funext ω k
    simp only [Function.comp_apply, Prod.map_apply, id, hF, phaseSinusoid]
    rw [← AddCircle.coe_add, re_fourier_coe]
    congr 3
    push_cast
    ring
  rw [IsErgodicSequence, hlaw]
  refine (hFm.measurePreserving _).ergodic_of_ergodic_semiconj hprod
    (Measurable.of_eval fun _ ↦ measurable_pi_apply _) fun p ↦ ?_
  funext k
  have h : p.1 + (θ : UnitAddCircle) + ((θ * k : ℝ) : UnitAddCircle) =
      p.1 + ((θ * (k + 1 : ℤ) : ℝ) : UnitAddCircle) := by
    rw [add_assoc, ← AddCircle.coe_add]
    congr 2
    push_cast
    ring
  simp only [hF, hT, Prod.map_fst, Prod.map_snd, sampleShift, h]

/-- The mean of the noise is `0` and its power is `a + N`. -/
theorem integral_randomPhase (ha : 0 ≤ a) (hN : 0 ≤ N) (hUm : Measurable U)
    (hU : HasLaw U (volume.restrict (Set.Ioc 0 1)) prob)
    (hG : ∀ k, HasLaw (G k) (gaussianReal 0 N.toNNReal) prob)
    (hUG : IndepFun U (fun ω k ↦ G k ω) prob) (k : ℤ) :
    ∫ ω, (phaseSinusoid a θ k (U ω) + G k ω) ∂prob = 0 ∧
      Integrable (fun ω ↦ (phaseSinusoid a θ k (U ω) + G k ω) ^ 2) prob ∧
      ∫ ω, (phaseSinusoid a θ k (U ω) + G k ω) ^ 2 ∂prob = a + N := by
  have hsm : Measurable fun ω ↦ phaseSinusoid a θ k (U ω) :=
    (continuous_phaseSinusoid k).measurable.comp hUm
  have hs1 : ∫ ω, phaseSinusoid a θ k (U ω) ∂prob = 0 := by
    have h := hU.integral_comp (f := phaseSinusoid a θ k)
      (continuous_phaseSinusoid k).aestronglyMeasurable
    exact h.trans (integral_phaseSinusoid k)
  have hs2 : ∫ ω, phaseSinusoid a θ k (U ω) ^ 2 ∂prob = a := by
    have h := hU.integral_comp (f := fun u ↦ phaseSinusoid a θ k u ^ 2)
      ((continuous_phaseSinusoid k).pow 2).aestronglyMeasurable
    refine h.trans ?_
    simp_rw [sq]
    rw [integral_phaseSinusoid_mul ha, sub_self, cos_zero, mul_one]
  have hsi : MemLp (fun ω ↦ phaseSinusoid a θ k (U ω)) 2 prob :=
    MemLp.of_bound hsm.aestronglyMeasurable √(2 * a) (ae_of_all _ fun ω ↦
      abs_phaseSinusoid_le k (U ω))
  have hgL : MemLp (G k) 2 prob := by
    have h := memLp_id_gaussianReal (μ := 0) (v := N.toNNReal) 2
    rw [← (hG k).map_eq, memLp_map_measure_iff aestronglyMeasurable_id (hG k).aemeasurable] at h
    exact h
  have hg1 : ∫ ω, G k ω ∂prob = 0 := by rw [(hG k).integral_eq, integral_id_gaussianReal]
  have hg2 : ∫ ω, G k ω ^ 2 ∂prob = N := by
    have h := (hG k).variance_eq
    rw [variance_id_gaussianReal, variance_of_integral_eq_zero (hG k).aemeasurable hg1,
      Real.coe_toNNReal N hN] at h
    exact h
  have hindk : IndepFun (fun ω ↦ phaseSinusoid a θ k (U ω)) (G k) prob :=
    hUG.comp (continuous_phaseSinusoid k).measurable (measurable_pi_apply k)
  have hcross : ∫ ω, phaseSinusoid a θ k (U ω) * G k ω ∂prob = 0 := by
    rw [hindk.integral_fun_mul_eq_mul_integral hsm.aestronglyMeasurable
      (hG k).aemeasurable.aestronglyMeasurable, hs1, zero_mul]
  have hcrossi : Integrable (fun ω ↦ phaseSinusoid a θ k (U ω) * G k ω) prob :=
    hsi.integrable_mul hgL
  refine ⟨?_, (hsi.add hgL).integrable_sq, ?_⟩
  · rw [integral_add (hsi.integrable one_le_two) (hgL.integrable one_le_two), hs1, hg1, add_zero]
  · have e : ∀ ω, (phaseSinusoid a θ k (U ω) + G k ω) ^ 2 = phaseSinusoid a θ k (U ω) ^ 2 +
        2 * (phaseSinusoid a θ k (U ω) * G k ω) + G k ω ^ 2 := fun ω ↦ by ring
    simp_rw [e]
    have hi : Integrable (fun ω ↦ phaseSinusoid a θ k (U ω) ^ 2 +
        2 * (phaseSinusoid a θ k (U ω) * G k ω)) prob :=
      hsi.integrable_sq.add (hcrossi.const_mul 2)
    rw [integral_add hi hgL.integrable_sq,
      integral_add hsi.integrable_sq (hcrossi.const_mul 2), integral_const_mul, hcross, hs2, hg2]
    ring

/-- The law of `n` successive samples: that of the sinusoid of random phase convolved with that of
white noise. -/
private theorem map_sampleBlock_randomPhase (hUm : Measurable U)
    (hU : HasLaw U (volume.restrict (Set.Ioc 0 1)) prob)
    (hGm : ∀ k, Measurable (G k)) (hG : ∀ k, HasLaw (G k) (gaussianReal 0 N.toNNReal) prob)
    (hind : iIndepFun G prob) (hUG : IndepFun U (fun ω k ↦ G k ω) prob) (n : ℕ) :
    prob.map (sampleBlock (fun k ω ↦ phaseSinusoid a θ k (U ω) + G k ω) n) =
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).map (phaseBlock a θ n)) ∗ whiteNoise n N := by
  have hs := measurable_phaseBlock a θ n
  have hw : Measurable fun (y : ℤ → ℝ) (i : Fin n) ↦ y (i : ℕ) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have h1 : IndepFun (fun ω ↦ phaseBlock a θ n (U ω)) (sampleBlock G n) prob := hUG.comp hs hw
  have h2 : prob.map (sampleBlock G n) = whiteNoise n N := by
    rw [map_sampleBlock_eq_pi_of_iIndepFun hGm hind fun k ↦
      ⟨(hG k).aemeasurable, (hG 0).aemeasurable, (hG k).map_eq.trans (hG 0).map_eq.symm⟩,
      (hG 0).map_eq]
    rfl
  have h3 : prob.map (fun ω ↦ phaseBlock a θ n (U ω)) =
      (volume.restrict (Set.Ioc (0 : ℝ) 1)).map (phaseBlock a θ n) := by
    rw [← hU.map_eq, Measure.map_map hs hUm]
    rfl
  have hsU : Measurable fun ω ↦ phaseBlock a θ n (U ω) := hs.comp hUm
  rw [← h2, ← h3, Measure.conv, ← (indepFun_iff_map_prod_eq_prod_map_map hsU.aemeasurable
    (measurable_sampleBlock hGm n).aemeasurable).1 h1, Measure.map_map measurable_add
    (hsU.prodMk (measurable_sampleBlock hGm n))]
  rfl

/-- The densities of the blocks of samples. -/
theorem hasBlockDensities_randomPhase (hN : 0 < N) (hUm : Measurable U)
    (hU : HasLaw U (volume.restrict (Set.Ioc 0 1)) prob)
    (hGm : ∀ k, Measurable (G k)) (hG : ∀ k, HasLaw (G k) (gaussianReal 0 N.toNNReal) prob)
    (hind : iIndepFun G prob) (hUG : IndepFun U (fun ω k ↦ G k ω) prob) :
    HasBlockDensities (fun k ω ↦ phaseSinusoid a θ k (U ω) + G k ω) prob
      (randomPhaseDensity a θ N) := by
  intro n
  have hs := measurable_phaseBlock a θ n
  have hd := isProbDensity_mixtureDensity (ρ := volume.restrict (Set.Ioc (0 : ℝ) 1)) hs hN
  have := (Measure.isProbabilityMeasure_map_iff (μ := volume.restrict (Set.Ioc (0 : ℝ) 1))
    hs.aemeasurable).2 inferInstance
  refine ⟨hd.1, hd.2.1.1.aemeasurable, ?_⟩
  rw [map_sampleBlock_randomPhase hUm hU hGm hG hind hUG n, ← additiveNoiseKernel_comp_eq_conv,
    whiteNoise_eq_withDensity_whiteNoiseDensity hN, additiveNoiseKernel_comp_withDensity _
      (measurable_whiteNoiseDensity N) (isProbDensity_whiteNoiseDensity hN)]
  congr 1
  funext y
  congr 1
  have hm : Measurable fun x ↦ whiteNoiseDensity N (y - x) :=
    (measurable_whiteNoiseDensity N).comp (measurable_const.sub measurable_id)
  exact integral_map hs.aemeasurable hm.aestronglyMeasurable

/-- The capacity per unit of time under the average power `P` is `W log ((P + N) / N)`, that of the
white noise without the sinusoid. -/
theorem hasCapacityPerTime_randomPhase (ha : 0 ≤ a) (hθ : Irrational θ) (hN : 0 < N)
    (hUm : Measurable U) (hU : HasLaw U (volume.restrict (Set.Ioc 0 1)) prob)
    (hGm : ∀ k, Measurable (G k)) (hG : ∀ k, HasLaw (G k) (gaussianReal 0 N.toNNReal) prob)
    (hind : iIndepFun G prob) (hUG : IndepFun U (fun ω k ↦ G k ω) prob) {P W : ℝ} (hP : 0 ≤ P)
    (hW : 0 < W) :
    HasCapacityPerTime (fun n ↦ additiveNoiseKernel
        (prob.map (sampleBlock (fun k ω ↦ phaseSinusoid a θ k (U ω) + G k ω) n)))
      (fun n ↦ powerConstraint n P) W (W * log ((P + N) / N)) := by
  set Z : ℤ → Ω → ℝ := fun k ω ↦ phaseSinusoid a θ k (U ω) + G k ω with hZdef
  have hZ : ∀ k, Measurable (Z k) := fun k ↦
    ((continuous_phaseSinusoid k).measurable.comp hUm).add (hGm k)
  have hstat := (isErgodicSequence_randomPhase (a := a) hθ hUm hU hGm hG hind hUG).1
  have hq := hasBlockDensities_randomPhase (a := a) (θ := θ) hN hUm hU hGm hG hind hUG
  have hqint := integrable_negMulLog_randomPhaseDensity (a := a) (θ := θ) hN
  have hH := hasDiffEntropyRate_randomPhase ha θ hN
  have hmom := integral_randomPhase (θ := θ) ha hN.le hUm hU hG hUG
  obtain ⟨C, hC⟩ := exists_hasCapacityPerTime_additiveNoise hZ hstat hq hqint hH (hmom 0).2.1 hP hW
  have hE : entropyPowerOf (1 / 2 * log (2 * π * exp 1 * N)) = N := by
    rw [entropyPowerOf, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul,
      exp_log (by positivity)]
    field_simp
  -- the bound of any noise of entropy power `N`
  have hav : Tendsto (fun n : ℕ ↦ (∑ i : Fin n, ∫ ω, Z (i : ℕ) ω ^ 2 ∂prob) / n) atTop
      (𝓝 (a + N)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hZ₂ : ∀ k, ∫ ω, Z k ω ^ 2 ∂prob = a + N := fun k ↦ (hmom k).2.2
    simp only [hZ₂, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hlow := (hC.mem_Icc_of_additiveNoise hZ hq hqint hH (fun k ↦ (hmom k).2.1) hav hP hW).1
  rw [hE] at hlow
  -- the sinusoid does not increase the capacity
  have hwhite := hasCapacityPerTime_whiteNoise hP hN hW
  have hle : ENNReal.ofReal C ≤ ENNReal.ofReal (W * log ((P + N) / N)) := by
    refine le_of_tendsto_of_tendsto' hC.2 hwhite.2 fun T ↦ ENNReal.div_le_div_right ?_ _
    have := (Measure.isProbabilityMeasure_map_iff (μ := volume.restrict (Set.Ioc (0 : ℝ) 1))
      (measurable_phaseBlock a θ ⌊2 * W * T⌋₊).aemeasurable).2 inferInstance
    have hmap := map_sampleBlock_randomPhase (a := a) (θ := θ) hUm hU hGm hG hind hUG
      ⌊2 * W * T⌋₊
    rw [Measure.conv_comm] at hmap
    simp only [hZdef, hmap]
    exact channelCapacity_additiveNoiseKernel_conv_le _ _ fun μ hμ ↦ hμ.1
  rw [ENNReal.ofReal_le_ofReal_iff hwhite.1] at hle
  rwa [le_antisymm hle hlow] at hC

/-- There are a phase uniform on a period and a white Gaussian noise of power `N` independent of
it. -/
theorem exists_uniform_phase_white_noise (N : ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (prob : Measure Ω) (_ : IsProbabilityMeasure prob)
      (U : Ω → ℝ) (G : ℤ → Ω → ℝ), Measurable U ∧
        HasLaw U (volume.restrict (Set.Ioc 0 1)) prob ∧ (∀ k, Measurable (G k)) ∧
        (∀ k, HasLaw (G k) (gaussianReal 0 N.toNNReal) prob) ∧ iIndepFun G prob ∧
        IndepFun U (fun ω k ↦ G k ω) prob := by
  set ρ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  have hsnd : (ρ.prod (gaussianSequence N)).map Prod.snd = gaussianSequence N :=
    measurePreserving_snd.map_eq
  have hm : ∀ k : ℤ, Measurable fun ω : ℝ × (ℤ → ℝ) ↦ ω.2 k := fun k ↦
    (measurable_pi_apply k).comp measurable_snd
  have hlaw : ∀ k : ℤ, (ρ.prod (gaussianSequence N)).map (fun ω ↦ ω.2 k) =
      gaussianReal 0 N.toNNReal := fun k ↦ by
    rw [← (hasLaw_coordSequence N k).map_eq, ← hsnd,
      Measure.map_map (measurable_coordSequence k) measurable_snd, hsnd]
    rfl
  refine ⟨ℝ × (ℤ → ℝ), inferInstance, ρ.prod (gaussianSequence N), inferInstance, Prod.fst,
    fun k ω ↦ ω.2 k, measurable_fst,
    ⟨measurable_fst.aemeasurable, measurePreserving_fst.map_eq⟩, hm,
    fun k ↦ ⟨(hm k).aemeasurable, hlaw k⟩, ?_, indepFun_prod measurable_id measurable_id⟩
  refine (iIndepFun_iff_map_fun_eq_infinitePi_map hm).2 ?_
  simp_rw [hlaw]
  exact hsnd

end Noise

end InformationTheory
