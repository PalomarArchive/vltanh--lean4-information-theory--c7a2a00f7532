module

public import InformationTheory.Ensembles.Equipartition
public import InformationTheory.Ensembles.PositiveForm
public import InformationTheory.Ensembles.Samples
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # The entropy per sample behind a filter of finite response

A filter of finite response is a polynomial `A` in the shift: `w (ω) = ∑ₗ aₗ x (T^l ω)`. On `n`
successive samples, up to a bounded number of them at one end, it acts as the cyclic convolution
`(M u)ᵢ = ∑ₗ aₗ u_{(i + l) mod n}`, a linear transformation that is diagonal in the discrete
frequencies `k / n`: its Jacobian is `∏ₖ |A(e^{2πik/n})|` (`abs_det_cyclicFilter`), and `1/n` times
the logarithm of the Jacobian tends to `∫₀¹ log |A(e^{2πiν})| dν` when `A` has no zero on the
circle (`tendsto_log_det_cyclicFilter`). This is the argument of Shannon (1948) for the entropy of a
filtered ensemble.

By Gibbs's inequality with a density on `ℝⁿ` that is, in the coordinates `M u`, a product over
blocks of length `N` of a density `γ e^f`, `γ` the standard Gaussian density, the entropy per sample
of `x` is at most that of the filtered sequence, estimated with `γ e^f`, minus this limit
(`eventually_diffEntropy_div_le_filter`). The filtered sequence is not assumed to have densities.

## Main definitions

* `InformationTheory.cyclicFilter`, `InformationTheory.logGain`, `InformationTheory.finiteFilter`
* `InformationTheory.gaussCost`

## Main statements

* `InformationTheory.abs_det_cyclicFilter`, `InformationTheory.tendsto_log_det_cyclicFilter`
* `InformationTheory.eventually_diffEntropy_div_le_filter`
-/

@[expose] public section

open MeasureTheory Real ProbabilityTheory Filter Topology Matrix Polynomial

namespace InformationTheory

section Jacobian

/-- The matrix of the cyclic convolution `(M u)ᵢ = ∑ₗ aₗ u_{(i + l) mod n}`. -/
noncomputable def cyclicFilter (A : ℝ[X]) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ ∑ l ∈ Finset.range (A.natDegree + 1), if ((i : ℕ) + l) % n = j then A.coeff l else 0

theorem cyclicFilter_mulVec (A : ℝ[X]) {n : ℕ} (hn : 0 < n) (u : Fin n → ℝ) (i : Fin n) :
    (cyclicFilter A n *ᵥ u) i = ∑ l ∈ Finset.range (A.natDegree + 1),
      A.coeff l * u ⟨((i : ℕ) + l) % n, Nat.mod_lt _ hn⟩ := by
  simp only [Matrix.mulVec, dotProduct, cyclicFilter, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_eq_single ⟨((i : ℕ) + l) % n, Nat.mod_lt _ hn⟩]
  · simp
  · intro j _ hj
    rw [ite_eq_right, zero_mul]
    exact fun h ↦ hj (Fin.ext h.symm)
  · simp

/-- **The Jacobian of a cyclic convolution** is the product of the moduli of its characteristic at
the frequencies `k / n`: the transformation is diagonal in frequency. -/
theorem abs_det_cyclicFilter (A : ℝ[X]) {n : ℕ} (hn : 0 < n) :
    |(cyclicFilter A n).det| =
      ∏ k ∈ Finset.range n, ‖aeval (Complex.exp (2 * π * Complex.I * (k / n))) A‖ := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  set z : Fin n → ℂ := fun k ↦ Complex.exp (2 * π * Complex.I * ((k : ℕ) / n)) with hz
  have hzn : ∀ k, z k ^ n = 1 := fun k ↦ by
    rw [hz, ← Complex.exp_natCast_mul]
    refine Complex.exp_eq_one_iff.2 ⟨(k : ℕ), ?_⟩
    push_cast
    field_simp
  have hzpow : ∀ k m, z k ^ (m % n) = z k ^ m := fun k m ↦ by
    conv_rhs => rw [← Nat.mod_add_div m n, pow_add, pow_mul, hzn, one_pow, mul_one]
  have hinj : Function.Injective z := by
    intro a b hab
    have hprim := Complex.isPrimitiveRoot_exp n hn.ne'
    have h1 : ∀ k : Fin n, z k = Complex.exp (2 * π * Complex.I / n) ^ (k : ℕ) := fun k ↦ by
      change Complex.exp (2 * π * Complex.I * (((k : ℕ) : ℂ) / n)) = _
      rw [← Complex.exp_natCast_mul]
      congr 1
      ring
    rw [h1, h1] at hab
    exact Fin.ext (hprim.pow_inj a.2 b.2 hab)
  set V : Matrix (Fin n) (Fin n) ℂ := (Matrix.vandermonde z)ᵀ with hV
  have hVdet : V.det ≠ 0 := by
    rw [hV, Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.2 hinj
  have hmul : (cyclicFilter A n).map (algebraMap ℝ ℂ) * V =
      V * Matrix.diagonal fun k ↦ aeval (z k) A := by
    ext i k
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    have h1 : ∀ j : Fin n, (cyclicFilter A n).map (algebraMap ℝ ℂ) i j * V j k =
        ∑ l ∈ Finset.range (A.natDegree + 1),
          if ((i : ℕ) + l) % n = j then (A.coeff l : ℂ) * z k ^ (j : ℕ) else 0 := fun j ↦ by
      rw [Matrix.map_apply, cyclicFilter, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      split_ifs <;> simp [hV, Matrix.vandermonde_apply]
    rw [Finset.sum_congr rfl fun j _ ↦ h1 j, Finset.sum_comm, aeval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_eq_single ⟨((i : ℕ) + l) % n, Nat.mod_lt _ hn⟩]
    · simp only [ite_true, hzpow, pow_add, hV, Matrix.transpose_apply, Matrix.vandermonde_apply,
        Complex.real_smul]
      ring
    · intro j _ hj
      exact ite_eq_right fun h ↦ hj (Fin.ext h.symm)
    · simp
  have h2 := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm, mul_right_inj' hVdet, Matrix.det_diagonal] at h2
  have h3 : ((cyclicFilter A n).map (algebraMap ℝ ℂ)).det = ((cyclicFilter A n).det : ℂ) :=
    ((algebraMap ℝ ℂ).map_det _).symm
  rw [h3] at h2
  have h4 := congrArg norm h2
  rw [Complex.norm_real, norm_prod, Real.norm_eq_abs] at h4
  rw [h4, ← Fin.prod_univ_eq_prod_range fun k ↦
    ‖aeval (Complex.exp (2 * π * Complex.I * ((k : ℂ) / n))) A‖]

/-- The Riemann sums of a continuous function on `[0, 1]` tend to its integral. -/
theorem tendsto_riemannSum {F : ℝ → ℝ} (hF : Continuous F) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, F (k / n)) atTop
      (𝓝 (∫ ν in (0 : ℝ)..1, F ν)) := by
  have huc := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
    hF.continuousOn
  refine Metric.tendsto_atTop'.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 2) (by positivity)
  obtain ⟨M, hM⟩ := exists_nat_gt δ⁻¹
  refine ⟨M, fun n hn ↦ ?_⟩
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hnδ : (n : ℝ)⁻¹ < δ := by
    rw [inv_lt_comm₀ hn' hδ]
    exact hM.trans (by exact_mod_cast hn)
  have hsplit : ∫ ν in (0 : ℝ)..1, F ν =
      ∑ k ∈ Finset.range n, ∫ ν in (k / n : ℝ)..((k + 1 : ℕ) / n : ℝ), F ν := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ ↦ (k / n : ℝ))
      fun k _ ↦ hF.intervalIntegrable _ _]
    simp [hn'.ne']
  have hterm : ∀ k ∈ Finset.range n,
      |(n : ℝ)⁻¹ * F (k / n) - ∫ ν in (k / n : ℝ)..((k + 1 : ℕ) / n : ℝ), F ν| ≤
        ε / 2 * (n : ℝ)⁻¹ := by
    intro k hk
    have hk' : ((k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Finset.mem_range.1 hk
    have hlen : ((k + 1 : ℕ) / n : ℝ) - k / n = (n : ℝ)⁻¹ := by push_cast; field_simp; ring
    have h1 : (n : ℝ)⁻¹ * F (k / n) = ∫ _ν in (k / n : ℝ)..((k + 1 : ℕ) / n : ℝ), F (k / n) := by
      rw [intervalIntegral.integral_const, hlen, smul_eq_mul]
    rw [h1, ← intervalIntegral.integral_sub intervalIntegrable_const (hF.intervalIntegrable _ _),
      ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2) fun ν hν ↦ ?_).trans_eq
      (by rw [hlen, abs_of_pos (inv_pos.2 hn')])
    have hle : (k / n : ℝ) ≤ (k + 1 : ℕ) / n := by push_cast; gcongr; linarith
    rw [Set.uIoc_of_le hle] at hν
    have hk0 : (0 : ℝ) ≤ k / n := by positivity
    have hk1 : ((k + 1 : ℕ) / n : ℝ) ≤ 1 := (div_le_one hn').2 hk'
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    refine (h _ ⟨hk0, hle.trans hk1⟩ ν ⟨hk0.trans hν.1.le, hν.2.trans hk1⟩ ?_).le
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 hν.1)]
    linarith [hν.2]
  rw [Real.dist_eq, hsplit, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)) ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have : (n : ℝ) * (ε / 2 * (n : ℝ)⁻¹) = ε / 2 := by field_simp
  rw [this]
  linarith

/-- The mean over the frequencies of the logarithm of the gain, `∫₀¹ log |A(e^{2πiν})| dν`. -/
noncomputable def logGain (A : ℝ[X]) : ℝ :=
  ∫ ν in (0 : ℝ)..1, log ‖aeval (Complex.exp (2 * π * Complex.I * ν)) A‖

/-- The filter has no zero on the circle. -/
def NoZeroOnCircle (A : ℝ[X]) : Prop :=
  ∀ ν : ℝ, aeval (Complex.exp (2 * π * Complex.I * ν)) A ≠ 0

theorem continuous_aeval_exp (A : ℝ[X]) :
    Continuous fun ν : ℝ ↦ aeval (Complex.exp (2 * π * Complex.I * ν)) A := by
  have : Continuous fun z : ℂ ↦ aeval z A := by
    simp only [aeval_eq_sum_range]
    fun_prop
  exact this.comp (by fun_prop)

theorem abs_det_cyclicFilter_pos {A : ℝ[X]} (hA : NoZeroOnCircle A) {n : ℕ} (hn : 0 < n) :
    0 < |(cyclicFilter A n).det| := by
  rw [abs_det_cyclicFilter A hn]
  refine Finset.prod_pos fun k _ ↦ norm_pos_iff.2 ?_
  have := hA (k / n)
  push_cast at this
  exact this

/-- `1/n` times the logarithm of the Jacobian tends to the mean of the logarithm of the gain. -/
theorem tendsto_log_det_cyclicFilter {A : ℝ[X]} (hA : NoZeroOnCircle A) :
    Tendsto (fun n : ℕ ↦ log |(cyclicFilter A n).det| / n) atTop (𝓝 (logGain A)) := by
  have hc : Continuous fun ν : ℝ ↦ log ‖aeval (Complex.exp (2 * π * Complex.I * ν)) A‖ :=
    (continuous_aeval_exp A).norm.log fun ν ↦ norm_ne_zero_iff.2 (hA ν)
  refine (tendsto_riemannSum hc).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [abs_det_cyclicFilter A hn, log_prod fun k _ ↦ ?_, div_eq_inv_mul]
  · push_cast
    rfl
  · have := hA (k / n)
    push_cast at this
    exact norm_ne_zero_iff.2 this

end Jacobian

section Density

/-- The standard Gaussian density. -/
noncomputable def stdGauss (t : ℝ) : ℝ :=
  gaussianPDFReal 0 1 t

theorem neg_log_stdGauss (t : ℝ) : -log (stdGauss t) = 1 / 2 * log (2 * π) + t ^ 2 / 2 := by
  have h := log_gaussianPDFReal_zero one_pos t
  rw [Real.toNNReal_one] at h
  rw [stdGauss, h]
  ring_nf

theorem stdGauss_pos (t : ℝ) : 0 < stdGauss t :=
  gaussianPDFReal_pos _ _ _ one_ne_zero

theorem measurable_stdGauss : Measurable stdGauss :=
  measurable_gaussianPDFReal _ _

theorem lintegral_stdGauss : ∫⁻ t, ENNReal.ofReal (stdGauss t) = 1 := by
  exact lintegral_gaussianPDFReal_eq_one 0 one_ne_zero

variable {N : ℕ}

/-- The density `γ e^f` on `ℝᴺ`, `γ` the standard Gaussian density. -/
noncomputable def gaussBlock (f : (Fin N → ℝ) → ℝ) (v : Fin N → ℝ) : ℝ :=
  (∏ i, stdGauss (v i)) * exp (f v)

/-- `-log (γ e^f)`. -/
noncomputable def gaussCost (f : (Fin N → ℝ) → ℝ) (v : Fin N → ℝ) : ℝ :=
  ∑ i, (1 / 2 * log (2 * π) + v i ^ 2 / 2) - f v

theorem gaussBlock_pos (f : (Fin N → ℝ) → ℝ) (v : Fin N → ℝ) : 0 < gaussBlock f v :=
  mul_pos (Finset.prod_pos fun _ _ ↦ stdGauss_pos _) (exp_pos _)

theorem neg_log_gaussBlock (f : (Fin N → ℝ) → ℝ) (v : Fin N → ℝ) :
    -log (gaussBlock f v) = gaussCost f v := by
  rw [gaussBlock, log_mul (Finset.prod_pos fun _ _ ↦ stdGauss_pos _).ne' (exp_pos _).ne', log_exp,
    log_prod fun i _ ↦ (stdGauss_pos _).ne', neg_add, ← Finset.sum_neg_distrib, gaussCost,
    ← sub_eq_add_neg]
  simp only [neg_log_stdGauss]

theorem measurable_gaussBlock {f : (Fin N → ℝ) → ℝ} (hf : Measurable f) :
    Measurable (gaussBlock f) :=
  (Finset.measurable_fun_prod _ fun i _ ↦ measurable_stdGauss.comp (measurable_pi_apply i)).mul
    (measurable_exp.comp hf)

/-- The product density on the first `k N + e` terms of a sequence: `k` blocks of density `γ e^f`,
then `e` terms of density `γ`. -/
noncomputable def blockProduct (f : (Fin N → ℝ) → ℝ) (e : ℕ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, w => ∏ i ∈ Finset.range e, stdGauss (w i)
  | k + 1, w => gaussBlock f (fun i ↦ w i) * blockProduct f e k fun j ↦ w (N + j)

theorem blockProduct_pos (f : (Fin N → ℝ) → ℝ) (e k : ℕ) (w : ℕ → ℝ) :
    0 < blockProduct f e k w := by
  induction k generalizing w with
  | zero => exact Finset.prod_pos fun _ _ ↦ stdGauss_pos _
  | succ k ih => exact mul_pos (gaussBlock_pos f _) (ih _)

theorem measurable_blockProduct {f : (Fin N → ℝ) → ℝ} (hf : Measurable f) (e k : ℕ) :
    Measurable (blockProduct f e k) := by
  induction k with
  | zero =>
    exact Finset.measurable_fun_prod _ fun i _ ↦ measurable_stdGauss.comp (measurable_pi_apply i)
  | succ k ih =>
    exact ((measurable_gaussBlock hf).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)).mul
      (ih.comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _))

theorem blockProduct_congr (f : (Fin N → ℝ) → ℝ) (e k : ℕ) {w w' : ℕ → ℝ}
    (h : ∀ i < k * N + e, w i = w' i) : blockProduct f e k w = blockProduct f e k w' := by
  induction k generalizing w w' with
  | zero =>
    exact Finset.prod_congr rfl fun i hi ↦ by
      rw [h i (by rw [Finset.mem_range] at hi; omega)]
  | succ k ih =>
    have hN : (k + 1) * N = N + k * N := by ring
    have e1 : (fun i : Fin N ↦ w i) = fun i : Fin N ↦ w' i := funext fun i ↦ h i (by omega)
    rw [blockProduct, blockProduct, e1, ih fun i hi ↦ h (N + i) (by omega)]

theorem neg_log_blockProduct (f : (Fin N → ℝ) → ℝ) (e k : ℕ) (w : ℕ → ℝ) :
    -log (blockProduct f e k w) = ∑ a ∈ Finset.range k, gaussCost f (fun i ↦ w (a * N + i)) +
      ∑ i ∈ Finset.range e, (1 / 2 * log (2 * π) + w (k * N + i) ^ 2 / 2) := by
  induction k generalizing w with
  | zero =>
    rw [blockProduct, log_prod fun i _ ↦ (stdGauss_pos _).ne', ← Finset.sum_neg_distrib]
    simp [neg_log_stdGauss]
  | succ k ih =>
    rw [blockProduct, log_mul (gaussBlock_pos f _).ne' (blockProduct_pos f e k _).ne', neg_add,
      neg_log_gaussBlock, ih, Finset.sum_range_succ', ← add_assoc]
    have h1 : ∀ a, (fun i : Fin N ↦ w (N + (a * N + i))) = fun i : Fin N ↦ w ((a + 1) * N + i) :=
      fun a ↦ funext fun i ↦ by congr 1; ring
    have h2 : ∀ i, N + (k * N + i) = (k + 1) * N + i := fun i ↦ by ring
    simp only [h1, h2, zero_mul, zero_add]
    ring

/-- The product density has integral at most `1`. -/
theorem lintegral_blockProduct_le_one {f : (Fin N → ℝ) → ℝ} (hf : Measurable f)
    (hf1 : ∫⁻ v, ENNReal.ofReal (gaussBlock f v) ≤ 1) (e k n : ℕ) (hn : n = k * N + e) :
    ∫⁻ u : Fin n → ℝ, ENNReal.ofReal (blockProduct f e k (extendZero u)) ≤ 1 := by
  induction k generalizing n with
  | zero =>
    obtain rfl : n = e := by omega
    have h := lintegral_prod_le_one (κ := Fin n) (τ := fun _ ↦ stdGauss)
      (fun _ ↦ measurable_stdGauss) (fun _ _ ↦ (stdGauss_pos _).le)
      fun _ ↦ lintegral_stdGauss.le
    refine le_trans (le_of_eq (lintegral_congr fun u ↦ ?_)) h
    congr 1
    rw [blockProduct, ← Fin.prod_univ_eq_prod_range fun i ↦ stdGauss (extendZero u i)]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [extendZero]
  | succ k ih =>
    obtain rfl : n = N + (k * N + e) := by rw [hn]; ring
    have hG : Measurable fun v : Fin (k * N + e) → ℝ ↦
        ENNReal.ofReal (blockProduct f e k (extendZero v)) :=
      ((measurable_blockProduct hf e k).comp measurable_extendZero).ennreal_ofReal
    have h := lintegral_mul_castAdd_natAdd N (k * N + e)
      (measurable_gaussBlock hf).ennreal_ofReal hG
    have h1 : ∀ u : Fin (N + (k * N + e)) → ℝ,
        ENNReal.ofReal (blockProduct f e (k + 1) (extendZero u)) =
        ENNReal.ofReal (gaussBlock f fun i ↦ u (Fin.castAdd _ i)) *
          ENNReal.ofReal (blockProduct f e k (extendZero fun i ↦ u (Fin.natAdd N i))) := by
      intro u
      rw [blockProduct, ENNReal.ofReal_mul (gaussBlock_pos f _).le]
      have e1 : (fun i : Fin N ↦ extendZero u i) = fun i ↦ u (Fin.castAdd _ i) := by
        ext i
        have : (i : ℕ) < N + (k * N + e) := by omega
        simp only [extendZero, this, dite_eq_left]
        rfl
      have e2 : blockProduct f e k (fun j ↦ extendZero u (N + j)) =
          blockProduct f e k (extendZero fun i ↦ u (Fin.natAdd N i)) := by
        refine blockProduct_congr f e k fun j hj ↦ ?_
        have : N + j < N + (k * N + e) := by omega
        simp only [extendZero, this, hj, dite_eq_left]
        rfl
      rw [e1, e2]
    simp_rw [h1]
    rw [h]
    calc _ ≤ (1 : ENNReal) * 1 := mul_le_mul' hf1 (ih _ rfl)
      _ = 1 := one_mul 1

end Density

section Bound

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω} {x : Ω → ℝ}
  {p : (n : ℕ) → (Fin n → ℝ) → ℝ} {N : ℕ}

/-- The output `∑ₗ aₗ x (T^l ω)` of the filter `A` at time `0`. -/
noncomputable def finiteFilter (T : Ω → Ω) (x : Ω → ℝ) (A : ℝ[X]) (ω : Ω) : ℝ :=
  ∑ l ∈ Finset.range (A.natDegree + 1), A.coeff l * x (T^[l] ω)

theorem measurable_finiteFilter (hT : Measurable T) (hx : Measurable x) (A : ℝ[X]) :
    Measurable (finiteFilter T x A) :=
  Finset.measurable_fun_sum _ fun l _ ↦ measurable_const.mul (hx.comp (hT.iterate l))

theorem memLp_finiteFilter (hT : MeasurePreserving T μ μ) (hx : MemLp x 2 μ) (A : ℝ[X]) :
    MemLp (finiteFilter T x A) 2 μ :=
  memLp_finsetSum _ fun l _ ↦ (hx.comp_measurePreserving (hT.iterate l)).const_mul _

/-- `(1/2) log 2π + v² / 2` and a bounded function have finite expectations at a square integrable
block. -/
theorem integrable_gaussCost [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) {w : Ω → ℝ}
    (hw : MemLp w 2 μ) (hwm : Measurable w) {f : (Fin N → ℝ) → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ v, |f v| ≤ C) : Integrable (fun ω ↦ gaussCost f (orbitBlock T w N ω)) μ := by
  have hb : Measurable (orbitBlock T w N) :=
    Measurable.of_eval fun i ↦ hwm.comp (hT.measurable.iterate i)
  refine Integrable.sub (integrable_finsetSum _ fun i _ ↦ (integrable_const _).add ?_) ?_
  · exact ((hw.comp_measurePreserving (hT.iterate i)).integrable_sq).div_const _
  · exact Integrable.of_bound (hf.comp hb).aestronglyMeasurable C (ae_of_all _ fun ω ↦ hC _)

/-- **The entropy behind a filter of finite response**, upper bound for the input. For a filter `A`
without zeros on the circle, and `f` bounded with `∫ γ e^f ≤ 1` on `ℝᴺ`, the entropy per sample of
the input is at most `N⁻¹ E[-log (γ e^f)(w₀, …, w_{N-1})] - ∫₀¹ log |A|`, up to `ε`, for `w` the
output. -/
theorem eventually_diffEntropy_div_le_filter [IsProbabilityMeasure μ] (h : IsOrbitDensity T x p μ)
    (hx : MemLp x 2 μ) {A : ℝ[X]} (hA : NoZeroOnCircle A) (hN : 0 < N) {f : (Fin N → ℝ) → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ v, |f v| ≤ C)
    (hf1 : ∫⁻ v, ENNReal.ofReal (gaussBlock f v) ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, diffEntropy (p n) / n ≤
      (∫ ω, gaussCost f (orbitBlock T (finiteFilter T x A) N ω) ∂μ) / N - logGain A + ε := by
  have hT := h.preserving
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set w := finiteFilter T x A with hw
  have hwm : Measurable w := measurable_finiteFilter hT.measurable h.measurable_sample A
  have hw2 : MemLp w 2 μ := memLp_finiteFilter hT hx A
  set d := A.natDegree with hd
  set J := ∫ ω, gaussCost f (orbitBlock T w N ω) ∂μ with hJ
  have hJi := integrable_gaussCost hT hw2 hwm hf hC
  -- a bound of the second moments of the coordinates
  set a2 := ∑ l ∈ Finset.range (d + 1), A.coeff l ^ 2 with ha2
  set E2 := ∫ ω, x ω ^ 2 ∂μ with hE2
  have hxi : ∀ j, Integrable (fun ω ↦ x (T^[j] ω) ^ 2) μ := fun j ↦
    (hx.comp_measurePreserving (hT.iterate j)).integrable_sq
  have hxI : ∀ j, ∫ ω, x (T^[j] ω) ^ 2 ∂μ = E2 := fun j ↦
    integral_comp_of_preserving (hT.iterate j) (f := fun ω ↦ x ω ^ 2)
      hx.integrable_sq.aestronglyMeasurable
  set c := (N + d) * (1 / 2 * |log (2 * π)| + a2 * ((d + 1) * E2) / 2) with hc
  have ha20 : 0 ≤ a2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hE20 : 0 ≤ E2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hc0 : 0 ≤ c := by positivity
  have hbound : ∀ n, d + N ≤ n → diffEntropy (p n) ≤
      -log |(cyclicFilter A n).det| + ((n - d) / N : ℕ) * J + c := by
    intro n hn
    have hn0 : 0 < n := by omega
    set k := (n - d) / N with hk
    set e := n - k * N with he
    have hkn : k * N + d ≤ n := by
      have := Nat.div_mul_le_self (n - d) N
      rw [← hk] at this
      omega
    have hen : n = k * N + e := by omega
    have heN : e ≤ N + d := by
      have := Nat.lt_div_mul_add (a := n - d) hN
      rw [← hk] at this
      omega
    set M := cyclicFilter A n with hM
    have hdet := abs_det_cyclicFilter_pos hA hn0
    set τ : (Fin n → ℝ) → ℝ := fun v ↦ blockProduct f e k (extendZero v) with hτ
    have hτm : Measurable τ := (measurable_blockProduct hf e k).comp measurable_extendZero
    have hMm : Measurable fun u : Fin n → ℝ ↦ M *ᵥ u :=
      (Matrix.toLin' M).continuous_of_finiteDimensional.measurable
    set ρ : (Fin n → ℝ) → ℝ := fun u ↦ |M.det| * τ (M *ᵥ u) with hρ
    have hρpos : ∀ u, 0 < ρ u := fun u ↦ mul_pos hdet (blockProduct_pos f e k _)
    have hρm : Measurable ρ := measurable_const.mul (hτm.comp hMm)
    have hρ1 : ∫⁻ u, ENNReal.ofReal (ρ u) ≤ 1 := by
      have h1 := lintegral_comp_mulVec (abs_pos.1 hdet) hτm.ennreal_ofReal
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
      refine le_trans (le_of_eq ?_) (lintegral_blockProduct_le_one hf hf1 e k n hen)
      rw [← h1]
      exact lintegral_congr fun u ↦ ENNReal.ofReal_mul (abs_nonneg _)
    -- the coordinates of `M u` at the block of samples
    set v : Ω → ℕ → ℝ := fun ω ↦ extendZero (M *ᵥ orbitBlock T x n ω) with hv
    have hv1 : ∀ ω i, i < n → v ω i =
        ∑ l ∈ Finset.range (d + 1), A.coeff l * x (T^[(i + l) % n] ω) := fun ω i hi ↦ by
      simp only [hv, extendZero, hi, dite_eq_left]
      rw [hM, cyclicFilter_mulVec A hn0]
      rfl
    have hv2 : ∀ ω i, i + d < n → v ω i = w (T^[i] ω) := fun ω i hi ↦ by
      rw [hv1 ω i (by omega), hw, finiteFilter]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.mem_range] at hl
      rw [Nat.mod_eq_of_lt (by omega), ← Function.iterate_add_apply, add_comm]
    have hvm : ∀ i, Measurable fun ω ↦ v ω i := fun i ↦
      (measurable_extendZero_apply i).comp (hMm.comp (h.measurable_orbitBlock n))
    have hv3 : ∀ i, i < n → Integrable (fun ω ↦ v ω i ^ 2) μ ∧
        ∫ ω, v ω i ^ 2 ∂μ ≤ a2 * ((d + 1) * E2) := by
      intro i hi
      have hle : ∀ ω, v ω i ^ 2 ≤ a2 * ∑ l ∈ Finset.range (d + 1), x (T^[(i + l) % n] ω) ^ 2 :=
        fun ω ↦ by
          rw [hv1 ω i hi]
          exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      have hsi : Integrable (fun ω ↦ a2 * ∑ l ∈ Finset.range (d + 1),
          x (T^[(i + l) % n] ω) ^ 2) μ :=
        (integrable_finsetSum _ fun l _ ↦ hxi _).const_mul _
      have hi1 : Integrable (fun ω ↦ v ω i ^ 2) μ :=
        hsi.mono' ((hvm i).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hle ω)
      refine ⟨hi1, (integral_mono hi1 hsi hle).trans_eq ?_⟩
      rw [integral_const_mul, integral_finsetSum _ fun l _ ↦ hxi _, Finset.sum_congr rfl
        fun l _ ↦ hxI _]
      simp
    -- `-log ρ` at the samples
    have hlog : ∀ ω, -log (ρ (orbitBlock T x n ω)) = -log |M.det| +
        (∑ a ∈ Finset.range k, gaussCost f (orbitBlock T w N (T^[a * N] ω)) +
          ∑ i ∈ Finset.range e, (1 / 2 * log (2 * π) + v ω (k * N + i) ^ 2 / 2)) := by
      intro ω
      simp only [hρ, hτ]
      rw [log_mul hdet.ne' (blockProduct_pos f e k _).ne', neg_add, neg_log_blockProduct]
      congr 2
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [Finset.mem_range] at ha
      have h0 : a * N + N ≤ k * N := by
        have := Nat.mul_le_mul_right N ha
        rwa [Nat.succ_mul] at this
      congr 1
      ext i
      have h1 := hv2 ω (a * N + i) (by have := i.2; omega)
      rw [IsOrbitDensity.orbitBlock_iterate]
      exact h1
    have i1 : ∀ a, Integrable (fun ω ↦ gaussCost f (orbitBlock T w N (T^[a * N] ω))) μ := fun a ↦
      (hT.iterate _).integrable_comp_of_integrable hJi
    have i2 : ∀ i ∈ Finset.range e,
        Integrable (fun ω ↦ 1 / 2 * log (2 * π) + v ω (k * N + i) ^ 2 / 2) μ := fun i hi ↦
      (integrable_const _).add ((hv3 _ (by rw [Finset.mem_range] at hi; omega)).1.div_const _)
    have i3 : Integrable (fun ω ↦ ∑ a ∈ Finset.range k,
        gaussCost f (orbitBlock T w N (T^[a * N] ω))) μ := integrable_finsetSum _ fun a _ ↦ i1 a
    have i4 : Integrable (fun ω ↦ ∑ i ∈ Finset.range e,
        (1 / 2 * log (2 * π) + v ω (k * N + i) ^ 2 / 2)) μ := integrable_finsetSum _ i2
    have i5 : Integrable (fun ω ↦
        ∑ a ∈ Finset.range k, gaussCost f (orbitBlock T w N (T^[a * N] ω)) +
        ∑ i ∈ Finset.range e, (1 / 2 * log (2 * π) + v ω (k * N + i) ^ 2 / 2)) μ := i3.add i4
    have hgi : Integrable (fun ω ↦ -log (ρ (orbitBlock T x n ω))) μ := by
      simp_rw [hlog]
      exact (integrable_const _).add i5
    refine ((h.isDensityOf n).diffEntropy_le (h.measurable_orbitBlock n) hρm.aemeasurable
      (fun u ↦ (hρpos u).le) hρ1 (ae_of_all _ fun ω ↦ hρpos _) (h.integrable n) hgi).trans ?_
    simp_rw [hlog]
    rw [integral_add (integrable_const _) i5, integral_add i3 i4,
      integral_finsetSum _ fun a _ ↦ i1 a, integral_finsetSum _ i2, integral_const, probReal_univ,
      one_smul, add_assoc]
    refine add_le_add_right (add_le_add (le_of_eq ?_) ?_) _
    · have : ∀ a ∈ Finset.range k, ∫ ω, gaussCost f (orbitBlock T w N (T^[a * N] ω)) ∂μ = J :=
        fun a _ ↦ integral_comp_of_preserving (hT.iterate _)
          (f := fun ω ↦ gaussCost f (orbitBlock T w N ω)) hJi.aestronglyMeasurable
      rw [Finset.sum_congr rfl this]
      simp
    · have : ∀ i ∈ Finset.range e, ∫ ω, (1 / 2 * log (2 * π) + v ω (k * N + i) ^ 2 / 2) ∂μ ≤
          1 / 2 * |log (2 * π)| + a2 * ((d + 1) * E2) / 2 := fun i hi ↦ by
        have h1 := hv3 (k * N + i) (by rw [Finset.mem_range] at hi; omega)
        rw [integral_add (integrable_const _) (h1.1.div_const _), integral_div, integral_const,
          probReal_univ, one_smul]
        have := le_abs_self (log (2 * π))
        linarith [h1.2]
      refine (Finset.sum_le_sum this).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hc]
      gcongr
      exact_mod_cast heN
  -- the limit `n → ∞`
  have t1 := tendsto_log_det_cyclicFilter hA
  have t2 : Tendsto (fun n : ℕ ↦ (((n - d) / N : ℕ) : ℝ) / n) atTop (𝓝 (N : ℝ)⁻¹) := by
    have h1 : Tendsto (fun n : ℕ ↦ (N : ℝ)⁻¹ - ((d + N : ℝ) / N) / n) atTop (𝓝 (N : ℝ)⁻¹) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat ((d + N : ℝ) / N)).const_sub (N : ℝ)⁻¹
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (d + N)] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have h2 : (n : ℝ) ≤ ((n - d) / N : ℕ) * N + d + N := by
        have := Nat.lt_div_mul_add (a := n - d) hN
        exact_mod_cast (by omega : n ≤ (n - d) / N * N + d + N)
      rw [le_div_iff₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne', ← sub_nonneg]
      have : (((n - d) / N : ℕ) : ℝ) - ((N : ℝ)⁻¹ * n - (d + N) / N) =
          ((((n - d) / N : ℕ) : ℝ) * N + d + N - n) / N := by field_simp; ring
      rw [this]
      exact div_nonneg (by linarith) hN'.le
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [div_le_iff₀ hn', inv_mul_eq_div, le_div_iff₀ hN']
      exact_mod_cast (Nat.div_mul_le_self (n - d) N).trans (Nat.sub_le _ _)
  have t := ((t1.neg.add (t2.mul_const J))).add (tendsto_const_div_atTop_nhds_zero_nat c)
  have e1 : -logGain A + (N : ℝ)⁻¹ * J + 0 = J / N - logGain A := by ring
  rw [e1] at t
  filter_upwards [t.eventually (gt_mem_nhds (by linarith : J / N - logGain A <
    J / N - logGain A + ε)), eventually_ge_atTop (d + N)] with n h1 h2
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine (div_le_div_of_nonneg_right (hbound n h2) hn'.le).trans (le_of_eq ?_ |>.trans h1.le)
  field_simp

end Bound

end InformationTheory
