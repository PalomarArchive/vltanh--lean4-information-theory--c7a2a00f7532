module

public import InformationTheory.Ensembles.Mixing
public import InformationTheory.Sampling.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.Probability.BorelCantelli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.Martingale.Convergence

/-! # Band-limited white noise

For independent centred Gaussian coefficients `aₙ` of variance `v`, the series
`∑ₙ aₙ sinc (π (2Wt - n))` converges almost surely at each time `t` (`InformationTheory.sincSeries`,
the limit of the symmetric partial sums). The random function that it defines is Gaussian, of mean
`0` and covariance `v sinc (2πW (t - s))`, hence stationary, and it is ergodic.

* Convergence: a series of independent centred random variables with summable variances converges
  almost surely, since its partial sums are a martingale bounded in `L¹`.
* Law: a series `∑ₙ aₙ bₙ` with `b` square summable is Gaussian, of variance `v ∑ₙ bₙ²`, by the
  pointwise limit of the characteristic functions. Applied to the linear combinations of the values
  at finitely many times, with `∑ₙ sinc (π (2Wt - n)) sinc (π (2Ws - n)) = sinc (2πW (t - s))`, it
  gives the covariance and the stationarity.
* Ergodicity: the time shift by `1 / 2W` acts on the coefficients as the shift by one index, which
  is ergodic for a sequence of independent identically distributed variables.

## Main statements

* `InformationTheory.ae_exists_tendsto_sum_of_iIndepFun`
* `InformationTheory.ae_exists_tendsto_sinc_gaussian`
* `InformationTheory.integral_sincSeries_gaussian`,
  `InformationTheory.integral_sincSeries_mul_sincSeries_gaussian`
* `InformationTheory.isStationaryEnsemble_sincSeries_gaussian`,
  `InformationTheory.isErgodicEnsemble_sincSeries_gaussian`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped NNReal ENNReal

namespace InformationTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

section OneSeries

/-- A series of independent centred random variables with summable variances converges almost
surely. -/
theorem ae_exists_tendsto_sum_of_iIndepFun {Y : ℕ → Ω → ℝ} (hY : ∀ n, Measurable (Y n))
    (hind : iIndepFun Y P) (h₂ : ∀ n, MemLp (Y n) 2 P) (h₀ : ∀ n, ∫ ω, Y n ω ∂P = 0)
    (hsum : Summable fun n ↦ variance (Y n) P) :
    ∀ᵐ ω ∂P, ∃ L, Tendsto (fun n ↦ ∑ i ∈ Finset.range n, Y i ω) atTop (𝓝 L) := by
  have hYs : ∀ n, StronglyMeasurable (Y n) := fun n ↦ (hY n).stronglyMeasurable
  set 𝓕 := Filtration.natural Y hYs with h𝓕
  set f : ℕ → Ω → ℝ := fun n ↦ ∑ i ∈ Finset.range (n + 1), Y i with hf
  have hfL : ∀ n, MemLp (f n) 2 P := fun n ↦ memLp_finsetSum' _ fun i _ ↦ h₂ i
  have hint : ∀ n, Integrable (f n) P := fun n ↦ (hfL n).integrable one_le_two
  have hadp : StronglyAdapted 𝓕 f := fun n ↦ by
    refine Finset.stronglyMeasurable_sum _ fun i hi ↦ ?_
    exact (Filtration.stronglyAdapted_natural hYs i).mono
      (𝓕.mono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
  have hmart : Martingale f 𝓕 P := by
    refine martingale_nat hadp hint fun n ↦ ?_
    have h1 : f (n + 1) = f n + Y (n + 1) := by simp only [hf]; rw [Finset.sum_range_succ]
    rw [h1]
    have h2 := condExp_add (hint n) ((h₂ (n + 1)).integrable one_le_two) (𝓕 n)
    have h3 := hind.condExp_natural_ae_eq_of_lt hYs (Nat.lt_succ_self n)
    have h4 : P[f n | 𝓕 n] = f n := condExp_of_stronglyMeasurable (𝓕.le n) (hadp n) (hint n)
    filter_upwards [h2, h3] with ω h5 h6
    rw [h5, Pi.add_apply, h4, h6, h₀, add_zero]
  have hf0 : ∀ n, ∫ ω, f n ω ∂P = 0 := fun n ↦ by
    simp only [hf, Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ ↦ (h₂ i).integrable one_le_two]
    exact Finset.sum_eq_zero fun i _ ↦ h₀ i
  have hvar : ∀ n, ∫ ω, f n ω ^ 2 ∂P ≤ ∑' n, variance (Y n) P := fun n ↦ by
    have h1 : variance (f n) P = ∑ i ∈ Finset.range (n + 1), variance (Y i) P :=
      IndepFun.variance_sum (fun i _ ↦ h₂ i) fun i _ j _ hij ↦ hind.indepFun hij
    rw [variance_of_integral_eq_zero (hfL n).aemeasurable (hf0 n)] at h1
    rw [h1]
    exact hsum.sum_le_tsum _ fun i _ ↦ variance_nonneg _ _
  have hbdd : ⨆ n, eLpNorm (f n) 1 P < ∞ := by
    refine lt_of_le_of_lt (iSup_le fun n ↦ ?_)
      (ENNReal.ofReal_lt_top (r := 1 + ∑' n, variance (Y n) P))
    rw [eLpNorm_one_eq_lintegral_eNorm (hint n).1,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hint n)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ∫ ω, ‖f n ω‖ ∂P ≤ ∫ ω, (1 + f n ω ^ 2) ∂P := by
      refine integral_mono (hint n).norm ((integrable_const _).add (hfL n).integrable_sq) fun ω ↦ ?_
      simp only [Real.norm_eq_abs]
      nlinarith [sq_nonneg (|f n ω| - 1), sq_abs (f n ω), abs_nonneg (f n ω)]
    rw [integral_add (integrable_const _) (hfL n).integrable_sq] at h1
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
    linarith [hvar n]
  filter_upwards [hmart.submartingale.ae_tendsto_limitProcess hbdd] with ω hω
  refine ⟨_, (tendsto_add_atTop_iff_nat 1).1 (hω.congr fun n ↦ ?_)⟩
  simp only [hf, Finset.sum_apply]

end OneSeries

section Series

variable {a : ℤ → Ω → ℝ} {v : ℝ≥0}

/-- The sum of the series `∑ₙ aₙ bₙ`, as the limit of its symmetric partial sums. -/
private noncomputable def series (a : ℤ → Ω → ℝ) (b : ℤ → ℝ) (ω : Ω) : ℝ :=
  limUnder atTop fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M, a n ω * b n

private theorem sum_Icc_neg_eq (g : ℤ → ℝ) (M : ℕ) : ∑ n ∈ Finset.Icc (-(M : ℤ)) M, g n =
    ∑ n ∈ Finset.range (M + 1), g n + ∑ n ∈ Finset.range M, g (-(n + 1 : ℤ)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h : Finset.Icc (-((M + 1 : ℕ) : ℤ)) (M + 1 : ℕ) =
        insert (M + 1 : ℤ) (insert (-(M + 1 : ℤ)) (Finset.Icc (-(M : ℤ)) M)) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert]
      push_cast
      omega
    rw [h, Finset.sum_insert, Finset.sum_insert, ih,
      Finset.sum_range_succ (fun n : ℕ ↦ g n) (M + 1),
      Finset.sum_range_succ (fun n : ℕ ↦ g (-(n + 1 : ℤ))) M]
    · push_cast
      ring
    · simp
    · simp only [Finset.mem_insert, Finset.mem_Icc]
      omega

omit [IsProbabilityMeasure P] in
private theorem measurable_series (ha : ∀ n, Measurable (a n)) (b : ℤ → ℝ) :
    Measurable (series a b) :=
  (StronglyMeasurable.limUnder fun _ ↦ (Finset.measurable_fun_sum _ fun n _ ↦
    (ha n).mul_const (b n)).stronglyMeasurable).measurable

variable (ha : ∀ n, Measurable (a n)) (hind : iIndepFun a P)
  (hlaw : ∀ n, HasLaw (a n) (gaussianReal 0 v) P)

omit [IsProbabilityMeasure P] in
include hlaw in
theorem memLp_of_hasLaw_gaussian (n : ℤ) : MemLp (a n) 2 P := by
  have h := memLp_id_gaussianReal (μ := 0) (v := v) 2
  rw [← (hlaw n).map_eq] at h
  exact h.comp_of_map (hlaw n).aemeasurable

include ha hind hlaw in
private theorem ae_exists_tendsto_half {b : ℤ → ℝ} (hb : Summable fun n ↦ b n ^ 2) {e : ℕ → ℤ}
    (he : Function.Injective e) :
    ∀ᵐ ω ∂P, ∃ L, Tendsto (fun M ↦ ∑ n ∈ Finset.range M, a (e n) ω * b (e n)) atTop (𝓝 L) := by
  have hL := memLp_of_hasLaw_gaussian hlaw
  have h0 : ∀ n, ∫ ω, a n ω ∂P = 0 := fun n ↦ by
    rw [(hlaw n).integral_eq, integral_id_gaussianReal]
  have hv : ∀ n, variance (a n) P = v := fun n ↦ by
    rw [(hlaw n).variance_eq, variance_id_gaussianReal]
  refine ae_exists_tendsto_sum_of_iIndepFun (Y := fun n ω ↦ a (e n) ω * b (e n))
    (fun n ↦ (ha _).mul_const _)
    ((hind.precomp he).comp (fun n x ↦ x * b (e n)) fun n ↦ measurable_mul_const _)
    (fun n ↦ (hL _).mul_const _) (fun n ↦ by rw [integral_mul_const, h0, zero_mul]) ?_
  have h1 : ∀ n, variance (fun ω ↦ a (e n) ω * b (e n)) P = v * b (e n) ^ 2 := fun n ↦ by
    rw [variance_mul_const, hv]
  simp_rw [h1]
  exact (hb.comp_injective he).mul_left _

include ha hind hlaw in
/-- The symmetric partial sums of `∑ₙ aₙ bₙ` and those moved by one index converge to the same
limit. -/
private theorem ae_exists_tendsto_series {b : ℤ → ℝ} (hb : Summable fun n ↦ b n ^ 2) :
    ∀ᵐ ω ∂P, ∃ L, Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M, a n ω * b n) atTop (𝓝 L) ∧
      Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M, a (n + 1) ω * b (n + 1)) atTop
        (𝓝 L) := by
  have e1 : Function.Injective fun n : ℕ ↦ (n : ℤ) := Nat.cast_injective
  have e2 : Function.Injective fun n : ℕ ↦ -(n + 1 : ℤ) := fun m n h ↦ by
    simp only at h
    omega
  filter_upwards [ae_exists_tendsto_half ha hind hlaw hb e1,
    ae_exists_tendsto_half ha hind hlaw hb e2] with ω ⟨L₁, h1⟩ ⟨L₂, h2⟩
  have h1' := (tendsto_add_atTop_iff_nat 1).2 h1
  have h1'' := (tendsto_add_atTop_iff_nat 2).2 h1
  refine ⟨L₁ + L₂, ?_, ?_⟩
  · simp_rw [sum_Icc_neg_eq fun n ↦ a n ω * b n]
    exact h1'.add h2
  · simp_rw [sum_Icc_neg_eq fun n ↦ a (n + 1) ω * b (n + 1)]
    -- the first sum loses its term of index `0`, which the second one gains
    have h3 : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range (M + 2), a n ω * b n - a 0 ω * b 0) atTop
        (𝓝 (L₁ - a 0 ω * b 0)) := h1''.sub_const _
    have h4 : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range (M - 1),
        a (-(n + 1 : ℤ)) ω * b (-(n + 1 : ℤ)) + a 0 ω * b 0) atTop (𝓝 (L₂ + a 0 ω * b 0)) :=
      (h2.comp (tendsto_sub_atTop_nat 1)).add_const _
    have h5 := h3.add h4
    rw [show L₁ - a 0 ω * b 0 + (L₂ + a 0 ω * b 0) = L₁ + L₂ by ring] at h5
    refine h5.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hM
    rw [Finset.sum_range_succ' _ (M + 1 + 1), Finset.sum_range_succ' _ M]
    simp only [Nat.add_sub_cancel]
    have h6 : ∀ n : ℕ, a (-((n + 1 : ℕ) + 1 : ℤ) + 1) ω * b (-((n + 1 : ℕ) + 1 : ℤ) + 1) =
        a (-(n + 1 : ℤ)) ω * b (-(n + 1 : ℤ)) := fun n ↦ by
      have : (-((n + 1 : ℕ) + 1 : ℤ) + 1) = -(n + 1 : ℤ) := by push_cast; ring
      rw [this]
    simp_rw [h6]
    simp

include ha hind hlaw in
private theorem ae_tendsto_series {b : ℤ → ℝ} (hb : Summable fun n ↦ b n ^ 2) :
    ∀ᵐ ω ∂P, Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M, a n ω * b n) atTop
      (𝓝 (series a b ω)) := by
  filter_upwards [ae_exists_tendsto_series ha hind hlaw hb] with ω ⟨L, hL, _⟩
  exact tendsto_nhds_limUnder ⟨L, hL⟩

private theorem tendsto_Icc_neg : Tendsto (fun M : ℕ ↦ Finset.Icc (-(M : ℤ)) M) atTop atTop := by
  refine tendsto_atTop_finset_of_monotone (fun M N h ↦ ?_) fun n ↦ ⟨n.natAbs, ?_⟩
  · exact Finset.Icc_subset_Icc (by omega) (by omega)
  · rw [Finset.mem_Icc]; omega

include ha hind hlaw in
/-- A series `∑ₙ aₙ bₙ` of independent centred Gaussian variables of variance `v`, with `b` square
summable, is Gaussian of variance `v ∑ₙ bₙ²`. -/
private theorem map_series {b : ℤ → ℝ} (hb : Summable fun n ↦ b n ^ 2) :
    P.map (series a b) = gaussianReal 0 (v * (∑' n, b n ^ 2).toNNReal) := by
  have hm := measurable_series ha b
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  set s : ℕ → Ω → ℝ := fun M ω ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M, a n ω * b n with hs
  have hsm : ∀ M, Measurable (s M) := fun M ↦
    Finset.measurable_fun_sum _ fun n _ ↦ (ha n).mul_const (b n)
  have hchar : ∀ {f : Ω → ℝ}, Measurable f →
      charFun (P.map f) t = ∫ ω, Complex.exp (t * f ω * Complex.I) ∂P := fun {f} hf ↦ by
    rw [charFun_apply_real, integral_map hf.aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
  have h1 : Tendsto (fun M ↦ charFun (P.map (s M)) t) atTop
      (𝓝 (charFun (P.map (series a b)) t)) := by
    simp_rw [hchar (hsm _), hchar hm]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
      (fun M ↦ Measurable.aestronglyMeasurable (by have := hsm M; fun_prop)) (integrable_const _)
      (fun M ↦ ae_of_all _ fun ω ↦ ?_) ?_
    · rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [ae_tendsto_series ha hind hlaw hb] with ω hω
      have hc : Continuous fun x : ℝ ↦ Complex.exp (t * x * Complex.I) := by fun_prop
      exact (hc.tendsto _).comp hω
  have h2 : ∀ M, charFun (P.map (s M)) t =
      Complex.exp (-(v * (∑ n ∈ Finset.Icc (-(M : ℤ)) M, b n ^ 2 : ℝ) * t ^ 2 / 2)) := fun M ↦ by
    have hind' : iIndepFun (fun n ω ↦ a n ω * b n) P :=
      hind.comp (fun n x ↦ x * b n) fun n ↦ measurable_mul_const _
    have hprod := iIndepFun.charFun_map_fun_finsetSum_eq_prod (s := Finset.Icc (-(M : ℤ)) M)
      (X := fun n ω ↦ a n ω * b n) (fun n _ ↦ ((ha n).mul_const _).aemeasurable)
      (hind'.restrict _)
    rw [show s M = fun ω ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M, a n ω * b n from rfl, hprod,
      Finset.prod_apply]
    have h3 : ∀ n, charFun (P.map fun ω ↦ a n ω * b n) t =
        Complex.exp (-(v * (b n ^ 2 : ℝ) * t ^ 2 / 2)) := fun n ↦ by
      have h4 : (P.map fun ω ↦ a n ω * b n) = (gaussianReal 0 v).map (b n * ·) := by
        rw [← (hlaw n).map_eq, Measure.map_map (by fun_prop) (ha n)]
        congr 1
        ext ω
        simp [mul_comm]
      rw [h4, gaussianReal_map_const_mul, charFun_gaussianReal]
      congr 1
      push_cast
      ring
    simp_rw [h3]
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div, ← Finset.sum_neg_distrib]
  have h5 : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M, b n ^ 2) atTop
      (𝓝 (∑' n, b n ^ 2)) := hb.hasSum.comp tendsto_Icc_neg
  have hc : Continuous fun x : ℝ ↦ Complex.exp (-(v * (x : ℂ) * t ^ 2 / 2)) := by fun_prop
  have h6 := (hc.tendsto _).comp h5
  refine (tendsto_nhds_unique h1 (h6.congr fun M ↦ (h2 M).symm)).trans ?_
  rw [charFun_gaussianReal]
  congr 1
  push_cast
  rw [Real.coe_toNNReal _ (tsum_nonneg fun n ↦ sq_nonneg _)]
  push_cast
  ring

include ha hind hlaw in
private theorem series_finsetSum {ι : Type*} (I : Finset ι) (c : ι → ℝ) {b : ι → ℤ → ℝ}
    (hb : ∀ i, Summable fun n ↦ b i n ^ 2) :
    (fun ω ↦ ∑ i ∈ I, c i * series a (b i) ω) =ᵐ[P] series a fun n ↦ ∑ i ∈ I, c i * b i n := by
  have h : ∀ᵐ ω ∂P, ∀ i ∈ I, Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M, a n ω * b i n)
      atTop (𝓝 (series a (b i) ω)) := by
    rw [Filter.eventually_all_finset]
    exact fun i _ ↦ ae_tendsto_series ha hind hlaw (hb i)
  filter_upwards [h] with ω hω
  symm
  refine Tendsto.limUnder_eq ?_
  refine (tendsto_finsetSum I fun i hi ↦ (hω i hi).const_mul (c i)).congr fun M ↦ ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

include ha hind hlaw in
private theorem hasLaw_series {b : ℤ → ℝ} (hb : Summable fun n ↦ b n ^ 2) :
    HasLaw (series a b) (gaussianReal 0 (v * (∑' n, b n ^ 2).toNNReal)) P :=
  ⟨(measurable_series ha b).aemeasurable, map_series ha hind hlaw hb⟩

include ha hind hlaw in
private theorem memLp_series {b : ℤ → ℝ} (hb : Summable fun n ↦ b n ^ 2) :
    MemLp (series a b) 2 P := by
  have h := memLp_id_gaussianReal (μ := 0) (v := v * (∑' n, b n ^ 2).toNNReal) 2
  rw [← map_series ha hind hlaw hb] at h
  exact h.comp_of_map (measurable_series ha b).aemeasurable

include ha hind hlaw in
private theorem integral_series {b : ℤ → ℝ} (hb : Summable fun n ↦ b n ^ 2) :
    ∫ ω, series a b ω ∂P = 0 := by
  rw [(hasLaw_series ha hind hlaw hb).integral_eq, integral_id_gaussianReal]

include ha hind hlaw in
private theorem integral_series_sq {b : ℤ → ℝ} (hb : Summable fun n ↦ b n ^ 2) :
    ∫ ω, series a b ω ^ 2 ∂P = v * ∑' n, b n ^ 2 := by
  have h := hasLaw_series ha hind hlaw hb
  rw [← variance_of_integral_eq_zero h.aemeasurable (integral_series ha hind hlaw hb),
    h.variance_eq, variance_id_gaussianReal]
  push_cast
  rw [Real.coe_toNNReal _ (tsum_nonneg fun n ↦ sq_nonneg _)]

end Series

section Sinc

variable {W : ℝ} {a : ℤ → Ω → ℝ} {v : ℝ≥0}

/-- The coefficients of the value at time `t` of a cardinal series. -/
private noncomputable def sincCoeff (W t : ℝ) (n : ℤ) : ℝ := sinc (π * (2 * W * t - n))

omit [MeasurableSpace Ω] in
private theorem sincSeries_eq_series (a : ℤ → Ω → ℝ) (ω : Ω) (t : ℝ) :
    sincSeries W (fun n ↦ a n ω) t = series a (sincCoeff W t) ω := rfl

private theorem summable_sincCoeff (hW : 0 < W) (t : ℝ) : Summable fun n ↦ sincCoeff W t n ^ 2 := by
  simp_rw [sq]
  exact (hasSum_sinc_mul_sinc hW t t).summable

private theorem hasSum_sincCoeff_comb (hW : 0 < W) {ι : Type*} (I : Finset ι) (c t : ι → ℝ) :
    HasSum (fun n ↦ (∑ i ∈ I, c i * sincCoeff W (t i) n) ^ 2)
      (∑ i ∈ I, ∑ j ∈ I, c i * c j * sinc (2 * π * W * (t i - t j))) := by
  have h : ∀ n, (∑ i ∈ I, c i * sincCoeff W (t i) n) ^ 2 =
      ∑ i ∈ I, ∑ j ∈ I, c i * c j * (sincCoeff W (t i) n * sincCoeff W (t j) n) := fun n ↦ by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [h]
  exact hasSum_sum fun i _ ↦ hasSum_sum fun j _ ↦ (hasSum_sinc_mul_sinc hW _ _).mul_left _

variable (hW : 0 < W) (ha : ∀ n, Measurable (a n)) (hind : iIndepFun a P)
  (hlaw : ∀ n, HasLaw (a n) (gaussianReal 0 v) P)

include hW ha hind hlaw in
/-- With independent centred Gaussian coefficients of the same variance, the symmetric partial sums
of the cardinal series converge almost surely, at every time. -/
theorem ae_exists_tendsto_sinc_gaussian (t : ℝ) :
    ∀ᵐ ω ∂P, ∃ L, Tendsto (fun M : ℕ ↦
      ∑ n ∈ Finset.Icc (-(M : ℤ)) M, a n ω * sinc (π * (2 * W * t - n))) atTop (𝓝 L) :=
  (ae_tendsto_series ha hind hlaw (summable_sincCoeff hW t)).mono fun _ h ↦ ⟨_, h⟩

include hW ha hind hlaw in
/-- Band-limited white noise has mean `0`. -/
theorem integral_sincSeries_gaussian (t : ℝ) :
    ∫ ω, sincSeries W (fun n ↦ a n ω) t ∂P = 0 :=
  integral_series ha hind hlaw (summable_sincCoeff hW t)

include hW ha hind hlaw in
/-- Band-limited white noise has the covariance `v sinc (2πW (t - s))`. -/
theorem integral_sincSeries_mul_sincSeries_gaussian (t s : ℝ) :
    ∫ ω, sincSeries W (fun n ↦ a n ω) t * sincSeries W (fun n ↦ a n ω) s ∂P =
      v * sinc (2 * π * W * (t - s)) := by
  simp_rw [sincSeries_eq_series]
  have hbt := summable_sincCoeff hW t
  have hbs := summable_sincCoeff hW s
  have hsq : ∀ r, ∑' n, sincCoeff W r n ^ 2 = 1 := fun r ↦ by
    have := (hasSum_sinc_mul_sinc hW r r).tsum_eq
    simp only [sub_self, mul_zero, sinc_zero] at this
    simp_rw [sq]
    exact this
  have hadd := series_finsetSum ha hind hlaw Finset.univ (fun _ : Fin 2 ↦ 1)
    (b := fun i ↦ sincCoeff W (![t, s] i)) (fun i ↦ summable_sincCoeff hW _)
  have hS := hasSum_sincCoeff_comb hW Finset.univ (fun _ : Fin 2 ↦ 1) ![t, s]
  have h1 := integral_series_sq ha hind hlaw hS.summable
  rw [hS.tsum_eq] at h1
  have h2 : ∫ ω, (series a (sincCoeff W t) ω + series a (sincCoeff W s) ω) ^ 2 ∂P =
      ∫ ω, series a (fun n ↦ ∑ i : Fin 2, 1 * sincCoeff W (![t, s] i) n) ω ^ 2 ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hadd] with ω hω
    rw [← hω]
    simp [Fin.sum_univ_two]
  rw [h1] at h2
  have hLt := memLp_series ha hind hlaw hbt
  have hLs := memLp_series ha hind hlaw hbs
  have h3 : ∫ ω, (series a (sincCoeff W t) ω + series a (sincCoeff W s) ω) ^ 2 ∂P =
      ∫ ω, series a (sincCoeff W t) ω ^ 2 ∂P + ∫ ω, series a (sincCoeff W s) ω ^ 2 ∂P +
        2 * ∫ ω, series a (sincCoeff W t) ω * series a (sincCoeff W s) ω ∂P := by
    have hmul : Integrable (fun ω ↦ series a (sincCoeff W t) ω * series a (sincCoeff W s) ω) P :=
      hLt.integrable_mul hLs
    have hadd2 : Integrable (fun ω ↦ series a (sincCoeff W t) ω ^ 2 +
        series a (sincCoeff W s) ω ^ 2) P := hLt.integrable_sq.add hLs.integrable_sq
    rw [← integral_const_mul, ← integral_add hLt.integrable_sq hLs.integrable_sq,
      ← integral_add hadd2 (hmul.const_mul 2)]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    ring
  rw [h3, integral_series_sq ha hind hlaw hbt, integral_series_sq ha hind hlaw hbs, hsq, hsq] at h2
  have h4 : sinc (2 * π * W * (s - t)) = sinc (2 * π * W * (t - s)) := by
    rw [← sinc_neg]; congr 1; ring
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, mul_zero,
    sinc_zero, one_mul, h4] at h2
  linarith

theorem measurable_sincSeries_apply (ha : ∀ n, Measurable (a n)) (t : ℝ) :
    Measurable fun ω ↦ sincSeries W (fun n ↦ a n ω) t :=
  measurable_series ha (sincCoeff W t)

theorem measurable_sincSeries_coeff (ha : ∀ n, Measurable (a n)) :
    Measurable fun ω ↦ sincSeries W fun n ↦ a n ω :=
  Measurable.of_eval fun t ↦ measurable_sincSeries_apply ha t

include hW ha hind hlaw in
/-- Band-limited white noise is stationary: its finite-dimensional laws are Gaussian, and determined
by the covariance, which depends on the difference of the times. -/
theorem isStationaryEnsemble_sincSeries_gaussian :
    IsStationaryEnsemble (P.map fun ω ↦ sincSeries W fun n ↦ a n ω) := by
  intro s
  have hF := measurable_sincSeries_coeff (W := W) ha
  rw [Measure.map_map (measurable_timeShift s) hF]
  refine measure_pi_ext fun I ↦ ?_
  have hR : Measurable fun (x : ℝ → ℝ) (i : I) ↦ x i :=
    Measurable.of_eval fun i ↦ measurable_pi_apply _
  rw [Measure.map_map hR ((measurable_timeShift s).comp hF), Measure.map_map hR hF]
  have hm : ∀ r : ℝ, Measurable fun ω (i : I) ↦ series a (sincCoeff W (i + r)) ω := fun r ↦
    Measurable.of_eval fun i ↦ measurable_series ha _
  -- the law of a linear combination of the values at the times `i + r`
  have hdual : ∀ (r : ℝ) (L : StrongDual ℝ (I → ℝ)),
      charFunDual (P.map fun ω (i : I) ↦ series a (sincCoeff W (i + r)) ω) L =
        charFun (gaussianReal 0 (v * (∑ i : I, ∑ j : I, L (Pi.single i 1) * L (Pi.single j 1) *
          sinc (2 * π * W * ((i : ℝ) - j))).toNNReal)) 1 := by
    intro r L
    have hL : ∀ y : I → ℝ, L y = ∑ i, L (Pi.single i 1) * y i := fun y ↦ by
      conv_lhs => rw [← Finset.univ_sum_single y]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show (Pi.single i (y i) : I → ℝ) = y i • Pi.single i 1 by
        rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]
    have hS := hasSum_sincCoeff_comb hW Finset.univ (fun i : I ↦ L (Pi.single i 1))
      fun i : I ↦ (i : ℝ) + r
    rw [charFunDual_eq_charFun_map_one, Measure.map_map L.continuous.measurable (hm r)]
    have h1 : (L ∘ fun ω (i : I) ↦ series a (sincCoeff W (i + r)) ω) =ᵐ[P]
        series a fun n ↦ ∑ i : I, L (Pi.single i 1) * sincCoeff W (i + r) n := by
      refine EventuallyEq.trans (ae_of_all _ fun ω ↦ ?_)
        (series_finsetSum ha hind hlaw Finset.univ (fun i : I ↦ L (Pi.single i 1))
          (b := fun i : I ↦ sincCoeff W (i + r)) fun i ↦ summable_sincCoeff hW _)
      exact hL _
    rw [Measure.map_congr h1, map_series ha hind hlaw hS.summable, hS.tsum_eq]
    simp_rw [add_sub_add_right_eq_sub]
  have h2 : (P.map fun ω (i : I) ↦ series a (sincCoeff W (i + s)) ω) =
      P.map fun ω (i : I) ↦ series a (sincCoeff W (i + 0)) ω :=
    Measure.ext_of_charFunDual (funext fun L ↦ by rw [hdual, hdual])
  simp only [add_zero] at h2
  exact h2

/-- The time shift by `1 / 2W` of a cardinal series is the shift by one of its coefficients. -/
private theorem ae_sincSeries_shift (hW : 0 < W) (ha : ∀ n, Measurable (a n))
    (hind : iIndepFun a P) (hlaw : ∀ n, HasLaw (a n) (gaussianReal 0 v) P) (t : ℝ) :
    ∀ᵐ ω ∂P, sincSeries W (fun n ↦ a (n + 1) ω) t =
      timeShift (1 / (2 * W)) (sincSeries W fun n ↦ a n ω) t := by
  filter_upwards [ae_exists_tendsto_series ha hind hlaw
    (summable_sincCoeff hW (t + 1 / (2 * W)))] with ω ⟨L, h1, h2⟩
  have h3 : timeShift (1 / (2 * W)) (sincSeries W fun n ↦ a n ω) t = L := h1.limUnder_eq
  rw [h3]
  refine Tendsto.limUnder_eq (h2.congr fun M ↦ Finset.sum_congr rfl fun n _ ↦ ?_)
  rw [sincCoeff]
  congr 3
  push_cast
  field_simp
  ring

include hW ha hind hlaw in
/-- Band-limited white noise is ergodic: the time shift by `1 / 2W` acts on the independent
coefficients as the shift by one index, which is ergodic. -/
theorem isErgodicEnsemble_sincSeries_gaussian :
    IsErgodicEnsemble (P.map fun ω ↦ sincSeries W fun n ↦ a n ω) := by
  refine ⟨isStationaryEnsemble_sincSeries_gaussian hW ha hind hlaw, fun A hA hinv ↦ ?_⟩
  -- the ensemble as an image of the law of the coefficients
  set ν : Measure (ℤ → ℝ) := Measure.infinitePi fun _ : ℤ ↦ gaussianReal 0 v with hν
  have hc : ∀ n : ℤ, Measurable fun x : ℤ → ℝ ↦ x n := fun n ↦ measurable_pi_apply n
  have hΦ : Measurable fun x : ℤ → ℝ ↦ sincSeries W x :=
    measurable_sincSeries_coeff (a := fun n (x : ℤ → ℝ) ↦ x n) hc
  have hmap : (P.map fun ω ↦ sincSeries W fun n ↦ a n ω) = ν.map fun x ↦ sincSeries W x := by
    have h1 := (iIndepFun_iff_map_fun_eq_infinitePi_map ha).1 hind
    simp_rw [fun n ↦ (hlaw n).map_eq] at h1
    rw [hν, ← h1, Measure.map_map hΦ (Measurable.of_eval ha)]
    rfl
  rw [hmap] at hinv ⊢
  have hind' : iIndepFun (fun (n : ℤ) (x : ℤ → ℝ) ↦ x n) ν :=
    iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have hlaw' : ∀ n : ℤ, HasLaw (fun x : ℤ → ℝ ↦ x n) (gaussianReal 0 v) ν := fun n ↦
    ⟨(hc n).aemeasurable, Measure.infinitePi_map_eval _ _⟩
  rw [Measure.map_apply hΦ hA]
  refine measure_eq_zero_or_one_of_iid_shift _ (hΦ hA) ?_
  have h1 := preimage_ae_eq_of_forall_ae_eq (P := ν)
    (F := fun x : ℤ → ℝ ↦ sincSeries W fun n ↦ x (n + 1))
    (G := fun x : ℤ → ℝ ↦ timeShift (1 / (2 * W)) (sincSeries W x))
    (fun t ↦ ae_sincSeries_shift hW hc hind' hlaw' t) hA
  exact h1.trans ((QuasiMeasurePreserving.mk hΦ.aemeasurable
    Measure.AbsolutelyContinuous.rfl).preimage_ae_eq (hinv (1 / (2 * W))))

end Sinc

end InformationTheory
