module

public import InformationTheory.Ensembles.WhiteNoise
public import InformationTheory.Ensembles.BandLimited
public import InformationTheory.ContinuousChannel.Basic
public import InformationTheory.RateDistortion.SincWindow
public import Mathlib.Probability.Independence.Integration

/-! # Band limited white noise on a window of time

Let `aₖ` be independent Gaussian variables of mean `0` and variance `Q` and
`f(t) = ∑ₖ aₖ sinc (π (2Wt - k))`, white noise of the band `W` and power `Q`. For a finite set `K`
of integers let `S(t) = ∑_{k ∈ K} aₖ sinc (π (2Wt - k))` be the part of the pulses of `K`
(`windowSum`).

* When `K` contains the pulses centred within `L / 2W` of `[0, T]`, the average of
  `∫₀ᵀ (f - S)²` is at most `Q T / L` (`lintegral_windowError_le`).
* For the pulses `k` centred in `[0, T]` at a distance at least `L / 2W` from the ends, the average
  of the squares of `2W ∫ S sₖ` over the outside of `[0, T]` is at most `Q / L`
  (`integral_sq_leakage_le`).
* Any values of the `aₖ`, `k ∈ K`, are approached with a positive probability while `∫₀ᵀ (f - S)²`
  is small (`exists_windowSum_near`), as `f - S` depends on the other coefficients only.

## Main definitions

* `InformationTheory.windowSum`, `InformationTheory.windowError`, `InformationTheory.leakage`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal

namespace InformationTheory

variable {Ω : Type*} {W : ℝ}

/-- The part `∑_{k ∈ K} aₖ sinc (π (2Wt - k))` of the pulses of `K`. -/
noncomputable def windowSum (W : ℝ) (a : ℤ → Ω → ℝ) (K : Finset ℤ) (ω : Ω) (t : ℝ) : ℝ :=
  ∑ k ∈ K, a k ω * sincPulse W k t

/-- The energy `∫₀ᵀ (f - S)²` of the part of `f = ∑ₖ aₖ sinc (π (2Wt - k))` outside `K`. -/
noncomputable def windowError (W : ℝ) (a : ℤ → Ω → ℝ) (K : Finset ℤ) (T : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal
    ((sincSeries W (fun n ↦ a n ω) t - windowSum W a K ω t) ^ 2)

/-- The product `2W ∫ S sₖ` over the outside of `(0, T]`. -/
noncomputable def leakage (W : ℝ) (a : ℤ → Ω → ℝ) (K : Finset ℤ) (T : ℝ) (k : ℤ) (ω : Ω) : ℝ :=
  2 * W * ∫ t in (Set.Ioc 0 T)ᶜ, windowSum W a K ω t * sincPulse W k t

theorem continuous_windowSum (a : ℤ → Ω → ℝ) (K : Finset ℤ) (ω : Ω) :
    Continuous (windowSum W a K ω) :=
  continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_sincPulse k)

theorem memLp_windowSum (hW : 0 < W) (a : ℤ → Ω → ℝ) (K : Finset ℤ) (ω : Ω) :
    MemLp (windowSum W a K ω) 2 volume :=
  memLp_finsetSum _ fun k _ ↦ (memLp_sincPulse hW k).const_mul _

/-- The sum of a cardinal series is a measurable function of the time. -/
theorem measurable_sincSeries (x : ℤ → ℝ) : Measurable (sincSeries W x) :=
  (StronglyMeasurable.limUnder fun M : ℕ ↦ (Finset.measurable_fun_sum
    (Finset.Icc (-(M : ℤ)) M) fun n _ ↦
      (continuous_sincPulse (W := W) n).measurable.const_mul (x n)).stronglyMeasurable).measurable

section Measurable

variable {mΩ : MeasurableSpace Ω} {a : ℤ → Ω → ℝ}

/-- The sum of the cardinal series is jointly measurable in the coefficients and in the time. -/
theorem measurable_sincSeries_prod (ha : ∀ n, Measurable (a n)) :
    Measurable fun p : Ω × ℝ ↦ sincSeries W (fun n ↦ a n p.1) p.2 :=
  (StronglyMeasurable.limUnder fun M : ℕ ↦ (Finset.measurable_fun_sum
    (Finset.Icc (-(M : ℤ)) M) fun n _ ↦ ((ha n).comp measurable_fst).mul
      ((continuous_sincPulse (W := W) n).measurable.comp
        measurable_snd)).stronglyMeasurable).measurable

theorem measurable_sincSeries_apply (ha : ∀ n, Measurable (a n)) (t : ℝ) :
    Measurable fun ω ↦ sincSeries W (fun n ↦ a n ω) t :=
  (StronglyMeasurable.limUnder fun M : ℕ ↦ (Finset.measurable_fun_sum
    (Finset.Icc (-(M : ℤ)) M) fun n _ ↦
      (ha n).mul_const (sincPulse W n t)).stronglyMeasurable).measurable

theorem measurable_windowSum_prod (ha : ∀ n, Measurable (a n)) (K : Finset ℤ) :
    Measurable fun p : Ω × ℝ ↦ windowSum W a K p.1 p.2 :=
  Finset.measurable_fun_sum K fun n _ ↦ ((ha n).comp measurable_fst).mul
    ((continuous_sincPulse (W := W) n).measurable.comp measurable_snd)

theorem measurable_windowError (ha : ∀ n, Measurable (a n)) (K : Finset ℤ) (T : ℝ) :
    Measurable (windowError W a K T) := by
  have h : Measurable fun p : Ω × ℝ ↦ ENNReal.ofReal
      ((sincSeries W (fun n ↦ a n p.1) p.2 - windowSum W a K p.1 p.2) ^ 2) :=
    (((measurable_sincSeries_prod ha).sub (measurable_windowSum_prod ha K)).pow_const
      2).ennreal_ofReal
  exact h.lintegral_prod_right'

/-- The energy of the sum of a cardinal series over `[0, T]` is a measurable function of the
coefficients. -/
theorem measurable_lintegral_sincSeries_sq (ha : ∀ n, Measurable (a n)) (T : ℝ) :
    Measurable fun ω ↦ ∫⁻ t in Set.Ioc 0 T,
      ENNReal.ofReal (sincSeries W (fun n ↦ a n ω) t ^ 2) := by
  have h : Measurable fun p : Ω × ℝ ↦ ENNReal.ofReal
      (sincSeries W (fun n ↦ a n p.1) p.2 ^ 2) :=
    ((measurable_sincSeries_prod ha).pow_const 2).ennreal_ofReal
  exact h.lintegral_prod_right'

end Measurable

section Gaussian

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {a : ℤ → Ω → ℝ} {Q : ℝ}

omit [IsProbabilityMeasure P] in
theorem memLp_of_hasLaw_gaussian (ha : ∀ n, Measurable (a n))
    (hlaw : ∀ n, HasLaw (a n) (gaussianReal 0 Q.toNNReal) P) (n : ℤ) : MemLp (a n) 2 P := by
  have h : MemLp (fun x : ℝ ↦ x) 2 (P.map (a n)) := by
    rw [(hlaw n).map_eq]; exact memLp_id_gaussianReal' 2 (by simp)
  exact (memLp_map_measure_iff (by fun_prop) (ha n).aemeasurable).1 h

/-- The coefficients are orthogonal, of mean square `Q`: `E (∑ⱼ βⱼ aⱼ)² = Q ∑ⱼ βⱼ²`. -/
theorem integral_sum_mul_sq_gaussian (hQ : 0 ≤ Q) (ha : ∀ n, Measurable (a n))
    (hind : iIndepFun a P) (hlaw : ∀ n, HasLaw (a n) (gaussianReal 0 Q.toNNReal) P)
    (J : Finset ℤ) (β : ℤ → ℝ) :
    Integrable (fun ω ↦ (∑ j ∈ J, β j * a j ω) ^ 2) P ∧
      ∫ ω, (∑ j ∈ J, β j * a j ω) ^ 2 ∂P = Q * ∑ j ∈ J, β j ^ 2 := by
  have hL := memLp_of_hasLaw_gaussian ha hlaw
  have hmean : ∀ n, ∫ ω, a n ω ∂P = 0 := fun n ↦ by
    have h := integral_map (μ := P) (ha n).aemeasurable (f := fun x : ℝ ↦ x) (by fun_prop)
    rw [(hlaw n).map_eq, integral_id_gaussianReal] at h
    exact h.symm
  have hvar : ∀ n, variance (a n) P = Q := fun n ↦ by
    have h := variance_map (X := fun x : ℝ ↦ x) (by fun_prop) (ha n).aemeasurable (μ := P)
    rw [(hlaw n).map_eq, variance_fun_id_gaussianReal, Real.coe_toNNReal _ hQ] at h
    exact h.symm
  have hSL : MemLp (fun ω ↦ ∑ j ∈ J, β j * a j ω) 2 P :=
    memLp_finsetSum _ fun j _ ↦ (hL j).const_mul _
  refine ⟨hSL.integrable_sq, ?_⟩
  have hS0 : ∫ ω, ∑ j ∈ J, β j * a j ω ∂P = 0 := by
    rw [integral_finsetSum _ fun j _ ↦ ((hL j).integrable (by simp)).const_mul _]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [integral_const_mul, hmean, mul_zero]
  have h1 := IndepFun.variance_sum (μ := P) (s := J) (X := fun j ω ↦ β j * a j ω)
    (fun j _ ↦ (hL j).const_mul _) fun i _ j _ hij ↦
      (hind.indepFun hij).comp (measurable_const_mul (β i)) (measurable_const_mul (β j))
  have h2 : (∑ j ∈ J, fun ω ↦ β j * a j ω) = fun ω ↦ ∑ j ∈ J, β j * a j ω := by
    funext ω; simp
  rw [h2, variance_of_integral_eq_zero hSL.aestronglyMeasurable.aemeasurable hS0] at h1
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [variance_const_mul, hvar]
  ring

/-- The mean square of `F - ∑ₖ aₖ cₖ` when `E F² = Q` and `E F aₖ = Q cₖ`. -/
private theorem integral_sub_sum_sq (hQ : 0 ≤ Q) (ha : ∀ n, Measurable (a n))
    (hind : iIndepFun a P) (hlaw : ∀ n, HasLaw (a n) (gaussianReal 0 Q.toNNReal) P)
    (K : Finset ℤ) (c : ℤ → ℝ) {F : Ω → ℝ} (hF : MemLp F 2 P) (hF2 : ∫ ω, F ω ^ 2 ∂P = Q)
    (hFa : ∀ k, ∫ ω, F ω * a k ω ∂P = Q * c k) :
    Integrable (fun ω ↦ (F ω - ∑ k ∈ K, a k ω * c k) ^ 2) P ∧
      ∫ ω, (F ω - ∑ k ∈ K, a k ω * c k) ^ 2 ∂P = Q * (1 - ∑ k ∈ K, c k ^ 2) := by
  have hL := memLp_of_hasLaw_gaussian ha hlaw
  have hSL : MemLp (fun ω ↦ ∑ k ∈ K, a k ω * c k) 2 P :=
    memLp_finsetSum _ fun k _ ↦ (hL k).mul_const _
  have hS2 : ∫ ω, (∑ k ∈ K, a k ω * c k) ^ 2 ∂P = Q * ∑ k ∈ K, c k ^ 2 := by
    have h := (integral_sum_mul_sq_gaussian hQ ha hind hlaw K c).2
    simpa only [mul_comm] using h
  have hfS : ∫ ω, F ω * ∑ k ∈ K, a k ω * c k ∂P = Q * ∑ k ∈ K, c k ^ 2 := by
    have h1 : ∀ ω, F ω * ∑ k ∈ K, a k ω * c k = ∑ k ∈ K, c k * (F ω * a k ω) := fun ω ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have h3 : ∀ k, Integrable (fun ω ↦ F ω * a k ω) P := fun k ↦ hF.integrable_mul (hL k)
    simp_rw [h1]
    rw [integral_finsetSum _ fun k _ ↦ (h3 k).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, hFa]
    ring
  refine ⟨(hF.sub hSL).integrable_sq, ?_⟩
  have h2 : (fun ω ↦ (F ω - ∑ k ∈ K, a k ω * c k) ^ 2) = fun ω ↦
      F ω ^ 2 - 2 * (F ω * ∑ k ∈ K, a k ω * c k) + (∑ k ∈ K, a k ω * c k) ^ 2 := by
    funext ω; ring
  have hi2 : Integrable (fun ω ↦ 2 * (F ω * ∑ k ∈ K, a k ω * c k)) P :=
    (hF.integrable_mul hSL).const_mul 2
  have hi3 : Integrable (fun ω ↦ F ω ^ 2 - 2 * (F ω * ∑ k ∈ K, a k ω * c k)) P :=
    hF.integrable_sq.sub hi2
  rw [h2, integral_add hi3 hSL.integrable_sq, integral_sub hF.integrable_sq hi2,
    integral_const_mul, hF2, hfS, hS2]
  ring

/-- At each time, the mean square of the part of white noise outside `K` is
`Q (1 - ∑_{k ∈ K} sₖ(t)²)`. -/
theorem integral_sub_windowSum_sq (hW : 0 < W) (hQ : 0 < Q) (ha : ∀ n, Measurable (a n))
    (hind : iIndepFun a P) (hlaw : ∀ n, HasLaw (a n) (gaussianReal 0 Q.toNNReal) P)
    (K : Finset ℤ) (t : ℝ) :
    Integrable (fun ω ↦ (sincSeries W (fun n ↦ a n ω) t - windowSum W a K ω t) ^ 2) P ∧
      ∫ ω, (sincSeries W (fun n ↦ a n ω) t - windowSum W a K ω t) ^ 2 ∂P =
        Q * (1 - ∑ k ∈ K, sincPulse W k t ^ 2) := by
  set F : Ω → ℝ := fun ω ↦ sincSeries W (fun n ↦ a n ω) t with hFdef
  have hfm : Measurable F := measurable_sincSeries_apply ha t
  have hcov : ∀ s : ℝ, ∫ ω, F ω * sincSeries W (fun n ↦ a n ω) s ∂P =
      Q * sinc (2 * π * W * (t - s)) := fun s ↦ by
    have h := integral_sincSeries_mul_sincSeries_gaussian hW ha hind hlaw t s
    rwa [Real.coe_toNNReal _ hQ.le] at h
  have hf2 : ∫ ω, F ω ^ 2 ∂P = Q := by
    have h := hcov t
    rw [sub_self, mul_zero, sinc_zero, mul_one] at h
    rw [← h]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ pow_two (F ω))
  have hfL : MemLp F 2 P := by
    rw [memLp_two_iff_integrable_sq hfm.aestronglyMeasurable]
    exact Integrable.of_integral_ne_zero (by rw [hf2]; exact hQ.ne')
  have hFa : ∀ k : ℤ, ∫ ω, F ω * a k ω ∂P = Q * sincPulse W k t := fun k ↦ by
    have h := hcov (k / (2 * W))
    have h1 : (fun ω ↦ F ω * sincSeries W (fun n ↦ a n ω) (k / (2 * W))) =
        fun ω ↦ F ω * a k ω := funext fun ω ↦ by
      rw [sincSeries_div hW (fun n ↦ a n ω) k]
    rw [h1] at h
    rw [h, sincPulse]
    congr 2
    field_simp
  exact integral_sub_sum_sq hQ.le ha hind hlaw K (fun k ↦ sincPulse W k t) hfL hf2 hFa

/-- When the window contains the pulses centred within `L / 2W` of `[0, T]`, the average of the
energy `∫₀ᵀ (f - S)²` is at most `Q T / L`. -/
theorem lintegral_windowError_le (hW : 0 < W) (hQ : 0 < Q) (ha : ∀ n, Measurable (a n))
    (hind : iIndepFun a P) (hlaw : ∀ n, HasLaw (a n) (gaussianReal 0 Q.toNNReal) P)
    {p q : ℤ} {L T : ℝ} (hL : 1 ≤ L) (hp : p + L ≤ 0) (hq : 2 * W * T ≤ q - L) :
    ∫⁻ ω, windowError W a (Finset.Icc p q) T ω ∂P ≤ ENNReal.ofReal (Q * T / L) := by
  have hL0 : 0 < L := by linarith
  have hm : Measurable fun x : Ω × ℝ ↦ ENNReal.ofReal
      ((sincSeries W (fun n ↦ a n x.1) x.2 - windowSum W a (Finset.Icc p q) x.1 x.2) ^ 2) :=
    (((measurable_sincSeries_prod ha).sub (measurable_windowSum_prod ha _)).pow_const
      2).ennreal_ofReal
  unfold windowError
  rw [lintegral_lintegral_swap (f := fun ω t ↦ ENNReal.ofReal
    ((sincSeries W (fun n ↦ a n ω) t - windowSum W a (Finset.Icc p q) ω t) ^ 2)) hm.aemeasurable]
  calc ∫⁻ t in Set.Ioc 0 T, ∫⁻ ω, ENNReal.ofReal
        ((sincSeries W (fun n ↦ a n ω) t - windowSum W a (Finset.Icc p q) ω t) ^ 2) ∂P
      ≤ ∫⁻ _ in Set.Ioc 0 T, ENNReal.ofReal (Q / L) := by
        refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
        obtain ⟨h1, h2⟩ := integral_sub_windowSum_sq hW hQ ha hind hlaw (Finset.Icc p q) t
        rw [← ofReal_integral_eq_lintegral_ofReal h1 (Eventually.of_forall fun _ ↦ sq_nonneg _),
          h2]
        refine ENNReal.ofReal_le_ofReal ?_
        have h3 : 0 ≤ 2 * W * t := mul_nonneg (by positivity) ht.1.le
        have h4 : 2 * W * t ≤ 2 * W * T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
        have h5 := one_sub_sum_sincPulse_sq_le hW hL (by linarith : (p : ℝ) + L ≤ 2 * W * t)
          (by linarith : 2 * W * t ≤ q - L)
        calc Q * (1 - ∑ k ∈ Finset.Icc p q, sincPulse W k t ^ 2) ≤ Q * (1 / L) := by gcongr
          _ = Q / L := by ring
    _ = _ := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

omit [MeasurableSpace Ω] in
/-- The leakage as a linear function of the coefficients. -/
theorem leakage_eq (hW : 0 < W) (a : ℤ → Ω → ℝ) (K : Finset ℤ) (T : ℝ) (k : ℤ) (ω : Ω) :
    leakage W a K T k ω =
      ∑ j ∈ K, (2 * W * ∫ t in (Set.Ioc 0 T)ᶜ, sincPulse W j t * sincPulse W k t) * a j ω := by
  have hi : ∀ j, IntegrableOn (fun t ↦ sincPulse W j t * sincPulse W k t) (Set.Ioc 0 T)ᶜ :=
    fun j ↦ ((memLp_sincPulse hW j).integrable_mul (memLp_sincPulse hW k)).integrableOn
  rw [leakage]
  have h1 : (fun t ↦ windowSum W a K ω t * sincPulse W k t) = fun t ↦
      ∑ j ∈ K, a j ω * (sincPulse W j t * sincPulse W k t) := by
    funext t
    rw [windowSum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, integral_finsetSum _ fun j _ ↦ (hi j).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul]
  ring

theorem measurable_leakage (hW : 0 < W) (ha : ∀ n, Measurable (a n)) (K : Finset ℤ) (T : ℝ)
    (k : ℤ) : Measurable (leakage W a K T k) := by
  have : leakage W a K T k = fun ω ↦ ∑ j ∈ K,
      (2 * W * ∫ t in (Set.Ioc 0 T)ᶜ, sincPulse W j t * sincPulse W k t) * a j ω :=
    funext fun ω ↦ leakage_eq hW a K T k ω
  rw [this]
  exact Finset.measurable_fun_sum K fun j _ ↦ (ha j).const_mul _

/-- The mean square of the leakage of a pulse centred in `[0, T]` at a distance at least `L / 2W`
from the ends is at most `Q / L`. -/
theorem integral_sq_leakage_le (hW : 0 < W) (hQ : 0 < Q) (ha : ∀ n, Measurable (a n))
    (hind : iIndepFun a P) (hlaw : ∀ n, HasLaw (a n) (gaussianReal 0 Q.toNNReal) P) (K : Finset ℤ)
    {k : ℤ} {L T : ℝ} (hL : 0 < L) (hk : L ≤ k) (hk' : k ≤ 2 * W * T - L) :
    Integrable (fun ω ↦ leakage W a K T k ω ^ 2) P ∧
      ∫ ω, leakage W a K T k ω ^ 2 ∂P ≤ Q / L := by
  set γ : ℤ → ℝ := fun j ↦ 2 * W * ∫ t in (Set.Ioc 0 T)ᶜ, sincPulse W j t * sincPulse W k t with hγ
  obtain ⟨h1, h2⟩ := integral_sum_mul_sq_gaussian hQ.le ha hind hlaw K γ
  simp only [leakage_eq hW]
  refine ⟨h1, ?_⟩
  rw [h2]
  -- Bessel's inequality for the part of the pulse outside the window
  have hs : MeasurableSet (Set.Ioc 0 T)ᶜ := measurableSet_Ioc.compl
  set h : ℝ → ℝ := (Set.Ioc 0 T)ᶜ.indicator (sincPulse W k) with hh
  have hhL : MemLp h 2 volume := (memLp_sincPulse hW k).indicator hs.nullMeasurableSet
  have h3 := sum_sq_integral_mul_sincPulse_le hW hhL K
  have h4 : ∀ j, ∫ t, h t * sincPulse W j t =
      ∫ t in (Set.Ioc 0 T)ᶜ, sincPulse W j t * sincPulse W k t := fun j ↦ by
    rw [← integral_indicator hs]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ (Set.Ioc 0 T)ᶜ
    · simp only [hh, Set.indicator_of_mem ht]; ring
    · simp only [hh, Set.indicator_of_notMem ht, zero_mul]
  have h5 : ∫ t, h t ^ 2 = ∫ t in (Set.Ioc 0 T)ᶜ, sincPulse W k t ^ 2 := by
    rw [← integral_indicator hs]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ (Set.Ioc 0 T)ᶜ
    · simp only [hh, Set.indicator_of_mem ht]
    · simp only [hh, Set.indicator_of_notMem ht]; norm_num
  simp only [h4, h5] at h3
  calc Q * ∑ j ∈ K, γ j ^ 2 ≤ Q * (1 / L) := by
        gcongr
        exact h3.trans (integral_compl_sincPulse_sq_le hW hL hk hk')
    _ = Q / L := by ring

omit [IsProbabilityMeasure P] in
/-- The coefficients of `m` successive pulses are white Gaussian noise of power `Q`. -/
theorem map_coeff_eq_whiteNoise [IsProbabilityMeasure P] (ha : ∀ n, Measurable (a n))
    (hind : iIndepFun a P) (hlaw : ∀ n, HasLaw (a n) (gaussianReal 0 Q.toNNReal) P) (p : ℤ)
    (m : ℕ) : P.map (fun ω (i : Fin m) ↦ a (p + (i : ℕ)) ω) = whiteNoise m Q := by
  have hinj : Function.Injective fun i : Fin m ↦ p + ((i : ℕ) : ℤ) := fun i j h ↦ by
    simpa [Fin.ext_iff] using h
  have h := (iIndepFun_iff_map_fun_eq_pi_map fun i : Fin m ↦
    (ha (p + ((i : ℕ) : ℤ))).aemeasurable).1 (hind.precomp hinj)
  rw [whiteNoise, h]
  congr 1
  funext i
  exact (hlaw _).map_eq

/-- Any values of the coefficients in the window are approached with a positive probability while
the energy of the rest is at most twice the bound of its average. -/
theorem exists_windowSum_near (hW : 0 < W) (hQ : 0 < Q) (ha : ∀ n, Measurable (a n))
    (hind : iIndepFun a P) (hlaw : ∀ n, HasLaw (a n) (gaussianReal 0 Q.toNNReal) P)
    {p : ℤ} {m : ℕ} {L T : ℝ} (hL : 1 ≤ L) (hT : 0 < T) (hp : p + L ≤ 0)
    (hq : 2 * W * T ≤ (p + m - 1 : ℤ) - L) (c : Fin m → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ω, ∑ i : Fin m, (a (p + (i : ℕ)) ω - c i) ^ 2 < ρ ∧
      windowError W a (Finset.Icc p (p + m - 1)) T ω ≤ ENNReal.ofReal (2 * (Q * T / L)) := by
  classical
  set K := Finset.Icc p (p + m - 1) with hK
  -- the event on the coefficients of the window
  set A : Set Ω := {ω | ∑ i : Fin m, (a (p + (i : ℕ)) ω - c i) ^ 2 < ρ} with hA
  have hAP : P A ≠ 0 := by
    have hU : IsOpen {x : Fin m → ℝ | ∑ i, (x i - c i) ^ 2 < ρ} :=
      isOpen_lt (by fun_prop) continuous_const
    have hXm : Measurable fun ω (i : Fin m) ↦ a (p + (i : ℕ)) ω :=
      Measurable.of_eval fun i ↦ ha _
    have h1 : P A = whiteNoise m Q {x : Fin m → ℝ | ∑ i, (x i - c i) ^ 2 < ρ} := by
      rw [← map_coeff_eq_whiteNoise ha hind hlaw p m, Measure.map_apply hXm hU.measurableSet]
      rfl
    have hpos : (whiteNoise m Q).IsOpenPosMeasure := by
      have hv : Q.toNNReal ≠ 0 := by simpa using hQ
      have : (gaussianReal 0 Q.toNNReal).IsOpenPosMeasure :=
        (gaussianReal_absolutelyContinuous' 0 hv).isOpenPosMeasure
      unfold whiteNoise
      infer_instance
    rw [h1]
    exact (hU.measure_pos _ ⟨c, by simpa using hρ⟩).ne'
  -- the coefficients outside the window
  set b : ℤ → Ω → ℝ := fun n ω ↦ if n ∈ K then 0 else a n ω with hb
  set R : Ω → ℝ≥0∞ := fun ω ↦
    ∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal (sincSeries W (fun n ↦ b n ω) t ^ 2) with hR
  have hRe : ∀ᵐ ω ∂P, windowError W a K T ω = R ω := by
    have hbm : ∀ n, Measurable (b n) := fun n ↦ by
      by_cases h : n ∈ K
      · simp only [hb, h, ite_true]; exact measurable_const
      · simp only [hb, h, ite_false]; exact ha n
    have hset : MeasurableSet {x : Ω × ℝ | sincSeries W (fun n ↦ a n x.1) x.2 -
        windowSum W a K x.1 x.2 = sincSeries W (fun n ↦ b n x.1) x.2} :=
      measurableSet_eq_fun ((measurable_sincSeries_prod ha).sub (measurable_windowSum_prod ha K))
        (measurable_sincSeries_prod hbm)
    have h1 : ∀ t : ℝ, ∀ᵐ ω ∂P, sincSeries W (fun n ↦ a n ω) t - windowSum W a K ω t =
        sincSeries W (fun n ↦ b n ω) t := fun t ↦ by
      filter_upwards [ae_exists_tendsto_sinc_gaussian hW ha hind hlaw t] with ω ⟨l, hl⟩
      have h2 : sincSeries W (fun n ↦ a n ω) t = l := hl.limUnder_eq
      rw [h2]
      symm
      refine Tendsto.limUnder_eq ((hl.sub_const (windowSum W a K ω t)).congr' ?_)
      obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, K ⊆ Finset.Icc (-(M₀ : ℤ)) M₀ := by
        refine ⟨(|p| + |p + m - 1|).toNat, Finset.Icc_subset_Icc ?_ ?_⟩
        · have := neg_abs_le p; have := abs_nonneg (p + m - 1); omega
        · have := le_abs_self (p + m - 1); have := abs_nonneg p; omega
      filter_upwards [eventually_ge_atTop M₀] with M hM
      have hsub : K ⊆ Finset.Icc (-(M : ℤ)) M :=
        hM₀.trans (Finset.Icc_subset_Icc (by omega) (by omega))
      rw [windowSum, ← Finset.sum_sdiff hsub, add_sub_assoc]
      rw [← Finset.sum_sdiff (f := fun n ↦ b n ω * sinc (π * (2 * W * t - n))) hsub]
      have h3 : ∑ n ∈ K, b n ω * sinc (π * (2 * W * t - n)) = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by simp only [hb, hn, ite_true, zero_mul]
      have h4 : ∑ n ∈ K, a n ω * sinc (π * (2 * W * t - n)) -
          ∑ k ∈ K, a k ω * sincPulse W k t = 0 :=
        sub_self _
      rw [h3, h4]
      congr 1
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      simp only [hb, (Finset.mem_sdiff.1 hn).2, ite_false]
    have h5 := (Measure.ae_prod_iff_ae_ae (μ := P) (ν := volume.restrict (Set.Ioc 0 T)) hset).2
      ((Measure.ae_ae_comm (p := fun ω t ↦ sincSeries W (fun n ↦ a n ω) t - windowSum W a K ω t =
        sincSeries W (fun n ↦ b n ω) t) hset).2 (Eventually.of_forall h1))
    filter_upwards [Measure.ae_ae_of_ae_prod h5] with ω hω
    exact lintegral_congr_ae (hω.mono fun t ht ↦ by simp only [ht])
  -- the energy of the rest is small with a positive probability
  set B : Set Ω := {ω | R ω ≤ ENNReal.ofReal (2 * (Q * T / L))} with hB
  have hbound : 0 < Q * T / L := by positivity
  have hBP : P B ≠ 0 := by
    intro h0
    have h1 : ∀ᵐ ω ∂P, ENNReal.ofReal (2 * (Q * T / L)) ≤ windowError W a K T ω := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0, hRe] with ω h2 h3
      rw [h3]
      exact (not_le.1 h2).le
    have h2 := (lintegral_mono_ae h1).trans
      (lintegral_windowError_le hW hQ ha hind hlaw hL hp hq)
    rw [lintegral_const, measure_univ, mul_one, ENNReal.ofReal_le_ofReal_iff hbound.le] at h2
    linarith
  -- independence
  let mm : ℤ → MeasurableSpace Ω := fun n ↦ MeasurableSpace.comap (a n) inferInstance
  have hmle : ∀ n, mm n ≤ ‹MeasurableSpace Ω› := fun n ↦ (ha n).comap_le
  have hindep := indep_iSup_of_disjoint hmle hind.iIndep
    (disjoint_compl_right (a := (K : Set ℤ)))
  have hAK : MeasurableSet[⨆ n ∈ (K : Set ℤ), mm n] A := by
    have h1 : ∀ i : Fin m, Measurable[⨆ n ∈ (K : Set ℤ), mm n] (a (p + (i : ℕ))) := fun i ↦ by
      have hi : p + ((i : ℕ) : ℤ) ∈ (K : Set ℤ) := by
        have := i.2
        rw [hK, Finset.coe_Icc, Set.mem_Icc]
        constructor <;> omega
      exact Measurable.mono (comap_measurable (a (p + (i : ℕ))))
        (le_iSup₂_of_le _ hi le_rfl) le_rfl
    have h2 : Measurable[⨆ n ∈ (K : Set ℤ), mm n]
        fun ω ↦ ∑ i : Fin m, (a (p + (i : ℕ)) ω - c i) ^ 2 :=
      Finset.measurable_fun_sum _ fun i _ ↦ ((h1 i).sub_const _).pow_const 2
    exact h2 measurableSet_Iio
  have hBK : MeasurableSet[⨆ n ∈ (K : Set ℤ)ᶜ, mm n] B := by
    have h1 : ∀ n, Measurable[⨆ n ∈ (K : Set ℤ)ᶜ, mm n] (b n) := fun n ↦ by
      by_cases h : n ∈ K
      · simp only [hb, h, ite_true]; exact measurable_const
      · simp only [hb, h, ite_false]
        exact Measurable.mono (comap_measurable (a n))
          (le_iSup₂_of_le n (by simpa using h) le_rfl) le_rfl
    have h2 : Measurable[⨆ n ∈ (K : Set ℤ)ᶜ, mm n] R :=
      @measurable_lintegral_sincSeries_sq Ω W (⨆ n ∈ (K : Set ℤ)ᶜ, mm n) b h1 T
    exact h2 measurableSet_Iic
  have hAB : P (A ∩ B) ≠ 0 := by
    rw [(Indep_iff _ _ _).1 hindep A B hAK hBK]
    exact mul_ne_zero hAP hBP
  have hABe : P ((A ∩ B) ∩ {ω | windowError W a K T ω = R ω}) ≠ 0 := by
    rwa [measure_inter_conull (ae_iff.1 hRe)]
  obtain ⟨ω, ⟨hω1, hω2⟩, hω3⟩ := nonempty_of_measure_ne_zero hABe
  exact ⟨ω, hω1, by rw [show windowError W a K T ω = R ω from hω3]; exact hω2⟩

end Gaussian

end InformationTheory
