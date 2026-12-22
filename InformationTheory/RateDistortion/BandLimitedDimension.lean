module

public import InformationTheory.RateDistortion.BandLimitedInterpolation
public import InformationTheory.RateDistortion.WhiteNoiseCovering

/-! # The dimension rate of a band limited ensemble of bounded power

An ensemble of functions which are the sums of their cardinal series for the band `W`, with
`E f(t)² ≤ S` at every time `t`, has a dimension rate at most `2W` for the root mean square
discrepancy, when it has one (`dimensionRate_le_of_bandLimited`). A stationary ensemble of finite
power is one (`lintegral_sq_apply_eq`).

Proof. Let `W' > W`. The functions are recovered on `[0, T]`, up to a small error, from the
`2W'T + O(1)` samples at the points `i / 2W'` near `[0, T]` (`lintegral_sub_interpolation_sq_le`).
Apart from a set of small measure the sum of the squares of these samples is `O(T)`. Rounding them
to the multiples of a small part of `ε` leaves at most `(C / ε)^{2W'T + O(1)}` values
(`card_filter_sum_sq_le`), and two functions with the same rounded samples are within `ε` of one
another. So `log N(ε, δ, T) ≤ 2W'T (log (1/ε) + C')` for large `T`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal

namespace InformationTheory

/-- A set mapped into a finite set is covered, up to equal values of the map, by at most as many of
its elements as the finite set has. -/
theorem exists_finset_representatives {Ω ζ : Type*} (G : Set Ω) (Z : Finset ζ) (q : Ω → ζ)
    (h : ∀ ω ∈ G, q ω ∈ Z) :
    ∃ s : Finset Ω, s.card ≤ Z.card ∧ ∀ β ∈ G, ∃ α ∈ s, α ∈ G ∧ q α = q β := by
  classical
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · exact ⟨∅, by simp, fun β ↦ (hΩ.false β).elim⟩
  let c : ζ → Ω := fun z ↦ if hz : ∃ ω ∈ G, q ω = z then hz.choose else Classical.arbitrary Ω
  refine ⟨Z.image c, Finset.card_image_le, fun β hβ ↦
    ⟨c (q β), Finset.mem_image_of_mem c (h β hβ), ?_⟩⟩
  have hz : ∃ ω ∈ G, q ω = q β := ⟨β, hβ, rfl⟩
  have hc : c (q β) = hz.choose := dite_eq_left hz
  rw [hc]
  exact hz.choose_spec

/-- The integer parts of the multiples `yᵢ / τ` of a block with `∑ᵢ yᵢ² ≤ m A` are in the set of the
integer vectors with `∑ᵢ zᵢ² ≤ m b²`, for `b² = 2A / τ² + 2`. -/
private theorem floor_mem_filter {m : ℕ} {y : Fin m → ℝ} {A τ b : ℝ}
    (hb2 : b ^ 2 = 2 * A / τ ^ 2 + 2) (hy : ∑ i, y i ^ 2 ≤ m * A) :
    (fun i ↦ ⌊y i / τ⌋) ∈ (Fintype.piFinset fun _ : Fin m ↦
      Finset.Icc (-(⌈m * b ^ 2⌉₊ : ℤ)) ⌈m * b ^ 2⌉₊).filter
        fun z ↦ ∑ i, (z i : ℝ) ^ 2 ≤ m * b ^ 2 := by
  have h1 : ∀ i, (⌊y i / τ⌋ : ℝ) ^ 2 ≤ 2 * (y i ^ 2 / τ ^ 2) + 2 := fun i ↦ by
    set z := y i / τ with hz
    have h2 : (⌊z⌋ : ℝ) ≤ z := Int.floor_le _
    have h3 : z < ⌊z⌋ + 1 := Int.lt_floor_add_one _
    have h4 : y i ^ 2 / τ ^ 2 = z ^ 2 := by rw [hz, div_pow]
    rw [h4]
    have h5 : ((⌊z⌋ : ℝ) - z) ^ 2 ≤ 1 := by
      have : |(⌊z⌋ : ℝ) - z| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) this
    nlinarith [sq_nonneg ((⌊z⌋ : ℝ) - 2 * z)]
  have h2 : ∑ i, (⌊y i / τ⌋ : ℝ) ^ 2 ≤ m * b ^ 2 := by
    calc ∑ i, (⌊y i / τ⌋ : ℝ) ^ 2 ≤ ∑ i : Fin m, (2 * (y i ^ 2 / τ ^ 2) + 2) :=
          Finset.sum_le_sum fun i _ ↦ h1 i
      _ = 2 / τ ^ 2 * (∑ i : Fin m, y i ^ 2) + m * 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          · exact Finset.sum_congr rfl fun i _ ↦ by ring
          · simp
      _ ≤ 2 / τ ^ 2 * (m * A) + m * 2 := by gcongr
      _ = m * b ^ 2 := by rw [hb2]; ring
  refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i ↦ ?_, h2⟩
  have h3 : (⌊y i / τ⌋ : ℝ) ^ 2 ≤ ⌈m * b ^ 2⌉₊ :=
    (Finset.single_le_sum (f := fun i ↦ (⌊y i / τ⌋ : ℝ) ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i)).trans (h2.trans (Nat.le_ceil _))
  have h4 : ⌊y i / τ⌋ ^ 2 ≤ (⌈m * b ^ 2⌉₊ : ℤ) := by exact_mod_cast h3
  rw [Finset.mem_Icc]
  constructor <;> nlinarith [sq_nonneg (⌊y i / τ⌋ - 1), sq_nonneg (⌊y i / τ⌋ + 1)]

/-- The base of the number of rounded blocks, in terms of `log (1/ε)`. -/
private theorem exp_two_mul_le {A Γ ε τ : ℝ} (hΓ : 0 < Γ) (hε0 : 0 < ε)
    (hε1 : ε < 1) (hτ0 : 0 < τ) (hτ : τ ^ 2 * Γ = ε ^ 2) :
    exp 2 * (1 + √(2 * A / τ ^ 2 + 2)) ≤
      exp (log (1 / ε) + (2 + log (1 + √(2 * A * Γ + 2)))) := by
  set c := √(2 * A * Γ + 2) with hc
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have h2 : √(2 * A / τ ^ 2 + 2) ≤ c / ε := by
    rw [le_div_iff₀ hε0, hc]
    have h3 : √(2 * A / τ ^ 2 + 2) * ε = √((2 * A / τ ^ 2 + 2) * ε ^ 2) := by
      rw [Real.sqrt_mul' _ (sq_nonneg ε), Real.sqrt_sq hε0.le]
    rw [h3]
    refine Real.sqrt_le_sqrt ?_
    have h4 : 2 * A / τ ^ 2 * ε ^ 2 = 2 * A * Γ := by rw [← hτ]; field_simp
    have h5 : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le hε1.le
    nlinarith
  have h4 : 1 + √(2 * A / τ ^ 2 + 2) ≤ (1 + c) * (1 / ε) := by
    have h5 : 1 ≤ 1 / ε := (one_le_div hε0).2 hε1.le
    calc 1 + √(2 * A / τ ^ 2 + 2) ≤ 1 / ε + c / ε := add_le_add h5 h2
      _ = _ := by ring
  have h6 : exp (log (1 / ε) + (2 + log (1 + c))) = exp 2 * ((1 + c) * (1 / ε)) := by
    rw [show log (1 / ε) + (2 + log (1 + c)) = 2 + (log (1 + c) + log (1 / ε)) by ring,
      exp_add, exp_add, exp_log (by linarith), exp_log (by positivity)]
  rw [h6]
  gcongr

/-- Two functions within `ε / 4` of functions within `ε / 2` of one another are within `ε`. -/
private theorem rmsDistance_le_of_near {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) {u v y z : ℝ → ℝ}
    (hu : Measurable u) (hv : Measurable v)
    (e1 : eLpNorm (fun t ↦ u t - y t) 2 (volume.restrict (Set.Ioc 0 T)) ≤
      ENNReal.ofReal (√T * (ε / 4)))
    (e2 : eLpNorm (fun t ↦ v t - z t) 2 (volume.restrict (Set.Ioc 0 T)) ≤
      ENNReal.ofReal (√T * (ε / 4)))
    (e3 : eLpNorm (fun t ↦ y t - z t) 2 (volume.restrict (Set.Ioc 0 T)) ≤
      ENNReal.ofReal (√T * (ε / 2))) :
    rmsDistance T u v ≤ ENNReal.ofReal ε := by
  rw [rmsDistance_le_iff_eLpNorm hT hε.le hu hv]
  have hsplit : (fun t ↦ u t - v t) =
      (fun t ↦ u t - y t) + (fun t ↦ y t - z t) - fun t ↦ v t - z t := by
    funext t
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [hsplit]
  calc _ ≤ (ENNReal.ofReal (√T * (ε / 4)) + ENNReal.ofReal (√T * (ε / 2))) +
        ENNReal.ofReal (√T * (ε / 4)) := by
        refine (eLpNorm_sub_le (by norm_num)).trans (add_le_add ?_ e2)
        exact (eLpNorm_add_le (by norm_num)).trans (add_le_add e1 e3)
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ}
  {f : Ω → ℝ → ℝ}

/-- **Covering a band limited ensemble of bounded power.** For `W < W'` and `δ > 0` there is a
constant `C ≥ 0` such that, for every `ε ∈ (0, 1)` and every large `T`, at most
`exp (T · 2W' (log (1/ε) + C))` functions of the ensemble suffice for all its functions apart from a
set of measure at most `δ` to be within the root mean square distance `ε` of one of them. -/
theorem exists_eventually_covering_of_bandLimited (hW : 0 < W) (hf : ∀ t, Measurable fun ω ↦ f ω t)
    (hband : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M,
      f ω (n / (2 * W)) * sinc (π * (2 * W * t - n))) atTop (𝓝 (f ω t))) {S : ℝ}
    (hpow : ∀ t, ∫⁻ ω, ENNReal.ofReal (f ω t ^ 2) ∂P ≤ ENNReal.ofReal S)
    {W' : ℝ} (hWW' : W < W') {W'' : ℝ} (hW'' : W' < W'') {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ T : ℝ in atTop, ∃ s : Finset Ω,
      P {β | ∀ α ∈ s, ENNReal.ofReal ε < rmsDistance T (f α) (f β)} ≤ ENNReal.ofReal δ ∧
        (s.card : ℝ) ≤ exp (T * (2 * W'' * (log (1 / ε) + C))) := by
  have hW' : 0 < W' := hW.trans hWW'
  set R := 2 * W' with hR
  have hR0 : 0 < R := by positivity
  set Q := max S 0 with hQ
  have hQ0 : 0 ≤ Q := le_max_right _ _
  replace hpow : ∀ t, ∫⁻ ω, ENNReal.ofReal (f ω t ^ 2) ∂P ≤ ENNReal.ofReal Q := fun t ↦
    (hpow t).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  -- the kernels of the interpolation
  obtain ⟨g, Cg, hCg, hgc, hgle, hint⟩ := exists_interpolation hW hWW'
  set ψ : ℤ → ℝ → ℝ := fun i t ↦ g (t - i / R) * sincPulse W' i t with hψ
  have hψc : ∀ i, Continuous (ψ i) := fun i ↦ by
    have := continuous_sincPulse (W := W') i
    fun_prop
  have hψle : ∀ i t, |ψ i t| ≤ Cg * ((1 + (t - i / R) ^ 2) ^ 2)⁻¹ := fun i t ↦ by
    rw [hψ, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sincPulse_le_one i t)).trans (hgle _)
  obtain ⟨C₁, hC₁, hker⟩ := exists_sum_kernel_le hR0 hCg
  replace hker := hker ψ hψle
  -- the integrals of the kernels
  have hgI : Integrable g := by
    refine (integrable_inv_one_add_sq.const_mul Cg).mono' hgc.aestronglyMeasurable
      (Eventually.of_forall fun u ↦ ?_)
    refine (hgle u).trans (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) hCg)
    nlinarith [sq_nonneg u]
  set C₂ := ∫ u, |g u| with hC₂
  have hC₂0 : 0 ≤ C₂ := integral_nonneg fun _ ↦ abs_nonneg _
  have hψI : ∀ i, ∫⁻ t, ENNReal.ofReal |ψ i t| ≤ ENNReal.ofReal C₂ := fun i ↦ by
    calc ∫⁻ t, ENNReal.ofReal |ψ i t| ≤ ∫⁻ t, ENNReal.ofReal |g (t - i / R)| := by
          refine lintegral_mono fun t ↦ ENNReal.ofReal_le_ofReal ?_
          rw [hψ, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (abs_sincPulse_le_one i t)
      _ = ∫⁻ t, ENNReal.ofReal |g t| :=
          lintegral_sub_right_eq_self (fun t ↦ ENNReal.ofReal |g t|) _
      _ = ENNReal.ofReal C₂ := (ofReal_integral_eq_lintegral_ofReal hgI.abs
          (Eventually.of_forall fun _ ↦ abs_nonneg _)).symm
      _ ≤ _ := le_rfl
  -- the constants
  set A := 2 * (Q + 1) / δ with hA
  have hA0 : 0 < A := by positivity
  set Γ := 4 * (C₁ * C₂ + 1) * (R + 1) with hΓ
  have hΓ0 : 0 < Γ := by positivity
  set c := √(2 * A * Γ + 2) with hc
  have hc1 : 1 ≤ c := by
    rw [hc]; exact Real.one_le_sqrt.2 (by nlinarith [mul_pos hA0 hΓ0])
  set C := 2 + log (1 + c) with hC
  have hC0 : 0 ≤ C := by
    have := log_nonneg (by linarith : 1 ≤ 1 + c); positivity
  refine ⟨C, hC0, fun ε hε ↦ ?_⟩
  obtain ⟨hε0, hε1⟩ := hε
  -- the step `τ` of the rounding, `τ² Γ = ε²`
  set τ := ε / √Γ with hτ
  have hsΓ : 0 < √Γ := Real.sqrt_pos.2 hΓ0
  have hτ0 : 0 < τ := by positivity
  have hτ2 : τ ^ 2 * Γ = ε ^ 2 := by
    rw [hτ, div_pow, Real.sq_sqrt hΓ0.le]; field_simp
  -- the margin of the window
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ (C₁ / (1 + r ^ 2)) ^ 2 * Q ≤ ε ^ 2 / 16 * (δ / 2) := by
    have h1 : Tendsto (fun r : ℝ ↦ (C₁ / (1 + r ^ 2)) ^ 2 * Q) atTop (𝓝 0) := by
      have h2 : Tendsto (fun r : ℝ ↦ C₁ / (1 + r ^ 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop (by norm_num)))
      simpa using (h2.pow 2).mul_const Q
    obtain ⟨r, h3, h4⟩ := ((h1.eventually_le_const (by positivity :
      0 < ε ^ 2 / 16 * (δ / 2))).and (eventually_ge_atTop 0)).exists
    exact ⟨r, h4, h3⟩
  set L := ⌈r * R⌉₊ with hL
  have hrL : r * R ≤ L := Nat.le_ceil _
  -- the number of samples
  have hlim1 : Tendsto (fun T : ℝ ↦ ((⌈R * T⌉₊ + (2 * L + 1) : ℕ) : ℝ) / T) atTop (𝓝 R) := by
    have h1 : Tendsto (fun T : ℝ ↦ (⌈R * T⌉₊ : ℝ) / T) atTop (𝓝 R) :=
      tendsto_nat_ceil_mul_div_atTop hR0.le
    have h2 : Tendsto (fun T : ℝ ↦ ((2 * L + 1 : ℕ) : ℝ) / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine ((h1.add h2).congr fun T ↦ ?_).trans (by rw [add_zero])
    push_cast
    ring
  filter_upwards [eventually_gt_atTop 0, hlim1.eventually_le_const (by linarith : R < R + 1),
    hlim1.eventually_le_const (by rw [hR]; linarith : R < 2 * W'')] with T hT hm1 hm2
  set m := ⌈R * T⌉₊ + (2 * L + 1) with hm
  have hm0 : (0 : ℝ) < m := by rw [hm]; positivity
  have hm1' : (m : ℝ) ≤ (R + 1) * T := (div_le_iff₀ hT).1 hm1
  have hm2' : (m : ℝ) ≤ 2 * W'' * T := (div_le_iff₀ hT).1 hm2
  set p : ℤ := -(L : ℤ) with hp
  set I := Finset.Icc p (p + m - 1) with hI
  have hfar : ∀ t ∈ Set.Ioc 0 T, ∀ i ∉ I, r ≤ |t - i / R| := by
    intro t ht i hi
    have h1 : i < p ∨ p + m - 1 < i := by
      by_contra h
      push Not at h
      exact hi (Finset.mem_Icc.2 h)
    rcases h1 with h1 | h1
    · have h2 : (i : ℝ) ≤ -L := by
        have : i ≤ -(L : ℤ) := by omega
        exact_mod_cast this
      have h3 : (i : ℝ) / R ≤ -r := by
        rw [div_le_iff₀ hR0]; linarith
      exact le_trans (by linarith [ht.1]) (le_abs_self _)
    · have h2 : R * T + L ≤ i := by
        have h3 : (⌈R * T⌉₊ : ℤ) + L ≤ i := by omega
        have h4 : ((⌈R * T⌉₊ : ℝ)) + L ≤ i := by exact_mod_cast h3
        linarith [Nat.le_ceil (R * T)]
      have h3 : T + r ≤ (i : ℝ) / R := by
        rw [le_div_iff₀ hR0]; linarith
      exact le_trans (by linarith [ht.2]) (neg_le_abs _)
  -- the sum of the cardinal series, jointly measurable in the function and in the time
  set X : ℤ → Ω → ℝ := fun k ω ↦ f ω (k / (2 * W)) with hX
  have hXm : ∀ k, Measurable (X k) := fun k ↦ hf _
  have hfX : ∀ᵐ ω ∂P, ∀ t, f ω t = sincSeries W (fun k ↦ X k ω) t :=
    hband.mono fun ω hω t ↦ ((hω t).limUnder_eq).symm
  set Y : Ω → ℝ → ℝ := fun ω t ↦ ∑ i ∈ I, f ω (i / R) * ψ i t with hY
  have hYc : ∀ ω, Continuous (Y ω) := fun ω ↦
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul (hψc i)
  have hYm : Measurable fun q : Ω × ℝ ↦ Y q.1 q.2 :=
    Finset.measurable_fun_sum I fun i _ ↦ ((hf _).comp measurable_fst).mul
      ((hψc i).measurable.comp measurable_snd)
  set V : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ t in Set.Ioc 0 T,
    ENNReal.ofReal ((sincSeries W (fun k ↦ X k ω) t - Y ω t) ^ 2) with hV
  have hVm' : Measurable fun q : Ω × ℝ ↦
      ENNReal.ofReal ((sincSeries W (fun k ↦ X k q.1) q.2 - Y q.1 q.2) ^ 2) :=
    (((measurable_sincSeries_prod hXm).sub hYm).pow_const 2).ennreal_ofReal
  have hVm : Measurable V := hVm'.lintegral_prod_right'
  have hVle : ∫⁻ ω, V ω ∂P ≤ ENNReal.ofReal (T * (ε ^ 2 / 16) * (δ / 2)) := by
    rw [hV, lintegral_lintegral_swap (f := fun ω t ↦
      ENNReal.ofReal ((sincSeries W (fun k ↦ X k ω) t - Y ω t) ^ 2)) hVm'.aemeasurable]
    calc ∫⁻ t in Set.Ioc 0 T, ∫⁻ ω,
          ENNReal.ofReal ((sincSeries W (fun k ↦ X k ω) t - Y ω t) ^ 2) ∂P
        ≤ ∫⁻ _ in Set.Ioc 0 T, ENNReal.ofReal (ε ^ 2 / 16 * (δ / 2)) := by
          refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
          obtain ⟨hs, -, htail⟩ := hker t
          have hs' : Summable fun i ↦ |if i ∈ I then 0 else ψ i t| :=
            Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun i ↦ by
              by_cases hi : i ∈ I <;> simp [hi]) hs
          have h1 := lintegral_sub_interpolation_sq_le hW hf hband hpow (t := t) hR0
            (ψ := fun i ↦ ψ i t) (fun k ↦ hint k t) (fun i ↦ hψle i t) I hs'
            (htail I r hr0 (hfar t ht))
          refine le_trans (le_of_eq (lintegral_congr_ae (hfX.mono fun ω hω ↦ ?_)))
            (h1.trans (ENNReal.ofReal_le_ofReal hr))
          simp only [hY, hω t]
      _ = _ := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
  -- the good functions
  set G : Set Ω := {ω | (∀ t, f ω t = sincSeries W (fun k ↦ X k ω) t) ∧
    V ω < ENNReal.ofReal (T * (ε ^ 2 / 16)) ∧
      ∑ i : Fin m, f ω ((p + (i : ℕ) : ℤ) / R) ^ 2 < m * A} with hG
  have hGc : P Gᶜ ≤ ENNReal.ofReal δ := by
    set B₁ : Set Ω := {ω | ENNReal.ofReal (T * (ε ^ 2 / 16)) ≤ V ω} with hB₁
    set B₂ : Set Ω := {ω | m * A ≤ ∑ i : Fin m, f ω ((p + (i : ℕ) : ℤ) / R) ^ 2} with hB₂
    have h1 : P B₁ ≤ ENNReal.ofReal (δ / 2) := by
      have h2 := (mul_meas_ge_le_lintegral (μ := P) hVm
        (ENNReal.ofReal (T * (ε ^ 2 / 16)))).trans hVle
      have h3 : ENNReal.ofReal (T * (ε ^ 2 / 16)) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ T * (ε ^ 2 / 16))] at h2
      exact (ENNReal.mul_le_mul_iff_right h3 ENNReal.ofReal_ne_top).1 h2
    have h2 : P B₂ ≤ ENNReal.ofReal (δ / 2) := by
      have h3 : ∀ t, Integrable (fun ω ↦ f ω t ^ 2) P ∧ ∫ ω, f ω t ^ 2 ∂P ≤ Q := fun t ↦ by
        have hm := ((hf t).pow_const 2).aestronglyMeasurable (μ := P)
        have h0 : 0 ≤ᵐ[P] fun ω ↦ f ω t ^ 2 := Eventually.of_forall fun ω ↦ sq_nonneg _
        refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal h0).2 ((hpow t).trans_lt ENNReal.ofReal_lt_top)⟩,
          ?_⟩
        rw [integral_eq_lintegral_of_nonneg_ae h0 hm]
        exact ENNReal.toReal_le_of_le_ofReal hQ0 (hpow t)
      have hi : Integrable (fun ω ↦ ∑ i : Fin m, f ω ((p + (i : ℕ) : ℤ) / R) ^ 2) P :=
        integrable_finsetSum _ fun i _ ↦ (h3 _).1
      have h4 : ∫ ω, ∑ i : Fin m, f ω ((p + (i : ℕ) : ℤ) / R) ^ 2 ∂P ≤ m * Q := by
        rw [integral_finsetSum _ fun i _ ↦ (h3 _).1]
        exact (Finset.sum_le_sum fun i _ ↦ (h3 _).2).trans (by simp)
      have h5 := (mul_meas_ge_le_integral_of_nonneg (μ := P) (Eventually.of_forall fun ω ↦
        Finset.sum_nonneg fun i _ ↦ sq_nonneg (f ω ((p + ((i : Fin m) : ℕ) : ℤ) / R))) hi
        (m * A)).trans h4
      have h6 : P.real B₂ ≤ δ / 2 := by
        have h7 : m * A * P.real B₂ ≤ m * A * (δ / 2) := by
          refine h5.trans ?_
          have h8 : m * A * (δ / 2) = m * (Q + 1) := by rw [hA]; field_simp
          rw [h8]; gcongr; linarith
        exact le_of_mul_le_mul_left h7 (by positivity)
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal h6
    have hsub : Gᶜ ⊆ {ω | ¬ ∀ t, f ω t = sincSeries W (fun k ↦ X k ω) t} ∪ (B₁ ∪ B₂) := by
      intro ω hω
      by_contra h
      simp only [Set.mem_union, not_or, hB₁, hB₂, Set.mem_ofPred_eq, not_le, not_not] at h
      exact hω ⟨h.1, h.2.1, h.2.2⟩
    calc P Gᶜ ≤ _ := (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ 0 + (ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2)) :=
          add_le_add (ae_iff.1 hfX).le ((measure_union_le _ _).trans (add_le_add h1 h2))
      _ = _ := by rw [zero_add, ← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  -- the rounded samples
  set q : Ω → Fin m → ℤ := fun ω i ↦ ⌊f ω ((p + (i : ℕ) : ℤ) / R) / τ⌋ with hq
  set b := √(2 * A / τ ^ 2 + 2) with hb
  have hb0 : 0 < b := Real.sqrt_pos.2 (by positivity)
  have hb2 : b ^ 2 = 2 * A / τ ^ 2 + 2 := Real.sq_sqrt (by positivity)
  set Z := (Fintype.piFinset fun _ : Fin m ↦
    Finset.Icc (-(⌈m * b ^ 2⌉₊ : ℤ)) ⌈m * b ^ 2⌉₊).filter
      fun z ↦ ∑ i, (z i : ℝ) ^ 2 ≤ m * b ^ 2 with hZ
  have hqZ : ∀ ω ∈ G, q ω ∈ Z := fun ω hω ↦ floor_mem_filter hb2 hω.2.2.le
  obtain ⟨s, hsZ, hs⟩ := exists_finset_representatives G Z q hqZ
  refine ⟨s, ?_, ?_⟩
  · -- two good functions with the same rounded samples are near one another
    refine le_trans (measure_mono fun β hβ ↦ ?_) hGc
    intro hβG
    obtain ⟨α, hαs, hαG, hαβ⟩ := hs β hβG
    refine absurd (hβ α hαs) (not_lt.2 ?_)
    obtain ⟨hα1, hα2, -⟩ := hαG
    obtain ⟨hβ1, hβ2, -⟩ := hβG
    have hfα : Measurable (f α) := by
      rw [funext hα1]; exact measurable_sincSeries _
    have hfβ : Measurable (f β) := by
      rw [funext hβ1]; exact measurable_sincSeries _
    set ν := volume.restrict (Set.Ioc 0 T) with hν
    have d1 : Measurable fun t ↦ f α t - Y α t := hfα.sub (hYc α).measurable
    have d2 : Measurable fun t ↦ f β t - Y β t := hfβ.sub (hYc β).measurable
    have d3 : Measurable fun t ↦ Y α t - Y β t := ((hYc α).sub (hYc β)).measurable
    have hTε : (√T * (ε / 4)) ^ 2 = T * (ε ^ 2 / 16) := by
      rw [mul_pow, Real.sq_sqrt hT.le]; ring
    have e1 : eLpNorm (fun t ↦ f α t - Y α t) 2 ν ≤ ENNReal.ofReal (√T * (ε / 4)) := by
      rw [← lintegral_sq_le_iff_eLpNorm_le (by positivity) d1, hTε]
      simp only [hα1]
      exact hα2.le
    have e2 : eLpNorm (fun t ↦ f β t - Y β t) 2 ν ≤ ENNReal.ofReal (√T * (ε / 4)) := by
      rw [← lintegral_sq_le_iff_eLpNorm_le (by positivity) d2, hTε]
      simp only [hβ1]
      exact hβ2.le
    have e3 : eLpNorm (fun t ↦ Y α t - Y β t) 2 ν ≤ ENNReal.ofReal (√T * (ε / 2)) := by
      rw [← lintegral_sq_le_iff_eLpNorm_le (by positivity) d3]
      have h1 := lintegral_sq_sum_kernel_le (fun i ↦ (hψc i).measurable) hC₁ I
        (fun t ↦ ((hker t).1.sum_le_tsum I fun _ _ ↦ abs_nonneg _).trans (hker t).2.1) hψI
        fun i ↦ f α (i / R) - f β (i / R)
      have h2 : ∀ t, Y α t - Y β t = ∑ i ∈ I, (f α (i / R) - f β (i / R)) * ψ i t := fun t ↦ by
        simp only [hY]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      simp only [h2]
      refine (setLIntegral_le_lintegral _ _).trans (h1.trans (ENNReal.ofReal_le_ofReal ?_))
      have h3 : ∑ i ∈ I, (f α (i / R) - f β (i / R)) ^ 2 ≤ m * τ ^ 2 := by
        rw [hI, sum_Icc_window p m fun i ↦ (f α (i / R) - f β (i / R)) ^ 2]
        calc _ ≤ ∑ _i : Fin m, τ ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have h4 := congrFun hαβ i
              simp only [hq] at h4
              have h5 := Int.abs_sub_lt_one_of_floor_eq_floor h4
              rw [← sub_div, abs_div, abs_of_pos hτ0, div_lt_one hτ0] at h5
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) h5.le 2
          _ = _ := by simp
      calc C₁ * C₂ * ∑ i ∈ I, (f α (i / R) - f β (i / R)) ^ 2
          ≤ (C₁ * C₂ + 1) * (((R + 1) * T) * τ ^ 2) := by
            refine mul_le_mul (by linarith) (h3.trans (by gcongr))
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
        _ = T * (τ ^ 2 * Γ) / 4 := by rw [hΓ]; ring
        _ = (√T * (ε / 2)) ^ 2 := by rw [hτ2, mul_pow, Real.sq_sqrt hT.le]; ring
    exact rmsDistance_le_of_near hT hε0 hfα hfβ e1 e2 e3
  · -- the number of functions
    have h1 : (s.card : ℝ) ≤ (exp 2 * (1 + b)) ^ m :=
      (Nat.cast_le.2 hsZ).trans (card_filter_sum_sq_le m _ hb0)
    have h3 : exp 2 * (1 + b) ≤ exp (log (1 / ε) + C) :=
      exp_two_mul_le hΓ0 hε0 hε1 hτ0 hτ2
    calc (s.card : ℝ) ≤ exp (log (1 / ε) + C) ^ m :=
          h1.trans (pow_le_pow_left₀ (by positivity) h3 m)
      _ = exp (m * (log (1 / ε) + C)) := (exp_natCast_mul _ _).symm
      _ ≤ _ := by
          refine exp_le_exp.2 ?_
          have h4 : 0 ≤ log (1 / ε) + C :=
            add_nonneg (log_nonneg ((one_le_div hε0).2 hε1.le)) hC0
          calc m * (log (1 / ε) + C) ≤ 2 * W'' * T * (log (1 / ε) + C) := by gcongr
            _ = _ := by ring

/-- **The dimension rate of a band limited ensemble of bounded power** is at most `2W`, when it
exists. White noise of the band `W` is such an ensemble, of dimension rate `2W`
(`hasDimensionRate_whiteNoise`). -/
theorem dimensionRate_le_of_bandLimited (hW : 0 < W) (hf : ∀ t, Measurable fun ω ↦ f ω t)
    (hband : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M,
      f ω (n / (2 * W)) * sinc (π * (2 * W * t - n))) atTop (𝓝 (f ω t))) {S : ℝ}
    (hpow : ∀ t, ∫⁻ ω, ENNReal.ofReal (f ω t ^ 2) ∂P ≤ ENNReal.ofReal S) {dim : ℝ}
    (hdim : HasDimensionRate P (fun T α β ↦ rmsDistance T (f α) (f β)) dim) : dim ≤ 2 * W := by
  refine hdim.le_of_eventually_covering (by positivity) fun δ hδ η hη ↦ ?_
  obtain ⟨C, hC, h⟩ := exists_eventually_covering_of_bandLimited hW hf hband hpow
    (W' := W + η / 4) (by linarith) (W'' := W + η / 2) (by linarith) hδ
  refine ⟨2 * (W + η / 2) * C, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with ε hε
  filter_upwards [h ε hε] with T ⟨s, hs, hcard⟩
  refine ⟨s, hs, hcard.trans (le_of_eq ?_)⟩
  congr 1
  ring

end InformationTheory
