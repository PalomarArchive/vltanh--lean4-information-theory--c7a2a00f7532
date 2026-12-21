module

public import InformationTheory.Ensembles.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Dynamics.BirkhoffSum.Maximal
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Probability.StrongLaw

/-! # The ergodic theorem

The pointwise ergodic theorem of Birkhoff (1931), in its continuous-time form for measurable
flows (Khinchin 1933): for an ergodic measure-preserving flow `S` and an integrable function `φ`,
the time average `T⁻¹ ∫₀ᵀ φ (S t x) dt` tends to the space average `∫ φ dμ` for almost every
`x`. The discrete-time form, for one ergodic measure-preserving map, is the same with
`n⁻¹ ∑_{k < n} φ (f^[k] x)`.

For an ergodic ensemble of continuous functions of time, the average of a statistic over the
ensemble equals, with probability `1`, its average over the time shifts of one function.

The proof goes through the maximal ergodic inequality. For `c > ∫ φ dμ`, the set of the points along
whose orbits the averages exceed infinitely often some number larger than `c` is invariant, so it is
null or of full measure; by the maximal inequality it is not of full measure. The same for `-φ`
gives the limit. For a flow the averages over `[0, n]` are those of `x ↦ ∫₀¹ φ (S t x) dt` under the
map `S 1`; the exceptional sets are invariant under every `S s`, since the integral over a window of
fixed length at time `n`, divided by `n`, tends to `0` (Borel-Cantelli).

## Main statements

* `InformationTheory.tendsto_flowAverage_of_isErgodicUnder`: the ergodic theorem for flows.
* `InformationTheory.tendsto_birkhoffAverage_of_ergodic`: the ergodic theorem for one map.
* `InformationTheory.tendsto_timeAverage_of_isErgodicUnder_continuousTimeShift`: ensemble average
  equals time average for ergodic ensembles of continuous functions.
* `InformationTheory.measurable_uncurry_continuousTimeShift`: the shifts of continuous functions
  form a jointly measurable flow.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace InformationTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

section Maximal

variable {T : X → X} {φ : X → ℝ}

/-- For an integrable `K` and a measure-preserving `T`, `K (Tⁿ x) / n → 0` almost everywhere
(Borel-Cantelli). -/
private theorem ae_tendsto_iterate_div (hT : MeasurePreserving T μ μ) (hφ : Integrable φ μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ φ (T^[n] x) / n) atTop (𝓝 0) := by
  have key : ∀ k : ℕ, ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, ¬ ((n : ℝ) < (k + 1) * |φ (T^[n] x)|) := by
    intro k
    have hint : Integrable (fun x ↦ (k + 1 : ℝ) * |φ x|) μ := hφ.abs.const_mul _
    refine ae_eventually_notMem (s := fun n : ℕ ↦ {x | (n : ℝ) < (k + 1) * |φ (T^[n] x)|}) ?_
    have h : ∀ n : ℕ, μ {x | (n : ℝ) < (k + 1) * |φ (T^[n] x)|} =
        μ {x | (k + 1 : ℝ) * |φ x| ∈ Set.Ioi (n : ℝ)} := fun n ↦
      (hT.iterate n).measure_preimage
        (hint.aestronglyMeasurable.aemeasurable.nullMeasurableSet_preimage measurableSet_Ioi)
    simp_rw [h]
    let _ : MeasureSpace X := ⟨μ⟩
    have : IsProbabilityMeasure (volume : Measure X) := ‹IsProbabilityMeasure μ›
    exact (ProbabilityTheory.tsum_prob_mem_Ioi_lt_top (Ω := X) hint
      fun x ↦ by positivity).ne
  filter_upwards [ae_all_iff.2 key] with x hx
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hx k)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le N).trans_lt hn
  have h := not_lt.1 (hN n hn.le)
  rw [Real.dist_eq, sub_zero, abs_div, Nat.abs_cast, div_lt_iff₀ hn0]
  have hk0 : (0 : ℝ) < k + 1 := by positivity
  rw [div_lt_iff₀ hk0] at hk
  nlinarith

/-- A consequence of the maximal ergodic inequality: if along almost every orbit some average of
`φ` exceeds `c`, then `c ≤ ∫ φ`. -/
private theorem le_integral_of_ae_exists_lt (hT : MeasurePreserving T μ μ) (hφ : Integrable φ μ)
    {c : ℝ} (h : ∀ᵐ x ∂μ, ∃ n : ℕ, c * n < birkhoffSum T φ n x) : c ≤ ∫ x, φ x ∂μ := by
  have hg : Integrable (φ - fun _ ↦ c) μ := hφ.sub (integrable_const c)
  have h1 := setIntegral_birkhoffSumSup_nonneg μ hT hg
  have h2 : {x | 0 < birkhoffSumSup T (φ - fun _ ↦ c) x} =ᵐ[μ] Set.univ := by
    refine eventuallyEqSet_univ.2 ?_
    filter_upwards [h] with x ⟨n, hn⟩
    refine lt_iSup_iff.2 ⟨n, ?_⟩
    rw [EReal.coe_pos, birkhoffSum_sub]
    simp only [Pi.sub_apply, birkhoffSum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp only [birkhoffSum] at hn
    linarith
  rw [setIntegral_congr_set h2, setIntegral_univ] at h1
  simp only [Pi.sub_apply] at h1
  rw [integral_sub hφ (integrable_const c)] at h1
  simpa using h1

/-- The points along whose orbits the averages of `φ` exceed, infinitely often, some number larger
than `c`. -/
private def exceedSet (T : X → X) (φ : X → ℝ) (c : ℝ) : Set X :=
  {x | ∃ k : ℕ, ∃ᶠ n : ℕ in atTop, (c + 1 / (k + 1)) * n < birkhoffSum T φ n x}

omit [IsProbabilityMeasure μ] in
private theorem nullMeasurableSet_exceedSet (hT : MeasurePreserving T μ μ) (hφ : Integrable φ μ)
    (c : ℝ) : NullMeasurableSet (exceedSet T φ c) μ := by
  have hm : ∀ n, AEMeasurable (birkhoffSum T φ n) μ := fun n ↦ by
    have : birkhoffSum T φ n = fun x ↦ ∑ k ∈ Finset.range n, φ (T^[k] x) := rfl
    rw [this]
    exact Finset.aemeasurable_fun_sum _ fun k _ ↦
      ((hT.iterate k).integrable_comp_of_integrable hφ).aestronglyMeasurable.aemeasurable
  have h : exceedSet T φ c = ⋃ k : ℕ, ⋂ N : ℕ, ⋃ n : ℕ, ⋃ _ : N ≤ n,
      {x | (c + 1 / (k + 1)) * n < birkhoffSum T φ n x} := by
    ext x
    simp [exceedSet, frequently_atTop]
  rw [h]
  exact .iUnion fun k ↦ .iInter fun N ↦ .iUnion fun n ↦ .iUnion fun _ ↦
    nullMeasurableSet_lt aemeasurable_const (hm n)

private theorem frequently_exceed {c : ℝ} {a b : ℕ → ℝ}
    (h : Tendsto (fun n : ℕ ↦ (a n - b n) / n) atTop (𝓝 0))
    (ha : ∃ k : ℕ, ∃ᶠ n : ℕ in atTop, (c + 1 / (k + 1)) * n < a n) :
    ∃ k : ℕ, ∃ᶠ n : ℕ in atTop, (c + 1 / (k + 1)) * n < b n := by
  obtain ⟨k, hk⟩ := ha
  refine ⟨2 * k + 1, ?_⟩
  have hpos : (0 : ℝ) < 1 / (2 * (k + 1)) := by positivity
  refine (hk.and_eventually ((h.eventually (gt_mem_nhds hpos)).and
    (eventually_gt_atTop 0))).mono fun n ⟨h1, h2, h3⟩ ↦ ?_
  have h3' : (0 : ℝ) < n := by exact_mod_cast h3
  rw [div_lt_iff₀ h3'] at h2
  have e : (1 : ℝ) / (k + 1) = 1 / (2 * (k + 1)) + 1 / (2 * (k + 1)) := by field_simp; norm_num
  have e' : (1 : ℝ) / ((2 * k + 1 : ℕ) + 1) = 1 / (2 * (k + 1)) := by push_cast; congr 1; ring
  rw [e]  at h1
  rw [e']
  linarith

omit [MeasurableSpace X] in
private theorem mem_exceedSet_iff {c : ℝ} {x y : X}
    (h : Tendsto (fun n : ℕ ↦ (birkhoffSum T φ n y - birkhoffSum T φ n x) / n) atTop (𝓝 0)) :
    y ∈ exceedSet T φ c ↔ x ∈ exceedSet T φ c := by
  refine ⟨frequently_exceed h, frequently_exceed ?_⟩
  convert! h.neg using 1
  · ext n; ring
  · simp

/-- If each set `exceedSet T ψ c`, for `ψ = φ` and `ψ = -φ`, is null or of full measure, then the
averages of `φ` tend to `∫ φ` almost everywhere. -/
private theorem ae_tendsto_birkhoffSum (hT : MeasurePreserving T μ μ) (hφ : Integrable φ μ)
    (h01 : ∀ (ψ : X → ℝ) (c : ℝ), (ψ = φ ∨ ψ = -φ) →
      (∀ᵐ x ∂μ, x ∉ exceedSet T ψ c) ∨ ∀ᵐ x ∂μ, x ∈ exceedSet T ψ c) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ birkhoffSum T φ n x / n) atTop (𝓝 (∫ x, φ x ∂μ)) := by
  have upper : ∀ ψ : X → ℝ, (ψ = φ ∨ ψ = -φ) → Integrable ψ μ →
      ∀ᵐ x ∂μ, ∀ k : ℕ, x ∉ exceedSet T ψ (∫ x, ψ x ∂μ + 1 / (k + 1)) := by
    intro ψ hψ hψi
    rw [ae_all_iff]
    intro k
    refine (h01 ψ _ hψ).resolve_right fun h ↦ ?_
    have h1 := le_integral_of_ae_exists_lt (c := ∫ x, ψ x ∂μ + 1 / (k + 1)) hT hψi <| by
      filter_upwards [h] with x ⟨j, hj⟩
      obtain ⟨n, hn⟩ := hj.exists
      refine ⟨n, lt_of_le_of_lt ?_ hn⟩
      have : (0 : ℝ) ≤ 1 / (j + 1) := by positivity
      exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    have : (0 : ℝ) < 1 / (k + 1) := by positivity
    linarith
  have evt : ∀ (ψ : X → ℝ) (x : X), (∀ k : ℕ, x ∉ exceedSet T ψ (∫ x, ψ x ∂μ + 1 / (k + 1))) →
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop, birkhoffSum T ψ n x < (∫ x, ψ x ∂μ + ε) * n := by
    intro ψ x hx ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos (half_pos hε))
    have h := hx k
    simp only [exceedSet, Set.mem_ofPred_eq, not_exists, not_frequently, not_lt] at h
    filter_upwards [h k, eventually_gt_atTop 0] with n hn hn0
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    exact hn.trans_lt (mul_lt_mul_of_pos_right (by linarith) hn0')
  filter_upwards [upper φ (Or.inl rfl) hφ, upper (-φ) (Or.inr rfl) hφ.neg] with x h1 h2
  rw [Metric.tendsto_atTop']
  intro ε hε
  have e1 := evt φ x h1 ε hε
  have e2 := evt (-φ) x h2 ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((e1.and e2).and (eventually_gt_atTop 0))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨⟨h3, h4⟩, h5⟩ := hN n hn.le
  have h5' : (0 : ℝ) < n := by exact_mod_cast h5
  have h6 : birkhoffSum T (-φ) n x = -birkhoffSum T φ n x := by simp [birkhoffSum]
  have h7 : ∫ x, (-φ) x ∂μ = -∫ x, φ x ∂μ := by simp [integral_neg]
  rw [h6, h7] at h4
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ h5']; linarith
  · rw [sub_lt_comm, lt_div_iff₀ h5']; linarith

end Maximal

omit [IsProbabilityMeasure μ] in
/-- Change of variables for a measure-preserving map and an integrable function. -/
private theorem integral_comp_of_measurePreserving {T : X → X} (hT : MeasurePreserving T μ μ)
    {φ : X → ℝ} (hφ : Integrable φ μ) : ∫ x, φ (T x) ∂μ = ∫ x, φ x ∂μ := by
  have h := integral_map (φ := T) (f := φ) hT.aemeasurable (by rw [hT.map_eq]; exact hφ.1)
  rw [← h, hT.map_eq]

/-- An integrable function is integrable along the orbits of a flow over a bounded time. -/
private theorem integrable_flow {S : ℝ → X → X} (hS : Measurable (Function.uncurry S))
    (hSp : ∀ s, MeasurePreserving (S s) μ μ) {φ : X → ℝ} (hφ : Integrable φ μ) (a b : ℝ) :
    Integrable (Function.uncurry fun x t ↦ φ (S t x)) (μ.prod (volume.restrict (Set.Ioc a b))) := by
  have hq : QuasiMeasurePreserving (fun p : X × ℝ ↦ S p.2 p.1)
      (μ.prod (volume.restrict (Set.Ioc a b))) μ :=
    QuasiMeasurePreserving.prod_of_left (hS.comp measurable_swap).aemeasurable
      (ae_of_all _ fun t ↦ (hSp t).quasiMeasurePreserving)
  have hm : AEStronglyMeasurable (Function.uncurry fun x t ↦ φ (S t x))
      (μ.prod (volume.restrict (Set.Ioc a b))) := hφ.1.comp_quasiMeasurePreserving hq
  rw [integrable_prod_iff' hm]
  refine ⟨ae_of_all _ fun t ↦ (hSp t).integrable_comp_of_integrable hφ, ?_⟩
  have h : ∀ t, ∫ x, ‖φ (S t x)‖ ∂μ = ∫ x, ‖φ x‖ ∂μ := fun t ↦
    integral_comp_of_measurePreserving (hSp t) hφ.norm
  simp only [Function.uncurry, h]
  exact integrable_const _

/-- **The ergodic theorem for flows** (Birkhoff 1931; Khinchin 1933). For a jointly measurable
flow `S` (`S 0 = id`, `S (s + t) = S s ∘ S t`) under which `μ` is ergodic, and an integrable
`φ`, the time average of `φ` along almost every orbit tends to `∫ φ dμ`. -/
theorem tendsto_flowAverage_of_isErgodicUnder {S : ℝ → X → X}
    (hS : Measurable (Function.uncurry S)) (hS₀ : ∀ x, S 0 x = x)
    (hS_add : ∀ s t x, S (s + t) x = S s (S t x)) (hμ : IsErgodicUnder S μ) {φ : X → ℝ}
    (hφ : Integrable φ μ) :
    ∀ᵐ x ∂μ, Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, φ (S t x)) atTop
      (𝓝 (∫ x, φ x ∂μ)) := by
  have hSm : ∀ s, Measurable (S s) := fun s ↦ hS.comp measurable_prodMk_left
  have hSp : ∀ s, MeasurePreserving (S s) μ μ := fun s ↦ ⟨hSm s, hμ.1 s⟩
  have hiter : ∀ (n : ℕ) x, (S 1)^[n] x = S n x := fun n x ↦ by
    induction n with
    | zero => simp [hS₀]
    | succ n ih => rw [Function.iterate_succ_apply', ih, ← hS_add]; push_cast; rw [add_comm]
  -- the averages over unit intervals of time
  set Φ : X → ℝ := fun x ↦ ∫ t in (0 : ℝ)..1, φ (S t x) with hΦ
  have hprod := fun a b : ℝ ↦ integrable_flow hS hSp hφ a b
  have hΦi : Integrable Φ μ := by
    simp only [hΦ, intervalIntegral.integral_of_le zero_le_one]
    exact (hprod 0 1).integral_prod_left
  have hΦint : ∫ x, Φ x ∂μ = ∫ x, φ x ∂μ := by
    simp only [hΦ, intervalIntegral.integral_of_le zero_le_one]
    rw [integral_integral_swap (hprod 0 1)]
    have : ∀ t, ∫ x, φ (S t x) ∂μ = ∫ x, φ x ∂μ := fun t ↦ integral_comp_of_measurePreserving
      (hSp t) hφ
    simp [this]
  -- almost every orbit is locally integrable
  have hloc : ∀ᵐ x ∂μ, ∀ a b : ℝ, IntervalIntegrable (fun t ↦ φ (S t x)) volume a b := by
    have h : ∀ᵐ x ∂μ, ∀ m : ℕ, IntegrableOn (fun t ↦ φ (S t x)) (Set.Ioc (-m : ℝ) m) := by
      rw [ae_all_iff]
      exact fun m ↦ (hprod (-m) m).prod_right_ae
    filter_upwards [h] with x hx a b
    obtain ⟨m, hm⟩ := exists_nat_ge (max |a| |b|)
    have ha := abs_le.1 ((le_max_left _ _).trans hm)
    have hb := abs_le.1 ((le_max_right _ _).trans hm)
    rw [intervalIntegrable_iff]
    exact (hx m).mono_set (Set.Ioc_subset_Ioc (le_min ha.1 hb.1) (max_le ha.2 hb.2))
  have hsum : ∀ x, (∀ a b : ℝ, IntervalIntegrable (fun t ↦ φ (S t x)) volume a b) →
      ∀ n : ℕ, birkhoffSum (S 1) Φ n x = ∫ t in (0 : ℝ)..n, φ (S t x) := fun x hx n ↦ by
    have h := intervalIntegral.sum_integral_adjacent_intervals (n := n) (a := fun k : ℕ ↦ (k : ℝ))
      (fun k _ ↦ hx k (k + 1 : ℕ))
    simp only [Nat.cast_zero] at h
    rw [← h, birkhoffSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [hΦ, hiter]
    simp_rw [← hS_add]
    rw [intervalIntegral.integral_comp_add_right (fun t ↦ φ (S t x)) (k : ℝ)]
    push_cast
    rw [zero_add, add_comm]
  -- the contribution of a bounded window at time `n` is negligible
  have hwin : ∀ m : ℕ, ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦
      (∫ t in Set.Ioc (n - m : ℝ) (n + m), |φ (S t x)|) / n) atTop (𝓝 0) := fun m ↦ by
    have hK : Integrable (fun x ↦ ∫ t in Set.Ioc (-m : ℝ) m, |φ (S t x)|) μ :=
      (hprod (-m) m).norm.integral_prod_left
    filter_upwards [ae_tendsto_iterate_div (hSp 1) hK] with x hx
    refine hx.congr fun n ↦ ?_
    congr 1
    rw [hiter]
    simp_rw [← hS_add]
    have hm : (0 : ℝ) ≤ m := by positivity
    rw [← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_add_right (fun t ↦ |φ (S t x)|) (n : ℝ)]
    congr 1 <;> ring
  have hwin' : ∀ᵐ x ∂μ, ∀ m : ℕ, Tendsto (fun n : ℕ ↦
      (∫ t in Set.Ioc (n - m : ℝ) (n + m), |φ (S t x)|) / n) atTop (𝓝 0) := ae_all_iff.2 hwin
  have hbound : ∀ x, (∀ a b : ℝ, IntervalIntegrable (fun t ↦ φ (S t x)) volume a b) →
      ∀ (n m : ℕ) (a b : ℝ), n - m ≤ a → a ≤ n + m → n - m ≤ b → b ≤ n + m →
      |∫ t in a..b, φ (S t x)| ≤ ∫ t in Set.Ioc (n - m : ℝ) (n + m), |φ (S t x)| := by
    intro x hx n m a b h1 h2 h3 h4
    have hm : (n - m : ℝ) ≤ n + m := h1.trans h2
    refine (intervalIntegral.norm_integral_le_integral_norm_uIoc
      (f := fun t ↦ φ (S t x)) (μ := volume)).trans ?_
    refine setIntegral_mono_set ?_ (ae_of_all _ fun _ ↦ abs_nonneg _)
      (ae_of_all _ fun _ ht ↦ Set.Ioc_subset_Ioc (le_min h1 h3) (max_le h2 h4) ht)
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hm).1 (hx _ _)).norm
  -- the averages at integer times are almost invariant under every shift
  have hinv : ∀ s, ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦
      (birkhoffSum (S 1) Φ n (S s x) - birkhoffSum (S 1) Φ n x) / n) atTop (𝓝 0) := fun s ↦ by
    obtain ⟨m, hm⟩ := exists_nat_ge |s|
    have hs := abs_le.1 hm
    filter_upwards [hloc, (hSp s).quasiMeasurePreserving.ae hloc, hwin m] with x hx hsx hw
    have h0 : Tendsto (fun n : ℕ ↦ |∫ t in (0 : ℝ)..s, φ (S t x)| / n) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using hw.add h0)
    rw [hsum _ hsx, hsum _ hx]
    simp_rw [← hS_add]
    rw [intervalIntegral.integral_comp_add_right (fun t ↦ φ (S t x)) s, zero_add,
      intervalIntegral.integral_interval_sub_interval_comm (hx _ _) (hx _ _) (hx _ _),
      Real.norm_eq_abs, abs_div, Nat.abs_cast, ← add_div]
    gcongr
    have hm0 : (0 : ℝ) ≤ m := (abs_nonneg s).trans hm
    refine (abs_sub _ _).trans ?_
    rw [add_comm, intervalIntegral.integral_symm 0 s, abs_neg]
    exact add_le_add (hbound x hx n m _ _ (by linarith) (by linarith) (by linarith) (by linarith))
      le_rfl
  have hmain := ae_tendsto_birkhoffSum (hSp 1) hΦi fun ψ c hψ ↦ by
    have hψ' : ∀ s, ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦
        (birkhoffSum (S 1) ψ n (S s x) - birkhoffSum (S 1) ψ n x) / n) atTop (𝓝 0) := fun s ↦ by
      rcases hψ with rfl | rfl
      · exact hinv s
      · filter_upwards [hinv s] with x hx
        convert! hx.neg using 1
        · ext n
          simp only [birkhoffSum, Pi.neg_apply, Finset.sum_neg_distrib]
          ring
        · simp
    have hψi : Integrable ψ μ := by rcases hψ with rfl | rfl <;> [exact hΦi; exact hΦi.neg]
    have hnull := nullMeasurableSet_exceedSet (hSp 1) hψi c
    have hinvE : ∀ s, S s ⁻¹' exceedSet (S 1) ψ c =ᵐ[μ] exceedSet (S 1) ψ c := fun s ↦
      (hψ' s).mono fun x hx ↦ mem_exceedSet_iff hx
    have hE := hnull.toMeasurable_ae_eq
    rcases hμ.2 _ (measurableSet_toMeasurable μ _) fun s ↦
      (((hSp s).quasiMeasurePreserving.preimage_ae_eq hE).trans (hinvE s)).trans hE.symm with h | h
    · rw [measure_toMeasurable] at h
      exact Or.inl (measure_eq_zero_iff_ae_notMem.1 h)
    · rw [measure_toMeasurable] at h
      exact Or.inr ((mem_ae_iff_prob_eq_one₀ hnull).2 h)
  rw [hΦint] at hmain
  filter_upwards [hmain, hloc, hwin 1] with x hx hxl hw
  -- from integer times to real times
  have h1 : Tendsto (fun T : ℝ ↦ (⌊T⌋₊ : ℝ) / T) atTop (𝓝 1) := tendsto_nat_floor_div_atTop
  have h2 : Tendsto (fun T : ℝ ↦ birkhoffSum (S 1) Φ ⌊T⌋₊ x / ⌊T⌋₊ * (⌊T⌋₊ / T)) atTop
      (𝓝 (∫ x, φ x ∂μ)) := by
    simpa using (hx.comp tendsto_nat_floor_atTop).mul h1
  have h3 : Tendsto (fun T : ℝ ↦ (∫ t in Set.Ioc (⌊T⌋₊ - (1 : ℕ) : ℝ) (⌊T⌋₊ + (1 : ℕ)),
      |φ (S t x)|) / ⌊T⌋₊ * (⌊T⌋₊ / T)) atTop (𝓝 0) := by
    simpa using (hw.comp tendsto_nat_floor_atTop).mul h1
  have h4 : Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (⌊T⌋₊ : ℝ)..T, φ (S t x)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hT0 : 0 < T := by linarith
    have hfl : (⌊T⌋₊ : ℝ) ≠ 0 := by
      have := (Nat.floor_pos.2 hT).ne'
      exact_mod_cast this
    have hf1 := Nat.floor_le hT0.le
    have hf2 := Nat.lt_floor_add_one T
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hT0), Real.norm_eq_abs,
      div_mul_div_cancel₀ hfl, inv_mul_eq_div]
    gcongr
    refine hbound x hxl _ 1 _ _ ?_ ?_ ?_ ?_ <;> push_cast <;> linarith
  have h5 := h2.add h4
  rw [add_zero] at h5
  refine h5.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hfl : (⌊T⌋₊ : ℝ) ≠ 0 := by
    have := (Nat.floor_pos.2 hT).ne'
    exact_mod_cast this
  rw [div_mul_div_cancel₀ hfl, hsum x hxl, div_eq_inv_mul, ← mul_add,
    intervalIntegral.integral_add_adjacent_intervals (hxl _ _) (hxl _ _)]

/-- **The ergodic theorem for one map** (Birkhoff 1931). For an ergodic measure-preserving map
`f` and an integrable `φ`, `n⁻¹ ∑_{k < n} φ (f^[k] x)` tends to `∫ φ dμ` for almost every `x`. -/
theorem tendsto_birkhoffAverage_of_ergodic {f : X → X} (hf : Ergodic f μ) {φ : X → ℝ}
    (hφ : Integrable φ μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, φ (f^[k] x)) atTop
      (𝓝 (∫ x, φ x ∂μ)) := by
  have hinv : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦
      (birkhoffSum f φ n (f x) - birkhoffSum f φ n x) / n) atTop (𝓝 0) := by
    filter_upwards [ae_tendsto_iterate_div hf.toMeasurePreserving hφ] with x hx
    have h0 : Tendsto (fun n : ℕ ↦ φ x / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
    simp_rw [birkhoffSum_apply_sub_birkhoffSum, sub_div]
    simpa using hx.sub h0
  refine (ae_tendsto_birkhoffSum hf.toMeasurePreserving hφ fun ψ c hψ ↦ ?_).mono fun x hx ↦ ?_
  · have hψ' : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦
        (birkhoffSum f ψ n (f x) - birkhoffSum f ψ n x) / n) atTop (𝓝 0) := by
      rcases hψ with rfl | rfl
      · exact hinv
      · filter_upwards [hinv] with x hx
        convert! hx.neg using 1
        · ext n
          simp only [birkhoffSum, Pi.neg_apply, Finset.sum_neg_distrib]
          ring
        · simp
    have hψi : Integrable ψ μ := by rcases hψ with rfl | rfl <;> [exact hφ; exact hφ.neg]
    rcases hf.toPreErgodic.ae_empty_or_univ
      (nullMeasurableSet_exceedSet hf.toMeasurePreserving hψi c)
      (hψ'.mono fun x hx ↦ mem_exceedSet_iff hx) with h | h
    · exact Or.inl (measure_eq_zero_iff_ae_notMem.1 (ae_eq_empty.1 h))
    · exact Or.inr (eventuallyEqSet_univ.1 h)
  · simpa [birkhoffSum, div_eq_inv_mul] using hx

/-- The shifts of continuous functions of time form a jointly measurable flow. -/
theorem measurable_uncurry_continuousTimeShift :
    Measurable (Function.uncurry continuousTimeShift) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  have hc : Continuous fun p : ℝ × C(ℝ, ℝ) ↦ p.2 (t + p.1) := by fun_prop
  exact hc.measurable

theorem continuousTimeShift_zero (f : C(ℝ, ℝ)) : continuousTimeShift 0 f = f := by
  ext t
  simp [continuousTimeShift]

theorem continuousTimeShift_add (s t : ℝ) (f : C(ℝ, ℝ)) :
    continuousTimeShift (s + t) f = continuousTimeShift s (continuousTimeShift t f) := by
  ext u
  simp [continuousTimeShift, add_assoc]

/-- For an ergodic ensemble of continuous functions of time and an integrable statistic `φ`, the
average of `φ` over the time shifts of almost every function of the ensemble equals its average
over the ensemble. -/
theorem tendsto_timeAverage_of_isErgodicUnder_continuousTimeShift {μ : Measure C(ℝ, ℝ)}
    [IsProbabilityMeasure μ] (hμ : IsErgodicUnder continuousTimeShift μ) {φ : C(ℝ, ℝ) → ℝ}
    (hφ : Integrable φ μ) :
    ∀ᵐ f ∂μ, Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, φ (continuousTimeShift t f)) atTop
      (𝓝 (∫ f, φ f ∂μ)) :=
  tendsto_flowAverage_of_isErgodicUnder measurable_uncurry_continuousTimeShift
    continuousTimeShift_zero continuousTimeShift_add hμ hφ

end InformationTheory
