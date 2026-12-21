module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

/-! # The dimension rate of an ensemble

An ensemble is a family of functions `f_α` indexed by a probability space `(Ω, P)`. Let `d T α β`
measure the discrepancy of `f_α` and `f_β` over the time `T`, in `[0, ∞]`: for instance the root
mean square discrepancy (`rmsDistance`). `N(ε, δ, T)` is the least number of elements of the
ensemble such that all its elements apart from a set of measure `δ` are within the distance `ε` of
one of them (`coveringNumber`). The dimension rate is the triple limit
`λ = lim_{δ → 0} lim_{ε → 0} lim_{T → ∞} log N(ε, δ, T) / (T log (1/ε))`, the number of dimensions
per unit of time needed to specify a member of the ensemble: a measure-type version of the
dimension of a set in topology.

The set of measure `δ` is a set of indices. On the space `ℝ → ℝ` with the product `σ`-algebra the
functions within a given root mean square distance of a function do not form a measurable set, and a
measurable set that contains all the others is the whole space. The root mean square discrepancy
is given by a lower Lebesgue integral, so that it is `∞` when the integral diverges.

## Main definitions

* `InformationTheory.coveringNumber`
* `InformationTheory.HasDimensionRate`
* `InformationTheory.rmsDistance`
-/

@[expose] public section

open MeasureTheory Real Filter Topology

open scoped ENNReal

namespace InformationTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The least number of elements of an ensemble, indexed by `(Ω, P)`, such that all its elements
apart from a set of `P`-measure at most `δ` are within the distance `ε` of one of them, `⊤` when no
finite set of elements has this property. The distance of the elements `α` and `β` is `d α β`. -/
noncomputable def coveringNumber (P : Measure Ω) (d : Ω → Ω → ℝ≥0∞) (ε δ : ℝ) : ℕ∞ :=
  ⨅ (s : Finset Ω) (_ : P {β | ∀ α ∈ s, ENNReal.ofReal ε < d α β} ≤ ENNReal.ofReal δ),
    (s.card : ℕ∞)

/-- The ensemble indexed by `(Ω, P)` has the dimension rate `dim` for the distances `d T` over the
times `T`: `dim = lim_{δ → 0} lim_{ε → 0} lim_{T → ∞} log N(ε, δ, T) / (T log (1/ε))`, each limit
existing (the inner ones for all small enough `δ > 0` and `ε > 0`), with `N(ε, δ, T)` finite for
large `T`. -/
def HasDimensionRate (P : Measure Ω) (d : ℝ → Ω → Ω → ℝ≥0∞) (dim : ℝ) : Prop :=
  ∃ (g : ℝ → ℝ → ℝ) (h : ℝ → ℝ),
    (∀ᶠ δ in 𝓝[>] 0, ∀ᶠ ε in 𝓝[>] 0,
      (∀ᶠ T in atTop, coveringNumber P (d T) ε δ ≠ ⊤) ∧
      Tendsto (fun T : ℝ ↦ log ((coveringNumber P (d T) ε δ).toNat) / (T * log (1 / ε))) atTop
        (𝓝 (g δ ε))) ∧
    (∀ᶠ δ in 𝓝[>] 0, Tendsto (g δ) (𝓝[>] 0) (𝓝 (h δ))) ∧
    Tendsto h (𝓝[>] 0) (𝓝 dim)

/-- The root mean square discrepancy `√((1/T) ∫₀^T (f(t) - g(t))² dt)` of two functions over the
time `T`, in `[0, ∞]`. -/
noncomputable def rmsDistance (T : ℝ) (f g : ℝ → ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (1 / T) * ∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal ((f t - g t) ^ 2)) ^ (1 / 2 : ℝ)

/-- The root mean square discrepancy is at most `ε` when the integral of the squared difference is
at most `T ε²`. -/
theorem rmsDistance_le_iff {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε : 0 ≤ ε) (f g : ℝ → ℝ) :
    rmsDistance T f g ≤ ENNReal.ofReal ε ↔
      ∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal ((f t - g t) ^ 2) ≤ ENNReal.ofReal (T * ε ^ 2) := by
  have h1 : ENNReal.ofReal ε = ENNReal.ofReal (ε ^ 2) ^ (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg ε) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq hε]
  have hT0 : ENNReal.ofReal (1 / T) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rw [rmsDistance, h1, ENNReal.rpow_le_rpow_iff (by norm_num),
    ← ENNReal.mul_le_mul_iff_right (a := ENNReal.ofReal (1 / T)) hT0 ENNReal.ofReal_ne_top
      (c := ENNReal.ofReal (T * ε ^ 2)), ← ENNReal.ofReal_mul (by positivity)]
  have h2 : 1 / T * (T * ε ^ 2) = ε ^ 2 := by field_simp
  rw [h2]

/-- The least number of elements of a covering is attained, when there is a finite covering. -/
theorem exists_card_eq_coveringNumber {P : Measure Ω} {d : Ω → Ω → ℝ≥0∞} {ε δ : ℝ} {s₀ : Finset Ω}
    (h₀ : P {β | ∀ α ∈ s₀, ENNReal.ofReal ε < d α β} ≤ ENNReal.ofReal δ) :
    coveringNumber P d ε δ ≤ s₀.card ∧ ∃ s : Finset Ω,
      P {β | ∀ α ∈ s, ENNReal.ofReal ε < d α β} ≤ ENNReal.ofReal δ ∧
        coveringNumber P d ε δ = s.card := by
  have hle : coveringNumber P d ε δ ≤ s₀.card := iInf₂_le s₀ h₀
  refine ⟨hle, ?_⟩
  have : Nonempty {s : Finset Ω // P {β | ∀ α ∈ s, ENNReal.ofReal ε < d α β} ≤ ENNReal.ofReal δ} :=
    ⟨⟨s₀, h₀⟩⟩
  obtain ⟨s, hs⟩ := ENat.exists_eq_iInf fun s : {s : Finset Ω //
    P {β | ∀ α ∈ s, ENNReal.ofReal ε < d α β} ≤ ENNReal.ofReal δ} ↦ (s.1.card : ℕ∞)
  exact ⟨s.1, s.2, by rw [coveringNumber, iInf_subtype', ← hs]⟩

/-- When, for small `δ` and `ε`, the least number of elements of a covering is
`exp (T (e(ε) + o(1)))`, the dimension rate is the limit of `e(ε) / log (1/ε)`. -/
theorem hasDimensionRate_of_exponent {P : Measure Ω} {d : ℝ → Ω → Ω → ℝ≥0∞} {e : ℝ → ℝ} {dim : ℝ}
    (hup : ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ ε in 𝓝[>] 0, ∀ θ > 0, ∀ᶠ T : ℝ in atTop, ∃ s : Finset Ω,
      P {β | ∀ α ∈ s, ENNReal.ofReal ε < d T α β} ≤ ENNReal.ofReal δ ∧
        (s.card : ℝ) ≤ exp (T * (e ε + θ)))
    (hlow : ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ ε in 𝓝[>] 0, ∀ θ > 0, ∀ᶠ T : ℝ in atTop, ∀ s : Finset Ω,
      P {β | ∀ α ∈ s, ENNReal.ofReal ε < d T α β} ≤ ENNReal.ofReal δ →
        exp (T * (e ε - θ)) ≤ s.card)
    (hlim : Tendsto (fun ε ↦ e ε / log (1 / ε)) (𝓝[>] 0) (𝓝 dim)) :
    HasDimensionRate P d dim := by
  refine ⟨fun _ ε ↦ e ε / log (1 / ε), fun _ ↦ dim, ?_, Eventually.of_forall fun _ ↦ hlim,
    tendsto_const_nhds⟩
  filter_upwards [hup, hlow] with δ hup hlow
  filter_upwards [hup, hlow] with ε hup hlow
  constructor
  · filter_upwards [hup 1 one_pos] with T ⟨s, hs, _⟩
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) (exists_card_eq_coveringNumber hs).1
  · have h1 : Tendsto (fun T : ℝ ↦ log ((coveringNumber P (d T) ε δ).toNat) / T) atTop
        (𝓝 (e ε)) := by
      rw [Metric.tendsto_nhds]
      intro θ hθ
      filter_upwards [hup (θ / 2) (by positivity), hlow (θ / 2) (by positivity),
        eventually_gt_atTop 0] with T ⟨s, hs, hcard⟩ hlow hT
      obtain ⟨hle, s', hs', heq⟩ := exists_card_eq_coveringNumber hs
      have h2 := hlow s' hs'
      have h3 : (s'.card : ℝ) ≤ s.card := by
        rw [heq] at hle; exact_mod_cast hle
      rw [heq, ENat.toNat_natCast]
      have h4 : 0 < (s'.card : ℝ) := (exp_pos _).trans_le h2
      have h5 := (le_log_iff_exp_le h4).2 h2
      have h6 := (log_le_iff_le_exp h4).2 (h3.trans hcard)
      rw [Real.dist_eq, abs_lt]
      constructor
      · rw [lt_sub_iff_add_lt, lt_div_iff₀ hT]
        nlinarith
      · rw [sub_lt_iff_lt_add, div_lt_iff₀ hT]
        nlinarith
    refine (h1.div_const (log (1 / ε))).congr fun T ↦ ?_
    rw [div_div]

/-- When, for each `δ` and `η > 0`, there are for small `ε` coverings of at most
`exp (T ((D + η) log (1/ε) + C))` elements for large `T`, the dimension rate is at most `D`. -/
theorem HasDimensionRate.le_of_eventually_covering {P : Measure Ω} {d : ℝ → Ω → Ω → ℝ≥0∞}
    {dim D : ℝ} (hD : 0 ≤ D) (hdim : HasDimensionRate P d dim)
    (h : ∀ δ > 0, ∀ η > 0, ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] 0, ∀ᶠ T : ℝ in atTop, ∃ s : Finset Ω,
      P {β | ∀ α ∈ s, ENNReal.ofReal ε < d T α β} ≤ ENNReal.ofReal δ ∧
        (s.card : ℝ) ≤ exp (T * ((D + η) * log (1 / ε) + C))) : dim ≤ D := by
  obtain ⟨g, k, h1, h2, h3⟩ := hdim
  have hlog : Tendsto (fun ε : ℝ ↦ log (1 / ε)) (𝓝[>] 0) atTop := by
    simp only [one_div]
    exact tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hk : ∀ᶠ δ in 𝓝[>] (0 : ℝ), k δ ≤ D := by
    filter_upwards [h1, h2, self_mem_nhdsWithin] with δ h1 h2 hδ
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    obtain ⟨C, hC⟩ := h δ hδ η hη
    have h4 : Tendsto (fun ε : ℝ ↦ D + η + max C 0 / log (1 / ε)) (𝓝[>] 0) (𝓝 (D + η)) := by
      simpa using (tendsto_const_nhds (x := D + η)).add
        ((tendsto_const_nhds (x := max C 0)).div_atTop hlog)
    refine le_of_tendsto_of_tendsto h2 h4 ?_
    filter_upwards [h1, hC, hlog.eventually_gt_atTop 0] with ε h1 hC hε
    refine le_of_tendsto h1.2 ?_
    filter_upwards [hC, eventually_gt_atTop 0] with T ⟨s, hs, hcard⟩ hT
    obtain ⟨hle, s', hs', heq⟩ := exists_card_eq_coveringNumber hs
    have h5 : (s'.card : ℝ) ≤ s.card := by
      rw [heq] at hle; exact_mod_cast hle
    rw [heq, ENat.toNat_natCast, div_le_iff₀ (by positivity)]
    have h6 : (D + η + max C 0 / log (1 / ε)) * (T * log (1 / ε)) =
        T * ((D + η) * log (1 / ε) + max C 0) := by field_simp
    rw [h6]
    rcases (Nat.cast_nonneg (α := ℝ) s'.card).eq_or_lt with h7 | h7
    · -- an empty covering
      rw [← h7, log_zero]
      positivity
    · refine (log_le_iff_le_exp h7).2 (h5.trans (hcard.trans (exp_le_exp.2 ?_)))
      gcongr
      exact le_max_left _ _
  exact le_of_tendsto h3 hk

end InformationTheory
