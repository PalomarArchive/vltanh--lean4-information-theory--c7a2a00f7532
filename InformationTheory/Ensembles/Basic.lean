module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Ensembles of functions of time

An ensemble of functions is a probability measure on a set of functions of time. Time acts by
shifts, `(timeShift s f) t = f (t + s)`. An ensemble is stationary if every shift preserves it,
and ergodic if moreover every set of functions that the shifts leave invariant has probability
`0` or `1`.

The definitions are stated for a family of maps `S : ℝ → X → X` on a measurable space `X`
(`IsStationaryUnder`, `IsErgodicUnder`), and applied to two spaces of functions of time: all
functions `ℝ → α`, with the product σ-algebra (`IsStationaryEnsemble`, `IsErgodicEnsemble`), and
continuous functions `C(ℝ, ℝ)`, with the Borel σ-algebra of the compact-open topology, on which the
shifts form a jointly measurable flow (`continuousTimeShift`).

Invariance of a set is required up to a null set, for each shift: in the product σ-algebra of
`ℝ → α`, a measurable set depends on countably many coordinates, so the only measurable sets that
are invariant under every shift are `∅` and the whole space.

An ensemble `ν` of continuous functions gives the ensemble `ν.map (⇑)` of functions `ℝ → ℝ`; the
Borel σ-algebra of `C(ℝ, ℝ)` is the trace of the product σ-algebra, so `ν` is stationary, or
ergodic, exactly when `ν.map (⇑)` is.

An operator `T` on functions of time is invariant if shifting the input shifts the output by the
same amount. A measurable invariant operator maps stationary ensembles to stationary ensembles
and ergodic ensembles to ergodic ensembles. Filters (convolutions) and rectifiers are invariant;
modulation by a carrier is invariant only under shifts by multiples of the carrier's period. On
`ℝ → ℝ` with the product σ-algebra a filter is not measurable unless its impulse response vanishes
almost everywhere (a measurable map depends on countably many coordinates), while the rectifier is;
on `C(ℝ, ℝ)` the filter of a continuous impulse response of compact support is continuous, hence
measurable (`continuousConvolutionFilter`).

## Main definitions

* `InformationTheory.IsStationaryUnder`, `InformationTheory.IsErgodicUnder`
* `InformationTheory.timeShift`, `InformationTheory.continuousTimeShift`
* `InformationTheory.IsStationaryEnsemble`, `InformationTheory.IsErgodicEnsemble`
* `InformationTheory.IsTimeInvariant`, `InformationTheory.IsContinuousTimeInvariant`
* `InformationTheory.convolutionFilter`, `InformationTheory.continuousConvolutionFilter`

## Main statements

* `InformationTheory.IsStationaryUnder.map`, `InformationTheory.IsErgodicUnder.map`: an
  equivariant measurable map preserves stationarity and ergodicity.
* `InformationTheory.IsStationaryEnsemble.map`, `InformationTheory.IsErgodicEnsemble.map`
* `InformationTheory.isStationaryEnsemble_map_coe_iff`,
  `InformationTheory.isErgodicEnsemble_map_coe_iff`: ensembles of continuous functions.
* `InformationTheory.measurable_continuousConvolutionFilter`,
  `InformationTheory.isContinuousTimeInvariant_continuousConvolutionFilter`
-/

@[expose] public section

open MeasureTheory

namespace InformationTheory

section Flow

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The measure `μ` is invariant under each map `S s`. -/
def IsStationaryUnder (S : ℝ → X → X) (μ : Measure X) : Prop :=
  ∀ s, μ.map (S s) = μ

/-- The measure `μ` is invariant under each map `S s`, and every measurable set that each `S s`
leaves invariant up to a `μ`-null set has measure `0` or `1`. -/
def IsErgodicUnder (S : ℝ → X → X) (μ : Measure X) : Prop :=
  IsStationaryUnder S μ ∧
    ∀ A : Set X, MeasurableSet A → (∀ s, S s ⁻¹' A =ᵐ[μ] A) → μ A = 0 ∨ μ A = 1

omit [MeasurableSpace X] [MeasurableSpace Y] in
/-- `T⁻¹ H⁻¹ S₁ = H⁻¹ T⁻¹ S₁` for a map `T` that commutes with the shift `H`. -/
private theorem preimage_shift_comm {T : X → Y} {HX : X → X} {HY : Y → Y}
    (h : ∀ x, T (HX x) = HY (T x)) (S₁ : Set Y) :
    T ⁻¹' (HY ⁻¹' S₁) = HX ⁻¹' (T ⁻¹' S₁) := by
  ext x
  simp only [Set.mem_preimage, h]

/-- A measurable map that intertwines the shifts maps a stationary measure to a stationary
measure.

For a set `S₁` of outputs, let `S₂ = T⁻¹ S₁` be the set of the inputs that `T` maps into it. Since
`T` commutes with the shift `H`, the inputs mapped into `H⁻¹ S₁` are `H⁻¹ S₂`; so
`m[H⁻¹ S₁] = m[H⁻¹ S₂] = m[S₂] = m[S₁]`, by the definition of the image measure, the stationarity of
the input, and the definition of the image measure again. -/
theorem IsStationaryUnder.map {SX : ℝ → X → X} {SY : ℝ → Y → Y} {μ : Measure X} {T : X → Y}
    (hT : Measurable T) (hSX : ∀ s, Measurable (SX s)) (hSY : ∀ s, Measurable (SY s))
    (hTS : ∀ s x, T (SX s x) = SY s (T x)) (hμ : IsStationaryUnder SX μ) :
    IsStationaryUnder SY (μ.map T) := by
  intro s
  ext S₁ hS₁
  rw [Measure.map_apply (hSY s) hS₁]
  calc μ.map T (SY s ⁻¹' S₁)
      = μ (T ⁻¹' (SY s ⁻¹' S₁)) := Measure.map_apply hT (hSY s hS₁)
    _ = μ (SX s ⁻¹' (T ⁻¹' S₁)) := by rw [preimage_shift_comm (hTS s)]
    _ = μ (T ⁻¹' S₁) := by rw [← Measure.map_apply (hSX s) (hT hS₁), hμ s]
    _ = μ.map T S₁ := (Measure.map_apply hT hS₁).symm

/-- A measurable map that intertwines the shifts maps an ergodic measure to an ergodic
measure.

Let `S₁` be a set of outputs, invariant under the shifts `H`, of measure other than `0` and `1`, and
let `S₂ = T⁻¹ S₁` be the set of the inputs mapped into it. Since `T` commutes with `H`, the inputs
of `H⁻¹ S₂` are mapped into `H⁻¹ S₁ = S₁`, so `H⁻¹ S₂` is included in `S₂`, up to a null set. As
`m[H⁻¹ S₂] = m[S₂]`, the two sets are equal, up to a null set (if the measure is infinite, by the
inclusion in the other direction). So `S₂` is invariant, of the measure of `S₁`, which contradicts
the ergodicity of the input. -/
theorem IsErgodicUnder.map {SX : ℝ → X → X} {SY : ℝ → Y → Y} {μ : Measure X} {T : X → Y}
    (hT : Measurable T) (hSX : ∀ s, Measurable (SX s)) (hSY : ∀ s, Measurable (SY s))
    (hTS : ∀ s x, T (SX s x) = SY s (T x)) (hμ : IsErgodicUnder SX μ) :
    IsErgodicUnder SY (μ.map T) := by
  refine ⟨hμ.1.map hT hSX hSY hTS, fun S₁ hS₁ hinv ↦ ?_⟩
  by_contra hne
  have hm : μ.map T S₁ = μ (T ⁻¹' S₁) := Measure.map_apply hT hS₁
  -- the inputs of `H⁻¹ S₂` are those that `T` maps into `H⁻¹ S₁ = S₁`
  have hTinv : ∀ s, ∀ᵐ x ∂μ, x ∈ SX s ⁻¹' (T ⁻¹' S₁) ↔ x ∈ T ⁻¹' S₁ := fun s ↦ by
    rw [← preimage_shift_comm (hTS s)]
    exact ae_of_ae_map hT.aemeasurable (hinv s)
  have hsub : ∀ s, SX s ⁻¹' (T ⁻¹' S₁) ≤ᵐ[μ] T ⁻¹' S₁ := fun s ↦ (hTinv s).mono fun _ hx ↦ hx.1
  have hmeas : ∀ s, μ (SX s ⁻¹' (T ⁻¹' S₁)) = μ (T ⁻¹' S₁) := fun s ↦ by
    rw [← Measure.map_apply (hSX s) (hT hS₁), hμ.1 s]
  have hS₂ : ∀ s, SX s ⁻¹' (T ⁻¹' S₁) =ᵐ[μ] T ⁻¹' S₁ := fun s ↦ by
    rcases eq_or_ne (μ (T ⁻¹' S₁)) ⊤ with htop | hfin
    · exact hTinv s
    · exact ae_eq_of_ae_subset_of_measure_ge (hsub s) (hmeas s).ge
        (hSX s (hT hS₁)).nullMeasurableSet hfin
  rw [hm] at hne
  exact hne (hμ.2 _ (hT hS₁) hS₂)

end Flow

section Functions

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The shift of a function of time by `s`: `(timeShift s f) t = f (t + s)`. -/
def timeShift (s : ℝ) (f : ℝ → α) : ℝ → α :=
  fun t ↦ f (t + s)

theorem measurable_timeShift (s : ℝ) : Measurable (timeShift (α := α) s) :=
  Measurable.of_eval fun t ↦ measurable_pi_apply (t + s)

/-- An ensemble of functions `ℝ → α` is stationary: every shift in time leaves it unchanged. -/
abbrev IsStationaryEnsemble (μ : Measure (ℝ → α)) : Prop :=
  IsStationaryUnder timeShift μ

/-- An ensemble of functions `ℝ → α` is ergodic: it is stationary, and every set of functions
that each shift leaves invariant, up to a null set, has probability `0` or `1`. -/
abbrev IsErgodicEnsemble (μ : Measure (ℝ → α)) : Prop :=
  IsErgodicUnder timeShift μ

/-- An operator on functions of time is invariant if shifting the input shifts the output:
`T (timeShift s f) = timeShift s (T f)` for all `f` and `s`. -/
def IsTimeInvariant (T : (ℝ → α) → (ℝ → β)) : Prop :=
  ∀ s f, T (timeShift s f) = timeShift s (T f)

/-- A measurable invariant operator maps a stationary ensemble to a stationary ensemble. -/
theorem IsStationaryEnsemble.map {μ : Measure (ℝ → α)} {T : (ℝ → α) → (ℝ → β)}
    (hT : Measurable T) (hTI : IsTimeInvariant T) (hμ : IsStationaryEnsemble μ) :
    IsStationaryEnsemble (μ.map T) :=
  IsStationaryUnder.map hT measurable_timeShift measurable_timeShift (fun s f ↦ hTI s f) hμ

/-- A measurable invariant operator maps an ergodic ensemble to an ergodic ensemble. -/
theorem IsErgodicEnsemble.map {μ : Measure (ℝ → α)} {T : (ℝ → α) → (ℝ → β)}
    (hT : Measurable T) (hTI : IsTimeInvariant T) (hμ : IsErgodicEnsemble μ) :
    IsErgodicEnsemble (μ.map T) :=
  IsErgodicUnder.map hT measurable_timeShift measurable_timeShift (fun s f ↦ hTI s f) hμ

end Functions

section Continuous

/-- The shift by `s` of a continuous function of time. -/
def continuousTimeShift (s : ℝ) (f : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  f.comp (ContinuousMap.addRight s)

theorem measurable_continuousTimeShift (s : ℝ) : Measurable (continuousTimeShift s) :=
  (ContinuousMap.continuous_precomp _).measurable

theorem measurable_coe_continuousMap : Measurable ((⇑) : C(ℝ, ℝ) → ℝ → ℝ) :=
  Measurable.of_eval fun t ↦ ContinuousMap.measurable_eval t

/-- The Borel σ-algebra of `C(ℝ, ℝ)` is the trace of the product σ-algebra of `ℝ → ℝ`. -/
theorem exists_measurableSet_preimage_coe {A : Set C(ℝ, ℝ)} (hA : MeasurableSet A) :
    ∃ B : Set (ℝ → ℝ), MeasurableSet B ∧ ((⇑) : C(ℝ, ℝ) → ℝ → ℝ) ⁻¹' B = A := by
  have h : (ContinuousMap.measurableSpace : MeasurableSpace C(ℝ, ℝ)) =
      MeasurableSpace.comap ((⇑) : C(ℝ, ℝ) → ℝ → ℝ) MeasurableSpace.pi := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.pi,
      MeasurableSpace.comap_iSup]
    simp_rw [MeasurableSpace.comap_comp]
    rfl
  rw [h] at hA
  exact hA

private theorem ae_eq_set_map_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {T : X → Y} (hT : Measurable T) {A B : Set Y} (hA : MeasurableSet A)
    (hB : MeasurableSet B) : A =ᵐ[μ.map T] B ↔ T ⁻¹' A =ᵐ[μ] T ⁻¹' B := by
  rw [← measure_symmDiff_eq_zero_iff, ← measure_symmDiff_eq_zero_iff,
    Measure.map_apply hT (hA.symmDiff hB)]
  rfl

/-- An ensemble of continuous functions is stationary exactly when the ensemble of the same
functions in `ℝ → ℝ` is. -/
theorem isStationaryEnsemble_map_coe_iff {ν : Measure C(ℝ, ℝ)} :
    IsStationaryEnsemble (ν.map ((⇑) : C(ℝ, ℝ) → ℝ → ℝ)) ↔
      IsStationaryUnder continuousTimeShift ν := by
  refine ⟨fun h s ↦ ?_, fun h ↦ h.map measurable_coe_continuousMap measurable_continuousTimeShift
    measurable_timeShift fun _ _ ↦ rfl⟩
  ext A hA
  obtain ⟨B, hB, rfl⟩ := exists_measurableSet_preimage_coe hA
  have h1 := congrArg (· B) (h s)
  rw [Measure.map_map (measurable_timeShift s) measurable_coe_continuousMap,
    Measure.map_apply ((measurable_timeShift s).comp measurable_coe_continuousMap) hB,
    Measure.map_apply measurable_coe_continuousMap hB] at h1
  rw [Measure.map_apply (measurable_continuousTimeShift s) hA, ← h1]
  rfl

/-- An ensemble of continuous functions is ergodic exactly when the ensemble of the same functions
in `ℝ → ℝ` is. -/
theorem isErgodicEnsemble_map_coe_iff {ν : Measure C(ℝ, ℝ)} :
    IsErgodicEnsemble (ν.map ((⇑) : C(ℝ, ℝ) → ℝ → ℝ)) ↔
      IsErgodicUnder continuousTimeShift ν := by
  refine ⟨fun h ↦ ⟨isStationaryEnsemble_map_coe_iff.1 h.1, fun A hA hinv ↦ ?_⟩,
    fun h ↦ h.map measurable_coe_continuousMap measurable_continuousTimeShift
      measurable_timeShift fun _ _ ↦ rfl⟩
  obtain ⟨B, hB, rfl⟩ := exists_measurableSet_preimage_coe hA
  have h1 := h.2 B hB fun s ↦ by
    refine (ae_eq_set_map_iff measurable_coe_continuousMap (measurable_timeShift s hB) hB).2 ?_
    exact hinv s
  rwa [Measure.map_apply measurable_coe_continuousMap hB] at h1

/-- An operator on continuous functions of time is invariant if shifting the input shifts the
output: `T (continuousTimeShift s f) = continuousTimeShift s (T f)`. -/
def IsContinuousTimeInvariant (T : C(ℝ, ℝ) → C(ℝ, ℝ)) : Prop :=
  ∀ s f, T (continuousTimeShift s f) = continuousTimeShift s (T f)

/-- A measurable invariant operator maps a stationary ensemble of continuous functions to a
stationary ensemble. -/
theorem IsStationaryUnder.map_of_isContinuousTimeInvariant {ν : Measure C(ℝ, ℝ)}
    {T : C(ℝ, ℝ) → C(ℝ, ℝ)} (hT : Measurable T) (hTI : IsContinuousTimeInvariant T)
    (hν : IsStationaryUnder continuousTimeShift ν) :
    IsStationaryUnder continuousTimeShift (ν.map T) :=
  hν.map hT measurable_continuousTimeShift measurable_continuousTimeShift hTI

/-- A measurable invariant operator maps an ergodic ensemble of continuous functions to an ergodic
ensemble. -/
theorem IsErgodicUnder.map_of_isContinuousTimeInvariant {ν : Measure C(ℝ, ℝ)}
    {T : C(ℝ, ℝ) → C(ℝ, ℝ)} (hT : Measurable T) (hTI : IsContinuousTimeInvariant T)
    (hν : IsErgodicUnder continuousTimeShift ν) :
    IsErgodicUnder continuousTimeShift (ν.map T) :=
  hν.map hT measurable_continuousTimeShift measurable_continuousTimeShift hTI

end Continuous

section Operators

/-- The filter with impulse response `h`: `(T f) t = ∫ h(u) f(t - u) du`. -/
noncomputable def convolutionFilter (h : ℝ → ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun t ↦ ∫ u, h u * f (t - u)

/-- A filter is invariant. -/
theorem isTimeInvariant_convolutionFilter (h : ℝ → ℝ) :
    IsTimeInvariant (convolutionFilter h) := by
  intro s f
  ext t
  simp only [convolutionFilter, timeShift]
  congr 1 with u
  congr 2
  ring

/-- The filter with a continuous impulse response `h` of compact support, acting on continuous
functions of time: `(T f) t = ∫ h(u) f(t - u) du`. -/
noncomputable def continuousConvolutionFilter (h : ℝ → ℝ) (hc : HasCompactSupport h)
    (hh : Continuous h) (f : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  ⟨convolution h f (ContinuousLinearMap.lsmul ℝ ℝ),
    hc.continuous_convolution_left _ hh f.continuous.locallyIntegrable⟩

theorem continuousConvolutionFilter_apply (h : ℝ → ℝ) (hc : HasCompactSupport h)
    (hh : Continuous h) (f : C(ℝ, ℝ)) (t : ℝ) :
    continuousConvolutionFilter h hc hh f t = convolutionFilter h f t := by
  rfl

/-- The filter of a continuous impulse response of compact support is a measurable operator on
continuous functions (it is continuous for the compact-open topology). -/
theorem measurable_continuousConvolutionFilter (h : ℝ → ℝ) (hc : HasCompactSupport h)
    (hh : Continuous h) : Measurable (continuousConvolutionFilter h hc hh) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  have hc' : Continuous fun p : C(ℝ, ℝ) × ℝ ↦ h p.2 * p.1 (t - p.2) := by fun_prop
  exact hc'.stronglyMeasurable.integral_prod_right.measurable

/-- The filter of a continuous impulse response of compact support is invariant. -/
theorem isContinuousTimeInvariant_continuousConvolutionFilter (h : ℝ → ℝ)
    (hc : HasCompactSupport h) (hh : Continuous h) :
    IsContinuousTimeInvariant (continuousConvolutionFilter h hc hh) := by
  intro s f
  ext t
  exact congrFun (isTimeInvariant_convolutionFilter h s f) t

/-- A rectifier is a measurable operator on functions `ℝ → ℝ`. -/
theorem measurable_rectifier : Measurable fun (f : ℝ → ℝ) t ↦ |f t| :=
  Measurable.of_eval fun t ↦ continuous_abs.measurable.comp (measurable_pi_apply t)

/-- A rectifier, `(T f) t = |f t|`, is invariant. -/
theorem isTimeInvariant_rectifier : IsTimeInvariant fun (f : ℝ → ℝ) t ↦ |f t| := by
  exact fun _ _ ↦ rfl

/-- Modulation of a carrier of frequency `c ≠ 0`, `(T f) t = f t * cos (2π c t)`, is not
invariant. -/
theorem not_isTimeInvariant_modulation {c : ℝ} (hc : c ≠ 0) :
    ¬ IsTimeInvariant fun (f : ℝ → ℝ) t ↦ f t * Real.cos (2 * Real.pi * c * t) := by
  intro h
  have h1 := congrFun (h (1 / (2 * c)) fun _ ↦ 1) 0
  have e : 2 * Real.pi * c * (1 / (2 * c)) = Real.pi := by field_simp
  simp only [timeShift, zero_add, e, Real.cos_pi, mul_zero, Real.cos_zero] at h1
  norm_num at h1

/-- Modulation of a carrier of frequency `c ≠ 0` commutes with the shifts by multiples of the
carrier's period `1 / c`. -/
theorem modulation_timeShift_period {c : ℝ} (hc : c ≠ 0) (k : ℤ) (f : ℝ → ℝ) :
    (fun t ↦ timeShift (k / c) f t * Real.cos (2 * Real.pi * c * t)) =
      timeShift (k / c) fun t ↦ f t * Real.cos (2 * Real.pi * c * t) := by
  ext t
  have e : 2 * Real.pi * c * (t + k / c) = 2 * Real.pi * c * t + k * (2 * Real.pi) := by
    field_simp
  simp only [timeShift, e, Real.cos_add_int_mul_two_pi]

end Operators

end InformationTheory
