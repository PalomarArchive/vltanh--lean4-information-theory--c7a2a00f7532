module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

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

An operator `T` on functions of time is invariant if shifting the input shifts the output by the
same amount. A measurable invariant operator maps stationary ensembles to stationary ensembles
and ergodic ensembles to ergodic ensembles. Filters (convolutions) and rectifiers are invariant;
modulation by a carrier is invariant only under shifts by multiples of the carrier's period.

## Main definitions

* `InformationTheory.IsStationaryUnder`, `InformationTheory.IsErgodicUnder`
* `InformationTheory.timeShift`, `InformationTheory.continuousTimeShift`
* `InformationTheory.IsStationaryEnsemble`, `InformationTheory.IsErgodicEnsemble`
* `InformationTheory.IsTimeInvariant`

## Main statements

* `InformationTheory.IsStationaryUnder.map`, `InformationTheory.IsErgodicUnder.map`: an
  equivariant measurable map preserves stationarity and ergodicity.
* `InformationTheory.IsStationaryEnsemble.map`, `InformationTheory.IsErgodicEnsemble.map`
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

/-- A measurable map that intertwines the shifts maps a stationary measure to a stationary
measure. -/
theorem IsStationaryUnder.map {SX : ℝ → X → X} {SY : ℝ → Y → Y} {μ : Measure X} {T : X → Y}
    (hT : Measurable T) (hSX : ∀ s, Measurable (SX s)) (hSY : ∀ s, Measurable (SY s))
    (hTS : ∀ s x, T (SX s x) = SY s (T x)) (hμ : IsStationaryUnder SX μ) :
    IsStationaryUnder SY (μ.map T) := by
  sorry

/-- A measurable map that intertwines the shifts maps an ergodic measure to an ergodic
measure. -/
theorem IsErgodicUnder.map {SX : ℝ → X → X} {SY : ℝ → Y → Y} {μ : Measure X} {T : X → Y}
    (hT : Measurable T) (hSX : ∀ s, Measurable (SX s)) (hSY : ∀ s, Measurable (SY s))
    (hTS : ∀ s x, T (SX s x) = SY s (T x)) (hμ : IsErgodicUnder SX μ) :
    IsErgodicUnder SY (μ.map T) := by
  sorry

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

end Continuous

section Operators

/-- The filter with impulse response `h`: `(T f) t = ∫ h(u) f(t - u) du`. -/
noncomputable def convolutionFilter (h : ℝ → ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun t ↦ ∫ u, h u * f (t - u)

/-- A filter is invariant. -/
theorem isTimeInvariant_convolutionFilter (h : ℝ → ℝ) :
    IsTimeInvariant (convolutionFilter h) := by
  sorry

/-- A rectifier, `(T f) t = |f t|`, is invariant. -/
theorem isTimeInvariant_rectifier : IsTimeInvariant fun (f : ℝ → ℝ) t ↦ |f t| := by
  sorry

/-- Modulation of a carrier of frequency `c ≠ 0`, `(T f) t = f t * cos (2π c t)`, is not
invariant. -/
theorem not_isTimeInvariant_modulation {c : ℝ} (hc : c ≠ 0) :
    ¬ IsTimeInvariant fun (f : ℝ → ℝ) t ↦ f t * Real.cos (2 * Real.pi * c * t) := by
  sorry

/-- Modulation of a carrier of frequency `c ≠ 0` commutes with the shifts by multiples of the
carrier's period `1 / c`. -/
theorem modulation_timeShift_period {c : ℝ} (hc : c ≠ 0) (k : ℤ) (f : ℝ → ℝ) :
    (fun t ↦ timeShift (k / c) f t * Real.cos (2 * Real.pi * c * t)) =
      timeShift (k / c) fun t ↦ f t * Real.cos (2 * Real.pi * c * t) := by
  sorry

end Operators

end InformationTheory
