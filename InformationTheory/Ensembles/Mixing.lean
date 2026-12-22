module

public import InformationTheory.Ensembles.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.Probability.Independence.InfinitePi

/-! # A criterion for ergodicity, and stochastic processes up to modification

Let `F₀ ⊆ F₁ ⊆ …` be σ-algebras that generate the σ-algebra of a probability space, and let `A` be a
set such that for every `k` some measure-preserving map `T` leaves `A` invariant up to a null set
and makes `T⁻¹ B` independent of `B` for every `B ∈ Fₖ`. Then `A` has probability `0` or `1`:
approximate `A` by `B ∈ Fₖ`; then `μ(A) = μ(A ∩ T⁻¹ A) ≈ μ(B ∩ T⁻¹ B) = μ(B)² ≈ μ(A)²`.
The shift of a sequence of independent identically distributed random variables satisfies the
criterion, so it has no invariant sets of other probabilities.

Two random functions `F G : Ω → ι → E` whose values at each time are almost surely equal have the
same law, and the same measurable events up to null sets, even when `ι` is uncountable.

## Main statements

* `InformationTheory.measure_eq_zero_or_one_of_indep_preimage`
* `InformationTheory.measure_eq_zero_or_one_of_iid_shift`
* `InformationTheory.preimage_ae_eq_of_forall_ae_eq`, `InformationTheory.map_eq_of_forall_ae_eq`
* `InformationTheory.measure_pi_ext`: a finite measure on `Π i, X i` is determined by its
  finite-dimensional marginals.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped symmDiff

namespace InformationTheory

section Criterion

variable {X : Type*} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

private theorem abs_measureReal_sub_le_symmDiff (A B : Set X) :
    |μ.real A - μ.real B| ≤ μ.real (A ∆ B) := by
  have h1 : ∀ {C D : Set X}, μ.real C ≤ μ.real D + μ.real (C ∆ D) := fun {C D} ↦ by
    refine (measureReal_mono (?_ : C ⊆ D ∪ C ∆ D)).trans (measureReal_union_le _ _)
    intro x hx
    by_cases hD : x ∈ D
    · exact Or.inl hD
    · exact Or.inr (Or.inl ⟨hx, hD⟩)
  have h2 := h1 (C := A) (D := B)
  have h3 := h1 (C := B) (D := A)
  rw [symmDiff_comm] at h3
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- A set `A` has probability `0` or `1` if, for every `k`, some measure-preserving map that leaves
`A` invariant makes the preimage of every set of `F k` independent of the set, where the
σ-algebras `F k` increase to the full one. -/
theorem measure_eq_zero_or_one_of_indep_preimage {F : ℕ → MeasurableSpace X} (hF : Monotone F)
    (hsup : mX = ⨆ k, F k) {A : Set X} (hA : MeasurableSet A)
    (h : ∀ k, ∃ T : X → X, MeasurePreserving T μ μ ∧ T ⁻¹' A =ᵐ[μ] A ∧
      ∀ B, MeasurableSet[F k] B → μ (B ∩ T ⁻¹' B) = μ B * μ B) :
    μ A = 0 ∨ μ A = 1 := by
  have hle : ∀ k, F k ≤ mX := fun k ↦ hsup ▸ le_iSup F k
  set C : Set (Set X) := {s | ∃ k, MeasurableSet[F k] s} with hC
  have hring : IsSetRing C := by
    refine ⟨⟨0, @MeasurableSet.empty _ (F 0)⟩, ?_, ?_⟩
    · rintro s t ⟨i, hs⟩ ⟨j, ht⟩
      exact ⟨max i j, @MeasurableSet.union _ (F _) _ _ (hF (le_max_left i j) _ hs)
        (hF (le_max_right i j) _ ht)⟩
    · rintro s t ⟨i, hs⟩ ⟨j, ht⟩
      exact ⟨max i j, @MeasurableSet.diff _ (F _) _ _ (hF (le_max_left i j) _ hs)
        (hF (le_max_right i j) _ ht)⟩
  have hgen : mX = MeasurableSpace.generateFrom C := by
    rw [hsup, MeasurableSpace.measurableSpace_iSup_eq]
  have hcov : ∃ D : Set (Set X), D.Countable ∧ D ⊆ C ∧ μ (⋃₀ D)ᶜ = 0 :=
    ⟨{Set.univ}, Set.countable_singleton _,
      Set.singleton_subset_iff.2 ⟨0, @MeasurableSet.univ _ (F 0)⟩, by simp⟩
  have key : ∀ ε : ℝ, 0 < ε → |μ.real A - μ.real A * μ.real A| ≤ 4 * ε := by
    intro ε hε
    obtain ⟨B, ⟨k, hB⟩, hBA⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := μ)
      hring hcov hgen hA (ENNReal.ofReal_pos.2 hε)
    have hBm : MeasurableSet B := hle k _ hB
    have hBA' : μ.real (B ∆ A) ≤ ε := by
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal hε.le hBA.le
    obtain ⟨T, hT, hTA, hind⟩ := h k
    have h1 : |μ.real B - μ.real A| ≤ ε :=
      (abs_measureReal_sub_le_symmDiff B A).trans hBA'
    have h2 : μ.real (A ∩ T ⁻¹' A) = μ.real A := by
      refine measureReal_congr ?_
      filter_upwards [hTA] with x hx
      have hx' : x ∈ T ⁻¹' A ↔ x ∈ A := by simpa using hx
      simp only [Set.mem_inter_iff, hx', and_self]
    have h3 : μ.real (B ∩ T ⁻¹' B) = μ.real B * μ.real B := by
      simp only [measureReal_def, hind B hB, ENNReal.toReal_mul]
    have h4 : |μ.real (B ∩ T ⁻¹' B) - μ.real (A ∩ T ⁻¹' A)| ≤ 2 * ε := by
      refine (abs_measureReal_sub_le_symmDiff _ _).trans ?_
      have hsub : (B ∩ T ⁻¹' B) ∆ (A ∩ T ⁻¹' A) ⊆ B ∆ A ∪ T ⁻¹' (B ∆ A) := by
        intro x hx
        simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_union] at hx ⊢
        tauto
      refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
      rw [hT.measureReal_preimage (hBm.symmDiff hA).nullMeasurableSet]
      linarith
    rw [h2, h3] at h4
    have hb0 : 0 ≤ μ.real B := measureReal_nonneg
    have hb1 : μ.real B ≤ 1 := measureReal_le_one
    have ha0 : 0 ≤ μ.real A := measureReal_nonneg
    have ha1 : μ.real A ≤ 1 := measureReal_le_one
    have h5 : |μ.real B * μ.real B - μ.real A * μ.real A| ≤ 2 * ε := by
      rw [show μ.real B * μ.real B - μ.real A * μ.real A =
        (μ.real B - μ.real A) * (μ.real B + μ.real A) by ring, abs_mul, mul_comm]
      have : |μ.real B + μ.real A| ≤ 2 := by rw [abs_le]; constructor <;> linarith
      exact mul_le_mul this h1 (abs_nonneg _) (by norm_num)
    rw [abs_le] at h4 h5 ⊢
    constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
  have h0 : μ.real A - μ.real A * μ.real A = 0 := by
    refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    have := key (ε / 4) (by positivity)
    linarith
  have h1 : μ.real A * (1 - μ.real A) = 0 := by linarith
  rcases mul_eq_zero.1 h1 with h2 | h2
  · left
    rwa [measureReal_eq_zero_iff] at h2
  · right
    have h3 : μ.real A = 1 := by linarith
    rw [measureReal_def] at h3
    exact (ENNReal.toReal_eq_one_iff _).1 h3

end Criterion

section Iid

variable {E : Type*} [MeasurableSpace E]

/-- The coordinates of indices in `[-k, k]`. -/
def centralWindow (k : ℕ) (y : ℤ → E) : Finset.Icc (-(k : ℤ)) k → E := fun i ↦ y i

theorem measurable_centralWindow (k : ℕ) : Measurable (centralWindow (E := E) k) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

/-- The shift of a sequence. -/
def seqShift (y : ℤ → E) : ℤ → E := fun k ↦ y (k + 1)

theorem measurable_seqShift : Measurable (seqShift (E := E)) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

omit [MeasurableSpace E] in
theorem iterate_seqShift (m : ℕ) (y : ℤ → E) (k : ℤ) : seqShift^[m] y k = y (k + m) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', seqShift, ih]
    congr 1
    push_cast
    ring

variable (ν : Measure E) [IsProbabilityMeasure ν]

theorem measurePreserving_seqShift :
    MeasurePreserving (seqShift (E := E)) (Measure.infinitePi fun _ : ℤ ↦ ν)
      (Measure.infinitePi fun _ : ℤ ↦ ν) := by
  have hm : ∀ i : ℤ, Measurable fun x : ℤ → E ↦ x i := fun i ↦ measurable_pi_apply i
  have h0 : iIndepFun (fun (i : ℤ) (x : ℤ → E) ↦ x i) (Measure.infinitePi fun _ : ℤ ↦ ν) :=
    iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have h1 : iIndepFun (fun (i : ℤ) (x : ℤ → E) ↦ x (i + 1)) (Measure.infinitePi fun _ : ℤ ↦ ν) :=
    h0.precomp (g := fun i : ℤ ↦ i + 1) (add_left_injective 1)
  refine ⟨measurable_seqShift, ?_⟩
  change Measure.map (fun (x : ℤ → E) k ↦ x (k + 1)) _ = _
  rw [(iIndepFun_iff_map_fun_eq_infinitePi_map fun i ↦ hm (i + 1)).1 h1]
  congr 1
  ext1 i
  exact Measure.infinitePi_map_eval _ _

/-- For independent variables of one law, events on the coordinates in `[-k, k]` are independent of
the events on the same coordinates shifted by `2k + 1`. -/
theorem measure_inter_preimage_seqShift (k : ℕ) {D D' : Set (Finset.Icc (-(k : ℤ)) k → E)}
    (hD : MeasurableSet D) (hD' : MeasurableSet D') :
    (Measure.infinitePi fun _ : ℤ ↦ ν) (centralWindow k ⁻¹' D ∩
      seqShift^[2 * k + 1] ⁻¹' (centralWindow k ⁻¹' D')) =
      (Measure.infinitePi fun _ : ℤ ↦ ν) (centralWindow k ⁻¹' D) *
        (Measure.infinitePi fun _ : ℤ ↦ ν) (centralWindow k ⁻¹' D') := by
  set π := Measure.infinitePi fun _ : ℤ ↦ ν
  have hm : ∀ i : ℤ, Measurable fun x : ℤ → E ↦ x i := fun i ↦ measurable_pi_apply i
  have h0 : iIndepFun (fun (i : ℤ) (x : ℤ → E) ↦ x i) π :=
    iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
  set J : Finset ℤ := (Finset.Icc (-(k : ℤ)) k).map (addRightEmbedding (2 * k + 1 : ℤ)) with hJ
  have hdisj : Disjoint (Finset.Icc (-(k : ℤ)) k) J := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [hJ, Finset.mem_map, addRightEmbedding_apply, Finset.mem_Icc] at hi hi'
    obtain ⟨j, hj, rfl⟩ := hi'
    omega
  have hind := h0.indepFun_finset _ J hdisj hm
  -- the shifted window as a function of the coordinates in `J`
  set g : (J → E) → (Finset.Icc (-(k : ℤ)) k → E) := fun y i ↦
    y ⟨i + (2 * k + 1), Finset.mem_map.2 ⟨i, i.2, rfl⟩⟩ with hg
  have hgm : Measurable g := Measurable.of_eval fun i ↦ measurable_pi_apply _
  have h1 := hind.measure_inter_preimage_eq_mul D (g ⁻¹' D') hD (hgm hD')
  have h2 : seqShift^[2 * k + 1] ⁻¹' (centralWindow k ⁻¹' D') =
      (fun (x : ℤ → E) (i : J) ↦ x i) ⁻¹' (g ⁻¹' D') := by
    ext x
    have : centralWindow k (seqShift^[2 * k + 1] x) = g fun i : J ↦ x i := by
      funext i
      simp only [centralWindow, iterate_seqShift, hg]
      push_cast
      rfl
    simp only [Set.mem_preimage, this]
  rw [← ((measurePreserving_seqShift ν).iterate (2 * k + 1)).measure_preimage
    (measurable_centralWindow k hD').nullMeasurableSet, h2]
  exact h1

/-- The shift of a sequence of independent random variables with the same law `ν` is ergodic: a set
of sequences that it leaves invariant has probability `0` or `1`. -/
theorem measure_eq_zero_or_one_of_iid_shift {A : Set (ℤ → E)} (hA : MeasurableSet A)
    (hinv : (fun (x : ℤ → E) k ↦ x (k + 1)) ⁻¹' A
      =ᵐ[Measure.infinitePi fun _ : ℤ ↦ ν] A) :
    (Measure.infinitePi fun _ : ℤ ↦ ν) A = 0 ∨ (Measure.infinitePi fun _ : ℤ ↦ ν) A = 1 := by
  have hsh := measurePreserving_seqShift ν
  have hm : ∀ i : ℤ, Measurable fun x : ℤ → E ↦ x i := fun i ↦ measurable_pi_apply i
  -- the coordinates in `[-k, k]` generate σ-algebras that increase to the product σ-algebra
  have hle : ∀ {k : ℕ} {i : ℤ}, i ∈ Finset.Icc (-(k : ℤ)) k →
      MeasurableSpace.comap (fun x : ℤ → E ↦ x i) inferInstance ≤
        MeasurableSpace.comap (centralWindow (E := E) k) inferInstance := fun {k i} hi ↦ by
    have h : (fun x : ℤ → E ↦ x i) = (fun y ↦ y ⟨i, hi⟩) ∘ centralWindow k := rfl
    rw [h, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
  refine measure_eq_zero_or_one_of_indep_preimage
    (F := fun k ↦ MeasurableSpace.comap (centralWindow (E := E) k) inferInstance) ?_ ?_ hA fun k ↦
    ⟨_, hsh.iterate (2 * k + 1), hsh.quasiMeasurePreserving.preimage_iterate_ae_eq _ hinv, ?_⟩
  · intro k l hkl
    refine (measurable_iff_comap_le.1 (@Measurable.of_eval _ _ _
      (MeasurableSpace.comap (centralWindow (E := E) l) inferInstance) _ _ fun i ↦ ?_))
    have hi := Finset.mem_Icc.1 i.2
    exact measurable_iff_comap_le.2 (hle (Finset.mem_Icc.2 (by omega)))
  · refine le_antisymm (iSup_le fun i ↦ ?_)
      (iSup_le fun k ↦ (measurable_centralWindow k).comap_le)
    exact le_iSup_of_le i.natAbs (hle (by rw [Finset.mem_Icc]; omega))
  · rintro _ ⟨D, hD, rfl⟩
    exact measure_inter_preimage_seqShift ν k hD hD

end Iid

section Modification

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Two random functions whose values at each time are almost surely equal have the same measurable
events, up to null sets. -/
theorem preimage_ae_eq_of_forall_ae_eq {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    {F G : Ω → ∀ i, E i} (h : ∀ i, (F · i) =ᵐ[P] (G · i)) {A : Set (∀ i, E i)}
    (hA : MeasurableSet A) : F ⁻¹' A =ᵐ[P] G ⁻¹' A := by
  have hgen : (MeasurableSpace.pi : MeasurableSpace (∀ i, E i)) = MeasurableSpace.generateFrom
      {s | ∃ i, MeasurableSet[MeasurableSpace.comap (fun x : ∀ i, E i ↦ x i) inferInstance] s} :=
    MeasurableSpace.measurableSpace_iSup_eq _
  rw [hgen] at hA
  induction A, hA using MeasurableSpace.generateFrom_induction with
  | hC s hs _ =>
    obtain ⟨i, t, -, rfl⟩ := hs
    filter_upwards [h i] with ω hω
    simp only [Set.mem_preimage, hω]
  | empty => simp
  | compl s _ ih => exact ih.compl
  | iUnion s _ ih =>
    simp only [Set.preimage_iUnion]
    exact EventuallyEqSet.countable_iUnion ih

/-- Two random functions whose values at each time are almost surely equal have the same law. -/
theorem map_eq_of_forall_ae_eq {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    {F G : Ω → ∀ i, E i} (hF : Measurable F) (hG : Measurable G)
    (h : ∀ i, (F · i) =ᵐ[P] (G · i)) : P.map F = P.map G := by
  ext A hA
  rw [Measure.map_apply hF hA, Measure.map_apply hG hA]
  exact measure_congr (preimage_ae_eq_of_forall_ae_eq h hA)

/-- A finite measure on a product is determined by its finite-dimensional marginals. -/
theorem measure_pi_ext {E : ι → Type*} [∀ i, MeasurableSpace (E i)] {μ ν : Measure (∀ i, E i)}
    [IsFiniteMeasure μ]
    (h : ∀ I : Finset ι, μ.map (fun x (i : I) ↦ x i) = ν.map fun x (i : I) ↦ x i) : μ = ν :=
  IsProjectiveLimit.unique (P := fun I ↦ μ.map I.restrict) (fun _ ↦ rfl) fun I ↦ (h I).symm

end Modification

end InformationTheory
