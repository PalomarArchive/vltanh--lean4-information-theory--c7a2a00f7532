module

public import InformationTheory.Ensembles.Mixing
public import Mathlib.Dynamics.Ergodic.Function
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Prod

/-! # The product of an ergodic map with the shift of independent samples

Let `T` be an ergodic map of a probability space `(X, μ)` and `S` the shift of a sequence of
independent random variables of one law. The map `(x, y) ↦ (T x, S y)` is ergodic for the product
measure (`ergodic_prodMap_iid_shift`): the shift is mixing, and the product of a mixing map and an
ergodic one is ergodic.

Proof. Let `A` be an invariant set, of probability `p`, and `A_x` its section at `x`. The
probability of `A_x` is invariant under `T`, hence equal to `p` for almost every `x`. Approximate
`A` by a set `B` that depends on `x` and on the coordinates of `y` in `[-k, k]`, and let
`m = 2k + 1`. The sections of `B` at `x` and of its preimage by the `m`-th iterate depend on
disjoint sets of coordinates, so `B` meets this preimage with the probability
`∫ P(B_x) P(B_{T^m x}) dμ(x) ≈ p²`, while this probability is `≈ P(A) = p`. So `p = p²`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped symmDiff

namespace InformationTheory

variable {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]

/-- The coordinates of indices in `[-k, k]`. -/
private def centralWindow (k : ℕ) (y : ℤ → E) : Finset.Icc (-(k : ℤ)) k → E := fun i ↦ y i

private theorem measurable_centralWindow (k : ℕ) : Measurable (centralWindow (E := E) k) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

/-- The shift of a sequence. -/
private def seqShift (y : ℤ → E) : ℤ → E := fun k ↦ y (k + 1)

private theorem measurable_seqShift : Measurable (seqShift (E := E)) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

omit [MeasurableSpace E] in
private theorem iterate_seqShift (m : ℕ) (y : ℤ → E) (k : ℤ) :
    seqShift^[m] y k = y (k + m) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', seqShift, ih]
    congr 1
    push_cast
    ring

variable (ν : Measure E) [IsProbabilityMeasure ν]

private theorem measurePreserving_seqShift :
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

/-- Events on the coordinates in `[-k, k]` are independent of the same coordinates shifted by
`2k + 1`. -/
private theorem real_inter_preimage_seqShift (k : ℕ) {D D' : Set (Finset.Icc (-(k : ℤ)) k → E)}
    (hD : MeasurableSet D) (hD' : MeasurableSet D') :
    (Measure.infinitePi fun _ : ℤ ↦ ν).real (centralWindow k ⁻¹' D ∩
      seqShift^[2 * k + 1] ⁻¹' (centralWindow k ⁻¹' D')) =
      (Measure.infinitePi fun _ : ℤ ↦ ν).real (centralWindow k ⁻¹' D) *
        (Measure.infinitePi fun _ : ℤ ↦ ν).real (centralWindow k ⁻¹' D') := by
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
  have h3 := ((measurePreserving_seqShift ν).iterate (2 * k + 1)).measureReal_preimage
    (measurable_centralWindow k hD').nullMeasurableSet
  rw [h2] at h3 ⊢
  rw [← h3, measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
  exact congrArg ENNReal.toReal h1

private theorem real_prod_eq_integral (μ : Measure X) [IsProbabilityMeasure μ] {Y : Type*}
    [MeasurableSpace Y] (π : Measure Y) [IsProbabilityMeasure π] {A : Set (X × Y)}
    (hA : MeasurableSet A) :
    Measurable (fun x ↦ π.real (Prod.mk x ⁻¹' A)) ∧
      (μ.prod π).real A = ∫ x, π.real (Prod.mk x ⁻¹' A) ∂μ := by
  have hm := measurable_measure_prodMk_left (ν := π) hA
  refine ⟨hm.ennreal_toReal, ?_⟩
  simp only [measureReal_def]
  rw [Measure.prod_apply hA, integral_toReal hm.aemeasurable (ae_of_all _ fun x ↦
    measure_lt_top _ _)]

/-- Every measurable set of `X × (ℤ → E)` is approximated by sets that depend on `x` and on finitely
many coordinates. -/
private theorem exists_window_symmDiff_lt (μ : Measure X) [IsProbabilityMeasure μ]
    {A : Set (X × (ℤ → E))} (hA : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (D : Set (X × (Finset.Icc (-(k : ℤ)) k → E))), MeasurableSet D ∧
      (μ.prod (Measure.infinitePi fun _ : ℤ ↦ ν)).real
        ((Prod.map id (centralWindow k) ⁻¹' D) ∆ A) ≤ ε := by
  set ρ := μ.prod (Measure.infinitePi fun _ : ℤ ↦ ν)
  let w : (k : ℕ) → X × (ℤ → E) → X × (Finset.Icc (-(k : ℤ)) k → E) := fun k ↦
    Prod.map id (centralWindow k)
  have hw : ∀ k, Measurable (w k) := fun k ↦ measurable_id.prodMap (measurable_centralWindow k)
  set C : Set (Set (X × (ℤ → E))) := {s | ∃ k D, MeasurableSet D ∧ s = w k ⁻¹' D} with hC
  -- a window contains the smaller ones
  have hmono : ∀ {k l : ℕ}, k ≤ l → ∀ {D}, MeasurableSet D → ∃ D', MeasurableSet D' ∧
      w k ⁻¹' D = w l ⁻¹' D' := fun {k l} hkl {D} hD ↦ by
    let r : X × (Finset.Icc (-(l : ℤ)) l → E) → X × (Finset.Icc (-(k : ℤ)) k → E) := fun p ↦
      (p.1, fun i ↦ p.2 ⟨i, by
        have := Finset.mem_Icc.1 i.2
        exact Finset.mem_Icc.2 (by omega)⟩)
    have hr : Measurable r := measurable_fst.prodMk
      (Measurable.of_eval fun i ↦ (measurable_pi_apply _).comp measurable_snd)
    exact ⟨r ⁻¹' D, hr hD, rfl⟩
  have hring : IsSetRing C := by
    refine ⟨⟨0, ∅, MeasurableSet.empty, rfl⟩, ?_, ?_⟩
    · rintro s t ⟨i, D, hD, rfl⟩ ⟨j, D', hD', rfl⟩
      obtain ⟨D₁, h1, e1⟩ := hmono (le_max_left i j) hD
      obtain ⟨D₂, h2, e2⟩ := hmono (le_max_right i j) hD'
      exact ⟨max i j, D₁ ∪ D₂, h1.union h2, by rw [e1, e2]; rfl⟩
    · rintro s t ⟨i, D, hD, rfl⟩ ⟨j, D', hD', rfl⟩
      obtain ⟨D₁, h1, e1⟩ := hmono (le_max_left i j) hD
      obtain ⟨D₂, h2, e2⟩ := hmono (le_max_right i j) hD'
      exact ⟨max i j, D₁ \ D₂, h1.diff h2, by rw [e1, e2]; rfl⟩
  have hgen : (Prod.instMeasurableSpace : MeasurableSpace (X × (ℤ → E))) =
      MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · have h1 : @Measurable _ _ (MeasurableSpace.generateFrom C) _
          (Prod.fst : X × (ℤ → E) → X) := fun s hs ↦
        MeasurableSpace.measurableSet_generateFrom ⟨0, Prod.fst ⁻¹' s, measurable_fst hs, rfl⟩
      have h2 : @Measurable _ _ (MeasurableSpace.generateFrom C) _
          (Prod.snd : X × (ℤ → E) → ℤ → E) := by
        refine @Measurable.of_eval _ _ _ (MeasurableSpace.generateFrom C) _ _ fun i s hs ↦ ?_
        have hi : i ∈ Finset.Icc (-(i.natAbs : ℤ)) i.natAbs := Finset.mem_Icc.2 (by omega)
        exact MeasurableSpace.measurableSet_generateFrom ⟨i.natAbs, (fun p ↦ p.2 ⟨i, hi⟩) ⁻¹' s,
          ((measurable_pi_apply _).comp measurable_snd) hs, rfl⟩
      exact sup_le h1.comap_le h2.comap_le
    · rintro s ⟨k, D, hD, rfl⟩
      exact hw k hD
  have hcov : ∃ D : Set (Set (X × (ℤ → E))), D.Countable ∧ D ⊆ C ∧ ρ (⋃₀ D)ᶜ = 0 :=
    ⟨{Set.univ}, Set.countable_singleton _,
      Set.singleton_subset_iff.2 ⟨0, Set.univ, MeasurableSet.univ, rfl⟩, by simp⟩
  obtain ⟨B, ⟨k, D, hD, rfl⟩, hB⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := ρ)
    hring hcov hgen hA (ENNReal.ofReal_pos.2 hε)
  refine ⟨k, D, hD, ?_⟩
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal hε.le hB.le

/-- The product of an ergodic map with the shift of a sequence of independent random variables of
one law is ergodic. -/
theorem ergodic_prodMap_iid_shift {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}
    (hT : Ergodic T μ) :
    Ergodic (Prod.map T fun (y : ℤ → E) k ↦ y (k + 1))
      (μ.prod (Measure.infinitePi fun _ : ℤ ↦ ν)) := by
  set π := Measure.infinitePi fun _ : ℤ ↦ ν with hπ
  set R : X × (ℤ → E) → X × (ℤ → E) := Prod.map T seqShift
  change Ergodic R (μ.prod π)
  have hS := measurePreserving_seqShift ν
  have hR : MeasurePreserving R (μ.prod π) (μ.prod π) := hT.toMeasurePreserving.prod hS
  refine .of_preimage_eq hR fun A hA hinv ↦ ?_
  set p := (μ.prod π).real A with hp
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := measureReal_le_one
  -- the sections of `A` have the probability `p`
  obtain ⟨hfm, hfint⟩ := real_prod_eq_integral μ π hA
  set f : X → ℝ := fun x ↦ π.real (Prod.mk x ⁻¹' A)
  have hfT : f ∘ T = f := by
    funext x
    have h1 : seqShift ⁻¹' (Prod.mk (T x) ⁻¹' A) = Prod.mk x ⁻¹' A := by
      have h2 : Prod.mk x ⁻¹' (R ⁻¹' A) = Prod.mk x ⁻¹' A := by rw [hinv]
      exact h2
    have h2 := hS.measureReal_preimage (measurable_prodMk_left (x := T x) hA).nullMeasurableSet
    rw [h1] at h2
    exact h2.symm
  obtain ⟨c, hc⟩ := hT.toPreErgodic.ae_eq_const_of_ae_eq_comp hfm hfT
  have hcp : c = p := by
    rw [hp, hfint, integral_congr_ae hc]
    simp
  rw [hcp] at hc
  have key : ∀ ε : ℝ, 0 < ε → |p - p * p| ≤ 4 * ε := by
    intro ε hε
    obtain ⟨k, D, hD, hBA⟩ := exists_window_symmDiff_lt ν μ hA hε
    set B : Set (X × (ℤ → E)) := Prod.map id (centralWindow k) ⁻¹' D
    have hB : MeasurableSet B := (measurable_id.prodMap (measurable_centralWindow k)) hD
    set m := 2 * k + 1
    obtain ⟨hgm, -⟩ := real_prod_eq_integral μ π hB
    set g : X → ℝ := fun x ↦ π.real (Prod.mk x ⁻¹' B)
    have hg0 : ∀ x, 0 ≤ g x := fun x ↦ measureReal_nonneg
    have hg1 : ∀ x, g x ≤ 1 := fun x ↦ measureReal_le_one
    have hTm := hT.toMeasurePreserving.iterate m
    have hRm := hR.iterate m
    have hbdd : ∀ {u : X → ℝ}, Measurable u → (∀ x, |u x| ≤ 1) → Integrable u μ :=
      fun hu h ↦ Integrable.of_bound hu.aestronglyMeasurable 1 (ae_of_all _ h)
    have habs : ∀ {u : X → ℝ}, Measurable u → Measurable fun x ↦ |u x - p| :=
      fun hu ↦ (hu.sub_const p).norm
    -- the sections of `B` have nearly the probability `p`
    have hgp : ∫ x, |g x - p| ∂μ ≤ ε := by
      obtain ⟨hdm, hdint⟩ := real_prod_eq_integral μ π (hB.symmDiff hA)
      refine le_trans ?_ (hdint ▸ hBA)
      refine integral_mono_ae (hbdd (habs hgm) fun x ↦ ?_)
        (hbdd hdm fun x ↦ ?_) ?_
      · rw [abs_abs, abs_le]
        constructor <;> linarith [hg0 x, hg1 x]
      · rw [abs_of_nonneg measureReal_nonneg]
        exact measureReal_le_one
      · filter_upwards [hc] with x hx
        have hx' : f x = p := hx
        rw [← hx']
        exact abs_measureReal_sub_le_measureReal_symmDiff
          (measurable_prodMk_left hB).nullMeasurableSet
          (measurable_prodMk_left hA).nullMeasurableSet
    -- the sections of `B` and of its preimage are independent
    have hBB : (μ.prod π).real (B ∩ R^[m] ⁻¹' B) = ∫ x, g x * g (T^[m] x) ∂μ := by
      rw [(real_prod_eq_integral μ π (hB.inter (hRm.measurable hB))).2]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      have h1 := real_inter_preimage_seqShift ν k (measurable_prodMk_left (x := x) hD)
        (measurable_prodMk_left (x := T^[m] x) hD)
      have h2 : ∀ q : X × (ℤ → E), R^[m] q = (T^[m] q.1, seqShift^[m] q.2) := fun q ↦ by
        simp only [R, Prod.map_iterate, Prod.map_apply']
      have h3 : Prod.mk x ⁻¹' (B ∩ R^[m] ⁻¹' B) = centralWindow k ⁻¹' (Prod.mk x ⁻¹' D) ∩
          seqShift^[m] ⁻¹' (centralWindow k ⁻¹' (Prod.mk (T^[m] x) ⁻¹' D)) := by
        ext y
        simp only [Set.mem_preimage, Set.mem_inter_iff, h2, B, Prod.map_apply, id]
      simp only
      rw [h3]
      exact h1
    have hgT : ∫ x, |g (T^[m] x) - p| ∂μ ≤ ε := by
      have h1 : AEStronglyMeasurable (fun x ↦ |g x - p|) (μ.map T^[m]) :=
        (habs hgm).aestronglyMeasurable
      have h2 := integral_map hTm.measurable.aemeasurable h1
      rw [hTm.map_eq] at h2
      exact h2 ▸ hgp
    have h1 : |∫ x, g x * g (T^[m] x) ∂μ - p * p| ≤ 2 * ε := by
      have hi1 : Integrable (fun x ↦ |g x - p|) μ := hbdd (habs hgm) fun x ↦ by
        rw [abs_abs, abs_le]
        constructor <;> linarith [hg0 x, hg1 x]
      have hi2 : Integrable (fun x ↦ |g (T^[m] x) - p|) μ :=
        hbdd (habs (hgm.comp hTm.measurable)) fun x ↦ by
          rw [abs_abs, abs_le]
          constructor <;> linarith [hg0 (T^[m] x), hg1 (T^[m] x)]
      have hi3 : Integrable (fun x ↦ g x * g (T^[m] x)) μ :=
        hbdd (hgm.mul (hgm.comp hTm.measurable)) fun x ↦ by
          rw [abs_of_nonneg (mul_nonneg (hg0 _) (hg0 _))]
          exact (mul_le_mul (hg1 _) (hg1 _) (hg0 _) zero_le_one).trans (one_mul 1).le
      have e : ∫ x, g x * g (T^[m] x) ∂μ - p * p = ∫ x, (g x * g (T^[m] x) - p * p) ∂μ := by
        rw [integral_sub hi3 (integrable_const _)]
        simp
      rw [e]
      refine (abs_integral_le_integral_abs).trans ?_
      calc ∫ x, |g x * g (T^[m] x) - p * p| ∂μ
          ≤ ∫ x, (|g x - p| + |g (T^[m] x) - p|) ∂μ := by
            refine integral_mono (hi3.sub (integrable_const _)).abs (hi1.add hi2) fun x ↦ ?_
            simp only
            rw [show g x * g (T^[m] x) - p * p =
              (g x - p) * g (T^[m] x) + p * (g (T^[m] x) - p) by ring]
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul, abs_of_nonneg (hg0 (T^[m] x))]
              exact mul_le_of_le_one_right (abs_nonneg _) (hg1 _)
            · rw [abs_mul, abs_of_nonneg hp0]
              exact mul_le_of_le_one_left (abs_nonneg _) hp1
        _ ≤ 2 * ε := by
            rw [integral_add hi1 hi2]
            linarith
    -- `A` is nearly `B`, and it is invariant
    have hAinv : A ∩ R^[m] ⁻¹' A = A := by
      have : R^[m] ⁻¹' A = A := by
        have h := Set.preimage_iterate_eq (f := R) (n := m)
        rw [h]
        exact Function.iterate_fixed hinv m
      rw [this, Set.inter_self]
    have h2 : |(μ.prod π).real (B ∩ R^[m] ⁻¹' B) - p| ≤ 2 * ε := by
      rw [hp, ← hAinv]
      refine (abs_measureReal_sub_le_measureReal_symmDiff
        (hB.inter (hRm.measurable hB)).nullMeasurableSet
        (hA.inter (hRm.measurable hA)).nullMeasurableSet).trans ?_
      have hsub : (B ∩ R^[m] ⁻¹' B) ∆ (A ∩ R^[m] ⁻¹' A) ⊆ B ∆ A ∪ R^[m] ⁻¹' (B ∆ A) := by
        intro x hx
        simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_union] at hx ⊢
        tauto
      refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
      rw [hRm.measureReal_preimage (hB.symmDiff hA).nullMeasurableSet]
      linarith
    rw [hBB] at h2
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have h0 : p * (1 - p) = 0 := by
    have : p - p * p = 0 := by
      refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      have := key (ε / 4) (by positivity)
      linarith
    linarith
  rw [eventuallyEmptyOrUniv_iff]
  rcases mul_eq_zero.1 h0 with h1 | h1
  · right
    rw [hp, measureReal_eq_zero_iff] at h1
    exact measure_eq_zero_iff_ae_notMem.1 h1
  · left
    have h3 : (μ.prod π).real A = 1 := by linarith
    rw [measureReal_def, ENNReal.toReal_eq_one_iff] at h3
    exact (mem_ae_iff_prob_eq_one hA).2 h3

end InformationTheory
