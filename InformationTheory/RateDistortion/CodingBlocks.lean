module

public import InformationTheory.Ensembles.MeanErgodic
public import InformationTheory.Ensembles.Mixing
public import InformationTheory.Ensembles.Samples
public import Mathlib.Dynamics.Ergodic.Function

/-! # Blocks of a stationary ergodic source in every phase

The blocks of `n` samples of a stationary ergodic source that follow one another are stationary, but
their shift, which is the shift by `n` samples, need not be ergodic: the averages of a function `φ`
of a block along the blocks that start at the times `s + l n`, `l = 0, 1, …`, converge to a limit
that depends on the phase `s` and on the realization. The mean of these limits over the phases
`s = 0, …, n - 1` is invariant under the shift by one sample, hence constant.

A long message is therefore divided into `n` parts of `n (K + 1)` samples, and the part `s` into `K`
blocks of `n` samples with the phase `s`: the block `(s, l)` starts at the time
`blockStart n K (s, l) = s n (K + 1) + s + l n`. The average of `φ` over all these blocks converges
in `L¹` to the average of `φ` over the source (`tendsto_integral_abs_blockAverage_sub`), for the
same division of the message for all the functions `φ`. This replaces the decomposition of the
source into the ergodic components of the shift by `n` samples (Nedoma 1963; Gallager 1968, Section
9.8; Berger 1971).

## Main definitions

* `InformationTheory.blockStart`

## Main statements

* `InformationTheory.blockStart_add_lt`, `InformationTheory.blockStart_add_injective`: the blocks
  are disjoint.
* `InformationTheory.tendsto_integral_abs_blockAverage_sub`
* `InformationTheory.isErgodicSequence_infinitePi`,
  `InformationTheory.map_sampleBlock_infinitePi`: independent samples.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace InformationTheory

/-- The start of the block `l` of `n` samples in the part `s` of the message, of `n (K + 1)`
samples, the first `s` of which are skipped. -/
def blockStart (n K : ℕ) (a : Fin n × Fin K) : ℕ :=
  a.1 * (n * (K + 1)) + (a.1 + n * a.2)

private theorem blockStart_offset_lt {n K : ℕ} (a : Fin n × Fin K) (j : Fin n) :
    a.1 + n * a.2 + (j : ℕ) < n * (K + 1) := by
  have h1 := a.1.isLt
  have h2 := j.isLt
  have h3 : n * (a.2 + 1) ≤ n * K := Nat.mul_le_mul_left n a.2.isLt
  nlinarith

theorem blockStart_add_lt {n K : ℕ} (a : Fin n × Fin K) (j : Fin n) :
    blockStart n K a + j < n * (n * (K + 1)) := by
  have h1 := blockStart_offset_lt a j
  have h2 : (a.1 + 1) * (n * (K + 1)) ≤ n * (n * (K + 1)) := Nat.mul_le_mul_right _ a.1.isLt
  unfold blockStart
  linarith

/-- The blocks are disjoint. -/
theorem blockStart_add_injective (n K : ℕ) :
    Function.Injective fun z : (Fin n × Fin K) × Fin n ↦ blockStart n K z.1 + (z.2 : ℕ) := by
  rintro ⟨a, j⟩ ⟨a', j'⟩ h
  have hn : 0 < n := a.1.pos
  have hd : ∀ (a : Fin n × Fin K) (j : Fin n),
      (blockStart n K a + (j : ℕ)) / (n * (K + 1)) = a.1 ∧
        (blockStart n K a + (j : ℕ)) % (n * (K + 1)) = a.1 + n * a.2 + (j : ℕ) := fun a j ↦ by
    have h1 := blockStart_offset_lt a j
    have e : blockStart n K a + (j : ℕ) =
        a.1 + n * a.2 + (j : ℕ) + (n * (K + 1)) * a.1 := by
      unfold blockStart; ring
    rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left,
      Nat.div_eq_of_lt h1, Nat.mod_eq_of_lt h1]
    simp
  simp only at h
  have h1 := (hd a j).1
  have h2 := (hd a j).2
  rw [h, (hd a' j').1] at h1
  rw [h, (hd a' j').2] at h2
  have h3 : n * a'.2 + (j' : ℕ) = n * a.2 + (j : ℕ) := by omega
  have h4 : (a'.2 : ℕ) = a.2 := by
    have := congrArg (· / n) h3
    simpa [Nat.mul_add_div hn, Nat.div_eq_of_lt j'.isLt, Nat.div_eq_of_lt j.isLt] using this
  have h5 : (j' : ℕ) = j := by rw [h4] at h3; omega
  ext <;> simp [h1, h4, h5]

section Ergodic

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω}

/-- For an ergodic `T`, the average of an integrable function along the blocks converges in `L¹` to
its integral. -/
private theorem tendsto_integral_abs_sum_blockStart (hT : Ergodic T μ) {n : ℕ} (hn : 0 < n)
    {ψ : Ω → ℝ} (hψ : Integrable ψ μ) :
    Tendsto (fun K : ℕ ↦ ∫ x, |(∑ a : Fin n × Fin K, ψ (T^[blockStart n K a] x)) / (n * K) -
      ∫ x, ψ x ∂μ| ∂μ) atTop (𝓝 0) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hTp : MeasurePreserving T μ μ := hT.toMeasurePreserving
  obtain ⟨g, hg, hgT, hlim⟩ := exists_tendsto_orbitAverage (hTp.iterate n) hψ
  have hA := integrable_orbitAverage (hTp.iterate n) hψ
  -- the limit is invariant under the powers of the shift by `n`
  have hgm : ∀ m : ℕ, (fun x ↦ g (T^[n * m] x)) =ᵐ[μ] g := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := (hTp.iterate (n * m)).quasiMeasurePreserving.ae hgT
      filter_upwards [ih, h1] with x h2 h3
      rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, h3, h2]
  -- the sum of the limits over the phases is constant
  let h : Ω → ℝ := fun x ↦ ∑ s ∈ Finset.range n, g (T^[s] x)
  have hgi : ∀ s, Integrable (fun x ↦ g (T^[s] x)) μ := fun s ↦
    (hTp.iterate s).integrable_comp_of_integrable hg
  have hhi : Integrable h μ := integrable_finsetSum _ fun s _ ↦ hgi s
  have hhT : h ∘ T =ᵐ[μ] h := by
    filter_upwards [hgT] with x hx
    have h1 := Finset.sum_range_succ (fun s ↦ g (T^[s] x)) n
    rw [Finset.sum_range_succ'] at h1
    simp only [h, Function.comp_apply, ← Function.iterate_succ_apply]
    simp only [Function.iterate_zero, id] at h1
    linarith
  obtain ⟨c, hc⟩ := hT.ae_eq_const_of_ae_eq_comp₀ hhi.1.aemeasurable.nullMeasurable hhT
  have hgψ : ∫ x, g x ∂μ = ∫ x, ψ x ∂μ := by
    have h1 : Tendsto (fun K : ℕ ↦ ∫ x, orbitAverage T^[n] ψ K x ∂μ) atTop
        (𝓝 (∫ x, g x ∂μ)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun K ↦ ?_) hlim)
      rw [← integral_sub (hA K) hg]
      exact norm_integral_le_integral_norm _
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with K hK
    exact (integral_orbitAverage (hTp.iterate n) hψ hK).symm
  have hcψ : c = n * ∫ x, ψ x ∂μ := by
    have h1 : ∫ x, h x ∂μ = c := by
      rw [integral_congr_ae hc]; simp
    rw [← h1, integral_finsetSum _ fun s _ ↦ hgi s, ← hgψ, Finset.sum_congr rfl fun s _ ↦
      integral_comp_of_preserving (hTp.iterate s) hg.aestronglyMeasurable]
    simp
  refine squeeze_zero' (Eventually.of_forall fun K ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with K hK
  have hK' : (0 : ℝ) < K := Nat.cast_pos.2 hK
  let D : Ω → ℝ := fun x ↦ |orbitAverage T^[n] ψ K x - g x|
  have hD : Integrable D μ := ((hA K).sub hg).abs
  let p : Fin n → ℕ := fun s ↦ s * (n * (K + 1)) + s
  have hDi : ∀ s, Integrable (fun x ↦ D (T^[p s] x)) μ := fun s ↦
    (hTp.iterate _).integrable_comp_of_integrable hD
  have hsum : ∀ x, ∑ a : Fin n × Fin K, ψ (T^[blockStart n K a] x) =
      K * ∑ s, orbitAverage T^[n] ψ K (T^[p s] x) := fun x ↦ by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [orbitAverage, ← mul_assoc, mul_inv_cancel₀ hK'.ne', one_mul, Finset.sum_range]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Function.iterate_mul, ← Function.iterate_add_apply]
    congr 2
    simp only [blockStart, p]
    ring
  have hpg : ∀ᵐ x ∂μ, ∀ s : Fin n, g (T^[p s] x) = g (T^[s] x) := by
    refine ae_all_iff.2 fun s ↦ ?_
    filter_upwards [(hTp.iterate s).quasiMeasurePreserving.ae (hgm (s * (K + 1)))] with x hx
    rw [← hx, ← Function.iterate_add_apply]
    congr 2
    simp only [p]
    ring
  calc ∫ x, |(∑ a : Fin n × Fin K, ψ (T^[blockStart n K a] x)) / (n * K) - ∫ x, ψ x ∂μ| ∂μ
      ≤ ∫ x, (n : ℝ)⁻¹ * ∑ s, D (T^[p s] x) ∂μ := by
        have hsi : Integrable (fun x ↦
            (∑ a : Fin n × Fin K, ψ (T^[blockStart n K a] x)) / (n * K)) μ :=
          (integrable_finsetSum _ fun a _ ↦
            (hTp.iterate _).integrable_comp_of_integrable hψ).div_const _
        refine integral_mono_ae (hsi.sub (integrable_const _)).abs
          ((integrable_finsetSum _ fun s _ ↦ hDi s).const_mul _) ?_
        filter_upwards [hpg, hc] with x h1 h2
        have h3 : ∫ x, ψ x ∂μ = (n : ℝ)⁻¹ * ∑ s : Fin n, g (T^[p s] x) := by
          have h4 : ∑ s : Fin n, g (T^[p s] x) = c := by
            rw [Finset.sum_congr rfl fun s _ ↦ h1 s, ← Finset.sum_range fun s ↦ g (T^[s] x)]
            exact h2
          rw [h4, hcψ, inv_mul_cancel_left₀ hn'.ne']
        rw [hsum, h3, mul_comm (n : ℝ), mul_div_mul_left _ _ hK'.ne', div_eq_inv_mul, ← mul_sub,
          ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.2 hn')]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_pos.2 hn').le
    _ = ∫ x, D x ∂μ := by
        rw [integral_const_mul, integral_finsetSum _ fun s _ ↦ hDi s, Finset.sum_congr rfl
          fun s _ ↦ integral_comp_of_preserving (hTp.iterate (p s)) hD.aestronglyMeasurable]
        simp [hn'.ne']

end Ergodic

variable {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
  {X : ℤ → Ω → ℝ}

/-- For a stationary ergodic source, the average of an integrable function of `n` samples over the
blocks of a long message, taken in every phase, converges in `L¹` to its average over the
source. -/
theorem tendsto_integral_abs_blockAverage_sub (hX : ∀ k, Measurable (X k))
    (herg : IsErgodicSequence X prob) {n : ℕ} (hn : 0 < n) {φ : (Fin n → ℝ) → ℝ}
    (hφ : Measurable φ) (hφi : Integrable φ (prob.map (sampleBlock X n))) :
    Tendsto (fun K : ℕ ↦ ∫ ω, |(∑ a : Fin n × Fin K,
      φ fun j ↦ X ((blockStart n K a + (j : ℕ) : ℕ) : ℤ) ω) / (n * K) -
        ∫ x, φ x ∂(prob.map (sampleBlock X n))| ∂prob) atTop (𝓝 0) := by
  have hm0 : Measurable fun ω (k : ℤ) ↦ X k ω := Measurable.of_eval fun k ↦ hX _
  have hp0 : MeasurePreserving (fun ω (k : ℤ) ↦ X k ω) prob (sampleLaw X prob) := ⟨hm0, rfl⟩
  have : IsProbabilityMeasure (sampleLaw X prob) :=
    (Measure.isProbabilityMeasure_map_iff hm0.aemeasurable).2 inferInstance
  let ψ : (ℤ → ℝ) → ℝ := fun x ↦ φ fun j : Fin n ↦ x ((j : ℕ) : ℤ)
  have hr : Measurable fun (x : ℤ → ℝ) (j : Fin n) ↦ x ((j : ℕ) : ℤ) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply _
  have hrp : MeasurePreserving (fun (x : ℤ → ℝ) (j : Fin n) ↦ x ((j : ℕ) : ℤ))
      (sampleLaw X prob) (prob.map (sampleBlock X n)) := by
    refine ⟨hr, ?_⟩
    rw [sampleLaw, Measure.map_map hr hm0]
    rfl
  have hψ : Integrable ψ (sampleLaw X prob) := hrp.integrable_comp_of_integrable hφi
  have hψm : Measurable ψ := hφ.comp hr
  have h := tendsto_integral_abs_sum_blockStart herg hn hψ
  have e1 : ∫ x, ψ x ∂(sampleLaw X prob) = ∫ x, φ x ∂(prob.map (sampleBlock X n)) :=
    integral_comp_of_preserving hrp hφi.1
  refine h.congr fun K ↦ ?_
  rw [e1]
  have hm : Measurable fun x ↦ |(∑ a : Fin n × Fin K, ψ (sampleShift^[blockStart n K a] x)) /
      (n * K) - ∫ x, φ x ∂(prob.map (sampleBlock X n))| :=
    continuous_abs.measurable.comp (((Finset.measurable_sum _ fun a _ ↦
      hψm.comp (measurable_sampleShift.iterate _)).div_const _).sub_const _)
  rw [← integral_comp_of_preserving hp0 hm.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp only [ψ, iterate_sampleShift]
  congr 4
  funext a
  congr 1
  ext j
  congr 1
  push_cast
  ring

section Independent

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

private theorem iIndepFun_eval_infinitePi :
    iIndepFun (fun (k : ℤ) (x : ℤ → ℝ) ↦ x k) (Measure.infinitePi fun _ : ℤ ↦ ν) :=
  iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id

/-- The sequence of independent samples of the same law is ergodic. -/
theorem isErgodicSequence_infinitePi :
    IsErgodicSequence (fun (k : ℤ) (x : ℤ → ℝ) ↦ x k) (Measure.infinitePi fun _ : ℤ ↦ ν) := by
  have e : sampleLaw (fun (k : ℤ) (x : ℤ → ℝ) ↦ x k) (Measure.infinitePi fun _ : ℤ ↦ ν) =
      Measure.infinitePi fun _ : ℤ ↦ ν := Measure.map_id
  rw [IsErgodicSequence, e]
  have h1 : iIndepFun (fun (k : ℤ) (x : ℤ → ℝ) ↦ x (k + 1)) (Measure.infinitePi fun _ : ℤ ↦ ν) :=
    (iIndepFun_eval_infinitePi ν).precomp (g := fun k : ℤ ↦ k + 1) (add_left_injective 1)
  have h2 : MeasurePreserving sampleShift (Measure.infinitePi fun _ : ℤ ↦ ν)
      (Measure.infinitePi fun _ : ℤ ↦ ν) := by
    refine ⟨measurable_sampleShift, ?_⟩
    have h3 := (iIndepFun_iff_map_fun_eq_infinitePi_map fun k ↦ measurable_pi_apply _).1 h1
    refine h3.trans ?_
    congr 1
    ext1 k
    exact Measure.infinitePi_map_eval _ _
  refine ⟨h2, ⟨fun A hA hinv ↦ ?_⟩⟩
  obtain ⟨B, -, hB, hBA⟩ := hA.exists_measurable_superset_ae_eq
  have hinvB : sampleShift ⁻¹' B =ᵐ[Measure.infinitePi fun _ : ℤ ↦ ν] B :=
    ((h2.quasiMeasurePreserving.preimage_ae_eq hBA).trans hinv).trans hBA.symm
  rcases measure_eq_zero_or_one_of_iid_shift ν hB hinvB with h4 | h4
  · exact Filter.eventuallyEmptyOrUniv_iff'.2 (Or.inl (hBA.symm.trans (ae_eq_empty.2 h4)))
  · exact Filter.eventuallyEmptyOrUniv_iff'.2 (Or.inr
      (hBA.symm.trans (ae_eq_univ.2 ((prob_compl_eq_zero_iff hB).2 h4))))

/-- The blocks of independent samples of the same law have the product law. -/
theorem map_sampleBlock_infinitePi (n : ℕ) :
    (Measure.infinitePi fun _ : ℤ ↦ ν).map (sampleBlock (fun (k : ℤ) (x : ℤ → ℝ) ↦ x k) n) =
      Measure.pi fun _ : Fin n ↦ ν := by
  have h1 := (iIndepFun_eval_infinitePi ν).precomp (g := fun i : Fin n ↦ ((i : ℕ) : ℤ))
    fun i j h ↦ Fin.ext (Int.ofNat_injective h)
  have h2 := (iIndepFun_iff_map_fun_eq_pi_map
    fun i ↦ (measurable_pi_apply _).aemeasurable).1 h1
  refine h2.trans ?_
  congr 1
  ext1 i
  exact Measure.infinitePi_map_eval _ _

end Independent

end InformationTheory
