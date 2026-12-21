module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.Independence.InfinitePi

/-! # Channels acting on the samples independently

A channel on blocks acting on the samples independently, the sample `i` being received through the
kernel `κ₁ i`, and an input law with independent samples of laws `μ i`: the pairs
`(xᵢ, yᵢ)` are independent, of laws `μ i ⊗ₘ κ₁ i`, and the samples received are independent.
Deviations of a sum of independent terms from its mean are bounded by Chebyshev's inequality, and
for identically distributed integrable terms by the law of large numbers.

## Main statements

* `InformationTheory.map_pi_compProd_eq`, `InformationTheory.comp_pi_eq`
* `InformationTheory.ae_pi_section_le`: the sections of a product of likelihood ratios.
* `InformationTheory.pi_sum_le_sub_le`, `InformationTheory.pi_add_le_sum_le`: Chebyshev.
* `InformationTheory.tendsto_pi_sum_lt_zero`: the weak law of large numbers.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal

namespace InformationTheory

variable {ι : Type*} [Fintype ι]

/-- The integral of a product of functions of independent samples is the product of the
integrals. -/
theorem lintegral_pi_prod_eval {Z : Type*} [MeasurableSpace Z] (P : ι → Measure Z)
    [∀ i, IsProbabilityMeasure (P i)] {f : ι → Z → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ z, ∏ i, f i (z i) ∂Measure.pi P = ∏ i, ∫⁻ z, f i z ∂P i := by
  have h := lintegral_prod_eq_prod_lintegral_of_indepFun (μ := Measure.pi P) Finset.univ
    (fun i z ↦ f i (z i)) (iIndepFun_pi (X := f) fun i ↦ (hf i).aemeasurable)
    fun i ↦ (hf i).comp (measurable_pi_apply i)
  rw [h]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← (measurePreserving_eval P i).lintegral_comp (hf i)]

/-- The integral of a product of functions of independent samples over a product of sets is the
product of the integrals over the sets. -/
theorem setLIntegral_pi_prod_eval {Z : Type*} [MeasurableSpace Z] (P : ι → Measure Z)
    [∀ i, IsProbabilityMeasure (P i)] {f : ι → Z → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    {s : ι → Set Z} (hs : ∀ i, MeasurableSet (s i)) :
    ∫⁻ z in Set.univ.pi s, ∏ i, f i (z i) ∂Measure.pi P = ∏ i, ∫⁻ z in s i, f i z ∂P i := by
  rw [← lintegral_indicator (.univ_pi hs)]
  have h : (Set.univ.pi s).indicator (fun z ↦ ∏ i, f i (z i)) =
      fun z ↦ ∏ i, (s i).indicator (f i) (z i) := by
    funext z
    by_cases hz : z ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hz]
      exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hz i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hz]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hz
      obtain ⟨i, hi⟩ := hz
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [h, lintegral_pi_prod_eval P fun i ↦ (hf i).indicator (hs i)]
  exact Finset.prod_congr rfl fun i _ ↦ lintegral_indicator (hs i) _

/-- A product of laws with densities has the product of the densities. -/
theorem pi_withDensity_eq {Z : Type*} [MeasurableSpace Z] (P : ι → Measure Z)
    [∀ i, IsProbabilityMeasure (P i)] {f : ι → Z → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    [∀ i, SigmaFinite ((P i).withDensity (f i))] :
    Measure.pi (fun i ↦ (P i).withDensity (f i)) =
      (Measure.pi P).withDensity fun z ↦ ∏ i, f i (z i) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [withDensity_apply _ (.univ_pi hs), setLIntegral_pi_prod_eval P hf hs]
  exact Finset.prod_congr rfl fun i _ ↦ (withDensity_apply _ (hs i)).symm

section Channel

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : ι → Measure X)
  [∀ i, IsProbabilityMeasure (μ i)] (κ₁ : ι → Kernel X Y) [∀ i, IsMarkovKernel (κ₁ i)]
  {κ : Kernel (ι → X) (ι → Y)} [IsMarkovKernel κ]

/-- The pairs of samples sent and received are independent. -/
theorem map_pi_compProd_eq (hκ : ∀ x, κ x = Measure.pi fun i ↦ κ₁ i (x i)) :
    Measure.pi μ ⊗ₘ κ =
      (Measure.pi fun i ↦ μ i ⊗ₘ κ₁ i).map fun z ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2) := by
  set e : (ι → X) × (ι → Y) → ι → X × Y := fun p i ↦ (p.1 i, p.2 i) with he
  have hem : Measurable e := by fun_prop
  have h1 : (Measure.pi fun i ↦ μ i ⊗ₘ κ₁ i) = (Measure.pi μ ⊗ₘ κ).map e := by
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply hem (.univ_pi hs), Measure.compProd_apply (hem (.univ_pi hs))]
    have h2 : ∀ x : ι → X, κ x (Prod.mk x ⁻¹' (e ⁻¹' Set.univ.pi s)) =
        ∏ i, κ₁ i (x i) (Prod.mk (x i) ⁻¹' s i) := by
      intro x
      rw [hκ, ← Measure.pi_pi]
      congr 1
    simp only [h2]
    simp only [Measure.compProd_apply (hs _)]
    exact lintegral_pi_prod_eval μ (f := fun i x ↦ κ₁ i x (Prod.mk x ⁻¹' s i))
      fun i ↦ Kernel.measurable_kernel_prodMk_left (hs i)
  rw [h1, Measure.map_map (by fun_prop) hem]
  exact Measure.map_id.symm

/-- The samples received are independent. -/
theorem comp_pi_eq (hκ : ∀ x, κ x = Measure.pi fun i ↦ κ₁ i (x i)) :
    κ ∘ₘ Measure.pi μ = Measure.pi fun i ↦ κ₁ i ∘ₘ μ i := by
  rw [← Measure.snd_compProd, map_pi_compProd_eq μ κ₁ hκ, Measure.snd,
    Measure.map_map measurable_snd (by fun_prop)]
  have h := Measure.pi_map_pi (μ := fun i ↦ μ i ⊗ₘ κ₁ i) (f := fun _ ↦ Prod.snd)
    fun i ↦ measurable_snd.aemeasurable
  simp only [← Measure.snd_compProd]
  exact h

/-- If the functions `ρ i` have integral at most `1` under `q i`, the probability that
`∏ᵢ ρ i (yᵢ)` is at least `exp γ` is at most `exp (-γ)` under the product law. -/
theorem pi_prod_ge_le (q : ι → Measure Y) [∀ i, IsProbabilityMeasure (q i)]
    {ρ : ι → Y → ℝ≥0∞} (hρ : ∀ i, Measurable (ρ i)) (h1 : ∀ i, ∫⁻ y, ρ i y ∂q i ≤ 1) (γ : ℝ) :
    Measure.pi q {y | ENNReal.ofReal (exp γ) ≤ ∏ i, ρ i (y i)} ≤ ENNReal.ofReal (exp (-γ)) := by
  have h3 : ∫⁻ y, ∏ i, ρ i (y i) ∂Measure.pi q ≤ 1 := by
    rw [lintegral_pi_prod_eval q hρ]
    exact Finset.prod_le_one fun i _ ↦ h1 i
  have hm : Measurable fun y : ι → Y ↦ ∏ i, ρ i (y i) :=
    Finset.measurable_prod _ fun i _ ↦ (hρ i).comp (measurable_pi_apply i)
  have h4 := mul_meas_ge_le_lintegral₀ (μ := Measure.pi q) hm.aemeasurable (ENNReal.ofReal (exp γ))
  calc _ = ENNReal.ofReal (exp (-γ)) * (ENNReal.ofReal (exp γ) *
          Measure.pi q {y | ENNReal.ofReal (exp γ) ≤ ∏ i, ρ i (y i)}) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; simp
    _ ≤ ENNReal.ofReal (exp (-γ)) * 1 := by gcongr; exact h4.trans h3
    _ = _ := mul_one _

/-- If the functions `r i (x, ·)` have integral at most `1` under `q i`, for almost every `x`, the
probability that `∏ᵢ r i (xᵢ, yᵢ)` is at least `exp γ` is at most `exp (-γ)` under the product law,
for almost every `x`. -/
theorem ae_pi_section_le (q : ι → Measure Y) [∀ i, IsProbabilityMeasure (q i)]
    {r : ι → X × Y → ℝ≥0∞} (hr : ∀ i, Measurable (r i))
    (h1 : ∀ i, ∀ᵐ x ∂μ i, ∫⁻ y, r i (x, y) ∂q i ≤ 1) (γ : ℝ) :
    ∀ᵐ x ∂Measure.pi μ, Measure.pi q {y | ENNReal.ofReal (exp γ) ≤ ∏ i, r i (x i, y i)} ≤
      ENNReal.ofReal (exp (-γ)) := by
  have h2 : ∀ᵐ x ∂Measure.pi μ, ∀ i, ∫⁻ y, r i (x i, y) ∂q i ≤ 1 :=
    eventually_all.2 fun i ↦ (Measure.quasiMeasurePreserving_eval μ i).ae (h1 i)
  filter_upwards [h2] with x hx
  exact pi_prod_ge_le q (ρ := fun i y ↦ r i (x i, y))
    (fun i ↦ (hr i).comp measurable_prodMk_left) hx γ

end Channel

section Chebyshev

variable {Z : Type*} [MeasurableSpace Z] (P : ι → Measure Z) [∀ i, IsProbabilityMeasure (P i)]
  {L : ι → Z → ℝ} (hL : ∀ i, MemLp (L i) 2 (P i))

include hL in
private theorem pi_abs_sum_sub_le {V t : ℝ} (hV : ∑ i, Var[L i; P i] ≤ V) (ht : 0 < t) :
    Measure.pi P {z | t ≤ |∑ i, L i (z i) - ∑ i, ∫ z, L i z ∂P i|} ≤
      ENNReal.ofReal (V / t ^ 2) := by
  have hmem : MemLp (∑ i, fun z : ι → Z ↦ L i (z i)) 2 (Measure.pi P) :=
    memLp_finsetSum' _ fun i _ ↦ (hL i).comp_measurePreserving (measurePreserving_eval P i)
  have h := meas_ge_le_variance_div_sq hmem ht
  rw [variance_sum_pi hL] at h
  have hmean : ∫ z, (∑ i, fun z : ι → Z ↦ L i (z i)) z ∂Measure.pi P =
      ∑ i, ∫ z, L i z ∂P i := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum (f := fun i (z : ι → Z) ↦ L i (z i)) _ fun i _ ↦
      (((hL i).comp_measurePreserving (measurePreserving_eval P i)).integrable one_le_two)]
    exact Finset.sum_congr rfl fun i _ ↦ integral_comp_eval (hL i).aestronglyMeasurable
  rw [hmean] at h
  simp only [Finset.sum_apply] at h
  exact h.trans (ENNReal.ofReal_le_ofReal (by gcongr))

include hL in
/-- Chebyshev's inequality for a sum of independent terms, below the mean. -/
theorem pi_sum_le_sub_le {V t m : ℝ} (hV : ∑ i, Var[L i; P i] ≤ V) (ht : 0 < t)
    (hm : m ≤ ∑ i, ∫ z, L i z ∂P i) :
    Measure.pi P {z | ∑ i, L i (z i) ≤ m - t} ≤ ENNReal.ofReal (V / t ^ 2) := by
  refine (measure_mono fun z hz ↦ ?_).trans (pi_abs_sum_sub_le P hL hV ht)
  have hz' : ∑ i, L i (z i) ≤ m - t := hz
  change t ≤ |_|
  exact le_abs.2 (Or.inr (by linarith))

include hL in
/-- Chebyshev's inequality for a sum of independent terms, above the mean. -/
theorem pi_add_le_sum_le {V t m : ℝ} (hV : ∑ i, Var[L i; P i] ≤ V) (ht : 0 < t)
    (hm : ∑ i, ∫ z, L i z ∂P i ≤ m) :
    Measure.pi P {z | m + t ≤ ∑ i, L i (z i)} ≤ ENNReal.ofReal (V / t ^ 2) := by
  refine (measure_mono fun z hz ↦ ?_).trans (pi_abs_sum_sub_le P hL hV ht)
  have hz' : m + t ≤ ∑ i, L i (z i) := hz
  change t ≤ |_|
  exact le_abs.2 (Or.inl (by linarith))

/-- The bound of Chebyshev's inequality for a deviation proportional to the number of terms tends
to `0`. -/
theorem tendsto_natCast_mul_div_sq (K : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ n * K / (n * δ) ^ 2) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ ↦ K / δ ^ 2 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

end Chebyshev

section LargeNumbers

variable {Z : Type*} [MeasurableSpace Z]

/-- The weak law of large numbers: the mean of `n` independent integrable terms of the same law
and of mean above `m` is below `m` with probability tending to `0`. -/
theorem tendsto_pi_sum_lt_zero (P : Measure Z) [IsProbabilityMeasure P] {L : Z → ℝ}
    (hLm : Measurable L) (hL : Integrable L P) {m : ℝ} (hm : m < ∫ z, L z ∂P) :
    Tendsto (fun n : ℕ ↦ Measure.pi (fun _ : Fin n ↦ P) {z | ∑ i, L (z i) < m * n}) atTop
      (𝓝 0) := by
  set Q : Measure (ℕ → Z) := Measure.infinitePi fun _ ↦ P with hQ
  have hev : ∀ i : ℕ, MeasurePreserving (fun ω : ℕ → Z ↦ ω i) Q P := fun i ↦
    measurePreserving_eval_infinitePi (fun _ ↦ P) i
  have hident : ∀ i, IdentDistrib (fun ω : ℕ → Z ↦ L (ω i)) (fun ω ↦ L (ω 0)) Q Q := fun i ↦
    ⟨(hLm.comp (measurable_pi_apply i)).aemeasurable,
      (hLm.comp (measurable_pi_apply 0)).aemeasurable, by
      have h : ∀ i, Q.map (fun ω : ℕ → Z ↦ L (ω i)) = P.map L := fun i ↦ by
        rw [← (hev i).map_eq, Measure.map_map hLm (measurable_pi_apply i)]; rfl
      rw [h, h]⟩
  have hind : iIndepFun (fun (i : ℕ) (ω : ℕ → Z) ↦ L (ω i)) Q :=
    iIndepFun_infinitePi (X := fun _ ↦ L) fun _ ↦ hLm
  have hlln := strong_law_ae_real (fun (i : ℕ) (ω : ℕ → Z) ↦ L (ω i))
    ((hev 0).integrable_comp_of_integrable hL) (fun i j hij ↦ hind.indepFun hij) hident
  have hmean : ∫ ω, L (ω 0) ∂Q = ∫ z, L z ∂P := by
    rw [← (hev 0).map_eq, integral_map (measurable_pi_apply 0).aemeasurable
      hLm.aestronglyMeasurable]
  rw [hmean] at hlln
  have hsm : ∀ n : ℕ, Measurable fun ω : ℕ → Z ↦ (∑ i ∈ Finset.range n, L (ω i)) / n := fun n ↦
    (Finset.measurable_sum _ fun i _ ↦ hLm.comp (measurable_pi_apply i)).div_const _
  have hmeas := tendstoInMeasure_of_tendsto_ae (fun n ↦ (hsm n).aestronglyMeasurable) hlln
  have hε : 0 < ENNReal.ofReal ((∫ z, L z ∂P) - m) := ENNReal.ofReal_pos.2 (sub_pos.2 hm)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hmeas _ hε)
    (fun _ ↦ zero_le) fun n ↦ ?_
  have hproj : Q.map (fun (ω : ℕ → Z) (i : Fin n) ↦ ω i) = Measure.pi fun _ : Fin n ↦ P := by
    have h1 : iIndepFun (fun (i : ℕ) (ω : ℕ → Z) ↦ ω i) Q :=
      iIndepFun_infinitePi (X := fun _ ↦ id) fun _ ↦ measurable_id
    have h2 := (iIndepFun_iff_map_fun_eq_pi_map
      (fun i : Fin n ↦ (measurable_pi_apply (i : ℕ)).aemeasurable)).1
      (h1.precomp (g := fun i : Fin n ↦ (i : ℕ)) Fin.val_injective)
    rw [show (fun (ω : ℕ → Z) (i : Fin n) ↦ ω i) = fun ω i ↦ ω (i : ℕ) from rfl]
    refine h2.trans ?_
    congr 1
    funext i
    exact (hev i).map_eq
  have hset : MeasurableSet {z : Fin n → Z | ∑ i, L (z i) < m * n} :=
    measurableSet_lt (Finset.measurable_sum _ fun i _ ↦ hLm.comp (measurable_pi_apply i))
      measurable_const
  change Measure.pi (fun _ : Fin n ↦ P) {z | ∑ i, L (z i) < m * n} ≤ _
  rw [← hproj, Measure.map_apply (by fun_prop) hset]
  refine measure_mono fun ω hω ↦ ?_
  have hω' : ∑ i : Fin n, L (ω i) < m * n := hω
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ L (ω i))] at hω'
  have hn : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp at hω'
    · exact_mod_cast h
  have h3 : (∑ i ∈ Finset.range n, L (ω i)) / n < m := (div_lt_iff₀ hn).2 hω'
  change ENNReal.ofReal _ ≤ edist _ _
  rw [edist_dist, Real.dist_eq]
  refine ENNReal.ofReal_le_ofReal (le_abs.2 (Or.inr ?_))
  linarith

end LargeNumbers

end InformationTheory
