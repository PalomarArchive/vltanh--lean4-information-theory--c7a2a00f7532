module

public import InformationTheory.ContinuousChannel.Basic
public import InformationTheory.Ensembles.Samples
public import InformationTheory.EntropyPower.GaussianMixture
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio

/-! # The rate of signals made of blocks, in white Gaussian noise

Independent letters `x₁, …, x_q` are encoded into a signal of `n` samples, on which white Gaussian
noise acts. The samples of the block `b` are `v(x_b) + R_b(x)`, where the interference `R_b(x)`
depends on the other letters only. The rate of transmission is then at least the sum over the
blocks of the entropy gained from the signal `v(x_b)` alone, `H(v(x_b) + z) - H(z)`, less the energy
of the interference over `2N` (`le_mutualInfoMeasure_blocks`).

Proof: the rate is a divergence `D(P ‖ Q)`, and `D(P ‖ Q) ≥ E_P log f` for every positive `f` with
`E_Q f ≤ 1` (the variational inequality of Donsker and Varadhan, `ofReal_integral_le_klDiv`). For
`f` take the product over the blocks of the ratio of the density of the received block given its
letter to the density of the received block, computed as if there were no interference.

## Main statements

* `InformationTheory.ofReal_integral_le_klDiv`
* `InformationTheory.whiteNoise_eq_withDensity`, `InformationTheory.map_comp_whiteNoise`
* `InformationTheory.map_add_whiteNoise_eq_withDensity`
* `InformationTheory.le_mutualInfoMeasure_blocks`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal

namespace InformationTheory

/-- **The variational inequality for the divergence** (Donsker and Varadhan): if `E_Q e^g ≤ 1`, then
`E_P g ≤ D(P ‖ Q)`. -/
theorem ofReal_integral_le_klDiv {α : Type*} [MeasurableSpace α] {P Q : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {g : α → ℝ} (hg : Measurable g)
    (hgP : Integrable g P) (hgQ : ∫⁻ x, ENNReal.ofReal (exp (g x)) ∂Q ≤ 1) :
    ENNReal.ofReal (∫ x, g x ∂P) ≤ klDiv P Q := by
  by_cases h : klDiv P Q = ⊤
  · rw [h]; exact le_top
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.1 h
  have he : Integrable (fun x ↦ exp (g x)) Q := by
    refine ⟨hg.exp.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ (exp_pos _).le)]
    exact hgQ.trans_lt ENNReal.one_lt_top
  have he1 : ∫ x, exp (g x) ∂Q ≤ 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ (exp_pos _).le)
      hg.exp.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hgQ)
  have := isProbabilityMeasure_tilted he
  have h1 := integral_llr_add_sub_measure_univ_nonneg (hac.trans (absolutelyContinuous_tilted he))
    (integrable_llr_tilted_right hac hgP hint he)
  rw [integral_llr_tilted_right hac hgP he hint] at h1
  simp only [probReal_univ, add_sub_cancel_right] at h1
  have h2 : log (∫ x, exp (g x) ∂Q) ≤ 0 :=
    log_nonpos (integral_nonneg fun x ↦ (exp_pos _).le) he1
  rw [klDiv_of_ac_of_integrable hac hint]
  simp only [probReal_univ, add_sub_cancel_right]
  exact ENNReal.ofReal_le_ofReal (by linarith)

section Noise

variable {n t : ℕ} {N : ℝ}

theorem whiteNoise_eq_withDensity (n : ℕ) (hN : 0 < N) :
    whiteNoise n N = volume.withDensity fun x ↦ ENNReal.ofReal (whiteNoiseDensity N x) := by
  have hv : N.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hN).ne'
  have h : gaussianReal 0 N.toNNReal =
      volume.withDensity fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 N.toNNReal x) := by
    rw [gaussianReal_of_var_ne_zero 0 hv]; rfl
  unfold whiteNoise
  rw [h]
  exact pi_withDensity_ofReal n (gaussianPDFReal_nonneg _ _) (integrable_gaussianPDFReal _ _)

/-- The samples of white noise at distinct places form white noise. -/
theorem map_comp_whiteNoise {e : Fin t → Fin n} (he : Function.Injective e) (N : ℝ) :
    (whiteNoise n N).map (fun z i ↦ z (e i)) = whiteNoise t N := by
  classical
  symm
  unfold whiteNoise
  refine Measure.pi_eq fun s hs ↦ ?_
  have hm : Measurable fun (z : Fin n → ℝ) (i : Fin t) ↦ z (e i) := by fun_prop
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  set s' : Fin n → Set ℝ := fun j ↦ if h : ∃ i, e i = j then s h.choose else Set.univ with hs'
  have h1 : ∀ i, s' (e i) = s i := fun i ↦ by
    have h : ∃ i', e i' = e i := ⟨i, rfl⟩
    simp only [hs', dite_eq_left h, he h.choose_spec]
  have h2 : (fun (z : Fin n → ℝ) (i : Fin t) ↦ z (e i)) ⁻¹' (Set.univ.pi s) = Set.univ.pi s' := by
    ext z
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    refine ⟨fun h j ↦ ?_, fun h i ↦ h1 i ▸ h (e i)⟩
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [h1]; exact h i
    · simp only [hs', dite_eq_right hj, Set.mem_univ]
  rw [h2, Measure.pi_pi]
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image e)) fun j _ hj ↦ by
    have hj' : ¬∃ i, e i = j := fun ⟨i, hi⟩ ↦ hj (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)
    simp only [hs', dite_eq_right hj', measure_univ]]
  rw [Finset.prod_image fun a _ b _ h ↦ he h]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [h1]

private theorem integrable_noise_sub {A : Type*} [MeasurableSpace A] {β : Measure A}
    [IsProbabilityMeasure β] (hN : 0 < N) {v : A → Fin t → ℝ} (hv : Measurable v)
    (u : Fin t → ℝ) : Integrable (fun a ↦ whiteNoiseDensity N (u - v a)) β :=
  Integrable.of_bound ((measurable_whiteNoiseDensity N).comp
    (measurable_const.sub hv)).aestronglyMeasurable (exp (-(t / 2 * log (2 * π * N))))
    (ae_of_all _ fun a ↦ by
      rw [norm_eq_abs, abs_of_pos (whiteNoiseDensity_pos hN _)]
      exact whiteNoiseDensity_le hN _)

theorem measurable_mixtureDensity {A : Type*} [MeasurableSpace A] {β : Measure A}
    [IsProbabilityMeasure β] {v : A → Fin t → ℝ} (hv : Measurable v) (N : ℝ) :
    Measurable (mixtureDensity (whiteNoiseDensity N) v β) := by
  have h : Measurable fun z : (Fin t → ℝ) × A ↦ whiteNoiseDensity N (z.1 - v z.2) :=
    (measurable_whiteNoiseDensity N).comp (measurable_fst.sub (hv.comp measurable_snd))
  exact h.stronglyMeasurable.integral_prod_right.measurable

/-- White noise added to an independent signal `v` of law `β` has the density `mixtureDensity`. -/
theorem map_add_whiteNoise_eq_withDensity {A : Type*} [MeasurableSpace A] {β : Measure A}
    [IsProbabilityMeasure β] (hN : 0 < N) {v : A → Fin t → ℝ} (hv : Measurable v) :
    (β.prod (whiteNoise t N)).map (fun p ↦ v p.1 + p.2) =
      volume.withDensity fun x ↦ ENNReal.ofReal (mixtureDensity (whiteNoiseDensity N) v β x) := by
  have hφ := measurable_whiteNoiseDensity (n := t) N
  have hm : Measurable fun p : A × (Fin t → ℝ) ↦ v p.1 + p.2 :=
    (hv.comp measurable_fst).add measurable_snd
  have hm2 : Measurable fun z : (Fin t → ℝ) × A ↦
      ENNReal.ofReal (whiteNoiseDensity N (z.1 - v z.2)) :=
    (hφ.comp (measurable_fst.sub (hv.comp measurable_snd))).ennreal_ofReal
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs), withDensity_apply _ hs]
  have h1 : ∀ a, whiteNoise t N (Prod.mk a ⁻¹' ((fun p : A × (Fin t → ℝ) ↦ v p.1 + p.2) ⁻¹' s)) =
      ∫⁻ u, s.indicator (fun u ↦ ENNReal.ofReal (whiteNoiseDensity N (u - v a))) u := fun a ↦ by
    have hms : MeasurableSet (Prod.mk a ⁻¹' ((fun p : A × (Fin t → ℝ) ↦ v p.1 + p.2) ⁻¹' s)) :=
      measurable_prodMk_left (hm hs)
    rw [whiteNoise_eq_withDensity t hN, withDensity_apply _ hms, ← lintegral_indicator hms,
      ← lintegral_sub_right_eq_self _ (v a)]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u ∈ s
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem]
      simpa using hu
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem]
      simpa using hu
  simp_rw [h1]
  rw [← lintegral_indicator hs, lintegral_lintegral_swap]
  · refine lintegral_congr fun u ↦ ?_
    by_cases hu : u ∈ s
    · simp only [Set.indicator_of_mem hu]
      rw [mixtureDensity, ofReal_integral_eq_lintegral_ofReal (integrable_noise_sub hN hv u)
        (ae_of_all _ fun a ↦ (whiteNoiseDensity_pos hN _).le)]
    · simp only [Set.indicator_of_notMem hu, lintegral_zero]
  · exact ((hm2.comp measurable_swap).indicator (measurable_snd hs)).aemeasurable

theorem moments_whiteNoise (hN : 0 < N) (i : Fin n) :
    Integrable (fun z ↦ z i ^ 2) (whiteNoise n N) ∧ ∫ z, z i ^ 2 ∂(whiteNoise n N) = N ∧
      Integrable (fun z ↦ z i) (whiteNoise n N) ∧ ∫ z, z i ∂(whiteNoise n N) = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := moments_whiteNoiseDensity (n := n) hN i
  have hm := (measurable_whiteNoiseDensity (n := n) N).aemeasurable (μ := volume)
  have h0 := fun x : Fin n → ℝ ↦ (whiteNoiseDensity_pos hN x).le
  rw [whiteNoise_eq_withDensity n hN, integrable_withDensity_ofReal_iff hm h0,
    integrable_withDensity_ofReal_iff hm h0, integral_withDensity_ofReal hm h0,
    integral_withDensity_ofReal hm h0]
  simp_rw [mul_comm (whiteNoiseDensity N _)]
  exact ⟨h1, h2, h3, h4⟩

/-- The logarithm of the density of noise plus a bounded signal grows at most quadratically. -/
theorem abs_log_mixtureDensity_le {A : Type*} [MeasurableSpace A] {β : Measure A}
    [IsProbabilityMeasure β] (hN : 0 < N) {v : A → Fin t → ℝ} (hv : Measurable v) {K : ℝ}
    (hK : ∀ a i, |v a i| ≤ K) (u : Fin t → ℝ) :
    |log (mixtureDensity (whiteNoiseDensity N) v β u)| ≤
      |t / 2 * log (2 * π * N)| + t * K ^ 2 / N + N⁻¹ * ∑ i, u i ^ 2 := by
  have hpos := mixtureDensity_pos (ρ := β) hv hN u
  have hs : 0 ≤ ∑ i, u i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have h0 : 0 ≤ t * K ^ 2 / N := by positivity
  have h0' : 0 ≤ N⁻¹ * ∑ i, u i ^ 2 := by positivity
  set c := t / 2 * log (2 * π * N) with hc
  rw [abs_le]
  constructor
  · rw [le_log_iff_exp_le hpos]
    have hi := integrable_noise_sub (β := β) hN hv u
    have h := integral_mono (integrable_const
      (exp (-(|c| + t * K ^ 2 / N + N⁻¹ * ∑ i, u i ^ 2)))) hi fun a ↦ by
        simp only
        rw [← le_log_iff_exp_le (whiteNoiseDensity_pos hN _), log_whiteNoiseDensity hN, ← hc]
        have h1 : ∑ i, (u - v a) i ^ 2 ≤ ∑ i, (2 * u i ^ 2 + 2 * K ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ by
            have := sq_le_sq' (neg_le_of_abs_le (hK a i)) (le_of_abs_le (hK a i))
            simp only [Pi.sub_apply]
            nlinarith [sq_nonneg (u i + v a i)]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (2 * N)⁻¹)
        have h3 : (2 * N)⁻¹ * (2 * ∑ i, u i ^ 2 + t * (2 * K ^ 2)) =
            t * K ^ 2 / N + N⁻¹ * ∑ i, u i ^ 2 := by field_simp; ring
        have := le_abs_self c
        linarith
    rw [integral_const, probReal_univ, one_smul] at h
    exact h
  · have h1 := log_le_log hpos (mixtureDensity_le (ρ := β) hv hN u)
    rw [log_exp, ← hc] at h1
    have := neg_abs_le c
    linarith

end Noise

private theorem measurable_update_prod {A : Type*} [MeasurableSpace A] {q : ℕ} (b : Fin q) :
    Measurable fun p : (Fin q → A) × A ↦ Function.update p.1 b p.2 := by
  refine Measurable.of_eval fun i ↦ ?_
  by_cases hi : i = b
  · subst hi; simpa using measurable_snd
  · simp only [Function.update_of_ne hi]
    exact (measurable_pi_apply i).comp measurable_fst

/-- Replacing the letter `b` of a sequence of independent letters by an independent copy does not
change the law of the sequence. -/
theorem map_update_pi {A : Type*} [MeasurableSpace A] (β : Measure A) [IsProbabilityMeasure β]
    {q : ℕ} (b : Fin q) :
    ((Measure.pi fun _ : Fin q ↦ β).prod β).map (fun p ↦ Function.update p.1 b p.2) =
      Measure.pi fun _ ↦ β := by
  symm
  have hm := measurable_update_prod (A := A) b
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have h1 : (fun p : (Fin q → A) × A ↦ Function.update p.1 b p.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi (Function.update s b Set.univ)) ×ˢ s b := by
    ext ⟨x, a⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    refine ⟨fun h ↦ ⟨fun i ↦ ?_, by simpa using h b⟩, fun ⟨h, ha⟩ i ↦ ?_⟩
    · by_cases hi : i = b
      · subst hi; simp
      · simpa [Function.update_of_ne hi] using h i
    · by_cases hi : i = b
      · subst hi; simpa using ha
      · simpa [Function.update_of_ne hi] using h i
  rw [h1, Measure.prod_prod, Measure.pi_pi, ← Finset.prod_erase_mul _ _ (Finset.mem_univ b),
    ← Finset.prod_erase_mul Finset.univ (fun i ↦ β (s i)) (Finset.mem_univ b)]
  simp only [Function.update_self, measure_univ, mul_one]
  congr 1
  exact Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

section Blocks

variable {A : Type*} [MeasurableSpace A] {β : Measure A} [IsProbabilityMeasure β] {q t n : ℕ}
  {N : ℝ}

/-- The joint law of the message and of the received signal. -/
theorem compProd_additiveNoiseKernel_comp_deterministic {U : Type*} [MeasurableSpace U]
    (ρ : Measure U) [IsProbabilityMeasure ρ] {enc : U → Fin n → ℝ} (henc : Measurable enc) (N : ℝ) :
    ρ ⊗ₘ (additiveNoiseKernel (whiteNoise n N) ∘ₖ Kernel.deterministic enc henc) =
      (ρ.prod (whiteNoise n N)).map fun p ↦ (p.1, enc p.1 + p.2) := by
  have hm : Measurable fun p : U × (Fin n → ℝ) ↦ (p.1, enc p.1 + p.2) :=
    measurable_fst.prodMk ((henc.comp measurable_fst).add measurable_snd)
  ext s hs
  rw [Measure.compProd_apply hs, Measure.map_apply hm hs, Measure.prod_apply (hm hs)]
  refine lintegral_congr fun x ↦ ?_
  rw [Kernel.comp_deterministic_eq_comap, Kernel.comap_apply, additiveNoiseKernel_apply,
    Measure.map_apply (measurable_const_add _) (measurable_prodMk_left hs)]
  rfl

/-- The rate between a message `u` of law `ρ` and the received signal `enc u + z` is at most the
rate for the input law of `enc u`. -/
theorem mutualInfoMeasure_map_encoder_le {U : Type*} [MeasurableSpace U]
    (ρ : Measure U) [IsProbabilityMeasure ρ] {enc : U → Fin n → ℝ} (henc : Measurable enc) (N : ℝ) :
    mutualInfoMeasure ((ρ.prod (whiteNoise n N)).map fun p ↦ (p.1, enc p.1 + p.2)) ≤
      mutualInfoMeasure (ρ.map enc ⊗ₘ additiveNoiseKernel (whiteNoise n N)) := by
  have h := mutualInfoMeasure_compProd_comp_le ρ (Kernel.deterministic enc henc)
    (additiveNoiseKernel (whiteNoise n N)) Kernel.id
  rwa [Kernel.id_comp, compProd_additiveNoiseKernel_comp_deterministic,
    Measure.deterministic_comp_eq_map] at h

/-- A function of at most quadratic growth is integrable at a bounded signal plus noise. -/
theorem integrable_comp_add_noise {U : Type*} [MeasurableSpace U] {ρ : Measure U}
    [IsProbabilityMeasure ρ] (hN : 0 < N) {s : U → Fin t → ℝ} (hs : Measurable s) {K : ℝ}
    (hK : ∀ x i, |s x i| ≤ K) {F : (Fin t → ℝ) → ℝ} (hF : Measurable F) {C D : ℝ}
    (hb : ∀ u, |F u| ≤ C + D * ∑ i, u i ^ 2) {e : Fin t → Fin n} :
    Integrable (fun p : U × (Fin n → ℝ) ↦ F (s p.1 + fun i ↦ p.2 (e i)))
      (ρ.prod (whiteNoise n N)) := by
  have hm : Measurable fun p : U × (Fin n → ℝ) ↦ s p.1 + fun i ↦ p.2 (e i) :=
    (hs.comp measurable_fst).add (Measurable.of_eval fun i ↦
      (measurable_pi_apply (e i)).comp measurable_snd)
  have h2 : ∀ i, Integrable (fun p : U × (Fin n → ℝ) ↦ (s p.1 + fun i ↦ p.2 (e i)) i ^ 2)
      (ρ.prod (whiteNoise n N)) := fun i ↦ by
    have hz : Integrable (fun p : U × (Fin n → ℝ) ↦ p.2 (e i) ^ 2) (ρ.prod (whiteNoise n N)) :=
      (moments_whiteNoise hN (e i)).1.comp_snd ρ
    refine Integrable.mono' ((integrable_const (2 * K ^ 2)).add (hz.const_mul 2))
      (((measurable_pi_apply i).comp hm).pow_const 2).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    have := sq_le_sq' (neg_le_of_abs_le (hK p.1 i)) (le_of_abs_le (hK p.1 i))
    rw [norm_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (s p.1 i - p.2 (e i))]
  refine Integrable.mono' ((integrable_const C).add ((integrable_finsetSum Finset.univ
    fun i _ ↦ h2 i).const_mul D)) (hF.comp hm).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  exact hb _

/-- The expected logarithm of the noise density at noise plus a fixed vector `r`. -/
private theorem integral_log_whiteNoiseDensity_add (hN : 0 < N) (r : Fin t → ℝ) :
    ∫ z, log (whiteNoiseDensity N (r + z)) ∂(whiteNoise t N) =
      -diffEntropy (whiteNoiseDensity (n := t) N) - (∑ i, r i ^ 2) / (2 * N) := by
  have h1 : ∀ i, ∫ z, (r + z) i ^ 2 ∂(whiteNoise t N) = r i ^ 2 + N := fun i ↦ by
    obtain ⟨m1, m2, m3, m4⟩ := moments_whiteNoise (n := t) hN i
    have e : ∀ z : Fin t → ℝ, (r + z) i ^ 2 = r i ^ 2 + (2 * r i * z i + z i ^ 2) := fun z ↦ by
      simp only [Pi.add_apply]; ring
    simp_rw [e]
    have i1 : Integrable (fun z : Fin t → ℝ ↦ 2 * r i * z i + z i ^ 2) (whiteNoise t N) :=
      (m3.const_mul _).add m1
    rw [integral_add (integrable_const _) i1,
      integral_add (m3.const_mul _) m1, integral_const_mul, m4, m2]
    simp
  have h2 : ∀ i, Integrable (fun z ↦ (r + z) i ^ 2) (whiteNoise t N) := fun i ↦ by
    obtain ⟨m1, m2, m3, m4⟩ := moments_whiteNoise (n := t) hN i
    refine ((integrable_const (r i ^ 2)).add ((m3.const_mul (2 * r i)).add m1)).congr
      (ae_of_all _ fun z ↦ ?_)
    simp only [Pi.add_apply]; ring
  simp_rw [log_whiteNoiseDensity hN]
  rw [integral_sub (integrable_const _) ((integrable_finsetSum _ fun i _ ↦ h2 i).const_mul _),
    integral_const_mul, integral_finsetSum _ fun i _ ↦ h2 i, (diffEntropy_whiteNoiseDensity hN).2]
  simp_rw [h1]
  simp only [integral_const, probReal_univ, one_smul, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem integrable_log_mixtureDensity_add (hN : 0 < N) {v : A → Fin t → ℝ}
    (hv : Measurable v) {K : ℝ} (hK : ∀ a i, |v a i| ≤ K) (r : Fin t → ℝ) :
    Integrable (fun p : A × (Fin t → ℝ) ↦
      -log (mixtureDensity (whiteNoiseDensity N) v β (r + (v p.1 + p.2))))
      (β.prod (whiteNoise t N)) := by
  have h := integrable_comp_add_noise (ρ := β) (n := t) (e := id) hN
    (s := fun a ↦ r + v a) (measurable_const.add hv) (K := ∑ i, |r i| + K) (fun a i ↦
      (abs_add_le _ _).trans (add_le_add (Finset.single_le_sum (f := fun i ↦ |r i|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)) (hK a i)))
    (F := fun u ↦ -log (mixtureDensity (whiteNoiseDensity N) v β u))
    (measurable_mixtureDensity hv N).log.neg fun u ↦ by
      rw [abs_neg]; exact abs_log_mixtureDensity_le hN hv hK u
  simpa [add_assoc] using h

/-- The expectation of `-log m` at a translate of a vector of density `m` is at least the entropy
of `m`. -/
private theorem diffEntropy_le_integral_neg_log_add (hN : 0 < N) {v : A → Fin t → ℝ}
    (hv : Measurable v) {K : ℝ} (hK : ∀ a i, |v a i| ≤ K) (r : Fin t → ℝ) :
    diffEntropy (mixtureDensity (whiteNoiseDensity N) v β) ≤
      ∫ p, -log (mixtureDensity (whiteNoiseDensity N) v β (r + (v p.1 + p.2)))
        ∂(β.prod (whiteNoise t N)) := by
  set m := mixtureDensity (whiteNoiseDensity N) v β with hm
  have hd : IsProbDensity m := isProbDensity_mixtureDensity hv hN
  have hpos : ∀ u, 0 < m u := mixtureDensity_pos hv hN
  have hmm : Measurable m := measurable_mixtureDensity hv N
  have hms : Measurable fun p : A × (Fin t → ℝ) ↦ v p.1 + p.2 :=
    (hv.comp measurable_fst).add measurable_snd
  have hF : Measurable fun u ↦ -log (m (r + u)) :=
    (hmm.comp (measurable_const_add r)).log.neg
  have hint : Integrable (fun p : A × (Fin t → ℝ) ↦ -log (m (r + (v p.1 + p.2))))
      (β.prod (whiteNoise t N)) := integrable_log_mixtureDensity_add hN hv hK r
  have hlaw := map_add_whiteNoise_eq_withDensity (β := β) hN hv
  rw [← hm] at hlaw
  have h1 : ∫ p, -log (m (r + (v p.1 + p.2))) ∂(β.prod (whiteNoise t N)) =
      ∫ u, m u * -log (m (r + u)) := by
    rw [← integral_withDensity_ofReal hmm.aemeasurable hd.1, ← hlaw,
      integral_map hms.aemeasurable hF.aestronglyMeasurable]
  have h2 : Integrable fun u ↦ m u * -log (m (r + u)) := by
    rw [← integrable_withDensity_ofReal_iff hmm.aemeasurable hd.1, ← hlaw,
      integrable_map_measure hF.aestronglyMeasurable hms.aemeasurable]
    exact hint
  rw [h1]
  have hg : IsProbDensity fun u ↦ m (r + u) :=
    ⟨fun u ↦ hd.1 _, hd.2.1.comp_add_left r, (integral_add_left_eq_self m r).trans hd.2.2⟩
  have h2' : Integrable fun u ↦ m u * log (m (r + u)) := by
    simpa using h2.neg
  have h3 := diffEntropy_le_neg_integral_mul_log hd hg
    (ae_of_all _ fun u h ↦ absurd h (hpos _).ne')
    (integrable_negMulLog_mixtureDensity hv hN fun i ↦ Integrable.of_bound
      (((measurable_pi_apply i).comp hv).pow_const 2).aestronglyMeasurable (K ^ 2)
      (ae_of_all _ fun a ↦ by
        rw [norm_of_nonneg (sq_nonneg _)]
        exact sq_le_sq' (neg_le_of_abs_le (hK a i)) (le_of_abs_le (hK a i)))) h2'
  simpa [integral_neg] using h3

/-- **The rate of signals made of blocks.** Independent letters `x_b` of law `β` are encoded into a
signal of `n` samples; its samples at the distinct places `e b i` are `v (x_b) i + R x b i`, where
the interference `R x b` does not depend on `x_b` and has an energy at most `E`. Through white
Gaussian noise of power `N` the rate is at least the sum over the blocks of the entropy gained from
the signal `v` alone, less `E / 2N`. -/
theorem le_mutualInfoMeasure_blocks (hN : 0 < N) {v : A → Fin t → ℝ} (hv : Measurable v) {K : ℝ}
    (hK : ∀ a i, |v a i| ≤ K) {enc : (Fin q → A) → Fin n → ℝ} (henc : Measurable enc)
    {e : Fin q → Fin t → Fin n} (he : ∀ b, Function.Injective (e b))
    {R : (Fin q → A) → Fin q → Fin t → ℝ} (hR : ∀ x b i, enc x (e b i) = v (x b) i + R x b i)
    (hRb : ∀ x b a, R (Function.update x b a) b = R x b) {E : ℝ}
    (hE : ∀ x b, ∑ i, R x b i ^ 2 ≤ E) :
    ENNReal.ofReal (q * (diffEntropy (mixtureDensity (whiteNoiseDensity N) v β) -
        diffEntropy (whiteNoiseDensity (n := t) N) - E / (2 * N))) ≤
      mutualInfoMeasure ((Measure.pi fun _ : Fin q ↦ β).map enc ⊗ₘ
        additiveNoiseKernel (whiteNoise n N)) := by
  refine le_trans ?_ (mutualInfoMeasure_map_encoder_le (Measure.pi fun _ : Fin q ↦ β) henc N)
  set ρ := Measure.pi fun _ : Fin q ↦ β with hρ
  set ν := whiteNoise n N with hν
  set m := mixtureDensity (whiteNoiseDensity N) v β with hm
  have hφ := measurable_whiteNoiseDensity (n := t) N
  have hmm : Measurable m := measurable_mixtureDensity hv N
  have hpos : ∀ u, 0 < m u := mixtureDensity_pos hv hN
  have hRm : ∀ b, Measurable fun x ↦ R x b := fun b ↦ by
    have h : (fun x ↦ R x b) = fun x i ↦ enc x (e b i) - v (x b) i := by
      funext x i; rw [hR]; ring
    rw [h]
    exact Measurable.of_eval fun i ↦ ((measurable_pi_apply _).comp henc).sub
      ((measurable_pi_apply i).comp (hv.comp (measurable_pi_apply b)))
  have hRK : ∀ x b i, |R x b i| ≤ √E := fun x b i ↦ abs_le_sqrt
    ((Finset.single_le_sum (f := fun i ↦ R x b i ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i)).trans (hE x b))
  have hjm : Measurable fun p : (Fin q → A) × (Fin n → ℝ) ↦ (p.1, enc p.1 + p.2) :=
    measurable_fst.prodMk ((henc.comp measurable_fst).add measurable_snd)
  have hP : IsProbabilityMeasure ((ρ.prod ν).map fun p ↦ (p.1, enc p.1 + p.2)) :=
    (Measure.isProbabilityMeasure_map_iff hjm.aemeasurable).2 inferInstance
  -- the test function
  set g : (Fin q → A) × (Fin n → ℝ) → ℝ := fun p ↦
    ∑ b, (log (whiteNoiseDensity N ((fun i ↦ p.2 (e b i)) - v (p.1 b))) -
      log (m fun i ↦ p.2 (e b i))) with hg
  have hsel : ∀ b, Measurable fun p : (Fin q → A) × (Fin n → ℝ) ↦ fun i ↦ p.2 (e b i) := fun b ↦
    Measurable.of_eval fun i ↦ (measurable_pi_apply _).comp measurable_snd
  have hvb : ∀ b, Measurable fun p : (Fin q → A) × (Fin n → ℝ) ↦ v (p.1 b) := fun b ↦
    hv.comp ((measurable_pi_apply b).comp measurable_fst)
  have hgm : Measurable g := Finset.measurable_fun_sum _ fun b _ ↦
    (hφ.comp ((hsel b).sub (hvb b))).log.sub (hmm.comp (hsel b)).log
  -- its two parts at the received signal
  have hrec : ∀ b (p : (Fin q → A) × (Fin n → ℝ)), (fun i ↦ (enc p.1 + p.2) (e b i)) =
      v (p.1 b) + R p.1 b + fun i ↦ p.2 (e b i) := fun b p ↦ by
    funext i; simp only [Pi.add_apply, hR]
  have hrec' : ∀ b (p : (Fin q → A) × (Fin n → ℝ)),
      (fun i ↦ (enc p.1 + p.2) (e b i)) - v (p.1 b) = R p.1 b + fun i ↦ p.2 (e b i) :=
    fun b p ↦ by rw [hrec]; abel
  have hi1 : ∀ b, Integrable (fun p : (Fin q → A) × (Fin n → ℝ) ↦
      log (whiteNoiseDensity N (R p.1 b + fun i ↦ p.2 (e b i)))) (ρ.prod ν) := fun b ↦
    integrable_comp_add_noise hN (hRm b) (fun x i ↦ hRK x b i) (F := fun u ↦
      log (whiteNoiseDensity N u)) hφ.log (C := |t / 2 * log (2 * π * N)|) (D := (2 * N)⁻¹)
      fun u ↦ by
        rw [log_whiteNoiseDensity hN]
        have h0 : 0 ≤ (2 * N)⁻¹ * ∑ i, u i ^ 2 :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
        refine (abs_sub _ _).trans ?_
        rw [abs_neg, abs_of_nonneg h0]
  have hi2 : ∀ b, Integrable (fun p : (Fin q → A) × (Fin n → ℝ) ↦
      log (m (v (p.1 b) + R p.1 b + fun i ↦ p.2 (e b i)))) (ρ.prod ν) := fun b ↦
    integrable_comp_add_noise hN ((hv.comp (measurable_pi_apply b)).add (hRm b)) (K := K + √E)
      (fun x i ↦ (abs_add_le _ _).trans (add_le_add (hK _ i) (hRK x b i)))
      (F := fun u ↦ log (m u)) hmm.log fun u ↦ abs_log_mixtureDensity_le hN hv hK u
  have hgJ : ∀ p : (Fin q → A) × (Fin n → ℝ), g (p.1, enc p.1 + p.2) =
      ∑ b, (log (whiteNoiseDensity N (R p.1 b + fun i ↦ p.2 (e b i))) -
        log (m (v (p.1 b) + R p.1 b + fun i ↦ p.2 (e b i)))) := fun p ↦ by
    simp only [hg]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [hrec' b p, hrec b p]
  have hgi : Integrable g ((ρ.prod ν).map fun p ↦ (p.1, enc p.1 + p.2)) := by
    rw [integrable_map_measure hgm.aestronglyMeasurable hjm.aemeasurable]
    refine (integrable_finsetSum Finset.univ fun b _ ↦ (hi1 b).sub (hi2 b)).congr
      (ae_of_all _ fun p ↦ ?_)
    simp only [Function.comp_apply, hgJ, Pi.sub_apply]
  -- the expectation of `e^g` under the product of the marginals
  have hfst : ((ρ.prod ν).map fun p ↦ (p.1, enc p.1 + p.2)).fst = ρ := by
    rw [Measure.fst, Measure.map_map measurable_fst hjm]
    exact Measure.map_fst_prod.trans (by simp)
  have hone : ∀ σ : Measure (Fin n → ℝ), IsProbabilityMeasure σ →
      ∫⁻ p, ENNReal.ofReal (exp (g p)) ∂(ρ.prod σ) ≤ 1 := fun σ _ ↦ by
    rw [lintegral_prod_symm' _ hgm.exp.ennreal_ofReal]
    have h1 : ∀ w : Fin n → ℝ, ∫⁻ x, ENNReal.ofReal (exp (g (x, w))) ∂ρ = 1 := fun w ↦ by
      set F : Fin q → A → ℝ := fun b a ↦
        whiteNoiseDensity N ((fun i ↦ w (e b i)) - v a) / m fun i ↦ w (e b i) with hF
      have h2 : ∀ x, exp (g (x, w)) = ∏ b, F b (x b) := fun x ↦ by
        simp only [hg, exp_sum, hF]
        exact Finset.prod_congr rfl fun b _ ↦ by
          rw [exp_sub, exp_log (whiteNoiseDensity_pos hN _), exp_log (hpos _)]
      have hFm : ∀ b, Measurable (F b) := fun b ↦
        (hφ.comp (measurable_const.sub hv)).div_const _
      have hF0 : ∀ b a, 0 ≤ F b a := fun b a ↦
        div_nonneg (whiteNoiseDensity_pos hN _).le (hpos _).le
      have h3 : ∀ b, ∫ a, F b a ∂β = 1 := fun b ↦ by
        simp only [hF, integral_div]
        exact div_self (hpos _).ne'
      have hFi : ∀ b, Integrable (F b) β := fun b ↦ by
        by_contra hc
        have := h3 b
        rw [integral_undef hc] at this
        exact zero_ne_one this
      simp_rw [h2]
      rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hFi)
        (ae_of_all _ fun x ↦ Finset.prod_nonneg fun b _ ↦ hF0 b _),
        integral_fintype_prod_eq_prod]
      simp [h3]
    simp [h1]
  -- the expectation of `g` under the joint law
  have hE1 : ∀ b, -diffEntropy (whiteNoiseDensity (n := t) N) - E / (2 * N) ≤
      ∫ p : (Fin q → A) × (Fin n → ℝ), log (whiteNoiseDensity N (R p.1 b + fun i ↦ p.2 (e b i)))
        ∂(ρ.prod ν) := fun b ↦ by
    rw [integral_prod _ (hi1 b)]
    have h1 : ∀ x, ∫ z, log (whiteNoiseDensity N (R x b + fun i ↦ z (e b i))) ∂ν =
        -diffEntropy (whiteNoiseDensity (n := t) N) - (∑ i, R x b i ^ 2) / (2 * N) := fun x ↦ by
      rw [← integral_log_whiteNoiseDensity_add hN, ← map_comp_whiteNoise (he b) N, integral_map]
      · exact (Measurable.of_eval fun i ↦ measurable_pi_apply _).aemeasurable
      · exact (hφ.comp (measurable_const_add _)).log.aestronglyMeasurable
    have h2 := (hi1 b).integral_prod_left
    simp only [h1] at h2 ⊢
    have h3 := integral_mono (integrable_const (μ := ρ)
      (-diffEntropy (whiteNoiseDensity (n := t) N) - E / (2 * N))) h2 fun x ↦ by
        simp only
        have := div_le_div_of_nonneg_right (hE x b) (by positivity : 0 ≤ 2 * N)
        linarith
    simpa using h3
  have hE2 : ∀ b, ∫ p : (Fin q → A) × (Fin n → ℝ),
      log (m (v (p.1 b) + R p.1 b + fun i ↦ p.2 (e b i))) ∂(ρ.prod ν) ≤ -diffEntropy m := fun b ↦ by
    rw [integral_prod _ (hi2 b)]
    have hHi := (hi2 b).integral_prod_left
    simp only at hHi ⊢
    set H : (Fin q → A) → ℝ := fun x ↦ ∫ z, log (m (v (x b) + R x b + fun i ↦ z (e b i))) ∂ν with hH
    have hup := measurable_update_prod (A := A) b
    have hHi' : Integrable H ((ρ.prod β).map fun p ↦ Function.update p.1 b p.2) := by
      rwa [hρ, map_update_pi β b]
    have h1 : ∫ x, H x ∂ρ = ∫ x, ∫ a, H (Function.update x b a) ∂β ∂ρ := by
      conv_lhs => rw [hρ, ← map_update_pi β b, ← hρ]
      rw [integral_map hup.aemeasurable hHi'.aestronglyMeasurable]
      exact integral_prod _
        ((integrable_map_measure hHi'.aestronglyMeasurable hup.aemeasurable).1 hHi')
    rw [h1]
    have h2 := ((integrable_map_measure hHi'.aestronglyMeasurable
      hup.aemeasurable).1 hHi').integral_prod_left
    simp only [Function.comp_apply] at h2
    have h3 := integral_mono h2 (integrable_const (-diffEntropy m)) fun x ↦ by
      simp only
      have h4 := diffEntropy_le_integral_neg_log_add (β := β) hN hv hK (R x b)
      rw [← hm, integral_neg] at h4
      have h5 : ∫ a, H (Function.update x b a) ∂β =
          ∫ p, log (m (R x b + (v p.1 + p.2))) ∂(β.prod (whiteNoise t N)) := by
        rw [integral_prod]
        · refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
          simp only [hH, Function.update_self, hRb]
          rw [← map_comp_whiteNoise (he b) N, integral_map]
          · refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
            simp only
            congr 2; abel
          · exact (Measurable.of_eval fun i ↦ measurable_pi_apply _).aemeasurable
          · exact (hmm.comp ((measurable_const_add _).comp
              (measurable_const_add _))).log.aestronglyMeasurable
        · have h := integrable_comp_add_noise (ρ := β) (n := t) (e := id) hN
            (s := fun a ↦ R x b + v a) (measurable_const.add hv) (K := √E + K) (fun a i ↦
              (abs_add_le _ _).trans (add_le_add (hRK x b i) (hK a i)))
            (F := fun u ↦ log (m u)) hmm.log fun u ↦ abs_log_mixtureDensity_le hN hv hK u
          simpa [add_assoc] using h
      rw [h5]
      linarith
    simpa using h3
  have hval : q * (diffEntropy m - diffEntropy (whiteNoiseDensity (n := t) N) - E / (2 * N)) ≤
      ∫ p, g p ∂((ρ.prod ν).map fun p ↦ (p.1, enc p.1 + p.2)) := by
    rw [integral_map hjm.aemeasurable hgm.aestronglyMeasurable]
    simp only [hgJ]
    have hi3 : ∀ b, Integrable (fun p : (Fin q → A) × (Fin n → ℝ) ↦
        log (whiteNoiseDensity N (R p.1 b + fun i ↦ p.2 (e b i))) -
          log (m (v (p.1 b) + R p.1 b + fun i ↦ p.2 (e b i)))) (ρ.prod ν) :=
      fun b ↦ (hi1 b).sub (hi2 b)
    rw [integral_finsetSum _ fun b _ ↦ hi3 b]
    have h := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) ↦
      (sub_le_sub (hE1 b) (hE2 b)).trans_eq (integral_sub (hi1 b) (hi2 b)).symm
    refine le_trans (le_of_eq ?_) h
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  refine (ENNReal.ofReal_le_ofReal hval).trans ?_
  unfold mutualInfoMeasure
  rw [hfst]
  have hsnd : IsProbabilityMeasure ((ρ.prod ν).map fun p ↦ (p.1, enc p.1 + p.2)).snd :=
    inferInstance
  exact ofReal_integral_le_klDiv hgm hgi (hone _ hsnd)

end Blocks

end InformationTheory
