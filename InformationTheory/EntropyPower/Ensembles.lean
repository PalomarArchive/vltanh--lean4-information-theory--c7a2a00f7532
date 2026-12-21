module

public import InformationTheory.Ensembles.Samples

/-! # The entropy power inequality for sequences of samples

For two independent stationary sequences of samples with entropy powers `N̄₁`, `N̄₂` and powers
`N₁ = E X₀²`, `N₂ = E Z₀²`, the entropy power `N̄₃` of their sum satisfies
`N̄₁ + N̄₂ ≤ N̄₃ ≤ N₁ + N₂`. The lower bound is the entropy power inequality applied to the blocks
of `n` samples, in the limit; the upper bound is the maximum entropy of white Gaussian
noise for its power, applied to the blocks.

## Main statements

* `InformationTheory.HasDiffEntropyRate.entropyPowerOf_add_le`
-/

@[expose] public section

open MeasureTheory Real ProbabilityTheory Filter Topology

namespace InformationTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem isProbDensity_of_map_eq {n : ℕ} {Y : Ω → (Fin n → ℝ)} (hY : Measurable Y)
    {f : (Fin n → ℝ) → ℝ} (hf : ∀ x, 0 ≤ f x) (hfm : AEMeasurable f volume)
    (h : P.map Y = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) : IsProbDensity f := by
  have h1 : ∫⁻ x, ENNReal.ofReal (f x) = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← h,
      Measure.map_apply hY MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have h0 : 0 ≤ᵐ[volume] f := Eventually.of_forall hf
  refine ⟨hf, ⟨hfm.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal h0, h1]; exact ENNReal.one_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae h0 hfm.aestronglyMeasurable, h1, ENNReal.toReal_one]

omit [IsProbabilityMeasure P] in
/-- The second moments of the blocks of a stationary sequence. -/
private theorem secondMoment_block {X : ℤ → Ω → ℝ} {p : (n : ℕ) → (Fin n → ℝ) → ℝ}
    (hX : ∀ k, Measurable (X k)) (hstat : IsStationarySequence X P)
    (h₂ : Integrable (fun ω ↦ X 0 ω ^ 2) P) (hp : HasBlockDensities X P p) (n : ℕ) :
    Integrable (fun x ↦ (∑ i, x i ^ 2) * p n x) ∧
      ∫ x, (∑ i, x i ^ 2) * p n x = n * ∫ ω, X 0 ω ^ 2 ∂P := by
  obtain ⟨h0, hm, hlaw⟩ := hp n
  have hid : ∀ m : ℕ, IdentDistrib (fun ω ↦ X m ω ^ 2) (fun ω ↦ X 0 ω ^ 2) P P := fun m ↦ by
    have h := (hstat.identDistrib hX m).comp ((measurable_pi_apply (0 : ℤ)).pow_const 2)
    simpa [Function.comp_def] using h
  have hi : ∀ m : ℕ, Integrable (fun ω ↦ X m ω ^ 2) P := fun m ↦ (hid m).integrable_iff.2 h₂
  have hB := measurable_sampleBlock hX n
  have hF : Measurable fun x : Fin n → ℝ ↦ ∑ i, x i ^ 2 := by fun_prop
  have h1 : Integrable (fun x : Fin n → ℝ ↦ ∑ i, x i ^ 2) (P.map (sampleBlock X n)) := by
    rw [integrable_map_measure hF.aestronglyMeasurable hB.aemeasurable]
    exact integrable_finsetSum _ fun i _ ↦ hi i
  have h2 : ∫ x, ∑ i, x i ^ 2 ∂(P.map (sampleBlock X n)) = n * ∫ ω, X 0 ω ^ 2 ∂P := by
    rw [integral_map hB.aemeasurable hF.aestronglyMeasurable]
    simp only [sampleBlock]
    rw [integral_finsetSum _ fun (i : Fin n) _ ↦ hi i]
    simp [(hid _).integral_eq]
  rw [hlaw] at h1 h2
  rw [integrable_withDensity_ofReal_iff hm h0] at h1
  rw [integral_withDensity_ofReal hm h0] at h2
  exact ⟨h1.congr (Eventually.of_forall fun x ↦ mul_comm _ _),
    (integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)).trans h2⟩

theorem continuous_entropyPowerOf : Continuous entropyPowerOf := by
  unfold entropyPowerOf; fun_prop

/-- The entropy power inequality for independent stationary sequences, with the upper bound by
the sum of the powers: `N̄₁ + N̄₂ ≤ N̄₃ ≤ N₁ + N₂`. -/
theorem HasDiffEntropyRate.entropyPowerOf_add_le {X Z : ℤ → Ω → ℝ}
    {p q r : (n : ℕ) → (Fin n → ℝ) → ℝ} {H₁ H₂ H₃ : ℝ}
    (hH₁ : HasDiffEntropyRate p H₁) (hH₂ : HasDiffEntropyRate q H₂)
    (hH₃ : HasDiffEntropyRate r H₃)
    (hX : ∀ k, Measurable (X k)) (hZ : ∀ k, Measurable (Z k))
    (hind : IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ Z k ω) P)
    (hXstat : IsStationarySequence X P) (hZstat : IsStationarySequence Z P)
    (hX₂ : Integrable (fun ω ↦ X 0 ω ^ 2) P) (hZ₂ : Integrable (fun ω ↦ Z 0 ω ^ 2) P)
    (hp : HasBlockDensities X P p) (hq : HasBlockDensities Z P q)
    (hr : HasBlockDensities (fun k ω ↦ X k ω + Z k ω) P r)
    (hpint : ∀ n, Integrable fun x ↦ negMulLog (p n x))
    (hqint : ∀ n, Integrable fun x ↦ negMulLog (q n x)) :
    entropyPowerOf H₁ + entropyPowerOf H₂ ≤ entropyPowerOf H₃ ∧
      entropyPowerOf H₃ ≤ (∫ ω, X 0 ω ^ 2 ∂P) + ∫ ω, Z 0 ω ^ 2 ∂P := by
  have hblock : ∀ n : ℕ, 0 < n →
      entropyPowerOf (diffEntropy (p n) / n) + entropyPowerOf (diffEntropy (q n) / n) ≤
          entropyPowerOf (diffEntropy (r n) / n) ∧
        entropyPowerOf (diffEntropy (r n) / n) ≤
          (∫ ω, X 0 ω ^ 2 ∂P) + ∫ ω, Z 0 ω ^ 2 ∂P := by
    intro n hn
    have hBX := measurable_sampleBlock hX n
    have hBZ := measurable_sampleBlock hZ n
    obtain ⟨hp0, hpm, hpl⟩ := hp n
    obtain ⟨hq0, hqm, hql⟩ := hq n
    obtain ⟨hr0, hrm, hrl⟩ := hr n
    have hpd := isProbDensity_of_map_eq hBX hp0 hpm hpl
    have hqd := isProbDensity_of_map_eq hBZ hq0 hqm hql
    obtain ⟨hp₂, hpe⟩ := secondMoment_block hX hXstat hX₂ hp n
    obtain ⟨hq₂, hqe⟩ := secondMoment_block hZ hZstat hZ₂ hq n
    have hcoord : Measurable fun (x : ℤ → ℝ) (i : Fin n) ↦ x ((i : ℕ) : ℤ) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply _
    have hind' : IndepFun (sampleBlock X n) (sampleBlock Z n) P := hind.comp hcoord hcoord
    have hsum := map_add_eq_withDensity_convDensity hBX hBZ hind' hp0 hq0 hpm hqm hpl hql
    have hBr : sampleBlock (fun k ω ↦ X k ω + Z k ω) n = sampleBlock X n + sampleBlock Z n := rfl
    have hcd := isProbDensity_convDensity hpd hqd
    have hae : r n =ᵐ[volume] convDensity (p n) (q n) := by
      have h1 := hrl.symm.trans ((congrArg (P.map ·) hBr).trans hsum)
      have hrd : IsProbDensity (r n) := isProbDensity_of_map_eq
        (measurable_sampleBlock (fun k ↦ (hX k).add (hZ k)) n) hr0 hrm hrl
      have h2 := (withDensity_eq_iff hrm.ennreal_ofReal hcd.2.1.1.aemeasurable.ennreal_ofReal
        (by rw [hrd.lintegral_ofReal]; exact ENNReal.one_ne_top)).1 h1
      filter_upwards [h2] with x hx
      exact (ENNReal.ofReal_eq_ofReal_iff (hr0 x) (hcd.1 x)).1 hx
    have hent : diffEntropy (r n) = diffEntropy (convDensity (p n) (q n)) :=
      integral_congr_ae (hae.mono fun x hx ↦ by simp only [hx])
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [hent]
    refine ⟨entropyPower_add_entropyPower_le hn hpd hqd (hpint n) (hqint n) hp₂ hq₂, ?_⟩
    refine (entropyPower_convDensity_le hn hpd hqd (hpint n) (hqint n) hp₂ hq₂).trans (le_of_eq ?_)
    rw [averagePower, averagePower, hpe, hqe, mul_div_cancel_left₀ _ hn',
      mul_div_cancel_left₀ _ hn']
  have hlim : ∀ {f : (n : ℕ) → (Fin n → ℝ) → ℝ} {H : ℝ}, HasDiffEntropyRate f H →
      Tendsto (fun n : ℕ ↦ entropyPowerOf (diffEntropy (f n) / n)) atTop (𝓝 (entropyPowerOf H)) :=
    fun h ↦ (continuous_entropyPowerOf.tendsto _).comp h
  have hev : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  exact ⟨le_of_tendsto_of_tendsto ((hlim hH₁).add (hlim hH₂)) (hlim hH₃)
      (hev.mono fun n hn ↦ (hblock n hn).1),
    le_of_tendsto (hlim hH₃) (hev.mono fun n hn ↦ (hblock n hn).2)⟩

end InformationTheory
