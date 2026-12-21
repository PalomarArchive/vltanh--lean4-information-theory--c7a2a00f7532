module

public import InformationTheory.Ensembles.BlockMixture
public import InformationTheory.Ensembles.Samples
public import Mathlib.Analysis.Subadditive

/-! # The entropy power inequality for sequences of samples

For two independent stationary sequences of samples with entropy powers `N̄₁`, `N̄₂` and powers
`N₁ = E X₀²`, `N₂ = E Z₀²`, the entropy power `N̄₃` of their sum satisfies
`N̄₁ + N̄₂ ≤ N̄₃ ≤ N₁ + N₂`. The lower bound is the entropy power inequality applied to the blocks
of `n` samples, in the limit; the upper bound is the maximum entropy of white Gaussian
noise for its power, applied to the blocks.

The entropy per sample of the sum exists. The sum is stationary, so the entropies `H(r n)` of its
blocks are subadditive: `m + k` samples are the first `m` and the last `k`, which has the same law
as the first `k`, and the entropy of a pair is at most the sum of the entropies. By the entropy
power inequality for the blocks, `H(r n) / n ≥ H(p n) / n`, which is bounded below because it
converges. So `H(r n) / n` converges, by Fekete's lemma.

## Main statements

* `InformationTheory.IsStationarySequence.add`: the sum of independent stationary sequences.
* `InformationTheory.HasBlockDensities.diffEntropy_add_le`: the block entropies of a stationary
  sequence are subadditive.
* `InformationTheory.HasDiffEntropyRate.exists_entropyPowerOf_add_le`: the entropy per sample of
  the sum exists, and `N̄₁ + N̄₂ ≤ N̄₃ ≤ N₁ + N₂`.
* `InformationTheory.HasDiffEntropyRate.entropyPowerOf_add_le`: the bounds for a given value of
  the entropy per sample of the sum.
-/

@[expose] public section

open MeasureTheory Real ProbabilityTheory Filter Topology

namespace InformationTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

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

omit [IsProbabilityMeasure P] in
/-- The last `k` of `m + k` samples of a stationary sequence have the density of the first `k`. -/
private theorem isDensityOf_shifted_block {X : ℤ → Ω → ℝ} {p : (n : ℕ) → (Fin n → ℝ) → ℝ}
    (hX : ∀ k, Measurable (X k)) (hstat : IsStationarySequence X P)
    (hp : HasBlockDensities X P p) (m k : ℕ) :
    IsDensityOf (p k) (fun ω (i : Fin k) ↦ X ((i : ℕ) + (m : ℤ)) ω) P volume := by
  have hcoord : Measurable fun (x : ℤ → ℝ) (i : Fin k) ↦ x ((i : ℕ) : ℤ) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply _
  exact ⟨(hp k).1, (hp k).2.1, ((hstat.identDistrib hX m).comp hcoord).map_eq.trans (hp k).2.2⟩

/-- The block entropies of a stationary sequence are subadditive: `H(p (m + k)) ≤ H(p m) + H(p k)`.
Proof: Gibbs's inequality for the product of the densities of the first `m` and the last `k`
samples. -/
theorem HasBlockDensities.diffEntropy_add_le {X : ℤ → Ω → ℝ} {p : (n : ℕ) → (Fin n → ℝ) → ℝ}
    (hp : HasBlockDensities X P p) (hX : ∀ k, Measurable (X k)) (hstat : IsStationarySequence X P)
    (hpint : ∀ n, Integrable fun x ↦ negMulLog (p n x)) (m k : ℕ) :
    diffEntropy (p (m + k)) ≤ diffEntropy (p m) + diffEntropy (p k) := by
  have hB := measurable_sampleBlock hX
  have hBk : Measurable fun ω (i : Fin k) ↦ X ((i : ℕ) + (m : ℤ)) ω :=
    Measurable.of_eval fun i ↦ hX _
  have hDm := hp.isDensityOf m
  have hDk := isDensityOf_shifted_block hX hstat hp m k
  obtain ⟨f, hfm, hf0, hfe⟩ := hDm.exists_measurable
  obtain ⟨g, hgm, hg0, hge⟩ := hDk.exists_measurable
  have hfi : Integrable fun x ↦ negMulLog (f x) :=
    (hpint m).congr (hfe.mono fun x hx ↦ by simp only [hx])
  have hgi : Integrable fun x ↦ negMulLog (g x) :=
    (hpint k).congr (hge.mono fun x hx ↦ by simp only [hx])
  have hef : diffEntropy (p m) = diffEntropy f :=
    integral_congr_ae (hfe.mono fun x hx ↦ by simp only [hx])
  have heg : diffEntropy (p k) = diffEntropy g :=
    integral_congr_ae (hge.mono fun x hx ↦ by simp only [hx])
  have hDf := hDm.congr hf0 hfe
  have hDg := hDk.congr hg0 hge
  have hif := hDf.integrable_neg_log (hB m) hfi
  have hig := hDg.integrable_neg_log hBk hgi
  let F : (Fin (m + k) → ℝ) → ℝ := fun y ↦
    f (fun i ↦ y (Fin.castAdd k i)) * g (fun i ↦ y (Fin.natAdd m i))
  have hFm : Measurable F := by
    refine (hfm.comp ?_).mul (hgm.comp ?_) <;> fun_prop
  have hFB : ∀ ω, F (sampleBlock X (m + k) ω) =
      f (sampleBlock X m ω) * g (fun i : Fin k ↦ X ((i : ℕ) + (m : ℤ)) ω) := fun ω ↦ by
    simp only [F]
    congr 2
    ext i
    simp [sampleBlock, add_comm]
  have hlog : (fun ω ↦ -log (F (sampleBlock X (m + k) ω))) =ᵐ[P] fun ω ↦
      -log (f (sampleBlock X m ω)) + -log (g fun i : Fin k ↦ X ((i : ℕ) + (m : ℤ)) ω) := by
    filter_upwards [hDf.ae_pos (hB m), hDg.ae_pos hBk] with ω h1 h2
    rw [hFB, log_mul h1.ne' h2.ne', neg_add]
  have hF1 : ∫⁻ y, ENNReal.ofReal (F y) ≤ 1 := by
    simp only [F]
    rw [lintegral_congr fun y ↦ ENNReal.ofReal_mul (hf0 _),
      lintegral_mul_castAdd_natAdd m k hfm.ennreal_ofReal hgm.ennreal_ofReal,
      (hDf.isProbDensity (hB m)).lintegral_ofReal, (hDg.isProbDensity hBk).lintegral_ofReal,
      one_mul]
  have h := (hp.isDensityOf (m + k)).diffEntropy_le (hB (m + k)) hFm.aemeasurable
    (fun y ↦ mul_nonneg (hf0 _) (hg0 _)) hF1
    (by
      filter_upwards [hDf.ae_pos (hB m), hDg.ae_pos hBk] with ω h1 h2
      rw [hFB]
      exact mul_pos h1 h2) (hpint _) ((hif.add hig).congr hlog.symm)
  rwa [integral_congr_ae hlog, integral_add hif hig, ← hDf.diffEntropy_eq (hB m),
    ← hDg.diffEntropy_eq hBk, ← hef, ← heg] at h

/-- The sum of two independent stationary sequences is stationary. -/
theorem IsStationarySequence.add {X Z : ℤ → Ω → ℝ} (hXstat : IsStationarySequence X P)
    (hZstat : IsStationarySequence Z P) (hX : ∀ k, Measurable (X k)) (hZ : ∀ k, Measurable (Z k))
    (hind : IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ Z k ω) P) :
    IsStationarySequence (fun k ω ↦ X k ω + Z k ω) P := by
  have hX' : Measurable fun ω k ↦ X k ω := Measurable.of_eval hX
  have hZ' : Measurable fun ω k ↦ Z k ω := Measurable.of_eval hZ
  have hadd : Measurable fun z : (ℤ → ℝ) × (ℤ → ℝ) ↦ z.1 + z.2 := measurable_add
  have hlaw : sampleLaw (fun k ω ↦ X k ω + Z k ω) P =
      ((sampleLaw X P).prod (sampleLaw Z P)).map fun z ↦ z.1 + z.2 := by
    rw [sampleLaw, sampleLaw, sampleLaw,
      ← (indepFun_iff_map_prod_eq_prod_map_map hX'.aemeasurable hZ'.aemeasurable).1 hind,
      Measure.map_map hadd (hX'.prodMk hZ')]
    rfl
  have : IsProbabilityMeasure (sampleLaw X P) :=
    (Measure.isProbabilityMeasure_map_iff hX'.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (sampleLaw Z P) :=
    (Measure.isProbabilityMeasure_map_iff hZ'.aemeasurable).2 inferInstance
  refine ⟨measurable_sampleShift, ?_⟩
  rw [hlaw, Measure.map_map measurable_sampleShift hadd,
    show sampleShift ∘ (fun z : (ℤ → ℝ) × (ℤ → ℝ) ↦ z.1 + z.2) =
      (fun z ↦ z.1 + z.2) ∘ Prod.map sampleShift sampleShift from rfl,
    ← Measure.map_map hadd (measurable_sampleShift.prodMap measurable_sampleShift),
    (hXstat.prod hZstat).map_eq]

/-- The block densities of the sum of two independent sequences are the convolutions of their block
densities. -/
private theorem blockDensity_add_ae_eq {X Z : ℤ → Ω → ℝ} {p q r : (n : ℕ) → (Fin n → ℝ) → ℝ}
    (hX : ∀ k, Measurable (X k)) (hZ : ∀ k, Measurable (Z k))
    (hind : IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ Z k ω) P)
    (hp : HasBlockDensities X P p) (hq : HasBlockDensities Z P q)
    (hr : HasBlockDensities (fun k ω ↦ X k ω + Z k ω) P r) (n : ℕ) :
    r n =ᵐ[volume] convDensity (p n) (q n) := by
  have hBX := measurable_sampleBlock hX n
  have hBZ := measurable_sampleBlock hZ n
  obtain ⟨hp0, hpm, hpl⟩ := hp n
  obtain ⟨hq0, hqm, hql⟩ := hq n
  obtain ⟨hr0, hrm, hrl⟩ := hr n
  have hcoord : Measurable fun (x : ℤ → ℝ) (i : Fin n) ↦ x ((i : ℕ) : ℤ) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply _
  have hind' : IndepFun (sampleBlock X n) (sampleBlock Z n) P := hind.comp hcoord hcoord
  have hsum := map_add_eq_withDensity_convDensity hBX hBZ hind' hp0 hq0 hpm hqm hpl hql
  have hBr : sampleBlock (fun k ω ↦ X k ω + Z k ω) n = sampleBlock X n + sampleBlock Z n := rfl
  have hcd := isProbDensity_convDensity ((hp.isDensityOf n).isProbDensity hBX)
    ((hq.isDensityOf n).isProbDensity hBZ)
  have h1 := hrl.symm.trans ((congrArg (P.map ·) hBr).trans hsum)
  have hrd : IsProbDensity (r n) :=
    (hr.isDensityOf n).isProbDensity (measurable_sampleBlock (fun k ↦ (hX k).add (hZ k)) n)
  have h2 := (withDensity_eq_iff hrm.ennreal_ofReal hcd.2.1.1.aemeasurable.ennreal_ofReal
    (by rw [hrd.lintegral_ofReal]; exact ENNReal.one_ne_top)).1 h1
  filter_upwards [h2] with x hx
  exact (ENNReal.ofReal_eq_ofReal_iff (hr0 x) (hcd.1 x)).1 hx

/-- The entropy power inequality for the blocks of `n` samples of independent stationary sequences,
with the upper bound by the sum of the powers. -/
private theorem entropyPowerOf_block_add_le {X Z : ℤ → Ω → ℝ}
    {p q r : (n : ℕ) → (Fin n → ℝ) → ℝ}
    (hX : ∀ k, Measurable (X k)) (hZ : ∀ k, Measurable (Z k))
    (hind : IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ Z k ω) P)
    (hXstat : IsStationarySequence X P) (hZstat : IsStationarySequence Z P)
    (hX₂ : Integrable (fun ω ↦ X 0 ω ^ 2) P) (hZ₂ : Integrable (fun ω ↦ Z 0 ω ^ 2) P)
    (hp : HasBlockDensities X P p) (hq : HasBlockDensities Z P q)
    (hr : HasBlockDensities (fun k ω ↦ X k ω + Z k ω) P r)
    (hpint : ∀ n, Integrable fun x ↦ negMulLog (p n x))
    (hqint : ∀ n, Integrable fun x ↦ negMulLog (q n x)) {n : ℕ} (hn : 0 < n) :
    entropyPowerOf (diffEntropy (p n) / n) + entropyPowerOf (diffEntropy (q n) / n) ≤
        entropyPowerOf (diffEntropy (r n) / n) ∧
      entropyPowerOf (diffEntropy (r n) / n) ≤ (∫ ω, X 0 ω ^ 2 ∂P) + ∫ ω, Z 0 ω ^ 2 ∂P := by
  have hpd := (hp.isDensityOf n).isProbDensity (measurable_sampleBlock hX n)
  have hqd := (hq.isDensityOf n).isProbDensity (measurable_sampleBlock hZ n)
  obtain ⟨hp₂, hpe⟩ := secondMoment_block hX hXstat hX₂ hp n
  obtain ⟨hq₂, hqe⟩ := secondMoment_block hZ hZstat hZ₂ hq n
  have hent : diffEntropy (r n) = diffEntropy (convDensity (p n) (q n)) :=
    integral_congr_ae ((blockDensity_add_ae_eq hX hZ hind hp hq hr n).mono fun x hx ↦ by
      simp only [hx])
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [hent]
  refine ⟨entropyPower_add_entropyPower_le hn hpd hqd (hpint n) (hqint n) hp₂ hq₂, ?_⟩
  refine (entropyPower_convDensity_le hn hpd hqd (hpint n) (hqint n) hp₂ hq₂).trans (le_of_eq ?_)
  rw [averagePower, averagePower, hpe, hqe, mul_div_cancel_left₀ _ hn', mul_div_cancel_left₀ _ hn']

/-- The entropy power inequality for independent stationary sequences, with the upper bound by
the sum of the powers: `N̄₁ + N̄₂ ≤ N̄₃ ≤ N₁ + N₂`, for a given value `H₃` of the entropy per sample
of the sum; it exists by `HasDiffEntropyRate.exists_entropyPowerOf_add_le`. -/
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
  have hblock := fun (n : ℕ) (hn : 0 < n) ↦
    entropyPowerOf_block_add_le hX hZ hind hXstat hZstat hX₂ hZ₂ hp hq hr hpint hqint hn
  have hlim : ∀ {f : (n : ℕ) → (Fin n → ℝ) → ℝ} {H : ℝ}, HasDiffEntropyRate f H →
      Tendsto (fun n : ℕ ↦ entropyPowerOf (diffEntropy (f n) / n)) atTop (𝓝 (entropyPowerOf H)) :=
    fun h ↦ (continuous_entropyPowerOf.tendsto _).comp h
  have hev : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  exact ⟨le_of_tendsto_of_tendsto ((hlim hH₁).add (hlim hH₂)) (hlim hH₃)
      (hev.mono fun n hn ↦ (hblock n hn).1),
    le_of_tendsto (hlim hH₃) (hev.mono fun n hn ↦ (hblock n hn).2)⟩

/-- The entropy power inequality for independent stationary sequences: the sum has an entropy per
sample `H₃`, and its entropy power satisfies `N̄₁ + N̄₂ ≤ N̄₃ ≤ N₁ + N₂`. The existence of `H₃`
follows from the stationarity: the block entropies of the sum are subadditive, and per sample they
are at least those of the first sequence, by the entropy power inequality for the blocks; Fekete's
lemma gives the limit. -/
theorem HasDiffEntropyRate.exists_entropyPowerOf_add_le {X Z : ℤ → Ω → ℝ}
    {p q r : (n : ℕ) → (Fin n → ℝ) → ℝ} {H₁ H₂ : ℝ}
    (hH₁ : HasDiffEntropyRate p H₁) (hH₂ : HasDiffEntropyRate q H₂)
    (hX : ∀ k, Measurable (X k)) (hZ : ∀ k, Measurable (Z k))
    (hind : IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ Z k ω) P)
    (hXstat : IsStationarySequence X P) (hZstat : IsStationarySequence Z P)
    (hX₂ : Integrable (fun ω ↦ X 0 ω ^ 2) P) (hZ₂ : Integrable (fun ω ↦ Z 0 ω ^ 2) P)
    (hp : HasBlockDensities X P p) (hq : HasBlockDensities Z P q)
    (hr : HasBlockDensities (fun k ω ↦ X k ω + Z k ω) P r)
    (hpint : ∀ n, Integrable fun x ↦ negMulLog (p n x))
    (hqint : ∀ n, Integrable fun x ↦ negMulLog (q n x)) :
    ∃ H₃ : ℝ, HasDiffEntropyRate r H₃ ∧
      entropyPowerOf H₁ + entropyPowerOf H₂ ≤ entropyPowerOf H₃ ∧
        entropyPowerOf H₃ ≤ (∫ ω, X 0 ω ^ 2 ∂P) + ∫ ω, Z 0 ω ^ 2 ∂P := by
  suffices h : ∃ H₃ : ℝ, HasDiffEntropyRate r H₃ by
    obtain ⟨H₃, hH₃⟩ := h
    exact ⟨H₃, hH₃, hH₁.entropyPowerOf_add_le hH₂ hH₃ hX hZ hind hXstat hZstat hX₂ hZ₂ hp hq hr
      hpint hqint⟩
  have hrint : ∀ n, Integrable fun x ↦ negMulLog (r n x) := fun n ↦
    (integrable_negMulLog_convDensity
      ((hp.isDensityOf n).isProbDensity (measurable_sampleBlock hX n))
      ((hq.isDensityOf n).isProbDensity (measurable_sampleBlock hZ n)) (hqint n)
      (secondMoment_block hX hXstat hX₂ hp n).1 (secondMoment_block hZ hZstat hZ₂ hq n).1).congr
        ((blockDensity_add_ae_eq hX hZ hind hp hq hr n).mono fun x hx ↦ by simp only [hx])
  have hsub : Subadditive fun n ↦ diffEntropy (r n) :=
    hr.diffEntropy_add_le (fun k ↦ (hX k).add (hZ k)) (hXstat.add hZstat hX hZ hind) hrint
  obtain ⟨L, hL⟩ := hH₁.bddBelow_range
  refine ⟨_, hsub.tendsto_lim ⟨min L 0, ?_⟩⟩
  rintro _ ⟨n, rfl⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  refine (min_le_left _ _).trans ((hL ⟨n, rfl⟩).trans (le_of_not_gt fun h ↦ ?_))
  have h1 := (entropyPowerOf_block_add_le hX hZ hind hXstat hZstat hX₂ hZ₂ hp hq hr hpint hqint
    hn).1
  have h2 := entropyPowerOf_mono h.le
  have h3 := entropyPowerOf_pos (diffEntropy (q n) / n)
  dsimp only at h2
  linarith

end InformationTheory
