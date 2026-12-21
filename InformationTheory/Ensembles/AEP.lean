module

public import InformationTheory.Ensembles.EquipartitionCells

/-! # The asymptotic equipartition property for densities

For a stationary ergodic sequence of real samples whose blocks of `n` successive samples have
densities `p n` with finite entropies, and whose entropy per sample `H` is finite,
`-log p n (X 0, …, X (n - 1)) / n` tends to `H` almost surely: the Shannon–McMillan–Breiman
theorem for densities, due to Barron (1985), with another proof by Algoet and Cover (1988). The
proof here compares `p n` with mixtures of products of block densities, and covers the orbit by
blocks.

In probability: for large `n`, apart from a set of probability less than `δ`,
`|-log p n / n - H| < ε`. This has a proof of its own, by a division of the line into small cells
and the property for sequences with finitely many letters
(`InformationTheory.IsOrbitDensity.tendsto_measure_abs_infoRate_sub_of_ergodic`).

Consequently, if `V n q` is the smallest volume of a set of `ℝⁿ` that carries probability `q`
under the law of the block of `n` samples, `log (V n q) / n → H` for every `q ∈ (0, 1)`.

## Main definitions

* `InformationTheory.minVolume`

## Main statements

* `InformationTheory.tendsto_neg_log_blockDensity_div`: the almost sure convergence.
* `InformationTheory.tendsto_measure_abs_neg_log_blockDensity_div_sub`: the convergence in
  probability.
* `InformationTheory.tendsto_log_minVolume_div`: the volume of the sets of high probability.
-/

@[expose] public section

open MeasureTheory Real Filter Topology

namespace InformationTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℤ → Ω → ℝ} {p : (n : ℕ) → (Fin n → ℝ) → ℝ} {H : ℝ}

/-- Block densities may be replaced by measurable functions, equal to them almost everywhere, with
the same entropies and the same values at the blocks, almost surely. -/
theorem HasBlockDensities.exists_isOrbitDensity {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    {T : Ω' → Ω'} (hT : MeasurePreserving T Q Q) {x : Ω' → ℝ} (hx : Measurable x)
    (hb : ∀ n, IsDensityOf (p n) (orbitBlock T x n) Q volume)
    (hint : ∀ n, Integrable fun y ↦ negMulLog (p n y)) :
    ∃ p' : (n : ℕ) → (Fin n → ℝ) → ℝ, IsOrbitDensity T x p' Q ∧ (∀ n, p n =ᵐ[volume] p' n) ∧
      (∀ n, diffEntropy (p' n) = diffEntropy (p n)) := by
  choose p' h1 h2 h3 using fun n ↦ (hb n).exists_measurable
  refine ⟨p', ⟨hT, hx, h1, fun n ↦ (hb n).congr (h2 n) (h3 n), fun n ↦ (hint n).congr ?_⟩, h3,
    fun n ↦ integral_congr_ae ?_⟩
  · filter_upwards [h3 n] with y hy
    rw [hy]
  · filter_upwards [h3 n] with y hy
    rw [hy]

omit [IsProbabilityMeasure P] in
/-- The block densities of a sequence are those of the coordinates of its law. -/
theorem HasBlockDensities.isDensityOf_sampleLaw (hX : ∀ k, Measurable (X k))
    (hp : HasBlockDensities X P p) (n : ℕ) :
    IsDensityOf (p n) (orbitBlock sampleShift (fun x : ℤ → ℝ ↦ x 0) n) (sampleLaw X P) volume := by
  refine ⟨(hp n).1, (hp n).2.1, ?_⟩
  have hm0 : Measurable fun ω (k : ℤ) ↦ X k ω := Measurable.of_eval fun k ↦ hX _
  have hm : Measurable (orbitBlock sampleShift (fun x : ℤ → ℝ ↦ x 0) n) :=
    Measurable.of_eval fun i ↦ (measurable_pi_apply 0).comp (measurable_sampleShift.iterate i)
  rw [sampleLaw, Measure.map_map hm hm0, ← (hp n).2.2]
  congr 1
  ext ω i
  simp [orbitBlock, iterate_sampleShift, sampleBlock]

/-- **The Shannon–McMillan–Breiman theorem for densities.** For a stationary ergodic sequence of
samples with block densities of finite entropy and entropy `H` per sample,
`-log p n (X 0, …, X (n - 1)) / n → H` almost surely. The theorem is due to Barron (1985).

Proof by comparison with mixtures of products of block densities, with Birkhoff's theorem for the
upper bound and a cover of the orbit by blocks of small cost for the lower bound
(`IsOrbitDensity.ae_tendsto_infoRate_of_ergodic`). -/
theorem tendsto_neg_log_blockDensity_div (hX : ∀ k, Measurable (X k))
    (herg : IsErgodicSequence X P) (hp : HasBlockDensities X P p)
    (hint : ∀ n, Integrable fun x ↦ negMulLog (p n x)) (hH : HasDiffEntropyRate p H) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ -log (p n (sampleBlock X n ω)) / n) atTop (𝓝 H) := by
  have hm0 : Measurable fun ω (k : ℤ) ↦ X k ω := Measurable.of_eval fun k ↦ hX _
  have : IsProbabilityMeasure (sampleLaw X P) :=
    inferInstanceAs (IsProbabilityMeasure (P.map _))
  obtain ⟨p', h1, h2, h3⟩ := HasBlockDensities.exists_isOrbitDensity herg.toMeasurePreserving
    (measurable_pi_apply 0) (hp.isDensityOf_sampleLaw hX) hint
  have h4 := h1.ae_tendsto_infoRate_of_ergodic herg (H := H) (by
    simp only [h3]; exact hH)
  have h5 : ∀ᵐ ω ∂P, ∀ n, p n (sampleBlock X n ω) = p' n (sampleBlock X n ω) :=
    ae_all_iff.2 fun n ↦ (hp.isDensityOf n).ae_comp (q := fun y ↦ p n y = p' n y)
      (measurable_sampleBlock hX n) ((h2 n).mono fun y hy _ ↦ hy)
  filter_upwards [ae_of_ae_map hm0.aemeasurable h4, h5] with ω h6 h7
  refine h6.congr fun n ↦ ?_
  rw [h7 n, infoRate]
  congr 4
  ext i
  simp [orbitBlock, iterate_sampleShift, sampleBlock]

/-- The asymptotic equipartition property for densities, in probability: for every `ε > 0` the
probability that `|-log p n (X 0, …, X (n - 1)) / n - H| ≥ ε` tends to `0`.

Proof by a division of the line into small cells: the property for the stationary sequence of the
cells, which has finitely many letters, gives a limit in `L¹`, and the limit is constant because the
sequence is ergodic (`IsOrbitDensity.tendsto_measure_abs_infoRate_sub_of_ergodic`). -/
theorem tendsto_measure_abs_neg_log_blockDensity_div_sub (hX : ∀ k, Measurable (X k))
    (herg : IsErgodicSequence X P) (hp : HasBlockDensities X P p)
    (hint : ∀ n, Integrable fun x ↦ negMulLog (p n x)) (hH : HasDiffEntropyRate p H) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P {ω | ε ≤ |-log (p n (sampleBlock X n ω)) / n - H|}) atTop (𝓝 0) := by
  have hm0 : Measurable fun ω (k : ℤ) ↦ X k ω := Measurable.of_eval fun k ↦ hX _
  have : IsProbabilityMeasure (sampleLaw X P) :=
    inferInstanceAs (IsProbabilityMeasure (P.map _))
  obtain ⟨p', h1, h2, h3⟩ := HasBlockDensities.exists_isOrbitDensity herg.toMeasurePreserving
    (measurable_pi_apply 0) (hp.isDensityOf_sampleLaw hX) hint
  have h4 := h1.tendsto_measure_abs_infoRate_sub_of_ergodic herg (H := H) (by
    simp only [h3]; exact hH) hε
  refine h4.congr fun n ↦ ?_
  have hm : Measurable (infoRate sampleShift (fun x : ℤ → ℝ ↦ x 0) p' n) :=
    ((h1.measurable n).comp (h1.measurable_orbitBlock n)).log.neg.div_const _
  have hms : MeasurableSet {y : ℤ → ℝ |
      ε ≤ |infoRate sampleShift (fun x : ℤ → ℝ ↦ x 0) p' n y - H|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hm.sub_const H))
  rw [sampleLaw, Measure.map_apply hm0 hms]
  refine measure_congr ?_
  filter_upwards [(hp.isDensityOf n).ae_comp (q := fun y ↦ p n y = p' n y)
    (measurable_sampleBlock hX n) ((h2 n).mono fun y hy _ ↦ hy)] with ω h7
  have h8 : orbitBlock sampleShift (fun x : ℤ → ℝ ↦ x 0) n (fun k ↦ X k ω) =
      sampleBlock X n ω := by
    ext i
    simp [orbitBlock, iterate_sampleShift, sampleBlock]
  change ε ≤ |infoRate sampleShift (fun x : ℤ → ℝ ↦ x 0) p' n (fun k ↦ X k ω) - H| ↔
    ε ≤ |-log (p n (sampleBlock X n ω)) / n - H|
  rw [infoRate, h8, h7]

/-- The smallest volume of a measurable set of `ℝⁿ` of probability at least `q` under `μ`. -/
noncomputable def minVolume {n : ℕ} (μ : Measure (Fin n → ℝ)) (q : ℝ) : ENNReal :=
  ⨅ (A : Set (Fin n → ℝ)) (_ : MeasurableSet A) (_ : ENNReal.ofReal q ≤ μ A), volume A

/-- If `-log p n / n → H` in probability at the blocks `Y n` of densities `p n` on `ℝⁿ`, then for
`0 < q < 1` the smallest volume `V n q` of a set of probability `q` satisfies `log (V n q) / n → H`.
The set where `p n ≥ e^{-n(H + ε)}` has probability near `1` and volume at most `e^{n(H + ε)}`; a
set of probability `q` has probability at least `q / 2` in common with the set where `p n ≤ e^{-n(H
- ε)}`, hence a volume at least `(q / 2) e^{n(H - ε)}`. -/
theorem tendsto_log_minVolume_div_of_tendsto_measure {Y : (n : ℕ) → Ω → (Fin n → ℝ)}
    (hY : ∀ n, Measurable (Y n)) (hp : ∀ n, IsDensityOf (p n) (Y n) P volume)
    (hA : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P {ω | ε ≤ |-log (p n (Y n ω)) / n - H|}) atTop (𝓝 0))
    {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    Tendsto (fun n : ℕ ↦ log (minVolume (P.map (Y n)) q).toReal / n) atTop (𝓝 H) := by
  refine Metric.tendsto_atTop'.2 fun ε hε ↦ ?_
  -- the good event has probability at least `1 - η`
  set η := min (1 - q) (q / 2) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  have hsmall : ∀ᶠ n : ℕ in atTop, |log (q / 2)| / n < ε / 2 :=
    (tendsto_const_div_atTop_nhds_zero_nat _).eventually (gt_mem_nhds (by positivity))
  obtain ⟨M, hM⟩ := eventually_atTop.1 (((hA (ε / 2) (by positivity)).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.2 hη0))).and (hsmall.and (eventually_gt_atTop 0)))
  refine ⟨M, fun n hn ↦ ?_⟩
  obtain ⟨h1, h2, hn0⟩ := hM n hn.le
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  obtain ⟨g, hgm, hg0, hpg⟩ := (hp n).exists_measurable
  have hg := (hp n).congr hg0 hpg
  have hbad : P {ω | ε / 2 ≤ |-log (g (Y n ω)) / n - H|} < ENNReal.ofReal η := by
    refine lt_of_le_of_lt (measure_mono_ae ?_) h1
    filter_upwards [(hp n).ae_comp (q := fun y ↦ p n y = g y) (hY n)
      (hpg.mono fun y hy _ ↦ hy)] with ω hω h
    rw [hω]
    exact h
  set a := exp (-(n * (H + ε / 2))) with ha
  set b := exp (-(n * (H - ε / 2))) with hb
  have ha0 : 0 < a := exp_pos _
  have hb0 : 0 < b := exp_pos _
  -- the values of the density on the good event
  set S : Set (Fin n → ℝ) := {y | a ≤ g y ∧ g y ≤ b} with hS
  have hSm : MeasurableSet S :=
    (measurableSet_le measurable_const hgm).inter (measurableSet_le hgm measurable_const)
  have hSc : (P.map (Y n)) Sᶜ < ENNReal.ofReal η := by
    rw [Measure.map_apply (hY n) hSm.compl]
    refine lt_of_le_of_lt (measure_mono_ae ?_) hbad
    filter_upwards [hg.ae_pos (hY n)] with ω hpos hω
    by_contra hcon
    change ¬ (ε / 2 ≤ |-log (g (Y n ω)) / n - H|) at hcon
    rw [not_le, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, div_lt_iff₀ hn', lt_div_iff₀ hn']
      at hcon
    refine hω ⟨?_, ?_⟩
    · rw [ha, ← le_log_iff_exp_le hpos]; nlinarith [hcon.2]
    · rw [hb, ← log_le_iff_le_exp hpos]; nlinarith [hcon.1]
  have hlaw : ∀ B, MeasurableSet B → (P.map (Y n)) B = ∫⁻ y in B, ENNReal.ofReal (g y) :=
    fun B hB ↦ by rw [hg.map_eq, withDensity_apply _ hB]
  -- upper bound
  have hup : minVolume (P.map (Y n)) q ≤ ENNReal.ofReal a⁻¹ := by
    have hSq : ENNReal.ofReal q ≤ (P.map (Y n)) S := by
      have h3 := prob_add_prob_compl (μ := P.map (Y n)) hSm
      have h4 : ENNReal.ofReal q + ENNReal.ofReal η ≤ 1 := by
        rw [← ENNReal.ofReal_add hq₀.le hη0.le, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith [min_le_left (1 - q) (q / 2)])
      by_contra hcon
      rw [not_le] at hcon
      have h5 := ENNReal.add_lt_add hcon hSc
      rw [h3] at h5
      exact absurd h4 (not_le.2 h5)
    refine (iInf_le_of_le S (iInf_le_of_le hSm (iInf_le_of_le hSq le_rfl))).trans ?_
    have h6 : ENNReal.ofReal a * volume S ≤ 1 := by
      rw [← setLIntegral_const]
      calc _ ≤ ∫⁻ y in S, ENNReal.ofReal (g y) :=
            setLIntegral_mono' hSm fun y hy ↦ ENNReal.ofReal_le_ofReal hy.1
        _ = (P.map (Y n)) S := (hlaw S hSm).symm
        _ ≤ 1 := prob_le_one
    rw [ENNReal.ofReal_inv_of_pos ha0]
    rwa [ENNReal.le_inv_iff_mul_le, mul_comm]
  -- lower bound
  have hlow : ENNReal.ofReal (q / 2 * b⁻¹) ≤ minVolume (P.map (Y n)) q := by
    refine le_iInf fun B ↦ le_iInf fun hB ↦ le_iInf fun hBq ↦ ?_
    have h3 : ENNReal.ofReal (q / 2) ≤ (P.map (Y n)) (B ∩ S) := by
      by_contra hcon
      rw [not_le] at hcon
      have h4 : (P.map (Y n)) B ≤ (P.map (Y n)) (B ∩ S) + (P.map (Y n)) Sᶜ := by
        refine (measure_mono ?_).trans (measure_union_le _ _)
        intro y hy
        by_cases hyS : y ∈ S
        · exact Or.inl ⟨hy, hyS⟩
        · exact Or.inr hyS
      have h5 := (hBq.trans h4).trans_lt (ENNReal.add_lt_add hcon hSc)
      rw [← ENNReal.ofReal_add (by linarith) hη0.le] at h5
      have h6 := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 h5
      linarith [min_le_right (1 - q) (q / 2)]
    have h4 : (P.map (Y n)) (B ∩ S) ≤ ENNReal.ofReal b * volume B := by
      rw [hlaw _ (hB.inter hSm)]
      calc _ ≤ ∫⁻ _ in B ∩ S, ENNReal.ofReal b :=
            setLIntegral_mono' (hB.inter hSm) fun y hy ↦ ENNReal.ofReal_le_ofReal hy.2.2
        _ = ENNReal.ofReal b * volume (B ∩ S) := setLIntegral_const _ _
        _ ≤ _ := by gcongr; exact Set.inter_subset_left
    have h5 := h3.trans h4
    rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_inv_of_pos hb0, ← div_eq_mul_inv,
      ENNReal.div_le_iff' (ENNReal.ofReal_pos.2 hb0).ne' ENNReal.ofReal_ne_top]
    exact h5
  set V := (minVolume (P.map (Y n)) q).toReal with hV
  have hVtop : minVolume (P.map (Y n)) q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup
  have hV1 : V ≤ a⁻¹ := ENNReal.toReal_le_of_le_ofReal (by positivity) hup
  have hV2 : q / 2 * b⁻¹ ≤ V := (ENNReal.ofReal_le_iff_le_toReal hVtop).1 hlow
  have hV0 : 0 < V := lt_of_lt_of_le (by positivity) hV2
  have l1 : log V ≤ n * (H + ε / 2) := by
    have := log_le_log hV0 hV1
    rwa [ha, ← exp_neg, neg_neg, log_exp] at this
  have l2 : log (q / 2) + n * (H - ε / 2) ≤ log V := by
    have := log_le_log (by positivity) hV2
    rwa [log_mul (by positivity) (by positivity), hb, ← exp_neg, neg_neg, log_exp] at this
  have l3 := neg_abs_le (log (q / 2))
  rw [div_lt_iff₀ hn'] at h2
  rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, div_lt_iff₀ hn', lt_div_iff₀ hn']
  constructor <;> nlinarith

/-- For `0 < q < 1`, the smallest volume `V n q` of a set of probability `q` for the block of `n`
samples satisfies `log (V n q) / n → H`. -/
theorem tendsto_log_minVolume_div (hX : ∀ k, Measurable (X k))
    (herg : IsErgodicSequence X P) (hp : HasBlockDensities X P p)
    (hint : ∀ n, Integrable fun x ↦ negMulLog (p n x)) (hH : HasDiffEntropyRate p H) {q : ℝ}
    (hq₀ : 0 < q) (hq₁ : q < 1) :
    Tendsto (fun n : ℕ ↦ log (minVolume (P.map (sampleBlock X n)) q).toReal / n) atTop
      (𝓝 H) :=
  tendsto_log_minVolume_div_of_tendsto_measure (measurable_sampleBlock hX) hp.isDensityOf
    (fun _ hε ↦ tendsto_measure_abs_neg_log_blockDensity_div_sub hX herg hp hint hH hε) hq₀ hq₁

end InformationTheory
