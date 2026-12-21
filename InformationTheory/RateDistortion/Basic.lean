module

public import InformationTheory.ContinuousChannel.Basic
public import InformationTheory.EntropyPower.Basic
public import InformationTheory.RateDistortion.GaussianSystem
public import InformationTheory.RateDistortion.IndependentSamples
public import InformationTheory.RateDistortion.WhiteError

/-! # The rate of a source relative to a fidelity criterion

A fidelity criterion is given by a distance function `ρ(x, y)`, how bad it is to receive `y` when
`x` is sent; a system of transmission is a Markov kernel `κ` from the messages to the recovered
messages, and its fidelity is the average `∫∫ ρ(x, y) dP(x, y)` over the joint law
`P = μ ⊗ₘ κ`, for the source law `μ`. The rate of the source for the fidelity `v` is the least
mutual information of the systems of fidelity exactly `v` (`rateAtFidelity`), and `⊤` when no
system has the fidelity `v`.

For a source of `2W` samples per unit of time, the messages of duration `T` are the blocks of
`n = ⌊2WT⌋` samples, with the laws `ν n` and the distance functions `ρ n`; the rate per unit of time
is `R = lim_{T → ∞} R_{⌊2WT⌋}(v) / T` (`HasRatePerTime`). The mean square error of two blocks is
`(1/n) ∑ᵢ (xᵢ - yᵢ)²` (`meanSqError`); a distance `d` on single samples gives the block distance
`(1/n) ∑ᵢ d(xᵢ, yᵢ)` (`blockDistortion`). For independent samples with a common law, the rate of
the blocks is `n` times the rate of one sample.

For white Gaussian noise of power `Q` on `n` samples and the mean square error `N`, the rate is
`(n/2) log (Q / N)` for `N ≤ Q` and `0` for `N ≥ Q`. For a source of density `p` on `ℝⁿ` with
entropy power `Q₁` and average power `Q` per sample, `(n/2) log (Q₁ / N) ≤ R ≤ (n/2) log (Q / N)`:
the lower bound because the entropy of `x` given `y` is at most `(n/2) log 2πeN` when the mean
square error is `N`, with equality when the error is white Gaussian noise independent of `y`, the
upper bound by a Gaussian test channel.

## Main definitions

* `InformationTheory.rateAtFidelity`
* `InformationTheory.HasRatePerTime`
* `InformationTheory.meanSqError`, `InformationTheory.blockDistortion`

## Main statements

* `InformationTheory.rateAtFidelity_pi`: independent samples.
* `InformationTheory.condDiffEntropy_le_of_meanSqError`,
  `InformationTheory.condDiffEntropy_eq_of_whiteError`: the largest equivocation for a given mean
  square error, attained by a white Gaussian error.
* `InformationTheory.rateAtFidelity_whiteNoise_meanSqError`: white Gaussian noise;
  `InformationTheory.exists_kernel_whiteNoise_meanSqError`: a system that attains the rate.
* `InformationTheory.ofReal_le_rateAtFidelity_meanSqError`,
  `InformationTheory.rateAtFidelity_meanSqError_le`,
  `InformationTheory.rateAtFidelity_meanSqError_le_of_power`: the bounds for any source.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal

namespace InformationTheory

section Rate

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The rate of the source of law `μ` for the fidelity `v` measured by the distance function `ρ`:
the greatest lower bound of the mutual information of `μ ⊗ₘ κ` over the Markov kernels `κ` (the
systems of transmission, `κ x` the law of the recovered message when `x` is sent) whose fidelity
`∫ ρ d(μ ⊗ₘ κ)` is `v`. -/
noncomputable def rateAtFidelity (μ : Measure α) (ρ : α → β → ℝ) (v : ℝ) : ℝ≥0∞ :=
  ⨅ (κ : Kernel α β) (_ : IsMarkovKernel κ) (_ : Integrable (fun z ↦ ρ z.1 z.2) (μ ⊗ₘ κ))
    (_ : ∫ z, ρ z.1 z.2 ∂(μ ⊗ₘ κ) = v), mutualInfoMeasure (μ ⊗ₘ κ)

end Rate

/-- The rate per unit of time of a source of `2W` samples per unit of time, with the laws `ν n` of
its blocks of `n` samples and the distance functions `ρ n`, for the fidelity `v`: the real number
`R ≥ 0` with `R = lim_{T → ∞} R_{⌊2WT⌋}(v) / T`. -/
def HasRatePerTime (ν : (n : ℕ) → Measure (Fin n → ℝ))
    (ρ : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (W v R : ℝ) : Prop :=
  0 ≤ R ∧ Tendsto (fun T : ℝ ↦ rateAtFidelity (ν ⌊2 * W * T⌋₊) (ρ ⌊2 * W * T⌋₊) v /
    ENNReal.ofReal T) atTop (𝓝 (ENNReal.ofReal R))

variable {n : ℕ}

/-- The mean square error `(1/n) ∑ᵢ (xᵢ - yᵢ)²` of two blocks of `n` samples. -/
noncomputable def meanSqError (x y : Fin n → ℝ) : ℝ :=
  (∑ i, (x i - y i) ^ 2) / n

/-- The block distance `(1/n) ∑ᵢ d(xᵢ, yᵢ)` given by a distance `d` on single samples. -/
noncomputable def blockDistortion (d : ℝ → ℝ → ℝ) (x y : Fin n → ℝ) : ℝ :=
  (∑ i, d (x i) (y i)) / n

/-- The block distance of a continuous distance is measurable. -/
theorem measurable_uncurry_blockDistortion {d : ℝ → ℝ → ℝ}
    (hd : Continuous (Function.uncurry d)) (n : ℕ) :
    Measurable (Function.uncurry (blockDistortion (n := n) d)) := by
  have : Continuous (Function.uncurry (blockDistortion (n := n) d)) := by
    unfold blockDistortion
    refine Continuous.div_const (continuous_finsetSum _ fun i _ ↦ ?_) _
    exact hd.comp (((continuous_apply i).comp continuous_fst).prodMk
      ((continuous_apply i).comp continuous_snd) : Continuous fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦
        (z.1 i, z.2 i))
  exact this.measurable

theorem meanSqError_eq_blockDistortion (x y : Fin n → ℝ) :
    meanSqError x y = blockDistortion (fun a b ↦ (a - b) ^ 2) x y :=
  rfl

/-- For independent samples with the common law `μ₀` and the block distance of a nonnegative
distance `d`, the rate of the blocks of `n ≥ 1` samples is `n` times the rate of one sample. -/
theorem rateAtFidelity_pi (hn : 0 < n) (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    {d : ℝ → ℝ → ℝ} (hd : Measurable (Function.uncurry d)) (hd₀ : ∀ x y, 0 ≤ d x y) (v : ℝ) :
    rateAtFidelity (Measure.pi fun _ : Fin n ↦ μ₀) (blockDistortion d) v =
      n * rateAtFidelity μ₀ d v := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hd₂ : Measurable fun z : ℝ × ℝ ↦ d z.1 z.2 := hd
  have hsum : ∀ (P : Measure ((Fin n → ℝ) × (Fin n → ℝ))),
      (∀ i, Integrable (fun z ↦ d (z.1 i) (z.2 i)) P) ↔
        Integrable (fun z ↦ blockDistortion d z.1 z.2) P := fun P ↦ by
    refine ⟨fun h ↦ (integrable_finsetSum _ fun i _ ↦ h i).div_const _, fun h i ↦ ?_⟩
    refine (h.mul_const (n : ℝ)).mono' (hd₂.comp (measurable_pair_apply i)).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (hd₀ _ _), blockDistortion, div_mul_cancel₀ _ hn']
    exact Finset.single_le_sum (f := fun i ↦ d (z.1 i) (z.2 i)) (fun _ _ ↦ hd₀ _ _)
      (Finset.mem_univ i)
  apply le_antisymm
  · -- each sample through its own copy of a system for one sample
    rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl (by simpa using hn.ne'))
      (Or.inl (ENNReal.natCast_ne_top n))]
    refine le_iInf fun κ₁ ↦ le_iInf fun hκ₁ ↦ le_iInf fun hi ↦ le_iInf fun hv ↦ ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl (by simpa using hn.ne'))
      (Or.inl (ENNReal.natCast_ne_top n)), mul_comm]
    obtain ⟨κ, hκ, hκ'⟩ := exists_isMemorylessKernel κ₁ n
    have hmap := map_arrowProd_pi_compProd μ₀ κ₁ κ hκ'
    have hint : ∀ i, Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ d (z.1 i) (z.2 i))
        ((Measure.pi fun _ : Fin n ↦ μ₀) ⊗ₘ κ) ∧
        ∫ z : (Fin n → ℝ) × (Fin n → ℝ), d (z.1 i) (z.2 i)
          ∂((Measure.pi fun _ : Fin n ↦ μ₀) ⊗ₘ κ) = v := fun i ↦ by
      have hp := measurePreserving_eval (fun _ : Fin n ↦ μ₀ ⊗ₘ κ₁) i
      have hm : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ d (z.1 i) (z.2 i) :=
        hd₂.comp (measurable_pair_apply (n := n) i)
      have he := (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).measurable
      rw [← hmap]
      constructor
      · exact (integrable_map_measure hm.aestronglyMeasurable he.aemeasurable).2
          (hp.integrable_comp_of_integrable hi)
      · rw [integral_map he.aemeasurable hm.aestronglyMeasurable, ← hv]
        have h := integral_map (μ := Measure.pi fun _ : Fin n ↦ μ₀ ⊗ₘ κ₁)
          hp.measurable.aemeasurable (f := fun z : ℝ × ℝ ↦ d z.1 z.2) hd₂.aestronglyMeasurable
        rw [hp.map_eq] at h
        exact h.symm
    rw [← mutualInfoMeasure_pi_compProd μ₀ κ₁ κ hκ']
    refine iInf_le_of_le κ <| iInf_le_of_le hκ <|
      iInf_le_of_le ((hsum _).1 fun i ↦ (hint i).1) <| iInf_le_of_le ?_ le_rfl
    simp only [blockDistortion]
    rw [integral_div, integral_finsetSum _ fun i _ ↦ (hint i).1,
      Finset.sum_congr rfl fun i _ ↦ (hint i).2]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · -- the average pair of a system on blocks
    refine le_iInf fun κ ↦ le_iInf fun hκ ↦ le_iInf fun hi ↦ le_iInf fun hv ↦ ?_
    set P := (Measure.pi fun _ : Fin n ↦ μ₀) ⊗ₘ κ with hP
    have hfst : P.fst = Measure.pi fun _ ↦ μ₀ := Measure.fst_compProd _ _
    refine le_trans ?_ (mul_mutualInfoMeasure_averagePair_le hn P μ₀ hfst)
    have hA := isProbabilityMeasure_averagePair hn P
    have hdis : μ₀ ⊗ₘ (averagePair P).condKernel = averagePair P := by
      conv_lhs => rw [← fst_averagePair hn μ₀ hfst]
      exact (averagePair P).disintegrate _
    have hint := (hsum P).2 hi
    gcongr
    refine iInf_le_of_le (averagePair P).condKernel <| iInf_le_of_le inferInstance <|
      iInf_le_of_le (by rw [hdis]; exact integrable_averagePair hn hd₂ hint) <|
        iInf_le_of_le ?_ (by rw [hdis])
    rw [hdis, integral_averagePair hd₂ hint, ← hv, ← integral_div]
    rfl

/-- For a joint density `j(x, y)` on `ℝⁿ × ℝⁿ` (`n ≥ 1`) with mean square error `N`,
`∫∫ j(x, y) ∑ᵢ (xᵢ - yᵢ)² = n N`, the entropy of `x` when `y` is known is at most
`(n/2) log 2πeN`, the value when `x - y` is white Gaussian noise of power `N` independent of `y`. -/
theorem condDiffEntropy_le_of_meanSqError (hn : 0 < n) {j : (Fin n → ℝ) × (Fin n → ℝ) → ℝ}
    (hj : IsProbDensity j (volume.prod volume))
    (hint : Integrable (fun z ↦ negMulLog (j z)) (volume.prod volume))
    (hint₂ : Integrable fun y ↦ negMulLog (densitySnd j volume y)) {N : ℝ} (hN : 0 < N)
    (herr : ∫ z, j z * ∑ i, (z.1 i - z.2 i) ^ 2 ∂(volume.prod volume) = n * N) :
    condDiffEntropy (fun z ↦ j z.swap) volume volume ≤ n / 2 * log (2 * π * exp 1 * N) :=
  condDiffEntropy_le_of_sum_sq_error hn hj hint hint₂ hN herr

/-- The largest entropy of `x` given `y` for a given mean square error is attained when `x - y` is
white Gaussian noise independent of `y`: for a density `g` of `y` and the joint density
`j(x, y) = g(y) ∏ᵢ φ_N(xᵢ - yᵢ)`, the mean square error is `N` and the entropy of `x` when `y` is
known is `(n/2) log 2πeN`. -/
theorem condDiffEntropy_eq_of_whiteError {g : (Fin n → ℝ) → ℝ} (hg : IsProbDensity g)
    {N : ℝ} (hN : 0 < N) :
    ∫ z : (Fin n → ℝ) × (Fin n → ℝ),
        (g z.2 * ∏ i, gaussianPDFReal 0 N.toNNReal (z.1 i - z.2 i)) * ∑ i, (z.1 i - z.2 i) ^ 2
          ∂(volume.prod volume) = n * N ∧
      condDiffEntropy (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦
          g z.1 * ∏ i, gaussianPDFReal 0 N.toNNReal (z.2 i - z.1 i)) volume volume =
        n / 2 * log (2 * π * exp 1 * N) :=
  integral_and_condDiffEntropy_whiteError hg hN

/-- For a source of density `p` on `ℝⁿ` (`n ≥ 1`) with finite entropy, the rate for the mean square
error `N` is at least `(n/2) log (Q₁ / N)`, with `Q₁` the entropy power of `p` per sample. -/
theorem ofReal_le_rateAtFidelity_meanSqError (hn : 0 < n) {p : (Fin n → ℝ) → ℝ}
    (hp : IsProbDensity p) (hint : Integrable fun x ↦ negMulLog (p x)) {N : ℝ} (hN : 0 < N) :
    ENNReal.ofReal (n / 2 * log (entropyPower p / N)) ≤
      rateAtFidelity (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) meanSqError N := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set μ : Measure (Fin n → ℝ) := volume.withDensity fun x ↦ ENNReal.ofReal (p x) with hμ
  have hμp : IsProbabilityMeasure μ := hp.isProbabilityMeasure_withDensity
  refine le_iInf fun κ ↦ le_iInf fun hκ ↦ le_iInf fun hi ↦ le_iInf fun hv ↦ ?_
  set P := μ ⊗ₘ κ with hP
  have hPfst : P.fst = μ := Measure.fst_compProd _ _
  by_cases hfin : mutualInfoMeasure P = ⊤
  · rw [hfin]; exact le_top
  -- the joint law has a density with respect to `dx q(dy)`, `q` the law of `y`
  set q := P.snd with hq
  set M := μ.prod q with hM
  set V := (volume : Measure (Fin n → ℝ)).prod q with hV
  rw [mutualInfoMeasure, hPfst] at hfin
  obtain ⟨hPM, hll⟩ := klDiv_ne_top_iff.1 hfin
  have hpm : AEMeasurable (fun x ↦ ENNReal.ofReal (p x)) volume :=
    hp.2.1.aemeasurable.ennreal_ofReal
  have hpV : AEMeasurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ ENNReal.ofReal (p z.1)) V :=
    hpm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hMV : M = V.withDensity fun z ↦ ENNReal.ofReal (p z.1) := by
    rw [hM, hμ, prod_withDensity_left₀ hpm]
  have hMV' : M ≪ V := hMV ▸ withDensity_absolutelyContinuous _ _
  have hPV : P ≪ V := hPM.trans hMV'
  set j : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun z ↦ (P.rnDeriv V z).toReal with hj
  have hjm : Measurable j := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hj0 : ∀ z, 0 ≤ j z := fun z ↦ ENNReal.toReal_nonneg
  have hPj : P = V.withDensity fun z ↦ ENNReal.ofReal (j z) := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq _ _ hPV]
    exact withDensity_congr_ae ((Measure.rnDeriv_lt_top P V).mono fun z hz ↦
      (ENNReal.ofReal_toReal hz.ne).symm)
  have hjd : IsProbDensity j V := by
    refine ⟨hj0, Measure.integrable_toReal_rnDeriv, ?_⟩
    rw [hj, Measure.integral_toReal_rnDeriv hPV]
    simp
  -- its marginal densities are `p` and `1`
  have hfst : densityFst j q =ᵐ[volume] p := by
    have h := fst_withDensity_ofReal hjd
    rw [← hPj, hPfst, hμ] at h
    have h1 := (withDensity_eq_iff hpm hjd.densityFst.2.1.aemeasurable.ennreal_ofReal
      (by rw [hp.lintegral_ofReal]; exact ENNReal.one_ne_top)).1 h
    filter_upwards [h1] with x hx
    rw [← ENNReal.toReal_ofReal (hp.1 x), hx, ENNReal.toReal_ofReal (hjd.densityFst.1 x)]
  have hsnd : densitySnd j volume =ᵐ[q] fun _ ↦ 1 := by
    have h := snd_withDensity_ofReal hjd
    rw [← hPj, ← hq] at h
    have h' : q.withDensity (fun _ ↦ (1 : ℝ≥0∞)) =
        q.withDensity fun y ↦ ENNReal.ofReal (densitySnd j volume y) := by
      rw [← h]; exact withDensity_one
    have h1 := (withDensity_eq_iff aemeasurable_const
      hjd.densitySnd.2.1.aemeasurable.ennreal_ofReal (by simp)).1 h'
    filter_upwards [h1] with y hy
    rw [← ENNReal.toReal_ofReal (hjd.densitySnd.1 y), ← hy, ENNReal.toReal_one]
  have hint₂ : Integrable (fun y ↦ negMulLog (densitySnd j volume y)) q :=
    (integrable_zero _ _ _).congr (hsnd.mono fun y hy ↦ by simp [hy])
  have hint₁ : Integrable (fun x ↦ negMulLog (densityFst j q x)) :=
    hint.congr (hfst.mono fun x hx ↦ by simp only [hx])
  -- finite information and finite `H(x)` give a finite joint entropy
  have hlogp : Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ log (p z.1)) P := by
    have h1 : Integrable (fun x ↦ log (p x)) μ := by
      rw [hμ, integrable_withDensity_ofReal_iff hp.2.1.aemeasurable hp.1]
      exact hint.neg.congr (Eventually.of_forall fun x ↦ by simp [negMulLog])
    rw [← hPfst] at h1
    exact (integrable_map_measure h1.1 measurable_fst.aemeasurable).1 h1
  have hllV : llr P V =ᵐ[P] fun z ↦ llr P M z + log (p z.1) := by
    have h1 : M.rnDeriv V =ᵐ[V] fun z ↦ ENNReal.ofReal (p z.1) := by
      conv_lhs => rw [hMV]
      exact Measure.rnDeriv_withDensity₀ _ hpV
    have h2 : ∀ᵐ z ∂P, 0 < p z.1 := by
      have h3 : ∀ᵐ x ∂P.fst, 0 < p x := by
        rw [hPfst]; exact ae_withDensity_ofReal_pos hp.2.1.aemeasurable
      exact ae_of_ae_map measurable_fst.aemeasurable h3
    filter_upwards [hPV.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := V) hPM), hPV.ae_le h1, h2,
      Measure.rnDeriv_pos hPM, hPM.ae_le (Measure.rnDeriv_lt_top P M)] with z h3 h4 h5 h6 h7
    simp only [llr]
    rw [← h3, Pi.mul_apply, h4, ENNReal.toReal_mul, ENNReal.toReal_ofReal h5.le,
      log_mul (ENNReal.toReal_pos h6.ne' h7.ne).ne' h5.ne']
  have hjint : Integrable (fun z ↦ negMulLog (j z)) V := by
    have h1 : Integrable (llr P V) P := (hll.add hlogp).congr hllV.symm
    have h2 : Integrable (fun z ↦ j z * llr P V z) V := by
      rw [← integrable_withDensity_ofReal_iff hjm.aemeasurable hj0, ← hPj]
      exact h1
    exact h2.neg.congr (Eventually.of_forall fun z ↦ by simp [negMulLog, llr, hj])
  -- the mean square error
  have herr : ∫ z, j z * ∑ i, (z.1 i - z.2 i) ^ 2 ∂V = n * N := by
    rw [← integral_withDensity_ofReal hjm.aemeasurable hj0, ← hPj, ← hv, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only [meanSqError]
    field_simp
  -- `I = H(x) - H_y(x)`, and `H_y(x)` is at most its value for a white error
  have hc := condDiffEntropy_le_of_sum_sq_error hn hjd hjint hint₂ hN herr
  have hI := (mutualInfoMeasure_withDensity_eq_diffEntropy_sub hjd hjint hint₁ hint₂).1
  rw [← hPj] at hI
  rw [hI]
  refine ENNReal.ofReal_le_ofReal ?_
  have hH : diffEntropy (densityFst j q) = diffEntropy p :=
    integral_congr_ae (hfst.mono fun x hx ↦ by simp only [hx])
  rw [hH]
  have hEP : log (entropyPower p / N) = 2 * (diffEntropy p / n) - log (2 * π * exp 1 * N) := by
    rw [entropyPower, entropyPowerOf, div_div, log_div (exp_pos _).ne' (by positivity), log_exp]
  rw [hEP]
  have : (n : ℝ) / 2 * (2 * (diffEntropy p / n) - log (2 * π * exp 1 * N)) =
      diffEntropy p - n / 2 * log (2 * π * exp 1 * N) := by field_simp
  rw [this]
  linarith

/-- For a source on `ℝⁿ` (`n ≥ 1`) of finite power `Q` per sample, the system `y = c x + z`, with
`z` white Gaussian noise of power `v` independent of `x`, has the mean square error
`(1 - c)² Q + v`. -/
theorem integral_meanSqError_gaussianSystem (hn : 0 < n) {μ : Measure (Fin n → ℝ)}
    [IsProbabilityMeasure μ] (h₂ : Integrable (fun x : Fin n → ℝ ↦ ∑ i, x i ^ 2) μ) {Q : ℝ}
    (hQ : ∫ x, ∑ i, x i ^ 2 ∂μ = n * Q) {v : ℝ} (hv : 0 ≤ v) (c : ℝ) :
    Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ meanSqError z.1 z.2)
        (μ ⊗ₘ gaussianSystem n c v) ∧
      ∫ z : (Fin n → ℝ) × (Fin n → ℝ), meanSqError z.1 z.2 ∂(μ ⊗ₘ gaussianSystem n c v) =
        (1 - c) ^ 2 * Q + v := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨h1, h2⟩ := integral_sum_sq_gaussianSystem h₂ hv 1 (-1) c
  have he : ∀ z : (Fin n → ℝ) × (Fin n → ℝ), meanSqError z.1 z.2 =
      (∑ i, (1 * z.1 i + -1 * z.2 i) ^ 2) / n := fun z ↦ by
    rw [meanSqError]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [he]
  refine ⟨h1.div_const _, ?_⟩
  rw [integral_div, h2, hQ]
  field_simp
  ring

/-- For a source on `ℝⁿ` (`n ≥ 1`) of finite power `Q` per sample and `N ≥ Q`, the system whose
recovered message is white Gaussian noise of power `N - Q` independent of `x` has the mean square
error `N` and no mutual information. -/
theorem exists_kernel_meanSqError_of_power_le (hn : 0 < n) {μ : Measure (Fin n → ℝ)}
    [IsProbabilityMeasure μ] (h₂ : Integrable (fun x : Fin n → ℝ ↦ ∑ i, x i ^ 2) μ) {Q : ℝ}
    (hQ : ∫ x, ∑ i, x i ^ 2 ∂μ = n * Q) {N : ℝ} (hQN : Q ≤ N) :
    ∃ κ : Kernel (Fin n → ℝ) (Fin n → ℝ), IsMarkovKernel κ ∧
      Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ meanSqError z.1 z.2) (μ ⊗ₘ κ) ∧
      ∫ z : (Fin n → ℝ) × (Fin n → ℝ), meanSqError z.1 z.2 ∂(μ ⊗ₘ κ) = N ∧
      mutualInfoMeasure (μ ⊗ₘ κ) = 0 := by
  obtain ⟨h1, h2⟩ := integral_meanSqError_gaussianSystem hn h₂ hQ (sub_nonneg.2 hQN) 0
  refine ⟨gaussianSystem n 0 (N - Q), inferInstance, h1, by rw [h2]; ring, ?_⟩
  have h3 : gaussianSystem n 0 (N - Q) = Kernel.const _ (whiteNoise n (N - Q)) := by
    ext1 x
    rw [gaussianSystem_apply, Kernel.const_apply]
    simp
  rw [h3, Measure.compProd_const, mutualInfoMeasure, Measure.fst_prod, Measure.snd_prod, klDiv_self]

/-- For a source on `ℝⁿ` (`n ≥ 1`) of finite power `Q > 0` per sample, the rate for the mean square
error `N > 0` is at most `(n/2) log (Q / N)`, by the test channel `y = (1 - N/Q) x + z` with `z`
white Gaussian noise of power `N (1 - N/Q)` independent of `x`, whose divergence from the product
with white noise of power `Q - N` is this value; it is `0` for `N ≥ Q`, by an independent recovered
message of power `N - Q`. -/
theorem rateAtFidelity_meanSqError_le_of_power (hn : 0 < n) {μ : Measure (Fin n → ℝ)}
    [IsProbabilityMeasure μ] (h₂ : Integrable (fun x : Fin n → ℝ ↦ ∑ i, x i ^ 2) μ) {Q : ℝ}
    (hQ : ∫ x, ∑ i, x i ^ 2 ∂μ = n * Q) {N : ℝ} (hN : 0 < N) :
    rateAtFidelity μ meanSqError N ≤ ENNReal.ofReal (n / 2 * log (Q / N)) := by
  rcases le_or_gt Q N with hQN | hQN
  · obtain ⟨κ, hκ, hi, hv, hI⟩ := exists_kernel_meanSqError_of_power_le hn h₂ hQ hQN
    exact iInf_le_of_le κ <| iInf_le_of_le hκ <| iInf_le_of_le hi <| iInf_le_of_le hv <|
      hI.le.trans zero_le
  · have hQ0 : 0 < Q := hN.trans hQN
    have hw : 0 < Q - N := sub_pos.2 hQN
    have hc : 1 - N / Q = (Q - N) / Q := by field_simp
    have hv : 0 < N * (1 - N / Q) := by rw [hc]; positivity
    obtain ⟨h1, h2⟩ := integral_meanSqError_gaussianSystem hn h₂ hQ hv.le (1 - N / Q)
    replace h2 := h2.trans (show (1 - (1 - N / Q)) ^ 2 * Q + N * (1 - N / Q) = N by
      field_simp; ring)
    refine iInf_le_of_le (gaussianSystem n (1 - N / Q) (N * (1 - N / Q))) <|
      iInf_le_of_le inferInstance <| iInf_le_of_le h1 <| iInf_le_of_le h2 ?_
    refine (mutualInfoMeasure_gaussianSystem_le h₂ _ hv hw).trans_eq ?_
    congr 1
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rw [hQ, hc]
    have h4 : (Q - N) / (N * ((Q - N) / Q)) = Q / N := by field_simp
    rw [h4]
    field_simp
    ring

/-- For a source of density `p` on `ℝⁿ` (`n ≥ 1`) with finite power `Q` per sample, the rate for
the mean square error `N > 0` is at most `(n/2) log (Q / N)`: for `N ≤ Q` by the test channel
`y = (1 - N/Q) x + z` with `z` white Gaussian noise of power `N (1 - N/Q)`, independent of `x`, and
for `N ≥ Q` the rate is `0`, by an independent recovered message of power `N - Q`. -/
theorem rateAtFidelity_meanSqError_le (hn : 0 < n) {p : (Fin n → ℝ) → ℝ} (hp : IsProbDensity p)
    (h₂ : Integrable fun x ↦ (∑ i, x i ^ 2) * p x) {N : ℝ} (hN : 0 < N) :
    rateAtFidelity (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) meanSqError N ≤
      ENNReal.ofReal (n / 2 * log (averagePower p / N)) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have := hp.isProbabilityMeasure_withDensity
  refine rateAtFidelity_meanSqError_le_of_power hn ?_ ?_ hN
  · rw [integrable_withDensity_ofReal_iff hp.2.1.aemeasurable hp.1]
    simpa only [mul_comm] using h₂
  · rw [integral_withDensity_ofReal hp.2.1.aemeasurable hp.1, averagePower, mul_div_cancel₀ _ hn']
    simp only [mul_comm]

/-- The sum of independent white Gaussian noises of powers `a` and `b` is white Gaussian noise of
power `a + b`. -/
theorem convDensity_whiteNoiseDensity {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    convDensity (whiteNoiseDensity (n := n) a) (whiteNoiseDensity b) =
      whiteNoiseDensity (a + b) := by
  have h : ∀ {N : ℝ}, 0 < N → whiteNoiseDensity (n := n) N =
      gaussianDensity (N⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) := fun hN ↦
    (gaussianDensity_inv_smul_one hN).symm
  have hpd : ∀ {N : ℝ}, 0 < N → (N⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := fun hN ↦
    Matrix.PosDef.one.smul (inv_pos.2 hN)
  have hinv : ∀ {N : ℝ}, 0 < N → (N • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
      N⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := fun hN ↦
    Matrix.inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hN.ne', one_smul])
  rw [h ha, h hb, h (add_pos ha hb), convDensity_gaussianDensity (hpd ha) (hpd hb),
    hinv (inv_pos.2 ha), hinv (inv_pos.2 hb), inv_inv, inv_inv, ← add_smul, hinv (add_pos ha hb)]

/-- For white Gaussian noise of power `Q > 0` on `n ≥ 1` samples and the mean square error `N > 0`,
a system of mutual information `(n/2) log (Q / N)`, which is `0` when `N ≥ Q`. For `N < Q` the
recovered message `y` is white Gaussian noise of power `Q - N` and `x = y + z`, with `z` white
Gaussian noise of power `N` independent of `y`; for `N ≥ Q` it is white Gaussian noise of power
`N - Q` independent of `x`. -/
theorem exists_kernel_whiteNoise_meanSqError (hn : 0 < n) {Q N : ℝ} (hQ : 0 < Q) (hN : 0 < N) :
    ∃ κ : Kernel (Fin n → ℝ) (Fin n → ℝ), IsMarkovKernel κ ∧
      Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ meanSqError z.1 z.2) (whiteNoise n Q ⊗ₘ κ) ∧
      ∫ z : (Fin n → ℝ) × (Fin n → ℝ), meanSqError z.1 z.2 ∂(whiteNoise n Q ⊗ₘ κ) = N ∧
      mutualInfoMeasure (whiteNoise n Q ⊗ₘ κ) = ENNReal.ofReal (n / 2 * log (Q / N)) := by
  rcases le_or_gt Q N with hQN | hQN
  · have h := moments_whiteNoise_of_nonneg (n := n) hQ.le
    have hi : Integrable (fun x : Fin n → ℝ ↦ ∑ i, x i ^ 2) (whiteNoise n Q) :=
      integrable_finsetSum _ fun i _ ↦ (h i).2.1
    obtain ⟨κ, hκ, h1, h2, h3⟩ := exists_kernel_meanSqError_of_power_le hn hi (Q := Q) (by
      rw [integral_finsetSum _ fun i _ ↦ (h i).2.1, Finset.sum_congr rfl fun i _ ↦ (h i).2.2.2]
      simp) hQN
    refine ⟨κ, hκ, h1, h2, h3.trans (ENNReal.ofReal_of_nonpos ?_).symm⟩
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (log_nonpos (by positivity) ((div_le_one hN).2 hQN))
  · -- the recovered message `y` is white noise of power `Q - N`, and `x = y + z` with `z` white
    -- noise of power `N` independent of `y`
    have hQN' : 0 < Q - N := sub_pos.2 hQN
    have hgd := isProbDensity_whiteNoiseDensity (n := n) hQN'
    obtain ⟨hgint, -⟩ := diffEntropy_whiteNoiseDensity (n := n) hQN'
    obtain ⟨hQint, hQH⟩ := diffEntropy_whiteNoiseDensity (n := n) hQ
    set j : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun z ↦
      whiteNoiseDensity (Q - N) z.2 * whiteNoiseDensity N (z.1 - z.2) with hj
    have hjd : IsProbDensity j (volume.prod volume) := isProbDensity_whiteError hgd hN
    have hfst : densityFst j volume = whiteNoiseDensity Q :=
      convDensity_whiteNoiseDensity hQN' hN |>.trans (by rw [sub_add_cancel])
    have hsnd : densitySnd j volume = whiteNoiseDensity (Q - N) := densitySnd_whiteError hN
    set P := (volume.prod volume).withDensity fun z ↦ ENNReal.ofReal (j z) with hP
    have hPp : IsProbabilityMeasure P := hjd.isProbabilityMeasure_withDensity
    have hPfst : P.fst = whiteNoise n Q := by
      rw [hP, fst_withDensity_ofReal hjd, hfst, whiteNoise_eq_withDensity_whiteNoiseDensity hQ]
    have hdis : whiteNoise n Q ⊗ₘ P.condKernel = P := by
      rw [← hPfst]; exact P.disintegrate _
    obtain ⟨herr, hcond⟩ := integral_and_condDiffEntropy_whiteError hgd hN
    have herr' : ∫ z, j z * meanSqError z.1 z.2 ∂(volume.prod volume) = N := by
      have h1 : ∀ z : (Fin n → ℝ) × (Fin n → ℝ), j z * meanSqError z.1 z.2 =
          (j z * ∑ i, (z.1 i - z.2 i) ^ 2) / n := fun z ↦ by rw [meanSqError, mul_div_assoc]
      simp_rw [h1]
      rw [integral_div, herr]
      field_simp
    have hmi := (mutualInfoMeasure_withDensity_eq_diffEntropy_sub hjd
      (integrable_negMulLog_whiteError hgd hgint hN) (by rw [hfst]; exact hQint)
      (by rw [hsnd]; exact hgint)).1
    rw [hfst, hQH] at hmi
    have hmi' : mutualInfoMeasure P = ENNReal.ofReal (n / 2 * log (Q / N)) := by
      rw [hP, hmi]
      congr 1
      change n / 2 * log (2 * π * Q) + n / 2 - condDiffEntropy (fun z ↦
        whiteNoiseDensity (Q - N) z.1 * whiteNoiseDensity N (z.2 - z.1)) volume volume = _
      rw [hcond, log_div hQ.ne' hN.ne', log_mul (x := 2 * π) (by positivity) hQ.ne',
        log_mul (x := 2 * π * exp 1) (by positivity) hN.ne',
        log_mul (x := 2 * π) (by positivity) (by positivity), log_exp]
      ring
    refine ⟨P.condKernel, inferInstance, ?_, ?_, by rw [hdis, hmi']⟩
    · rw [hdis, hP, integrable_withDensity_ofReal_iff hjd.2.1.aemeasurable hjd.1]
      by_contra h
      rw [integral_undef h] at herr'
      exact hN.ne herr'
    · rw [hdis, hP, integral_withDensity_ofReal hjd.2.1.aemeasurable hjd.1, herr']

/-- The rate of white Gaussian noise of power `Q > 0` on `n ≥ 1` samples for the mean square error
`N > 0` is `(n/2) log (Q / N)` when `N ≤ Q`, and `0` when `N ≥ Q` (an independent recovered message
of power `N - Q` has the mean square error `N`). Proof: `R = H(x) - max H_y(x)`, the maximum being
`(n/2) log 2πeN`, attained when the recovered message `y` is white Gaussian noise of power `Q - N`
and `x = y + z` with `z` white Gaussian noise of power `N` independent of `y`. -/
theorem rateAtFidelity_whiteNoise_meanSqError (hn : 0 < n) {Q N : ℝ} (hQ : 0 < Q) (hN : 0 < N) :
    rateAtFidelity (whiteNoise n Q) meanSqError N = ENNReal.ofReal (n / 2 * log (Q / N)) := by
  apply le_antisymm
  · obtain ⟨κ, hκ, hi, hv, hI⟩ := exists_kernel_whiteNoise_meanSqError hn hQ hN
    exact iInf_le_of_le κ <| iInf_le_of_le hκ <| iInf_le_of_le hi <| iInf_le_of_le hv hI.le
  · -- `H(x) - H_y(x)` is least when the error is white noise
    obtain ⟨hint, hH⟩ := diffEntropy_whiteNoiseDensity (n := n) hQ
    have h := ofReal_le_rateAtFidelity_meanSqError hn (isProbDensity_whiteNoiseDensity hQ) hint hN
    have hp : entropyPower (whiteNoiseDensity (n := n) Q) = Q := by
      rw [entropyPower_eq_mul_exp hn hQ, sub_self, mul_zero, exp_zero, mul_one]
    rwa [hp, ← whiteNoise_eq_withDensity_whiteNoiseDensity hQ] at h

end InformationTheory
