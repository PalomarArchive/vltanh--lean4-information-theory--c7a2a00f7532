module

public import InformationTheory.Ensembles.FilterDensity

/-! # The output of a filter has an entropy

Let `X` be a stationary sequence of finite power with block densities of finite entropy and the
entropy `H₁` per sample. The output of a real filter of square integrable frequency response `R`,
with almost no zero and with `log |R|` integrable, has block densities of finite entropy, and the
entropy `H₁ + ∫ log |R|` per sample (`HasDiffEntropyRate.exists_of_isFilterOutput`).

The densities come from a bound of the relative entropy. A block of the output is, up to a sequence
`s` of zero entropy per sample, a block `w` of a sequence for which `E f(w)` is bounded over the
bounded functions `f` with `∫ γ e^f ≤ 1`, `γ` the standard Gaussian density (`HasGaussBound`). Hence
`E f(w + s)` is bounded over the bounded `f` with `∫ e^f dν ≤ 1`, `ν` the law of the sum of a
standard Gaussian vector and of an independent copy of `s`. The functions `f = M 1_A` with
`ν(A) = 0` show that the law of `w + s` is absolutely continuous with respect to `ν`, hence to the
Lebesgue measure. As `ν` is at most `K` times the Lebesgue measure, the functions
`f = min (log⁺ (q / K), M)` bound the integral of `q log⁺ (q / K)` for the density `q` of `w + s`;
the finite power bounds the integral of the negative part of `q log q`
(`exists_isDensityOf_of_forall_continuous`).

## Main statements

* `InformationTheory.exists_isDensityOf_of_forall_continuous`
* `InformationTheory.HasGaussBound.exists_isDensityOf`
* `InformationTheory.exists_hasBlockDensities_output`
* `InformationTheory.HasDiffEntropyRate.exists_of_isFilterOutput`
* `InformationTheory.HasBlockDensities.ae_eq`: block densities are unique up to null sets.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace InformationTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

section Density

/-- **Densities from a bound of the relative entropy.** Let `Y` be a random vector of finite second
moments, and `ν` a probability measure, at most `K` times the Lebesgue measure. If `E F(Y) ≤ c` for
all bounded continuous `F` with `∫ e^F dν ≤ 1`, then `Y` has a density of finite entropy. -/
theorem exists_isDensityOf_of_forall_continuous [IsProbabilityMeasure P] {m : ℕ}
    {Y : Ω → Fin m → ℝ} (hY : Measurable Y) {ν : Measure (Fin m → ℝ)} [IsProbabilityMeasure ν]
    {K : ℝ≥0} (hK : ν ≤ (K : ℝ≥0∞) • (volume : Measure (Fin m → ℝ))) {c : ℝ}
    (hF : ∀ F : (Fin m → ℝ) →ᵇ ℝ, ∫ v, exp (F v) ∂ν ≤ 1 → ∫ ω, F (Y ω) ∂P ≤ c)
    (h₂ : Integrable (fun ω ↦ ∑ i, Y ω i ^ 2) P) :
    ∃ q : (Fin m → ℝ) → ℝ, IsDensityOf q Y P volume ∧ Integrable fun x ↦ negMulLog (q x) := by
  have : IsProbabilityMeasure (P.map Y) := inferInstanceAs (IsProbabilityMeasure (P.map _))
  have hK0 : (0 : ℝ) < K := by
    refine NNReal.coe_pos.2 (pos_iff_ne_zero.2 fun h ↦ ?_)
    have h1 := hK Set.univ
    simp [h] at h1
  -- the bound for bounded measurable functions
  have hb : ∀ {f : (Fin m → ℝ) → ℝ}, Measurable f → ∀ {C : ℝ}, (∀ v, |f v| ≤ C) →
      ∫ v, f v ∂(P.map Y) ≤ c + log (∫ v, exp (f v) ∂ν) := fun hf _ hC ↦
    integral_le_add_log_of_forall_continuous (fun F h ↦ by
      rw [integral_map hY.aemeasurable F.continuous.measurable.aestronglyMeasurable]
      exact hF F h) hf hC
  -- absolute continuity, by the functions `M 1_A`
  have hac : P.map Y ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun A hA hA0 ↦ ?_
    have h1 : ∀ M : ℕ, M * (P.map Y).real A ≤ c := fun M ↦ by
      have h2 := hb (f := A.indicator fun _ ↦ (M : ℝ)) (measurable_const.indicator hA) (C := M)
        fun v ↦ by
          by_cases hv : v ∈ A
          · rw [Set.indicator_of_mem hv, Nat.abs_cast]
          · rw [Set.indicator_of_notMem hv, abs_zero]; exact Nat.cast_nonneg M
      have h3 : ∫ v, exp (A.indicator (fun _ ↦ (M : ℝ)) v) ∂ν = 1 := by
        have h4 : (fun v ↦ exp (A.indicator (fun _ ↦ (M : ℝ)) v)) =ᵐ[ν] fun _ ↦ 1 := by
          filter_upwards [measure_eq_zero_iff_ae_notMem.1 hA0] with v hv
          rw [Set.indicator_of_notMem hv, exp_zero]
        rw [integral_congr_ae h4]
        simp
      rw [h3, log_one, add_zero, integral_indicator hA, setIntegral_const, smul_eq_mul,
        mul_comm] at h2
      exact h2
    by_contra hcon
    have h2 : 0 < (P.map Y).real A := measureReal_nonneg.lt_of_ne' fun h ↦
      hcon ((measureReal_eq_zero_iff (measure_ne_top _ _)).1 h)
    obtain ⟨M, hM⟩ := exists_nat_gt (c / (P.map Y).real A)
    rw [div_lt_iff₀ h2] at hM
    exact absurd (h1 M) (not_le.2 hM)
  have hac' : P.map Y ≪ volume := hac.trans ((Measure.absolutelyContinuous_of_le hK).trans
    Measure.smul_absolutelyContinuous)
  -- the density
  set q : (Fin m → ℝ) → ℝ := fun x ↦ ((P.map Y).rnDeriv volume x).toReal with hq
  have hqm : Measurable q := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hq0 : ∀ x, 0 ≤ q x := fun x ↦ ENNReal.toReal_nonneg
  have hd : IsDensityOf q Y P volume := by
    refine ⟨hq0, hqm.aemeasurable, ?_⟩
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq _ _ hac']
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.rnDeriv_ne_top (P.map Y) volume] with x hx
    rw [hq, ENNReal.ofReal_toReal hx]
  have hprob := hd.isProbDensity hY
  -- the positive part of `log (q / K)`
  set g : (Fin m → ℝ) → ℝ := fun x ↦ log (max (q x / K) 1) with hg
  have hgm : Measurable g := measurable_log.comp ((hqm.div_const _).max measurable_const)
  have hg0 : ∀ x, 0 ≤ g x := fun x ↦ log_nonneg (le_max_right _ _)
  have hexp : ∀ x, exp (g x) ≤ q x / K + 1 := fun x ↦ by
    rw [hg, exp_log (zero_lt_one.trans_le (le_max_right _ _))]
    have := div_nonneg (hq0 x) hK0.le
    exact max_le (by linarith) (by linarith)
  have hIexp : ∫⁻ x, ENNReal.ofReal (q x / K + 1) ∂ν ≤ 2 := by
    have h1 : ∀ x, ENNReal.ofReal (q x / K + 1) = (K : ℝ≥0∞)⁻¹ * ENNReal.ofReal (q x) + 1 :=
      fun x ↦ by
        rw [ENNReal.ofReal_add (div_nonneg (hq0 x) hK0.le) zero_le_one, ENNReal.ofReal_one,
          div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.2 hK0.le), ENNReal.ofReal_inv_of_pos hK0,
          ENNReal.ofReal_coe_nnreal]
    have hKe : (K : ℝ≥0∞) ≠ 0 := by
      rw [Ne, ENNReal.coe_eq_zero]; exact fun h ↦ hK0.ne' (by rw [h]; rfl)
    simp_rw [h1]
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul _ hqm.ennreal_ofReal]
    have h2 : ∫⁻ x, ENNReal.ofReal (q x) ∂ν ≤ K := by
      refine (lintegral_mono' hK le_rfl).trans (le_of_eq ?_)
      rw [lintegral_smul_measure, ← ofReal_integral_eq_lintegral_ofReal hprob.2.1 (ae_of_all _ hq0),
        hprob.2.2, ENNReal.ofReal_one, smul_eq_mul, mul_one]
    calc _ ≤ (K : ℝ≥0∞)⁻¹ * K + 1 := by gcongr
      _ = 2 := by rw [ENNReal.inv_mul_cancel hKe ENNReal.coe_ne_top, one_add_one_eq_two]
  -- the truncations of `g`
  have htrunc : ∀ M : ℕ, ∫⁻ x, ENNReal.ofReal (min (g x) M) ∂(P.map Y) ≤
      ENNReal.ofReal (c + log 2) := fun M ↦ by
    have hfm : Measurable fun x ↦ min (g x) M := hgm.min measurable_const
    have hf0 : ∀ x, 0 ≤ min (g x) M := fun x ↦ le_min (hg0 x) (Nat.cast_nonneg M)
    have hfC : ∀ x, |min (g x) M| ≤ M := fun x ↦ by
      rw [abs_of_nonneg (hf0 x)]; exact min_le_right _ _
    have h1 := hb hfm hfC
    have hle : ∀ x, exp (min (g x) M) ≤ q x / K + 1 := fun x ↦
      (exp_le_exp.2 (min_le_left _ _)).trans (hexp x)
    have h2 : ∫ x, exp (min (g x) M) ∂ν ≤ 2 := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (exp_pos _).le)
        (measurable_exp.comp hfm).aestronglyMeasurable]
      refine ENNReal.toReal_le_of_le_ofReal zero_le_two (le_trans (lintegral_mono fun x ↦
        ENNReal.ofReal_le_ofReal (hle x)) (hIexp.trans (le_of_eq (by simp))))
    have h3 : 0 < ∫ x, exp (min (g x) M) ∂ν := by
      have h4 := integral_mono (μ := ν) (integrable_const (1 : ℝ))
        (Integrable.of_bound (measurable_exp.comp hfm).aestronglyMeasurable (exp M)
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, Function.comp_apply, abs_exp]
            exact exp_le_exp.2 (min_le_right _ _)))
        fun x ↦ one_le_exp (hf0 x)
      simp only [integral_const, probReal_univ, one_smul, Function.comp_apply] at h4
      linarith
    rw [← ofReal_integral_eq_lintegral_ofReal
      (Integrable.of_bound hfm.aestronglyMeasurable _ (ae_of_all _ hfC)) (ae_of_all _ hf0)]
    exact ENNReal.ofReal_le_ofReal (h1.trans (by linarith [log_le_log h3 h2]))
  have hgi : Integrable g (P.map Y) := by
    refine ⟨hgm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hg0)).2 ?_⟩
    have h1 : ∀ x, ENNReal.ofReal (g x) =
        liminf (fun M : ℕ ↦ ENNReal.ofReal (min (g x) M)) atTop := fun x ↦ by
      refine (Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)).symm
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (g x)] with M hM
      rw [min_eq_left hM]
    simp_rw [h1]
    have h2 := lintegral_liminf_le (μ := P.map Y) (u := atTop)
      fun M : ℕ ↦ (hgm.min (measurable_const (a := (M : ℝ)))).ennreal_ofReal
    refine (h2.trans ?_).trans_lt (ENNReal.ofReal_lt_top (r := c + log 2))
    exact (liminf_le_liminf (Eventually.of_forall htrunc)).trans_eq (liminf_const _)
  have hqg : Integrable fun x ↦ q x * g x :=
    (hd.integrable_comp_iff hY hgm.aemeasurable).1 (hgi.comp_measurable hY)
  have h₂' : Integrable fun x : Fin m → ℝ ↦ (∑ i, x i ^ 2) * q x := by
    have h := (hd.integrable_comp_iff hY (f := fun x : Fin m → ℝ ↦ ∑ i, x i ^ 2)
      (by fun_prop : Continuous _).aemeasurable).1 h₂
    exact h.congr (ae_of_all _ fun x ↦ mul_comm _ _)
  refine ⟨q, hd, integrable_negMulLog_of_integrable_max hq0 hqm.aestronglyMeasurable h₂' ?_⟩
  refine Integrable.mono' (hqg.add (hprob.2.1.mul_const |log K|))
    ((continuous_negMulLog.measurable.comp hqm).neg.max measurable_const).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [norm_of_nonneg (le_max_right _ _), Pi.add_apply]
  refine max_le ?_ (add_nonneg (mul_nonneg (hq0 x) (hg0 x)) (mul_nonneg (hq0 x) (abs_nonneg _)))
  rw [negMulLog, neg_mul, neg_neg, ← mul_add]
  rcases (hq0 x).eq_or_lt with h0 | h0
  · simp [← h0]
  · refine mul_le_mul_of_nonneg_left ?_ h0.le
    have h1 : log (q x / K) ≤ g x := log_le_log (div_pos h0 hK0) (le_max_left _ _)
    rw [log_div h0.ne' hK0.ne'] at h1
    linarith [le_abs_self (log K)]

/-- The standard Gaussian law on `ℝᴺ` is at most a multiple of the Lebesgue measure. -/
theorem exists_stdGaussLaw_le (N : ℕ) :
    ∃ K : ℝ≥0, stdGaussLaw N ≤ (K : ℝ≥0∞) • (volume : Measure (Fin N → ℝ)) := by
  refine ⟨((√(2 * π * (1 : ℝ).toNNReal))⁻¹ ^ N).toNNReal, ?_⟩
  rw [stdGaussLaw, ← withDensity_const]
  refine withDensity_mono (ae_of_all _ fun v ↦ ?_)
  have h := prod_gaussianPDFReal_le 1 N v
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) h)
  simp only [stdGauss, Real.toNNReal_one]

variable [IsProbabilityMeasure P] {σ : ℤ → Ω → Ω} {w s x : Ω → ℝ} {c : ℝ}

/-- If `x = w + s`, where `w` has the bound `c` and `s` is singular, the blocks of `x` have
densities of finite entropy. -/
theorem HasGaussBound.exists_isDensityOf (h : IsShiftAction σ P) (hw : HasGaussBound (σ 1) w c P)
    (hwm : Measurable w) (hs : MemLp s 2 P) (hsm : Measurable s) (hsing : IsSingularSequence σ s P)
    (hx : MemLp x 2 P) (hxm : Measurable x) (hxws : ∀ ω, x ω = w ω + s ω) (N : ℕ) :
    ∃ q : (Fin N → ℝ) → ℝ, IsDensityOf q (orbitBlock (σ 1) x N) P volume ∧
      Integrable fun y ↦ negMulLog (q y) := by
  have hT := h.preserving 1
  have hbm : ∀ {z : Ω → ℝ}, Measurable z → Measurable (orbitBlock (σ 1) z N) := fun hz ↦
    Measurable.of_eval fun i ↦ hz.comp (hT.measurable.iterate i)
  have h₂ : Integrable (fun ω ↦ ∑ i, orbitBlock (σ 1) x N ω i ^ 2) P :=
    integrable_finsetSum _ fun i _ ↦ (hx.comp_measurePreserving (hT.iterate i)).integrable_sq
  rcases N.eq_zero_or_pos with rfl | hN
  · refine exists_isDensityOf_of_map_le (hbm hxm) (C := 1) (Measure.le_iff.2 fun A _ ↦ ?_) h₂
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp
    · rw [Subsingleton.eq_univ_of_nonempty hA]
      have : IsProbabilityMeasure (P.map (orbitBlock (σ 1) x 0)) :=
        inferInstanceAs (IsProbabilityMeasure (P.map _))
      rw [measure_univ]
      simp [volume_pi]
  have hsb := hbm hsm
  have : IsProbabilityMeasure (P.map (orbitBlock (σ 1) s N)) :=
    inferInstanceAs (IsProbabilityMeasure (P.map _))
  set ρ := (stdGaussLaw N).prod (P.map (orbitBlock (σ 1) s N)) with hρ
  have hadd : Measurable fun z : (Fin N → ℝ) × (Fin N → ℝ) ↦ z.1 + z.2 := measurable_add
  have : IsProbabilityMeasure (ρ.map fun z ↦ z.1 + z.2) :=
    inferInstanceAs (IsProbabilityMeasure (ρ.map _))
  obtain ⟨K, hK⟩ := exists_stdGaussLaw_le N
  refine exists_isDensityOf_of_forall_continuous (hbm hxm) (ν := ρ.map fun z ↦ z.1 + z.2) (K := K)
    ?_ (c := N * c) (fun F hF ↦ ?_) h₂
  · refine map_add_le_of_indepFun measurable_fst measurable_snd ?_ ?_
    · exact indepFun_prod measurable_id measurable_id
    · rw [hρ, Measure.map_fst_prod, measure_univ, one_smul]; exact hK
  · have h1 := hw.integral_le_of_singular h hwm hs hsm hsing hN
      (F.compContinuous ⟨fun z : (Fin N → ℝ) × (Fin N → ℝ) ↦ z.1 + z.2, continuous_add⟩) (by
        rw [integral_map hadd.aemeasurable
          (by fun_prop : Continuous fun v ↦ exp (F v)).aestronglyMeasurable] at hF
        exact hF)
    refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun ω ↦ ?_))) h1
    have h2 : orbitBlock (σ 1) x N ω = orbitBlock (σ 1) w N ω + orbitBlock (σ 1) s N ω := by
      ext i; simp [orbitBlock, hxws]
    simp only [h2]
    rfl

end Density

section Output

variable [IsProbabilityMeasure P] {X Z : ℤ → Ω → ℝ} {p q q' : (n : ℕ) → (Fin n → ℝ) → ℝ}
  {H₁ : ℝ} {R : ℝ → ℂ}

omit [IsProbabilityMeasure P] in
/-- Block densities are unique up to null sets. -/
theorem HasBlockDensities.ae_eq [IsFiniteMeasure P] (hq : HasBlockDensities Z P q)
    (hq' : HasBlockDensities Z P q') (n : ℕ) : q n =ᵐ[volume] q' n := by
  have h1 := (withDensity_eq_iff_of_sigmaFinite (hq n).2.1.ennreal_ofReal
    (hq' n).2.1.ennreal_ofReal).1 ((hq n).2.2.symm.trans (hq' n).2.2)
  filter_upwards [h1] with x hx
  exact (ENNReal.ofReal_eq_ofReal_iff ((hq n).1 x) ((hq' n).1 x)).1 hx

/-- **The output of a filter has densities.** Let `X` be a stationary sequence of finite power with
block densities of finite entropy, the entropy per sample of the blocks being at least `r` for
arbitrarily long blocks. The output of a real filter of square integrable frequency response `R`,
with almost no zero and with `log |R|` integrable, has block densities of finite entropy. -/
theorem exists_hasBlockDensities_output {r : ℝ}
    (hr : ∃ᶠ n : ℕ in atTop, r ≤ diffEntropy (p n) / n) (hX : ∀ k, Measurable (X k))
    (hstat : IsStationarySequence X P) (h₂ : Integrable (fun ω ↦ X 0 ω ^ 2) P)
    (hp : HasBlockDensities X P p) (hpint : ∀ n, Integrable fun x ↦ negMulLog (p n x))
    (hR : MemLp R 2 (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))))
    (hRconj : ∀ ν, R (-ν) = (starRingEnd ℂ) (R ν))
    (hlog : IntervalIntegrable (fun ν ↦ log ‖R ν‖) volume (-1 / 2) (1 / 2))
    (hR₀ : ∀ᵐ ν ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))), R ν ≠ 0)
    (hZ : IsFilterOutput (fun j ↦ (impulseResponse R j).re) X Z P) :
    ∃ q : (n : ℕ) → (Fin n → ℝ) → ℝ, HasBlockDensities Z P q ∧
      ∀ n, Integrable fun x ↦ negMulLog (q n x) := by
  have : IsProbabilityMeasure (sampleLaw X P) := inferInstanceAs (IsProbabilityMeasure (P.map _))
  have hσ := isShiftAction_pathShift hstat
  have hx := memLp_coord hX h₂
  obtain ⟨ζ, ν, F, hζm, hζZ, hνf, hν, hFm, hFc, hFR, hFs⟩ :=
    exists_pathOutput hX hstat h₂ hR hRconj hZ
  obtain ⟨p', hp', -, hpe⟩ := HasBlockDensities.exists_isOrbitDensity hstat
    (measurable_pi_apply 0) (hp.isDensityOf_sampleLaw hX) hpint
  obtain ⟨t1, t2, -⟩ := circle_transfer hR
  have hζL := (hFs.eLpNorm_eq hν hσ hx).1
  obtain ⟨y', hy'm, hy'L, hsing, hbound⟩ := exists_hasGaussBound_output hσ hx hν hp' hFm hFc hFs
    (by
      filter_upwards [t1.2 hR₀, hFR] with θ a1 a2
      rwa [a2])
    ((t2.2 hlog).congr (by
      filter_upwards [hFR] with θ a1
      rw [a1])) (r := r) (by simp only [hpe]; exact hr) one_pos
  choose q hq hqint using hbound.exists_isDensityOf hσ hy'm (s := fun ω ↦ ζ ω - y' ω)
    (hζL.sub hy'L) (hζm.sub hy'm) hsing hζL hζm fun ω ↦ by ring
  exact ⟨q, fun n ↦ ⟨(hq n).nonneg, (hq n).aemeasurable, (hζZ n).symm.trans (hq n).map_eq⟩, hqint⟩

/-- **The entropy of the output of a filter.** Let `X` be a stationary sequence of finite power with
block densities of finite entropy and the entropy `H₁` per sample. The output of a real filter of
square integrable frequency response `R` has block densities of finite entropy, and the entropy
`H₁ + ∫_{-1/2}^{1/2} log |R(ν)| dν` per sample, when this integral is finite: `R` has almost no zero
and `log |R|` is integrable. -/
theorem HasDiffEntropyRate.exists_of_isFilterOutput
    (hH₁ : HasDiffEntropyRate p H₁) (hX : ∀ k, Measurable (X k))
    (hstat : IsStationarySequence X P) (h₂ : Integrable (fun ω ↦ X 0 ω ^ 2) P)
    (hp : HasBlockDensities X P p) (hpint : ∀ n, Integrable fun x ↦ negMulLog (p n x))
    (hR : MemLp R 2 (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))))
    (hRconj : ∀ ν, R (-ν) = (starRingEnd ℂ) (R ν))
    (hlog : IntervalIntegrable (fun ν ↦ log ‖R ν‖) volume (-1 / 2) (1 / 2))
    (hR₀ : ∀ᵐ ν ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))), R ν ≠ 0)
    (hZ : IsFilterOutput (fun j ↦ (impulseResponse R j).re) X Z P) :
    ∃ q : (n : ℕ) → (Fin n → ℝ) → ℝ, HasBlockDensities Z P q ∧
      (∀ n, Integrable fun x ↦ negMulLog (q n x)) ∧
      HasDiffEntropyRate q (H₁ + ∫ ν in (-1 / 2 : ℝ)..(1 / 2), log ‖R ν‖) := by
  obtain ⟨q, hq, hqint⟩ := exists_hasBlockDensities_output (r := H₁ - 1)
    ((Tendsto.eventually hH₁ (lt_mem_nhds (sub_one_lt H₁))).mono fun n hn ↦ hn.le).frequently
    hX hstat h₂ hp hpint hR hRconj hlog hR₀ hZ
  exact ⟨q, hq, hqint, hH₁.of_isFilterOutput hX hstat h₂ hp hpint hR hRconj hlog hR₀ hZ hq hqint⟩

end Output

end InformationTheory
