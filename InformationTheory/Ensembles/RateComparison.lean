module

public import InformationTheory.Ensembles.Equipartition
public import InformationTheory.Ensembles.PositiveForm

/-! # Comparison of the entropies per sample of two sequences

Let `x (T^k ω)` and `y (T^k ω)` be two sequences of samples along the orbits of a map `T` preserving
a probability measure, with block densities `p n` and `q n` of finite entropy, the `q n` being
continuous. Suppose that `y` is approximated in probability by finite linear combinations of the
samples of `x` whose coefficients `g M (i - j)` form matrices of quadratic form at least `c |v|²`,
`0 < c ≤ 1` (`IsPositiveApprox`). Then the limits in `L¹` of `-log p n / n` and `-log q n / n`
satisfy `G_x ≤ G_y + log (1 / c)` almost everywhere (`ae_le_add_log_of_isPositiveApprox`). Neither
ergodicity nor a moment of the samples is assumed.

The samples are cut into `k` blocks of length `N`. A block is good if the approximation is close
there and `y` lies in a compact set on which `q N` is positive. In each configuration of good blocks
one changes the coordinates: in the good blocks, `x` is replaced by the approximation of `y`, which
is charged with the density `q N`; in the other blocks `x` is kept, and charged with `p 1`. The
volume is multiplied by at least `cⁿ` whatever the configuration, since the quadratic form is
bounded below on the coordinates of the good blocks.

## Main definitions

* `InformationTheory.IsPositiveApprox`

## Main statements

* `InformationTheory.ae_le_add_log_of_isPositiveApprox`
-/

@[expose] public section

open MeasureTheory Real Filter Topology Matrix

namespace InformationTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω} {x y : Ω → ℝ}
  {p q : (n : ℕ) → (Fin n → ℝ) → ℝ}

/-- The combination `∑_{j < 2M} g (M - j) x (T^j ω)` of the samples of `x`, an approximation of the
sample of `y` at time `M`. -/
def filterApprox (T : Ω → Ω) (x : Ω → ℝ) (g : ℤ → ℝ) (M : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range (2 * M), g (M - j) * x (T^[j] ω)

/-- The samples of `y` are limits in probability of combinations of the samples of `x`, of
coefficients `g M (i - j)`, zero for `|i - j| ≥ M`, whose matrices have a quadratic form at least
`c |v|²`. -/
structure IsPositiveApprox (T : Ω → Ω) (x y : Ω → ℝ) (μ : Measure Ω) (c : ℝ) (g : ℕ → ℤ → ℝ) :
    Prop where
  zero_of_le : ∀ M : ℕ, ∀ d : ℤ, (M : ℤ) ≤ |d| → g M d = 0
  form_le : ∀ (M n : ℕ) (v : Fin n → ℝ), 0 < M →
    c * ∑ i, v i ^ 2 ≤ ∑ i : Fin n, v i * ∑ j : Fin n, g M (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) * v j
  tendsto : ∀ δ > 0,
    Tendsto (fun M ↦ μ {ω | δ < |filterApprox T x (g M) M ω - y (T^[M] ω)|}) atTop (𝓝 0)

omit [MeasurableSpace Ω] in
/-- At a time `i` at distance at least `M` from the ends of `[0, n)`, the row of the matrix gives
the approximation at time `i`. -/
theorem sum_coeff_mul_eq_filterApprox {g : ℤ → ℝ} {M : ℕ} (hg : ∀ d : ℤ, (M : ℤ) ≤ |d| → g d = 0)
    {n i : ℕ} (h1 : M ≤ i) (h2 : i + M ≤ n) (ω : Ω) :
    ∑ j ∈ Finset.range n, g ((i : ℤ) - j) * x (T^[j] ω) = filterApprox T x g M (T^[i - M] ω) := by
  have e1 : ∑ j ∈ Finset.range n, g ((i : ℤ) - j) * x (T^[j] ω) =
      ∑ j ∈ Finset.Ico (i - M) (i + M), g ((i : ℤ) - j) * x (T^[j] ω) := by
    refine (Finset.sum_subset (fun j hj ↦ ?_) fun j hj hj' ↦ ?_).symm
    · rw [Finset.mem_Ico] at hj; exact Finset.mem_range.2 (by omega)
    · rw [Finset.mem_Ico] at hj'
      rw [hg _ (by rw [le_abs]; omega), zero_mul]
  rw [e1, Finset.sum_Ico_eq_sum_range, filterApprox, show i + M - (i - M) = 2 * M by omega]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Function.iterate_add_apply, add_comm j]
  congr 2
  push_cast [Nat.cast_sub h1]
  ring

variable [IsProbabilityMeasure μ]

/-- For a function `D ≥ 0` and events of small probability, the integrals of `D ∘ T^M` over the
events are small, uniformly in `M`. -/
theorem exists_integral_indicator_le (hT : MeasurePreserving T μ μ) {D : Ω → ℝ}
    (hD : Integrable D μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ (M : ℕ) (B : Set Ω), MeasurableSet B → μ B < ENNReal.ofReal η →
      ∫ ω, B.indicator (fun ω ↦ D (T^[M] ω)) ω ∂μ ≤ ε := by
  have h1 := tendsto_setIntegral_of_antitone (μ := μ) (f := fun ω ↦ |hD.1.mk D ω|)
    (s := fun R : ℕ ↦ {ω | (R : ℝ) ≤ |hD.1.mk D ω|})
    (fun R ↦ measurableSet_le measurable_const (continuous_abs.measurable.comp
      hD.1.stronglyMeasurable_mk.measurable))
    (fun R R' h ω (hω : _ ≤ _) ↦ le_trans (by exact_mod_cast h) hω)
    ⟨0, (hD.congr hD.1.ae_eq_mk).abs.integrableOn⟩
  have h2 : (⋂ R : ℕ, {ω | (R : ℝ) ≤ |hD.1.mk D ω|}) = ∅ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall,
      not_le]
    exact exists_nat_gt _
  rw [h2, setIntegral_empty] at h1
  obtain ⟨R, hR⟩ := (h1.eventually (gt_mem_nhds (by positivity : 0 < ε / 2))).exists
  set D' := hD.1.mk D with hD'
  have hD'i : Integrable D' μ := hD.congr hD.1.ae_eq_mk
  have hSm : MeasurableSet {ω | (R : ℝ) ≤ |D' ω|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp
      hD.1.stronglyMeasurable_mk.measurable)
  set Q : Ω → ℝ := {ω | (R : ℝ) ≤ |D' ω|}.indicator fun ω ↦ |D' ω| with hQ
  have hQi : Integrable Q μ := hD'i.abs.indicator hSm
  refine ⟨ε / (2 * (R + 1)), by positivity, fun M B hB hμB ↦ ?_⟩
  have hTM := hT.iterate M
  have hB' : μ.real B ≤ ε / (2 * (R + 1)) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hμB.le
  calc ∫ ω, B.indicator (fun ω ↦ D (T^[M] ω)) ω ∂μ
      ≤ ∫ ω, (Q (T^[M] ω) + B.indicator (fun _ ↦ (R : ℝ)) ω) ∂μ := by
        refine integral_mono_ae ((hTM.integrable_comp_of_integrable hD).indicator hB)
          ((hTM.integrable_comp_of_integrable hQi).add ((integrable_const _).indicator hB)) ?_
        filter_upwards [hTM.quasiMeasurePreserving.ae hD.1.ae_eq_mk] with ω hω
        have hQ0 : 0 ≤ Q (T^[M] ω) := Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) _
        by_cases hωB : ω ∈ B
        · simp only [Set.indicator_of_mem hωB]
          rw [hω]
          by_cases hω' : T^[M] ω ∈ {ω | (R : ℝ) ≤ |D' ω|}
          · have : Q (T^[M] ω) = |D' (T^[M] ω)| := Set.indicator_of_mem hω' _
            rw [this]
            have := le_abs_self (D' (T^[M] ω))
            have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
            linarith
          · have := le_abs_self (D' (T^[M] ω))
            simp only [Set.mem_ofPred_eq, not_le] at hω'
            linarith
        · simp only [Set.indicator_of_notMem hωB]
          linarith
    _ = ∫ ω, Q ω ∂μ + μ.real B * R := by
        have i1 : Integrable (fun ω ↦ Q (T^[M] ω)) μ := hTM.integrable_comp_of_integrable hQi
        have i2 : Integrable (B.indicator fun _ ↦ (R : ℝ)) μ := (integrable_const _).indicator hB
        rw [integral_add i1 i2,
          integral_comp_of_preserving hTM hQi.aestronglyMeasurable, integral_indicator hB,
          setIntegral_const, smul_eq_mul]
    _ ≤ ε / 2 + ε / (2 * (R + 1)) * R := by
        have : ∫ ω, Q ω ∂μ < ε / 2 := by rw [hQ, integral_indicator hSm]; exact hR
        gcongr
    _ ≤ ε := by
        have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
        have : ε / (2 * (R + 1)) * R ≤ ε / 2 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
          nlinarith
        linarith

section Change

variable {k N : ℕ}

/-- The matrix `(g (i - j))`, `i, j < k N`, with indices written as (block, place in the block). -/
def blockToeplitz (g : ℤ → ℝ) (k N : ℕ) : Matrix (Fin k × Fin N) (Fin k × Fin N) ℝ :=
  fun i j ↦ g (((finProdFinEquiv i : ℕ) : ℤ) - ((finProdFinEquiv j : ℕ) : ℤ))

/-- The density on `ℝ^{kN}` of the configuration `G` of good blocks: in the blocks of `G` the
coordinates are those of `A x`, of density `q N`; the other coordinates have density `p 1`. -/
noncomputable def changeDensity (p q : (n : ℕ) → (Fin n → ℝ) → ℝ)
    (A : Matrix (Fin k × Fin N) (Fin k × Fin N) ℝ) (G : Finset (Fin k)) (u : Fin k × Fin N → ℝ) :
    ℝ :=
  |(replaceRows A fun i ↦ i.1 ∈ G).det| *
    ∏ a, if a ∈ G then q N (fun b ↦ (A *ᵥ u) (a, b)) else ∏ b, p 1 fun _ ↦ u (a, b)

theorem measurable_changeDensity (hp : ∀ n, Measurable (p n)) (hq : ∀ n, Measurable (q n))
    (A : Matrix (Fin k × Fin N) (Fin k × Fin N) ℝ) (G : Finset (Fin k)) :
    Measurable (changeDensity p q A G) := by
  have hm : Measurable fun x : Fin k × Fin N → ℝ ↦ A *ᵥ x :=
    (Matrix.toLin' A).continuous_of_finiteDimensional.measurable
  refine measurable_const.mul (Finset.measurable_fun_prod _ fun a _ ↦ ?_)
  split_ifs
  · exact (hq N).comp (Measurable.of_eval fun b ↦ (measurable_pi_apply (a, b)).comp hm)
  · exact Finset.measurable_fun_prod _ fun b _ ↦
      (hp 1).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply (a, b))

theorem changeDensity_nonneg (hp : ∀ n u, 0 ≤ p n u) (hq : ∀ n u, 0 ≤ q n u)
    (A : Matrix (Fin k × Fin N) (Fin k × Fin N) ℝ) (G : Finset (Fin k)) (u : Fin k × Fin N → ℝ) :
    0 ≤ changeDensity p q A G u := by
  refine mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun a _ ↦ ?_)
  split_ifs
  · exact hq _ _
  · exact Finset.prod_nonneg fun b _ ↦ hp _ _

theorem lintegral_changeDensity_le_one (hpm : ∀ n, Measurable (p n)) (hqm : ∀ n, Measurable (q n))
    (hp : ∀ n u, 0 ≤ p n u) (hq : ∀ n u, 0 ≤ q n u) (hp1 : ∀ n, ∫⁻ u, ENNReal.ofReal (p n u) ≤ 1)
    (hq1 : ∀ n, ∫⁻ u, ENNReal.ofReal (q n u) ≤ 1)
    {A : Matrix (Fin k × Fin N) (Fin k × Fin N) ℝ} {G : Finset (Fin k)}
    (hdet : (replaceRows A fun i ↦ i.1 ∈ G).det ≠ 0) :
    ∫⁻ u, ENNReal.ofReal (changeDensity p q A G u) ≤ 1 := by
  set τ : Fin k → (Fin N → ℝ) → ℝ := fun a v ↦
    if a ∈ G then q N v else ∏ b, p 1 fun _ ↦ v b with hτ
  have hτm : ∀ a, Measurable (τ a) := fun a ↦ by
    by_cases ha : a ∈ G
    · simpa only [hτ, ha, ite_true] using hqm N
    · simp only [hτ, ha, ite_false]
      exact Finset.measurable_fun_prod _ fun b _ ↦
        (hpm 1).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply b)
  have hτ0 : ∀ a v, 0 ≤ τ a v := fun a v ↦ by
    simp only [hτ]
    split_ifs
    · exact hq _ _
    · exact Finset.prod_nonneg fun b _ ↦ hp _ _
  have hτ1 : ∀ a, ∫⁻ v, ENNReal.ofReal (τ a v) ≤ 1 := fun a ↦ by
    by_cases ha : a ∈ G
    · simpa only [hτ, ha, ite_true] using hq1 N
    · simp only [hτ, ha, ite_false]
      have hu : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) :=
        volume_preserving_funUnique (Fin 1) ℝ
      have h2 : Measurable fun t : ℝ ↦ p 1 fun _ ↦ t :=
        (hpm 1).comp (Measurable.of_eval fun _ ↦ measurable_id)
      have h1 : ∫⁻ t : ℝ, ENNReal.ofReal (p 1 fun _ ↦ t) ≤ 1 := by
        rw [← hu.lintegral_comp h2.ennreal_ofReal]
        refine le_trans (le_of_eq (lintegral_congr fun v ↦ ?_)) (hp1 1)
        congr 2
        ext i
        rw [Subsingleton.elim i 0]
        rfl
      exact lintegral_prod_le_one (κ := Fin N) (fun _ ↦ h2) (fun _ _ ↦ hp _ _) fun _ ↦ h1
  have h := lintegral_prod_blocks hτm hτ0 hτ1
  have hF : Measurable fun x : Fin k × Fin N → ℝ ↦ ENNReal.ofReal (∏ a, τ a fun b ↦ x (a, b)) :=
    (Finset.measurable_fun_prod _ fun a _ ↦ (hτm a).comp
      (Measurable.of_eval fun b ↦ measurable_pi_apply (a, b))).ennreal_ofReal
  rw [← lintegral_comp_mulVec hdet hF, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h
  refine le_trans (le_of_eq (lintegral_congr fun u ↦ ?_)) h
  rw [changeDensity, ENNReal.ofReal_mul (abs_nonneg _)]
  congr 2
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∈ G
  · simp only [hτ, ha, ite_true, replaceRows_mulVec]
  · simp only [hτ, ha, ite_false, replaceRows_mulVec]

/-- The mixture of the densities `changeDensity` over all configurations of good blocks. -/
noncomputable def changeMixture (p q : (n : ℕ) → (Fin n → ℝ) → ℝ) (g : ℤ → ℝ) (k N : ℕ)
    (u : Fin (k * N) → ℝ) : ℝ :=
  ((2 : ℝ) ^ k)⁻¹ * ∑ G : Finset (Fin k),
    changeDensity p q (blockToeplitz g k N) G fun i ↦ u (finProdFinEquiv i)

theorem lintegral_changeMixture_le_one (hpm : ∀ n, Measurable (p n)) (hqm : ∀ n, Measurable (q n))
    (hp : ∀ n u, 0 ≤ p n u) (hq : ∀ n u, 0 ≤ q n u) (hp1 : ∀ n, ∫⁻ u, ENNReal.ofReal (p n u) ≤ 1)
    (hq1 : ∀ n, ∫⁻ u, ENNReal.ofReal (q n u) ≤ 1) {g : ℤ → ℝ}
    (hdet : ∀ G : Finset (Fin k), (replaceRows (blockToeplitz g k N) fun i ↦ i.1 ∈ G).det ≠ 0) :
    ∫⁻ u, ENNReal.ofReal (changeMixture p q g k N u) ≤ 1 := by
  have h4 := volume_measurePreserving_piCongrLeft (fun _ : Fin k × Fin N ↦ ℝ)
    (finProdFinEquiv (m := k) (n := N)).symm
  have h5 : ∀ (u : Fin (k * N) → ℝ), (fun i ↦ u (finProdFinEquiv i)) =
      (MeasurableEquiv.piCongrLeft (fun _ : Fin k × Fin N ↦ ℝ)
        (finProdFinEquiv (m := k) (n := N)).symm) u := by
    intro u
    ext i
    have := Equiv.piCongrLeft_apply_apply (fun _ : Fin k × Fin N ↦ ℝ)
      (finProdFinEquiv (m := k) (n := N)).symm u (finProdFinEquiv i)
    rw [Equiv.symm_apply_apply] at this
    exact this.symm
  have hG : ∀ G : Finset (Fin k), ∫⁻ u : Fin (k * N) → ℝ, ENNReal.ofReal
      (changeDensity p q (blockToeplitz g k N) G fun i ↦ u (finProdFinEquiv i)) ≤ 1 := by
    intro G
    simp_rw [h5]
    rw [h4.lintegral_comp (measurable_changeDensity hpm hqm _ G).ennreal_ofReal]
    exact lintegral_changeDensity_le_one hpm hqm hp hq hp1 hq1 (hdet G)
  have hm : ∀ G : Finset (Fin k), Measurable fun u : Fin (k * N) → ℝ ↦ ENNReal.ofReal
      (changeDensity p q (blockToeplitz g k N) G fun i ↦ u (finProdFinEquiv i)) := fun G ↦
    ((measurable_changeDensity hpm hqm _ G).comp
      (Measurable.of_eval fun i ↦ measurable_pi_apply (finProdFinEquiv i))).ennreal_ofReal
  simp only [changeMixture]
  simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ k)⁻¹),
    ENNReal.ofReal_sum_of_nonneg fun G _ ↦ changeDensity_nonneg hp hq _ G _]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun G _ ↦ hm G]
  calc _ ≤ ENNReal.ofReal ((2 : ℝ) ^ k)⁻¹ * ∑ _G : Finset (Fin k), 1 := by
        gcongr with G _
        exact hG G
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul,
          mul_one, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
        push_cast
        rw [ENNReal.ofReal_ofNat]
        exact ENNReal.inv_mul_cancel (by simp) (by simp)

theorem changeMixture_nonneg (hp : ∀ n u, 0 ≤ p n u) (hq : ∀ n u, 0 ≤ q n u) (g : ℤ → ℝ)
    (u : Fin (k * N) → ℝ) : 0 ≤ changeMixture p q g k N u :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun G _ ↦ changeDensity_nonneg hp hq _ G _)

theorem measurable_changeMixture (hpm : ∀ n, Measurable (p n)) (hqm : ∀ n, Measurable (q n))
    (g : ℤ → ℝ) : Measurable (changeMixture p q g k N) :=
  measurable_const.mul (Finset.measurable_fun_sum _ fun G _ ↦
    (measurable_changeDensity hpm hqm _ G).comp
      (Measurable.of_eval fun i ↦ measurable_pi_apply (finProdFinEquiv i)))

/-- The mixture is at least `2^{-k}` times each of its terms. -/
theorem neg_log_changeMixture_le (hp : ∀ n u, 0 ≤ p n u) (hq : ∀ n u, 0 ≤ q n u) {g : ℤ → ℝ}
    {u : Fin (k * N) → ℝ} {G : Finset (Fin k)}
    (hG : 0 < changeDensity p q (blockToeplitz g k N) G fun i ↦ u (finProdFinEquiv i)) :
    0 < changeMixture p q g k N u ∧ -log (changeMixture p q g k N u) ≤ k * log 2 +
      -log (changeDensity p q (blockToeplitz g k N) G fun i ↦ u (finProdFinEquiv i)) := by
  have h1 := Finset.single_le_sum (f := fun G ↦
    changeDensity p q (blockToeplitz g k N) G fun i ↦ u (finProdFinEquiv i))
    (fun G _ ↦ changeDensity_nonneg hp hq _ G _) (Finset.mem_univ G)
  have h2 : ((2 : ℝ) ^ k)⁻¹ * changeDensity p q (blockToeplitz g k N) G
      (fun i ↦ u (finProdFinEquiv i)) ≤ changeMixture p q g k N u :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : 0 < ((2 : ℝ) ^ k)⁻¹ * changeDensity p q (blockToeplitz g k N) G
      (fun i ↦ u (finProdFinEquiv i)) := by positivity
  refine ⟨h3.trans_le h2, ?_⟩
  have h4 := log_le_log h3 h2
  rw [log_mul (by positivity) hG.ne', log_inv, log_pow] at h4
  linarith

end Change

/-- For a variable `Y` with a continuous density `f`, there is a set of probability near `1` on a
neighbourhood of which `f` is positive and `-log f` varies by at most `1`. -/
theorem exists_goodSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : Measure E} {f : E → ℝ} {Y : Ω → E}
    (hY : Measurable Y) (hf : IsDensityOf f Y μ ν) (hfc : Continuous f) {η : ENNReal} (hη : 0 < η) :
    ∃ K : Set E, MeasurableSet K ∧ μ {ω | Y ω ∉ K} < η ∧ ∃ δ > 0, ∀ u ∈ K, ∀ v, dist v u ≤ δ →
      0 < f v ∧ -log (f v) ≤ -log (f u) + 1 := by
  have hO : IsOpen {u | 0 < f u} := isOpen_lt continuous_const hfc
  have hO1 : (μ.map Y) {u | 0 < f u}ᶜ = 0 := by
    rw [Measure.map_apply hY hO.measurableSet.compl]
    exact measure_eq_zero_iff_ae_notMem.2 ((hf.ae_pos hY).mono fun ω hω h ↦ h hω)
  obtain ⟨K, hKO, hK, hK'⟩ := hO.exists_lt_isCompact (μ := μ.map Y)
    (r := (μ.map Y) {u | 0 < f u} - η / 2) (by
      refine ENNReal.sub_lt_self (measure_ne_top _ _) ?_ (ENNReal.half_pos hη.ne').ne'
      intro h0
      have := measure_univ_le_add_compl (μ := μ.map Y) {u | 0 < f u}
      rw [h0, hO1, measure_univ, add_zero] at this
      exact absurd this (by simp))
  have hf1 : ∀ u ∈ K, ContinuousAt f u := fun u _ ↦ hfc.continuousAt
  have hf2 : ∀ u ∈ K, ContinuousAt (fun u ↦ log (f u)) u := fun u hu ↦
    (hfc.continuousAt).log (hKO hu).ne'
  refine ⟨K, hK.measurableSet, ?_, ?_⟩
  · have h1 : (μ.map Y) Kᶜ ≤ η / 2 := by
      have h2 := prob_add_prob_compl (μ := μ.map Y) hK.measurableSet
      have h3 := prob_add_prob_compl (μ := μ.map Y) hO.measurableSet
      rw [hO1, add_zero] at h3
      rw [h3] at hK'
      rw [prob_compl_eq_one_sub hK.measurableSet]
      exact tsub_le_iff_left.2 (tsub_le_iff_right.1 hK'.le)
    rcases eq_or_ne η ⊤ with rfl | hηt
    · exact measure_lt_top _ _
    · rw [Measure.map_apply hY hK.measurableSet.compl] at h1
      exact h1.trans_lt (ENNReal.half_lt_self hη.ne' hηt)
  · rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨1, one_pos, fun u hu ↦ absurd hu (Set.notMem_empty u)⟩
    obtain ⟨u₀, hu₀, hmin⟩ := hK.exists_isMinOn hKne hfc.continuousOn
    have hm0 : 0 < f u₀ := hKO hu₀
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.mem_uniformity_dist.1
      (hK.uniformContinuousAt_of_continuousAt f hf1 (Metric.dist_mem_uniformity hm0))
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.mem_uniformity_dist.1
      (hK.uniformContinuousAt_of_continuousAt _ hf2 (Metric.dist_mem_uniformity one_pos))
    refine ⟨min δ₁ δ₂ / 2, by positivity, fun u hu v hv ↦ ?_⟩
    have hlt : min δ₁ δ₂ / 2 < min δ₁ δ₂ := half_lt_self (by positivity)
    rw [dist_comm] at hv
    have a1 := h1 (hv.trans_lt (hlt.trans_le (min_le_left _ _))) hu
    have a2 := h2 (hv.trans_lt (hlt.trans_le (min_le_right _ _))) hu
    simp only [Set.mem_ofPred_eq, Real.dist_eq] at a1 a2
    have a3 : f u₀ ≤ f u := hmin hu
    exact ⟨by linarith [(abs_lt.1 a1).2], by linarith [(abs_lt.1 a2).2]⟩

/-- The comparison for one block length `N`, integrated over an invariant event. -/
theorem setIntegral_le_of_isPositiveApprox (hx : IsOrbitDensity T x p μ)
    (hy : IsOrbitDensity T y q μ) (hqc : ∀ n, Continuous (q n)) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    {g : ℕ → ℤ → ℝ} (h : IsPositiveApprox T x y μ c g) {A : Set Ω} (hA : MeasurableSet A)
    (hAT : T ⁻¹' A =ᵐ[μ] A) {Gx : Ω → ℝ} (hGx : Integrable Gx μ)
    (hlim : Tendsto (fun n ↦ ∫ ω, |infoRate T x p n ω - Gx ω| ∂μ) atTop (𝓝 0))
    {N : ℕ} (hN : 0 < N) :
    ∫ ω in A, Gx ω ∂μ ≤ μ.real A * log (1 / c) +
      (3 + ∫ ω in A, -log (q N (orbitBlock T y N ω)) ∂μ) / N := by
  classical
  have hT := hx.preserving
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set φ : Ω → ℝ := fun ω ↦ -log (q N (orbitBlock T y N ω)) with hφ
  have hφi : Integrable φ μ := hy.integrable_cost N
  set ψ : Ω → ℝ := fun ω ↦ |(-log (p 1 (orbitBlock T x 1 ω)))| with hψ
  have hψi : Integrable ψ μ := (hx.integrable_cost 1).abs
  set D : Ω → ℝ := fun ω ↦ |φ ω| + ∑ b : Fin N, ψ (T^[b] ω) with hD
  have hDi : Integrable D μ := hφi.abs.add (integrable_finsetSum _ fun b _ ↦
    (hT.iterate b).integrable_comp_of_integrable hψi)
  have hD0 : ∀ ω, 0 ≤ D ω := fun ω ↦
    add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  set I := ∫ ω, D ω ∂μ with hI
  have hI0 : 0 ≤ I := integral_nonneg hD0
  obtain ⟨η, hη, hηD⟩ := exists_integral_indicator_le hT hDi one_pos
  -- the good event of a block
  obtain ⟨K, hK, hKμ, δ, hδ, hKδ⟩ := exists_goodSet (hy.measurable_orbitBlock N) (hy.isDensityOf N)
    (hqc N) (ENNReal.ofReal_pos.2 (half_pos hη))
  set Bad : ℕ → Set Ω := fun M ↦ {ω | orbitBlock T y N (T^[M] ω) ∉ K} ∪
    ⋃ b : Fin N, {ω | δ < |filterApprox T x (g M) M (T^[b] ω) - y (T^[M] (T^[b] ω))|} with hBad
  have hfm : ∀ M, Measurable (filterApprox T x (g M) M) := fun M ↦
    Finset.measurable_fun_sum _ fun j _ ↦
      measurable_const.mul (hx.measurable_sample.comp (hT.measurable.iterate j))
  have hdm : ∀ M, MeasurableSet {ω | δ < |filterApprox T x (g M) M ω - y (T^[M] ω)|} := fun M ↦
    measurableSet_lt measurable_const (continuous_abs.measurable.comp
      ((hfm M).sub (hy.measurable_sample.comp (hT.measurable.iterate M))))
  have hBadm : ∀ M, MeasurableSet (Bad M) := fun M ↦
    (((hy.measurable_orbitBlock N).comp (hT.measurable.iterate M)) hK.compl).union
      (MeasurableSet.iUnion fun b ↦ (hT.measurable.iterate b) (hdm M))
  obtain ⟨M, hM, hM0⟩ : ∃ M, μ (Bad M) < ENNReal.ofReal η ∧ 0 < M := by
    have h1 : Tendsto (fun M ↦ μ {ω | orbitBlock T y N ω ∉ K} +
        N * μ {ω | δ < |filterApprox T x (g M) M ω - y (T^[M] ω)|}) atTop
        (𝓝 (μ {ω | orbitBlock T y N ω ∉ K} + N * 0)) :=
      (ENNReal.Tendsto.const_mul (h.tendsto δ hδ) (Or.inr (ENNReal.natCast_ne_top N))).const_add _
    rw [mul_zero, add_zero] at h1
    have h2 : ENNReal.ofReal (η / 2) ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal (by linarith)
    obtain ⟨M, hM, hM0⟩ := ((h1.eventually (gt_mem_nhds (hKμ.trans_le h2))).and
      (eventually_gt_atTop 0)).exists
    refine ⟨M, lt_of_le_of_lt ((measure_union_le _ _).trans ?_) hM, hM0⟩
    refine add_le_add ?_ ((measure_iUnion_le _).trans ?_)
    · exact ((hT.iterate M).measure_preimage
        ((hy.measurable_orbitBlock N) hK.compl).nullMeasurableSet).le
    · have h3 : ∀ b : Fin N, μ {ω | δ < |filterApprox T x (g M) M (T^[b] ω) -
          y (T^[M] (T^[b] ω))|} = μ {ω | δ < |filterApprox T x (g M) M ω - y (T^[M] ω)|} :=
        fun b ↦ (hT.iterate b).measure_preimage (hdm M).nullMeasurableSet
      rw [tsum_fintype, Finset.sum_congr rfl fun b _ ↦ h3 b]
      simp
  -- the bound for `k` blocks
  set L := log (1 / c) with hL
  have hL0 : 0 ≤ L := log_nonneg (by rw [le_div_iff₀ hc]; linarith)
  have hAk : ∀ j, T^[j] ⁻¹' A =ᵐ[μ] A := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ, Set.preimage_comp]
      exact (hT.quasiMeasurePreserving.preimage_ae_eq ih).trans hAT
  have hAinv : ∀ (F : Ω → ℝ), Integrable F μ →
      ∀ j, ∫ ω in A, F (T^[j] ω) ∂μ = ∫ ω in A, F ω ∂μ := by
    intro F hF j
    rw [← setIntegral_congr_set (hAk j), ← integral_indicator ((hT.measurable.iterate j) hA),
      ← integral_indicator hA]
    exact integral_comp_of_preserving (hT.iterate j) (f := A.indicator F)
      (hF.indicator hA).aestronglyMeasurable
  have hbound : ∀ k : ℕ, 0 < k → ∫ ω in A, infoRate T x p (k * N) ω ∂μ ≤
      μ.real A * L + (3 + ∫ ω in A, φ ω ∂μ) / N + (1 + 2 * M * I) * ((k * N : ℕ) : ℝ)⁻¹ := by
    intro k hk
    set n := k * N with hn
    have hn0 : 0 < n := Nat.mul_pos hk hN
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    set int : Fin k → Prop := fun a ↦ M ≤ N * a ∧ N * a + N + M ≤ n with hint
    -- the excess cost of a block
    set W : Fin k → Ω → ℝ := fun a ω ↦ if int a then
      (Bad M).indicator (fun ω ↦ D (T^[M] ω)) (T^[N * a - M] ω) else D (T^[N * a] ω) with hW
    have hWi : ∀ a, Integrable (W a) μ := fun a ↦ by
      by_cases ha : int a
      · simp only [hW, ha, ite_true]
        exact (hT.iterate _).integrable_comp_of_integrable
          (((hT.iterate M).integrable_comp_of_integrable hDi).indicator (hBadm M))
      · simp only [hW, ha, ite_false]
        exact (hT.iterate _).integrable_comp_of_integrable hDi
    have hW0 : ∀ a ω, 0 ≤ W a ω := fun a ω ↦ by
      simp only [hW]
      split_ifs
      · exact Set.indicator_nonneg (fun _ _ ↦ hD0 _) _
      · exact hD0 _
    have hWI : ∀ a, ∫ ω in A, W a ω ∂μ ≤ if int a then 1 else I := fun a ↦ by
      refine (setIntegral_le_integral (hWi a) (ae_of_all _ (hW0 a))).trans ?_
      by_cases ha : int a
      · simp only [hW, ha, ite_true]
        rw [integral_comp_of_preserving (hT.iterate _) (f := (Bad M).indicator fun ω ↦ D (T^[M] ω))
          (((hT.iterate M).integrable_comp_of_integrable hDi).indicator
            (hBadm M)).aestronglyMeasurable]
        exact hηD M _ (hBadm M) hM
      · simp only [hW, ha, ite_false]
        rw [integral_comp_of_preserving (hT.iterate _) hDi.aestronglyMeasurable]
    have hφk : ∀ a : Fin k, Integrable (fun ω ↦ φ (T^[N * a] ω)) μ := fun a ↦
      (hT.iterate _).integrable_comp_of_integrable hφi
    set b : Ω → ℝ := fun ω ↦ (k * log 2 + n * L) + ∑ a : Fin k, (φ (T^[N * a] ω) + 1 + W a ω)
      with hb
    have hai : ∀ a ∈ (Finset.univ : Finset (Fin k)),
        Integrable (fun ω ↦ φ (T^[N * a] ω) + 1 + W a ω) μ := fun a _ ↦
      ((hφk a).add (integrable_const _)).add (hWi a)
    have hbs : Integrable (fun ω ↦ ∑ a : Fin k, (φ (T^[N * a] ω) + 1 + W a ω)) μ :=
      integrable_finsetSum _ hai
    have hbi : Integrable b μ := (integrable_const _).add hbs
    -- the determinants
    have hform : ∀ v : Fin k × Fin N → ℝ, c * ∑ i, v i ^ 2 ≤
        ∑ i, v i * (blockToeplitz (g M) k N *ᵥ v) i := by
      intro v
      have h1 := h.form_le M (k * N) (fun j ↦ v (finProdFinEquiv.symm j)) hM0
      rw [← (finProdFinEquiv (m := k) (n := N)).sum_comp, ← finProdFinEquiv.sum_comp] at h1
      simp only [Equiv.symm_apply_apply] at h1
      refine h1.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [← (finProdFinEquiv (m := k) (n := N)).sum_comp]
      simp only [Equiv.symm_apply_apply]
      rfl
    have hdet : ∀ G : Finset (Fin k),
        c ^ n ≤ |(replaceRows (blockToeplitz (g M) k N) fun i ↦ i.1 ∈ G).det| := by
      intro G
      have h1 := pow_card_le_abs_det_replaceRows hc hc1 hform fun i ↦ i.1 ∈ G
      simpa using h1
    have hdet0 : ∀ G : Finset (Fin k),
        (replaceRows (blockToeplitz (g M) k N) fun i ↦ i.1 ∈ G).det ≠ 0 := fun G h0 ↦ by
      have := hdet G
      rw [h0, abs_zero] at this
      exact absurd this (not_le.2 (by positivity))
    -- the pointwise bound
    have hpt : ∀ᵐ ω ∂μ, 0 < changeMixture p q (g M) k N (orbitBlock T x (k * N) ω) ∧
        -log (changeMixture p q (g M) k N (orbitBlock T x (k * N) ω)) ≤ b ω := by
      filter_upwards [hx.ae_pos, hy.ae_pos] with ω hpω hqω
      set G : Finset (Fin k) := Finset.univ.filter fun a ↦
        int a ∧ T^[N * a - M] ω ∉ Bad M with hG
      set u : Fin k × Fin N → ℝ := fun i ↦ orbitBlock T x (k * N) ω (finProdFinEquiv i) with hu
      have huv : ∀ a b, u (a, b) = x (T^[N * a + b] ω) := fun a b ↦ by
        simp only [hu, orbitBlock, finProdFinEquiv_apply_val]
        rw [add_comm]
      set f : Fin k → ℝ := fun a ↦ if a ∈ G then
        q N (fun b ↦ (blockToeplitz (g M) k N *ᵥ u) (a, b)) else ∏ b, p 1 fun _ ↦ u (a, b) with hf
      -- cost of each block
      have hcost : ∀ a, 0 < f a ∧ -log (f a) ≤ φ (T^[N * a] ω) + 1 + W a ω := by
        intro a
        by_cases ha : a ∈ G
        · obtain ⟨ha1, ha2⟩ := (Finset.mem_filter.1 ha).2
          simp only [hBad, Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_not,
            not_exists, not_lt] at ha2
          have h1 : ∀ b : Fin N, (blockToeplitz (g M) k N *ᵥ u) (a, b) =
              filterApprox T x (g M) M (T^[b] (T^[N * a - M] ω)) := by
            intro b
            have h2 := sum_coeff_mul_eq_filterApprox (T := T) (x := x) (h.zero_of_le M)
              (n := k * N) (i := N * a + b) (by have := ha1.1; omega)
              (by have := ha1.2; have := b.2; omega) ω
            rw [← Function.iterate_add_apply, show (b : ℕ) + (N * a - M) = N * a + b - M by
              have := ha1.1; omega, ← h2, Matrix.mulVec, dotProduct,
              ← Fin.sum_univ_eq_sum_range fun j ↦ g M (((N * a + b : ℕ) : ℤ) - j) * x (T^[j] ω),
              ← (finProdFinEquiv (m := k) (n := N)).sum_comp]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [blockToeplitz, hu, orbitBlock, finProdFinEquiv_apply_val]
            congr 3
            push_cast
            ring
          have h3 : orbitBlock T y N (T^[M] (T^[N * a - M] ω)) =
              orbitBlock T y N (T^[N * a] ω) := by
            rw [← Function.iterate_add_apply, Nat.add_sub_cancel' ha1.1]
          have h4 := hKδ _ ha2.1 (fun b ↦ (blockToeplitz (g M) k N *ᵥ u) (a, b)) (by
            rw [dist_pi_le_iff hδ.le]
            intro b
            have h5 := ha2.2 b
            rw [h1, Real.dist_eq]
            have h6 : orbitBlock T y N (T^[M] (T^[N * a - M] ω)) b =
                y (T^[M] (T^[b] (T^[N * a - M] ω))) := by
              rw [orbitBlock, ← Function.iterate_add_apply T b M,
                ← Function.iterate_add_apply T M b, add_comm (b : ℕ)]
            rw [h6]
            exact h5)
          rw [h3] at h4
          simp only [hf, ha, ite_true]
          exact ⟨h4.1, h4.2.trans (le_add_of_nonneg_right (hW0 a ω))⟩
        · simp only [hf, ha, ite_false]
          have hpos : ∀ b : Fin N, 0 < p 1 fun _ ↦ u (a, b) := fun b ↦ by
            rw [huv]
            have := hpω 1 (N * a + b)
            refine lt_of_lt_of_eq this (congrArg _ (funext fun i ↦ ?_))
            rw [Subsingleton.elim i 0]
            rfl
          refine ⟨Finset.prod_pos fun b _ ↦ hpos b, ?_⟩
          have hWa : W a ω = D (T^[N * a] ω) := by
            by_cases hi : int a
            · have hb' : T^[N * a - M] ω ∈ Bad M := by
                by_contra hcon
                exact ha (Finset.mem_filter.2 ⟨Finset.mem_univ a, hi, hcon⟩)
              simp only [hW, hi, ite_true, Set.indicator_of_mem hb']
              rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hi.1]
            · simp only [hW, hi, ite_false]
          rw [hWa, log_prod fun b _ ↦ (hpos b).ne', ← Finset.sum_neg_distrib]
          have h1 : ∑ b : Fin N, -log (p 1 fun _ ↦ u (a, b)) ≤
              ∑ b : Fin N, ψ (T^[b] (T^[N * a] ω)) := by
            refine Finset.sum_le_sum fun b _ ↦ ?_
            have : (fun _ : Fin 1 ↦ u (a, b)) = orbitBlock T x 1 (T^[b] (T^[N * a] ω)) := by
              ext i
              rw [huv, Subsingleton.elim i 0, orbitBlock, ← Function.iterate_add_apply,
                ← Function.iterate_add_apply]
              congr 2
              simp [add_comm]
            rw [this]
            exact le_abs_self _
          have h2 := neg_abs_le (φ (T^[N * a] ω))
          simp only [hD]
          linarith
      have hprod : changeDensity p q (blockToeplitz (g M) k N) G u =
          |(replaceRows (blockToeplitz (g M) k N) fun i ↦ i.1 ∈ G).det| * ∏ a, f a := rfl
      have hdpos : 0 < |(replaceRows (blockToeplitz (g M) k N) fun i ↦ i.1 ∈ G).det| :=
        abs_pos.2 (hdet0 G)
      have hfpos : 0 < ∏ a, f a := Finset.prod_pos fun a _ ↦ (hcost a).1
      have hGpos : 0 < changeDensity p q (blockToeplitz (g M) k N) G u := by
        rw [hprod]; exact mul_pos hdpos hfpos
      obtain ⟨h1, h2⟩ := neg_log_changeMixture_le hx.nonneg hy.nonneg (g := g M)
        (u := orbitBlock T x (k * N) ω) hGpos
      refine ⟨h1, h2.trans ?_⟩
      have h3 : -log (changeDensity p q (blockToeplitz (g M) k N) G u) ≤
          n * L + ∑ a : Fin k, (φ (T^[N * a] ω) + 1 + W a ω) := by
        rw [hprod, log_mul hdpos.ne' hfpos.ne', log_prod fun a _ ↦ (hcost a).1.ne', neg_add,
          ← Finset.sum_neg_distrib]
        refine add_le_add ?_ (Finset.sum_le_sum fun a _ ↦ (hcost a).2)
        have h4 := log_le_log (by positivity) (hdet G)
        rw [log_pow] at h4
        rw [hL, one_div, log_inv]
        linarith
      rw [hb]
      linarith
    have h1 := (hx.isDensityOf (k * N)).setIntegral_neg_log_le_of_le (hx.measurable_orbitBlock _)
      (measurable_changeMixture hx.measurable hy.measurable (g M)).aemeasurable
      (changeMixture_nonneg hx.nonneg hy.nonneg (g M))
      (lintegral_changeMixture_le_one hx.measurable hy.measurable hx.nonneg hy.nonneg
        hx.lintegral_le_one hy.lintegral_le_one hdet0)
      (hpt.mono fun ω hω ↦ hω.1) (hx.integrable _) hbi (hpt.mono fun ω hω ↦ hω.2) A
    -- the integral of the bound
    have h2 : ∫ ω in A, b ω ∂μ ≤ μ.real A * (k * log 2 + n * L) + k * ∫ ω in A, φ ω ∂μ + k +
        (k + 2 * M * I) := by
      rw [hb, integral_add (integrable_const _).integrableOn hbs.integrableOn,
        integral_finsetSum _ fun a ha ↦ (hai a ha).integrableOn]
      have h3 : ∀ a ∈ (Finset.univ : Finset (Fin k)), ∫ ω in A, (φ (T^[N * a] ω) + 1 + W a ω) ∂μ ≤
          ∫ ω in A, φ ω ∂μ + 1 + if int a then 1 else I := fun a _ ↦ by
        have i1 : Integrable (fun ω ↦ φ (T^[N * a] ω) + 1) μ := (hφk a).add (integrable_const _)
        rw [integral_add i1.integrableOn (hWi a).integrableOn,
          integral_add (hφk a).integrableOn (integrable_const _).integrableOn, hAinv φ hφi]
        refine add_le_add (add_le_add_right ?_ _) (hWI a)
        rw [setIntegral_const, smul_eq_mul, mul_one]
        exact measureReal_le_one
      refine (add_le_add_right (Finset.sum_le_sum h3) _).trans ?_
      rw [setIntegral_const, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h4 : ∑ a : Fin k, (if int a then (1 : ℝ) else I) ≤ k + 2 * M * I := by
        have h5 : ∀ a ∈ (Finset.univ : Finset (Fin k)), (if int a then (1 : ℝ) else I) ≤
            1 + if ¬ int a then I else 0 := fun a _ ↦ by
          by_cases ha : int a <;> simp [ha]
        refine (Finset.sum_le_sum h5).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, mul_one]
        gcongr
        have h6 : (Finset.univ.filter fun a ↦ ¬ int a).card ≤ 2 * M := by
          have h7 : ((Finset.univ.filter fun a ↦ ¬ int a).image fun a : Fin k ↦ (a : ℕ)) ⊆
              Finset.range M ∪ Finset.Ico (k - M) k := by
            intro j hj
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hj
            have ha' := (Finset.mem_filter.1 ha).2
            rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
            by_contra hcon
            rw [not_or, not_lt, not_and_or, not_le, not_lt] at hcon
            have ha3 := a.2
            refine ha' ⟨?_, ?_⟩
            · nlinarith [hcon.1]
            · have h8 : (a : ℕ) + 1 + M ≤ k := by omega
              calc N * a + N + M ≤ N * a + N + N * M := by
                    have := Nat.le_mul_of_pos_left M hN; omega
                _ = N * (a + 1 + M) := by ring
                _ ≤ N * k := Nat.mul_le_mul_left N h8
                _ = n := by rw [hn, mul_comm]
          rw [← Finset.card_image_of_injective _ Fin.val_injective]
          refine (Finset.card_le_card h7).trans ((Finset.card_union_le _ _).trans ?_)
          rw [Finset.card_range, Nat.card_Ico]
          omega
        exact_mod_cast h6
      nlinarith
    have hrate : ∫ ω in A, infoRate T x p n ω ∂μ =
        (∫ ω in A, -log (p n (orbitBlock T x n ω)) ∂μ) * (n : ℝ)⁻¹ := by
      rw [← integral_mul_const]; rfl
    rw [hrate]
    have h3 : ∫ ω in A, -log (p n (orbitBlock T x n ω)) ∂μ ≤
        n * (μ.real A * L) + k * (3 + ∫ ω in A, φ ω ∂μ) + (1 + 2 * M * I) := by
      have h5 : μ.real A * (k * log 2) ≤ 1 * (k * 1) := by
        have h6 := log_le_sub_one_of_pos (two_pos (α := ℝ))
        have := log_pos one_lt_two
        gcongr
        · exact measureReal_le_one
        · linarith
      rw [mul_add] at h2
      linarith
    refine (mul_le_mul_of_nonneg_right h3 (inv_nonneg.2 hn'.le)).trans_eq ?_
    rw [hn]
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    push_cast
    field_simp
  -- `k → ∞`
  have hkN : Tendsto (fun k : ℕ ↦ k * N) atTop atTop :=
    tendsto_id.atTop_mul_const' hN
  have hl : Tendsto (fun n ↦ ∫ ω in A, infoRate T x p n ω ∂μ) atTop (𝓝 (∫ ω in A, Gx ω ∂μ)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) hlim)
    have hi : Integrable (fun ω ↦ |infoRate T x p n ω - Gx ω|) μ :=
      ((hx.integrable_infoRate n).sub hGx).abs
    rw [← integral_sub (hx.integrable_infoRate n).integrableOn hGx.integrableOn]
    exact (norm_integral_le_integral_norm _).trans
      (setIntegral_le_integral hi (ae_of_all _ fun _ ↦ abs_nonneg _))
  have hr : Tendsto (fun k : ℕ ↦ μ.real A * L + (3 + ∫ ω in A, φ ω ∂μ) / N +
      (1 + 2 * M * I) * ((k * N : ℕ) : ℝ)⁻¹) atTop
      (𝓝 (μ.real A * L + (3 + ∫ ω in A, φ ω ∂μ) / N + (1 + 2 * M * I) * 0)) :=
    (((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hkN).const_mul _).const_add _
  rw [mul_zero, add_zero] at hr
  refine le_of_tendsto_of_tendsto (hl.comp hkN) hr ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact hbound k hk

/-- **Comparison of entropies per sample.** If the samples of `y` are limits in probability of
combinations of the samples of `x` whose matrices have a quadratic form at least `c |v|²`,
`0 < c ≤ 1`, then the limits of `-log p n / n` and `-log q n / n` satisfy `G_x ≤ G_y + log (1 / c)`
almost everywhere. -/
theorem ae_le_add_log_of_isPositiveApprox (hx : IsOrbitDensity T x p μ)
    (hy : IsOrbitDensity T y q μ) (hqc : ∀ n, Continuous (q n)) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    {g : ℕ → ℤ → ℝ} (h : IsPositiveApprox T x y μ c g) {Gx Gy : Ω → ℝ} (hGx : Integrable Gx μ)
    (hGy : Integrable Gy μ) (hGxT : (fun ω ↦ Gx (T ω)) =ᵐ[μ] Gx)
    (hGyT : (fun ω ↦ Gy (T ω)) =ᵐ[μ] Gy)
    (hlimx : Tendsto (fun n ↦ ∫ ω, |infoRate T x p n ω - Gx ω| ∂μ) atTop (𝓝 0))
    (hlimy : Tendsto (fun n ↦ ∫ ω, |infoRate T y q n ω - Gy ω| ∂μ) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Gx ω ≤ Gy ω + log (1 / c) := by
  set L := log (1 / c) with hL
  have hT := hx.preserving
  -- the inequality integrated over an invariant event
  have hset : ∀ A : Set Ω, MeasurableSet A → T ⁻¹' A =ᵐ[μ] A →
      ∫ ω in A, Gx ω ∂μ ≤ μ.real A * L + ∫ ω in A, Gy ω ∂μ := by
    intro A hA hAT
    have hl : Tendsto (fun n ↦ ∫ ω in A, infoRate T y q n ω ∂μ) atTop (𝓝 (∫ ω in A, Gy ω ∂μ)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ ?_) hlimy)
      have hi : Integrable (fun ω ↦ |infoRate T y q n ω - Gy ω|) μ :=
        ((hy.integrable_infoRate n).sub hGy).abs
      rw [← integral_sub (hy.integrable_infoRate n).integrableOn hGy.integrableOn]
      exact (norm_integral_le_integral_norm _).trans
        (setIntegral_le_integral hi (ae_of_all _ fun _ ↦ abs_nonneg _))
    have hr := (((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 3).add hl).const_add
      (μ.real A * L)
    rw [mul_zero, zero_add] at hr
    refine ge_of_tendsto hr ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    refine (setIntegral_le_of_isPositiveApprox hx hy hqc hc hc1 h hA hAT hGx hlimx hN).trans_eq ?_
    have : ∫ ω in A, infoRate T y q N ω ∂μ =
        (∫ ω in A, -log (q N (orbitBlock T y N ω)) ∂μ) / N := by
      rw [← integral_div]; rfl
    rw [this]
    ring
  -- the event where the inequality fails
  have hgx := hGx.1.ae_eq_mk
  have hgy := hGy.1.ae_eq_mk
  set gx := hGx.1.mk Gx
  set gy := hGy.1.mk Gy
  set A : Set Ω := {ω | gy ω + L < gx ω} with hA
  have hAm : MeasurableSet A := measurableSet_lt
    (hGy.1.stronglyMeasurable_mk.measurable.add measurable_const)
    hGx.1.stronglyMeasurable_mk.measurable
  have hAT : T ⁻¹' A =ᵐ[μ] A := by
    filter_upwards [hgx, hgy, hGxT, hGyT, hT.quasiMeasurePreserving.ae hgx,
      hT.quasiMeasurePreserving.ae hgy] with ω h1 h2 h3 h4 h5 h6
    change gy (T ω) + L < gx (T ω) ↔ gy ω + L < gx ω
    rw [← h5, ← h6, ← h1, ← h2, h3, h4]
  have h1 := hset A hAm hAT
  have hi : Integrable (fun ω ↦ Gx ω - (L + Gy ω)) μ := hGx.sub ((integrable_const L).add hGy)
  have hiL : Integrable (fun ω ↦ L + Gy ω) μ := (integrable_const L).add hGy
  have h2 : ∫ ω in A, (Gx ω - (L + Gy ω)) ∂μ ≤ 0 := by
    rw [integral_sub hGx.integrableOn hiL.integrableOn,
      integral_add (integrable_const L).integrableOn hGy.integrableOn, setIntegral_const,
      smul_eq_mul]
    linarith
  have h3 : ∀ᵐ ω ∂μ.restrict A, 0 < Gx ω - (L + Gy ω) := by
    rw [ae_restrict_iff' hAm]
    filter_upwards [hgx, hgy] with ω a1 a2 a3
    have : gy ω + L < gx ω := a3
    rw [a1, a2]
    linarith
  have h4 := (integral_eq_zero_iff_of_nonneg_ae (h3.mono fun ω hω ↦ hω.le) hi.integrableOn).1
    (le_antisymm h2 (integral_nonneg_of_ae (h3.mono fun ω hω ↦ hω.le)))
  have h5 : μ A = 0 := by
    have : ∀ᵐ _ω ∂μ.restrict A, False := by
      filter_upwards [h3, h4] with ω a1 a2
      exact absurd a2 a1.ne'
    rw [ae_restrict_iff' hAm] at this
    exact measure_eq_zero_iff_ae_notMem.2 this
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h5, hgx, hgy] with ω a1 a2 a3
  have : ¬ gy ω + L < gx ω := a1
  rw [a2, a3]
  exact not_lt.1 this

end InformationTheory
