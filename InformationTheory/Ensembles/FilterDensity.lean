module

public import InformationTheory.EntropyPower.SecondMoment
public import InformationTheory.Ensembles.Filter
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration

/-! # Densities of the output of a filter for independent samples

Let `X` be a sequence of independent samples, of finite power, whose blocks have bounded densities,
and let `Z` be the output of a filter of square summable impulse response `h`. If the matrices
`(h (i - j))`, `i, j < m`, are invertible, the blocks of `Z` have bounded densities of finite
entropy (`exists_hasBlockDensities_of_isFilterOutput`): `m` successive samples of `Z` are the image
by the matrix of `m` successive samples of `X`, plus a variable that depends on the other samples of
`X` and is independent of these.

The matrices are invertible when the frequency response `R` is a nonnegative function that is not
zero almost everywhere (`det_toeplitz_impulseResponse_ne_zero`): their real parts are the covariance
matrices of the spectral density `R` (`spectralToeplitz`), whose quadratic form is
`∫ R(ν) |∑ₖ xₖ e^{2πikν}|² dν`, and a trigonometric polynomial has finitely many zeros.

For white noise every square integrable frequency response has an output
(`exists_isFilterOutput_whiteNoise`).

## Main definitions

* `InformationTheory.spectralCovariance`, `InformationTheory.spectralToeplitz`

## Main statements

* `InformationTheory.exists_hasBlockDensities_of_isFilterOutput`
* `InformationTheory.posDef_spectralToeplitz`,
  `InformationTheory.det_toeplitz_impulseResponse_ne_zero`
* `InformationTheory.exists_isFilterOutput_whiteNoise`,
  `InformationTheory.exists_hasSymbol_whiteNoise`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal

namespace InformationTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

section Law

/-- If the law of `U` is at most `C` times the Lebesgue measure and `V` is independent of `U`, the
law of `U + V` is at most `C` times the Lebesgue measure. -/
theorem map_add_le_of_indepFun [IsProbabilityMeasure P] {m : ℕ} {U V : Ω → Fin m → ℝ}
    (hU : Measurable U) (hV : Measurable V) (hind : IndepFun U V P) {C : ℝ≥0∞}
    (hC : P.map U ≤ C • (volume : Measure (Fin m → ℝ))) :
    P.map (fun ω ↦ U ω + V ω) ≤ C • volume := by
  have hadd : Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ p.1 + p.2 := measurable_add
  have h1 : P.map (fun ω ↦ U ω + V ω) = ((P.map V).prod (P.map U)).map fun p ↦ p.1 + p.2 := by
    rw [← hind.symm.map_prod_eq_prod_map_map hV.aemeasurable hU.aemeasurable,
      Measure.map_map hadd (hV.prodMk hU)]
    congr 1
    ext ω : 1
    simp [add_comm]
  refine Measure.le_iff.2 fun s hs ↦ ?_
  rw [h1, Measure.map_apply hadd hs, Measure.prod_apply (hadd hs)]
  calc _ ≤ ∫⁻ _, C * volume s ∂(P.map V) := by
        refine lintegral_mono fun x ↦ (hC _).trans (le_of_eq ?_)
        rw [smul_apply, smul_eq_mul]
        congr 1
        exact measure_preimage_add volume x s
    _ = (C • (volume : Measure (Fin m → ℝ))) s := by simp

/-- A random vector of finite second moments whose law is at most a multiple of the Lebesgue measure
has a measurable density of finite entropy. -/
theorem exists_isDensityOf_of_map_le [IsProbabilityMeasure P] {m : ℕ} {Y : Ω → Fin m → ℝ}
    (hY : Measurable Y) {C : ℝ≥0} (hC : P.map Y ≤ (C : ℝ≥0∞) • (volume : Measure (Fin m → ℝ)))
    (h₂ : Integrable (fun ω ↦ ∑ i, Y ω i ^ 2) P) :
    ∃ q : (Fin m → ℝ) → ℝ, IsDensityOf q Y P volume ∧ Integrable fun x ↦ negMulLog (q x) := by
  have hac : P.map Y ≪ volume := (Measure.absolutelyContinuous_of_le hC).trans
    Measure.smul_absolutelyContinuous
  set q : (Fin m → ℝ) → ℝ := fun x ↦ ((P.map Y).rnDeriv volume x).toReal with hq
  have hqm : Measurable q := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hq0 : ∀ x, 0 ≤ q x := fun x ↦ ENNReal.toReal_nonneg
  have hd : IsDensityOf q Y P volume := by
    refine ⟨hq0, hqm.aemeasurable, ?_⟩
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq _ _ hac]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.rnDeriv_ne_top (P.map Y) volume] with x hx
    rw [hq, ENNReal.ofReal_toReal hx]
  have hprob := hd.isProbDensity hY
  have h₂' : Integrable fun x : Fin m → ℝ ↦ (∑ i, x i ^ 2) * q x := by
    have h := (hd.integrable_comp_iff hY (f := fun x : Fin m → ℝ ↦ ∑ i, x i ^ 2)
      (by fun_prop : Continuous _).aemeasurable).1 h₂
    exact h.congr (ae_of_all _ fun x ↦ mul_comm _ _)
  have hle : ∀ᵐ x, q x ≤ C := by
    have h1 : (P.map Y).rnDeriv volume ≤ᵐ[volume] fun _ ↦ (C : ℝ≥0∞) := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
        fun s _ _ ↦ (Measure.setLIntegral_rnDeriv_le s).trans ((hC s).trans (le_of_eq ?_))
      simp
    filter_upwards [h1] with x hx
    exact ENNReal.toReal_le_of_le_ofReal C.2 (by simpa using hx)
  refine ⟨q, hd, integrable_negMulLog_of_integrable_max hq0 hqm.aestronglyMeasurable h₂' ?_⟩
  refine Integrable.mono' (hprob.2.1.mul_const |log C|)
    ((continuous_negMulLog.measurable.comp hqm).neg.max measurable_const).aestronglyMeasurable ?_
  filter_upwards [hle] with x hx
  rw [norm_of_nonneg (le_max_right _ _)]
  refine max_le ?_ (mul_nonneg (hq0 x) (abs_nonneg _))
  rw [negMulLog, neg_mul, neg_neg]
  rcases (hq0 x).eq_or_lt with h0 | h0
  · simp [← h0]
  · exact mul_le_mul_of_nonneg_left ((log_le_log h0 hx).trans (le_abs_self _)) h0.le

end Law

section Output

variable [IsProbabilityMeasure P] {X Z : ℤ → Ω → ℝ} {p : (n : ℕ) → (Fin n → ℝ) → ℝ} {h : ℤ → ℝ}

/-- The contribution to the output sample `i` of the input samples of the block `[0, m)`. -/
private def innerSample (h : ℤ → ℝ) (X : ℤ → Ω → ℝ) (m : ℕ) (ω : Ω) (i : Fin m) : ℝ :=
  ∑ l : Fin m, h (((i : ℕ) : ℤ) - ((l : ℕ) : ℤ)) * X ((l : ℕ) : ℤ) ω

/-- The partial sums of the output sample `i` over the input samples outside a set `I`. -/
private noncomputable def outerPartial (h : ℤ → ℝ) (I : Set ℤ) (i : ℤ) (M : ℕ)
    (y : (Iᶜ : Set ℤ) → ℝ) : ℝ := by
  classical
  exact ∑ j ∈ Finset.Icc (-(M : ℤ)) M, if hj : i - j ∈ Iᶜ then h j * y ⟨i - j, hj⟩ else 0

omit [MeasurableSpace Ω] in
private theorem partialSum_eq (h : ℤ → ℝ) (X : ℤ → Ω → ℝ) {m M : ℕ} (hM : m ≤ M) (i : Fin m)
    (ω : Ω) : ∑ j ∈ Finset.Icc (-(M : ℤ)) M, h j * X (((i : ℕ) : ℤ) - j) ω =
      innerSample h X m ω i + outerPartial h (Set.Ico (0 : ℤ) m) ((i : ℕ) : ℤ) M
        fun l : ((Set.Ico (0 : ℤ) m)ᶜ : Set ℤ) ↦ X l ω := by
  classical
  have hi := i.2
  have h1 : innerSample h X m ω i = ∑ j ∈ Finset.Icc (-(M : ℤ)) M,
      if ¬ ((i : ℕ) : ℤ) - j ∈ (Set.Ico (0 : ℤ) m)ᶜ then h j * X (((i : ℕ) : ℤ) - j) ω else 0 := by
    rw [innerSample, ← Finset.sum_filter]
    refine Finset.sum_bij' (fun l _ ↦ ((i : ℕ) : ℤ) - ((l : ℕ) : ℤ))
      (fun j hj ↦ ⟨(((i : ℕ) : ℤ) - j).toNat, ?_⟩) ?_ ?_ ?_ ?_ ?_
    · simp only [Finset.mem_filter, Set.mem_compl_iff, Set.mem_Ico, not_not] at hj
      omega
    · intro l _
      have := l.2
      simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_compl_iff, Set.mem_Ico, not_not]
      omega
    · intro j hj; exact Finset.mem_univ _
    · intro l _; ext; simp
    · intro j hj
      simp only [Finset.mem_filter, Set.mem_compl_iff, Set.mem_Ico, not_not] at hj
      simp only
      omega
    · intro l _; simp
  rw [h1, outerPartial, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : ((i : ℕ) : ℤ) - j ∈ (Set.Ico (0 : ℤ) m)ᶜ
  · simp only [hj, not_true_eq_false, ite_false, dite_true, zero_add]
  · simp only [hj, not_false_eq_true, ite_true, dite_false, add_zero]

private theorem measurable_outerPartial (h : ℤ → ℝ) (I : Set ℤ) (i : ℤ) (M : ℕ) :
    Measurable (outerPartial h I i M) := by
  classical
  refine Finset.measurable_fun_sum _ fun j _ ↦ ?_
  by_cases hj : i - j ∈ Iᶜ
  · simp only [hj, dite_true]
    exact measurable_const.mul (measurable_pi_apply _)
  · simp only [hj, dite_false]
    exact measurable_const

/-- **Densities of a filtered sequence of independent samples.** If the blocks of `X` have bounded
densities, and the matrices `(h (i - j))` of the impulse response are invertible, the blocks of the
output of the filter have densities of finite entropy. -/
theorem exists_hasBlockDensities_of_isFilterOutput (hX : ∀ k, Measurable (X k))
    (hind : iIndepFun X P) (hstat : IsStationarySequence X P)
    (h₂ : Integrable (fun ω ↦ X 0 ω ^ 2) P)
    (hp : HasBlockDensities X P p) {C : ℕ → ℝ≥0} (hC : ∀ m x, p m x ≤ C m)
    (hZ : IsFilterOutput h X Z P)
    (hdet : ∀ m, (Matrix.of fun i j : Fin m ↦ h (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ))).det ≠ 0) :
    ∃ q : (n : ℕ) → (Fin n → ℝ) → ℝ, HasBlockDensities Z P q ∧
      ∀ n, Integrable fun x ↦ negMulLog (q n x) := by
  have hXL := memLp_apply hX hstat h₂
  have hZL : ∀ k, MemLp (Z k) 2 P := fun k ↦ (tendsto_eLpNorm_of_tendsto_sub (ρ := P)
    (f := fun M ω ↦ ∑ j ∈ Finset.Icc (-(M : ℤ)) M, h j * X (k - j) ω) (hZ k)
    fun M ↦ memLp_finsetSum _ fun j _ ↦ (hXL _).1.const_mul _).1
  suffices ∀ m, ∃ q : (Fin m → ℝ) → ℝ, IsDensityOf q (sampleBlock Z m) P volume ∧
      Integrable fun x ↦ negMulLog (q x) by
    choose q hq1 hq2 using this
    exact ⟨q, fun n ↦ ⟨(hq1 n).nonneg, (hq1 n).aemeasurable, (hq1 n).map_eq⟩, hq2⟩
  intro m
  set I : Set ℤ := Set.Ico (0 : ℤ) m with hI
  -- the part of the output that depends on the samples outside the block
  have hsub : ∀ i : Fin m, ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂P, Tendsto (fun k ↦
      ∑ j ∈ Finset.Icc (-(ns k : ℤ)) (ns k), h j * X (((i : ℕ) : ℤ) - j) ω) atTop
      (𝓝 (Z ((i : ℕ) : ℤ) ω)) := fun i ↦
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (hZ ((i : ℕ) : ℤ))).exists_seq_tendsto_ae
  choose ns hns hlim using hsub
  set G : ((Iᶜ : Set ℤ) → ℝ) → Fin m → ℝ := fun y i ↦
    limUnder atTop fun k ↦ outerPartial h I ((i : ℕ) : ℤ) (ns i k) y with hG
  have hGm : Measurable G := Measurable.of_eval fun i ↦ (StronglyMeasurable.limUnder fun k ↦
    (measurable_outerPartial h I _ (ns i k)).stronglyMeasurable).measurable
  set T : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i j : Fin m ↦ h (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) with hT
  have hrI : Measurable fun ω (l : I) ↦ X l ω := Measurable.of_eval fun l ↦ hX _
  have hrc : Measurable fun ω (l : (Iᶜ : Set ℤ)) ↦ X l ω := Measurable.of_eval fun l ↦ hX _
  set V : Ω → Fin m → ℝ := fun ω ↦ G fun l : (Iᶜ : Set ℤ) ↦ X l ω with hV
  have hVm : Measurable V := hGm.comp hrc
  have hTm : Measurable (Matrix.toLin' T) :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  have hUeq : innerSample h X m = Matrix.toLin' T ∘ sampleBlock X m := by
    ext ω i
    simp only [innerSample, Function.comp_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, hT,
      Matrix.of_apply, sampleBlock]
  have hUm : Measurable (innerSample h X m) := by
    rw [hUeq]; exact hTm.comp (measurable_sampleBlock hX m)
  have hae : sampleBlock Z m =ᵐ[P] fun ω ↦ innerSample h X m ω + V ω := by
    filter_upwards [ae_all_iff.2 hlim] with ω hω
    ext i
    have h1 : Tendsto (fun k ↦ outerPartial h I ((i : ℕ) : ℤ) (ns i k)
        fun l : (Iᶜ : Set ℤ) ↦ X l ω) atTop
        (𝓝 (Z ((i : ℕ) : ℤ) ω - innerSample h X m ω i)) := by
      refine ((hω i).sub_const (innerSample h X m ω i)).congr' ?_
      filter_upwards [(hns i).tendsto_atTop.eventually (eventually_ge_atTop m)] with k hk
      rw [partialSum_eq h X hk i ω]
      ring
    have h2 : V ω i = Z ((i : ℕ) : ℤ) ω - innerSample h X m ω i := h1.limUnder_eq
    rw [Pi.add_apply, h2, sampleBlock]
    ring
  -- independence
  have hindep : IndepFun (innerSample h X m) V P := by
    have h1 := hind.indepFun_set I Iᶜ disjoint_compl_right hX
    set A : (I → ℝ) → Fin m → ℝ := fun y i ↦ ∑ l : Fin m, h (((i : ℕ) : ℤ) - ((l : ℕ) : ℤ)) *
      y ⟨((l : ℕ) : ℤ), by have := l.2; simp only [hI, Set.mem_Ico]; omega⟩ with hA
    have hAm : Measurable A := Measurable.of_eval fun i ↦ Finset.measurable_fun_sum _ fun l _ ↦
      measurable_const.mul (measurable_pi_apply _)
    exact h1.comp hAm hGm
  -- the law of the inner part
  have hXlaw : P.map (sampleBlock X m) ≤ ((C m : ℝ≥0) : ℝ≥0∞) • (volume : Measure (Fin m → ℝ)) := by
    rw [(hp m).2.2, ← withDensity_const]
    refine withDensity_mono (ae_of_all _ fun x ↦ ?_)
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hC m x)
  have hUlaw : P.map (innerSample h X m) ≤ ((C m * |T.det⁻¹|.toNNReal : ℝ≥0) : ℝ≥0∞) •
      (volume : Measure (Fin m → ℝ)) := by
    rw [hUeq, ← Measure.map_map hTm (measurable_sampleBlock hX m)]
    refine (Measure.map_mono hXlaw hTm).trans (le_of_eq ?_)
    rw [Measure.map_smul _ hTm.aemeasurable, Real.map_matrix_volume_pi_eq_smul_volume_pi (hdet m),
      smul_smul]
    rfl
  obtain ⟨q, hq1, hq2⟩ := exists_isDensityOf_of_map_le (hUm.add hVm)
    (map_add_le_of_indepFun hUm hVm hindep hUlaw) (by
      have h1 : Integrable (fun ω ↦ ∑ i, sampleBlock Z m ω i ^ 2) P :=
        integrable_finsetSum _ fun i _ ↦ (hZL _).integrable_sq
      refine h1.congr ?_
      filter_upwards [hae] with ω hω
      rw [hω]
      rfl)
  exact ⟨q, ⟨hq1.nonneg, hq1.aemeasurable, (Measure.map_congr hae).trans hq1.map_eq⟩, hq2⟩

end Output

section Toeplitz

/-- A trigonometric polynomial `∑ᵢ vᵢ e^{2πiiν}` that vanishes at infinitely many points of
`(-1/2, 1/2]` is zero. -/
theorem eq_zero_of_infinite_zeros {m : ℕ} {v : Fin m → ℝ} {S : Set ℝ} (hS : S.Infinite)
    (hS1 : S ⊆ Set.Ioc (-1 / 2) (1 / 2))
    (h : ∀ ν ∈ S,
      ∑ i : Fin m, (v i : ℂ) * Complex.exp (2 * π * Complex.I * ((i : ℕ) : ℂ) * ν) = 0) :
    v = 0 := by
  set A : Polynomial ℂ := ∑ i : Fin m, Polynomial.monomial (i : ℕ) (v i : ℂ) with hA
  set e : ℝ → ℂ := fun ν ↦ Complex.exp (2 * π * Complex.I * ν) with he
  have heval : ∀ ν : ℝ, A.eval (e ν) =
      ∑ i : Fin m, (v i : ℂ) * Complex.exp (2 * π * Complex.I * ((i : ℕ) : ℂ) * ν) := fun ν ↦ by
    rw [hA, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.eval_monomial, he, ← Complex.exp_natCast_mul]
    congr 2
    ring
  have hinj : Set.InjOn e S := by
    intro a ha b hb hab
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hab
    have hπ : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [pi_ne_zero]
    have h1 : (a : ℂ) = b + n := by
      have h2 : (2 * π * Complex.I : ℂ) * a = 2 * π * Complex.I * (b + n) := by rw [hn]; ring
      exact mul_left_cancel₀ hπ h2
    have h2 : a = b + n := by exact_mod_cast h1
    have h3 := hS1 ha
    have h4 := hS1 hb
    have h5 : (n : ℝ) < 1 := by linarith [h3.2, h4.1]
    have h6 : (-1 : ℝ) < n := by linarith [h3.1, h4.2]
    have h7 : n = 0 := by
      have h8 : n < 1 := by exact_mod_cast h5
      have h9 : -1 < n := by exact_mod_cast h6
      omega
    rw [h2, h7]; simp
  have hA0 : A = 0 := Polynomial.eq_zero_of_infinite_isRoot A ((hS.image hinj).mono (by
    rintro _ ⟨ν, hν, rfl⟩
    change A.eval (e ν) = 0
    rw [heval]
    exact h ν hν))
  ext i
  have h1 := congrArg (fun B : Polynomial ℂ ↦ B.coeff (i : ℕ)) hA0
  simp only [hA, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero,
    Finsupp.single_apply] at h1
  rw [Finset.sum_eq_single i (fun j _ hj ↦ ite_eq_right fun h ↦ hj (Fin.ext h)) (by simp)] at h1
  simpa using h1

/-- The covariance `∫_{-1/2}^{1/2} S(ν) cos 2πkν dν` at lag `k` of a stationary sequence with
spectral density `S`. -/
noncomputable def spectralCovariance (S : ℝ → ℝ) (k : ℤ) : ℝ :=
  ∫ ν in (-1 / 2 : ℝ)..(1 / 2), S ν * cos (2 * π * k * ν)

/-- The covariance matrix `(R(i - j))ᵢⱼ` of `n` successive samples of a stationary sequence with
spectral density `S`. -/
noncomputable def spectralToeplitz (S : ℝ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ spectralCovariance S ((i : ℤ) - j)

/-- For an integrable nonnegative spectral density `S` that is not zero almost everywhere, the
covariance matrices are positive definite: their quadratic form is
`∫ S(ν) |∑ₖ xₖ e^{2πikν}|² dν`, and a trigonometric polynomial has finitely many zeros. -/
theorem posDef_spectralToeplitz_of_not_ae_eq_zero {S : ℝ → ℝ} (hS₀ : ∀ ν, 0 ≤ S ν)
    (hS : IntervalIntegrable S volume (-1 / 2) (1 / 2))
    (hS₁ : ¬ ∀ᵐ ν ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))), S ν = 0) (n : ℕ) :
    (spectralToeplitz S n).PosDef := by
  have hint : ∀ k : ℤ, IntervalIntegrable (fun ν ↦ S ν * cos (2 * π * k * ν)) volume
      (-1 / 2) (1 / 2) := fun k ↦ hS.mul_continuousOn (by fun_prop : Continuous _).continuousOn
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.IsHermitian.ext fun i j ↦ ?_, fun x hx ↦ ?_⟩
  · rw [star_trivial]
    simp only [spectralToeplitz, spectralCovariance]
    refine intervalIntegral.integral_congr fun ν _ ↦ ?_
    rw [← cos_neg]
    congr 2
    push_cast
    ring
  set A : ℝ → ℝ := fun ν ↦ ∑ k : Fin n, x k * cos (2 * π * k * ν)
  set B : ℝ → ℝ := fun ν ↦ ∑ k : Fin n, x k * sin (2 * π * k * ν)
  have hQ : ∀ ν, ∑ i : Fin n, ∑ j : Fin n, x i * x j * (S ν * cos (2 * π * ((i : ℤ) - j : ℤ) * ν)) =
      S ν * (A ν ^ 2 + B ν ^ 2) := fun ν ↦ by
    have h1 : A ν ^ 2 + B ν ^ 2 = ∑ i : Fin n, ∑ j : Fin n,
        x i * x j * cos (2 * π * ((i : ℤ) - j : ℤ) * ν) := by
      simp only [A, B, sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast
      rw [show 2 * π * ((i : ℝ) - j) * ν = 2 * π * i * ν - 2 * π * j * ν by ring, cos_sub]
      ring
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hdot : dotProduct (star x) ((spectralToeplitz S n).mulVec x) =
      ∫ ν in (-1 / 2 : ℝ)..(1 / 2), S ν * (A ν ^ 2 + B ν ^ 2) := by
    have hij : ∀ i j : Fin n, IntervalIntegrable (fun ν ↦ x i * x j *
        (S ν * cos (2 * π * ((i : ℤ) - j : ℤ) * ν))) volume (-1 / 2) (1 / 2) :=
      fun i j ↦ (hint _).const_mul _
    have hi : ∀ i : Fin n, IntervalIntegrable (fun ν ↦ ∑ j : Fin n, x i * x j *
        (S ν * cos (2 * π * ((i : ℤ) - j : ℤ) * ν))) volume (-1 / 2) (1 / 2) := fun i ↦ by
      have h := IntervalIntegrable.sum (Finset.univ : Finset (Fin n))
        (f := fun j ν ↦ x i * x j * (S ν * cos (2 * π * ((i : ℤ) - j : ℤ) * ν)))
        fun j _ ↦ hij i j
      rwa [Finset.sum_fn] at h
    simp_rw [← hQ]
    rw [intervalIntegral.integral_finsetSum fun i _ ↦ hi i]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun j _ ↦ hij i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, spectralToeplitz, spectralCovariance]
    ring
  rw [hdot]
  have hf0 : ∀ ν, 0 ≤ S ν * (A ν ^ 2 + B ν ^ 2) := fun ν ↦
    mul_nonneg (hS₀ ν) (by positivity)
  have hfi : IntervalIntegrable (fun ν ↦ S ν * (A ν ^ 2 + B ν ^ 2)) volume (-1 / 2) (1 / 2) :=
    hS.mul_continuousOn (by fun_prop : Continuous fun ν ↦ A ν ^ 2 + B ν ^ 2).continuousOn
  rw [intervalIntegral.integral_of_le (by norm_num)]
  refine lt_of_le_of_ne (integral_nonneg hf0) fun h0 ↦ ?_
  have h1 := (integral_eq_zero_iff_of_nonneg hf0
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1 hfi)).1 h0.symm
  -- the trigonometric polynomial vanishes where `S` does not
  set Z : Set ℝ := {ν ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2) | A ν = 0 ∧ B ν = 0}
  have hZ : Z.Infinite := fun hfin ↦ hS₁ <| by
    filter_upwards [h1, ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (hfin.measure_zero volume))]
      with ν a1 a2 a3
    refine (mul_eq_zero.1 a1).resolve_right fun a4 ↦ a3 ⟨a2, ?_⟩
    constructor <;> nlinarith [sq_nonneg (A ν), sq_nonneg (B ν)]
  refine hx (eq_zero_of_infinite_zeros hZ (fun ν hν ↦ hν.1) fun ν hν ↦ ?_)
  have he : ∀ k : Fin n, Complex.exp (2 * π * Complex.I * ((k : ℕ) : ℂ) * ν) =
      (cos (2 * π * k * ν) : ℂ) + (sin (2 * π * k * ν) : ℂ) * Complex.I := fun k ↦ by
    rw [show 2 * π * Complex.I * ((k : ℕ) : ℂ) * ν = ((2 * π * k * ν : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hA : ((A ν : ℝ) : ℂ) = 0 := by rw [hν.2.1, Complex.ofReal_zero]
  have hB : ((B ν : ℝ) : ℂ) = 0 := by rw [hν.2.2, Complex.ofReal_zero]
  simp only [A, B, Complex.ofReal_sum, Complex.ofReal_mul] at hA hB
  simp_rw [he, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
  rw [hA, hB, zero_mul, add_zero]

/-- For an integrable spectral density, nonnegative and positive almost everywhere, the
covariance matrices are positive definite. -/
theorem posDef_spectralToeplitz {S : ℝ → ℝ} (hS₀ : ∀ ν, 0 ≤ S ν)
    (hSpos : ∀ᵐ ν ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))), 0 < S ν)
    (hS : IntervalIntegrable S volume (-1 / 2) (1 / 2)) (n : ℕ) :
    (spectralToeplitz S n).PosDef := by
  refine posDef_spectralToeplitz_of_not_ae_eq_zero hS₀ hS (fun h ↦ ?_) n
  have h1 : ∀ᵐ _ν ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))), False := by
    filter_upwards [h, hSpos] with ν a b using b.ne' a
  rw [ae_iff] at h1
  norm_num at h1

/-- The matrices of the impulse response of a nonnegative frequency response `r` that is not zero
almost everywhere are invertible: their real parts are the covariance matrices of the spectral
density `r`. -/
theorem det_toeplitz_impulseResponse_ne_zero {r : ℝ → ℝ} (hr0 : ∀ ν, 0 ≤ r ν)
    (hr : IntegrableOn r (Set.Ioc (-1 / 2 : ℝ) (1 / 2)))
    (hr1 : ¬ ∀ᵐ ν ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))), r ν = 0) (m : ℕ) :
    (Matrix.of fun i j : Fin m ↦ (impulseResponse (fun ν ↦ (r ν : ℂ))
      (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ))).re).det ≠ 0 := by
  have hr' : IntervalIntegrable r volume (-1 / 2) (1 / 2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2 hr
  convert (posDef_spectralToeplitz_of_not_ae_eq_zero hr0 hr' hr1 m).det_pos.ne' using 2
  ext i j
  rw [Matrix.of_apply, impulseResponse, spectralToeplitz, spectralCovariance]
  set d : ℤ := ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)
  have he : ∀ ν : ℝ, 2 * π * Complex.I * (d : ℂ) * ν =
      ((2 * π * d * ν : ℝ) : ℂ) * Complex.I := fun ν ↦ by push_cast; ring
  have hc : IntervalIntegrable (fun ν : ℝ ↦ (r ν : ℂ) *
      Complex.exp (2 * π * Complex.I * (d : ℂ) * ν)) volume (-1 / 2) (1 / 2) :=
    IntervalIntegrable.mul_continuousOn (f := fun ν ↦ (r ν : ℂ))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2 (Integrable.ofReal hr))
      (by fun_prop : Continuous _).continuousOn
  have h1 := Complex.reCLM.intervalIntegral_comp_comm hc
  simp only [Complex.reCLM_apply, Complex.re_ofReal_mul] at h1
  rw [← h1]
  refine intervalIntegral.integral_congr fun ν _ ↦ ?_
  rw [he, Complex.exp_ofReal_mul_I_re]

end Toeplitz

section WhiteNoise

/-- The law of a sequence of independent centred Gaussian samples of variance `N`. -/
noncomputable def gaussianSequence (N : ℝ) : Measure (ℤ → ℝ) :=
  Measure.infinitePi fun _ ↦ gaussianReal 0 N.toNNReal

instance (N : ℝ) : IsProbabilityMeasure (gaussianSequence N) := by
  unfold gaussianSequence; infer_instance

/-- The coordinates of the sequence. -/
def coordSequence (k : ℤ) (ω : ℤ → ℝ) : ℝ := ω k

variable {N : ℝ}

theorem measurable_coordSequence (k : ℤ) : Measurable (coordSequence k) := measurable_pi_apply k

theorem iIndepFun_coordSequence (N : ℝ) : iIndepFun coordSequence (gaussianSequence N) :=
  iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id

theorem hasLaw_coordSequence (N : ℝ) (k : ℤ) :
    HasLaw (coordSequence k) (gaussianReal 0 N.toNNReal) (gaussianSequence N) :=
  ⟨(measurable_coordSequence k).aemeasurable, Measure.infinitePi_map_eval _ _⟩

theorem sampleLaw_coordSequence (N : ℝ) :
    sampleLaw coordSequence (gaussianSequence N) = gaussianSequence N :=
  Measure.map_id

theorem isStationarySequence_coordSequence (N : ℝ) :
    IsStationarySequence coordSequence (gaussianSequence N) := by
  rw [IsStationarySequence, sampleLaw_coordSequence]
  refine ⟨measurable_sampleShift, ?_⟩
  have h2 : iIndepFun (fun (k : ℤ) (ω : ℤ → ℝ) ↦ ω (k + 1)) (gaussianSequence N) :=
    (iIndepFun_coordSequence N).precomp (g := fun i : ℤ ↦ i + 1) (add_left_injective 1)
  have h3 := (iIndepFun_iff_map_fun_eq_infinitePi_map fun k ↦ measurable_pi_apply (k + 1)).1 h2
  have h4 : ∀ k : ℤ, (gaussianSequence N).map (fun ω : ℤ → ℝ ↦ ω (k + 1)) =
      gaussianReal 0 N.toNNReal := fun k ↦ (hasLaw_coordSequence N (k + 1)).map_eq
  simp_rw [h4] at h3
  exact h3

theorem integrable_sq_coordSequence (N : ℝ) :
    Integrable (fun ω ↦ coordSequence 0 ω ^ 2) (gaussianSequence N) := by
  have h := memLp_id_gaussianReal (μ := 0) (v := N.toNNReal) 2
  rw [← (hasLaw_coordSequence N 0).map_eq, memLp_map_measure_iff aestronglyMeasurable_id
    (measurable_coordSequence 0).aemeasurable] at h
  exact h.integrable_sq

/-- The densities of blocks of white noise are bounded. -/
theorem prod_gaussianPDFReal_le (N : ℝ) (m : ℕ) (x : Fin m → ℝ) :
    ∏ i, gaussianPDFReal 0 N.toNNReal (x i) ≤ (((√(2 * π * N.toNNReal))⁻¹ ^ m).toNNReal : ℝ≥0) := by
  rw [Real.coe_toNNReal _ (by positivity)]
  calc _ ≤ ∏ _i : Fin m, (√(2 * π * N.toNNReal))⁻¹ := by
        refine Finset.prod_le_prod₀ (fun i _ ↦ gaussianPDFReal_nonneg _ _ _) fun i _ ↦ ?_
        rw [gaussianPDFReal]
        refine mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2 ?_)
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)
    _ = _ := by simp

/-- The spectral measure of white noise of power `N` is `N` times the Lebesgue measure. -/
theorem isSpectralMeasure_gaussianSequence (hN : 0 ≤ N) :
    IsSpectralMeasure pathShift (fun ω : ℤ → ℝ ↦ ω 0) (gaussianSequence N)
      (ENNReal.ofReal N • circleMeasure) := by
  intro m
  have h0 : ∫ θ, (fourier m θ : ℂ).re ∂circleMeasure = if m = 0 then 1 else 0 := by
    have h1 := integral_re_fourier_mul m 0
    simp only [fourier_zero, Complex.one_re, mul_one, neg_zero] at h1
    rw [h1]
    split_ifs <;> norm_num
  have hmean : ∀ k, ∫ ω, coordSequence k ω ∂(gaussianSequence N) = 0 := fun k ↦ by
    rw [(hasLaw_coordSequence N k).integral_eq, integral_id_gaussianReal]
  rw [integral_smul_measure, ENNReal.toReal_ofReal hN, h0, covariance]
  have h1 : ∀ ω : ℤ → ℝ, ω 0 * pathShift m ω 0 = coordSequence 0 ω * coordSequence m ω := fun ω ↦ by
    simp [pathShift, coordSequence]
  simp_rw [h1]
  by_cases hm : m = 0
  · subst hm
    have h2 : ∫ ω, coordSequence 0 ω ^ 2 ∂(gaussianSequence N) = N := by
      have h3 := (hasLaw_coordSequence N 0).variance_eq
      rw [variance_id_gaussianReal, variance_of_integral_eq_zero
        (measurable_coordSequence 0).aemeasurable (hmean 0), Real.coe_toNNReal N hN] at h3
      exact h3
    simp only [← sq, h2, ite_true, smul_eq_mul, mul_one]
  · have h2 := IndepFun.integral_fun_mul_eq_mul_integral
      ((iIndepFun_coordSequence N).indepFun (Ne.symm hm))
      (measurable_coordSequence 0).aestronglyMeasurable
      (measurable_coordSequence m).aestronglyMeasurable
    rw [h2, hmean, zero_mul]
    simp [hm]

/-- For white noise, every real filter of square integrable frequency response `R` has an output:
the shifts of a variable `y` whose symbol is `R`. -/
theorem exists_hasSymbol_whiteNoise (hN : 0 ≤ N) {R : ℝ → ℂ}
    (hR : MemLp R 2 (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))))
    (hRconj : ∀ ν, R (-ν) = (starRingEnd ℂ) (R ν)) :
    ∃ y : (ℤ → ℝ) → ℝ, Measurable y ∧
      HasSymbol pathShift (fun ω : ℤ → ℝ ↦ ω 0) (gaussianSequence N)
        (ENNReal.ofReal N • circleMeasure) y (AddCircle.liftIoc (1 : ℝ) (-1 / 2) R) ∧
      IsFilterOutput (fun j ↦ (impulseResponse R j).re) coordSequence
        (fun k ω ↦ y (pathShift k ω)) (gaussianSequence N) := by
  have hσ := isShiftAction_pathShift (isStationarySequence_coordSequence N)
  have hx := memLp_coord (P := gaussianSequence N) measurable_coordSequence
    (integrable_sq_coordSequence N)
  rw [sampleLaw_coordSequence] at hσ hx
  have hν := isSpectralMeasure_gaussianSequence hN
  have hfin : IsFiniteMeasure (ENNReal.ofReal N • circleMeasure) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  obtain ⟨hL, hlim⟩ := tendsto_trigPoly_filterPartial hR hRconj
  set c := filterPartial fun j ↦ (impulseResponse R j).re with hc
  have hsym : ∀ M, HasSymbol pathShift (fun ω : ℤ → ℝ ↦ ω 0) (gaussianSequence N)
      (ENNReal.ofReal N • circleMeasure)
      (shiftSum pathShift (fun ω : ℤ → ℝ ↦ ω 0) (c M)) (trigPoly (c M)) := fun M ↦ by
    have h1 := (hasSymbol_self (ν := ENNReal.ofReal N • circleMeasure) hσ hx).shiftSum hσ hx (c M)
    simpa only [mul_one] using h1
  have hlim' : Tendsto (fun M ↦ eLpNorm (trigPoly (c M) - AddCircle.liftIoc (1 : ℝ) (-1 / 2) R) 2
      (ENNReal.ofReal N • circleMeasure)) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal N ^ (1 / (2 : ℝ≥0∞)).toReal) hlim
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top))
    rw [mul_zero] at h1
    refine h1.congr fun M ↦ ?_
    have hm : AEStronglyMeasurable (trigPoly (c M) - AddCircle.liftIoc (1 : ℝ) (-1 / 2) R)
        circleMeasure := (continuous_trigPoly _).aestronglyMeasurable.sub hL.aestronglyMeasurable
    rw [eLpNorm_smul_measure_of_ne_top (by simp) _ _ hm, smul_eq_mul]
  obtain ⟨y, hym, hy, hylim⟩ := exists_hasSymbol_of_tendsto hν hσ hx hsym
    (hL.aestronglyMeasurable.smul_measure _) hlim'
  have hyL := (hy.eLpNorm_eq hν hσ hx).1
  refine ⟨y, hym, hy, fun k ↦ hylim.congr fun M ↦ ?_⟩
  rw [← eLpNorm_comp_measurePreserving ((memLp_shiftSum hσ hx (c M)).sub hyL).aestronglyMeasurable
    (hσ.preserving k)]
  congr 1
  ext ω
  simp only [Function.comp_apply, Pi.sub_apply]
  congr 1
  exact shiftSum_filterPartial (X := coordSequence) (fun j ↦ (impulseResponse R j).re) M k ω

/-- For white noise, every real filter of square integrable frequency response has an output. -/
theorem exists_isFilterOutput_whiteNoise (hN : 0 ≤ N) {R : ℝ → ℂ}
    (hR : MemLp R 2 (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))))
    (hRconj : ∀ ν, R (-ν) = (starRingEnd ℂ) (R ν)) :
    ∃ Z : ℤ → (ℤ → ℝ) → ℝ,
      IsFilterOutput (fun j ↦ (impulseResponse R j).re) coordSequence Z (gaussianSequence N) := by
  obtain ⟨y, -, -, hy⟩ := exists_hasSymbol_whiteNoise hN hR hRconj
  exact ⟨_, hy⟩

end WhiteNoise

end InformationTheory
