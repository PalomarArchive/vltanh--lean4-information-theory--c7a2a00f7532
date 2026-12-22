module

public import InformationTheory.RateDistortion.Coding
public import InformationTheory.RateDistortion.CodingReplacement

/-! # Limits of the coding theorem for a source and a fidelity criterion

The examples for an average distance have independent samples and a continuous nonnegative distance.

**A reference letter is needed.** For the standard Gaussian law and the distance
`d(x, y) = (x - y)² + exp (exp x²) max(0, 1 - x y)`, the system that recovers the sign of `x` when
`|x| > 1`, and a fair random sign otherwise, has a finite average distance and a rate at most
`P(|x| > 1) log 2`, below `log 2`. A code of `n` samples into fewer than `2ⁿ` messages misses one of
the `2ⁿ` choices of the signs: when `x` has these signs, every recovered word has a letter `y` with
`x y ≤ 0`, and the distance is at least `exp (exp r²) / n` when all the samples exceed `r` in
absolute value. This event has a probability of order at least `exp (-n r²)`, so that the average
distance is infinite (`not_integrable_blockDistortion_signDistance`).

**Through a noisy channel, one reference letter is not enough.** For the standard Gaussian law and
the distance `d(x, y) = (x - y)² + y² exp x²`, the letter `0` is at the average distance `1`, and
every other letter at an infinite one. A code of one binary digit per sample has an average distance
below `1`, so the coding theorem holds without noise at the capacity `log 2`. If every output of a
channel with finitely many outputs has a positive probability whatever is sent, each word given by
the decoder is recovered with a probability bounded below for every message: a finite average
distance requires that all of these words be `0`, and the average distance is then `1`, however
small the probabilities of error (`exists_channel_lt_integral`).

**The converse needs the rates near the fidelity to stay near its rate.** For a fair random sign
and the distance `d(x, y) = min ((x - y)²) (exp (-y²))`, the fidelity `0` requires `y = x`, and has
the rate `log 2`; but a single recovered letter `y₀` has the distance at most `exp (-y₀²)`
from every `x` (`rateAtFidelity_fairSign_escapeDistance`, `exists_integral_escapeDistance_le`).

**A positive capacity is needed.** For the standard Gaussian law, let `d(x, y)` be
`max 0 (1 - |x - y|)` divided by its mean over `x`. The system that recovers a remote letter `L`,
except when `x` is near `L`, and then `L + 2`, has the distance `0` and a rate as small as desired:
the rate of the source for the fidelity `0` is `0`. A code into a single message recovers a fixed
word, whose average distance is `1` (`hasRatePerTime_bumpDistance`,
`integral_blockDistortion_bumpDistance`).

**The general coding theorem needs a rate below the capacity.** Of about `2 exp T` equally likely
numbers, with an evaluation that is `0` when the number is recovered and `1` otherwise, the system
that recovers the number itself is concentrated at the rate `1` and the evaluation `0`, while a code
into `exp T` messages is wrong at least half of the time (`exists_concentrated_half_le_integral`).
For a stationary source and an average distance the rate can be equal to the capacity, since a part
of the samples can be recovered as the reference letter.

## Main definitions

* `InformationTheory.signDistance`, `InformationTheory.zeroDistance`,
  `InformationTheory.escapeDistance`, `InformationTheory.bumpDistance`,
  `InformationTheory.fairSign`

## Main statements

* `InformationTheory.exists_hasRatePerTime_not_integrable`: a reference letter is needed.
* `InformationTheory.exists_channel_lt_integral`: through a noisy channel, one is not enough.
* `InformationTheory.hasRatePerTime_fairSign_escapeDistance`,
  `InformationTheory.exists_integral_escapeDistance_le`: the rates near the fidelity.
* `InformationTheory.hasRatePerTime_bumpDistance`,
  `InformationTheory.integral_blockDistortion_bumpDistance`: a positive capacity is needed.
* `InformationTheory.exists_concentrated_half_le_integral`: the rate equal to the capacity.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal

namespace InformationTheory

/-- The law of a fair random sign: `-1` and `1` with probability `1/2` each. -/
noncomputable def fairSign : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1) + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1

instance : IsProbabilityMeasure fairSign := by
  refine ⟨?_⟩
  simp [fairSign, ENNReal.inv_two_add_inv_two]

theorem integral_fairSign (φ : ℝ → ℝ) : ∫ x, φ x ∂fairSign = (φ (-1) + φ 1) / 2 := by
  rw [fairSign, integral_add_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  · simp; ring
  · exact (integrable_dirac (by simp)).smul_measure (by simp)
  · exact (integrable_dirac (by simp)).smul_measure (by simp)

theorem lintegral_fairSign (φ : ℝ → ℝ≥0∞) :
    ∫⁻ x, φ x ∂fairSign = 2⁻¹ * φ (-1) + 2⁻¹ * φ 1 := by
  rw [fairSign, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac, smul_eq_mul, smul_eq_mul]

theorem ae_fairSign_iff {p : ℝ → Prop} : (∀ᵐ x ∂fairSign, p x) ↔ p (-1) ∧ p 1 := by
  rw [fairSign, ae_add_measure_iff, Measure.ae_ennreal_smul_measure_iff (by simp),
    Measure.ae_ennreal_smul_measure_iff (by simp), ae_dirac_eq, ae_dirac_eq]
  simp

section ReferenceLetter

/-- The distance `(x - y)² + exp (exp x²) max(0, 1 - x y)`: for large `|x|` it is very large unless
`y` has the sign of `x`. -/
noncomputable def signDistance (x y : ℝ) : ℝ :=
  (x - y) ^ 2 + exp (exp (x ^ 2)) * max 0 (1 - x * y)

theorem continuous_signDistance : Continuous (Function.uncurry signDistance) := by
  unfold signDistance Function.uncurry
  fun_prop

theorem signDistance_nonneg (x y : ℝ) : 0 ≤ signDistance x y :=
  add_nonneg (sq_nonneg _) (mul_nonneg (exp_pos _).le (le_max_left _ _))

/-- The sign of `x`, `1` or `-1`. -/
private noncomputable def signOf (x : ℝ) : ℝ := if 0 < x then 1 else -1

private theorem measurable_signOf : Measurable signOf :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

private theorem measurableSet_abs_le_one : MeasurableSet {x : ℝ | |x| ≤ 1} :=
  measurableSet_le continuous_abs.measurable measurable_const

open Classical in
/-- The system that recovers the sign of `x` when `|x| > 1`, and a fair random sign otherwise. -/
private noncomputable def signSystem : Kernel ℝ ℝ :=
  Kernel.piecewise measurableSet_abs_le_one (Kernel.const ℝ fairSign)
    (Kernel.deterministic signOf measurable_signOf)

private instance : IsMarkovKernel signSystem := by unfold signSystem; infer_instance

private theorem signSystem_apply_of_le {x : ℝ} (hx : |x| ≤ 1) : signSystem x = fairSign := by
  rw [signSystem, Kernel.piecewise_apply]
  simp [hx]

private theorem signSystem_apply_of_not_le {x : ℝ} (hx : ¬ |x| ≤ 1) :
    signSystem x = Measure.dirac (signOf x) := by
  rw [signSystem, Kernel.piecewise_apply]
  simp [hx, Kernel.deterministic_apply]

/-- The rate of the system is at most `P(|x| > 1) log 2`. -/
private theorem mutualInfoMeasure_signSystem_le (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    mutualInfoMeasure (μ ⊗ₘ signSystem) ≤
      ENNReal.ofReal (μ.real {x | ¬ |x| ≤ 1} * log 2) := by
  classical
  set P := μ ⊗ₘ signSystem with hP
  have hfst : P.fst = μ := Measure.fst_compProd _ _
  let h : ℝ × ℝ → ℝ := fun z ↦ if |z.1| ≤ 1 then 1 else if z.2 = signOf z.1 then 2 else 0
  let g : ℝ × ℝ → ℝ := fun z ↦ {x | ¬ |x| ≤ 1}.indicator (fun _ ↦ log 2) z.1
  have hsm : MeasurableSet {z : ℝ × ℝ | |z.1| ≤ 1} := measurable_fst measurableSet_abs_le_one
  have hhm : Measurable h := Measurable.ite hsm measurable_const (Measurable.ite
    (measurableSet_eq_fun measurable_snd (measurable_signOf.comp measurable_fst))
    measurable_const measurable_const)
  have hgm : Measurable fun x : ℝ ↦ {x | ¬ |x| ≤ 1}.indicator (fun _ ↦ log 2) x :=
    measurable_const.indicator measurableSet_abs_le_one.compl
  have hl2 : 0 ≤ log 2 := log_nonneg one_le_two
  have hdens : P = (μ.prod fairSign).withDensity fun z ↦ ENNReal.ofReal (h z) := by
    refine Measure.ext_of_lintegral _ fun F hF ↦ ?_
    rw [lintegral_withDensity_eq_lintegral_mul _ hhm.ennreal_ofReal hF,
      Measure.lintegral_compProd hF,
      lintegral_prod _ (hhm.ennreal_ofReal.mul hF).aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : |x| ≤ 1
    · rw [signSystem_apply_of_le hx]
      simp [h, hx]
    · rw [signSystem_apply_of_not_le hx, lintegral_dirac, lintegral_fairSign]
      have h1 : (-1 : ℝ) ≠ 1 := by norm_num
      have h2 : (2⁻¹ : ℝ≥0∞) * 2 = 1 := ENNReal.inv_mul_cancel (by simp) (by simp)
      by_cases hx0 : 0 < x
      · simp [h, hx, signOf, hx0, h1, ← mul_assoc, h2]
      · simp [h, hx, signOf, hx0, h1.symm, ← mul_assoc, h2]
  have hgi : Integrable g P := by
    refine Integrable.of_bound (hgm.comp measurable_fst).aestronglyMeasurable (log 2)
      (ae_of_all _ fun z ↦ ?_)
    simp only [g, Set.indicator_apply]
    split_ifs
    · rw [Real.norm_of_nonneg hl2]
    · simpa using hl2
  have h1 := klDiv_withDensity_ofReal_le (P := P) (R := μ.prod fairSign) hhm (fun z ↦ by
      simp only [h]; split_ifs <;> norm_num) (c := 2) (fun z ↦ by
      simp only [h]; split_ifs <;> norm_num) hdens hgi fun z ↦ by
      simp only [h, g, Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs <;> simp_all
  have h2 : ∫ z, g z ∂P = μ.real {x | ¬ |x| ≤ 1} * log 2 := by
    have h3 : ∫ z, g z ∂P = ∫ x, {x | ¬ |x| ≤ 1}.indicator (fun _ ↦ log 2) x ∂P.fst := by
      rw [Measure.fst, integral_map measurable_fst.aemeasurable hgm.aestronglyMeasurable]
    have h4 := integral_indicator_const (μ := μ) (log 2) measurableSet_abs_le_one.compl
    rw [h3, hfst]
    exact h4
  rw [h2] at h1
  refine le_trans ?_ h1
  have h4 := mutualInfoMeasure_le_klDiv_prod P fairSign
  rwa [hfst] at h4

/-- The average distance of the system is finite. -/
private theorem integrable_signSystem :
    Integrable (fun z ↦ signDistance z.1 z.2) (gaussianReal 0 1 ⊗ₘ signSystem) := by
  have hm : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal 0 1) := memLp_id_gaussianReal' 2 (by simp)
  have h2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := hm.integrable_sq
  have hmp : MeasurePreserving Prod.fst (gaussianReal 0 1 ⊗ₘ signSystem) (gaussianReal 0 1) :=
    ⟨measurable_fst, Measure.fst_compProd _ _⟩
  have hb : Integrable (fun z : ℝ × ℝ ↦ 2 * z.1 ^ 2 + (2 + exp (exp 1) * 2))
      (gaussianReal 0 1 ⊗ₘ signSystem) :=
    ((hmp.integrable_comp_of_integrable h2).const_mul 2).add (integrable_const _)
  refine hb.mono' continuous_signDistance.measurable.aestronglyMeasurable ?_
  have hset : MeasurableSet {z : ℝ × ℝ | ‖signDistance z.1 z.2‖ ≤
      2 * z.1 ^ 2 + (2 + exp (exp 1) * 2)} :=
    measurableSet_le continuous_signDistance.measurable.norm
      (((measurable_fst.pow_const 2).const_mul 2).add_const _)
  rw [Measure.ae_compProd_iff hset]
  refine ae_of_all _ fun x ↦ ?_
  have key : ∀ y : ℝ, y ^ 2 = 1 → (|x| ≤ 1 ∨ 1 ≤ x * y) → ‖signDistance x y‖ ≤
      2 * x ^ 2 + (2 + exp (exp 1) * 2) := fun y hy h ↦ by
    rw [Real.norm_of_nonneg (signDistance_nonneg _ _), signDistance]
    have h1 : (x - y) ^ 2 ≤ 2 * x ^ 2 + 2 := by nlinarith [sq_nonneg (x + y)]
    have h3 : exp (exp (x ^ 2)) * max 0 (1 - x * y) ≤ exp (exp 1) * 2 := by
      rcases h with h | h
      · have h4 : x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one x).2 h
        refine mul_le_mul (exp_le_exp.2 (exp_le_exp.2 h4)) ?_ (le_max_left _ _) (exp_pos _).le
        exact max_le (by norm_num) (by nlinarith [sq_nonneg (x + y)])
      · rw [max_eq_left (by linarith), mul_zero]
        positivity
    linarith
  by_cases hx : |x| ≤ 1
  · rw [signSystem_apply_of_le hx, ae_fairSign_iff]
    exact ⟨key _ (by norm_num) (Or.inl hx), key _ (by norm_num) (Or.inl hx)⟩
  · rw [signSystem_apply_of_not_le hx, ae_dirac_eq]
    have hx' : 1 < |x| := not_le.1 hx
    refine key (signOf x) (by unfold signOf; split_ifs <;> norm_num) (Or.inr ?_)
    unfold signOf
    split_ifs with h0
    · rw [abs_of_pos h0] at hx'; linarith
    · rw [abs_of_nonpos (not_lt.1 h0)] at hx'; linarith

/-- The probability that a standard Gaussian sample exceeds `r`, with a given sign. -/
private theorem le_gaussianReal_sign {r : ℝ} (hr : 0 ≤ r) (s : Bool) :
    (√(2 * π))⁻¹ * exp (-(r ^ 2 + 1)) ≤
      (gaussianReal 0 1).real {x | r ≤ if s then x else -x} := by
  -- an interval of length one
  let I : Set ℝ := if s then Set.Icc r (r + 1) else Set.Icc (-(r + 1)) (-r)
  have hIm : MeasurableSet I := by simp only [I]; split_ifs <;> exact measurableSet_Icc
  have hIv : volume I = 1 := by
    simp only [I]
    split_ifs
    · rw [Real.volume_Icc]; simp
    · rw [Real.volume_Icc]; simp
  have hsub : I ⊆ {x | r ≤ if s then x else -x} := by
    cases s
    · intro x hx
      simp only [I, Bool.false_eq_true, ite_false, Set.mem_Icc, Set.mem_ofPred_eq] at hx ⊢
      linarith
    · intro x hx
      simp only [I, ite_true, Set.mem_Icc, Set.mem_ofPred_eq] at hx ⊢
      exact hx.1
  have hpdf : ∀ x ∈ I, (√(2 * π))⁻¹ * exp (-(r ^ 2 + 1)) ≤ gaussianPDFReal 0 1 x := by
    intro x hx
    have hx2 : x ^ 2 ≤ (r + 1) ^ 2 := by
      refine sq_le_sq' ?_ ?_ <;> cases s <;>
        simp only [I, Bool.false_eq_true, ite_false, ite_true, Set.mem_Icc] at hx <;> linarith
    rw [gaussianPDFReal]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    gcongr
    nlinarith [sq_nonneg (r - 1)]
  have h0 : 0 ≤ (√(2 * π))⁻¹ * exp (-(r ^ 2 + 1)) := by positivity
  refine (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 ?_
  refine le_trans ?_ (measure_mono hsub)
  rw [gaussianReal_apply 0 one_ne_zero]
  calc ENNReal.ofReal ((√(2 * π))⁻¹ * exp (-(r ^ 2 + 1)))
      = ∫⁻ _ in I, ENNReal.ofReal ((√(2 * π))⁻¹ * exp (-(r ^ 2 + 1))) := by
        rw [setLIntegral_const, hIv, mul_one]
    _ ≤ ∫⁻ x in I, gaussianPDF 0 1 x :=
        setLIntegral_mono (measurable_gaussianPDF 0 1) fun x hx ↦
          ENNReal.ofReal_le_ofReal (hpdf x hx)

/-- A code of `n ≥ 1` independent standard Gaussian samples into fewer than `2ⁿ` messages has an
infinite average distance for `signDistance`: one of the `2ⁿ` choices of the signs is that of no
recovered word. -/
theorem not_integrable_blockDistortion_signDistance {n M : ℕ} (hn : 0 < n) (hM : M < 2 ^ n)
    (f : (Fin n → ℝ) → Fin M) (g : Fin M → Fin n → ℝ) :
    ¬ Integrable (fun x ↦ blockDistortion signDistance x (g (f x)))
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
  intro hint
  set μ := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1 with hμ
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  -- the choice of the signs that is missed
  obtain ⟨s, hs⟩ : ∃ s : Fin n → Bool, ∀ m, ∃ i, decide (0 < g m i) ≠ s i := by
    have h1 : ¬ Function.Surjective fun (m : Fin M) (i : Fin n) ↦ decide (0 < g m i) := fun h ↦ by
      have h2 := Fintype.card_le_of_surjective _ h
      simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool] at h2
      omega
    simp only [Function.Surjective, not_forall, not_exists] at h1
    obtain ⟨s, hs⟩ := h1
    exact ⟨s, fun m ↦ Function.ne_iff.1 (hs m)⟩
  set E := ∫ x, blockDistortion signDistance x (g (f x)) ∂μ with hE
  let a := (√(2 * π))⁻¹
  have ha : 0 < a := by positivity
  have hbd₀ : ∀ x, 0 ≤ blockDistortion signDistance x (g (f x)) := fun x ↦
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ signDistance_nonneg _ _) hn'.le
  -- the part of the messages with these signs and samples larger than `√u`
  have hkey : ∀ u : ℝ, 2 * n ≤ u → (a * exp (-1)) ^ n * u ≤ n * E := by
    intro u hu
    have hu0 : 0 ≤ u := le_trans (by positivity) hu
    set r := √u with hr
    have hr0 : 0 ≤ r := sqrt_nonneg _
    have hr2 : r ^ 2 = u := sq_sqrt hu0
    let S : Set (Fin n → ℝ) := Set.univ.pi fun i ↦ {x | r ≤ if s i then x else -x}
    have hSμ : (a * exp (-(u + 1))) ^ n ≤ μ.real S := by
      rw [measureReal_def, hμ, Measure.pi_pi, ENNReal.toReal_prod]
      calc (a * exp (-(u + 1))) ^ n = ∏ _i : Fin n, a * exp (-(u + 1)) := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ by
            have := le_gaussianReal_sign hr0 (s i)
            rwa [hr2] at this
    have hSd : ∀ x ∈ S, exp (exp u) / n ≤ blockDistortion signDistance x (g (f x)) := by
      intro x hx
      obtain ⟨i, hi⟩ := hs (f x)
      have hxi : r ≤ if s i then x i else -x i := hx i (Set.mem_univ _)
      have h1 : x i * g (f x) i ≤ 0 := by
        cases hsi : s i
        · rw [hsi] at hxi hi
          have h2 : 0 < g (f x) i := by simpa using hi
          simp only [Bool.false_eq_true, ite_false] at hxi
          nlinarith
        · rw [hsi] at hxi hi
          have h2 : g (f x) i ≤ 0 := by simpa using hi
          simp only [ite_true] at hxi
          nlinarith
      have h2 : u ≤ x i ^ 2 := by
        rw [← hr2]
        cases hsi : s i <;> rw [hsi] at hxi <;>
          simp only [Bool.false_eq_true, ite_false, ite_true] at hxi <;> nlinarith
      have h3 : exp (exp u) ≤ signDistance (x i) (g (f x) i) := by
        have h4 : 1 ≤ max 0 (1 - x i * g (f x) i) := le_max_of_le_right (by linarith)
        have h5 : exp (exp u) ≤ exp (exp (x i ^ 2)) := exp_le_exp.2 (exp_le_exp.2 h2)
        rw [signDistance]
        nlinarith [sq_nonneg (x i - g (f x) i), exp_pos (exp (x i ^ 2))]
      refine div_le_div_of_nonneg_right (h3.trans ?_) hn'.le
      exact Finset.single_le_sum (f := fun i ↦ signDistance (x i) (g (f x) i))
        (fun _ _ ↦ signDistance_nonneg _ _) (Finset.mem_univ i)
    have h1 : exp (exp u) / n * μ.real S ≤ E := by
      refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hbd₀) hint
        (exp (exp u) / n))
      exact mul_le_mul_of_nonneg_left (measureReal_mono hSd) (by positivity)
    have h2 : exp (exp u) * (a * exp (-(u + 1))) ^ n ≤ n * E := by
      have h3 : exp (exp u) / n * (a * exp (-(u + 1))) ^ n ≤ E :=
        (mul_le_mul_of_nonneg_left hSμ (by positivity)).trans h1
      rw [div_mul_eq_mul_div, div_le_iff₀ hn'] at h3
      linarith
    refine le_trans ?_ h2
    have h3 : exp (exp u) * (a * exp (-(u + 1))) ^ n =
        (a * exp (-1)) ^ n * exp (exp u - n * u) := by
      have h4 : exp (-(u + 1)) = exp (-1) * exp (-u) := by rw [← exp_add]; congr 1; ring
      have h5 : exp (exp u - n * u) = exp (exp u) * exp (-u) ^ n := by
        rw [← exp_natCast_mul, ← exp_add]; congr 1; ring
      rw [h4, h5, ← mul_assoc, mul_pow (a * exp (-1))]
      ring
    rw [h3]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h4 := quadratic_le_exp_of_nonneg hu0
    have h5 := add_one_le_exp (exp u - n * u)
    nlinarith
  -- the average distance exceeds every bound
  have hc : 0 < (a * exp (-1)) ^ n := by positivity
  have hE0 : 0 ≤ E := integral_nonneg hbd₀
  have h1 := hkey (2 * n + (n * E + 1) / (a * exp (-1)) ^ n) (by
    have : 0 ≤ (n * E + 1) / (a * exp (-1)) ^ n := by positivity
    linarith)
  rw [mul_add, mul_div_cancel₀ _ hc.ne'] at h1
  have h2 : 0 ≤ (a * exp (-1)) ^ n * (2 * n) := by positivity
  linarith

/-- **A reference letter is needed.** For independent standard Gaussian samples, one per unit of
time, and the continuous nonnegative distance `signDistance`, there is a finite fidelity `v` of rate
`R < log 2`; and for every `C < log 2` and all large `T`, every code of the samples of the time `T`
into at most `exp (CT)` messages has an infinite average distance. -/
theorem exists_hasRatePerTime_not_integrable :
    ∃ v R : ℝ, R < log 2 ∧
      HasRatePerTime (fun n ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
        (fun _ ↦ blockDistortion signDistance) (1 / 2) v R ∧
      ∀ C < log 2, ∀ᶠ T : ℝ in atTop, ∀ (M : ℕ) (f : (Fin ⌊2 * (1 / 2) * T⌋₊ → ℝ) → Fin M)
        (g : Fin M → Fin ⌊2 * (1 / 2) * T⌋₊ → ℝ), (M : ℝ) ≤ exp (C * T) →
        ¬ Integrable (fun x ↦ blockDistortion signDistance x (g (f x)))
          (Measure.pi fun _ : Fin ⌊2 * (1 / 2) * T⌋₊ ↦ gaussianReal 0 1) := by
  have hl2 : 0 < log 2 := log_pos one_lt_two
  set v := ∫ z, signDistance z.1 z.2 ∂(gaussianReal 0 1 ⊗ₘ signSystem) with hv
  set ρ := rateAtFidelity (gaussianReal 0 1) signDistance v with hρ
  -- the rate is below `log 2`
  have h1 : ρ ≤ ENNReal.ofReal ((gaussianReal 0 1).real {x | ¬ |x| ≤ 1} * log 2) :=
    iInf_le_of_le _ (iInf_le_of_le inferInstance (iInf_le_of_le integrable_signSystem
      (iInf_le_of_le rfl (mutualInfoMeasure_signSystem_le _))))
  have h2 : (gaussianReal 0 1).real {x | ¬ |x| ≤ 1} < 1 := by
    have h3 : 0 < (gaussianReal 0 1).real {x : ℝ | |x| ≤ 1} := by
      refine ENNReal.toReal_pos (fun h0 ↦ ?_) (measure_ne_top _ _)
      have h4 := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
      have h5 : Set.Icc (-1 : ℝ) 1 = {x : ℝ | |x| ≤ 1} := by ext x; simp [abs_le]
      rw [← h5, Real.volume_Icc] at h4
      norm_num at h4
    have h4 := probReal_compl_eq_one_sub (μ := gaussianReal 0 1) measurableSet_abs_le_one
    change (gaussianReal 0 1).real {x | |x| ≤ 1}ᶜ < 1
    linarith
  have hne : ρ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
  refine ⟨v, ρ.toReal, ?_, ?_, ?_⟩
  · refine (ENNReal.toReal_le_of_le_ofReal (by positivity) h1).trans_lt ?_
    nlinarith
  · have h := hasRatePerTime_pi (W := 1 / 2) (gaussianReal 0 1)
      continuous_signDistance.measurable signDistance_nonneg (by norm_num)
      ENNReal.toReal_nonneg (ENNReal.ofReal_toReal hne).symm
    simpa using h
  · intro C hC
    filter_upwards [eventually_ge_atTop 1, eventually_gt_atTop (log 2 / (log 2 - C))]
      with T hT hTC M f g hM
    have hT' : 2 * (1 / 2) * T = T := by ring
    have hn : 0 < ⌊2 * (1 / 2) * T⌋₊ := Nat.floor_pos.2 (hT'.symm ▸ hT)
    refine not_integrable_blockDistortion_signDistance hn ?_ f g
    have h3 : T < ⌊2 * (1 / 2) * T⌋₊ + 1 := by
      conv_lhs => rw [← hT']
      exact Nat.lt_floor_add_one _
    have h4 : C * T < ⌊2 * (1 / 2) * T⌋₊ * log 2 := by
      rw [div_lt_iff₀ (by linarith)] at hTC
      nlinarith
    have h5 : (M : ℝ) < 2 ^ ⌊2 * (1 / 2) * T⌋₊ := by
      refine hM.trans_lt ?_
      calc exp (C * T) < exp (⌊2 * (1 / 2) * T⌋₊ * log 2) := exp_lt_exp.2 h4
        _ = 2 ^ ⌊2 * (1 / 2) * T⌋₊ := by rw [exp_natCast_mul, exp_log two_pos]
    exact_mod_cast h5

end ReferenceLetter

section NoisyChannel

/-- The distance `(x - y)² + y² exp x²`: the letter `0` is at a finite average distance from a
standard Gaussian sample, and it is the only one. -/
noncomputable def zeroDistance (x y : ℝ) : ℝ :=
  (x - y) ^ 2 + y ^ 2 * exp (x ^ 2)

theorem continuous_zeroDistance : Continuous (Function.uncurry zeroDistance) := by
  unfold zeroDistance Function.uncurry
  fun_prop

theorem zeroDistance_nonneg (x y : ℝ) : 0 ≤ zeroDistance x y := by
  unfold zeroDistance; positivity

theorem zeroDistance_zero_right (x : ℝ) : zeroDistance x 0 = x ^ 2 := by simp [zeroDistance]

private theorem integrable_sq_stdGaussian :
    Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal' 2 (by simp) : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal 0 1)).integrable_sq

private theorem integral_sq_stdGaussian : ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (by fun_prop)] at this
  simpa using this

private theorem not_integrable_exp_sq :
    ¬ Integrable (fun x : ℝ ↦ exp (x ^ 2)) (gaussianReal 0 1) := by
  intro h
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def,
    integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h
  have hc : 0 < (√(2 * π * (1 : NNReal)))⁻¹ := by positivity
  have h1 : Integrable fun _ : ℝ ↦ (√(2 * π * (1 : NNReal)))⁻¹ := by
    refine h.mono' aestronglyMeasurable_const (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg hc.le, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),
      smul_eq_mul, gaussianPDFReal, mul_assoc (√_)⁻¹, ← exp_add]
    refine le_mul_of_one_le_right hc.le (one_le_exp ?_)
    simp only [sub_zero, NNReal.coe_one, mul_one]
    nlinarith [sq_nonneg x]
  rw [integrable_const_iff] at h1
  rcases h1 with h1 | h1
  · exact hc.ne' h1
  · have := h1.measure_univ_lt_top
    simp at this

/-- Through a channel with finitely many outputs, each of positive probability whatever is sent, a
decoder of finite average distance recovers the letter `0` only. -/
private theorem decoder_eq_zero {n : ℕ} {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    [Fintype V] [MeasurableSingletonClass V] (K : Kernel U V) [IsMarkovKernel K] {c : ℝ}
    (hc : 0 < c) (hK : ∀ x y, c ≤ (K x).real {y}) {f : (Fin n → ℝ) → U} (hf : Measurable f)
    (g : V → Fin n → ℝ)
    (hint : Integrable (fun z ↦ blockDistortion zeroDistance z.1 (g z.2))
      ((Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) ⊗ₘ K.comap f hf)) (y : V) (i : Fin n) :
    g y i = 0 := by
  by_contra hy
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (i.pos)
  have hmp : MeasurePreserving (fun x : Fin n → ℝ ↦ x i)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i
  have hem : Measurable fun x : ℝ ↦ exp (x ^ 2) := by fun_prop
  refine not_integrable_exp_sq ((hmp.integrable_comp hem.aestronglyMeasurable).1 ?_)
  have h1 := ((Measure.integrable_compProd_iff hint.1).1 hint).2
  refine (h1.const_mul (c * (g y i ^ 2 / n))⁻¹).mono'
    (hem.comp (measurable_pi_apply i)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hbd : ∀ y', 0 ≤ blockDistortion zeroDistance x (g y') := fun y' ↦
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ zeroDistance_nonneg _ _) hn.le
  rw [Function.comp_apply, Real.norm_of_nonneg (exp_pos _).le, integral_fintype .of_finite]
  have h2 : g y i ^ 2 / n * exp (x i ^ 2) ≤ blockDistortion zeroDistance x (g y) := by
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right (le_trans ?_ (Finset.single_le_sum
      (f := fun i ↦ zeroDistance (x i) (g y i)) (fun _ _ ↦ zeroDistance_nonneg _ _)
        (Finset.mem_univ i))) hn.le
    simp only [zeroDistance]
    nlinarith [sq_nonneg (x i - g y i)]
  have h3 : c * (g y i ^ 2 / n * exp (x i ^ 2)) ≤
      ∑ y', ((K.comap f hf) x).real {y'} • ‖blockDistortion zeroDistance x (g y')‖ := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun y' ↦
      ((K.comap f hf) x).real {y'} • ‖blockDistortion zeroDistance x (g y')‖)
        (fun y' _ ↦ by positivity) (Finset.mem_univ y))
    simp only [Kernel.comap_apply, smul_eq_mul]
    rw [Real.norm_of_nonneg (hbd y)]
    exact mul_le_mul (hK _ _) h2 (by positivity) measureReal_nonneg
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

/-- The code that recovers the samples of `[1, 2]` as a small positive letter, and the others as
`0`, has an average distance below `1`. -/
private theorem exists_rateAtFidelity_zeroDistance_le :
    ∃ v < 1, rateAtFidelity (gaussianReal 0 1) zeroDistance v ≤ ENNReal.ofReal (log 2) := by
  classical
  set t := (1 + exp 4)⁻¹ with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t * (1 + exp 4) = 1 := inv_mul_cancel₀ (by positivity)
  let f : ℝ → Fin 2 := fun x ↦ if x ∈ Set.Icc (1 : ℝ) 2 then 1 else 0
  let g : Fin 2 → ℝ := fun m ↦ if m = 1 then t else 0
  have hf : Measurable f := Measurable.ite measurableSet_Icc measurable_const measurable_const
  have hle : ∀ x, zeroDistance x (g (f x)) ≤
      x ^ 2 - (Set.Icc (1 : ℝ) 2).indicator (fun _ ↦ t) x := by
    intro x
    by_cases hx : x ∈ Set.Icc (1 : ℝ) 2
    · have h0 : f x = 1 := by simp only [f, hx, ite_true]
      have h1 : g (f x) = t := by rw [h0]; simp [g]
      rw [h1, Set.indicator_of_mem hx, zeroDistance]
      have h2 : exp (x ^ 2) ≤ exp 4 := exp_le_exp.2 (by nlinarith [hx.1, hx.2])
      have h3 : t ^ 2 * exp (x ^ 2) ≤ t ^ 2 * exp 4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      have h4 : t ^ 2 * (1 + exp 4) = t := by rw [sq, mul_assoc, ht1, mul_one]
      nlinarith [hx.1]
    · have h0 : f x = 0 := by simp only [f, hx, ite_false]
      have h1 : g (f x) = 0 := by rw [h0]; simp [g]
      rw [h1, Set.indicator_of_notMem hx, zeroDistance_zero_right, sub_zero]
  have hii : Integrable ((Set.Icc (1 : ℝ) 2).indicator fun _ ↦ t) (gaussianReal 0 1) :=
    (integrable_const _).indicator measurableSet_Icc
  have hb := integrable_sq_stdGaussian.sub hii
  have hi : Integrable (fun x ↦ zeroDistance x (g (f x))) (gaussianReal 0 1) := by
    refine hb.mono' (continuous_zeroDistance.measurable.comp
      (measurable_id.prodMk ((measurable_of_finite g).comp hf))).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (zeroDistance_nonneg _ _)]
    exact hle x
  refine ⟨∫ x, zeroDistance x (g (f x)) ∂(gaussianReal 0 1), ?_, by
    exact_mod_cast
      rateAtFidelity_integral_sourceCode_le _ continuous_zeroDistance.measurable hf g hi⟩
  refine (integral_mono hi hb hle).trans_lt ?_
  have h1 := integral_sub integrable_sq_stdGaussian hii
  rw [integral_sq_stdGaussian, integral_indicator_const _ measurableSet_Icc, smul_eq_mul] at h1
  refine h1.trans_lt ?_
  have h2 : 0 < (gaussianReal 0 1).real (Set.Icc (1 : ℝ) 2) := by
    refine ENNReal.toReal_pos (fun h0 ↦ ?_) (measure_ne_top _ _)
    have h4 := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
    rw [Real.volume_Icc] at h4
    norm_num at h4
  have := mul_pos h2 ht0
  linarith

/-- The channel on `m` letters that transmits the letter correctly with probability `1 - η`, and
otherwise gives a letter chosen at random. -/
private noncomputable def symmetricChannel (m : ℕ) (η : ℝ) : Kernel (Fin m) (Fin m) :=
  mixKernel (1 - η) η (Kernel.deterministic id measurable_id) (Kernel.const _ (uniformMessage m))

/-- **Through a noisy channel, one reference letter is not enough.** For independent standard
Gaussian samples, one per unit of time, and the continuous nonnegative distance `zeroDistance`, for
which the letter `0` is at a finite average distance, there are a fidelity `v < 1` of rate at most
`log 2`, and channels `K T` with finitely many inputs and outputs for which codes with arbitrarily
small probabilities of error exist at every rate below `log 2`, such that for all large `T` every
encoder and decoder of finite average distance has an average distance at least `1`: every output of
`K T` has a positive probability whatever is sent, so that each word given by the decoder must be at
a finite average distance from the source, and is `0`. -/
theorem exists_channel_lt_integral :
    ∃ v < 1, ∃ R ≤ log 2, HasRatePerTime (fun n ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
        (fun _ ↦ blockDistortion zeroDistance) (1 / 2) v R ∧
      ∃ (m : ℝ → ℕ) (K : (T : ℝ) → Kernel (Fin (m T)) (Fin (m T))), (∀ T, IsMarkovKernel (K T)) ∧
        (∀ R' < log 2, ∀ ε > 0, ∀ᶠ T : ℝ in atTop,
          ∃ (M : ℕ) (c : Fin M → Fin (m T)) (g : Fin (m T) → Fin M),
            exp (R' * T) ≤ M ∧ Measurable g ∧ ∀ i, (K T (c i)).real {y | g y ≠ i} ≤ ε) ∧
        ∀ᶠ T : ℝ in atTop, ∀ (f : (Fin ⌊2 * (1 / 2) * T⌋₊ → ℝ) → Fin (m T)) (hf : Measurable f)
          (g : Fin (m T) → Fin ⌊2 * (1 / 2) * T⌋₊ → ℝ),
          Integrable (fun z ↦ blockDistortion zeroDistance z.1 (g z.2))
            ((Measure.pi fun _ ↦ gaussianReal 0 1) ⊗ₘ (K T).comap f hf) →
          1 ≤ ∫ z, blockDistortion zeroDistance z.1 (g z.2)
            ∂((Measure.pi fun _ ↦ gaussianReal 0 1) ⊗ₘ (K T).comap f hf) := by
  have hl2 : 0 < log 2 := log_pos one_lt_two
  obtain ⟨v, hv, hρ⟩ := exists_rateAtFidelity_zeroDistance_le
  set ρ := rateAtFidelity (gaussianReal 0 1) zeroDistance v with hρdef
  have hne : ρ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hρ
  refine ⟨v, hv, ρ.toReal, ENNReal.toReal_le_of_le_ofReal hl2.le hρ, ?_, ?_⟩
  · have h := hasRatePerTime_pi (W := 1 / 2) (gaussianReal 0 1)
      continuous_zeroDistance.measurable zeroDistance_nonneg (by norm_num)
      ENNReal.toReal_nonneg (ENNReal.ofReal_toReal hne).symm
    simpa using h
  let m : ℝ → ℕ := fun T ↦ ⌊exp (log 2 * T)⌋₊ + 1
  let η : ℝ → ℝ := fun T ↦ (1 + |T|)⁻¹
  have hη0 : ∀ T, 0 < η T := fun T ↦ by positivity
  have hη1 : ∀ T, η T ≤ 1 := fun T ↦ inv_le_one_of_one_le₀ (by linarith [abs_nonneg T])
  have hu : ∀ T, IsProbabilityMeasure (uniformMessage (m T)) := fun T ↦
    isProbabilityMeasure_uniformMessage (Nat.succ_pos _)
  have hK : ∀ T, IsMarkovKernel (symmetricChannel (m T) (η T)) := fun T ↦
    isMarkovKernel_mixKernel (by linarith [hη1 T]) (hη0 T).le (by ring)
  have happ : ∀ T x, symmetricChannel (m T) (η T) x =
      ENNReal.ofReal (1 - η T) • Measure.dirac x + ENNReal.ofReal (η T) • uniformMessage (m T) :=
    fun T x ↦ rfl
  refine ⟨m, fun T ↦ symmetricChannel (m T) (η T), hK, ?_, ?_⟩
  · -- every letter is a codeword
    intro R' hR' ε hε
    have h1 : Tendsto η atTop (𝓝 0) :=
      (tendsto_atTop_add_const_left _ _ tendsto_abs_atTop_atTop).inv_tendsto_atTop
    filter_upwards [h1.eventually (ge_mem_nhds hε), eventually_ge_atTop 0] with T hT hT0
    refine ⟨m T, id, id, ?_, measurable_id, fun i ↦ ?_⟩
    · have h2 : exp (R' * T) ≤ exp (log 2 * T) :=
        exp_le_exp.2 (mul_le_mul_of_nonneg_right hR'.le hT0)
      have h3 := Nat.lt_floor_add_one (exp (log 2 * T))
      simp only [m, Nat.cast_add, Nat.cast_one]
      linarith
    · refine ENNReal.toReal_le_of_le_ofReal hε.le ?_
      rw [happ]
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, id]
      rw [Measure.dirac_apply]
      simp only [ne_eq, Set.indicator_apply, Set.mem_ofPred_eq, not_true, ite_false, mul_zero,
        zero_add]
      calc ENNReal.ofReal (η T) * _ ≤ ENNReal.ofReal (η T) * 1 := by gcongr; exact prob_le_one
        _ ≤ ENNReal.ofReal ε := by rw [mul_one]; exact ENNReal.ofReal_le_ofReal hT
  · filter_upwards [eventually_ge_atTop 1] with T hT
    set n := ⌊2 * (1 / 2) * T⌋₊ with hn
    intro f hf g hint
    have hn0 : 0 < n := Nat.floor_pos.2 (by linarith)
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
    have hmT : (0 : ℝ) < m T := Nat.cast_pos.2 (Nat.succ_pos _)
    -- every output has a positive probability
    have hpos : ∀ x y, η T / m T ≤ (symmetricChannel (m T) (η T) x).real {y} := by
      intro x y
      refine (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 ?_
      rw [happ]
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine le_trans (le_of_eq ?_) le_add_self
      rw [uniformMessage, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one,
        ENNReal.ofReal_div_of_pos hmT, ENNReal.ofReal_natCast, div_eq_mul_inv]
    have hg : ∀ y, g y = fun _ ↦ 0 := fun y ↦ funext fun i ↦
      decoder_eq_zero _ (div_pos (hη0 T) hmT) hpos hf g hint y i
    set P := (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) ⊗ₘ
      (symmetricChannel (m T) (η T)).comap f hf with hP
    have hfst : MeasurePreserving Prod.fst P (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) :=
      ⟨measurable_fst, Measure.fst_compProd _ _⟩
    have hmp : ∀ i : Fin n, MeasurePreserving (fun x : Fin n → ℝ ↦ x i)
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) (gaussianReal 0 1) := fun i ↦
      measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i
    have h2 : ∀ z : (Fin n → ℝ) × Fin (m T), blockDistortion zeroDistance z.1 (g z.2) =
        (∑ i, z.1 i ^ 2) / n := fun z ↦ by
      simp only [blockDistortion, hg, zeroDistance_zero_right]
    have h3 : ∀ i : Fin n, Integrable (fun z : (Fin n → ℝ) × Fin (m T) ↦ z.1 i ^ 2) P ∧
        ∫ z, z.1 i ^ 2 ∂P = 1 := fun i ↦ by
      have h4 := (hmp i).comp hfst
      exact ⟨h4.integrable_comp_of_integrable integrable_sq_stdGaussian,
        (integral_comp_of_preserving h4 integrable_sq_stdGaussian.1).trans
          integral_sq_stdGaussian⟩
    simp only [h2]
    rw [integral_div, integral_finsetSum _ fun i _ ↦ (h3 i).1,
      Finset.sum_congr rfl fun i _ ↦ (h3 i).2]
    simp [hn'.ne']

end NoisyChannel

section Escape

/-- The distance `min ((x - y)²) (exp (-y²))`, small when `y` is near `x` and also when `y` is far
from the origin. -/
noncomputable def escapeDistance (x y : ℝ) : ℝ :=
  min ((x - y) ^ 2) (exp (-y ^ 2))

theorem continuous_escapeDistance : Continuous (Function.uncurry escapeDistance) := by
  unfold escapeDistance Function.uncurry
  fun_prop

theorem escapeDistance_nonneg (x y : ℝ) : 0 ≤ escapeDistance x y :=
  le_min (sq_nonneg _) (exp_pos _).le

theorem escapeDistance_eq_zero_iff {x y : ℝ} : escapeDistance x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [escapeDistance, h, (exp_pos _).le]⟩
  rcases min_choice ((x - y) ^ 2) (exp (-y ^ 2)) with h1 | h1
  · rw [escapeDistance, h1] at h
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)
  · rw [escapeDistance, h1] at h
    exact absurd h (exp_pos _).ne'

/-- The rate of a fair random sign for the fidelity `0` of `escapeDistance` is `log 2`: the
recovered message is equal to the message. -/
theorem rateAtFidelity_fairSign_escapeDistance :
    rateAtFidelity fairSign escapeDistance 0 = ENNReal.ofReal (log 2) := by
  apply le_antisymm
  · -- the code that transmits the sign
    let f : ℝ → Fin 2 := fun x ↦ if 0 < x then 1 else 0
    let g : Fin 2 → ℝ := fun m ↦ if m = 1 then 1 else -1
    have hf : Measurable f := Measurable.ite measurableSet_Ioi measurable_const measurable_const
    have h0 : ∀ᵐ x ∂fairSign, escapeDistance x (g (f x)) = 0 := by
      rw [ae_fairSign_iff]
      simp [f, g, escapeDistance_eq_zero_iff]
    have h1 : ∫ x, escapeDistance x (g (f x)) ∂fairSign = 0 := by
      rw [integral_congr_ae h0]; simp
    have h2 := rateAtFidelity_integral_sourceCode_le fairSign
      continuous_escapeDistance.measurable hf g ((integrable_zero _ _ _).congr
        (h0.mono fun x hx ↦ hx.symm))
    rw [h1] at h2
    exact_mod_cast h2
  · refine le_iInf fun κ ↦ le_iInf fun hκ ↦ le_iInf fun hi ↦ le_iInf fun hv ↦ ?_
    set P := fairSign ⊗ₘ κ with hP
    have hdiag : ∀ᵐ z ∂P, z.1 = z.2 := by
      have h1 := (integral_eq_zero_iff_of_nonneg (fun z ↦ escapeDistance_nonneg _ _) hi).1 hv
      filter_upwards [h1] with z hz
      exact escapeDistance_eq_zero_iff.1 hz
    have hfst : P.fst = fairSign := Measure.fst_compProd _ _
    have hsnd : P.snd = fairSign := by
      rw [← hfst]
      exact (Measure.map_congr hdiag).symm
    by_cases hfin : mutualInfoMeasure P = ⊤
    · rw [hfin]; exact le_top
    -- the inequality of Donsker and Varadhan, for a large negative constant off the diagonal
    have hmain : ∀ L : ℝ, 0 ≤ (mutualInfoMeasure P).toReal + log (1 / 2 + exp (-L) / 2) := by
      intro L
      let F : ℝ × ℝ → ℝ := fun z ↦ if z.1 = z.2 then 0 else -L
      have hFm : Measurable F :=
        Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd) measurable_const
          measurable_const
      have hF0 : F =ᵐ[P] 0 := by
        filter_upwards [hdiag] with z hz
        simp [F, hz]
      have hFe : Integrable (fun z ↦ exp (F z)) (P.fst.prod P.snd) := by
        refine Integrable.of_bound (measurable_exp.comp hFm).aestronglyMeasurable
          (exp 0 + exp (-L)) (ae_of_all _ fun z ↦ ?_)
        rw [Real.norm_of_nonneg (exp_pos _).le]
        simp only [F]
        split_ifs
        · linarith [exp_pos (-L)]
        · linarith [exp_pos 0]
      have h1 := integral_le_klDiv_add_log_integral_exp (P := P) hfin
        ((integrable_zero _ _ _).congr hF0.symm) hFe
      have h2 : ∫ z, exp (F z) ∂(P.fst.prod P.snd) = 1 / 2 + exp (-L) / 2 := by
        rw [integral_prod _ hFe, hfst, hsnd]
        simp only [integral_fairSign]
        norm_num [F]
        ring
      rw [integral_congr_ae hF0, h2] at h1
      simpa [mutualInfoMeasure] using h1
    have h2 : Tendsto (fun L : ℝ ↦ (mutualInfoMeasure P).toReal + log (1 / 2 + exp (-L) / 2))
        atTop (𝓝 ((mutualInfoMeasure P).toReal + log (1 / 2 + 0 / 2))) := by
      refine tendsto_const_nhds.add (Tendsto.log ?_ (by norm_num))
      exact tendsto_const_nhds.add (tendsto_exp_neg_atTop_nhds_zero.div_const 2)
    have h3 := ge_of_tendsto' h2 hmain
    have h4 : log (1 / 2 + 0 / 2) = -log 2 := by
      rw [zero_div, add_zero, one_div, log_inv]
    rw [h4] at h3
    exact ENNReal.ofReal_le_of_le_toReal (by linarith)

/-- The rate per unit of time of independent fair random signs, one per unit of time, for the
fidelity `0` of `escapeDistance` is `log 2`. -/
theorem hasRatePerTime_fairSign_escapeDistance :
    HasRatePerTime (fun n ↦ Measure.pi fun _ : Fin n ↦ fairSign)
      (fun _ ↦ blockDistortion escapeDistance) (1 / 2) 0 (log 2) := by
  have h := hasRatePerTime_pi (W := 1 / 2) fairSign continuous_escapeDistance.measurable
    escapeDistance_nonneg (by norm_num) (log_nonneg one_le_two)
    rateAtFidelity_fairSign_escapeDistance
  simpa using h

/-- A single recovered word has an evaluation as near `0` as desired for `escapeDistance`, for any
source. -/
theorem exists_integral_escapeDistance_le {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (ν : Measure (Fin n → ℝ))
    [IsProbabilityMeasure ν] :
    ∃ u : Fin n → ℝ, Integrable (fun x ↦ blockDistortion escapeDistance x u) ν ∧
      ∫ x, blockDistortion escapeDistance x u ∂ν ≤ δ := by
  obtain ⟨y, hy⟩ : ∃ y : ℝ, exp (-y ^ 2) ≤ δ := by
    have h1 : Tendsto (fun y : ℝ ↦ exp (-y ^ 2)) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_pow_atTop two_ne_zero)
    exact (h1.eventually (ge_mem_nhds hδ)).exists
  have h0 : ∀ x : Fin n → ℝ, 0 ≤ blockDistortion escapeDistance x fun _ ↦ y := fun x ↦
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ escapeDistance_nonneg _ _) (Nat.cast_nonneg _)
  have h1 : ∀ x : Fin n → ℝ, blockDistortion escapeDistance x (fun _ ↦ y) ≤ δ := fun x ↦ by
    refine div_le_of_le_mul₀ (Nat.cast_nonneg _) hδ.le ?_
    refine (Finset.sum_le_sum fun i _ ↦ (min_le_right _ _).trans hy).trans_eq ?_
    simp [mul_comm]
  have h2 : Integrable (fun x ↦ blockDistortion escapeDistance x fun _ ↦ y) ν :=
    Integrable.of_bound ((measurable_uncurry_blockDistortion continuous_escapeDistance n).comp
      measurable_prodMk_right).aestronglyMeasurable δ (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (h0 x)]; exact h1 x)
  refine ⟨fun _ ↦ y, h2, (integral_mono h2 (integrable_const δ) h1).trans ?_⟩
  simp

end Escape

section ZeroCapacity

/-- The mean of the triangular function of height `1` and base `[y - 1, y + 1]` for a standard
Gaussian law. -/
noncomputable def bumpMean (y : ℝ) : ℝ := ∫ x, max 0 (1 - |x - y|) ∂(gaussianReal 0 1)

/-- The distance `max 0 (1 - |x - y|)` divided by its mean for a standard Gaussian `x`: a remote
letter `y` is at the distance `0` from most `x`, and at a large distance from the `x` near it. -/
noncomputable def bumpDistance (x y : ℝ) : ℝ := max 0 (1 - |x - y|) / bumpMean y

private theorem bump_le_one (x y : ℝ) : max 0 (1 - |x - y|) ≤ 1 :=
  max_le zero_le_one (by linarith [abs_nonneg (x - y)])

private theorem integrable_bump (y : ℝ) :
    Integrable (fun x ↦ max 0 (1 - |x - y|)) (gaussianReal 0 1) :=
  Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
    rw [Real.norm_of_nonneg (le_max_left _ _)]; exact bump_le_one x y)

private theorem continuous_bumpMean : Continuous bumpMean :=
  continuous_of_dominated (F := fun y x ↦ max 0 (1 - |x - y|)) (bound := fun _ ↦ 1)
    (fun y ↦ (integrable_bump y).1)
    (fun y ↦ ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (le_max_left _ _)]; exact bump_le_one x y)
    (integrable_const _) (ae_of_all _ fun x ↦ by fun_prop)

private theorem bumpMean_pos (y : ℝ) : 0 < bumpMean y := by
  refine (integral_pos_iff_support_of_nonneg (f := fun x ↦ max 0 (1 - |x - y|))
    (fun _ ↦ le_max_left _ _) (integrable_bump y)).2 (pos_iff_ne_zero.2 fun h0 ↦ ?_)
  have h1 : (gaussianReal 0 1) (Set.Ioo (y - 1) (y + 1)) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) h0
    have h2 : |x - y| < 1 := abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact (lt_max_of_lt_right (by linarith)).ne'
  have h2 := gaussianReal_absolutelyContinuous' 0 one_ne_zero h1
  rw [Real.volume_Ioo] at h2
  norm_num at h2

theorem continuous_bumpDistance : Continuous (Function.uncurry bumpDistance) := by
  unfold bumpDistance Function.uncurry
  exact Continuous.div (by fun_prop) (continuous_bumpMean.comp continuous_snd)
    fun z ↦ (bumpMean_pos z.2).ne'

theorem bumpDistance_nonneg (x y : ℝ) : 0 ≤ bumpDistance x y :=
  div_nonneg (le_max_left _ _) (bumpMean_pos y).le

private theorem bumpDistance_eq_zero {x y : ℝ} (h : 1 ≤ |x - y|) : bumpDistance x y = 0 := by
  rw [bumpDistance, max_eq_left (by linarith), zero_div]

theorem integrable_bumpDistance (y : ℝ) :
    Integrable (fun x ↦ bumpDistance x y) (gaussianReal 0 1) :=
  (integrable_bump y).div_const _

/-- Every letter is at the average distance `1` from a standard Gaussian sample. -/
theorem integral_bumpDistance (y : ℝ) : ∫ x, bumpDistance x y ∂(gaussianReal 0 1) = 1 := by
  simp only [bumpDistance]
  rw [integral_div]
  exact div_self (bumpMean_pos y).ne'

/-- The rate of a standard Gaussian sample for the fidelity `0` of `bumpDistance` is `0`: a remote
letter `L` is recovered, except when `x` is at a distance less than `1` from it, and then
`L + 2`. -/
theorem rateAtFidelity_bumpDistance : rateAtFidelity (gaussianReal 0 1) bumpDistance 0 = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
  have hε' : (0 : ℝ) < ε := hε
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ log (1 / (1 - θ)) ≤ ε / 2 := by
    refine ⟨1 - exp (-(ε / 2)), ?_, by linarith [exp_pos (-(ε / 2 : ℝ))], ?_⟩
    · linarith [exp_lt_one_iff.2 (by linarith : -(ε / 2 : ℝ) < 0)]
    · rw [sub_sub_cancel, one_div, log_inv, log_exp, neg_neg]
  have hlθ : 0 ≤ log (1 / θ) := log_nonneg (by rw [le_div_iff₀ hθ₀]; linarith)
  have hlθ' : 0 ≤ log (1 / (1 - θ)) :=
    log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  -- the probability of the messages near a remote letter
  have hset : ∀ L : ℝ, MeasurableSet {x : ℝ | |x - L| < 1} := fun L ↦
    measurableSet_lt (by fun_prop) measurable_const
  obtain ⟨L, hL⟩ : ∃ L : ℝ, (gaussianReal 0 1).real {x | |x - L| < 1} * log (1 / θ) ≤ ε / 2 := by
    have h1 : Tendsto (fun L : ℝ ↦ cdf (gaussianReal 0 1) (L - 1)) atTop (𝓝 1) :=
      (tendsto_cdf_atTop _).comp (tendsto_atTop_add_const_right _ _ tendsto_id)
    have h2 : Tendsto (fun L : ℝ ↦ (1 - cdf (gaussianReal 0 1) (L - 1)) * log (1 / θ)) atTop
        (𝓝 0) := by simpa using (h1.const_sub 1).mul_const (log (1 / θ))
    obtain ⟨L, hL⟩ := (h2.eventually (ge_mem_nhds (half_pos hε'))).exists
    refine ⟨L, (mul_le_mul_of_nonneg_right ?_ hlθ).trans hL⟩
    rw [cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic]
    refine measureReal_mono fun x hx ↦ ?_
    have h3 : |x - L| < 1 := hx
    simp only [Set.mem_compl_iff, Set.mem_Iic, not_le]
    linarith [(abs_lt.1 h3).1]
  classical
  let w : ℝ → ℝ := {x | |x - L| < 1}.indicator fun _ ↦ 1
  have hw : Measurable w := measurable_const.indicator (hset L)
  have hw₀ : ∀ x, 0 ≤ w x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hw₁ : ∀ x, w x ≤ 1 := fun x ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) x
  let κ : Kernel ℝ ℝ := replaceKernel (Kernel.const ℝ (Measure.dirac L)) hw (L + 2)
  have hκ : IsMarkovKernel κ := isMarkovKernel_replaceKernel _ hw hw₀ hw₁ _
  have hzero : ∀ᵐ z ∂(gaussianReal 0 1 ⊗ₘ κ), bumpDistance z.1 z.2 = 0 := by
    have hms : MeasurableSet {z : ℝ × ℝ | bumpDistance z.1 z.2 = 0} :=
      measurableSet_eq_fun continuous_bumpDistance.measurable measurable_const
    rw [Measure.ae_compProd_iff hms]
    refine ae_of_all _ fun x ↦ ?_
    rw [replaceKernel_apply]
    by_cases hx : |x - L| < 1
    · have : w x = 1 := Set.indicator_of_mem (s := {x | |x - L| < 1}) hx _
      rw [this, ae_add_measure_iff]
      refine ⟨?_, by simp⟩
      rw [ENNReal.ofReal_one, one_smul, ae_dirac_eq]
      refine bumpDistance_eq_zero ?_
      rw [abs_sub_comm]
      exact le_trans (by linarith [(abs_lt.1 hx).2]) (le_abs_self _)
    · have : w x = 0 := Set.indicator_of_notMem (s := {x | |x - L| < 1}) hx _
      rw [this, ae_add_measure_iff]
      refine ⟨by simp, ?_⟩
      rw [sub_zero, ENNReal.ofReal_one, one_smul, Kernel.const_apply, ae_dirac_eq]
      exact bumpDistance_eq_zero (not_lt.1 hx)
  have hint : Integrable (fun z ↦ bumpDistance z.1 z.2) (gaussianReal 0 1 ⊗ₘ κ) :=
    (integrable_zero _ _ _).congr (hzero.mono fun _ h ↦ h.symm)
  have hval : ∫ z, bumpDistance z.1 z.2 ∂(gaussianReal 0 1 ⊗ₘ κ) = 0 := by
    rw [integral_congr_ae hzero]; simp
  refine (iInf_le_of_le κ (iInf_le_of_le hκ (iInf_le_of_le hint (iInf_le_of_le hval le_rfl)))).trans
    ?_
  have hgi : Integrable ({x : ℝ | |x - L| < 1}.indicator fun _ ↦ log (1 / θ)) (gaussianReal 0 1) :=
    (integrable_const _).indicator (hset L)
  refine (mutualInfoMeasure_replaceKernel_le (gaussianReal 0 1) (Kernel.const ℝ (Measure.dirac L))
    hw hw₀ hw₁ (L + 2) hθ₀ hθ₁ (g := fun x ↦ log (1 / (1 - θ)) +
      {x | |x - L| < 1}.indicator (fun _ ↦ log (1 / θ)) x) ((integrable_const _).add hgi)
    (fun x ↦ ?_) fun x ↦ ?_).trans ?_
  · by_cases hx : |x - L| < 1
    · have h1 : w x = 1 := Set.indicator_of_mem (s := {x | |x - L| < 1}) hx _
      rw [h1, Set.indicator_of_mem (s := {x | |x - L| < 1}) hx]
      linarith
    · have h1 : w x = 0 := Set.indicator_of_notMem (s := {x | |x - L| < 1}) hx _
      rw [h1, Set.indicator_of_notMem (s := {x | |x - L| < 1}) hx, zero_div, log_zero]
      linarith
  · by_cases hx : |x - L| < 1
    · have h1 : w x = 1 := Set.indicator_of_mem (s := {x | |x - L| < 1}) hx _
      rw [h1, Set.indicator_of_mem (s := {x | |x - L| < 1}) hx, sub_self, zero_div, log_zero]
      linarith
    · have h1 : w x = 0 := Set.indicator_of_notMem (s := {x | |x - L| < 1}) hx _
      rw [h1, Set.indicator_of_notMem (s := {x | |x - L| < 1}) hx, sub_zero, add_zero]
  · have h1 : mutualInfoMeasure (gaussianReal 0 1 ⊗ₘ Kernel.const ℝ (Measure.dirac L)) = 0 := by
      rw [Measure.compProd_const, mutualInfoMeasure, Measure.fst_prod, Measure.snd_prod,
        klDiv_self]
    have h2 : ∫ x, (log (1 / (1 - θ)) + {x | |x - L| < 1}.indicator (fun _ ↦ log (1 / θ)) x)
        ∂(gaussianReal 0 1) ≤ ε := by
      rw [integral_add (integrable_const _) hgi, integral_indicator_const _ (hset L)]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      linarith
    rw [h1, zero_add, zero_add]
    exact (ENNReal.ofReal_le_ofReal h2).trans_eq (ENNReal.ofReal_coe_nnreal)

/-- The rate per unit of time of independent standard Gaussian samples, one per unit of time, for
the fidelity `0` of `bumpDistance` is `0`. -/
theorem hasRatePerTime_bumpDistance :
    HasRatePerTime (fun n ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
      (fun _ ↦ blockDistortion bumpDistance) (1 / 2) 0 0 := by
  have h := hasRatePerTime_pi (W := 1 / 2) (gaussianReal 0 1) continuous_bumpDistance.measurable
    bumpDistance_nonneg (by norm_num) le_rfl
    (rateAtFidelity_bumpDistance.trans ENNReal.ofReal_zero.symm)
  simpa using h

/-- A code of `n ≥ 1` independent standard Gaussian samples into a single message has the average
distance `1` for `bumpDistance`. -/
theorem integral_blockDistortion_bumpDistance {n M : ℕ} (hn : 0 < n) (hM : M ≤ 1)
    (f : (Fin n → ℝ) → Fin M) (g : Fin M → Fin n → ℝ) :
    ∫ x, blockDistortion bumpDistance x (g (f x)) ∂(Measure.pi fun _ ↦ gaussianReal 0 1) = 1 := by
  have hf : ∀ x, f x = f 0 := fun x ↦ Fin.ext (by have := (f x).2; have := (f 0).2; omega)
  simp only [hf, blockDistortion]
  have hmp : ∀ i : Fin n, MeasurePreserving (Function.eval i)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) (gaussianReal 0 1) := fun i ↦
    measurePreserving_eval _ i
  have h1 : ∀ i : Fin n, Integrable (fun x : Fin n → ℝ ↦ bumpDistance (x i) (g (f 0) i))
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := fun i ↦
    (hmp i).integrable_comp_of_integrable (integrable_bumpDistance _)
  have h2 : ∀ i : Fin n, ∫ x : Fin n → ℝ, bumpDistance (x i) (g (f 0) i)
      ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) = 1 := fun i ↦
    (integral_comp_of_preserving (hmp i) (integrable_bumpDistance _).1).trans
      (integral_bumpDistance _)
  rw [integral_div, integral_finsetSum _ fun i _ ↦ h1 i, Finset.sum_congr rfl fun i _ ↦ h2 i]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [this]

end ZeroCapacity

section RateEqualToCapacity

/-- **The general coding theorem fails when the rate is equal to the capacity.** The message of
duration `T` is one of about `2 exp T` equally likely numbers, and the evaluation is `0` when the
number is recovered and `1` otherwise, so that the fidelity is the probability of a wrong message.
Recovering the number itself has an information density at most `T + log 4` and no error, so that
the systems are concentrated at the rate `1` and the evaluation `0`; but a code into at most `exp T`
messages is wrong with a probability at least `1/2`. -/
theorem exists_concentrated_half_le_integral :
    ∃ m : ℝ → ℕ, (∀ T, IsProbabilityMeasure (uniformMessage (m T))) ∧
      (∀ ε > 0, ∀ᶠ T : ℝ in atTop, ∃ κ : Kernel (Fin (m T)) (Fin (m T)), IsMarkovKernel κ ∧
        uniformMessage (m T) ⊗ₘ κ ≪ (uniformMessage (m T)).prod (κ ∘ₘ uniformMessage (m T)) ∧
        (uniformMessage (m T) ⊗ₘ κ).real {z | (1 + ε) * T < llr (uniformMessage (m T) ⊗ₘ κ)
          ((uniformMessage (m T)).prod (κ ∘ₘ uniformMessage (m T))) z} ≤ ε ∧
        (uniformMessage (m T) ⊗ₘ κ).real {z | 0 + ε < if z.1 = z.2 then (0 : ℝ) else 1} ≤ ε) ∧
      ∀ T, ∀ (M : ℕ) (f : Fin (m T) → Fin M) (g : Fin M → Fin (m T)), (M : ℝ) ≤ exp (1 * T) →
        1 / 2 ≤ ∫ x, (if x = g (f x) then (0 : ℝ) else 1) ∂(uniformMessage (m T)) := by
  have hm0 : ∀ T : ℝ, 0 < 2 * ⌈exp T⌉₊ := fun T ↦ by
    have := Nat.ceil_pos.2 (exp_pos T); omega
  have hprob : ∀ T : ℝ, IsProbabilityMeasure (uniformMessage (2 * ⌈exp T⌉₊)) := fun T ↦
    isProbabilityMeasure_uniformMessage (hm0 T)
  refine ⟨fun T ↦ 2 * ⌈exp T⌉₊, hprob, fun ε hε ↦ ?_, fun T M f g hM ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop 0,
      eventually_ge_atTop ((log 4 + 2 * log (2 / min ε 1)) / ε)] with T hT hTε
    have hm := hm0 T
    have hp := hprob T
    set m := 2 * ⌈exp T⌉₊ with hmdef
    set μ := uniformMessage m with hμ
    have hsing : ∀ x : Fin m, μ {x} = (m : ℝ≥0∞)⁻¹ := fun x ↦ by simp [hμ, uniformMessage]
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hid : (Kernel.id : Kernel (Fin m) (Fin m)) ∘ₘ μ = μ := Measure.id_comp
    have hJ : μ ⊗ₘ (Kernel.id : Kernel (Fin m) (Fin m)) = μ.map fun x ↦ (x, x) := by
      rw [Kernel.id, Measure.compProd_deterministic measurable_id]; rfl
    have hdiag : Measurable fun x : Fin m ↦ (x, x) := measurable_of_finite _
    have hac : μ ⊗ₘ (Kernel.id : Kernel (Fin m) (Fin m)) ≪ μ.prod (Kernel.id ∘ₘ μ) :=
      absolutelyContinuous_compProd_of_finite μ _ Set.finite_univ (by simp)
    have hfst : (μ ⊗ₘ (Kernel.id : Kernel (Fin m) (Fin m))).fst = μ := Measure.fst_compProd _ _
    have hsnd : (μ ⊗ₘ (Kernel.id : Kernel (Fin m) (Fin m))).snd = Kernel.id ∘ₘ μ :=
      Measure.snd_compProd _ _
    refine ⟨Kernel.id, inferInstance, hac, ?_, ?_⟩
    · have hmin : 0 < min ε 1 := lt_min hε one_pos
      have hs : 0 ≤ log (2 / min ε 1) :=
        log_nonneg (by rw [le_div_iff₀ hmin]; linarith [min_le_right ε 1])
      have h := measureReal_lt_llr_le (μ ⊗ₘ (Kernel.id : Kernel (Fin m) (Fin m))) μ
        (by rw [hfst, hsnd]; exact hac) (δ := 0) (t := log m) (s := log (2 / min ε 1)) le_rfl
        (log_nonneg (by exact_mod_cast hm)) hs fun D hD ↦ by
          rw [hfst, exp_log hmR, ENNReal.ofReal_zero, zero_add, ENNReal.ofReal_natCast, hJ,
            Measure.map_apply hdiag hD, Measure.prod_apply hD]
          have h1 : (m : ℝ≥0∞)⁻¹ * μ ((fun x : Fin m ↦ (x, x)) ⁻¹' D) ≤
              ∫⁻ x, μ (Prod.mk x ⁻¹' D) ∂μ := by
            rw [← lintegral_indicator_const
              (hD.preimage hdiag)]
            refine lintegral_mono fun x ↦ ?_
            by_cases hx : x ∈ (fun x : Fin m ↦ (x, x)) ⁻¹' D
            · rw [Set.indicator_of_mem hx, ← hsing x]
              exact measure_mono (Set.singleton_subset_iff.2 hx)
            · rw [Set.indicator_of_notMem hx]; exact bot_le
          calc _ = (m : ℝ≥0∞) * ((m : ℝ≥0∞)⁻¹ * μ ((fun x : Fin m ↦ (x, x)) ⁻¹' D)) := by
                rw [← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast hm.ne')
                  (ENNReal.natCast_ne_top m), one_mul]
            _ ≤ _ := by gcongr
      rw [hfst, hsnd, zero_add, exp_neg, exp_log (by positivity)] at h
      have h2 : 2 * (2 / min ε 1)⁻¹ ≤ ε := by
        rw [inv_div]; linarith [min_le_left ε 1]
      refine (measureReal_mono fun z hz ↦ ?_).trans (h.trans h2)
      rw [Set.mem_ofPred_eq] at hz ⊢
      refine lt_of_le_of_lt ?_ hz
      have h3 : log m ≤ T + log 4 := by
        have h6 : T + log 4 = log (exp T * 4) := by
          rw [log_mul (exp_pos _).ne' (by norm_num), log_exp]
        rw [h6]
        refine log_le_log hmR ?_
        have h4 : (⌈exp T⌉₊ : ℝ) < exp T + 1 := Nat.ceil_lt_add_one (exp_pos _).le
        have h5 : 1 ≤ exp T := one_le_exp hT
        rw [hmdef]; push_cast; linarith
      rw [div_le_iff₀ hε] at hTε
      linarith
    · have : (μ ⊗ₘ (Kernel.id : Kernel (Fin m) (Fin m))).real
          {z | 0 + ε < if z.1 = z.2 then (0 : ℝ) else 1} = 0 := by
        rw [hJ, map_measureReal_apply hdiag
          (Set.toFinite _).measurableSet]
        have : (fun x : Fin m ↦ (x, x)) ⁻¹' {z | 0 + ε < if z.1 = z.2 then (0 : ℝ) else 1} = ∅ := by
          ext x
          simp [hε.le]
        rw [this, measureReal_empty]
      rw [this]; exact hε.le
  · have hm := hm0 T
    have hle : 2 * exp T ≤ ((2 * ⌈exp T⌉₊ : ℕ) : ℝ) := by
      push_cast; linarith [Nat.le_ceil (exp T)]
    rw [one_mul] at hM
    set m := 2 * ⌈exp T⌉₊ with hmdef
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    rw [integral_uniformMessage]
    have h1 : (m : ℝ) - M ≤ ∑ x : Fin m, (if x = g (f x) then (0 : ℝ) else 1) := by
      have h2 : (Finset.univ.filter fun x : Fin m ↦ x = g (f x)).card ≤ M := by
        have h3 : (Finset.univ.filter fun x : Fin m ↦ x = g (f x)) ⊆ Finset.univ.image g :=
          fun x hx ↦ Finset.mem_image.2 ⟨f x, Finset.mem_univ _, (Finset.mem_filter.1 hx).2.symm⟩
        simpa using (Finset.card_le_card h3).trans Finset.card_image_le
      have h4 : ∑ x : Fin m, (if x = g (f x) then (0 : ℝ) else 1) =
          m - (Finset.univ.filter fun x : Fin m ↦ x = g (f x)).card := by
        have h5 : ∀ x : Fin m, (if x = g (f x) then (0 : ℝ) else 1) =
            1 - if x = g (f x) then 1 else 0 := fun x ↦ by split_ifs <;> norm_num
        simp only [h5, Finset.sum_sub_distrib, Finset.sum_boole]
        simp
      rw [h4]
      have : ((Finset.univ.filter fun x : Fin m ↦ x = g (f x)).card : ℝ) ≤ M := by exact_mod_cast h2
      linarith
    rw [div_le_div_iff₀ two_pos hmR]
    linarith

end RateEqualToCapacity

end InformationTheory
