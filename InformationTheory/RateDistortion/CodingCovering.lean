module

public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Moments.Variance

/-! # Covering the messages by the fans of points chosen at random

A message is a word `x` of blocks, indexed by `λ`; the letters of a recovered word `w` are drawn
from the laws `K λ` of the discrete system. By the law of large numbers, in the form of Chebyshev's
inequality, the likelihood ratio `∑ log (K λ (w λ) / q (w λ))` and the evaluation `∑ a λ (w λ)` are
near their averages with a probability at least `1/2`. If the letters of `w` are drawn from `q`
instead, whatever `x` is, the evaluation is near that average with a probability at least
`(1/2) exp (-t)`, for `t` the average of the likelihood ratio plus a small term
(`half_mul_exp_neg_le_sum_prod`): `w` is connected to `x`, and `x` is in the fan of `w`.

When `M` words are chosen at random with the probabilities `Q`, a message connected to a random word
with a probability at least `s` is outside all the fans with a probability at most `(1 - s)^M`. So
the average over the choices of the probability of the messages that are not covered is small, and
some choice does as well as the average (`exists_code_uncovered_le`).

## Main statements

* `InformationTheory.half_mul_exp_neg_le_sum_prod`
* `InformationTheory.exists_code_uncovered_le`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real

open scoped ENNReal

namespace InformationTheory

section Vector

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- The measure on a finite type with the masses `p`. -/
private noncomputable def massMeasure (p : ι → ℝ) : Measure ι :=
  ∑ j, ENNReal.ofReal (p j) • Measure.dirac j

private theorem massMeasure_singleton {p : ι → ℝ} (j : ι) :
    massMeasure p {j} = ENNReal.ofReal (p j) := by
  classical
  simp only [massMeasure, sum_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton j), Set.indicator, Set.mem_singleton_iff,
    Pi.one_apply, mul_ite, mul_one, mul_zero]
  simp

private theorem massMeasure_real_singleton {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j) (j : ι) :
    (massMeasure p).real {j} = p j := by
  rw [measureReal_def, massMeasure_singleton, ENNReal.toReal_ofReal (hp j)]

omit [MeasurableSingletonClass ι] in
private theorem isProbabilityMeasure_massMeasure {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j)
    (h1 : ∑ j, p j = 1) : IsProbabilityMeasure (massMeasure p) := by
  refine ⟨?_⟩
  simp only [massMeasure, sum_apply, smul_apply, smul_eq_mul, measure_univ,
    mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hp j, h1, ENNReal.ofReal_one]

private theorem integral_massMeasure {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j) (h1 : ∑ j, p j = 1)
    (F : ι → ℝ) : ∫ j, F j ∂(massMeasure p) = ∑ j, p j * F j := by
  have := isProbabilityMeasure_massMeasure hp h1
  rw [integral_fintype .of_finite]
  simp only [massMeasure_real_singleton hp, smul_eq_mul]

private theorem ae_massMeasure {p : ι → ℝ} : ∀ᵐ j ∂(massMeasure p), p j ≠ 0 := by
  rw [ae_iff, ← Set.biUnion_of_singleton {j | ¬ p j ≠ 0}]
  refine (measure_biUnion_null_iff (Set.to_countable _)).2 fun j hj ↦ ?_
  rw [massMeasure_singleton, not_not.1 hj, ENNReal.ofReal_zero]

end Vector

variable {Λ ι : Type*} [Fintype Λ] [Fintype ι]

/-- **The probability of the fan.** For independent letters `w λ` of laws `K λ`, let the likelihood
ratios `log (K λ j / q j)` and the evaluations `a λ j` be within `B` of their averages. If the
number of letters is at least `8 B² / ε²`, letters drawn independently from `q` have an evaluation
at most its average for the laws `K λ` plus `ε` per letter, with a probability at least
`(1/2) exp (-t)`, `t` being the average of the likelihood ratio plus `ε` per letter. -/
theorem half_mul_exp_neg_le_sum_prod [DecidableEq Λ] {K : Λ → ι → ℝ} (hK : ∀ i j, 0 ≤ K i j)
    (hK1 : ∀ i, ∑ j, K i j = 1) {q : ι → ℝ} (hq : ∀ j, 0 ≤ q j) (hKq : ∀ i j, K i j ≠ 0 → q j ≠ 0)
    (a : Λ → ι → ℝ) {B : ℝ}
    (hB : ∀ i j, K i j ≠ 0 → |a i j - ∑ j', K i j' * a i j'| ≤ B)
    (hB' : ∀ i j, K i j ≠ 0 →
      |log (K i j / q j) - ∑ j', K i j' * log (K i j' / q j')| ≤ B)
    {ε : ℝ} (hε : 0 < ε) (hcard : 0 < Fintype.card Λ)
    (hL : 8 * B ^ 2 / ε ^ 2 ≤ Fintype.card Λ) :
    1 / 2 * exp (-(∑ i, ∑ j, K i j * log (K i j / q j) + ε * Fintype.card Λ)) ≤
      ∑ w : Λ → ι with ∑ i, a i (w i) ≤ ∑ i, ∑ j, K i j * a i j + ε * Fintype.card Λ,
        ∏ i, q (w i) := by
  classical
  let _ : MeasurableSpace ι := ⊤
  have : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  have hprob : ∀ i, IsProbabilityMeasure (massMeasure (K i)) := fun i ↦
    isProbabilityMeasure_massMeasure (hK i) (hK1 i)
  let ν : Measure (Λ → ι) := Measure.pi fun i ↦ massMeasure (K i)
  set L : ℝ := (Fintype.card Λ : ℝ) with hLdef
  have hL0 : 0 < L := Nat.cast_pos.2 hcard
  -- Chebyshev's inequality
  have cheb : ∀ b : Λ → ι → ℝ, (∀ i j, K i j ≠ 0 → |b i j - ∑ j', K i j' * b i j'| ≤ B) →
      ν.real {w | ∑ i, ∑ j, K i j * b i j + ε * L < ∑ i, b i (w i)} ≤ 1 / 8 := by
    intro b hb
    have hmem : ∀ i, MemLp (b i) 2 (massMeasure (K i)) := fun i ↦ .of_discrete
    have hvar : Var[∑ i, fun w : Λ → ι ↦ b i (w i); ν] ≤ L * B ^ 2 := by
      rw [variance_sum_pi hmem]
      calc ∑ i, Var[b i; massMeasure (K i)] ≤ ∑ _i : Λ, B ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [variance_eq_integral (measurable_of_finite _).aemeasurable,
              integral_massMeasure (hK i) (hK1 i) (b i)]
            have h1 : ∀ᵐ j ∂(massMeasure (K i)), (b i j - ∑ j', K i j' * b i j') ^ 2 ≤ B ^ 2 := by
              filter_upwards [ae_massMeasure] with j hj
              exact sq_le_sq' (abs_le.1 (hb i j hj)).1 (abs_le.1 (hb i j hj)).2
            refine (integral_mono_ae .of_finite (integrable_const _) h1).trans_eq (by simp)
        _ = L * B ^ 2 := by simp [hLdef]
    have hmean : ∫ w, (∑ i, fun w : Λ → ι ↦ b i (w i)) w ∂ν = ∑ i, ∑ j, K i j * b i j := by
      simp only [Finset.sum_apply]
      rw [integral_finsetSum _ fun i _ ↦ .of_finite]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← integral_massMeasure (hK i) (hK1 i)]
      exact integral_comp_eval (μ := fun i ↦ massMeasure (K i)) (i := i) (f := b i)
        (measurable_of_finite _).aestronglyMeasurable
    have hc := meas_ge_le_variance_div_sq (μ := ν) (X := ∑ i, fun w : Λ → ι ↦ b i (w i))
      .of_discrete (c := ε * L) (by positivity)
    rw [hmean] at hc
    have h2 : ν.real {w | ∑ i, ∑ j, K i j * b i j + ε * L < ∑ i, b i (w i)} ≤
        Var[∑ i, fun w : Λ → ι ↦ b i (w i); ν] / (ε * L) ^ 2 := by
      refine ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (by positivity))
        (le_trans (measure_mono fun w hw ↦ ?_) hc)
      simp only [Set.mem_ofPred_eq, Finset.sum_apply] at hw ⊢
      exact le_trans (by linarith) (le_abs_self _)
    refine h2.trans ?_
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hL
    nlinarith
  let A : Set (Λ → ι) := {w | ∑ i, a i (w i) ≤ ∑ i, ∑ j, K i j * a i j + ε * L}
  let t : ℝ := ∑ i, ∑ j, K i j * log (K i j / q j) + ε * L
  let A' : Set (Λ → ι) := {w | ∑ i, log (K i (w i) / q (w i)) ≤ t}
  have hAA : 1 / 2 ≤ ν.real (A ∩ A') := by
    have h1 := cheb a hB
    have h2 := cheb (fun i j ↦ log (K i j / q j)) hB'
    have h3 : (A ∩ A')ᶜ ⊆ {w | ∑ i, ∑ j, K i j * a i j + ε * L < ∑ i, a i (w i)} ∪
        {w | t < ∑ i, log (K i (w i) / q (w i))} := fun w hw ↦ by
      by_contra h
      rw [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_lt, not_lt] at h
      exact hw h
    have h4 := (measureReal_mono (μ := ν) h3).trans (measureReal_union_le _ _)
    rw [probReal_compl_eq_one_sub (Set.toFinite _).measurableSet] at h4
    change _ ≤ 1 / 8 at h2
    linarith
  have hsing : ∀ w, ν.real {w} = ∏ i, K i (w i) := fun w ↦ by
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i _ ↦ massMeasure_real_singleton (hK i) _
  have hAsum : ν.real (A ∩ A') = ∑ w with w ∈ A ∩ A', ∏ i, K i (w i) := by
    rw [← Finset.sum_congr rfl fun w _ ↦ hsing w, sum_measureReal_singleton]
    congr 1
    ext; simp
  -- comparison of the two probabilities of a word
  have hword : ∀ w ∈ A ∩ A', ∏ i, K i (w i) ≤ exp t * ∏ i, q (w i) := fun w hw ↦ by
    by_cases h0 : ∃ i, K i (w i) = 0
    · obtain ⟨i, hi⟩ := h0
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hi]
      exact mul_nonneg (exp_pos _).le (Finset.prod_nonneg fun _ _ ↦ hq _)
    · push Not at h0
      have h1 : ∏ i, K i (w i) = exp (∑ i, log (K i (w i) / q (w i))) * ∏ i, q (w i) := by
        rw [exp_sum, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hqi := hKq i _ (h0 i)
        rw [exp_log (div_pos ((hK _ _).lt_of_ne' (h0 i)) ((hq _).lt_of_ne' hqi)),
          div_mul_cancel₀ _ hqi]
      rw [h1]
      exact mul_le_mul_of_nonneg_right (exp_le_exp.2 hw.2) (Finset.prod_nonneg fun _ _ ↦ hq _)
  have h5 : 1 / 2 ≤ exp t * ∑ w with w ∈ A ∩ A', ∏ i, q (w i) := by
    rw [Finset.mul_sum]
    refine (hAA.trans_eq hAsum).trans (Finset.sum_le_sum fun w hw ↦ hword w ?_)
    simpa using hw
  have h6 : ∑ w with w ∈ A ∩ A', ∏ i, q (w i) ≤ ∑ w with w ∈ A, ∏ i, q (w i) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw ↦ ?_)
      fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hq _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact hw.1
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), mul_comm]
  exact h5.trans (mul_le_mul_of_nonneg_left h6 (exp_pos _).le)

/-- **Covering by random points.** Let the words `w` have the probabilities `Q w`, and let `R x w`
mean that the message `x` is in the fan of `w`. If every message of `G` is in the fan of a random
word with a probability at least `s`, some choice of `M` words leaves outside all the fans a set of
messages of probability at most `P(Gᶜ) + (1 - s)^M`. -/
theorem exists_code_uncovered_le {X W : Type*} [MeasurableSpace X] [Fintype W] (ν : Measure X)
    [IsProbabilityMeasure ν] {Q : W → ℝ} (hQ : ∀ w, 0 ≤ Q w) (hQ1 : ∑ w, Q w = 1)
    (R : X → W → Prop) [∀ x, DecidablePred (R x)] (hR : ∀ w, MeasurableSet {x | R x w}) {G : Set X}
    (hG : MeasurableSet G) {s : ℝ} (hs : ∀ x ∈ G, s ≤ ∑ w with R x w, Q w) (hs1 : s ≤ 1)
    (M : ℕ) :
    ∃ c : Fin M → W, ν.real {x | ∀ m, ¬ R x (c m)} ≤ ν.real Gᶜ + (1 - s) ^ M := by
  classical
  let p : (Fin M → W) → ℝ := fun c ↦ ∏ m, Q (c m)
  have hp : ∀ c, 0 ≤ p c := fun c ↦ Finset.prod_nonneg fun _ _ ↦ hQ _
  have hp1 : ∑ c, p c = 1 := by
    have h := Finset.sum_pow' (Finset.univ : Finset W) Q M
    rw [hQ1, one_pow] at h
    rw [h]
    exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
  have hUm : ∀ c : Fin M → W, MeasurableSet {x | ∀ m, ¬ R x (c m)} := fun c ↦ by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun m ↦ (hR (c m)).compl
  -- a message is outside the fans of `M` random words
  have hx : ∀ x, ∑ c, p c * ({x | ∀ m, ¬ R x (c m)} : Set X).indicator (fun _ ↦ (1 : ℝ)) x =
      (∑ w with ¬ R x w, Q w) ^ M := fun x ↦ by
    rw [Finset.sum_pow', ← Finset.sum_subset (Finset.subset_univ _)]
    · refine Finset.sum_congr rfl fun c hc ↦ ?_
      have : x ∈ {x | ∀ m, ¬ R x (c m)} := fun m ↦ by
        simpa using Fintype.mem_piFinset.1 hc m
      rw [Set.indicator_of_mem this, mul_one]
    · intro c _ hc
      have : x ∉ {x | ∀ m, ¬ R x (c m)} := fun h ↦ hc (Fintype.mem_piFinset.2 fun m ↦ by
        simpa using h m)
      rw [Set.indicator_of_notMem this, mul_zero]
  have havg : ∑ c, p c * ν.real {x | ∀ m, ¬ R x (c m)} ≤ ν.real Gᶜ + (1 - s) ^ M := by
    have hi : ∀ c : Fin M → W, Integrable (fun x ↦
        p c * ({x | ∀ m, ¬ R x (c m)} : Set X).indicator (fun _ ↦ (1 : ℝ)) x) ν := fun c ↦
      ((integrable_const _).indicator (hUm c)).const_mul _
    have e : ∑ c, p c * ν.real {x | ∀ m, ¬ R x (c m)} =
        ∫ x, ∑ c, p c * ({x | ∀ m, ¬ R x (c m)} : Set X).indicator (fun _ ↦ (1 : ℝ)) x ∂ν := by
      rw [integral_finsetSum _ fun c _ ↦ hi c]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [integral_const_mul, integral_indicator_const _ (hUm c), smul_eq_mul, mul_one]
    have hGi : Integrable (Gᶜ.indicator fun _ ↦ (1 : ℝ)) ν :=
      (integrable_const _).indicator hG.compl
    have e2 : ν.real Gᶜ + (1 - s) ^ M =
        ∫ x, (Gᶜ.indicator (fun _ ↦ (1 : ℝ)) x + (1 - s) ^ M) ∂ν := by
      rw [integral_add hGi (integrable_const _), integral_indicator_const _ hG.compl]
      simp
    rw [e, e2]
    refine integral_mono (integrable_finsetSum _ fun c _ ↦ hi c)
      (hGi.add (integrable_const _)) fun x ↦ ?_
    simp only [hx]
    have h1 : ∑ w with ¬ R x w, Q w = 1 - ∑ w with R x w, Q w := by
      rw [← hQ1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (R x) Q]
      ring
    have h0 : 0 ≤ ∑ w with ¬ R x w, Q w := Finset.sum_nonneg fun _ _ ↦ hQ _
    by_cases hxG : x ∈ G
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hxG), zero_add]
      exact pow_le_pow_left₀ h0 (by linarith [hs x hxG]) M
    · rw [Set.indicator_of_mem (Set.mem_compl hxG)]
      have h2 : (∑ w with ¬ R x w, Q w) ^ M ≤ 1 :=
        pow_le_one₀ h0 (by linarith [Finset.sum_nonneg (s := {w | R x w}) fun w _ ↦ hQ w])
      have h3 : 0 ≤ (1 - s) ^ M := pow_nonneg (by linarith) M
      linarith
  by_contra hcon
  push Not at hcon
  have h1 : ∑ c, p c * (ν.real Gᶜ + (1 - s) ^ M) = ν.real Gᶜ + (1 - s) ^ M := by
    rw [← Finset.sum_mul, hp1, one_mul]
  obtain ⟨c, -, hc⟩ : ∃ c ∈ Finset.univ, p c ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [hp1]; exact one_ne_zero)
  have h2 : ∑ c, p c * (ν.real Gᶜ + (1 - s) ^ M) <
      ∑ c, p c * ν.real {x | ∀ m, ¬ R x (c m)} :=
    Finset.sum_lt_sum (fun c _ ↦ mul_le_mul_of_nonneg_left (hcon c).le (hp c))
      ⟨c, Finset.mem_univ c, mul_lt_mul_of_pos_left (hcon c) ((hp c).lt_of_ne' hc)⟩
  linarith

end InformationTheory
