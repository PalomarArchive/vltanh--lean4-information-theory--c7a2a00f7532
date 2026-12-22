module

public import InformationTheory.RateDistortion.Basic
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio

/-! # Covering the messages by the fans of points chosen at random

Let `J` be the joint law of a message `x` and a recovered message `y`, with the marginals `μ` and
`q`. A point `y` and a message `x` are connected when `(x, y)` belongs to a set `A` of pairs on
which the information density `log dJ / d(μ × q)` is at most `a`, and the fan of `y` is the set of
the messages connected to it. A point drawn from the law `q` is connected to `x` with a probability
at least `e^{-a}` times the probability that the system recovers `x` as a point connected to it. So
`M` points drawn independently from `q` leave outside all the fans, on the average, messages of
probability at most `J(Aᶜ) + exp (- M e^{-a})`, and some choice of the points does as well as the
average (`exists_points_uncovered_le_of_llr_le`).

**Coding theorem.** Consider any family of sources with any nonnegative evaluations, and systems of
transmission whose information density is at most `(R + ε) T`, and whose evaluation is at most
`v + ε`, with a probability near `1`, `T` being the duration. At every rate `C > R` there are codes
of evaluation near `v` for all large `T`: the encoder transmits the number of a point whose fan
contains the message, and the messages in none of the fans are recovered as a reference message,
whose evaluation has to be small on the sets of messages of small probability
(`eventually_exists_sourceCode_of_concentrated`). The information density of a system is seldom
known; it is enough to compare the system with the points drawn from any law
(`measureReal_lt_llr_le`).

## Main statements

* `InformationTheory.exists_points_uncovered_le_of_llr_le`
* `InformationTheory.measureReal_lt_llr_le`
* `InformationTheory.exists_measurable_encoder`
* `InformationTheory.eventually_exists_sourceCode_of_concentrated`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal

namespace InformationTheory

/-- For `t` in `[0, 1]`, `(1 - p)^M ≤ e^{-Mp}` and the convexity of the exponential. -/
private theorem one_sub_pow_le {a t p : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hp1 : p ≤ 1)
    (h : exp (-a) * t ≤ p) (M : ℕ) : (1 - p) ^ M ≤ 1 - t + exp (-(M * exp (-a))) := by
  have h1 : (1 - p) ^ M ≤ exp (-p) ^ M :=
    pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (-p)]) M
  have h2 : exp (-p) ^ M ≤ exp (t * (-(M * exp (-a)))) := by
    rw [← exp_natCast_mul]
    refine exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) M)
    nlinarith
  have h3 := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (-(M * exp (-a)) : ℝ))
    (by linarith : 0 ≤ 1 - t) ht (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at h3
  have h4 : t * exp (-(M * exp (-a))) ≤ exp (-(M * exp (-a))) :=
    mul_le_of_le_one_left (exp_pos _).le ht1
  linarith

section Covering

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- **Covering by random points.** Let `J` be the joint law of `(x, y)`, `μ` the law of `x`, and `q`
a law on the space of `y` for which `J` has a density with respect to `μ × q`, such as the law of
`y`. Let the logarithm of the density be at most `a` on the set `A`. Then some choice of `M` points
`c m` leaves a set of messages `x` with no pair `(x, c m)` in `A` of probability at most
`J(Aᶜ) + exp (- M e^{-a})`.

Proof: the mean over independent points of law `q`. For the fan `A_x` of the points connected to
`x`, `q(A_x) ≥ e^{-a} t(x)` with `t(x) = ∫_{A_x} (dJ / d(μ × q)) dq`, whose mean is `J(A)`, and
`(1 - q(A_x))^M ≤ exp (- M e^{-a} t(x)) ≤ 1 - t(x) + exp (- M e^{-a})`. -/
theorem exists_points_uncovered_le_of_llr_le (J : Measure (α × β)) [IsProbabilityMeasure J]
    (q : Measure β) [IsProbabilityMeasure q] (hac : J ≪ J.fst.prod q) {A : Set (α × β)}
    (hA : MeasurableSet A) {a : ℝ} (ha : ∀ z ∈ A, llr J (J.fst.prod q) z ≤ a) (M : ℕ) :
    ∃ c : Fin M → β, J.fst.real {x | ∀ m, (x, c m) ∉ A} ≤
      J.real Aᶜ + exp (-(M * exp (-a))) := by
  set μ := J.fst with hμ
  set F := J.rnDeriv (μ.prod q) with hF
  have hFm : Measurable F := Measure.measurable_rnDeriv _ _
  have hJ : (μ.prod q).withDensity F = J := Measure.withDensity_rnDeriv_eq _ _ hac
  let t : α → ℝ≥0∞ := fun x ↦ ∫⁻ y, A.indicator F (x, y) ∂q
  have hAF : Measurable (A.indicator F) := hFm.indicator hA
  have htm : Measurable t := hAF.lintegral_prod_right'
  have hsec : ∀ x, MeasurableSet {y | (x, y) ∈ A} := fun x ↦ measurable_prodMk_left hA
  have ht : ∫⁻ x, t x ∂μ = J A := by
    rw [← lintegral_prod _ hAF.aemeasurable, lintegral_indicator hA, ← withDensity_apply _ hA, hJ]
  -- the probability of the fan under the system
  have ht1 : ∀ᵐ x ∂μ, t x ≤ 1 := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite htm fun s hs _ ↦ ?_
    have h1 : ∫⁻ x in s, t x ∂μ ≤ ∫⁻ x in s, ∫⁻ y, F (x, y) ∂q ∂μ :=
      lintegral_mono fun x ↦ lintegral_mono fun y ↦ Set.indicator_le_self _ _ _
    refine h1.trans ?_
    have h2 : ∫⁻ x in s, ∫⁻ y, F (x, y) ∂q ∂μ = J (s ×ˢ Set.univ) := by
      rw [← hJ, withDensity_apply _ (hs.prod .univ), ← Measure.prod_restrict,
        Measure.restrict_univ, lintegral_prod _ hFm.aemeasurable]
    rw [h2, setLIntegral_const, one_mul, hμ, Measure.fst_apply hs, Set.prod_univ]
  have hlt : ∀ᵐ x ∂μ, ∀ᵐ y ∂q, F (x, y) < ⊤ :=
    Measure.ae_ae_of_ae_prod (Measure.rnDeriv_lt_top J (μ.prod q))
  have hta : ∀ᵐ x ∂μ, t x ≤ ENNReal.ofReal (exp a) * q {y | (x, y) ∈ A} := by
    filter_upwards [hlt] with x hx
    calc t x ≤ ∫⁻ y, {y | (x, y) ∈ A}.indicator (fun _ ↦ ENNReal.ofReal (exp a)) y ∂q := by
          refine lintegral_mono_ae ?_
          filter_upwards [hx] with y hy
          by_cases hxy : (x, y) ∈ A
          · rw [Set.indicator_of_mem hxy, Set.indicator_of_mem (by exact hxy)]
            have h1 := ha _ hxy
            rw [llr, ← hF] at h1
            rcases eq_or_ne (F (x, y)) 0 with h0 | h0
            · rw [h0]; exact zero_le
            · rw [ENNReal.le_ofReal_iff_toReal_le hy.ne (exp_pos a).le]
              exact (log_le_iff_le_exp (ENNReal.toReal_pos h0 hy.ne)).1 h1
          · rw [Set.indicator_of_notMem hxy]; exact zero_le
      _ = _ := by rw [lintegral_indicator_const (hsec x)]
  -- the average over the choices of the points
  let Q : Measure (Fin M → β) := Measure.pi fun _ ↦ q
  let D : Set ((Fin M → β) × α) := {p | ∀ m, (p.2, p.1 m) ∉ A}
  have hD : MeasurableSet D := by
    simp only [D, Set.ofPred_forall]
    refine MeasurableSet.iInter fun m ↦ ?_
    have h1 : Measurable fun p : (Fin M → β) × α ↦ (p.2, p.1 m) := by fun_prop
    exact (h1 hA).compl
  have hfub : ∫⁻ c, μ {x | ∀ m, (x, c m) ∉ A} ∂Q =
      ∫⁻ x, q {y | (x, y) ∉ A} ^ M ∂μ := by
    have h1 : (Q.prod μ) D = ∫⁻ c, μ {x | ∀ m, (x, c m) ∉ A} ∂Q := Measure.prod_apply hD
    rw [← h1, Measure.prod_apply_symm hD]
    refine lintegral_congr fun x ↦ ?_
    have h2 : (fun c ↦ (c, x)) ⁻¹' D = Set.univ.pi fun _ ↦ {y | (x, y) ∉ A} := by
      ext c; simp [D]
    rw [h2, Measure.pi_pi]
    simp
  have havg : ∫⁻ x, q {y | (x, y) ∉ A} ^ M ∂μ ≤
      ENNReal.ofReal (J.real Aᶜ + exp (-(M * exp (-a)))) := by
    have hτi : Integrable (fun x ↦ (t x).toReal) μ :=
      integrable_toReal_of_lintegral_ne_top htm.aemeasurable (by rw [ht]; exact measure_ne_top _ _)
    have hτ : ∫ x, (t x).toReal ∂μ = J.real A := by
      rw [integral_toReal htm.aemeasurable (ht1.mono fun x hx ↦ hx.trans_lt ENNReal.one_lt_top),
        ht, measureReal_def]
    have h1 : J.real Aᶜ + exp (-(M * exp (-a))) =
        ∫ x, (1 - (t x).toReal + exp (-(M * exp (-a)))) ∂μ := by
      rw [integral_add (f := fun x ↦ 1 - (t x).toReal) ((integrable_const _).sub hτi)
        (integrable_const _), integral_sub (integrable_const _) hτi, hτ,
        probReal_compl_eq_one_sub hA]
      simp
    have h0 : ∀ᵐ x ∂μ, 0 ≤ 1 - (t x).toReal + exp (-(M * exp (-a))) := by
      filter_upwards [ht1] with x hx
      have := ENNReal.toReal_mono ENNReal.one_ne_top hx
      rw [ENNReal.toReal_one] at this
      linarith [exp_pos (-(M * exp (-a)))]
    have hi : Integrable (fun x ↦ 1 - (t x).toReal + exp (-(M * exp (-a)))) μ :=
      ((integrable_const _).sub hτi).add (integrable_const _)
    rw [h1, ofReal_integral_eq_lintegral_ofReal hi h0]
    refine lintegral_mono_ae ?_
    filter_upwards [ht1, hta] with x hx hxa
    have hx' : (t x).toReal ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top hx
      rwa [ENNReal.toReal_one] at this
    have hxa' : (t x).toReal ≤ exp a * q.real {y | (x, y) ∈ A} := by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (measure_ne_top _ _)) hxa
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos a).le] at this
    have h2 : exp (-a) * (t x).toReal ≤ q.real {y | (x, y) ∈ A} := by
      rw [exp_neg, inv_mul_le_iff₀ (exp_pos a)]; exact hxa'
    have h3 := one_sub_pow_le ENNReal.toReal_nonneg hx' measureReal_le_one h2 M
    have h4 : q.real {y | (x, y) ∉ A} = 1 - q.real {y | (x, y) ∈ A} :=
      probReal_compl_eq_one_sub (hsec x)
    rw [← ofReal_measureReal, ← ENNReal.ofReal_pow measureReal_nonneg, h4]
    exact ENNReal.ofReal_le_ofReal h3
  have hDm : Measurable fun c : Fin M → β ↦ μ {x | ∀ m, (x, c m) ∉ A} :=
    measurable_measure_prodMk_left hD
  obtain ⟨c, hc⟩ := exists_le_lintegral (μ := Q) hDm.aemeasurable
  refine ⟨c, ENNReal.toReal_le_of_le_ofReal (by positivity) ?_⟩
  exact hc.trans (hfub.le.trans havg)

/-- **The information density, by comparison with any law of the recovered messages.** If the joint
law `J` of `(x, y)` is at most `δ + e^t (μ × q)` on every event, for the law `μ` of `x` and some law
`q`, then the information density of `J`, whose reference is the product of its own marginals,
exceeds `t + 2s` with a probability at most `δ + 2 e^{-s}`.

Proof: outside an event of `y` of probability at most `e^{-s}`, `q` is at most `e^s` times the law
of `y` (Hahn decomposition), and the event that the density exceeds `e^{t + 2s}` has a probability
at most `e^{-(t + 2s)}` for the product of the marginals. -/
theorem measureReal_lt_llr_le (J : Measure (α × β)) [IsProbabilityMeasure J] (q : Measure β)
    [IsProbabilityMeasure q] (hac : J ≪ J.fst.prod J.snd) {δ t s : ℝ} (hδ : 0 ≤ δ) (ht : 0 ≤ t)
    (hs : 0 ≤ s) (h : ∀ D, MeasurableSet D →
      J D ≤ ENNReal.ofReal δ + ENNReal.ofReal (exp t) * (J.fst.prod q) D) :
    J.real {z | t + 2 * s < llr J (J.fst.prod J.snd) z} ≤ δ + 2 * exp (-s) := by
  set μ := J.fst with hμ
  set p := J.snd with hp
  set F := J.rnDeriv (μ.prod p) with hF
  have hFm : Measurable F := Measure.measurable_rnDeriv _ _
  have hJ : (μ.prod p).withDensity F = J := Measure.withDensity_rnDeriv_eq _ _ hac
  let D : Set (α × β) := {z | t + 2 * s < llr J (μ.prod p) z}
  have hD : MeasurableSet D := measurableSet_lt measurable_const (measurable_llr _ _)
  -- the probability of the event for the product of the marginals
  have h1 : ENNReal.ofReal (exp (t + 2 * s)) * (μ.prod p) D ≤ 1 := by
    calc ENNReal.ofReal (exp (t + 2 * s)) * (μ.prod p) D
        = ∫⁻ _ in D, ENNReal.ofReal (exp (t + 2 * s)) ∂(μ.prod p) := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ z in D, F z ∂(μ.prod p) := by
          refine setLIntegral_mono hFm fun z hz ↦ ?_
          have hz' : t + 2 * s < log (F z).toReal := hz
          have h0 : 0 < (F z).toReal := by
            refine ENNReal.toReal_nonneg.lt_of_ne fun h0 ↦ ?_
            rw [← h0, log_zero] at hz'
            linarith
          exact ENNReal.ofReal_le_of_le_toReal ((lt_log_iff_exp_lt h0).1 hz').le
      _ = J D := by rw [← withDensity_apply _ hD, hJ]
      _ ≤ 1 := prob_le_one
  let es : NNReal := ⟨exp s, (exp_pos s).le⟩
  have hes : (es : ℝ≥0∞) = ENNReal.ofReal (exp s) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (exp_pos s).le]; rfl
  have hsm : ∀ B, (es • p) B = ENNReal.ofReal (exp s) * p B := fun B ↦ by rw [← hes]; rfl
  obtain ⟨S, hS, hS1, hS2⟩ := hahn_decomposition (es • p) q
  have h2 : J (Prod.snd ⁻¹' Sᶜ) ≤ ENNReal.ofReal (exp (-s)) := by
    have h3 := (hS2 Sᶜ hS.compl subset_rfl).trans prob_le_one
    rw [hsm] at h3
    rw [← Measure.snd_apply hS.compl, exp_neg, ENNReal.ofReal_inv_of_pos (exp_pos s),
      ENNReal.le_inv_iff_mul_le, mul_comm]
    exact h3
  let D' : Set (α × β) := D ∩ Prod.snd ⁻¹' S
  have hD' : MeasurableSet D' := hD.inter (measurable_snd hS)
  have h3 : (μ.prod q) D' ≤ ENNReal.ofReal (exp s) * (μ.prod p) D := by
    calc (μ.prod q) D' ≤ ENNReal.ofReal (exp s) * (μ.prod p) D' := by
          rw [Measure.prod_apply hD', Measure.prod_apply hD', ← lintegral_const_mul' _ _
            ENNReal.ofReal_ne_top]
          refine lintegral_mono fun x ↦ ?_
          have h4 := hS1 _ (measurable_prodMk_left (x := x) hD') fun y hy ↦ hy.2
          rwa [hsm] at h4
      _ ≤ _ := by gcongr; exact Set.inter_subset_left
  have h4 : ENNReal.ofReal (exp t) * (μ.prod q) D' ≤ ENNReal.ofReal (exp (-s)) := by
    calc ENNReal.ofReal (exp t) * (μ.prod q) D'
        ≤ ENNReal.ofReal (exp t) * (ENNReal.ofReal (exp s) * (μ.prod p) D) := by gcongr
      _ = ENNReal.ofReal (exp (-s)) * (ENNReal.ofReal (exp (t + 2 * s)) * (μ.prod p) D) := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le,
            ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← exp_add]
          congr 3; ring
      _ ≤ ENNReal.ofReal (exp (-s)) * 1 := by gcongr
      _ = _ := mul_one _
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc J D ≤ J (D' ∪ Prod.snd ⁻¹' Sᶜ) := measure_mono fun z hz ↦ by
        by_cases hzS : z.2 ∈ S
        · exact Or.inl ⟨hz, hzS⟩
        · exact Or.inr hzS
    _ ≤ J D' + J (Prod.snd ⁻¹' Sᶜ) := measure_union_le _ _
    _ ≤ (ENNReal.ofReal δ + ENNReal.ofReal (exp (-s))) + ENNReal.ofReal (exp (-s)) :=
        add_le_add ((h D' hD').trans (add_le_add_right h4 _)) h2
    _ = ENNReal.ofReal (δ + 2 * exp (-s)) := by
        rw [← ENNReal.ofReal_add hδ (exp_pos _).le,
          ← ENNReal.ofReal_add (add_nonneg hδ (exp_pos _).le) (exp_pos _).le]
        congr 1; ring

end Covering

/-- Given finitely many measurable sets `A m`, each point is assigned measurably the number of a set
that contains it, and one more number when there is none. -/
theorem exists_measurable_encoder {X : Type*} [MeasurableSpace X] {M : ℕ} (A : Fin M → Set X)
    (hA : ∀ m, MeasurableSet (A m)) :
    ∃ f : X → Fin (M + 1), Measurable f ∧ ∀ x,
      (∃ m : Fin M, f x = m.castSucc ∧ x ∈ A m) ∨ (f x = Fin.last M ∧ ∀ m, x ∉ A m) := by
  classical
  let p : X → ℕ → Prop := fun x k ↦ (∃ h : k < M, x ∈ A ⟨k, h⟩) ∨ k = M
  have hp : ∀ x, ∃ k, p x k := fun x ↦ ⟨M, Or.inr rfl⟩
  have hm : ∀ k, MeasurableSet {x | p x k} := fun k ↦ by
    by_cases hk : k < M
    · have e : {x | p x k} = A ⟨k, hk⟩ := by ext x; simp [p, hk, hk.ne]
      rw [e]; exact hA _
    · by_cases hk' : k = M
      · have e : {x | p x k} = Set.univ := by ext x; simp [p, hk']
        rw [e]; exact .univ
      · have e : {x | p x k} = ∅ := by ext x; simp [p, hk, hk']
        rw [e]; exact .empty
  have hle : ∀ x, Nat.find (hp x) ≤ M := fun x ↦ Nat.find_min' (hp x) (Or.inr rfl)
  refine ⟨fun x ↦ Fin.ofNat (M + 1) (Nat.find (hp x)),
    (measurable_of_countable fun n : ℕ ↦ Fin.ofNat (M + 1) n).comp (measurable_find hp hm),
    fun x ↦ ?_⟩
  have hv : ((Fin.ofNat (M + 1) (Nat.find (hp x)) : Fin (M + 1)) : ℕ) = Nat.find (hp x) :=
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hle x))
  rcases (hle x).lt_or_eq with h | h
  · refine Or.inl ⟨⟨_, h⟩, Fin.ext (by simpa using hv), ?_⟩
    rcases Nat.find_spec (hp x) with ⟨_, h2⟩ | h2
    · exact h2
    · exact absurd h2 h.ne
  · refine Or.inr ⟨Fin.ext (by rw [hv, h]; simp), fun m hmx ↦ ?_⟩
    have h1 : Nat.find (hp x) ≤ m := Nat.find_min' (hp x) (Or.inl ⟨m.isLt, hmx⟩)
    rw [h] at h1
    exact absurd m.isLt (not_lt.2 h1)

/-- The logarithm of the density of a law `P` with respect to a law `Q` is at most `t` with a
`P`-probability at most `e^t`. -/
private theorem measureReal_llr_le {γ : Type*} [MeasurableSpace γ] {P Q : Measure γ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hac : P ≪ Q) (t : ℝ) :
    P.real {z | llr P Q z ≤ t} ≤ exp t := by
  refine ENNReal.toReal_le_of_le_ofReal (exp_pos _).le ?_
  calc P {z | llr P Q z ≤ t} = ∫⁻ z in {z | llr P Q z ≤ t}, P.rnDeriv Q z ∂Q :=
        (Measure.setLIntegral_rnDeriv hac _).symm
    _ ≤ ∫⁻ _ in {z | llr P Q z ≤ t}, ENNReal.ofReal (exp t) ∂Q := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae (Measure.rnDeriv_lt_top P Q),
          ae_restrict_mem (measurableSet_le (measurable_llr P Q) measurable_const)] with z hz hzL
        rcases eq_or_ne (P.rnDeriv Q z) 0 with h0 | h0
        · rw [h0]; exact bot_le
        · have hpos := ENNReal.toReal_pos h0 hz.ne
          rw [← ENNReal.ofReal_toReal hz.ne]
          exact ENNReal.ofReal_le_ofReal ((log_le_iff_le_exp hpos).1 hzL)
    _ ≤ ENNReal.ofReal (exp t) := by
        rw [setLIntegral_const]
        exact mul_le_of_le_one_right' prob_le_one

/-- If, for every `ε > 0` and long durations `τ`, the logarithm of some density of a law with
respect to another is at most `(R + ε) τ` up to a probability `ε`, then `R ≥ 0`. -/
private theorem nonneg_of_eventually_llr {ι : Type*} {l : Filter ι} [l.NeBot] {τ : ι → ℝ}
    (hτ : Tendsto τ l atTop) {γ : ι → Type*} [∀ i, MeasurableSpace (γ i)] {R : ℝ}
    (h : ∀ ε > 0, ∀ᶠ i in l, ∃ P Q : Measure (γ i), IsProbabilityMeasure P ∧
      IsProbabilityMeasure Q ∧ P ≪ Q ∧ P.real {z | (R + ε) * τ i < llr P Q z} ≤ ε) : 0 ≤ R := by
  by_contra! hR
  set ε := min (1 / 4) (-R / 2) with hε
  have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
  have hlim : Tendsto (fun i ↦ exp (R / 2 * τ i)) l (𝓝 0) :=
    tendsto_exp_atBot.comp (hτ.const_mul_atTop_of_neg (by linarith))
  obtain ⟨i, ⟨P, Q, hP, hQ, hac, h1⟩, h2, h3⟩ := ((h ε hε0).and
    ((hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and
      (hτ.eventually_ge_atTop 0))).exists
  have h4 : P.real {z | llr P Q z ≤ (R + ε) * τ i} ≤ 1 / 4 :=
    (measureReal_llr_le hac _).trans ((exp_le_exp.2 (mul_le_mul_of_nonneg_right
      (by linarith [min_le_right (1 / 4) (-R / 2)]) h3)).trans h2)
  have h5 := measureReal_add_measureReal_compl (μ := P) (s := {z | llr P Q z ≤ (R + ε) * τ i})
    (measurableSet_le (measurable_llr _ _) measurable_const)
  have h6 : {z | llr P Q z ≤ (R + ε) * τ i}ᶜ = {z | (R + ε) * τ i < llr P Q z} := by
    ext z; simp
  rw [h6, probReal_univ] at h5
  linarith [min_le_left (1 / 4) (-R / 2)]

/-- **The coding theorem for concentrated systems.** Let `μ i` be sources with nonnegative
evaluations `ρ i`, along a filter on which the durations `τ i` tend to infinity. Suppose that, for
every `ε > 0`, there are eventually systems of transmission `κ` whose information density exceeds
`(R + ε) τ`, and whose evaluation exceeds `v + ε`, with probabilities at most `ε`, and whose
recovered messages are in the set `S i` up to a probability at most `ε`; and that there are
reference messages `y₀ i` of `S i` whose evaluation is integrable, with a small integral over the
sets of messages of small probability, uniformly in `i`. (The information density is at most `-a`
with a probability at most `e^{-a}`, so that `R ≥ 0`.) Then for every `C > R` and `δ > 0` there
are eventually codes into at most `exp (C τ)` numbers, with recovered messages in `S i`, whose
evaluation is at most `v + δ`.

Proof: about `exp ((R + 2ε) τ)` points are drawn from the law of the recovered messages. The fan of
a point `y` is the set of the messages `x` for which the information density of `(x, y)` is at most
`(R + ε) τ` and the evaluation at most `v + ε`; by `exists_points_uncovered_le_of_llr_le` some
choice of the points covers almost all the messages. The others are recovered as the reference
message. -/
theorem eventually_exists_sourceCode_of_concentrated {ι : Type*} {l : Filter ι} {τ : ι → ℝ}
    (hτ : Tendsto τ l atTop) {α β : ι → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSpace (β i)] {μ : (i : ι) → Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)]
    {ρ : (i : ι) → α i → β i → ℝ} (hρ : ∀ i, Measurable (Function.uncurry (ρ i)))
    (hρ₀ : ∀ i x y, 0 ≤ ρ i x y) {S : (i : ι) → Set (β i)} (hS : ∀ i, MeasurableSet (S i))
    {y₀ : (i : ι) → β i} (hy₀S : ∀ i, y₀ i ∈ S i)
    (href : ∀ᶠ i in l, Integrable (fun x ↦ ρ i x (y₀ i)) (μ i))
    (hui : ∀ ε > 0, ∃ ξ > 0, ∀ᶠ i in l, ∀ U : Set (α i), MeasurableSet U → (μ i).real U ≤ ξ →
      ∫ x in U, ρ i x (y₀ i) ∂(μ i) ≤ ε) {R v C : ℝ}
    (hsys : ∀ ε > 0, ∀ᶠ i in l, ∃ κ : Kernel (α i) (β i), IsMarkovKernel κ ∧
      μ i ⊗ₘ κ ≪ (μ i).prod (κ ∘ₘ μ i) ∧ (μ i ⊗ₘ κ).real {z | z.2 ∉ S i} ≤ ε ∧
      (μ i ⊗ₘ κ).real {z | (R + ε) * τ i < llr (μ i ⊗ₘ κ) ((μ i).prod (κ ∘ₘ μ i)) z} ≤ ε ∧
      (μ i ⊗ₘ κ).real {z | v + ε < ρ i z.1 z.2} ≤ ε)
    (hRC : R < C) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, ∃ (M : ℕ) (f : α i → Fin M) (g : Fin M → β i),
      (M : ℝ) ≤ exp (C * τ i) ∧ Measurable f ∧ (∀ m, g m ∈ S i) ∧
      Integrable (fun x ↦ ρ i x (g (f x))) (μ i) ∧ ∫ x, ρ i x (g (f x)) ∂(μ i) ≤ v + δ := by
  classical
  rcases l.eq_or_neBot with rfl | _
  · exact eventually_bot
  have hR : 0 ≤ R := nonneg_of_eventually_llr hτ fun ε hε ↦ by
    filter_upwards [hsys ε hε] with i hi
    obtain ⟨κ, hκ, hac, -, h, -⟩ := hi
    have : IsProbabilityMeasure (κ ∘ₘ μ i) := by
      rw [← Measure.snd_compProd]; infer_instance
    exact ⟨_, _, inferInstance, inferInstance, hac, h⟩
  obtain ⟨ξ, hξ, hUI⟩ := hui (δ / 4) (by positivity)
  -- the rate of the points
  set R' := (R + C) / 2 with hR'
  have hR'0 : 0 < R' := by linarith
  have hR'C : R' < C := by linarith
  obtain ⟨ε, hε, hεδ, hεξ, hεC, hε1⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ / 4 ∧ 4 * ε ≤ ξ ∧ R + 2 * ε ≤ R' ∧
      ε < 1 := by
    have h : 0 < C - R := by linarith
    refine ⟨min (min (δ / 4) (1 / 2)) (min (ξ / 4) ((C - R) / 4)), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), ?_, ?_, ?_⟩
    · linarith [(min_le_right (min (δ / 4) (1 / 2)) _).trans (min_le_left (ξ / 4) ((C - R) / 4))]
    · linarith [(min_le_right (min (δ / 4) (1 / 2)) _).trans (min_le_right (ξ / 4) ((C - R) / 4))]
    · linarith [(min_le_left _ (min (ξ / 4) ((C - R) / 4))).trans (min_le_right (δ / 4) (1 / 2))]
  -- the number of points is large enough, and not too large
  have hlim1 : ∀ᶠ i in l, exp (-(exp (ε * τ i) - 1)) ≤ ε := by
    have h1 : Tendsto (fun i ↦ exp (-(exp (ε * τ i) - 1))) l (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_atTop_add_const_right _ _
        (tendsto_exp_atTop.comp (hτ.const_mul_atTop hε)))
    exact h1.eventually (ge_mem_nhds hε)
  have hlim2 : ∀ᶠ i in l, log 2 ≤ (C - R') * τ i :=
    (hτ.const_mul_atTop (by linarith)).eventually_ge_atTop _
  filter_upwards [hsys ε hε, href, hUI, hlim1, hlim2, hτ.eventually_ge_atTop 0] with i hκ hint
    hU h1 h2 hτ0
  obtain ⟨κ, hκM, hac, hκS, hκI, hκv⟩ := hκ
  have hfst : (μ i ⊗ₘ κ).fst = μ i := Measure.fst_compProd _ _
  have hprob : IsProbabilityMeasure (κ ∘ₘ μ i) := by
    rw [← Measure.snd_compProd]; infer_instance
  set J := μ i ⊗ₘ κ with hJ
  have hv0 : 0 ≤ v + ε := by
    by_contra! h
    have h3 : {z : α i × β i | v + ε < ρ i z.1 z.2} = Set.univ :=
      Set.eq_univ_of_forall fun z ↦ h.trans_le (hρ₀ i _ _)
    rw [h3, probReal_univ] at hκv
    linarith
  let L : Set (α i × β i) := {z | llr J ((μ i).prod (κ ∘ₘ μ i)) z ≤ (R + ε) * τ i}
  let E : Set (α i × β i) := {z | ρ i z.1 z.2 ≤ v + ε}
  let A : Set (α i × β i) := (L ∩ E) ∩ Prod.snd ⁻¹' S i
  have hL : MeasurableSet L := measurableSet_le (measurable_llr _ _) measurable_const
  have hE : MeasurableSet E := measurableSet_le (hρ i) measurable_const
  have hA : MeasurableSet A := (hL.inter hE).inter (measurable_snd (hS i))
  have hAc : J.real Aᶜ ≤ 3 * ε := by
    have h3 : Aᶜ ⊆ ({z | (R + ε) * τ i < llr J ((μ i).prod (κ ∘ₘ μ i)) z} ∪
        {z | v + ε < ρ i z.1 z.2}) ∪ {z | z.2 ∉ S i} := fun z hz ↦ by
      by_contra h
      simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_lt, not_not] at h
      exact hz ⟨h.1, h.2⟩
    have h4 := (measureReal_mono (μ := J) h3).trans (measureReal_union_le _ _)
    have h5 := measureReal_union_le (μ := J)
      {z | (R + ε) * τ i < llr J ((μ i).prod (κ ∘ₘ μ i)) z} {z | v + ε < ρ i z.1 z.2}
    linarith
  -- the points, and the messages in none of the fans
  let M := ⌊exp (R' * τ i)⌋₊
  obtain ⟨c, hc⟩ := exists_points_uncovered_le_of_llr_le J (κ ∘ₘ μ i) (by rwa [hfst]) hA
    (a := (R + ε) * τ i) (fun z hz ↦ by rw [hfst]; exact hz.1.1) M
  rw [hfst] at hc
  let Fan : Fin M → Set (α i) := fun m ↦ {x | (x, c m) ∈ A}
  have hFan : ∀ m, MeasurableSet (Fan m) := fun m ↦ measurable_prodMk_right hA
  obtain ⟨f, hf, hfs⟩ := exists_measurable_encoder Fan hFan
  let g : Fin (M + 1) → β i := Fin.snoc (α := fun _ ↦ β i) (fun m ↦ if c m ∈ S i then c m else y₀ i)
    (y₀ i)
  let U : Set (α i) := {x | ∀ m, x ∉ Fan m}
  have hUm : MeasurableSet U := by
    have : U = ⋂ m, (Fan m)ᶜ := by ext x; simp [U]
    rw [this]
    exact MeasurableSet.iInter fun m ↦ (hFan m).compl
  have hUξ : (μ i).real U ≤ ξ := by
    have h3 : exp (ε * τ i) - 1 ≤ M * exp (-((R + ε) * τ i)) := by
      have h4 : exp (R' * τ i) - 1 ≤ M := (Nat.sub_one_lt_floor _).le
      have h5 : exp (ε * τ i) ≤ exp (R' * τ i) * exp (-((R + ε) * τ i)) := by
        rw [← exp_add]
        refine exp_le_exp.2 ?_
        nlinarith
      have h6 : exp (-((R + ε) * τ i)) ≤ 1 := by
        rw [exp_le_one_iff]
        have : 0 ≤ (R + ε) * τ i := by positivity
        linarith
      have h7 := mul_le_mul_of_nonneg_right h4 (exp_pos (-((R + ε) * τ i))).le
      linarith
    have h6 : exp (-(M * exp (-((R + ε) * τ i)))) ≤ ε := (exp_le_exp.2 (neg_le_neg h3)).trans h1
    have h7 : (μ i).real U ≤ _ := hc
    linarith
  -- the evaluation for each message
  have hpt : ∀ x, ρ i x (g (f x)) ≤ (v + ε) + U.indicator (fun x ↦ ρ i x (y₀ i)) x := by
    intro x
    rcases hfs x with ⟨m, hm, hxm⟩ | ⟨hl, hxm⟩
    · have hgm : g (f x) = c m := by
        rw [hm]
        refine (Fin.snoc_castSucc (α := fun _ ↦ β i) _ _ _).trans (ite_eq_left ?_)
        exact hxm.2
      have h3 : 0 ≤ U.indicator (fun x ↦ ρ i x (y₀ i)) x :=
        Set.indicator_nonneg (fun _ _ ↦ hρ₀ i _ _) _
      have h4 : ρ i x (c m) ≤ v + ε := hxm.1.2
      rw [hgm]; linarith
    · have hgm : g (f x) = y₀ i := by
        rw [hl]; exact Fin.snoc_last (α := fun _ ↦ β i) _ _
      rw [hgm, Set.indicator_of_mem (show x ∈ U from hxm)]
      linarith
  have hUi : Integrable (U.indicator fun x ↦ ρ i x (y₀ i)) (μ i) := hint.indicator hUm
  have hgm : Measurable fun x ↦ ρ i x (g (f x)) :=
    (hρ i).comp (measurable_id.prodMk ((measurable_of_finite g).comp hf))
  have hi : Integrable (fun x ↦ ρ i x (g (f x))) (μ i) := by
    refine ((integrable_const (v + ε)).add hUi).mono' hgm.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hρ₀ i _ _)]
    exact hpt x
  refine ⟨M + 1, f, g, ?_, hf, fun m ↦ ?_, hi, ?_⟩
  · have h6 : (M : ℝ) ≤ exp (R' * τ i) := Nat.floor_le (exp_pos _).le
    have h7 : 1 ≤ exp (R' * τ i) := one_le_exp (by positivity)
    calc ((M + 1 : ℕ) : ℝ) ≤ 2 * exp (R' * τ i) := by push_cast; linarith
      _ = exp (log 2 + R' * τ i) := by rw [exp_add, exp_log (by norm_num)]
      _ ≤ _ := exp_le_exp.2 (by linarith)
  · induction m using Fin.lastCases with
    | last => simp only [g, Fin.snoc_last]; exact hy₀S i
    | cast m =>
      simp only [g, Fin.snoc_castSucc]
      split_ifs with h
      · exact h
      · exact hy₀S i
  · calc ∫ x, ρ i x (g (f x)) ∂(μ i)
        ≤ ∫ x, ((v + ε) + U.indicator (fun x ↦ ρ i x (y₀ i)) x) ∂(μ i) :=
          integral_mono hi ((integrable_const _).add hUi) hpt
      _ = (v + ε) + ∫ x in U, ρ i x (y₀ i) ∂(μ i) := by
          rw [integral_add (integrable_const _) hUi, integral_indicator hUm]; simp
      _ ≤ v + δ := by linarith [hU U hUm hUξ]

end InformationTheory
