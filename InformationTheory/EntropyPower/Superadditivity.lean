module

public import InformationTheory.EntropyPower.SecondMoment
public import InformationTheory.EntropyPower.Tensorization
public import Mathlib.MeasureTheory.Group.Convolution

/-! # The entropy of a sum of independent vectors: the linear form of the inequality

Let `p`, `q` be densities on `ℝⁿ` with finite entropies and `r` the density of the sum of two
independent vectors with these densities. For `a + b = 1`, `a, b > 0`,
`H(r) ≥ a H(p) + b H(q) - n log (a^{a/2} b^{b/2})`. For the best `a` this is the entropy power
inequality.

The proof is Rioul's transport argument: the vectors are images of Gaussian vectors under
triangular increasing maps, and the Gaussian vectors are rotated. In integrated form it says that
`r(x + y) e(x, y) / (p(x)^a q(y)^b)` has expectation at most `(a^{a/2} b^{b/2})ⁿ`, where `log e` has
expectation `0`; the inequality `t ≤ exp t - 1` gives the statement on entropies.

## Main statements

* `InformationTheory.le_diffEntropy_of_conv_eq`

## References

* O. Rioul, "Yet another proof of the entropy power inequality", IEEE Trans. Inform. Theory 63
  (2017), 3595-3599.
-/

@[expose] public section

open MeasureTheory Real ProbabilityTheory

open scoped ENNReal

namespace InformationTheory

variable {n : ℕ}

private theorem transportExponent_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (u v : ℝ) :
    transportExponent a b u v = √a * √b * (u * v) := by
  unfold transportExponent
  linear_combination (u ^ 2 / 2) * mul_self_sqrt ha + (v ^ 2 / 2) * mul_self_sqrt hb

/-- The exponent of the transport inequality has mean `0` for independent Gaussian vectors. -/
private theorem integrable_and_integral_sum_transportExponent {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ ∑ i, transportExponent a b (z.1 i) (z.2 i))
        ((Measure.pi fun _ ↦ gaussianReal 0 1).prod (Measure.pi fun _ ↦ gaussianReal 0 1)) ∧
      ∫ z : (Fin n → ℝ) × (Fin n → ℝ), ∑ i, transportExponent a b (z.1 i) (z.2 i)
        ∂((Measure.pi fun _ ↦ gaussianReal 0 1).prod (Measure.pi fun _ ↦ gaussianReal 0 1)) =
          0 := by
  have hid : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hi : ∀ i : Fin n, Integrable (fun x : Fin n → ℝ ↦ x i)
      (Measure.pi fun _ ↦ gaussianReal 0 1) := fun i ↦
    (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).integrable_comp_of_integrable hid
  have h0 : ∀ i : Fin n, ∫ x : Fin n → ℝ, x i ∂(Measure.pi fun _ ↦ gaussianReal 0 1) = 0 := by
    intro i
    have h := measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i
    have h1 := integral_map (μ := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
      h.measurable.aemeasurable (f := fun x : ℝ ↦ x) (by fun_prop)
    rw [h.map_eq, integral_id_gaussianReal] at h1
    exact h1.symm
  simp_rw [transportExponent_eq ha hb]
  have h2 : ∀ i : Fin n, Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦
      √a * √b * (z.1 i * z.2 i))
      ((Measure.pi fun _ ↦ gaussianReal 0 1).prod (Measure.pi fun _ ↦ gaussianReal 0 1)) :=
    fun i ↦ ((hi i).mul_prod (hi i)).const_mul _
  refine ⟨integrable_finsetSum _ fun i _ ↦ h2 i, ?_⟩
  rw [integral_finsetSum _ fun i _ ↦ h2 i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_const_mul, integral_prod_mul (fun x : Fin n → ℝ ↦ x i) (fun x : Fin n → ℝ ↦ x i),
    h0, zero_mul, mul_zero]

private theorem ofReal_exp_mul_le {a b r s p q : ℝ} (hab : a + b = 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 < p → 0 < q → 0 < r) :
    ENNReal.ofReal p * ENNReal.ofReal q *
        ENNReal.ofReal (exp (log r + s - a * log p - b * log q)) ≤
      ENNReal.ofReal r * ENNReal.ofReal (exp s) *
        (ENNReal.ofReal p ^ b * ENNReal.ofReal q ^ a) := by
  rcases hp.eq_or_lt with rfl | hp
  · simp
  rcases hq.eq_or_lt with rfl | hq
  · simp
  have hr := hr hp hq
  have h : ∀ {x c d : ℝ}, 0 < x → c + d = 1 → x * exp (-(c * log x)) = x ^ d := by
    intro x c d hx hcd
    rw [rpow_def_of_pos hx]
    conv_lhs => rw [← exp_log hx, ← exp_add]
    rw [log_exp]
    congr 1
    linear_combination (-log x) * hcd
  rw [ENNReal.ofReal_rpow_of_pos hp, ENNReal.ofReal_rpow_of_pos hq, ← ENNReal.ofReal_mul hp.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hr.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine le_of_eq (congrArg _ ?_)
  rw [← h hp hab, ← h hq (by linarith : b + a = 1)]
  have h1 : exp (log r + s - a * log p - b * log q) =
      r * exp s * (exp (-(a * log p)) * exp (-(b * log q))) := by
    nth_rewrite 2 [← exp_log hr]
    rw [← exp_add, ← exp_add, ← exp_add]
    congr 1; ring
  rw [h1]; ring

/-- Jensen's inequality `E L ≤ log E exp L`, from `t ≤ exp t - 1`. -/
theorem integral_le_log_of_lintegral_exp_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {L : α → ℝ} (hL : Integrable L μ) {c : ℝ} (hc : 0 < c)
    (h : ∫⁻ z, ENNReal.ofReal (exp (L z)) ∂μ ≤ ENNReal.ofReal c) : ∫ z, L z ∂μ ≤ log c := by
  have hexpi : Integrable (fun z ↦ exp (L z)) μ := by
    refine ⟨continuous_exp.comp_aestronglyMeasurable hL.1, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun z ↦ (exp_pos _).le)]
    exact h.trans_lt ENNReal.ofReal_lt_top
  have hexpe : ∫ z, exp (L z) ∂μ ≤ c := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun z ↦ (exp_pos _).le)
      hexpi.1]
    exact ENNReal.toReal_le_of_le_ofReal hc.le h
  have h1 : ∫ z, (L z - log c) ∂μ ≤ ∫ z, (c⁻¹ * exp (L z) - 1) ∂μ := by
    refine integral_mono (hL.sub (integrable_const _)) ((hexpi.const_mul _).sub
      (integrable_const _)) fun z ↦ ?_
    have h2 := add_one_le_exp (L z - log c)
    rw [exp_sub, exp_log hc, div_eq_inv_mul] at h2
    simp only
    linarith
  rw [integral_sub hL (integrable_const _), integral_sub (hexpi.const_mul _)
    (integrable_const _), integral_const_mul] at h1
  simp only [integral_const, probReal_univ, one_smul] at h1
  have h4 : c⁻¹ * ∫ z, exp (L z) ∂μ ≤ 1 := by
    rw [inv_mul_le_iff₀ hc, mul_one]; exact hexpe
  linarith

/-- The expectation of `r(x + y) e(x, y) / (p(x)^a q(y)^b)` as a double integral. -/
private theorem lintegral_exp_le {p q r : (Fin n → ℝ) → ℝ} (hpm : Measurable p)
    (hqm : Measurable q) (hrm : Measurable r) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hconv : (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) ∗
      (volume.withDensity fun x ↦ ENNReal.ofReal (q x)) =
        volume.withDensity fun x ↦ ENNReal.ofReal (r x)) {a b : ℝ} (hab : a + b = 1)
    {S S' : (Fin n → ℝ) → (Fin n → ℝ)} (hS : Measurable S)
    (hS' : Measurable S') :
    ∫⁻ z : (Fin n → ℝ) × (Fin n → ℝ), ENNReal.ofReal (exp (log (r (z.1 + z.2)) +
        ∑ i, transportExponent a b (S z.1 i) (S' z.2 i) - a * log (p z.1) - b * log (q z.2)))
        ∂((volume.withDensity fun x ↦ ENNReal.ofReal (p x)).prod
          (volume.withDensity fun x ↦ ENNReal.ofReal (q x))) ≤
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (r (x + y)) *
        ENNReal.ofReal (exp (∑ i, transportExponent a b (S x i) (S' y i))) *
          (ENNReal.ofReal (p x) ^ b * ENNReal.ofReal (q y) ^ a) := by
  have hadd : MeasurePreserving (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ z.1 + z.2)
      ((volume.withDensity fun x ↦ ENNReal.ofReal (p x)).prod
        (volume.withDensity fun x ↦ ENNReal.ofReal (q x)))
      (volume.withDensity fun x ↦ ENNReal.ofReal (r x)) :=
    ⟨by fun_prop, hconv⟩
  have hpr := prod_withDensity (μ := volume) (ν := volume) hpm.ennreal_ofReal hqm.ennreal_ofReal
  rw [hpr] at hadd ⊢
  have hw : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦
      ENNReal.ofReal (p z.1) * ENNReal.ofReal (q z.2) :=
    (hpm.comp measurable_fst).ennreal_ofReal.mul (hqm.comp measurable_snd).ennreal_ofReal
  have hpos : ∀ᵐ z : (Fin n → ℝ) × (Fin n → ℝ) ∂(volume.prod volume),
      0 < p z.1 → 0 < q z.2 → 0 < r (z.1 + z.2) := by
    have h1 := hadd.quasiMeasurePreserving.ae (ae_withDensity_ofReal_pos hrm.aemeasurable)
    rw [ae_withDensity_iff hw] at h1
    filter_upwards [h1] with z hz h2 h3
    exact hz (mul_ne_zero (ENNReal.ofReal_pos.2 h2).ne' (ENNReal.ofReal_pos.2 h3).ne')
  have hsum : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦
      ∑ i, transportExponent a b (S z.1 i) (S' z.2 i) := by
    refine Finset.measurable_sum _ fun i _ ↦ ?_
    exact Measurable.comp (g := fun z : ℝ × ℝ ↦ transportExponent a b z.1 z.2)
      (f := fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ (S z.1 i, S' z.2 i))
      (measurable_transportExponent a b)
      (((measurable_pi_apply i).comp (hS.comp measurable_fst)).prodMk
        ((measurable_pi_apply i).comp (hS'.comp measurable_snd)))
  have hr' : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ r (z.1 + z.2) :=
    hrm.comp (measurable_fst.add measurable_snd)
  have hp' : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ p z.1 := hpm.comp measurable_fst
  have hq' : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ q z.2 := hqm.comp measurable_snd
  have hL : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ ENNReal.ofReal (exp (
      log (r (z.1 + z.2)) + ∑ i, transportExponent a b (S z.1 i) (S' z.2 i) -
        a * log (p z.1) - b * log (q z.2))) :=
    (measurable_exp.comp (((measurable_log.comp hr').add hsum).sub
      ((measurable_log.comp hp').const_mul a) |>.sub
        ((measurable_log.comp hq').const_mul b))).ennreal_ofReal
  have hG : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ ENNReal.ofReal (r (z.1 + z.2)) *
      ENNReal.ofReal (exp (∑ i, transportExponent a b (S z.1 i) (S' z.2 i))) *
        (ENNReal.ofReal (p z.1) ^ b * ENNReal.ofReal (q z.2) ^ a) :=
    (hr'.ennreal_ofReal.mul (measurable_exp.comp hsum).ennreal_ofReal).mul
      ((hp'.ennreal_ofReal.pow_const _).mul (hq'.ennreal_ofReal.pow_const _))
  rw [lintegral_withDensity_eq_lintegral_mul _ hw hL]
  refine le_trans (lintegral_mono_ae ?_) (lintegral_prod _ hG.aemeasurable).le
  filter_upwards [hpos] with z hz
  exact ofReal_exp_mul_le hab (hp _) (hq _) hz

/-- **The linear form of the entropy power inequality** (Rioul 2017). If `r` is the density of the
sum of two independent vectors of densities `p` and `q` on `ℝⁿ`, all with finite entropies, then
`a H(p) + b H(q) - n log (a^{a/2} b^{b/2}) ≤ H(r)` for all `a, b > 0` with `a + b = 1`. -/
theorem le_diffEntropy_of_conv_eq {p q r : (Fin n → ℝ) → ℝ} (hp : IsProbDensity p)
    (hq : IsProbDensity q) (hr : IsProbDensity r) (hpm : Measurable p) (hqm : Measurable q)
    (hrm : Measurable r)
    (hconv : (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) ∗
      (volume.withDensity fun x ↦ ENNReal.ofReal (q x)) =
        volume.withDensity fun x ↦ ENNReal.ofReal (r x))
    (hpint : Integrable fun x ↦ negMulLog (p x)) (hqint : Integrable fun x ↦ negMulLog (q x))
    (hrint : Integrable fun x ↦ negMulLog (r x)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) :
    a * diffEntropy p + b * diffEntropy q - n * log (transportConst a b) ≤ diffEntropy r := by
  set P := volume.withDensity fun x ↦ ENNReal.ofReal (p x) with hP
  set Q := volume.withDensity fun x ↦ ENNReal.ofReal (q x) with hQ
  set R := volume.withDensity fun x ↦ ENNReal.ofReal (r x) with hR
  have hPprob : IsProbabilityMeasure P := hp.isProbabilityMeasure_withDensity
  have hQprob : IsProbabilityMeasure Q := hq.isProbabilityMeasure_withDensity
  have hC : 0 < transportConst a b := by
    unfold transportConst; have := sqrt_pos.2 ha; have := sqrt_pos.2 hb; positivity
  obtain ⟨S, S', hS, hS', hSmap, hSmap', hineq⟩ := exists_transport_pi ha hb hab n
    hpm.ennreal_ofReal hqm.ennreal_ofReal hp.lintegral_ofReal hq.lintegral_ofReal
  -- the logarithms are integrable and their integrals are the entropies
  have hlog : ∀ {f : (Fin n → ℝ) → ℝ}, IsProbDensity f → Measurable f →
      Integrable (fun x ↦ negMulLog (f x)) →
      Integrable (fun x ↦ log (f x)) (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) ∧
      ∫ x, log (f x) ∂(volume.withDensity fun x ↦ ENNReal.ofReal (f x)) = -diffEntropy f := by
    intro f hf hfm hfint
    rw [integrable_withDensity_ofReal_iff hfm.aemeasurable hf.1,
      integral_withDensity_ofReal hfm.aemeasurable hf.1, diffEntropy, ← integral_neg]
    have h : ∀ x, f x * log (f x) = -negMulLog (f x) := fun x ↦ by simp [negMulLog]
    simp_rw [h]
    exact ⟨hfint.neg, trivial⟩
  obtain ⟨hpi, hpe⟩ := hlog hp hpm hpint
  obtain ⟨hqi, hqe⟩ := hlog hq hqm hqint
  obtain ⟨hri, hre⟩ := hlog hr hrm hrint
  have hadd : MeasurePreserving (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ z.1 + z.2) (P.prod Q) R :=
    ⟨by fun_prop, hconv⟩
  have hri' : Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ log (r (z.1 + z.2))) (P.prod Q) :=
    hadd.integrable_comp_of_integrable hri
  have hre' : ∫ z : (Fin n → ℝ) × (Fin n → ℝ), log (r (z.1 + z.2)) ∂(P.prod Q) =
      -diffEntropy r := by
    rw [← hre, ← hR, ← hadd.map_eq, integral_map hadd.measurable.aemeasurable
      (by rw [hadd.map_eq]; exact hri.1)]
  have hpi' : Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ log (p z.1)) (P.prod Q) :=
    hpi.comp_fst Q
  have hqi' : Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ log (q z.2)) (P.prod Q) :=
    hqi.comp_snd P
  have hpe' : ∫ z : (Fin n → ℝ) × (Fin n → ℝ), log (p z.1) ∂(P.prod Q) = -diffEntropy p := by
    rw [integral_fun_fst (fun x ↦ log (p x)), hpe]; simp
  have hqe' : ∫ z : (Fin n → ℝ) × (Fin n → ℝ), log (q z.2) ∂(P.prod Q) = -diffEntropy q := by
    rw [integral_fun_snd (fun x ↦ log (q x)), hqe]; simp
  have hSS : MeasurePreserving (Prod.map S S') (P.prod Q)
      ((Measure.pi fun _ ↦ gaussianReal 0 1).prod (Measure.pi fun _ ↦ gaussianReal 0 1)) :=
    ⟨hS.prodMap hS', by rw [← Measure.map_prod_map _ _ hS hS', hSmap, hSmap']⟩
  obtain ⟨hei, hee⟩ := integrable_and_integral_sum_transportExponent (n := n) ha.le hb.le
  have hei' : Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦
      ∑ i, transportExponent a b (S z.1 i) (S' z.2 i)) (P.prod Q) :=
    hSS.integrable_comp_of_integrable hei
  have hee' : ∫ z : (Fin n → ℝ) × (Fin n → ℝ),
      ∑ i, transportExponent a b (S z.1 i) (S' z.2 i) ∂(P.prod Q) = 0 := by
    rw [← hee, ← hSS.map_eq, integral_map hSS.measurable.aemeasurable
      (by rw [hSS.map_eq]; exact hei.1)]
    rfl
  -- the function whose exponential has a bounded expectation
  let L : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun z ↦ log (r (z.1 + z.2)) +
    ∑ i, transportExponent a b (S z.1 i) (S' z.2 i) - a * log (p z.1) - b * log (q z.2)
  have hLi : Integrable L (P.prod Q) :=
    ((hri'.add hei').sub (hpi'.const_mul a)).sub (hqi'.const_mul b)
  have hLe : ∫ z, L z ∂(P.prod Q) = -diffEntropy r + a * diffEntropy p + b * diffEntropy q := by
    have h1 : ∫ z, L z ∂(P.prod Q) = ∫ z : (Fin n → ℝ) × (Fin n → ℝ), log (r (z.1 + z.2))
        ∂(P.prod Q) + ∫ z : (Fin n → ℝ) × (Fin n → ℝ),
          ∑ i, transportExponent a b (S z.1 i) (S' z.2 i) ∂(P.prod Q) -
        a * ∫ z : (Fin n → ℝ) × (Fin n → ℝ), log (p z.1) ∂(P.prod Q) -
        b * ∫ z : (Fin n → ℝ) × (Fin n → ℝ), log (q z.2) ∂(P.prod Q) := by
      have j1 : Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ log (r (z.1 + z.2)) +
          ∑ i, transportExponent a b (S z.1 i) (S' z.2 i)) (P.prod Q) := hri'.add hei'
      have j2 : Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ log (r (z.1 + z.2)) +
          ∑ i, transportExponent a b (S z.1 i) (S' z.2 i) - a * log (p z.1)) (P.prod Q) :=
        j1.sub (hpi'.const_mul a)
      simp only [L]
      rw [integral_sub j2 (hqi'.const_mul b), integral_sub j1 (hpi'.const_mul a),
        integral_add hri' hei', integral_const_mul, integral_const_mul]
    rw [h1, hre', hee', hpe', hqe']; ring
  have hexp : ∫⁻ z, ENNReal.ofReal (exp (L z)) ∂(P.prod Q) ≤
      ENNReal.ofReal (transportConst a b ^ n) := by
    refine (lintegral_exp_le hpm hqm hrm hp.1 hq.1 hconv hab hS hS').trans ?_
    refine (hineq _ hrm.ennreal_ofReal).trans ?_
    rw [hr.lintegral_ofReal, mul_one, ENNReal.ofReal_pow hC.le]
  have hfin := integral_le_log_of_lintegral_exp_le hLi (pow_pos hC n) hexp
  rw [log_pow] at hfin
  rw [hLe] at hfin
  linarith

end InformationTheory
