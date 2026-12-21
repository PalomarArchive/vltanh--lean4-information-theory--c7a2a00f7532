module

public import InformationTheory.EntropyPower.Transport
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # The transport inequality for densities on `ℝⁿ`

The inequality for two densities on the line extends to `ℝⁿ` by induction on the dimension: the
first coordinates are transported with their conditional densities given the other coordinates.
The iterated map is the triangular (Knothe) transport of each density to the Gaussian measure.

## Main statements

* `InformationTheory.lintegral_pi_succ`: the integral over `ℝⁿ⁺¹`, first coordinate inside.
* `InformationTheory.exists_transport_pi`: the inequality for two densities on `ℝⁿ`.
-/

@[expose] public section

open MeasureTheory Real ProbabilityTheory Set

open scoped ENNReal

namespace InformationTheory

variable {n : ℕ}

theorem lintegral_pi_succ (μ : Measure ℝ) [SigmaFinite μ] {F : (Fin (n + 1) → ℝ) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ x, F x ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ) =
      ∫⁻ x' : Fin n → ℝ, ∫⁻ t, F (Fin.cons t x') ∂μ ∂(Measure.pi fun _ : Fin n ↦ μ) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0).symm
  have hF' : Measurable fun z ↦ F ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm z) :=
    hF.comp h.measurable
  rw [← h.lintegral_comp hF, lintegral_prod_symm _ hF'.aemeasurable]
  refine lintegral_congr fun x' ↦ lintegral_congr fun t ↦ ?_
  have h1 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm (t, x') =
      Fin.cons t x' := by
    simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
  exact congrArg F h1

theorem lintegral_volume_succ {F : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x = ∫⁻ x' : Fin n → ℝ, ∫⁻ t, F (Fin.cons t x') := by
  simp only [volume_pi]
  exact lintegral_pi_succ volume hF

theorem measurable_finCons :
    Measurable fun z : ℝ × (Fin n → ℝ) ↦ (Fin.cons z.1 z.2 : Fin (n + 1) → ℝ) := by
  refine Measurable.of_eval fun i ↦ ?_
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simpa using measurable_fst
  · have h : Measurable fun z : ℝ × (Fin n → ℝ) ↦ z.2 j :=
      (measurable_pi_apply j).comp measurable_snd
    simpa using h

private theorem measurable_comp_finCons {f : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hf : Measurable f)
    (x' : Fin n → ℝ) : Measurable fun t : ℝ ↦ f (Fin.cons t x') :=
  (hf.comp measurable_finCons).comp (measurable_id.prodMk measurable_const)

/-- The density of the last `n` coordinates. -/
private noncomputable def tailDensity (p : (Fin (n + 1) → ℝ) → ℝ≥0∞) (x' : Fin n → ℝ) : ℝ≥0∞ :=
  ∫⁻ t, p (Fin.cons t x')

private theorem measurable_tailDensity {p : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hp : Measurable p) :
    Measurable (tailDensity p) :=
  Measurable.lintegral_prod_left' (f := fun z : ℝ × (Fin n → ℝ) ↦ p (Fin.cons z.1 z.2))
    (hp.comp measurable_finCons)

private theorem lintegral_tailDensity {p : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hp : Measurable p) :
    ∫⁻ x', tailDensity p x' = ∫⁻ x, p x := by
  rw [lintegral_volume_succ hp]; rfl

open Classical in
/-- The conditional density of the first coordinate given the others, Gaussian where the density
of the others is `0` or infinite. -/
private noncomputable def headDensity (p : (Fin (n + 1) → ℝ) → ℝ≥0∞) (z : ℝ × (Fin n → ℝ)) :
    ℝ≥0∞ :=
  if tailDensity p z.2 = 0 ∨ tailDensity p z.2 = ∞ then gaussianPDF 0 1 z.1
  else p (Fin.cons z.1 z.2) * (tailDensity p z.2)⁻¹

private theorem measurable_headDensity {p : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hp : Measurable p) :
    Measurable (headDensity p) := by
  have h : Measurable fun z : ℝ × (Fin n → ℝ) ↦ tailDensity p z.2 :=
    (measurable_tailDensity hp).comp measurable_snd
  refine Measurable.ite ?_ ((measurable_gaussianPDF 0 1).comp measurable_fst)
    ((hp.comp measurable_finCons).mul h.inv)
  exact (h (measurableSet_singleton 0)).union (h (measurableSet_singleton ∞))

private theorem lintegral_headDensity {p : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hp : Measurable p)
    (x' : Fin n → ℝ) : ∫⁻ t, headDensity p (t, x') = 1 := by
  unfold headDensity
  by_cases h : tailDensity p x' = 0 ∨ tailDensity p x' = ∞
  · simp only [h, ite_true]
    exact lintegral_gaussianPDF_eq_one 0 one_ne_zero
  · simp only [h, ite_false]
    push Not at h
    rw [lintegral_mul_const _ (measurable_comp_finCons hp x')]
    exact ENNReal.mul_inv_cancel h.1 h.2

private theorem headDensity_mul_tailDensity {p : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hp : Measurable p)
    (hp1 : ∫⁻ x, p x = 1) :
    ∀ᵐ x' : Fin n → ℝ, tailDensity p x' ≠ ∞ ∧
      ∀ᵐ t, p (Fin.cons t x') = headDensity p (t, x') * tailDensity p x' := by
  filter_upwards [ae_lt_top (measurable_tailDensity hp)
    (by simp [lintegral_tailDensity hp, hp1])] with x' hx'
  refine ⟨hx'.ne, ?_⟩
  by_cases h0 : tailDensity p x' = 0
  · filter_upwards [(lintegral_eq_zero_iff (measurable_comp_finCons hp x')).1 h0] with t ht
    rw [h0, mul_zero]; exact ht
  · refine Filter.Eventually.of_forall fun t ↦ ?_
    simp only [headDensity, h0, hx'.ne, or_self, ite_false]
    rw [mul_assoc, ENNReal.inv_mul_cancel h0 hx'.ne, mul_one]

/-- One step of the triangular transport to the Gaussian measure. -/
private noncomputable def consTransport (p : (Fin (n + 1) → ℝ) → ℝ≥0∞)
    (S : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons (toGaussian (fun t ↦ headDensity p (t, Fin.tail x)) (x 0)) (S (Fin.tail x))

private theorem measurable_consTransport {p : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hp : Measurable p)
    {S : (Fin n → ℝ) → (Fin n → ℝ)} (hS : Measurable S) : Measurable (consTransport p S) := by
  have ht : Measurable fun x : Fin (n + 1) → ℝ ↦ Fin.tail x :=
    Measurable.of_eval fun i ↦ measurable_pi_apply _
  exact measurable_finCons.comp (((measurable_toGaussian (measurable_headDensity hp)).comp
    ((measurable_pi_apply 0).prodMk ht)).prodMk (hS.comp ht))

private theorem map_consTransport {p : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hp : Measurable p)
    (hp1 : ∫⁻ x, p x = 1) {S : (Fin n → ℝ) → (Fin n → ℝ)} (hS : Measurable S)
    (hSmap : (volume.withDensity (tailDensity p)).map S = Measure.pi fun _ ↦ gaussianReal 0 1) :
    (volume.withDensity p).map (consTransport p S) = Measure.pi fun _ ↦ gaussianReal 0 1 := by
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  have hc := measurable_consTransport hp hS
  have hg : Measurable fun v : Fin n → ℝ ↦ ∫⁻ t, f (Fin.cons t v) ∂(gaussianReal 0 1) :=
    Measurable.lintegral_prod_left' (f := fun z : ℝ × (Fin n → ℝ) ↦ f (Fin.cons z.1 z.2))
      (hf.comp measurable_finCons)
  have hfc : Measurable fun x ↦ f (consTransport p S x) := hf.comp hc
  have hgS : Measurable fun x' ↦ ∫⁻ t, f (Fin.cons t (S x')) ∂(gaussianReal 0 1) := hg.comp hS
  rw [lintegral_map hf hc, lintegral_withDensity_eq_lintegral_mul _ hp hfc,
    lintegral_volume_succ (hp.mul hfc), lintegral_pi_succ _ hf, ← hSmap,
    lintegral_map hg hS, lintegral_withDensity_eq_lintegral_mul _ (measurable_tailDensity hp) hgS]
  refine lintegral_congr_ae ?_
  filter_upwards [headDensity_mul_tailDensity hp hp1] with x' ⟨_, hx'⟩
  have hh : Measurable fun t ↦ headDensity p (t, x') :=
    (measurable_headDensity hp).comp (measurable_id.prodMk measurable_const)
  have hf' := measurable_comp_finCons hf (S x')
  have hT := measurable_toGaussian_left hh
  have hfT : Measurable fun t ↦
      f (Fin.cons (toGaussian (fun t ↦ headDensity p (t, x')) t) (S x')) := hf'.comp hT
  calc _ = ∫⁻ t, tailDensity p x' * (headDensity p (t, x') *
        f (Fin.cons (toGaussian (fun t ↦ headDensity p (t, x')) t) (S x'))) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hx'] with t ht
        simp only [Pi.mul_apply, consTransport, Fin.tail_cons, Fin.cons_zero]
        rw [ht]; ring
    _ = tailDensity p x' * ∫⁻ t, headDensity p (t, x') *
        f (Fin.cons (toGaussian (fun t ↦ headDensity p (t, x')) t) (S x')) :=
        lintegral_const_mul _ (hh.mul hfT)
    _ = _ := by
        simp only [Pi.mul_apply]
        rw [← map_toGaussian hh (lintegral_headDensity hp x'), lintegral_map hf' hT,
          lintegral_withDensity_eq_lintegral_mul _ hh hfT]
        rfl

/-- **The transport inequality for two densities on `ℝⁿ`.** For `a + b = 1`, `a, b > 0`, and
probability densities `p`, `q` on `ℝⁿ` there are maps `S`, `S'` that carry their laws to the
standard Gaussian measure, such that for all `r ≥ 0`
`∬ r(x + y) e(S x, S' y) p(x)^b q(y)^a dx dy ≤ (a^{a/2} b^{b/2})ⁿ ∫ r`, with
`e(u, v) = exp (∑ᵢ transportExponent a b uᵢ vᵢ)`. -/
theorem exists_transport_pi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    ∀ (n : ℕ) {p q : (Fin n → ℝ) → ℝ≥0∞}, Measurable p → Measurable q → ∫⁻ x, p x = 1 →
      ∫⁻ x, q x = 1 → ∃ S S' : (Fin n → ℝ) → (Fin n → ℝ), Measurable S ∧ Measurable S' ∧
        (volume.withDensity p).map S = (Measure.pi fun _ ↦ gaussianReal 0 1) ∧
        (volume.withDensity q).map S' = (Measure.pi fun _ ↦ gaussianReal 0 1) ∧
        ∀ r : (Fin n → ℝ) → ℝ≥0∞, Measurable r →
          ∫⁻ x, ∫⁻ y, r (x + y) *
              ENNReal.ofReal (exp (∑ i, transportExponent a b (S x i) (S' y i))) *
                (p x ^ b * q y ^ a) ≤ ENNReal.ofReal (transportConst a b) ^ n * ∫⁻ x, r x := by
  intro n
  induction n with
  | zero =>
    intro p q hp hq hp1 hq1
    have hv : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac default := by
      rw [volume_pi, Measure.pi_of_empty _ default]
    have hγ : (Measure.pi fun _ : Fin 0 ↦ gaussianReal 0 1) = Measure.dirac default :=
      Measure.pi_of_empty _ default
    rw [hv, lintegral_dirac] at hp1 hq1
    have hd : ∀ f : (Fin 0 → ℝ) → ℝ≥0∞, f default = 1 → f = 1 := fun f hf ↦ by
      funext x; rw [Subsingleton.elim x default, hf]; rfl
    refine ⟨id, id, measurable_id, measurable_id, ?_, ?_, fun r _ ↦ ?_⟩
    · rw [Measure.map_id, hd p hp1, withDensity_one, hv, hγ]
    · rw [Measure.map_id, hd q hq1, withDensity_one, hv, hγ]
    · rw [hv, lintegral_dirac, lintegral_dirac, lintegral_dirac, hp1, hq1]
      have h1 : ∀ x : Fin 0 → ℝ, r x = r default := fun x ↦ congrArg r (Subsingleton.elim _ _)
      rw [h1 (default + default)]
      simp
  | succ n ih =>
    intro p q hp hq hp1 hq1
    obtain ⟨S, S', hS, hS', hSmap, hSmap', hSr⟩ := ih (measurable_tailDensity hp)
      (measurable_tailDensity hq) (by rw [lintegral_tailDensity hp, hp1])
      (by rw [lintegral_tailDensity hq, hq1])
    have hcS := measurable_consTransport hp hS
    have hcS' := measurable_consTransport hq hS'
    refine ⟨consTransport p S, consTransport q S', hcS, hcS',
      map_consTransport hp hp1 hS hSmap, map_consTransport hq hq1 hS' hSmap', fun r hr ↦ ?_⟩
    let F : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun z ↦ r (z.1 + z.2) *
      ENNReal.ofReal (exp (∑ i, transportExponent a b (consTransport p S z.1 i)
        (consTransport q S' z.2 i))) * (p z.1 ^ b * q z.2 ^ a)
    have hF : Measurable F := by
      have h1 : Measurable fun z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) ↦
          ∑ i, transportExponent a b (consTransport p S z.1 i) (consTransport q S' z.2 i) := by
        refine Finset.measurable_sum _ fun i _ ↦ ?_
        exact Measurable.comp (g := fun z : ℝ × ℝ ↦ transportExponent a b z.1 z.2)
          (f := fun z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) ↦
            (consTransport p S z.1 i, consTransport q S' z.2 i))
          (measurable_transportExponent a b)
          (((measurable_pi_apply i).comp (hcS.comp measurable_fst)).prodMk
            ((measurable_pi_apply i).comp (hcS'.comp measurable_snd)))
      have h2 : Measurable fun z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) ↦ r (z.1 + z.2) :=
        hr.comp (measurable_fst.add measurable_snd)
      exact (h2.mul (measurable_exp.comp h1).ennreal_ofReal).mul
        (((hp.comp measurable_fst).pow_const _).mul ((hq.comp measurable_snd).pow_const _))
    let R : (Fin n → ℝ) → ℝ≥0∞ := tailDensity r
    have hR : Measurable R := measurable_tailDensity hr
    have hsplit : ∫⁻ x, ∫⁻ y, F (x, y) = ∫⁻ x' : Fin n → ℝ, ∫⁻ y' : Fin n → ℝ, ∫⁻ t, ∫⁻ s,
        F (Fin.cons t x', Fin.cons s y') := by
      rw [lintegral_volume_succ (Measurable.lintegral_prod_right' hF)]
      refine lintegral_congr fun x' ↦ ?_
      have h1 : Measurable fun w : (ℝ × (Fin n → ℝ)) × ℝ ↦
          F (Fin.cons w.1.1 x', Fin.cons w.2 w.1.2) :=
        hF.comp ((measurable_finCons.comp ((measurable_fst.comp measurable_fst).prodMk
          measurable_const)).prodMk (measurable_finCons.comp
            (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
      have h2 : Measurable fun w : ℝ × (Fin n → ℝ) ↦ ∫⁻ s, F (Fin.cons w.1 x', Fin.cons s w.2) :=
        Measurable.lintegral_prod_right' h1
      rw [← lintegral_lintegral_swap
        (f := fun t (y' : Fin n → ℝ) ↦ ∫⁻ s, F (Fin.cons t x', Fin.cons s y')) h2.aemeasurable]
      exact lintegral_congr fun t ↦ lintegral_volume_succ (hF.comp measurable_prodMk_left)
    calc _ = _ := hsplit
      _ ≤ ∫⁻ x' : Fin n → ℝ, ∫⁻ y' : Fin n → ℝ, ENNReal.ofReal (transportConst a b) *
          (R (x' + y') * ENNReal.ofReal (exp (∑ i, transportExponent a b (S x' i) (S' y' i))) *
            (tailDensity p x' ^ b * tailDensity q y' ^ a)) := by
          refine lintegral_mono_ae ?_
          filter_upwards [headDensity_mul_tailDensity hp hp1] with x' ⟨hxt, hx'⟩
          refine lintegral_mono_ae ?_
          filter_upwards [headDensity_mul_tailDensity hq hq1] with y' ⟨hyt, hy'⟩
          have hh : Measurable fun t ↦ headDensity p (t, x') :=
            (measurable_headDensity hp).comp (measurable_id.prodMk measurable_const)
          have hh' : Measurable fun t ↦ headDensity q (t, y') :=
            (measurable_headDensity hq).comp (measurable_id.prodMk measurable_const)
          have h1 := lintegral_lintegral_add_toGaussian_le hh hh' (lintegral_headDensity hp x')
            (lintegral_headDensity hq y') ha hb hab (measurable_comp_finCons hr (x' + y'))
          set c := ENNReal.ofReal (exp (∑ i, transportExponent a b (S x' i) (S' y' i))) *
            (tailDensity p x' ^ b * tailDensity q y' ^ a) with hc
          have hct : c ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
            (ENNReal.rpow_ne_top_of_nonneg hb.le hxt) (ENNReal.rpow_ne_top_of_nonneg ha.le hyt))
          calc _ = ∫⁻ t, ∫⁻ s, c * (r (Fin.cons (t + s) (x' + y')) *
                ENNReal.ofReal (exp (transportExponent a b
                  (toGaussian (fun t ↦ headDensity p (t, x')) t)
                  (toGaussian (fun t ↦ headDensity q (t, y')) s))) *
                (headDensity p (t, x') ^ b * headDensity q (s, y') ^ a)) := by
                refine lintegral_congr_ae ?_
                filter_upwards [hx'] with t ht
                refine lintegral_congr_ae ?_
                filter_upwards [hy'] with s hs
                have h2 : (Fin.cons t x' + Fin.cons s y' : Fin (n + 1) → ℝ) =
                    Fin.cons (t + s) (x' + y') := by
                  funext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
                simp only [F, consTransport, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
                  Fin.tail_cons, h2, ht, hs, hc]
                rw [exp_add, ENNReal.ofReal_mul (exp_pos _).le,
                  ENNReal.mul_rpow_of_nonneg _ _ hb.le,
                  ENNReal.mul_rpow_of_nonneg _ _ ha.le]
                ring
            _ ≤ c * (ENNReal.ofReal (transportConst a b) * R (x' + y')) := by
                simp_rw [lintegral_const_mul' c _ hct]
                exact mul_le_mul' le_rfl h1
            _ = _ := by rw [hc]; ring
      _ = ENNReal.ofReal (transportConst a b) * ∫⁻ x' : Fin n → ℝ, ∫⁻ y' : Fin n → ℝ,
          (R (x' + y') * ENNReal.ofReal (exp (∑ i, transportExponent a b (S x' i) (S' y' i))) *
            (tailDensity p x' ^ b * tailDensity q y' ^ a)) := by
          simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (transportConst a b) *
          (ENNReal.ofReal (transportConst a b) ^ n * ∫⁻ s, R s) := mul_le_mul' le_rfl (hSr R hR)
      _ = _ := by rw [lintegral_tailDensity hr, pow_succ]; ring

end InformationTheory
