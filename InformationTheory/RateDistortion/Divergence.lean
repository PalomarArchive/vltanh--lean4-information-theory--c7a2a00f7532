module

public import InformationTheory.MutualInfo.DataProcessing
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
public import Mathlib.InformationTheory.KullbackLeibler.ChainRule

/-! # The divergence of a joint law from a product measure

For a joint law `P` with first marginal `μ` and a probability measure `r` on the second space,
`D(P ‖ μ × r) = I(P) + D(P_y ‖ r)`: the mutual information is the least of the divergences
`D(P ‖ μ × r)`, attained when `r` is the second marginal. The inequality of Donsker and Varadhan
bounds the average of a function `F` under `P` by `D(P ‖ M) + log ∫ e^F dM`.

## Main statements

* `InformationTheory.absolutelyContinuous_fst_prod_snd`
* `InformationTheory.klDiv_fst_prod_eq_add`, `InformationTheory.mutualInfoMeasure_le_klDiv_prod`
* `InformationTheory.integral_le_klDiv_add_log_integral_exp`: Donsker and Varadhan.
-/

@[expose] public section

open MeasureTheory Real

open scoped ENNReal

namespace InformationTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- A joint law that is absolutely continuous with respect to `P_x × r`, for some measure `r`, is
absolutely continuous with respect to the product of its marginals. -/
theorem absolutelyContinuous_fst_prod_snd {P : Measure (α × β)} [IsFiniteMeasure P]
    {r : Measure β} [SFinite r] (h : P ≪ P.fst.prod r) : P ≪ P.fst.prod P.snd := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
  have hsw : MeasurableSet (Prod.swap ⁻¹' s : Set (β × α)) := measurable_swap hs
  have hm : Measurable fun y ↦ P.fst ((fun x ↦ (x, y)) ⁻¹' s) := measurable_measure_prodMk_right hs
  rw [Measure.prod_apply_symm hs, lintegral_eq_zero_iff hm] at h0
  set T : Set β := {y | P.fst ((fun x ↦ (x, y)) ⁻¹' s) ≠ 0} with hT
  have hTm : MeasurableSet T := (hm (measurableSet_singleton 0)).compl
  have h1 : P (Prod.snd ⁻¹' T) = 0 := by
    rw [← Measure.snd_apply hTm]; exact h0
  have h2 : P (s ∩ Prod.snd ⁻¹' Tᶜ) = 0 := by
    refine h ?_
    have hm' : MeasurableSet (s ∩ (Prod.snd ⁻¹' Tᶜ : Set (α × β))) :=
      hs.inter (measurable_snd hTm.compl)
    rw [Measure.prod_apply_symm hm', lintegral_eq_zero_iff (measurable_measure_prodMk_right hm')]
    refine Filter.Eventually.of_forall fun y ↦ ?_
    by_cases hy : y ∈ T
    · refine measure_mono_null (t := ∅) (fun x hx ↦ ?_) measure_empty
      exact hx.2 hy
    · have hy' : P.fst ((fun x ↦ (x, y)) ⁻¹' s) = 0 := by simpa [hT] using hy
      exact measure_mono_null (fun x hx ↦ hx.1) hy'
  refine measure_mono_null (t := (Prod.snd ⁻¹' T) ∪ (s ∩ Prod.snd ⁻¹' Tᶜ)) (fun z hz ↦ ?_)
    (measure_union_null h1 h2)
  by_cases hy : z.2 ∈ T
  · exact Or.inl hy
  · exact Or.inr ⟨hz, hy⟩

/-- For a joint law `P` with first marginal `P_x` and a probability measure `r`,
`D(P ‖ P_x × r) = I(P) + D(P_y ‖ r)`. -/
theorem klDiv_fst_prod_eq_add (P : Measure (α × β)) [IsProbabilityMeasure P] (r : Measure β)
    [IsProbabilityMeasure r] :
    klDiv P (P.fst.prod r) = mutualInfoMeasure P + klDiv P.snd r := by
  set M := P.fst.prod r with hM
  set N := P.fst.prod P.snd with hN
  have hsnd : M.snd = r := by simp [hM]
  by_cases hrr : P.snd ≪ r
  swap
  · rw [klDiv_of_not_ac hrr, add_top, klDiv_of_not_ac]
    intro h
    exact hrr (hsnd ▸ h.map measurable_snd)
  by_cases hPN : P ≪ N
  swap
  · rw [mutualInfoMeasure, klDiv_of_not_ac hPN, top_add, klDiv_of_not_ac]
    exact fun h ↦ hPN (absolutelyContinuous_fst_prod_snd h)
  have hNM : N ≪ M := Measure.AbsolutelyContinuous.rfl.prod hrr
  have hPM : P ≪ M := hPN.trans hNM
  set g := P.snd.rnDeriv r with hg
  have hgm : Measurable g := Measure.measurable_rnDeriv _ _
  have hNg : N = M.withDensity fun z ↦ g z.2 := by
    rw [hN, hM]
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq _ _ hrr]
    exact prod_withDensity_right hgm
  have hNr : N.rnDeriv M =ᵐ[M] fun z ↦ g z.2 := by
    conv_lhs => rw [hNg]
    exact Measure.rnDeriv_withDensity _ (hgm.comp measurable_snd)
  have hg0 : ∀ᵐ z ∂P, 0 < g z.2 :=
    ae_of_ae_map measurable_snd.aemeasurable (Measure.rnDeriv_pos hrr)
  have hgt : ∀ᵐ z ∂P, g z.2 < ∞ :=
    ae_of_ae_map measurable_snd.aemeasurable (hrr.ae_le (Measure.rnDeriv_lt_top P.snd r))
  have hll : llr P M =ᵐ[P] fun z ↦ llr P N z + llr P.snd r z.2 := by
    filter_upwards [hPM.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := M) hPN), hPM.ae_le hNr, hg0, hgt,
      Measure.rnDeriv_pos hPN, hPN.ae_le (Measure.rnDeriv_lt_top P N)] with z h1 h2 h3 h4 h5 h6
    simp only [llr]
    rw [← h1, Pi.mul_apply, h2, ENNReal.toReal_mul,
      log_mul (ENNReal.toReal_pos h5.ne' h6.ne).ne' (ENNReal.toReal_pos h3.ne' h4.ne).ne']
  have hrm : Measurable (llr P.snd r) := measurable_llr _ _
  have hi : Integrable (fun z ↦ llr P.snd r z.2) P ↔ Integrable (llr P.snd r) P.snd :=
    (integrable_map_measure (μ := P) (f := Prod.snd) hrm.aestronglyMeasurable
      measurable_snd.aemeasurable).symm
  by_cases h2 : Integrable (llr P.snd r) P.snd
  swap
  · rw [klDiv_of_not_integrable h2, add_top, klDiv_of_not_integrable]
    intro h
    have := integrable_llr_map hPM measurable_snd h
    rw [← Measure.snd, ← Measure.snd, hsnd] at this
    exact h2 this
  by_cases h1 : Integrable (llr P N) P
  swap
  · rw [mutualInfoMeasure, klDiv_of_not_integrable h1, top_add, klDiv_of_not_integrable]
    intro h
    refine h1 (((h.congr hll).sub (hi.2 h2)).congr (Filter.Eventually.of_forall fun z ↦ ?_))
    simp
  have h3 : Integrable (llr P M) P := (h1.add (hi.2 h2)).congr hll.symm
  rw [mutualInfoMeasure, klDiv_of_ac_of_integrable hPM h3, klDiv_of_ac_of_integrable hPN h1,
    klDiv_of_ac_of_integrable hrr h2, ← ENNReal.ofReal_add
    (integral_llr_add_sub_measure_univ_nonneg hPN h1)
    (integral_llr_add_sub_measure_univ_nonneg hrr h2)]
  have h4 : ∫ y, llr P.snd r y ∂P.snd = ∫ z, llr P.snd r z.2 ∂P := by
    conv_lhs => rw [Measure.snd]
    exact integral_map measurable_snd.aemeasurable hrm.aestronglyMeasurable
  rw [integral_congr_ae hll, integral_add h1 (hi.2 h2), h4]
  simp

/-- The mutual information of a joint law is at most its divergence from the product of its first
marginal and any probability measure. -/
theorem mutualInfoMeasure_le_klDiv_prod (P : Measure (α × β)) [IsProbabilityMeasure P]
    (r : Measure β) [IsProbabilityMeasure r] :
    mutualInfoMeasure P ≤ klDiv P (P.fst.prod r) := by
  rw [klDiv_fst_prod_eq_add]
  exact le_self_add

/-- **The inequality of Donsker and Varadhan.** For probability measures `P` and `M` of finite
divergence, `∫ F dP ≤ D(P ‖ M) + log ∫ e^F dM`. -/
theorem integral_le_klDiv_add_log_integral_exp {P M : Measure α} [IsProbabilityMeasure P]
    [IsProbabilityMeasure M] (hfin : klDiv P M ≠ ⊤) {F : α → ℝ} (hF : Integrable F P)
    (hexp : Integrable (fun x ↦ exp (F x)) M) :
    ∫ x, F x ∂P ≤ (klDiv P M).toReal + log (∫ x, exp (F x) ∂M) := by
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.1 hfin
  have := isProbabilityMeasure_tilted hexp
  have hac' : P ≪ M.tilted F := hac.trans (absolutelyContinuous_tilted hexp)
  have h1 := integral_llr_tilted_right hac hF hexp hint
  have h2 := integral_llr_add_sub_measure_univ_nonneg hac'
    (integrable_llr_tilted_right hac hF hint hexp)
  rw [toReal_klDiv_of_measure_eq hac (by simp)]
  simp only [probReal_univ, add_sub_cancel_right] at h2
  linarith

end InformationTheory
