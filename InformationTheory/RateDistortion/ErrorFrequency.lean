module

public import InformationTheory.Entropy.Properties
public import InformationTheory.RateDistortion.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Logic.Equiv.Bool
public import Mathlib.Probability.UniformOn

/-! # The rate of fair binary digits for the frequency of errors

Let `x` be a block of `n ≥ 1` independent fair binary digits, and let the recovered block `y` be
evaluated by the frequency of errors `(1/n) #{i | xᵢ ≠ yᵢ}`. The rate, the least mutual information
of the systems whose frequency of errors is exactly `v`, is

* `n log 2` for `v = 0`: the recovered block is `x`;
* `0` for `v = 1/2`: a recovered block that does not depend on `x` has this frequency of errors;
* `n log 2` for `v = 1`: every digit is wrong, and `x` is the complement of the recovered block.

So the rate at a given fidelity is not a monotone function of the evaluation. For the mean square
error it is (`rateAtFidelity_meanSqError_anti`).

## Main statements

* `InformationTheory.mutualInfoMeasure_map_equiv_uniformOn`
* `InformationTheory.rateAtFidelity_hammingDist_zero`,
  `InformationTheory.rateAtFidelity_hammingDist_half`,
  `InformationTheory.rateAtFidelity_hammingDist_one`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter

open scoped ENNReal

namespace InformationTheory

section Uniform

variable {S : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- A message `x` uniformly distributed on a finite set `S` and its image by a bijection have the
mutual information `log |S|`. -/
theorem mutualInfoMeasure_map_equiv_uniformOn (σ : S ≃ S) :
    mutualInfoMeasure ((uniformOn (Set.univ : Set S)).map fun x ↦ (x, σ x)) =
      ENNReal.ofReal (log (Fintype.card S)) := by
  classical
  set μ : Measure S := uniformOn Set.univ with hμ
  have hm : Measurable fun x : S ↦ (x, σ x) := measurable_of_finite _
  have hC : (Fintype.card S : ℝ) ≠ 0 := by simp
  have hμx : ∀ x, μ.real {x} = 1 / Fintype.card S := fun x ↦ by
    rw [measureReal_def, hμ, uniformOn_univ, Measure.count_singleton]
    simp
  have hP : IsProbabilityMeasure (μ.map fun x ↦ (x, σ x)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hp : (fun z ↦ (μ.map fun x ↦ (x, σ x)).real {z}) =
      fun z : S × S ↦ if z.2 = σ z.1 then 1 / (Fintype.card S : ℝ) else 0 := by
    funext z
    rw [map_measureReal_apply hm (measurableSet_singleton z)]
    split_ifs with h
    · rw [← hμx z.1]
      congr 1
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff]
      exact ⟨fun h' ↦ h'.1, fun h' ↦ ⟨h', by rw [h', h]⟩⟩
    · convert! measureReal_empty (μ := μ)
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      exact fun h' h2 ↦ h (by rw [← h2, h'])
  rw [mutualInfoMeasure_eq_mutualInfo, hp]
  congr 1
  have h1 : marginalFst (fun z : S × S ↦ if z.2 = σ z.1 then 1 / (Fintype.card S : ℝ) else 0) =
      fun _ ↦ 1 / (Fintype.card S : ℝ) := by
    funext x
    simp [marginalFst]
  have h2 : ∀ y, marginalFst (swapDist fun z : S × S ↦
      if z.2 = σ z.1 then 1 / (Fintype.card S : ℝ) else 0) y = 1 / (Fintype.card S : ℝ) :=
    fun y ↦ by
      simp only [marginalFst, swapDist, Prod.swap, ← σ.symm_apply_eq (x := y)]
      simp
  rw [mutualInfo, h1, entropy_uniform, condEntropy, sub_eq_self, neg_eq_zero]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  rw [h2, swapDist]
  split_ifs with h
  · rw [div_self (one_div_ne_zero hC), log_one, mul_zero]
  · rw [zero_mul]

/-- For a message uniformly distributed on a finite set `S`, if the systems of fidelity `v` are
those that recover the image of the message by a bijection, the rate for the fidelity `v` is
`log |S|`. -/
private theorem rateAtFidelity_uniformOn_eq (σ : S ≃ S) {ρ : S → S → ℝ} {v : ℝ}
    (hσ : ∀ x, ρ x (σ x) = v)
    (h : ∀ P : Measure (S × S), IsProbabilityMeasure P → ∫ z, ρ z.1 z.2 ∂P = v →
      ∀ᵐ z ∂P, z.2 = σ z.1) :
    rateAtFidelity (uniformOn (Set.univ : Set S)) ρ v = ENNReal.ofReal (log (Fintype.card S)) := by
  set μ : Measure S := uniformOn Set.univ with hμ
  have hm : Measurable fun x : S ↦ (x, σ x) := measurable_of_finite _
  have hσm : Measurable σ := measurable_of_finite _
  rw [← mutualInfoMeasure_map_equiv_uniformOn σ]
  have hP : μ ⊗ₘ Kernel.deterministic σ hσm = μ.map fun x ↦ (x, σ x) :=
    Measure.compProd_deterministic hσm
  apply le_antisymm
  · refine iInf_le_of_le (Kernel.deterministic σ hσm) <| iInf_le_of_le inferInstance <|
      iInf_le_of_le .of_finite <| iInf_le_of_le ?_ (by rw [hP])
    rw [hP, integral_map hm.aemeasurable (measurable_of_finite _).aestronglyMeasurable]
    simp only [hσ, integral_const, probReal_univ, smul_eq_mul, one_mul]
  · refine le_iInf fun κ ↦ le_iInf fun hκ ↦ le_iInf fun hi ↦ le_iInf fun hv ↦ ?_
    have h1 := h (μ ⊗ₘ κ) inferInstance hv
    have h2 : μ ⊗ₘ κ = μ.map fun x ↦ (x, σ x) := by
      calc μ ⊗ₘ κ = (μ ⊗ₘ κ).map id := Measure.map_id.symm
        _ = (μ ⊗ₘ κ).map fun z ↦ (z.1, σ z.1) :=
          Measure.map_congr (h1.mono fun z hz ↦ Prod.ext rfl hz)
        _ = ((μ ⊗ₘ κ).map Prod.fst).map fun x ↦ (x, σ x) :=
          (Measure.map_map hm measurable_fst).symm
        _ = _ := by rw [← Measure.fst, Measure.fst_compProd]
    rw [h2]

end Uniform

variable {n : ℕ}

/-- The complement of a block of binary digits. -/
private def notBlock (n : ℕ) : (Fin n → Bool) ≃ (Fin n → Bool) :=
  Equiv.piCongrRight fun _ ↦ Equiv.boolNot

private theorem hammingDist_notBlock (x y : Fin n → Bool) :
    hammingDist (notBlock n x) y + hammingDist x y = n := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    fun i ↦ notBlock n x i ≠ y i
  rw [Finset.card_univ, Fintype.card_fin] at h
  have h1 : ∀ i, x i ≠ y i ↔ ¬ notBlock n x i ≠ y i := fun i ↦ by
    change x i ≠ y i ↔ ¬ (!x i) ≠ y i
    cases x i <;> cases y i <;> simp
  refine Eq.trans ?_ h
  simp only [hammingDist, h1]

private theorem log_card (n : ℕ) : log (Fintype.card (Fin n → Bool)) = n * log 2 := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  rw [log_pow]

/-- For `n ≥ 1` independent fair binary digits and the frequency of errors `0`, the rate is
`n log 2`, the entropy of the message. -/
theorem rateAtFidelity_hammingDist_zero (hn : 0 < n) :
    rateAtFidelity (uniformOn (Set.univ : Set (Fin n → Bool)))
      (fun x y ↦ (hammingDist x y : ℝ) / n) 0 = ENNReal.ofReal (n * log 2) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [← log_card]
  refine rateAtFidelity_uniformOn_eq (Equiv.refl _) (fun x ↦ by simp) fun P _ hv ↦ ?_
  rw [integral_eq_zero_iff_of_nonneg (fun z ↦ by positivity) .of_finite] at hv
  filter_upwards [hv] with z hz
  have h1 : (hammingDist z.1 z.2 : ℝ) = 0 := by
    simpa [hn'.ne'] using hz
  exact (hammingDist_eq_zero.1 (Nat.cast_eq_zero.1 h1)).symm

/-- For `n ≥ 1` independent fair binary digits and the frequency of errors `1`, the rate is
`n log 2`: the recovered block determines the message, its complement. -/
theorem rateAtFidelity_hammingDist_one (hn : 0 < n) :
    rateAtFidelity (uniformOn (Set.univ : Set (Fin n → Bool)))
      (fun x y ↦ (hammingDist x y : ℝ) / n) 1 = ENNReal.ofReal (n * log 2) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h0 : ∀ x y : Fin n → Bool, (hammingDist x y : ℝ) / n =
      1 - (hammingDist (notBlock n x) y : ℝ) / n := fun x y ↦ by
    have h : ((hammingDist (notBlock n x) y + hammingDist x y : ℕ) : ℝ) = n := by
      rw [hammingDist_notBlock]
    push_cast at h
    field_simp
    linarith
  rw [← log_card]
  have h1 : ∀ x : Fin n → Bool, (hammingDist x (notBlock n x) : ℝ) / n = 1 := fun x ↦ by
    rw [h0, hammingDist_self, Nat.cast_zero, zero_div, sub_zero]
  refine rateAtFidelity_uniformOn_eq (S := Fin n → Bool) (notBlock n)
    (ρ := fun x y ↦ (hammingDist x y : ℝ) / n) (v := 1) h1 fun P _ hv' ↦ ?_
  have he : (fun z : (Fin n → Bool) × (Fin n → Bool) ↦ (hammingDist z.1 z.2 : ℝ) / n) =
      fun z ↦ 1 - (hammingDist (notBlock n z.1) z.2 : ℝ) / n := funext fun z ↦ h0 _ _
  have hv : ∫ z : (Fin n → Bool) × (Fin n → Bool),
      (1 - (hammingDist (notBlock n z.1) z.2 : ℝ) / n) ∂P = 1 := by rw [← he]; exact hv'
  rw [integral_sub (integrable_const _) .of_finite, integral_const, probReal_univ, one_smul,
    sub_eq_self, integral_eq_zero_iff_of_nonneg (fun z ↦ by positivity) .of_finite] at hv
  filter_upwards [hv] with z hz
  have h2 : (hammingDist (notBlock n z.1) z.2 : ℝ) = 0 := by
    simpa [hn'.ne'] using hz
  exact (hammingDist_eq_zero.1 (Nat.cast_eq_zero.1 h2)).symm

/-- For `n ≥ 1` independent fair binary digits and the frequency of errors `1/2`, the rate is `0`: a
fixed recovered block has this frequency of errors. -/
theorem rateAtFidelity_hammingDist_half (hn : 0 < n) :
    rateAtFidelity (uniformOn (Set.univ : Set (Fin n → Bool)))
      (fun x y ↦ (hammingDist x y : ℝ) / n) (1 / 2) = 0 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set μ : Measure (Fin n → Bool) := uniformOn Set.univ with hμ
  have hnm : Measurable (notBlock n) := measurable_of_finite _
  -- the law of the message is that of its complement
  have hinv : μ.map (notBlock n) = μ := by
    refine Measure.ext_of_singleton fun x ↦ ?_
    rw [Measure.map_apply hnm (measurableSet_singleton x), hμ, uniformOn_univ, uniformOn_univ,
      Measure.count_singleton]
    have : notBlock n ⁻¹' {x} = {(notBlock n).symm x} := by
      ext y
      simp [Equiv.eq_symm_apply]
    rw [this, Measure.count_singleton]
  set y₀ : Fin n → Bool := fun _ ↦ false
  have h1 : ∫ x, (hammingDist x y₀ : ℝ) / n ∂μ = 1 / 2 := by
    have h2 : ∫ x, (hammingDist (notBlock n x) y₀ : ℝ) / n ∂μ =
        ∫ x, (hammingDist x y₀ : ℝ) / n ∂μ := by
      conv_rhs => rw [← hinv]
      rw [integral_map hnm.aemeasurable (measurable_of_finite _).aestronglyMeasurable]
    have h3 : ∫ x, ((hammingDist (notBlock n x) y₀ : ℝ) / n + (hammingDist x y₀ : ℝ) / n) ∂μ =
        1 := by
      have h4 : ∀ x : Fin n → Bool,
          (hammingDist (notBlock n x) y₀ : ℝ) / n + (hammingDist x y₀ : ℝ) / n = 1 := fun x ↦ by
        have h : ((hammingDist (notBlock n x) y₀ + hammingDist x y₀ : ℕ) : ℝ) = n := by
          rw [hammingDist_notBlock]
        push_cast at h
        field_simp
        linarith
      simp only [h4, integral_const, probReal_univ, smul_eq_mul, mul_one]
    rw [integral_add .of_finite .of_finite, h2] at h3
    linarith
  refine le_antisymm (iInf_le_of_le (Kernel.const _ (Measure.dirac y₀)) <|
    iInf_le_of_le inferInstance <| iInf_le_of_le .of_finite <| iInf_le_of_le ?_ ?_) zero_le
  · rw [Measure.compProd_const, integral_prod _ .of_finite]
    simpa only [integral_dirac] using h1
  · rw [Measure.compProd_const, mutualInfoMeasure, Measure.fst_prod, Measure.snd_prod, klDiv_self]

end InformationTheory
