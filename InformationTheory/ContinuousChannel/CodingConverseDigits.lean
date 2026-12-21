module

public import InformationTheory.ContinuousChannel.Basic
public import InformationTheory.RateDistortion.Divergence
public import Mathlib.Probability.Kernel.Composition.CompMap
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # The frequency of wrong digits above the capacity

Let `k` binary digits, all `2ᵏ` messages equally likely, be sent through a channel of capacity `C`
under a constraint that the uniform law on the codewords satisfies, and let the receiver estimate
every digit from the received signal. Fano's inequality for the digits bounds the frequency of wrong
digits `e` from below: for every `t`,
`k (log 2 - log (1 + exp (-t)) - t e) ≤ C`.

Proof: if the message were independent of the received signal, the number of wrong digits would be
the number of successes in `k` independent trials of probability `1/2`, whatever the decoder, and
the mean of `exp (-t · number)` would be `((1 + exp (-t)) / 2)ᵏ`. The variational bound of the
divergence compares this with the mean under the joint law, whose divergence from the law of
independence is the information, at most `C` by data processing.

At a rate `R > C` per unit of time the frequency `e` therefore stays above a positive constant.

## Main statements

* `InformationTheory.mul_log_two_sub_le_channelCapacity`: the bound for one block.
* `InformationTheory.exists_pos_le_digitErrors_of_hasCapacityPerTime`: above the capacity per unit
  of time the frequency of wrong digits stays above a positive constant.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal

namespace InformationTheory

/-- The uniform law on the blocks of `k` binary digits. -/
noncomputable def uniformDigits (k : ℕ) : Measure (Fin k → Bool) :=
  (2 ^ k : ℝ≥0∞)⁻¹ • Measure.count

instance (k : ℕ) : IsProbabilityMeasure (uniformDigits k) := by
  refine ⟨?_⟩
  have h : (Measure.count : Measure (Fin k → Bool)) Set.univ = 2 ^ k := by
    rw [Measure.count_apply_finite _ Set.finite_univ]; simp
  rw [uniformDigits, smul_apply, h, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

theorem integral_uniformDigits {k : ℕ} (f : (Fin k → Bool) → ℝ) :
    ∫ m, f m ∂uniformDigits k = (∑ m, f m) / 2 ^ k := by
  rw [uniformDigits, integral_smul_measure, integral_count, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat, div_eq_inv_mul]

section Block

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {k : ℕ}

/-- **Fano's inequality for the digits.** For `k` binary digits sent by the code `c`, whose uniform
law on the codewords satisfies the constraint `S`, and estimated by `g`, and for every `t`,
`k (log 2 - log (1 + exp (-t)))` is at most the capacity plus `t` times the mean number of wrong
digits. -/
theorem mul_log_two_sub_le_channelCapacity (κ : Kernel X Y) [IsMarkovKernel κ]
    {S : Set (Measure X)} {c : (Fin k → Bool) → X} {g : Y → Fin k → Bool} (hg : Measurable g)
    (hS : (uniformDigits k).map c ∈ S) (hcap : channelCapacity κ S ≠ ⊤) (t : ℝ) :
    k * (log 2 - log (1 + exp (-t))) ≤ (channelCapacity κ S).toReal +
      t * ((∑ m, ∑ j, (κ (c m)).real {y | g y j ≠ m j}) / 2 ^ k) := by
  have hc : Measurable c := measurable_of_countable c
  set enc : Kernel (Fin k → Bool) X := Kernel.deterministic c hc with henc
  have hcomp : κ ∘ₖ enc = κ.comap c hc := Kernel.comp_deterministic_eq_comap κ hc
  set P : Measure ((Fin k → Bool) × Y) := uniformDigits k ⊗ₘ (κ ∘ₖ enc) with hP
  have hPfst : P.fst = uniformDigits k := Measure.fst_compProd _ _
  have hIle : mutualInfoMeasure P ≤ channelCapacity κ S := by
    have h1 := mutualInfoMeasure_compProd_comp_le (uniformDigits k) enc κ Kernel.id
    rw [Kernel.id_comp, henc, Measure.deterministic_comp_eq_map] at h1
    exact h1.trans (le_iSup₂ (f := fun μ (_ : μ ∈ S) ↦ mutualInfoMeasure (μ ⊗ₘ κ)) _ hS)
  rw [mutualInfoMeasure, hPfst] at hIle
  have hI : klDiv P ((uniformDigits k).prod P.snd) ≠ ⊤ := ne_top_of_le_ne_top hcap hIle
  -- `-t` for every wrong digit
  set F : (Fin k → Bool) × Y → ℝ := fun z ↦ ∑ j, if g z.2 j ≠ z.1 j then -t else 0 with hF
  have hset : ∀ j : Fin k, MeasurableSet {z : (Fin k → Bool) × Y | g z.2 j ≠ z.1 j} := fun j ↦
    (measurableSet_eq_fun ((measurable_pi_apply j).comp (hg.comp measurable_snd))
      ((measurable_pi_apply j).comp measurable_fst)).compl
  have hFm : Measurable F := Finset.measurable_sum _ fun j _ ↦
    Measurable.ite (hset j) measurable_const measurable_const
  have hFb : ∀ z, |F z| ≤ k * |t| := fun z ↦ by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j : Fin k, |if g z.2 j ≠ z.1 j then -t else 0| ≤ ∑ _j : Fin k, |t| :=
          Finset.sum_le_sum fun j _ ↦ by split_ifs <;> simp
      _ = k * |t| := by simp
  have hFi : Integrable F P := Integrable.of_bound hFm.aestronglyMeasurable (k * |t|)
    (ae_of_all _ hFb)
  have hexpi : Integrable (fun z ↦ exp (F z)) ((uniformDigits k).prod P.snd) :=
    Integrable.of_bound (measurable_exp.comp hFm).aestronglyMeasurable (exp (k * |t|))
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_exp]
        exact exp_le_exp.2 ((le_abs_self _).trans (hFb z)))
  have hmain := integral_le_klDiv_add_log_integral_exp hI hFi hexpi
  -- under the joint law, the mean number of wrong digits
  have h1 : ∫ z, F z ∂P = -t * ((∑ m, ∑ j, (κ (c m)).real {y | g y j ≠ m j}) / 2 ^ k) := by
    rw [hP, Measure.integral_compProd hFi, integral_uniformDigits, ← mul_div_assoc,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hsm : ∀ j : Fin k, MeasurableSet {y | g y j ≠ m j} := fun j ↦
      ((measurable_pi_apply j).comp hg (measurableSet_singleton (m j))).compl
    have e : ∀ (j : Fin k) (y : Y), (if g y j ≠ m j then -t else 0) =
        {y | g y j ≠ m j}.indicator (fun _ ↦ -t) y := fun j y ↦ by
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    rw [hcomp, Kernel.comap_apply]
    simp only [hF, e]
    rw [integral_finsetSum _ fun j _ ↦ (integrable_const _).indicator (hsm j), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_indicator_const _ (hsm j), smul_eq_mul, mul_comm]
  -- under the law of independence, independent trials of probability `1/2`
  have h2 : ∫ z, exp (F z) ∂((uniformDigits k).prod P.snd) = ((1 + exp (-t)) / 2) ^ k := by
    have hsum : ∀ y : Y, ∑ m : Fin k → Bool, exp (F (m, y)) = (1 + exp (-t)) ^ k := fun y ↦ by
      simp only [hF, exp_sum]
      have h := Finset.prod_univ_sum (fun _ : Fin k ↦ (Finset.univ : Finset Bool))
        fun j b ↦ exp (if g y j ≠ b then -t else 0)
      rw [Fintype.piFinset_univ] at h
      rw [← h]
      have hj : ∀ j : Fin k, ∑ b : Bool, exp (if g y j ≠ b then -t else 0) = 1 + exp (-t) :=
        fun j ↦ by cases g y j <;> simp [add_comm]
      rw [Finset.prod_congr rfl fun j _ ↦ hj j]
      simp
    rw [integral_prod_symm _ hexpi]
    simp_rw [integral_uniformDigits, hsum]
    simp [div_pow]
  rw [h1, h2, log_pow, log_div (by positivity) two_ne_zero] at hmain
  have h3 := ENNReal.toReal_mono hcap hIle
  linarith

end Block

section Blocks

variable {κ : (n : ℕ) → Kernel (Fin n → ℝ) (Fin n → ℝ)} [∀ n, IsMarkovKernel (κ n)] {W C : ℝ}

/-- For a family of channels on the blocks of `n = ⌊2WT⌋` samples with capacity `C` per unit of
time under the constraints `S n`, at a rate `R > C` the frequency of wrong digits, the mean over the
messages and the digits of the probability that the digit is received wrong, stays above a positive
constant, for every code of `k ≥ RT / log 2` binary digits whose uniform law on the codewords
satisfies the constraint and every decoder. -/
theorem exists_pos_le_digitErrors_of_hasCapacityPerTime
    {S : (n : ℕ) → Set (Measure (Fin n → ℝ))} (hC : HasCapacityPerTime κ S W C) {R : ℝ}
    (hR : C < R) :
    ∃ δ > 0, ∀ᶠ T in atTop, ∀ (k : ℕ) (c : (Fin k → Bool) → Fin ⌊2 * W * T⌋₊ → ℝ)
        (g : (Fin ⌊2 * W * T⌋₊ → ℝ) → Fin k → Bool),
      R * T ≤ k * log 2 → (uniformDigits k).map c ∈ S ⌊2 * W * T⌋₊ → Measurable g →
      δ ≤ (∑ m, ∑ j, (κ ⌊2 * W * T⌋₊ (c m)).real {y | g y j ≠ m j}) / (2 ^ k * k) := by
  obtain ⟨hC0, hlim⟩ := hC
  obtain ⟨R₁, h1, h2⟩ := exists_between hR
  have hR0 : 0 < R := hC0.trans_lt hR
  have hR10 : 0 < R₁ := hC0.trans_lt h1
  have hq : R₁ / R < 1 := (div_lt_one hR0).2 h2
  have hq0 : 0 < R₁ / R := by positivity
  have hl2 : 0 < log 2 := log_pos one_lt_two
  -- `β` is the part of the digits that the capacity does not carry
  set β := log 2 * (1 - R₁ / R) with hβ
  have hβ0 : 0 < β := mul_pos hl2 (by linarith)
  have hβ1 : β < 1 := by
    have h3 := log_le_sub_one_of_pos (two_pos (α := ℝ))
    have h4 : log 2 * (1 - R₁ / R) < log 2 := mul_lt_of_lt_one_right hl2 (by linarith)
    linarith
  set t := -log (β / 2) with ht
  have ht0 : 0 < t := neg_pos.2 (log_neg (by linarith) (by linarith))
  have hexp : exp (-t) = β / 2 := by rw [ht, neg_neg, exp_log (by linarith)]
  refine ⟨β / 2 / t, by positivity, ?_⟩
  filter_upwards [hlim.eventually_lt_const ((ENNReal.ofReal_lt_ofReal_iff hR10).2 h1),
    eventually_gt_atTop 0] with T hT hT0 k c g hk hS hg
  have hk0 : (0 : ℝ) < k := by
    have : 0 < R * T := by positivity
    exact pos_of_mul_pos_left (this.trans_le hk) hl2.le
  have hcap : channelCapacity (κ ⌊2 * W * T⌋₊) (S ⌊2 * W * T⌋₊) ≤ ENNReal.ofReal (R₁ * T) := by
    rw [ENNReal.ofReal_mul hR10.le]
    exact ((ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.2 hT0).ne')
      (Or.inl ENNReal.ofReal_ne_top)).1 hT).le
  have hF := mul_log_two_sub_le_channelCapacity (κ ⌊2 * W * T⌋₊) hg hS
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hcap) t
  have hcap' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcap
  rw [ENNReal.toReal_ofReal (by positivity)] at hcap'
  set E := ∑ m, ∑ j, (κ ⌊2 * W * T⌋₊ (c m)).real {y | g y j ≠ m j}
  have h3 : R₁ * T ≤ R₁ / R * (k * log 2) := by
    calc R₁ * T = R₁ / R * (R * T) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hk hq0.le
  have h4 : log (1 + exp (-t)) ≤ β / 2 := by
    rw [hexp]
    linarith [log_le_sub_one_of_pos (show 0 < 1 + β / 2 by linarith)]
  have h5 : k * (β / 2) ≤ t * (E / 2 ^ k) := by
    have h6 := mul_le_mul_of_nonneg_left h4 hk0.le
    have h7 : k * β = k * log 2 - R₁ / R * (k * log 2) := by rw [hβ]; ring
    linarith
  rw [← div_div, div_le_div_iff₀ ht0 hk0]
  linarith

end Blocks

end InformationTheory
