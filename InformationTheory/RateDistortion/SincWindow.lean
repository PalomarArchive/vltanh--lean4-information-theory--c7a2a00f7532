module

public import InformationTheory.Sampling.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Pulses in a window of time

Let `sₖ(t) = sinc (π (2Wt - k))`, the pulses of the band `W`. They are orthogonal, of energy `1/2W`,
and `∑ₖ sₖ(t)² = 1` at every time `t`. The pulses whose centres `k / 2W` are at a distance at least
`L / 2W` from the time `t` contribute at most `1 / L` to this sum, and a pulse whose centre is at a
distance at least `L / 2W` from the ends of `[0, T]`, inside, has at most the part `1 / L` of its
energy outside `[0, T]`.

## Main definitions

* `InformationTheory.sincPulse`

## Main statements

* `InformationTheory.one_sub_sum_sincPulse_sq_le`
* `InformationTheory.integral_compl_sincPulse_sq_le`
* `InformationTheory.sum_sq_integral_mul_sincPulse_le`: Bessel's inequality.
-/

@[expose] public section

open MeasureTheory Real Filter Topology

namespace InformationTheory

variable {W : ℝ}

/-- The pulse `sₖ(t) = sinc (π (2Wt - k))` of the band `W` centred at `k / 2W`. -/
noncomputable def sincPulse (W : ℝ) (k : ℤ) (t : ℝ) : ℝ :=
  sinc (π * (2 * W * t - k))

theorem continuous_sincPulse (k : ℤ) : Continuous (sincPulse W k) :=
  continuous_sinc.comp (by fun_prop)

theorem abs_sincPulse_le_one (k : ℤ) (t : ℝ) : |sincPulse W k t| ≤ 1 :=
  abs_sinc_le_one _

/-- The decay of the pulses: `sₖ(t)² ≤ 1 / (π² (2Wt - k)²)`. -/
theorem sincPulse_sq_le {k : ℤ} {t : ℝ} (h : 2 * W * t - k ≠ 0) :
    sincPulse W k t ^ 2 ≤ (π ^ 2 * (2 * W * t - k) ^ 2)⁻¹ := by
  have h1 : π * (2 * W * t - k) ≠ 0 := mul_ne_zero pi_pos.ne' h
  rw [sincPulse, sinc_of_ne_zero h1, div_pow, mul_pow, ← one_div]
  gcongr
  exact sin_sq_le_one _

theorem integral_sincPulse_mul (hW : 0 < W) (n m : ℤ) :
    ∫ t, sincPulse W n t * sincPulse W m t = if n = m then 1 / (2 * W) else 0 :=
  integral_sinc_mul_sinc hW n m

theorem memLp_sincPulse (hW : 0 < W) (k : ℤ) : MemLp (sincPulse W k) 2 volume := by
  refine (memLp_two_iff_integrable_sq (continuous_sincPulse k).aestronglyMeasurable).2 ?_
  by_contra h
  have h1 := integral_sincPulse_mul hW k k
  simp only [← sq, ite_true] at h1
  rw [integral_undef h] at h1
  exact (by positivity : 0 < 1 / (2 * W)).ne h1

/-- **Bessel's inequality for the pulses**: `∑ₖ (2W ∫ h sₖ)² ≤ 2W ∫ h²` over a finite set. -/
theorem sum_sq_integral_mul_sincPulse_le (hW : 0 < W) {h : ℝ → ℝ} (hh : MemLp h 2 volume)
    (J : Finset ℤ) :
    ∑ k ∈ J, (2 * W * ∫ t, h t * sincPulse W k t) ^ 2 ≤ 2 * W * ∫ t, h t ^ 2 := by
  set β : ℤ → ℝ := fun k ↦ 2 * W * ∫ t, h t * sincPulse W k t with hβ
  have hs := fun k ↦ memLp_sincPulse hW k
  have hi1 : Integrable fun t ↦ h t ^ 2 := hh.integrable_sq
  have hi2 : ∀ k, Integrable fun t ↦ h t * sincPulse W k t := fun k ↦ hh.integrable_mul (hs k)
  have hS : MemLp (fun t ↦ ∑ k ∈ J, β k * sincPulse W k t) 2 volume :=
    memLp_finsetSum _ fun k _ ↦ (hs k).const_mul _
  have h1 : ∫ t, (∑ k ∈ J, β k * sincPulse W k t) ^ 2 = (∑ k ∈ J, β k ^ 2) / (2 * W) :=
    integral_sum_sinc_sq hW J β
  have h2 : ∫ t, h t * ∑ k ∈ J, β k * sincPulse W k t = (∑ k ∈ J, β k ^ 2) / (2 * W) := by
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ fun k _ ↦
      ((hi2 k).const_mul (β k)).congr (Eventually.of_forall fun t ↦ by ring), Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h3 : (fun t ↦ h t * (β k * sincPulse W k t)) = fun t ↦ β k * (h t * sincPulse W k t) := by
      funext t; ring
    rw [h3, integral_const_mul, hβ]
    simp only
    field_simp
  have h4 : 0 ≤ ∫ t, (h t - ∑ k ∈ J, β k * sincPulse W k t) ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hi3 : Integrable fun t ↦ 2 * (h t * ∑ k ∈ J, β k * sincPulse W k t) :=
    (hh.integrable_mul hS).const_mul 2
  have h5 : (fun t ↦ (h t - ∑ k ∈ J, β k * sincPulse W k t) ^ 2) = fun t ↦
      h t ^ 2 - 2 * (h t * ∑ k ∈ J, β k * sincPulse W k t) +
        (∑ k ∈ J, β k * sincPulse W k t) ^ 2 := by funext t; ring
  have hi13 : Integrable fun t ↦ h t ^ 2 - 2 * (h t * ∑ k ∈ J, β k * sincPulse W k t) :=
    hi1.sub hi3
  rw [h5, integral_add hi13 hS.integrable_sq, integral_sub hi1 hi3,
    integral_const_mul, h1, h2] at h4
  have h6 : (∑ k ∈ J, β k ^ 2) / (2 * W) ≤ ∫ t, h t ^ 2 := by linarith
  rw [div_le_iff₀ (by positivity)] at h6
  linarith

/-- At a time `t` at a distance at least `L / 2W` from the ends of the window `[p / 2W, q / 2W]`,
the pulses centred outside the window contribute at most `1 / L` to `∑ₖ sₖ(t)² = 1`. -/
theorem one_sub_sum_sincPulse_sq_le (hW : 0 < W) {p q : ℤ} {L t : ℝ} (hL : 1 ≤ L)
    (hp : p + L ≤ 2 * W * t) (hq : 2 * W * t ≤ q - L) :
    1 - ∑ k ∈ Finset.Icc p q, sincPulse W k t ^ 2 ≤ 1 / L := by
  have hL0 : 0 < L := by linarith
  have hsum : HasSum (fun k : ℤ ↦ sincPulse W k t ^ 2) 1 := by
    have h := hasSum_sinc_mul_sinc hW t t
    simp only [sub_self, mul_zero, sinc_zero] at h
    exact h.congr_fun fun k ↦ by simp only [sincPulse, sq]
  have hpq : p ≤ q := by
    have : (p : ℝ) ≤ q := by linarith
    exact_mod_cast this
  -- two more pulses at a time
  have hterm : ∀ (u : ℝ) (M : ℕ), L + (M + 1 : ℝ) ≤ |u| →
      (π ^ 2 * u ^ 2)⁻¹ ≤ 1 / 2 * ((L + M)⁻¹ - (L + (M + 1 : ℝ))⁻¹) := fun u M hu ↦ by
    have hM : (0 : ℝ) ≤ M := M.cast_nonneg
    have h1 : 0 < L + M := by linarith
    have h2 : 0 < L + (M + 1 : ℝ) := by linarith
    have h3 : (L + M)⁻¹ - (L + (M + 1 : ℝ))⁻¹ = ((L + M) * (L + (M + 1)))⁻¹ := by
      field_simp; ring
    rw [h3, ← sq_abs u, one_div, ← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    have h4 : (2 : ℝ) ≤ π ^ 2 := by nlinarith [pi_gt_three]
    calc 2 * ((L + M) * (L + (M + 1))) ≤ π ^ 2 * ((L + (M + 1)) * (L + (M + 1))) := by
          gcongr; linarith
      _ ≤ π ^ 2 * |u| ^ 2 := by rw [sq |u|]; gcongr
  have hind : ∀ M : ℕ, ∑ k ∈ Finset.Icc (p - M) (q + M), sincPulse W k t ^ 2 ≤
      ∑ k ∈ Finset.Icc p q, sincPulse W k t ^ 2 + (1 / L - (L + M)⁻¹) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have hM : (0 : ℝ) ≤ M := M.cast_nonneg
      have hset : Finset.Icc (p - (M + 1 : ℕ)) (q + (M + 1 : ℕ)) =
          insert (p - (M + 1 : ℕ)) (insert (q + (M + 1 : ℕ)) (Finset.Icc (p - M) (q + M))) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        push_cast
        omega
      rw [hset, Finset.sum_insert, Finset.sum_insert]
      · have h1 : sincPulse W (p - (M + 1 : ℕ)) t ^ 2 ≤
            1 / 2 * ((L + M)⁻¹ - (L + (M + 1 : ℝ))⁻¹) := by
          have hu : L + (M + 1 : ℝ) ≤ 2 * W * t - ((p - (M + 1 : ℕ) : ℤ) : ℝ) := by
            push_cast; linarith
          have hu0 : 0 < 2 * W * t - ((p - (M + 1 : ℕ) : ℤ) : ℝ) := by linarith
          exact (sincPulse_sq_le hu0.ne').trans
            (hterm _ M (hu.trans (le_abs_self _)))
        have h2 : sincPulse W (q + (M + 1 : ℕ)) t ^ 2 ≤
            1 / 2 * ((L + M)⁻¹ - (L + (M + 1 : ℝ))⁻¹) := by
          have hu : 2 * W * t - ((q + (M + 1 : ℕ) : ℤ) : ℝ) ≤ -(L + (M + 1 : ℝ)) := by
            push_cast; linarith
          have hu0 : 2 * W * t - ((q + (M + 1 : ℕ) : ℤ) : ℝ) < 0 := by linarith
          exact (sincPulse_sq_le hu0.ne).trans
            (hterm _ M (by rw [abs_of_neg (by linarith)]; linarith))
        push_cast at ih h1 h2 ⊢
        linarith
      · simp only [Finset.mem_Icc]; push_cast; omega
      · simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
  have hlim : Tendsto (fun M : ℕ ↦ Finset.Icc (p - M) (q + M)) atTop atTop := by
    refine tendsto_atTop_finset_of_monotone (fun a b hab ↦ ?_) fun k ↦ ?_
    · refine Finset.Icc_subset_Icc ?_ ?_ <;> omega
    · refine ⟨(|k - p| + |k - q|).toNat, ?_⟩
      have h1 := abs_nonneg (k - p)
      have h2 := abs_nonneg (k - q)
      have h3 := neg_abs_le (k - p)
      have h4 := le_abs_self (k - q)
      rw [Finset.mem_Icc]
      constructor <;> omega
  have h1 : (1 : ℝ) ≤ ∑ k ∈ Finset.Icc p q, sincPulse W k t ^ 2 + 1 / L := by
    refine le_of_tendsto (hsum.comp hlim) (Eventually.of_forall fun M ↦ (hind M).trans ?_)
    have : (0 : ℝ) < L + M := by have : (0 : ℝ) ≤ M := M.cast_nonneg; linarith
    have := inv_pos.2 this
    linarith
  linarith

/-- The part of the energy of a pulse outside `(0, T]`, for a pulse centred inside at a distance at
least `L / 2W` from the ends, is at most the part `1 / L` of its energy `1 / 2W`. -/
theorem integral_compl_sincPulse_sq_le (hW : 0 < W) {k : ℤ} {L T : ℝ} (hL : 0 < L)
    (hk : L ≤ k) (hk' : k ≤ 2 * W * T - L) :
    2 * W * ∫ t in (Set.Ioc 0 T)ᶜ, sincPulse W k t ^ 2 ≤ 1 / L := by
  have h2W : 0 < 2 * W := by positivity
  have hT : 0 ≤ T := by
    by_contra h
    have : 2 * W * T < 0 := mul_neg_of_pos_of_neg h2W (not_le.1 h)
    linarith
  -- the energy beyond a time `b`, with the centre at a distance `u ≥ L` before it
  have htail : ∀ (b c : ℝ), L ≤ 2 * W * b - c →
      IntegrableOn (fun t ↦ (π ^ 2 * (2 * W * t - c) ^ 2)⁻¹) (Set.Ioi b) ∧
      ∫ t in Set.Ioi b, (π ^ 2 * (2 * W * t - c) ^ 2)⁻¹ ≤ 1 / (2 * (2 * W) * L) := by
    intro b c hbc
    have hpos : ∀ t ∈ Set.Ici b, 0 < 2 * W * t - c := fun t ht ↦ by
      have : 2 * W * b ≤ 2 * W * t := mul_le_mul_of_nonneg_left ht h2W.le
      linarith
    have hder : ∀ t ∈ Set.Ici b, HasDerivAt (fun t ↦ -(π ^ 2 * (2 * W) * (2 * W * t - c))⁻¹)
        ((π ^ 2 * (2 * W * t - c) ^ 2)⁻¹) t := fun t ht ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ π ^ 2 * (2 * W) * (2 * W * t - c))
          (π ^ 2 * (2 * W) * (2 * W)) t := by
        simpa using (((hasDerivAt_id t).const_mul (2 * W)).sub_const c).const_mul (π ^ 2 * (2 * W))
      have h2 := (h1.inv (by have := hpos t ht; positivity)).neg
      refine h2.congr_deriv ?_
      have := (hpos t ht).ne'
      field_simp
    have hlim : Tendsto (fun t : ℝ ↦ -(π ^ 2 * (2 * W) * (2 * W * t - c))⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ π ^ 2 * (2 * W) * (2 * W * t - c)) atTop atTop :=
        (tendsto_atTop_add_const_right _ (-c) (tendsto_id.const_mul_atTop h2W)).const_mul_atTop
          (by positivity)
      simpa using (tendsto_inv_atTop_zero.comp h1).neg
    have hnn : ∀ t ∈ Set.Ioi b, 0 ≤ (π ^ 2 * (2 * W * t - c) ^ 2)⁻¹ := fun t _ ↦ by positivity
    refine ⟨integrableOn_Ioi_deriv_of_nonneg' hder hnn hlim, ?_⟩
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hder hnn hlim, zero_sub, neg_neg, ← one_div]
    have h4 : (2 : ℝ) ≤ π ^ 2 := by nlinarith [pi_gt_three]
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc 2 * (2 * W) * L ≤ π ^ 2 * (2 * W) * (2 * W * b - c) := by gcongr
      _ = _ := rfl
  have hint : ∀ s : Set ℝ, IntegrableOn (fun t ↦ sincPulse W k t ^ 2) s := fun s ↦
    (memLp_sincPulse hW k).integrable_sq.integrableOn
  -- after `T`
  have hafter : ∫ t in Set.Ioi T, sincPulse W k t ^ 2 ≤ 1 / (2 * (2 * W) * L) := by
    obtain ⟨h1, h2⟩ := htail T k (by linarith)
    refine le_trans (setIntegral_mono_on (hint _) h1 measurableSet_Ioi fun t ht ↦ ?_) h2
    refine sincPulse_sq_le (ne_of_gt ?_)
    have : 2 * W * T ≤ 2 * W * t := mul_le_mul_of_nonneg_left (le_of_lt ht) h2W.le
    linarith
  -- before `0`, by reflection
  have hbefore : ∫ t in Set.Iic 0, sincPulse W k t ^ 2 ≤ 1 / (2 * (2 * W) * L) := by
    obtain ⟨h1, h2⟩ := htail 0 (-k) (by linarith)
    rw [← neg_zero, ← integral_comp_neg_Ioi 0 fun t ↦ sincPulse W k t ^ 2]
    have h3 : IntegrableOn (fun t ↦ sincPulse W k (-t) ^ 2) (Set.Ioi 0) :=
      ((memLp_sincPulse hW k).integrable_sq.comp_neg).integrableOn
    refine le_trans (setIntegral_mono_on h3 h1 measurableSet_Ioi fun t ht ↦ ?_) h2
    have ht' : 0 ≤ 2 * W * t := mul_nonneg h2W.le (le_of_lt ht)
    refine (sincPulse_sq_le (ne_of_lt (by linarith))).trans (le_of_eq ?_)
    congr 2
    ring
  have hset : (Set.Ioc 0 T)ᶜ = Set.Iic 0 ∪ Set.Ioi T := by
    ext t
    simp only [Set.mem_compl_iff, Set.mem_Ioc, Set.mem_union, Set.mem_Iic, Set.mem_Ioi, not_and_or,
      not_lt, not_le]
  rw [hset, setIntegral_union (Set.disjoint_left.2 fun t ht ht' ↦
    absurd (lt_of_le_of_lt (le_trans ht hT) ht') (lt_irrefl _)) measurableSet_Ioi (hint _) (hint _)]
  calc 2 * W * ((∫ t in Set.Iic 0, sincPulse W k t ^ 2) + ∫ t in Set.Ioi T, sincPulse W k t ^ 2)
      ≤ 2 * W * (1 / (2 * (2 * W) * L) + 1 / (2 * (2 * W) * L)) := by gcongr
    _ = 1 / L := by field_simp; ring

end InformationTheory
