module

public import InformationTheory.RateDistortion.OversampledSeries
public import Mathlib.Analysis.PSeries

/-! # Bounds for the interpolation from samples, and the number of quantized blocks

Let `ψᵢ(t) = g(t - i/R) hᵢ(t)`, with `|g(u)| ≤ C (1 + u²)⁻²` and `|hᵢ| ≤ 1`, be the kernels of an
interpolation from the samples at the points `i / R`.

* `∑ᵢ |ψᵢ(t)|` is bounded in `t`, and the points at a distance at least `r` from `t` contribute at
  most the part `1 / (1 + r²)` of the bound (`exists_sum_kernel_le`).
* The energy of `∑ᵢ uᵢ ψᵢ` is at most a multiple of `∑ᵢ uᵢ²` (`lintegral_sq_sum_kernel_le`), by
  Schur's test.
* The number of integer vectors `z` of length `m` with `∑ᵢ zᵢ² ≤ m b²` is at most `(e² (1 + b))ᵐ`
  (`card_filter_sum_sq_le`).
-/

@[expose] public section

open MeasureTheory Real Filter Topology

namespace InformationTheory

theorem summable_inv_one_add_int_sq : Summable fun n : ℤ ↦ ((1 : ℝ) + (n : ℝ) ^ 2)⁻¹ := by
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    ((Real.summable_one_div_int_pow.2 (by norm_num : 1 < 2)).add
      (summable_of_ne_finset_zero (s := {(0 : ℤ)}) (f := fun n : ℤ ↦ if n = 0 then (1 : ℝ) else 0)
        fun n hn ↦ by simp at hn; simp [hn]))
  by_cases h : n = 0
  · simp [h]
  · have hn : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    simp only [h, ite_false, add_zero, one_div]
    exact inv_anti₀ hn (by linarith)

/-- The sums `∑ᵢ (1 + (t - i/R)²)⁻¹` converge and are bounded in `t`. -/
theorem exists_tsum_inv_one_add_sq_le {R : ℝ} (hR : 0 < R) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ t : ℝ, Summable (fun i : ℤ ↦ ((1 : ℝ) + (t - i / R) ^ 2)⁻¹) ∧
      ∑' i : ℤ, ((1 : ℝ) + (t - i / R) ^ 2)⁻¹ ≤ C₀ := by
  set K := 3 + 2 * R ^ 2 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨K * ∑' n : ℤ, ((1 : ℝ) + (n : ℝ) ^ 2)⁻¹,
    mul_nonneg hK0.le (tsum_nonneg fun n ↦ by positivity), fun t ↦ ?_⟩
  set i₀ := ⌊t * R⌋ with hi₀
  have h1 : (i₀ : ℝ) ≤ t * R := Int.floor_le _
  have h2 : t * R < i₀ + 1 := Int.lt_floor_add_one _
  -- the terms of index `i₀ + n`
  have hle : ∀ n : ℤ, ((1 : ℝ) + (t - ((i₀ + n : ℤ) : ℝ) / R) ^ 2)⁻¹ ≤
      K * ((1 : ℝ) + (n : ℝ) ^ 2)⁻¹ := fun n ↦ by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    set v := t * R - i₀ with hv
    have hv0 : 0 ≤ v := by rw [hv]; linarith
    have hv1 : v ≤ 1 := by rw [hv]; linarith
    have h3 : t - ((i₀ + n : ℤ) : ℝ) / R = (v - n) / R := by
      rw [hv]; push_cast; field_simp; ring
    rw [h3, div_pow]
    have h4 : (n : ℝ) ^ 2 ≤ 2 * (v - n) ^ 2 + 2 := by nlinarith [sq_nonneg (v - n + v), sq_nonneg v]
    have h5 : (v - n) ^ 2 = R ^ 2 * ((v - n) ^ 2 / R ^ 2) := by field_simp
    have h6 : 0 ≤ (v - n) ^ 2 / R ^ 2 := by positivity
    calc 1 + (n : ℝ) ^ 2 ≤ 3 + 2 * (R ^ 2 * ((v - n) ^ 2 / R ^ 2)) := by rw [← h5]; linarith
      _ ≤ (1 + (v - n) ^ 2 / R ^ 2) * K := by
          rw [hK]
          nlinarith [mul_nonneg h6 (sq_nonneg R)]
  have hs : Summable fun n : ℤ ↦ ((1 : ℝ) + (t - ((i₀ + n : ℤ) : ℝ) / R) ^ 2)⁻¹ :=
    Summable.of_nonneg_of_le (fun n ↦ by positivity) hle
      (summable_inv_one_add_int_sq.mul_left K)
  constructor
  · exact ((Equiv.addLeft i₀).summable_iff
      (f := fun i : ℤ ↦ ((1 : ℝ) + (t - i / R) ^ 2)⁻¹)).1 hs
  · rw [← (Equiv.addLeft i₀).tsum_eq fun i : ℤ ↦ ((1 : ℝ) + (t - i / R) ^ 2)⁻¹, ← tsum_mul_left]
    exact hs.tsum_le_tsum hle (summable_inv_one_add_int_sq.mul_left K)

/-- The kernels of the interpolation are summable, with bounded sums, and the points at a distance
at least `r` contribute at most the part `1 / (1 + r²)` of the bound. -/
theorem exists_sum_kernel_le {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ ψ : ℤ → ℝ → ℝ,
      (∀ i t, |ψ i t| ≤ C * ((1 + (t - i / R) ^ 2) ^ 2)⁻¹) →
      ∀ t : ℝ, Summable (fun i ↦ |ψ i t|) ∧ ∑' i, |ψ i t| ≤ C₁ ∧
        ∀ (I : Finset ℤ) (r : ℝ), 0 ≤ r → (∀ i ∉ I, r ≤ |t - i / R|) →
          ∑' i, |if i ∈ I then 0 else ψ i t| ≤ C₁ / (1 + r ^ 2) := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_tsum_inv_one_add_sq_le hR
  refine ⟨C * C₀, mul_nonneg hC hC₀, fun ψ hψ t ↦ ?_⟩
  obtain ⟨hs, hle⟩ := h₀ t
  have hb : ∀ i, |ψ i t| ≤ C * ((1 : ℝ) + (t - i / R) ^ 2)⁻¹ := fun i ↦ by
    refine (hψ i t).trans (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) hC)
    nlinarith [sq_nonneg (t - i / R)]
  have hsum : Summable fun i ↦ |ψ i t| :=
    Summable.of_nonneg_of_le (fun i ↦ abs_nonneg _) hb (hs.mul_left C)
  refine ⟨hsum, ?_, fun I r hr hI ↦ ?_⟩
  · calc ∑' i, |ψ i t| ≤ ∑' i : ℤ, C * ((1 : ℝ) + (t - i / R) ^ 2)⁻¹ :=
          hsum.tsum_le_tsum hb (hs.mul_left C)
      _ ≤ C * C₀ := by rw [tsum_mul_left]; gcongr
  · have hb' : ∀ i, |if i ∈ I then 0 else ψ i t| ≤
        C / (1 + r ^ 2) * ((1 : ℝ) + (t - i / R) ^ 2)⁻¹ := fun i ↦ by
      by_cases hi : i ∈ I
      · simp only [hi, ite_true, abs_zero]; positivity
      · simp only [hi, ite_false]
        have h1 : r ^ 2 ≤ (t - i / R) ^ 2 := by
          rw [← sq_abs (t - i / R)]; have := hI i hi; gcongr
        calc |ψ i t| ≤ C * ((1 + (t - i / R) ^ 2) ^ 2)⁻¹ := hψ i t
          _ ≤ C * ((1 + r ^ 2) * (1 + (t - i / R) ^ 2))⁻¹ := by
              gcongr
              rw [sq (1 + (t - i / R) ^ 2)]
              gcongr
          _ = _ := by rw [mul_inv]; ring
    have hs' : Summable fun i ↦ |if i ∈ I then 0 else ψ i t| :=
      Summable.of_nonneg_of_le (fun i ↦ abs_nonneg _) hb' (hs.mul_left _)
    calc _ ≤ ∑' i : ℤ, C / (1 + r ^ 2) * ((1 : ℝ) + (t - i / R) ^ 2)⁻¹ :=
          hs'.tsum_le_tsum hb' (hs.mul_left _)
      _ ≤ C / (1 + r ^ 2) * C₀ := by rw [tsum_mul_left]; gcongr
      _ = _ := by ring

/-- **Schur's test for the interpolation**: when `∑ᵢ |ψᵢ(t)| ≤ C₁` at every `t` and
`∫ |ψᵢ| ≤ C₂` for every `i`, the energy of `∑ᵢ uᵢ ψᵢ` is at most `C₁ C₂ ∑ᵢ uᵢ²`. -/
theorem lintegral_sq_sum_kernel_le {ψ : ℤ → ℝ → ℝ} (hψ : ∀ i, Measurable (ψ i)) {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (I : Finset ℤ) (h₁ : ∀ t, ∑ i ∈ I, |ψ i t| ≤ C₁)
    (h₂ : ∀ i, ∫⁻ t, ENNReal.ofReal |ψ i t| ≤ ENNReal.ofReal C₂) (u : ℤ → ℝ) :
    ∫⁻ t, ENNReal.ofReal ((∑ i ∈ I, u i * ψ i t) ^ 2) ≤
      ENNReal.ofReal (C₁ * C₂ * ∑ i ∈ I, u i ^ 2) := by
  have hpt : ∀ t, (∑ i ∈ I, u i * ψ i t) ^ 2 ≤ C₁ * ∑ i ∈ I, u i ^ 2 * |ψ i t| := fun t ↦ by
    have h3 : (∑ i ∈ I, u i * ψ i t) ^ 2 ≤ (∑ i ∈ I, |ψ i t|) * ∑ i ∈ I, u i ^ 2 * |ψ i t| := by
      calc (∑ i ∈ I, u i * ψ i t) ^ 2 ≤ (∑ i ∈ I, |u i * ψ i t|) ^ 2 := by
            rw [← sq_abs (∑ i ∈ I, u i * ψ i t)]
            gcongr
            exact Finset.abs_sum_le_sum_abs _ _
        _ = (∑ i ∈ I, √|ψ i t| * (|u i| * √|ψ i t|)) ^ 2 := by
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [abs_mul]
            calc |u i| * |ψ i t| = |u i| * (√|ψ i t| * √|ψ i t|) := by
                  rw [Real.mul_self_sqrt (abs_nonneg _)]
              _ = _ := by ring
        _ ≤ (∑ i ∈ I, √|ψ i t| ^ 2) * ∑ i ∈ I, (|u i| * √|ψ i t|) ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ = _ := by
            congr 1
            · exact Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (abs_nonneg _)
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [mul_pow, sq_abs, Real.sq_sqrt (abs_nonneg _)]
    exact h3.trans (mul_le_mul_of_nonneg_right (h₁ t)
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (abs_nonneg _)))
  have hm : ∀ i, Measurable fun t ↦ ENNReal.ofReal |ψ i t| := fun i ↦
    (continuous_abs.measurable.comp (hψ i)).ennreal_ofReal
  calc ∫⁻ t, ENNReal.ofReal ((∑ i ∈ I, u i * ψ i t) ^ 2)
      ≤ ∫⁻ t, ENNReal.ofReal C₁ * ∑ i ∈ I, ENNReal.ofReal (u i ^ 2) * ENNReal.ofReal |ψ i t| := by
        refine lintegral_mono fun t ↦ (ENNReal.ofReal_le_ofReal (hpt t)).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_mul hC₁, ENNReal.ofReal_sum_of_nonneg fun i _ ↦
          mul_nonneg (sq_nonneg _) (abs_nonneg _)]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ ENNReal.ofReal_mul (sq_nonneg _)
    _ = ENNReal.ofReal C₁ * ∑ i ∈ I, ENNReal.ofReal (u i ^ 2) *
          ∫⁻ t, ENNReal.ofReal |ψ i t| := by
        have hm2 : ∀ i ∈ I, Measurable fun t ↦ ENNReal.ofReal (u i ^ 2) * ENNReal.ofReal |ψ i t| :=
          fun i _ ↦ (hm i).const_mul _
        rw [lintegral_const_mul _ (Finset.measurable_fun_sum I hm2), lintegral_finsetSum I hm2]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ lintegral_const_mul _ (hm i)
    _ ≤ ENNReal.ofReal C₁ * ∑ i ∈ I, ENNReal.ofReal (u i ^ 2) * ENNReal.ofReal C₂ := by
        gcongr with i
        exact h₂ i
    _ = _ := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sq_nonneg (u i),
          ← ENNReal.ofReal_mul (Finset.sum_nonneg fun i _ ↦ sq_nonneg _), ← ENNReal.ofReal_mul hC₁]
        congr 1
        ring

/-- The number of integer vectors `z` of length `m` with coordinates in `[-N, N]` and
`∑ᵢ zᵢ² ≤ m b²` is at most `(e² (1 + b))ᵐ`. -/
theorem card_filter_sum_sq_le (m N : ℕ) {b : ℝ} (hb : 0 < b) :
    (((Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-(N : ℤ)) N).filter
      fun z ↦ ∑ i, (z i : ℝ) ^ 2 ≤ m * b ^ 2).card : ℝ) ≤ (exp 2 * (1 + b)) ^ m := by
  set Z := Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-(N : ℤ)) N with hZ
  set r := exp (-(2 / b)) with hr
  have hr0 : 0 < r := exp_pos _
  -- the geometric sum
  have hrb : 2 * r ≤ b * (1 - r) := by
    have h1 : 2 / b + 1 ≤ exp (2 / b) := add_one_le_exp _
    have h2 : r * exp (2 / b) = 1 := by rw [hr, ← exp_add, neg_add_cancel, exp_zero]
    have h3 : r * (2 / b + 1) ≤ 1 := (mul_le_mul_of_nonneg_left h1 hr0.le).trans_eq h2
    have h4 : b * (r * (2 / b + 1)) = 2 * r + b * r := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h3 hb.le]
  have hgeo : ∀ N : ℕ, ∑ k ∈ Finset.Icc (-(N : ℤ)) N, r ^ k.natAbs ≤ 1 + b * (1 - r ^ N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hset : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
          insert (-((N + 1 : ℕ) : ℤ)) (insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) N)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hset, Finset.sum_insert, Finset.sum_insert]
      · have h1 : (-((N + 1 : ℕ) : ℤ)).natAbs = N + 1 := by omega
        have h2 : (((N + 1 : ℕ) : ℤ)).natAbs = N + 1 := by omega
        rw [h1, h2]
        have h3 := mul_le_mul_of_nonneg_left hrb (pow_nonneg hr0.le N)
        have h4 : r ^ (N + 1) = r ^ N * r := pow_succ _ _
        rw [h4]
        nlinarith
      · simp only [Finset.mem_Icc]; omega
      · simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hone : ∑ k ∈ Finset.Icc (-(N : ℤ)) N, exp 2 * r ^ k.natAbs ≤ exp 2 * (1 + b) := by
    rw [← Finset.mul_sum]
    gcongr
    refine (hgeo N).trans ?_
    have : 0 ≤ b * r ^ N := by positivity
    linarith
  -- each vector of the set has a weight at least `1`
  have hweight : ∀ z ∈ Z.filter fun z ↦ ∑ i, (z i : ℝ) ^ 2 ≤ m * b ^ 2,
      (1 : ℝ) ≤ ∏ i, exp 2 * r ^ (z i).natAbs := by
    intro z hz
    have h1 := (Finset.mem_filter.1 hz).2
    have h2 : ∀ i, exp 2 * r ^ (z i).natAbs = exp (2 - 2 / b * |(z i : ℝ)|) := fun i ↦ by
      rw [hr, ← exp_natCast_mul, ← exp_add]
      congr 1
      rw [Nat.cast_natAbs, Int.cast_abs]
      ring
    simp only [h2]
    rw [← exp_sum]
    refine one_le_exp ?_
    have h3 : ∀ i, 2 / b * |(z i : ℝ)| ≤ (z i : ℝ) ^ 2 / b ^ 2 + 1 := fun i ↦ by
      have h4 := sq_nonneg (|(z i : ℝ)| / b - 1)
      have h5 : (|(z i : ℝ)| / b - 1) ^ 2 = (z i : ℝ) ^ 2 / b ^ 2 - 2 / b * |(z i : ℝ)| + 1 := by
        rw [sub_sq, div_pow, sq_abs]; ring
      linarith
    calc (0 : ℝ) ≤ m - (∑ i, (z i : ℝ) ^ 2) / b ^ 2 := by
          rw [sub_nonneg, div_le_iff₀ (by positivity)]; exact h1
      _ = ∑ i, (1 - (z i : ℝ) ^ 2 / b ^ 2) := by
          rw [Finset.sum_sub_distrib, Finset.sum_div]; simp
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ by linarith [h3 i]
  calc ((Z.filter fun z ↦ ∑ i, (z i : ℝ) ^ 2 ≤ m * b ^ 2).card : ℝ)
      = ∑ z ∈ Z.filter fun z ↦ ∑ i, (z i : ℝ) ^ 2 ≤ m * b ^ 2, (1 : ℝ) := by simp
    _ ≤ ∑ z ∈ Z.filter fun z ↦ ∑ i, (z i : ℝ) ^ 2 ≤ m * b ^ 2,
          ∏ i, exp 2 * r ^ (z i).natAbs := Finset.sum_le_sum hweight
    _ ≤ ∑ z ∈ Z, ∏ i, exp 2 * r ^ (z i).natAbs :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun z _ _ ↦
          Finset.prod_nonneg fun i _ ↦ by positivity
    _ = ∏ _i : Fin m, ∑ k ∈ Finset.Icc (-(N : ℤ)) N, exp 2 * r ^ k.natAbs :=
        (Finset.prod_univ_sum (fun _ : Fin m ↦ Finset.Icc (-(N : ℤ)) N)
          fun _ k ↦ exp 2 * r ^ k.natAbs).symm
    _ ≤ _ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_pow_left₀ (Finset.sum_nonneg fun k _ ↦ by positivity) hone m

end InformationTheory
