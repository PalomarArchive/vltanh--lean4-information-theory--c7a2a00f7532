module

public import InformationTheory.ContinuousChannel.PeakPower
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # The samples of the triangular filter's pulse

The response `(1/2) sin² πWt / (πWt)²` of the triangular filter to the pulse of one sample has the
values `(1/2) sinc² (πj / 2)` at the sample points `j / 2W` (`trianglePulse`). They are nonnegative,
sum to `1`, and are at most `1 / 4j²`, so the part of their sum at a distance at least `d` from `0`
is at most `1 / d`.

A filter output has infinitely many samples that are not `0`, even when the input has finitely
many. A signal of `n` samples with peak power `S` is obtained by keeping the first and the last `G`
input samples at `0` (guard intervals) and by reducing the amplitude of the others: if they are
bounded by `a`, the output samples at the times `0, …, n - 1` are the samples of a function bounded
by `a (1 + 2 / √(G + 1))` at every time (`abs_sum_trianglePulse_sinc_le`). Indeed the filter output
is bounded by `a`, and the output samples outside `[0, n)`, which are left out, have a sum of
squares at most `4a² / (G + 1)`.

## Main definitions

* `InformationTheory.trianglePulse`

## Main statements

* `InformationTheory.hasSum_trianglePulse`, `InformationTheory.sum_trianglePulse_le`
* `InformationTheory.hasSum_trianglePulse_mul_sinc`
* `InformationTheory.abs_sum_trianglePulse_sinc_le`
* `InformationTheory.abs_sum_trianglePulse_outside_le`,
  `InformationTheory.sum_sq_edgeBound_le`, `InformationTheory.sum_edgeBound_le`
-/

@[expose] public section

open MeasureTheory Real Filter Topology

namespace InformationTheory

/-- The samples `(1/2) sinc² (πj / 2)` of the response of the triangular filter to the pulse of one
sample. -/
noncomputable def trianglePulse (j : ℤ) : ℝ :=
  1 / 2 * sinc (π * j / 2) ^ 2

theorem trianglePulse_nonneg (j : ℤ) : 0 ≤ trianglePulse j := by
  unfold trianglePulse; positivity

theorem trianglePulse_neg (j : ℤ) : trianglePulse (-j) = trianglePulse j := by
  unfold trianglePulse
  rw [show π * ((-j : ℤ) : ℝ) / 2 = -(π * j / 2) by push_cast; ring, sinc_neg]

/-- The samples of the pulse sum to `1`. -/
theorem hasSum_trianglePulse (j : ℤ) : HasSum (fun k : ℤ ↦ trianglePulse (j - k)) 1 := by
  refine (hasSum_half_sinc_sq (W := 1 / 2) (by norm_num) j).congr_fun fun k ↦ ?_
  unfold trianglePulse
  congr 3; push_cast; ring

theorem trianglePulse_le {j : ℤ} (hj : j ≠ 0) :
    trianglePulse j ≤ 1 / 4 * ((j.natAbs : ℝ) ^ 2)⁻¹ := by
  have hj' : (j : ℝ) ≠ 0 := by exact_mod_cast hj
  have h1 : ((j.natAbs : ℝ)) ^ 2 = (j : ℝ) ^ 2 := by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have h2 : 0 < (j : ℝ) ^ 2 := by positivity
  rw [h1, trianglePulse, sinc_of_ne_zero (by positivity), div_pow]
  have h3 := sin_sq_le_one (π * j / 2)
  have h4 : 0 < (π * j / 2) ^ 2 := by positivity
  rw [← mul_div_assoc, div_le_iff₀ h4]
  have h5 : 1 / 4 * ((j : ℝ) ^ 2)⁻¹ * (π * j / 2) ^ 2 = π ^ 2 / 16 := by field_simp; ring
  rw [h5]
  nlinarith [pi_gt_three]

/-- A sum of inverse squares of distinct integers that are at least `d ≥ 1` is at most `2 / d`. -/
theorem sum_inv_sq_le_two_div {ι : Type*} (s : Finset ι) (φ : ι → ℕ) (hφ : Set.InjOn φ s) {d : ℕ}
    (hd : 0 < d) (h : ∀ i ∈ s, d ≤ φ i) : ∑ i ∈ s, ((φ i : ℝ) ^ 2)⁻¹ ≤ 2 / d := by
  classical
  rw [← Finset.sum_image (f := fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹) hφ]
  have h1 : s.image φ ⊆ Finset.Ioo (d - 1) (s.sup φ + 1) := fun m hm ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hm
    have h2 := h i hi
    have h3 := Finset.le_sup (f := φ) hi
    rw [Finset.mem_Ioo]; omega
  refine (Finset.sum_le_sum_of_subset_of_nonneg h1 fun _ _ _ ↦ by positivity).trans ?_
  have h2 := sum_Ioo_inv_sq_le (α := ℝ) (d - 1) (s.sup φ + 1)
  rwa [Nat.cast_sub hd, Nat.cast_one, sub_add_cancel] at h2

/-- The part of the sum of the pulse's samples at a distance at least `d ≥ 1` is at most `1 / d`. -/
theorem sum_trianglePulse_le {K : Finset ℤ} {j : ℤ} {d : ℕ} (hd : 0 < d)
    (hK : ∀ k ∈ K, d ≤ (j - k).natAbs) : ∑ k ∈ K, trianglePulse (j - k) ≤ 1 / d := by
  classical
  have h1 : ∑ k ∈ K, trianglePulse (j - k) ≤
      ∑ k ∈ K, 1 / 4 * (((j - k).natAbs : ℝ) ^ 2)⁻¹ := by
    refine Finset.sum_le_sum fun k hk ↦ trianglePulse_le fun h ↦ ?_
    have := hK k hk
    rw [h] at this; simp at this; omega
  refine h1.trans ?_
  rw [← Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not K fun k ↦ k < j]
  have h2 := sum_inv_sq_le_two_div (K.filter fun k ↦ k < j) (fun k ↦ (j - k).natAbs)
    (fun a ha b hb hab ↦ by
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb hab; omega) hd
    fun k hk ↦ hK k (Finset.mem_filter.1 hk).1
  have h3 := sum_inv_sq_le_two_div (K.filter fun k ↦ ¬k < j) (fun k ↦ (j - k).natAbs)
    (fun a ha b hb hab ↦ by
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb hab; omega) hd
    fun k hk ↦ hK k (Finset.mem_filter.1 hk).1
  calc _ ≤ 1 / 4 * (2 / (d : ℝ) + 2 / d) := by gcongr
    _ = 1 / d := by ring

/-- The response of the triangular filter to the pulse of the sample `k`, at the time `u / 2W`, is
the sum of its cardinal series. -/
theorem hasSum_trianglePulse_mul_sinc (k : ℤ) (u : ℝ) :
    HasSum (fun j : ℤ ↦ trianglePulse (j - k) * sinc (π * (u - j)))
      (1 / 2 * sinc (π * (u - k) / 2) ^ 2) := by
  have hW : (0 : ℝ) < 1 / 2 := by norm_num
  set f := bandLimitedOfSpectrum (1 / 2)
    (fun f ↦ (triangleGain (1 / 2) f / (2 * (1 / 2 : ℝ)) : ℂ)) with hf
  have hft : ∀ t : ℝ, f t = ((1 / 2 * sinc (π * t / 2) ^ 2 : ℝ) : ℂ) := fun t ↦ by
    rw [hf, bandLimitedOfSpectrum_triangle hW]
    congr 4; ring
  have hc : Continuous fun ν : ℝ ↦ (triangleGain (1 / 2) ν / (2 * (1 / 2 : ℝ)) : ℂ) :=
    (Complex.continuous_ofReal.comp (by unfold triangleGain; fun_prop)).div_const _
  have hb : IsBandLimited (1 / 2) f := by
    refine ⟨_, ?_, hf⟩
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2)).exists_bound_of_continuousOn
      hc.continuousOn
    refine MemLp.of_bound hc.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hC x (Set.Ioc_subset_Icc_self hx)
  have h := hasSum_sinc_of_isBandLimited hW hb (u - k)
  simp only [hft] at h
  have h' : HasSum (fun i : ℤ ↦ trianglePulse i * sinc (π * (u - k - i)))
      (1 / 2 * sinc (π * (u - k) / 2) ^ 2) := by
    rw [← Complex.hasSum_ofReal]
    refine h.congr_fun fun i ↦ ?_
    rw [← Complex.ofReal_mul]
    congr 1
    simp only [trianglePulse]
    norm_num
  refine ((Equiv.subRight k).hasSum_iff.2 h').congr_fun fun j ↦ ?_
  simp only [Function.comp_apply, Equiv.subRight_apply]
  congr 3; push_cast; ring

/-- A filter output for finitely many input samples bounded by `a` is bounded by `a`. -/
private theorem abs_sum_half_sinc_sq_le {a : ℝ} {x : ℤ → ℝ} (hx : ∀ k, |x k| ≤ a) (K : Finset ℤ)
    (u : ℝ) : |∑ k ∈ K, x k * (1 / 2 * sinc (π * (u - k) / 2) ^ 2)| ≤ a := by
  have ha : 0 ≤ a := (abs_nonneg _).trans (hx 0)
  have h1 : ∑ k ∈ K, 1 / 2 * sinc (π * (u - k) / 2) ^ 2 ≤ 1 := by
    have h := hasSum_half_sinc_sq (W := 1 / 2) (by norm_num) u
    refine le_trans (le_of_eq ?_) (sum_le_hasSum K (fun _ _ ↦ by positivity) h)
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 3; ring
  calc _ ≤ ∑ k ∈ K, |x k * (1 / 2 * sinc (π * (u - k) / 2) ^ 2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ K, a * (1 / 2 * sinc (π * (u - k) / 2) ^ 2) := Finset.sum_le_sum fun k _ ↦ by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / 2 * sinc (π * (u - k) / 2) ^ 2)]
        exact mul_le_mul_of_nonneg_right (hx k) (by positivity)
    _ ≤ a := by rw [← Finset.mul_sum]; exact mul_le_of_le_one_right ha h1

/-- Input samples bounded by `a` at a distance at least `d` give an output sample at most
`a / d`. -/
theorem abs_sum_mul_trianglePulse_le {a : ℝ} {x : ℤ → ℝ} (hx : ∀ k, |x k| ≤ a) {K : Finset ℤ}
    {j : ℤ} {d : ℕ} (hd : 0 < d) (hK : ∀ k ∈ K, d ≤ (j - k).natAbs) :
    |∑ k ∈ K, x k * trianglePulse (j - k)| ≤ a * (1 / d) := by
  have ha : 0 ≤ a := (abs_nonneg _).trans (hx 0)
  calc _ ≤ ∑ k ∈ K, |x k * trianglePulse (j - k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ K, a * trianglePulse (j - k) := Finset.sum_le_sum fun k _ ↦ by
        rw [abs_mul, abs_of_nonneg (trianglePulse_nonneg _)]
        exact mul_le_mul_of_nonneg_right (hx k) (trianglePulse_nonneg _)
    _ ≤ a * (1 / d) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_trianglePulse_le hd hK) ha

/-- The energy of the output samples outside `[0, n)`, for input samples in `[G, n - G)`. -/
private theorem sum_sq_output_le {n G : ℕ} {a : ℝ} {x : ℤ → ℝ} (hx : ∀ k, |x k| ≤ a)
    {K : Finset ℤ} (hK : ∀ k ∈ K, (G : ℤ) ≤ k ∧ k + G < n) {J : Finset ℤ}
    (hJ : ∀ j ∈ J, j < 0 ∨ (n : ℤ) ≤ j) :
    ∑ j ∈ J, (∑ k ∈ K, x k * trianglePulse (j - k)) ^ 2 ≤ 4 * a ^ 2 / (G + 1) := by
  classical
  set φ : ℤ → ℕ := fun j ↦ if j < 0 then (G - j).toNat else (G + 1 + j - n).toNat with hφ
  have h1 : ∀ j ∈ J, (∑ k ∈ K, x k * trianglePulse (j - k)) ^ 2 ≤ a ^ 2 * ((φ j : ℝ) ^ 2)⁻¹ := by
    intro j hj
    have hφ0 : 0 < φ j := by
      have := hJ j hj
      simp only [hφ]; split_ifs <;> omega
    have h := abs_sum_mul_trianglePulse_le hx (K := K) (j := j) hφ0 fun k hk ↦ by
      have h2 := hK k hk
      have := hJ j hj
      simp only [hφ]; split_ifs <;> omega
    calc _ ≤ (a * (1 / (φ j : ℝ))) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = _ := by rw [mul_pow, one_div, inv_pow]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not J fun j ↦ j < 0]
  have h2 := sum_inv_sq_le_two_div (J.filter fun j ↦ j < 0) φ
    (fun b hb c hc hbc ↦ by
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hb hc
      simp only [hφ, hb.2, hc.2, ite_true] at hbc; omega) (d := G + 1) (by omega)
    fun j hj ↦ by
      have h := (Finset.mem_filter.1 hj).2
      simp only [hφ, h, ite_true]; omega
  have h3 := sum_inv_sq_le_two_div (J.filter fun j ↦ ¬j < 0) φ
    (fun b hb c hc hbc ↦ by
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hb hc
      have h4 := hJ b hb.1
      have h5 := hJ c hc.1
      simp only [hφ, hb.2, hc.2, ite_false] at hbc; omega) (d := G + 1) (by omega)
    fun j hj ↦ by
      have h := Finset.mem_filter.1 hj
      have h4 := hJ j h.1
      simp only [hφ, h.2, ite_false]; omega
  push_cast at h2 h3
  calc _ ≤ a ^ 2 * (2 / ((G : ℝ) + 1) + 2 / (G + 1)) := by gcongr
    _ = _ := by ring

/-- **The peak of a filter output cut to `n` samples.** Input samples bounded by `a`, at the times
`G ≤ k < n - G`, give through the triangular filter output samples whose part in `[0, n)` is the
sequence of samples of a function bounded by `a (1 + 2 / √(G + 1))` at every time. -/
theorem abs_sum_trianglePulse_sinc_le {n G : ℕ} {a : ℝ} {x : ℤ → ℝ} (hx : ∀ k, |x k| ≤ a)
    {K : Finset ℤ} (hK : ∀ k ∈ K, (G : ℤ) ≤ k ∧ k + G < n) (u : ℝ) :
    |∑ j : Fin n, (∑ k ∈ K, x k * trianglePulse ((j : ℕ) - k)) * sinc (π * (u - (j : ℕ)))| ≤
      a * (1 + 2 / √(G + 1)) := by
  classical
  have ha : 0 ≤ a := (abs_nonneg _).trans (hx 0)
  set y : ℤ → ℝ := fun j ↦ ∑ k ∈ K, x k * trianglePulse (j - k) with hy
  set I : Finset ℤ := (Finset.range n).image Nat.cast with hI
  have hIs : ∑ j : Fin n, y (j : ℕ) * sinc (π * (u - (j : ℕ))) =
      ∑ j ∈ I, y j * sinc (π * (u - j)) := by
    rw [hI, Finset.sum_image fun a _ b _ h ↦ by exact_mod_cast h,
      Finset.sum_range fun j : ℕ ↦ y (j : ℤ) * sinc (π * (u - ((j : ℤ) : ℝ)))]
    simp
  change |∑ j : Fin n, y (j : ℕ) * sinc (π * (u - (j : ℕ)))| ≤ _
  rw [hIs]
  have hsum : HasSum (fun j : ℤ ↦ y j * sinc (π * (u - j)))
      (∑ k ∈ K, x k * (1 / 2 * sinc (π * (u - k) / 2) ^ 2)) := by
    refine (hasSum_sum fun k (_ : k ∈ K) ↦
      (hasSum_trianglePulse_mul_sinc k u).mul_left (x k)).congr_fun fun j ↦ ?_
    rw [hy, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hlim := hsum.abs.add_const (2 * a / √(G + 1))
  have hbd : ∀ᶠ J : Finset ℤ in atTop, |∑ j ∈ I, y j * sinc (π * (u - j))| ≤
      |∑ j ∈ J, y j * sinc (π * (u - j))| + 2 * a / √(G + 1) := by
    filter_upwards [eventually_ge_atTop I] with J hJ
    have hJI : ∑ j ∈ J \ I, y j ^ 2 ≤ 4 * a ^ 2 / (G + 1) := by
      refine sum_sq_output_le hx hK fun j hj ↦ ?_
      obtain ⟨_, h2⟩ := Finset.mem_sdiff.1 hj
      by_contra hc
      push Not at hc
      exact h2 (Finset.mem_image.2 ⟨j.toNat, by rw [Finset.mem_range]; omega, by omega⟩)
    have hs : ∑ j ∈ J \ I, sinc (π * (u - j)) ^ 2 ≤ 1 := by
      have h := hasSum_sinc_mul_sinc (W := 1 / 2) (by norm_num) u u
      rw [sub_self, mul_zero, sinc_zero] at h
      refine le_trans (le_of_eq ?_) (sum_le_hasSum (J \ I) (fun _ _ ↦ mul_self_nonneg _) h)
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sq]; norm_num
    have hcs : |∑ j ∈ J \ I, y j * sinc (π * (u - j))| ≤ 2 * a / √(G + 1) := by
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      calc _ ≤ (∑ j ∈ J \ I, y j ^ 2) * ∑ j ∈ J \ I, sinc (π * (u - j)) ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ ≤ 4 * a ^ 2 / (G + 1) * 1 := by gcongr
        _ = _ := by rw [div_pow, sq_sqrt (by positivity)]; ring
    rw [← Finset.sum_sdiff hJ]
    have h3 := abs_sub_abs_le_abs_sub (∑ j ∈ I, y j * sinc (π * (u - j)))
      (-∑ j ∈ J \ I, y j * sinc (π * (u - j)))
    rw [abs_neg, sub_neg_eq_add, add_comm (∑ j ∈ I, _)] at h3
    linarith
  have h := ge_of_tendsto hlim hbd
  refine h.trans ?_
  have h4 := abs_sum_half_sinc_sq_le hx K u
  calc _ ≤ a + 2 * a / √(G + 1) := by gcongr
    _ = _ := by ring

section Edge

/-- The bound `1 / min (i + 1, t - i)` for what the input samples outside a block of `t` samples
contribute to the output sample `i` of the block, for input samples bounded by `1`. -/
noncomputable def edgeBound (t : ℕ) (i : Fin t) : ℝ :=
  1 / (min ((i : ℕ) + 1) (t - i) : ℕ)

theorem edgeBound_nonneg (t : ℕ) (i : Fin t) : 0 ≤ edgeBound t i := by
  unfold edgeBound; positivity

/-- The input samples outside a block of `t` samples, bounded by `a`, contribute at most
`a / min (i + 1, t - i)` to the output sample `i` of the block. -/
theorem abs_sum_trianglePulse_outside_le {t : ℕ} {a : ℝ} {x : ℤ → ℝ} (hx : ∀ k, |x k| ≤ a)
    {b : ℤ} {K : Finset ℤ} (hK : ∀ k ∈ K, k < b ∨ b + t ≤ k) (i : Fin t) :
    |∑ k ∈ K, x k * trianglePulse (b + (i : ℕ) - k)| ≤ a * edgeBound t i := by
  have hi := i.2
  exact abs_sum_mul_trianglePulse_le hx (by omega) fun k hk ↦ by
    have := hK k hk
    omega

/-- The energy of these contributions is bounded, whatever the length of the block. -/
theorem sum_sq_edgeBound_le (t : ℕ) : ∑ i, edgeBound t i ^ 2 ≤ 4 := by
  have h1 := sum_inv_sq_le_two_div (Finset.univ : Finset (Fin t)) (fun i ↦ (i : ℕ) + 1)
    (fun a _ b _ h ↦ Fin.ext (by simpa using h)) one_pos fun i _ ↦ by simp
  have h2 := sum_inv_sq_le_two_div (Finset.univ : Finset (Fin t)) (fun i ↦ t - i)
    (fun a _ b _ h ↦ Fin.ext (by have := a.2; have := b.2; simp only at h; omega)) one_pos
    fun i _ ↦ by have := i.2; omega
  have h3 : ∀ i : Fin t, edgeBound t i ^ 2 ≤
      ((((i : ℕ) + 1 : ℕ) : ℝ) ^ 2)⁻¹ + (((t - i : ℕ) : ℝ) ^ 2)⁻¹ := fun i ↦ by
    unfold edgeBound
    rw [one_div, inv_pow]
    rcases min_choice ((i : ℕ) + 1) (t - i) with h | h <;> rw [h]
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_left (by positivity)
  refine (Finset.sum_le_sum fun i _ ↦ h3 i).trans ?_
  rw [Finset.sum_add_distrib]
  norm_num at h1 h2 ⊢
  linarith

theorem sum_edgeBound_le (t : ℕ) : ∑ i, edgeBound t i ≤ 2 * √t := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin t))) (f := edgeBound t)
  rw [Finset.card_univ, Fintype.card_fin] at h
  refine h.trans ?_
  rw [mul_pow, sq_sqrt (Nat.cast_nonneg t)]
  nlinarith [sum_sq_edgeBound_le t, (Nat.cast_nonneg t : (0 : ℝ) ≤ t)]

end Edge

end InformationTheory
