module

public import InformationTheory.Ensembles.Equipartition
public import InformationTheory.Ensembles.Samples
public import InformationTheory.MutualInfo.Basic
public import InformationTheory.Sources.StationaryLaw
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.Dynamics.Ergodic.Function
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym
public import Mathlib.Probability.Martingale.Convergence

/-! # Equipartition for densities by a division into small cells

Let `T` preserve the probability measure `μ`, let the samples `x (T^k ω)` of a real random variable
have block densities `p n` of finite entropy, and let `H(p n) / n → H`. Then `-log p n / n`,
evaluated at the block of `n` samples, converges in `L¹` to a function that `T` leaves invariant, of
integral `H` (`IsOrbitDensity.exists_tendsto_integral_abs_infoRate`). No ergodicity is assumed. If
`T` is ergodic the limit is the constant `H`, and `-log p n / n → H` in probability
(`IsOrbitDensity.tendsto_measure_abs_infoRate_sub_of_ergodic`).

The line is divided into finitely many cells, and the space of blocks into the products of them. The
property for densities follows from the property for the sequence of the cells of the samples, which
has finitely many letters.

## The property for finitely many letters

Let `P n` be the law of `n` successive letters of a stationary sequence, `F N` the entropy of a
letter given the `N - 1` letters before it, and `H` the common limit of `F N` and of `H(P n) / n`.
The law `P n` is compared with the Markov chain in which a letter has, given the `m` letters before
it, its conditional probability under `P` (`markovApprox`). The logarithm of the probability of a
block for the chain is a sum along the orbit, so that divided by the length it converges in `L¹` by
the ergodic theorem, to an invariant function. The divergence of `P n` from the chain is, per
letter, nearly `F (m + 1) - H`, which is small for large `m`; and the divergence bounds the distance
in `L¹` of the two logarithms, by an amount that does not grow with the length
(`IsDensityOf.integral_abs_neg_log_sub_le`).

## From the cells to the densities

Let `c y` be the cell of the number `y`, and `P n` the law of the cells of `n` samples. The density
`P n (c y₁, …, c yₙ) ∏ᵢ p 1 (yᵢ) / P 1 (c yᵢ)` (`cellDensity`) gives to every product of cells its
probability, and inside a product of cells makes the samples independent.

* The logarithm of this density, divided by `n`, converges in `L¹` to an invariant function: the
  first factor by the property for finitely many letters, the product by the ergodic theorem.
* The divergence of `p n` from it is the divergence of `p n` from the product of the densities of
  the samples, less the divergence of `P n` from the product of the laws of the cells. The latter,
  per sample, does not decrease with `n` (`IsStationaryLaw.antitone_lawBlockEntropy`), and for a
  fixed `n` it comes near to the former when the cells are small (`exists_lineCell`), by the theorem
  on the convergence of martingales and Fatou's lemma (`klDiv_le_liminf_klDiv_map`). So for small
  cells and large `n` the divergence per sample is small, and with it the distance in `L¹`.

## Main definitions

* `InformationTheory.orbitLaw`: the law of the successive letters along an orbit.
* `InformationTheory.markovApprox`
* `InformationTheory.lineCell`: the intervals into which finitely many rational numbers cut the
  line.
* `InformationTheory.IsOrbitDensity.cellDensity`

## Main statements

* `InformationTheory.exists_tendsto_integral_abs_orbitLaw`: finitely many letters.
* `InformationTheory.klDiv_le_liminf_klDiv_map`: the divergence as a limit over finer and finer
  images.
* `InformationTheory.IsOrbitDensity.exists_tendsto_integral_abs_infoRate`: densities.
* `InformationTheory.IsOrbitDensity.tendsto_measure_abs_infoRate_sub_of_ergodic`
-/

@[expose] public section

open MeasureTheory Real Filter Topology

namespace InformationTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω}

/-- If `Y` has the density `p` and `∫ g dν ≤ 1`, the mean distance of `-log p(Y)` from `-log g(Y)`
is at most the divergence `E log (p(Y) / g(Y))` plus `2`: the mean of the positive part of
`log (g(Y) / p(Y))` is at most `E g(Y) / p(Y) ≤ 1`. -/
theorem IsDensityOf.integral_abs_neg_log_sub_le {E : Type*} [MeasurableSpace E] {ν : Measure E}
    {Y : Ω → E} {p g : E → ℝ} (h : IsDensityOf p Y μ ν)
    (hY : Measurable Y) (hg : AEMeasurable g ν) (hg₀ : ∀ x, 0 ≤ g x)
    (hg₁ : ∫⁻ x, ENNReal.ofReal (g x) ∂ν ≤ 1) (hpos : ∀ᵐ ω ∂μ, 0 < g (Y ω))
    (hint : Integrable (fun x ↦ negMulLog (p x)) ν)
    (hgint : Integrable (fun ω ↦ -log (g (Y ω))) μ) :
    ∫ ω, |-log (p (Y ω)) - -log (g (Y ω))| ∂μ ≤
      ∫ ω, -log (g (Y ω)) ∂μ - diffEntropy p ν + 2 := by
  have hi := h.integrable_neg_log hY hint
  obtain ⟨hr, hr1⟩ := h.integrable_div hY hg hg₀ hg₁
  have h1 : ∫ ω, |-log (p (Y ω)) - -log (g (Y ω))| ∂μ ≤
      ∫ ω, (2 * (g (Y ω) / p (Y ω)) - (-log (p (Y ω)) - -log (g (Y ω)))) ∂μ := by
    refine integral_mono_ae (hi.sub hgint).abs ((hr.const_mul 2).sub (hi.sub hgint)) ?_
    filter_upwards [h.ae_neg_log_le hY hpos] with ω h1
    have h2 : 0 ≤ g (Y ω) / p (Y ω) := div_nonneg (hg₀ _) (h.nonneg _)
    refine abs_le.2 ⟨by linarith, by linarith⟩
  have hd : Integrable (fun ω ↦ -log (p (Y ω)) - -log (g (Y ω))) μ := hi.sub hgint
  rw [integral_sub (hr.const_mul 2) hd, integral_sub hi hgint, integral_const_mul] at h1
  rw [h.diffEntropy_eq hY]
  linarith

section Letters

variable {A : Type*} [MeasurableSpace A] {a : Ω → A}

/-- The probability of the block `w` for the `n` successive letters `a (T^k ω)`, `k < n`. -/
noncomputable def orbitLaw (T : Ω → Ω) (a : Ω → A) (μ : Measure Ω) (n : ℕ) (w : Fin n → A) : ℝ :=
  μ.real (orbitBlock T a n ⁻¹' {w})

/-- The block of successive letters is measurable. -/
theorem measurable_orbitBlock (hT : Measurable T) (ha : Measurable a) (n : ℕ) :
    Measurable (orbitBlock T a n) :=
  Measurable.of_eval fun i ↦ ha.comp (hT.iterate i)

omit [MeasurableSpace Ω] [MeasurableSpace A] in
theorem orbitBlock_succ_eq_snoc (n : ℕ) (ω : Ω) :
    orbitBlock T a (n + 1) ω = Fin.snoc (orbitBlock T a n ω) (a (T^[n] ω)) := by
  ext i
  refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> simp [orbitBlock]

omit [MeasurableSpace Ω] [MeasurableSpace A] in
theorem orbitBlock_succ_eq_cons (n : ℕ) (ω : Ω) :
    orbitBlock T a (n + 1) ω = Fin.cons (a ω) (orbitBlock T a n (T ω)) := by
  ext i
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp [orbitBlock]

variable [Fintype A] [MeasurableSingletonClass A]

/-- The laws of the blocks of letters along the orbits of a measure-preserving map are a stationary
family. -/
theorem isStationaryLaw_orbitLaw [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ)
    (ha : Measurable a) : IsStationaryLaw (orbitLaw T a μ) where
  nonneg N w := measureReal_nonneg
  zero w := by
    have : orbitBlock T a 0 ⁻¹' {w} = Set.univ := by
      ext ω; simp [eq_iff_true_of_subsingleton]
    rw [orbitLaw, this, probReal_univ]
  sum_snoc N w := by
    have hm := measurable_orbitBlock hT.measurable ha (N + 1)
    unfold orbitLaw
    rw [← measureReal_biUnion_finset]
    · congr 1
      ext ω
      simp [orbitBlock_succ_eq_snoc, Fin.snoc_inj]
    · intro b _ c _ hbc
      refine Set.disjoint_left.2 fun ω h1 h2 ↦ hbc ?_
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at h1 h2
      exact (Fin.snoc_inj.1 (h1.symm.trans h2)).2
    · exact fun b _ ↦ hm (measurableSet_singleton _)
  sum_cons N w := by
    have hm := measurable_orbitBlock hT.measurable ha (N + 1)
    have hm' := measurable_orbitBlock hT.measurable ha N
    unfold orbitLaw
    rw [← measureReal_biUnion_finset]
    · rw [measureReal_def, measureReal_def,
        ← hT.measure_preimage (hm' (measurableSet_singleton w)).nullMeasurableSet]
      congr 2
      ext ω
      simp [orbitBlock_succ_eq_cons, Fin.cons_inj]
    · intro b _ c _ hbc
      refine Set.disjoint_left.2 fun ω h1 h2 ↦ hbc ?_
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at h1 h2
      exact (Fin.cons_inj.1 (h1.symm.trans h2)).1
    · exact fun b _ ↦ hm (measurableSet_singleton _)

/-- The law of a block of letters, as a density with respect to the counting measure. -/
theorem isDensityOf_orbitLaw [IsProbabilityMeasure μ] (hT : Measurable T)
    (ha : Measurable a) (n : ℕ) :
    IsDensityOf (orbitLaw T a μ n) (orbitBlock T a n) μ Measure.count := by
  refine ⟨fun _ ↦ measureReal_nonneg, (measurable_of_finite _).aemeasurable, ?_⟩
  refine Measure.ext_of_singleton fun w ↦ ?_
  rw [withDensity_apply _ (measurableSet_singleton w), lintegral_singleton, Measure.count_singleton,
    mul_one, Measure.map_apply (measurable_orbitBlock hT ha n) (measurableSet_singleton w),
    orbitLaw, ofReal_measureReal]

/-- The entropy of a block of letters is the expectation of `-log` of its probability. -/
theorem integral_neg_log_orbitLaw [IsProbabilityMeasure μ] (hT : Measurable T)
    (ha : Measurable a) (n : ℕ) :
    Integrable (fun ω ↦ -log (orbitLaw T a μ n (orbitBlock T a n ω))) μ ∧
      ∫ ω, -log (orbitLaw T a μ n (orbitBlock T a n ω)) ∂μ = entropy (orbitLaw T a μ n) := by
  have h := isDensityOf_orbitLaw (μ := μ) hT ha n
  have hm := measurable_orbitBlock hT ha n
  refine ⟨h.integrable_neg_log hm .of_finite, ?_⟩
  rw [← h.diffEntropy_eq hm, diffEntropy, integral_count, entropy]

/-- Almost surely every block of the orbit has a positive probability. -/
theorem ae_orbitLaw_pos [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ)
    (ha : Measurable a) :
    ∀ᵐ ω ∂μ, ∀ n j, 0 < orbitLaw T a μ n (orbitBlock T a n (T^[j] ω)) := by
  refine ae_all_iff.2 fun n ↦ ae_all_iff.2 fun j ↦ ?_
  exact (hT.iterate j).quasiMeasurePreserving.ae ((isDensityOf_orbitLaw hT.measurable ha n).ae_pos
    (measurable_orbitBlock hT.measurable ha n))

omit [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A] in
/-- The Markov chain of order `m` with the conditional probabilities of the family of laws `p`: the
first `m` letters have the law `p m`, and each further letter has, given the `m` letters before it,
its conditional probability `p (m + 1) / p m`. The value is the probability of a block of `m + k`
letters. -/
noncomputable def markovApprox (p : (N : ℕ) → (Fin N → A) → ℝ) (m : ℕ) :
    (k : ℕ) → (Fin (m + k) → A) → ℝ
  | 0, w => p m w
  | k + 1, w => markovApprox p m k (fun i ↦ w i.castSucc) *
      (p (m + 1) (fun i ↦ w ⟨k + i, by omega⟩) / p m (fun i ↦ w ⟨k + i, by omega⟩))

omit [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A] in
theorem markovApprox_nonneg {p : (N : ℕ) → (Fin N → A) → ℝ} (hp : ∀ N w, 0 ≤ p N w) (m k : ℕ)
    (w : Fin (m + k) → A) : 0 ≤ markovApprox p m k w := by
  induction k with
  | zero => exact hp _ _
  | succ k ih => exact mul_nonneg (ih _) (div_nonneg (hp _ _) (hp _ _))

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
/-- The probabilities of the blocks of `m + k` letters for the chain of order `m` have a sum at most
`1`. -/
theorem sum_markovApprox_le_one {p : (N : ℕ) → (Fin N → A) → ℝ} (hp : IsConsistentLaw p) (m k : ℕ) :
    ∑ w, markovApprox p m k w ≤ 1 := by
  induction k with
  | zero => exact (hp.sum_eq_one m).le
  | succ k ih =>
    refine le_trans (le_of_eq_of_le (sum_block_snoc (n := m + k) (markovApprox p m (k + 1))) ?_) ih
    refine Finset.sum_le_sum fun w _ ↦ ?_
    have h1 : ∀ b, markovApprox p m (k + 1) (Fin.snoc (n := m + k) w b) = markovApprox p m k w *
        (p (m + 1) (Fin.snoc (fun i : Fin m ↦ w ⟨k + i, by omega⟩) b) /
          p m (fun i ↦ w ⟨k + i, by omega⟩)) := by
      intro b
      have e1 : (fun i : Fin (m + k) ↦ (Fin.snoc w b : Fin (m + k + 1) → A) i.castSucc) = w := by
        ext i; simp
      have e2 : ∀ i : Fin m, (Fin.snoc w b : Fin (m + k + 1) → A) ⟨k + i, by omega⟩ =
          w ⟨k + i, by omega⟩ := fun i ↦
        Fin.snoc_castSucc (α := fun _ ↦ A) b w ⟨k + i, by omega⟩
      have e3 : (fun i : Fin (m + 1) ↦ (Fin.snoc w b : Fin (m + k + 1) → A) ⟨k + i, by omega⟩) =
          Fin.snoc (fun i : Fin m ↦ w ⟨k + i, by omega⟩) b := by
        ext i
        refine Fin.lastCases ?_ (fun i ↦ ?_) i
        · have : (⟨k + (Fin.last m : Fin (m + 1)), by simp; omega⟩ : Fin (m + k + 1)) =
              Fin.last (m + k) := Fin.ext (by simp; omega)
          rw [this]; simp
        · simpa using e2 i
      rw [markovApprox, e1, e3]
      simp only [e2]
    simp_rw [h1]
    rw [← Finset.mul_sum, ← Finset.sum_div, hp.sum_snoc]
    exact mul_le_of_le_one_right (markovApprox_nonneg hp.nonneg _ _ _) (div_self_le_one _)

/-- `-log` of the conditional probability of the letter `a (T^m ω)` given the `m` letters before
it. -/
noncomputable def letterCost (T : Ω → Ω) (a : Ω → A) (μ : Measure Ω) (m : ℕ) (ω : Ω) : ℝ :=
  -log (orbitLaw T a μ (m + 1) (orbitBlock T a (m + 1) ω)) -
    -log (orbitLaw T a μ m (orbitBlock T a m ω))

/-- The mean of `-log` of the conditional probability of a letter given the `m` letters before it is
the conditional entropy `F (m + 1)`. -/
theorem integral_letterCost [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ)
    (ha : Measurable a) (m : ℕ) :
    Integrable (letterCost T a μ m) μ ∧
      ∫ ω, letterCost T a μ m ω ∂μ = lawCondEntropy (orbitLaw T a μ) (m + 1) := by
  obtain ⟨h1, h2⟩ := integral_neg_log_orbitLaw (μ := μ) hT.measurable ha (m + 1)
  obtain ⟨h3, h4⟩ := integral_neg_log_orbitLaw (μ := μ) hT.measurable ha m
  refine ⟨h1.sub h3, ?_⟩
  unfold letterCost
  rw [integral_sub h1 h3, h2, h4,
    (isStationaryLaw_orbitLaw hT ha).toIsConsistentLaw.lawCondEntropy_succ]

omit [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A] in
/-- `-log` of the probability of a block for the chain of order `m` is a sum along the orbit. -/
theorem neg_log_markovApprox (m k : ℕ) {ω : Ω}
    (hω : ∀ n j, 0 < orbitLaw T a μ n (orbitBlock T a n (T^[j] ω))) :
    0 < markovApprox (orbitLaw T a μ) m k (orbitBlock T a (m + k) ω) ∧
      -log (markovApprox (orbitLaw T a μ) m k (orbitBlock T a (m + k) ω)) =
        -log (orbitLaw T a μ m (orbitBlock T a m ω)) +
          ∑ j ∈ Finset.range k, letterCost T a μ m (T^[j] ω) := by
  induction k with
  | zero => exact ⟨hω m 0, by simp [markovApprox]⟩
  | succ k ih =>
    have e : ∀ l (hl : l ≤ m + 1), (fun i : Fin l ↦ orbitBlock T a (m + (k + 1)) ω
        ⟨k + i, by omega⟩) = orbitBlock T a l (T^[k] ω) := fun l hl ↦ by
      rw [IsOrbitDensity.orbitBlock_iterate]; rfl
    have h1 := hω (m + 1) k
    have h2 := hω m k
    have h3 : markovApprox (orbitLaw T a μ) m (k + 1) (orbitBlock T a (m + (k + 1)) ω) =
        markovApprox (orbitLaw T a μ) m k (orbitBlock T a (m + k) ω) *
          (orbitLaw T a μ (m + 1) (orbitBlock T a (m + 1) (T^[k] ω)) /
            orbitLaw T a μ m (orbitBlock T a m (T^[k] ω))) := by
      rw [← e (m + 1) le_rfl, ← e m (by omega)]
      rfl
    rw [h3]
    refine ⟨mul_pos ih.1 (div_pos h1 h2), ?_⟩
    rw [log_mul ih.1.ne' (div_pos h1 h2).ne', neg_add, ih.2, Finset.sum_range_succ,
      log_div h1.ne' h2.ne', letterCost]
    ring

/-- If the averages of `φ` along the orbits converge to `g` in `L¹`, so do the sums of a fixed term
`C` and of `k` values of `φ`, divided by `m + k`, for a fixed `m`. -/
theorem tendsto_integral_abs_add_sum_div (hT : MeasurePreserving T μ μ)
    {C φ g : Ω → ℝ} (hC : Integrable C μ) (hφ : Integrable φ μ) (hg : Integrable g μ)
    (hlim : Tendsto (fun n ↦ ∫ ω, |orbitAverage T φ n ω - g ω| ∂μ) atTop (𝓝 0)) (m : ℕ) :
    Tendsto (fun k : ℕ ↦ ∫ ω, |(C ω + ∑ j ∈ Finset.range k, φ (T^[j] ω)) / (m + k : ℕ) - g ω| ∂μ)
      atTop (𝓝 0) := by
  have hz : Tendsto (fun k : ℕ ↦ (∫ ω, |C ω| ∂μ + m * ∫ ω, |g ω| ∂μ) * ((m + k : ℕ) : ℝ)⁻¹ +
      ∫ ω, |orbitAverage T φ k ω - g ω| ∂μ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ ((m + k : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_atTop_mono (fun k ↦ Nat.le_add_left k m) tendsto_id)
    simpa using (h1.const_mul (∫ ω, |C ω| ∂μ + m * ∫ ω, |g ω| ∂μ)).add hlim
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_ hz
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hn : (0 : ℝ) < ((m + k : ℕ) : ℝ) := by positivity
  have hA := integrable_orbitAverage hT hφ k
  have i1 : Integrable (fun ω ↦ |C ω|) μ := hC.abs
  have i2 : Integrable (fun ω ↦ |g ω|) μ := hg.abs
  have i3 : Integrable (fun ω ↦ |orbitAverage T φ k ω - g ω|) μ := (hA.sub hg).abs
  have i4 : Integrable (fun ω ↦ |C ω| + m * |g ω|) μ := i1.add (i2.const_mul _)
  have hs : Integrable (fun ω ↦ ∑ j ∈ Finset.range k, φ (T^[j] ω)) μ :=
    integrable_finsetSum _ fun j _ ↦ (hT.iterate j).integrable_comp_of_integrable hφ
  calc ∫ ω, |(C ω + ∑ j ∈ Finset.range k, φ (T^[j] ω)) / (m + k : ℕ) - g ω| ∂μ
      ≤ ∫ ω, ((|C ω| + m * |g ω|) * ((m + k : ℕ) : ℝ)⁻¹ + |orbitAverage T φ k ω - g ω|) ∂μ := by
        refine integral_mono (((hC.add hs).div_const _).sub hg).abs ((i4.mul_const _).add i3)
          fun ω ↦ ?_
        have e : (C ω + ∑ j ∈ Finset.range k, φ (T^[j] ω)) / (m + k : ℕ) - g ω =
            (C ω - m * g ω) * ((m + k : ℕ) : ℝ)⁻¹ +
              k * ((m + k : ℕ) : ℝ)⁻¹ * (orbitAverage T φ k ω - g ω) := by
          rw [orbitAverage]
          push_cast at hn ⊢
          field_simp
          ring
        have h1 : (k : ℝ) * ((m + k : ℕ) : ℝ)⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one hn]
          exact_mod_cast Nat.le_add_left k m
        have h2 : |C ω - m * g ω| ≤ |C ω| + m * |g ω| := by
          refine (abs_sub _ _).trans_eq ?_
          rw [abs_mul, Nat.abs_cast]
        simp only
        rw [e]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hn),
          abs_of_nonneg (mul_nonneg hk'.le (inv_pos.2 hn).le)]
        exact add_le_add (mul_le_mul_of_nonneg_right h2 (inv_pos.2 hn).le)
          (mul_le_of_le_one_left (abs_nonneg _) h1)
    _ = _ := by
        rw [integral_add (i4.mul_const _) i3, integral_mul_const, integral_add i1 (i2.const_mul _),
          integral_const_mul]

/-- **Equipartition for a stationary sequence with finitely many letters**, in `L¹`: if `P n` is the
law of the block of `n` letters `a (T^k ω)`, `k < n`, and its entropy per letter tends to `H`, then
`-log P n / n`, evaluated at the block, converges in `L¹` to a function that `T` leaves invariant,
of integral `H`. For an ergodic sequence this is the theorem of Shannon (1948) and McMillan (1953).
Proof by comparison with the Markov chains of order `m` with the conditional probabilities of the
sequence (`markovApprox`): for the chain the ergodic theorem gives the limit, and the distance to
the chain is at most `F (m + 1) - H`, `F (m + 1)` being the entropy of a letter given the `m`
letters before it. -/
theorem exists_tendsto_integral_abs_orbitLaw [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ)
    (ha : Measurable a) {H : ℝ}
    (hH : Tendsto (lawBlockEntropy (orbitLaw T a μ)) atTop (𝓝 H)) :
    ∃ G : Ω → ℝ, Integrable G μ ∧ (fun ω ↦ G (T ω)) =ᵐ[μ] G ∧ ∫ ω, G ω ∂μ = H ∧
      Tendsto (fun n : ℕ ↦ ∫ ω, |-log (orbitLaw T a μ n (orbitBlock T a n ω)) / n - G ω| ∂μ)
        atTop (𝓝 0) := by
  have hst := isStationaryLaw_orbitLaw (μ := μ) hT ha
  have hi := fun n ↦ (integral_neg_log_orbitLaw (μ := μ) hT.measurable ha n).1
  have hI := fun n ↦ (integral_neg_log_orbitLaw (μ := μ) hT.measurable ha n).2
  have hin : ∀ n : ℕ, Integrable
      (fun ω ↦ -log (orbitLaw T a μ n (orbitBlock T a n ω)) / n) μ := fun n ↦ (hi n).div_const _
  have hF : Tendsto (fun m ↦ lawCondEntropy (orbitLaw T a μ) (m + 1)) atTop (𝓝 H) := by
    obtain ⟨H', h1, h2⟩ := hst.exists_tendsto
    rw [tendsto_nhds_unique hH h2]
    exact (tendsto_add_atTop_iff_nat 1).2 h1
  obtain ⟨G, hG, hGT, hlim⟩ := exists_tendsto_integral_abs_of_invariant hT hin fun ε hε ↦ by
    obtain ⟨m, hm⟩ := (hF.eventually (gt_mem_nhds (by linarith : H < H + ε / 4))).exists
    obtain ⟨hφ, hφI⟩ := integral_letterCost (μ := μ) hT ha m
    obtain ⟨g, hg, hgT, hglim⟩ := exists_tendsto_orbitAverage hT hφ
    refine ⟨g, hg, hgT, ?_⟩
    set F := lawCondEntropy (orbitLaw T a μ) (m + 1) with hFdef
    have hF0 : 0 ≤ F := hst.toIsConsistentLaw.lawCondEntropy_nonneg _
    have hlimS := tendsto_integral_abs_add_sum_div hT (hi m) hφ hg hglim m
    -- the distance to the chain of order `m`
    have hdist : ∀ k : ℕ, 0 < k →
        ∫ ω, |-log (orbitLaw T a μ (m + k) (orbitBlock T a (m + k) ω)) / (m + k : ℕ) - g ω| ∂μ ≤
          ((entropy (orbitLaw T a μ m) + 2) * ((m + k : ℕ) : ℝ)⁻¹ + F -
            lawBlockEntropy (orbitLaw T a μ) (m + k)) +
          ∫ ω, |(-log (orbitLaw T a μ m (orbitBlock T a m ω)) +
            ∑ j ∈ Finset.range k, letterCost T a μ m (T^[j] ω)) / (m + k : ℕ) - g ω| ∂μ := by
      intro k hk
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      have hn : (0 : ℝ) < ((m + k : ℕ) : ℝ) := by positivity
      set S : Ω → ℝ := fun ω ↦ -log (orbitLaw T a μ m (orbitBlock T a m ω)) +
        ∑ j ∈ Finset.range k, letterCost T a μ m (T^[j] ω) with hS
      have hsj : ∀ j ∈ Finset.range k, Integrable (fun ω ↦ letterCost T a μ m (T^[j] ω)) μ :=
        fun j _ ↦ (hT.iterate j).integrable_comp_of_integrable hφ
      have hSi : Integrable S μ := (hi m).add (integrable_finsetSum _ hsj)
      have hSI : ∫ ω, S ω ∂μ = entropy (orbitLaw T a μ m) + k * F := by
        rw [hS, integral_add (hi m) (integrable_finsetSum _ hsj), hI, integral_finsetSum _ hsj]
        have : ∀ j ∈ Finset.range k, ∫ ω, letterCost T a μ m (T^[j] ω) ∂μ = F := fun j _ ↦ by
          rw [integral_comp_of_preserving (hT.iterate j) hφ.aestronglyMeasurable, hφI]
        rw [Finset.sum_congr rfl this]
        simp
      have hae : ∀ᵐ ω ∂μ, 0 < markovApprox (orbitLaw T a μ) m k (orbitBlock T a (m + k) ω) ∧
          -log (markovApprox (orbitLaw T a μ) m k (orbitBlock T a (m + k) ω)) = S ω := by
        filter_upwards [ae_orbitLaw_pos hT ha] with ω hω using neg_log_markovApprox m k hω
      have hd := isDensityOf_orbitLaw (μ := μ) hT.measurable ha (m + k)
      have h1 := hd.integral_abs_neg_log_sub_le (measurable_orbitBlock hT.measurable ha (m + k))
        (g := markovApprox (orbitLaw T a μ) m k) (measurable_of_finite _).aemeasurable
        (markovApprox_nonneg hst.nonneg m k) (by
          rw [lintegral_count, tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun w _ ↦
            markovApprox_nonneg hst.nonneg m k w, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (sum_markovApprox_le_one hst.toIsConsistentLaw m k))
        (hae.mono fun ω h ↦ h.1) .of_finite (hSi.congr (hae.mono fun ω h ↦ h.2.symm))
      rw [integral_congr_ae (hae.mono fun ω h ↦ h.2), hSI, diffEntropy, integral_count] at h1
      have h2 : ∫ ω, |-log (orbitLaw T a μ (m + k) (orbitBlock T a (m + k) ω)) / (m + k : ℕ) -
          S ω / (m + k : ℕ)| ∂μ ≤ (entropy (orbitLaw T a μ m) + k * F -
            entropy (orbitLaw T a μ (m + k)) + 2) * ((m + k : ℕ) : ℝ)⁻¹ := by
        have e : ∀ᵐ ω ∂μ, |-log (orbitLaw T a μ (m + k) (orbitBlock T a (m + k) ω)) / (m + k : ℕ) -
            S ω / (m + k : ℕ)| = |-log (orbitLaw T a μ (m + k) (orbitBlock T a (m + k) ω)) -
              -log (markovApprox (orbitLaw T a μ) m k (orbitBlock T a (m + k) ω))| *
                ((m + k : ℕ) : ℝ)⁻¹ := by
          filter_upwards [hae] with ω h
          rw [h.2, ← sub_div, abs_div, abs_of_pos hn, div_eq_mul_inv]
        rw [integral_congr_ae e, integral_mul_const]
        gcongr
        exact h1
      refine (integral_abs_sub_le_add (hin (m + k)) (hSi.div_const _) hg).trans
        (add_le_add_left (h2.trans ?_) _)
      have h3 : k * F * ((m + k : ℕ) : ℝ)⁻¹ ≤ F := by
        rw [mul_right_comm, ← div_eq_mul_inv]
        refine mul_le_of_le_one_left hF0 ((div_le_one hn).2 ?_)
        exact_mod_cast Nat.le_add_left k m
      rw [lawBlockEntropy, div_eq_mul_inv]
      linarith
    -- the limit of the bound
    have hshift : Tendsto (fun k : ℕ ↦ m + k) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ Nat.le_add_left k m) tendsto_id
    have h1 := ((((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hshift).const_mul
      (entropy (orbitLaw T a μ m) + 2)).add_const F).sub (hH.comp hshift) |>.add hlimS
    have h2 : ∀ᶠ k : ℕ in atTop, ∫ ω, |-log (orbitLaw T a μ (m + k)
        (orbitBlock T a (m + k) ω)) / (m + k : ℕ) - g ω| ∂μ < ε := by
      have hlt : (entropy (orbitLaw T a μ m) + 2) * 0 + F - H + 0 < ε := by linarith
      filter_upwards [h1.eventually (gt_mem_nhds hlt), eventually_gt_atTop 0] with k h3 h4
      exact (hdist k h4).trans_lt h3
    filter_upwards [(tendsto_sub_atTop_nat m).eventually h2, eventually_ge_atTop m] with n h3 h4
    rwa [Nat.add_sub_cancel' h4] at h3
  refine ⟨G, hG, hGT, ?_, hlim⟩
  refine tendsto_nhds_unique (tendsto_integral_of_tendsto_integral_abs_sub hin hG hlim) ?_
  refine hH.congr fun n ↦ ?_
  rw [integral_div, hI, lawBlockEntropy]

end Letters

section Divergence

/-- The divergence of `P` from `Q` is at most the lower limit of the divergences of their images
under maps `C m` that generate finer and finer σ-algebras, whose supremum is the whole σ-algebra: in
particular for finer and finer partitions into cells. The densities of the images are the
conditional expectations of `dP/dQ`, which converge almost everywhere (Lévy's theorem), and Fatou's
lemma applies to `r log r + 1 - r ≥ 0`. -/
theorem klDiv_le_liminf_klDiv_map {E : Type*} [mE : MeasurableSpace E] {P Q : Measure E}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) {K : ℕ → Type*}
    [mK : ∀ m, MeasurableSpace (K m)] {C : (m : ℕ) → E → K m} (hC : ∀ m, Measurable (C m))
    (hmono : Monotone fun m ↦ (mK m).comap (C m)) (hgen : ⨆ m, (mK m).comap (C m) = mE) :
    klDiv P Q ≤ liminf (fun m ↦ klDiv (P.map (C m)) (Q.map (C m))) atTop := by
  set ℱ : Filtration ℕ mE := ⟨fun m ↦ (mK m).comap (C m), hmono, fun m ↦ (hC m).comap_le⟩ with hℱ
  set r : E → ℝ := fun y ↦ (P.rnDeriv Q y).toReal with hrdef
  have hr : Integrable r Q := Measure.integrable_toReal_rnDeriv
  have hlim : ∀ᵐ y ∂Q, Tendsto (fun m ↦ (Q[r | ℱ m]) y) atTop (𝓝 (r y)) := by
    refine hr.tendsto_ae_condExp ?_
    rw [show (⨆ n, ℱ n) = mE from hgen]
    exact (Measure.measurable_rnDeriv P Q).ennreal_toReal.stronglyMeasurable
  have hmap : ∀ᵐ y ∂Q, ∀ m, ((P.map (C m)).rnDeriv (Q.map (C m)) (C m y)).toReal =
      (Q[r | ℱ m]) y := by
    refine ae_all_iff.2 fun m ↦ ?_
    exact toReal_rnDeriv_map hPQ (hC m)
  have hm : ∀ m, Measurable fun z ↦
      ENNReal.ofReal (klFun ((P.map (C m)).rnDeriv (Q.map (C m)) z).toReal) := fun m ↦
    (measurable_klFun.comp (Measure.measurable_rnDeriv _ _).ennreal_toReal).ennreal_ofReal
  rw [klDiv_eq_lintegral_klFun_of_ac hPQ]
  calc ∫⁻ y, ENNReal.ofReal (klFun (P.rnDeriv Q y).toReal) ∂Q
      = ∫⁻ y, liminf (fun m ↦ ENNReal.ofReal
          (klFun ((P.map (C m)).rnDeriv (Q.map (C m)) (C m y)).toReal)) atTop ∂Q := by
        refine lintegral_congr_ae ?_
        filter_upwards [hlim, hmap] with y h1 h2
        refine (Tendsto.liminf_eq ?_).symm
        simp only [h2]
        exact (ENNReal.continuous_ofReal.tendsto _).comp ((continuous_klFun.tendsto _).comp h1)
    _ ≤ liminf (fun m ↦ ∫⁻ y, ENNReal.ofReal
          (klFun ((P.map (C m)).rnDeriv (Q.map (C m)) (C m y)).toReal) ∂Q) atTop :=
        lintegral_liminf_le fun m ↦ (hm m).comp (hC m)
    _ = _ := by
        congr 1
        funext m
        rw [klDiv_eq_lintegral_klFun_of_ac (hPQ.map (hC m)), lintegral_map (hm m) (hC m)]

/-- The divergence of the law of a block of `n` values `z (T^k ω)` from the product of the laws of
its values is `n H(u) - H(r)`, and is not negative, if `r` is the density of the block with respect
to a measure `R`, and the product of `n` copies of `u` is the density of the product law. -/
theorem klDiv_map_orbitBlock_pi {E : Type*} [MeasurableSpace E] {n : ℕ}
    {R : Measure (Fin n → E)} [SigmaFinite R] [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) {z : Ω → E} (hz : Measurable z) {u : E → ℝ} (hu : Measurable u)
    (hu₀ : ∀ y, 0 ≤ u y) (hupos : ∀ᵐ ω ∂μ, 0 < u (z ω))
    (hui : Integrable (fun ω ↦ -log (u (z ω))) μ)
    (hpi : Measure.pi (fun _ : Fin n ↦ μ.map z) =
      R.withDensity fun y ↦ ENNReal.ofReal (∏ i, u (y i)))
    {r : (Fin n → E) → ℝ} (hr : IsDensityOf r (orbitBlock T z n) μ R)
    (hri : Integrable (fun y ↦ negMulLog (r y)) R) :
    klDiv (μ.map (orbitBlock T z n)) (Measure.pi fun _ : Fin n ↦ μ.map z) =
        ENNReal.ofReal (n * ∫ ω, -log (u (z ω)) ∂μ - diffEntropy r R) ∧
      0 ≤ n * ∫ ω, -log (u (z ω)) ∂μ - diffEntropy r R := by
  have hY := measurable_orbitBlock hT.measurable hz n
  have hgm : Measurable fun y : Fin n → E ↦ ∏ i, u (y i) :=
    Finset.measurable_fun_prod _ fun i _ ↦ hu.comp (measurable_pi_apply i)
  have hg₀ : ∀ y : Fin n → E, 0 ≤ ∏ i, u (y i) := fun y ↦ Finset.prod_nonneg fun i _ ↦ hu₀ _
  have hgd : IsProbDensity (fun y : Fin n → E ↦ ∏ i, u (y i)) R :=
    (⟨hg₀, hgm.aemeasurable, by rw [Measure.map_id]; exact hpi⟩ :
      IsDensityOf _ id (Measure.pi fun _ : Fin n ↦ μ.map z) R).isProbDensity measurable_id
  have hall : ∀ᵐ ω ∂μ, ∀ i : Fin n, 0 < u (orbitBlock T z n ω i) :=
    ae_all_iff.2 fun i ↦ (hT.iterate i).quasiMeasurePreserving.ae hupos
  have hgpos : ∀ᵐ ω ∂μ, 0 < ∏ i, u (orbitBlock T z n ω i) :=
    hall.mono fun ω h ↦ Finset.prod_pos fun i _ ↦ h i
  have hki : ∀ i ∈ Finset.univ, Integrable (fun ω ↦ -log (u (orbitBlock T z n ω i))) μ :=
    fun i _ ↦ (hT.iterate (i : Fin n)).integrable_comp_of_integrable hui
  have hlog : ∀ᵐ ω ∂μ, -log (∏ i, u (orbitBlock T z n ω i)) =
      ∑ i, -log (u (orbitBlock T z n ω i)) := hall.mono fun ω h ↦ by
    rw [log_prod fun i _ ↦ (h i).ne', Finset.sum_neg_distrib]
  have hgi : Integrable (fun ω ↦ -log (∏ i, u (orbitBlock T z n ω i))) μ :=
    (integrable_finsetSum _ hki).congr (hlog.mono fun ω h ↦ h.symm)
  have hgI : ∫ ω, -log (∏ i, u (orbitBlock T z n ω i)) ∂μ = n * ∫ ω, -log (u (z ω)) ∂μ := by
    rw [integral_congr_ae hlog, integral_finsetSum _ hki]
    have : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∫ ω, -log (u (orbitBlock T z n ω i)) ∂μ =
        ∫ ω, -log (u (z ω)) ∂μ := fun i _ ↦
      integral_comp_of_preserving (hT.iterate i) (f := fun ω ↦ -log (u (z ω)))
        hui.aestronglyMeasurable
    rw [Finset.sum_congr rfl this]
    simp
  have hrl := hr.integrable_neg_log hY hri
  have hle : ∫⁻ y, ENNReal.ofReal (∏ i, u (y i)) ∂R ≤ 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hgd.2.1 (ae_of_all _ hg₀), hgd.2.2,
      ENNReal.ofReal_one]
  refine ⟨?_, sub_nonneg.2 (hgI ▸ hr.diffEntropy_le hY hgm.aemeasurable hg₀ hle hgpos hri hgi)⟩
  have hratio : ∀ᵐ ω ∂μ, -log (∏ i, u (orbitBlock T z n ω i)) - -log (r (orbitBlock T z n ω)) =
      log (r (orbitBlock T z n ω) / ∏ i, u (orbitBlock T z n ω i)) := by
    filter_upwards [hgpos, hr.ae_pos hY] with ω h1 h2
    rw [log_div h2.ne' h1.ne']
    ring
  have hrm : AEMeasurable (fun y ↦ log (r y / ∏ i, u (y i))) R :=
    measurable_log.comp_aemeasurable (hr.aemeasurable.div hgm.aemeasurable)
  have h₀ : ∀ᵐ y ∂R, ∏ i, u (y i) = 0 → r y = 0 := by
    have h1 : ∀ᵐ y ∂μ.map (orbitBlock T z n), 0 < ∏ i, u (y i) :=
      (ae_map_iff hY.aemeasurable (measurableSet_lt measurable_const hgm)).2 hgpos
    rw [hr.map_eq, ae_withDensity_iff' hr.aemeasurable.ennreal_ofReal] at h1
    filter_upwards [h1] with y h2 h3
    by_contra h4
    exact absurd h3 (h2 (by simpa using lt_of_le_of_ne (hr.nonneg y) (Ne.symm h4))).ne'
  rw [hr.map_eq, hpi, klDiv_withDensity_ofReal (hr.isProbDensity hY) hgd h₀
    ((hr.integrable_comp_iff hY hrm).1 ((hgi.sub hrl).congr hratio)), ← hr.integral_comp hY hrm,
    ← integral_congr_ae hratio, integral_sub hgi hrl, hgI, hr.diffEntropy_eq hY]

end Divergence

section Cells

/-- The cells of the line. The first `m` rational numbers, in a fixed enumeration, cut the line into
intervals; `lineCell m t` is the interval that contains `t`, given by the answers to `t ≤ q` for
those `m` numbers `q`. The rational numbers being dense, every bounded part of the line is, for
large `m`, divided into intervals as small as one likes. -/
noncomputable def lineCell (m : ℕ) (t : ℝ) : Fin m → Bool :=
  fun j ↦ decide (t ≤ (Denumerable.ofNat ℚ j : ℝ))

theorem measurable_lineCell (m : ℕ) : Measurable (lineCell m) := by
  refine Measurable.of_eval fun j ↦ measurable_to_bool ?_
  have : (fun t ↦ lineCell m t j) ⁻¹' {true} = Set.Iic (Denumerable.ofNat ℚ j : ℝ) := by
    ext t; simp [lineCell]
  rw [this]
  exact measurableSet_Iic

/-- The products of the cells of `lineCell m` are divided further when `m` increases. -/
theorem monotone_comap_lineCell (n : ℕ) : Monotone fun m ↦
    (inferInstance : MeasurableSpace (Fin n → Fin m → Bool)).comap
      fun (y : Fin n → ℝ) i ↦ lineCell m (y i) := by
  intro m m' hm
  have h : (fun (y : Fin n → ℝ) i ↦ lineCell m (y i)) =
      (fun (w : Fin n → Fin m' → Bool) i (j : Fin m) ↦ w i ⟨j, j.2.trans_le hm⟩) ∘
        fun (y : Fin n → ℝ) i ↦ lineCell m' (y i) := rfl
  simp only
  rw [h, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_of_finite _).comap_le

/-- The products of the cells of `lineCell m`, for all `m`, generate the Borel sets of `ℝⁿ`. -/
theorem iSup_comap_lineCell (n : ℕ) :
    ⨆ m, (inferInstance : MeasurableSpace (Fin n → Fin m → Bool)).comap
      (fun (y : Fin n → ℝ) i ↦ lineCell m (y i)) = MeasurableSpace.pi := by
  have hm : ∀ m, Measurable fun (y : Fin n → ℝ) i ↦ lineCell m (y i) := fun m ↦
    Measurable.of_eval fun i ↦ (measurable_lineCell m).comp (measurable_pi_apply i)
  refine le_antisymm (iSup_le fun m ↦ (hm m).comap_le) (iSup_le fun i ↦ ?_)
  have hb : Real.measurableSpace = .generateFrom (⋃ a : ℚ, {Set.Iic (a : ℝ)}) :=
    BorelSpace.measurable_eq.trans Real.borel_eq_generateFrom_Iic_rat
  simp only
  rw [hb, MeasurableSpace.comap_generateFrom]
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨s, hs, rfl⟩
  simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hs
  obtain ⟨q, rfl⟩ := hs
  refine MeasurableSpace.measurableSet_iSup.2 ?_
  refine MeasurableSpace.measurableSet_generateFrom ?_
  obtain ⟨j, rfl⟩ : ∃ j, Denumerable.ofNat ℚ j = q := ⟨_, Denumerable.ofNat_encode q⟩
  refine ⟨j + 1, {w | w i ⟨j, Nat.lt_succ_self _⟩ = true}, (Set.toFinite _).measurableSet, ?_⟩
  ext y
  simp [lineCell]

end Cells

section LetterProduct

variable {A : Type*} [MeasurableSpace A] {a : Ω → A}

omit [MeasurableSpace Ω] [MeasurableSpace A] in
theorem orbitBlock_one (ω : Ω) : orbitBlock T a 1 ω = fun _ ↦ a ω := by
  ext i
  simp [orbitBlock, Fin.eq_zero i]

variable [Fintype A] [MeasurableSingletonClass A]

/-- The product of `n` copies of the law of a letter, as a density with respect to the counting
measure. -/
theorem pi_map_eq_withDensity_orbitLaw [IsProbabilityMeasure μ] (ha : Measurable a) (n : ℕ) :
    Measure.pi (fun _ : Fin n ↦ μ.map a) = Measure.count.withDensity fun w ↦
      ENNReal.ofReal (∏ i, orbitLaw T a μ 1 fun _ ↦ w i) := by
  refine Measure.ext_of_singleton fun w ↦ ?_
  unfold orbitLaw
  rw [Measure.pi_singleton, withDensity_apply _ (measurableSet_singleton w), lintegral_singleton,
    Measure.count_singleton, mul_one, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ measureReal_nonneg]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Measure.map_apply ha (measurableSet_singleton _), ofReal_measureReal]
  congr 1
  ext ω
  simp [orbitBlock_one, funext_iff]

/-- The divergence of the law of a block of `n` letters from the product of the laws of its letters
is `n H(P 1) - H(P n)`, and is not negative. -/
theorem klDiv_map_orbitBlock_orbitLaw [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ)
    (ha : Measurable a) (n : ℕ) :
    klDiv (μ.map (orbitBlock T a n)) (Measure.pi fun _ : Fin n ↦ μ.map a) =
        ENNReal.ofReal (n * entropy (orbitLaw T a μ 1) - entropy (orbitLaw T a μ n)) ∧
      0 ≤ n * entropy (orbitLaw T a μ 1) - entropy (orbitLaw T a μ n) := by
  obtain ⟨h1, h2⟩ := integral_neg_log_orbitLaw (μ := μ) hT.measurable ha 1
  simp only [orbitBlock_one] at h1 h2
  have hpos : ∀ᵐ ω ∂μ, 0 < orbitLaw T a μ 1 fun _ ↦ a ω := by
    filter_upwards [ae_orbitLaw_pos hT ha] with ω hω
    simpa [orbitBlock_one] using hω 1 0
  have h := klDiv_map_orbitBlock_pi hT ha (u := fun l ↦ orbitLaw T a μ 1 fun _ ↦ l)
    (measurable_of_finite _) (fun _ ↦ measureReal_nonneg) hpos h1
    (pi_map_eq_withDensity_orbitLaw (T := T) ha n) (isDensityOf_orbitLaw hT.measurable ha n)
    .of_finite
  rwa [h2, diffEntropy, integral_count] at h

end LetterProduct

namespace IsOrbitDensity

variable {x : Ω → ℝ} {p : (n : ℕ) → (Fin n → ℝ) → ℝ} {H : ℝ}

/-- One sample has the density `t ↦ p 1 t`. -/
theorem isDensityOf_sample (h : IsOrbitDensity T x p μ) :
    IsDensityOf (fun t ↦ p 1 fun _ ↦ t) x μ volume := by
  have hm : Measurable fun t : ℝ ↦ p 1 fun _ ↦ t :=
    (h.measurable 1).comp (Measurable.of_eval fun _ ↦ measurable_id)
  refine ⟨fun t ↦ h.nonneg 1 _, hm.aemeasurable, ?_⟩
  have hv := volume_preserving_funUnique (Fin 1) ℝ
  have hx : x = MeasurableEquiv.funUnique (Fin 1) ℝ ∘ orbitBlock T x 1 := by
    ext ω; simp [orbitBlock]
  conv_lhs => rw [hx]
  rw [← Measure.map_map hv.measurable (h.measurable_orbitBlock 1), (h.isDensityOf 1).map_eq]
  ext s hs
  rw [Measure.map_apply hv.measurable hs, withDensity_apply _ (hv.measurable hs),
    withDensity_apply _ hs, ← hv.setLIntegral_comp_preimage hs hm.ennreal_ofReal]
  refine lintegral_congr fun y ↦ ?_
  congr 3
  ext i
  simp [Fin.eq_zero i]

/-- The entropy of one sample is the expectation of `-log p 1`. -/
theorem integral_neg_log_sample (h : IsOrbitDensity T x p μ) :
    Integrable (fun ω ↦ -log (p 1 fun _ ↦ x ω)) μ ∧
      ∫ ω, -log (p 1 fun _ ↦ x ω) ∂μ = diffEntropy (p 1) := by
  have h1 := h.integrable_cost 1
  have h2 := (h.isDensityOf 1).diffEntropy_eq (h.measurable_orbitBlock 1)
  simp only [orbitBlock_one] at h1 h2
  exact ⟨h1, h2.symm⟩

/-- The product of `n` copies of the law of a sample has the product density. -/
theorem pi_map_eq_withDensity [IsProbabilityMeasure μ] (h : IsOrbitDensity T x p μ) (n : ℕ) :
    Measure.pi (fun _ : Fin n ↦ μ.map x) =
      volume.withDensity fun y ↦ ENNReal.ofReal (∏ i, p 1 fun _ ↦ y i) := by
  rw [h.isDensityOf_sample.map_eq]
  exact pi_withDensity_ofReal n (fun _ ↦ h.nonneg _ _)
    (h.isDensityOf_sample.isProbDensity h.measurable_sample).2.1

/-- The divergence of the law of `n` samples from the product of their laws is
`n H(p 1) - H(p n)`. -/
theorem klDiv_map_orbitBlock [IsProbabilityMeasure μ] (h : IsOrbitDensity T x p μ) (n : ℕ) :
    klDiv (μ.map (orbitBlock T x n)) (Measure.pi fun _ : Fin n ↦ μ.map x) =
        ENNReal.ofReal (n * diffEntropy (p 1) - diffEntropy (p n)) := by
  obtain ⟨h1, h2⟩ := h.integral_neg_log_sample
  rw [← h2]
  exact (klDiv_map_orbitBlock_pi h.preserving h.measurable_sample
    ((h.measurable 1).comp (Measurable.of_eval fun _ ↦ measurable_id)) (fun _ ↦ h.nonneg _ _)
    (h.isDensityOf_sample.ae_pos h.measurable_sample) h1 (h.pi_map_eq_withDensity n)
    (h.isDensityOf n) (h.integrable n)).1

/-- Small cells keep nearly the whole divergence of `n` samples from independent ones: for a fixed
`n` and `δ > 0` there are cells for which the divergence `n H(P 1) - H(P n)` of the law `P n` of the
cells of the samples exceeds `n H(p 1) - H(p n) - δ`. -/
theorem exists_lineCell [IsProbabilityMeasure μ] (h : IsOrbitDensity T x p μ) (n : ℕ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ m, n * diffEntropy (p 1) - diffEntropy (p n) - δ <
      n * entropy (orbitLaw T (lineCell m ∘ x) μ 1) -
        entropy (orbitLaw T (lineCell m ∘ x) μ n) := by
  by_contra! hcon
  set D := n * diffEntropy (p 1) - diffEntropy (p n) with hD
  set P := μ.map (orbitBlock T x n) with hP
  set Q := Measure.pi fun _ : Fin n ↦ μ.map x with hQ
  have hx := h.measurable_sample
  have hY := h.measurable_orbitBlock n
  have hkl : klDiv P Q = ENNReal.ofReal D := h.klDiv_map_orbitBlock n
  have hac : P ≪ Q := (klDiv_ne_top_iff.1 (hkl ▸ ENNReal.ofReal_ne_top)).1
  set C : (m : ℕ) → (Fin n → ℝ) → Fin n → Fin m → Bool := fun m y i ↦ lineCell m (y i) with hC
  have hCm : ∀ m, Measurable (C m) := fun m ↦
    Measurable.of_eval fun i ↦ (measurable_lineCell m).comp (measurable_pi_apply i)
  have h1 := klDiv_le_liminf_klDiv_map hac hCm (monotone_comap_lineCell n) (iSup_comap_lineCell n)
  have h2 : ∀ m, 0 ≤ D - δ ∧ klDiv (P.map (C m)) (Q.map (C m)) ≤ ENNReal.ofReal (D - δ) := by
    intro m
    have h3 := klDiv_map_orbitBlock_orbitLaw h.preserving ((measurable_lineCell m).comp hx) n
    have h4 : P.map (C m) = μ.map (orbitBlock T (lineCell m ∘ x) n) := by
      rw [hP, Measure.map_map (hCm m) hY]; rfl
    have h5 : Q.map (C m) = Measure.pi fun _ : Fin n ↦ μ.map (lineCell m ∘ x) := by
      rw [hQ, Measure.pi_map_pi fun _ ↦ (measurable_lineCell m).aemeasurable]
      simp only [Measure.map_map (measurable_lineCell m) hx]
    rw [h4, h5, h3.1]
    exact ⟨h3.2.trans (hcon m), ENNReal.ofReal_le_ofReal (hcon m)⟩
  have h6 : klDiv P Q ≤ ENNReal.ofReal (D - δ) :=
    h1.trans ((liminf_le_liminf (Eventually.of_forall fun m ↦ (h2 m).2)).trans_eq (liminf_const _))
  rw [hkl, ENNReal.ofReal_le_ofReal_iff (h2 0).1] at h6
  linarith

/-- The density `P n (c y₁, …, c yₙ) ∏ᵢ p 1 (yᵢ) / P 1 (c yᵢ)`, where `c y` is the cell of `y` and
`P n` the law of the cells of `n` samples. It gives to each product of cells the probability that it
has for `n` samples; given their cells, the samples are independent, each with its law given its
cell. -/
noncomputable def cellDensity {A : Type*} (T : Ω → Ω) (x : Ω → ℝ) (p : (n : ℕ) → (Fin n → ℝ) → ℝ)
    (μ : Measure Ω) (c : ℝ → A) (n : ℕ) (y : Fin n → ℝ) : ℝ :=
  orbitLaw T (c ∘ x) μ n (fun i ↦ c (y i)) *
    ∏ i, ((p 1 fun _ ↦ y i) / orbitLaw T (c ∘ x) μ 1 fun _ ↦ c (y i))

section CellDensity

variable {A : Type*} [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A] {c : ℝ → A}

omit [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A] in
theorem cellDensity_nonneg (h : IsOrbitDensity T x p μ) (n : ℕ) (y : Fin n → ℝ) :
    0 ≤ cellDensity T x p μ c n y :=
  mul_nonneg measureReal_nonneg (Finset.prod_nonneg fun _ _ ↦
    div_nonneg (h.nonneg _ _) measureReal_nonneg)

theorem measurable_cellDensity (h : IsOrbitDensity T x p μ) (hc : Measurable c) (n : ℕ) :
    Measurable (cellDensity T x p μ c n) := by
  have h1 : Measurable fun (y : Fin n → ℝ) i ↦ c (y i) :=
    Measurable.of_eval fun i ↦ hc.comp (measurable_pi_apply i)
  refine ((measurable_of_finite (orbitLaw T (c ∘ x) μ n)).comp h1).mul
    (Finset.measurable_fun_prod _ fun i _ ↦ ?_)
  refine ((h.measurable 1).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply i)).div ?_
  exact (measurable_of_finite fun l ↦ orbitLaw T (c ∘ x) μ 1 fun _ ↦ l).comp
    (hc.comp (measurable_pi_apply i))

/-- The density of the cells has integral at most `1`: under the product of the laws of the samples,
the cells are independent. -/
theorem lintegral_cellDensity_le_one [IsProbabilityMeasure μ] (h : IsOrbitDensity T x p μ)
    (hc : Measurable c) (n : ℕ) : ∫⁻ y, ENNReal.ofReal (cellDensity T x p μ c n y) ≤ 1 := by
  have hx := h.measurable_sample
  have ha : Measurable (c ∘ x) := hc.comp hx
  have hst := isStationaryLaw_orbitLaw (μ := μ) h.preserving ha
  set F : (Fin n → A) → ℝ := fun w ↦
    orbitLaw T (c ∘ x) μ n w / ∏ i, orbitLaw T (c ∘ x) μ 1 fun _ ↦ w i with hF
  have hC : Measurable fun (y : Fin n → ℝ) i ↦ c (y i) :=
    Measurable.of_eval fun i ↦ hc.comp (measurable_pi_apply i)
  have hum : Measurable fun y : Fin n → ℝ ↦ ENNReal.ofReal (∏ i, p 1 fun _ ↦ y i) :=
    (Finset.measurable_fun_prod _ fun i _ ↦
      (h.measurable 1).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply i)).ennreal_ofReal
  have hFm : Measurable fun w ↦ ENNReal.ofReal (F w) := measurable_of_finite _
  have hQ := pi_map_eq_withDensity_orbitLaw (T := T) (μ := μ) ha n
  calc ∫⁻ y, ENNReal.ofReal (cellDensity T x p μ c n y)
      = ∫⁻ y : Fin n → ℝ, ENNReal.ofReal (∏ i, p 1 fun _ ↦ y i) *
          ENNReal.ofReal (F fun i ↦ c (y i)) := by
        refine lintegral_congr fun y ↦ ?_
        rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ h.nonneg _ _), cellDensity,
          Finset.prod_div_distrib]
        congr 1
        simp only [hF]
        ring
    _ = ∫⁻ w, ENNReal.ofReal (F w) ∂Measure.pi fun _ : Fin n ↦ μ.map (c ∘ x) := by
        have h1 : (Measure.pi fun _ : Fin n ↦ μ.map (c ∘ x)) =
            (Measure.pi fun _ : Fin n ↦ μ.map x).map fun y i ↦ c (y i) := by
          rw [Measure.pi_map_pi fun _ ↦ hc.aemeasurable]
          simp only [Measure.map_map hc hx]
        rw [h1, lintegral_map hFm hC, h.pi_map_eq_withDensity n]
        exact (lintegral_withDensity_eq_lintegral_mul volume hum (hFm.comp hC)).symm
    _ = ∑ w, ENNReal.ofReal (∏ i, orbitLaw T (c ∘ x) μ 1 fun _ ↦ w i) * ENNReal.ofReal (F w) := by
        rw [hQ, lintegral_withDensity_eq_lintegral_mul _ (measurable_of_finite _) hFm,
          lintegral_count, tsum_fintype]
        rfl
    _ ≤ ∑ w, ENNReal.ofReal (orbitLaw T (c ∘ x) μ n w) := by
        refine Finset.sum_le_sum fun w _ ↦ ?_
        have h1 : 0 ≤ ∏ i, orbitLaw T (c ∘ x) μ 1 fun _ ↦ w i :=
          Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg
        rw [← ENNReal.ofReal_mul h1]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [hF]
        rw [← mul_div_assoc, mul_comm, mul_div_assoc]
        exact mul_le_of_le_one_right measureReal_nonneg (div_self_le_one _)
    _ = 1 := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun w _ ↦ hst.nonneg n w,
          hst.toIsConsistentLaw.sum_eq_one n, ENNReal.ofReal_one]

/-- `-log` of the density of the sample `x ω` given its cell. -/
noncomputable def cellCost (T : Ω → Ω) (x : Ω → ℝ) (p : (n : ℕ) → (Fin n → ℝ) → ℝ)
    (μ : Measure Ω) (c : ℝ → A) (ω : Ω) : ℝ :=
  -log (p 1 fun _ ↦ x ω) - -log (orbitLaw T (c ∘ x) μ 1 fun _ ↦ c (x ω))

/-- The mean of `-log` of the density of a sample given its cell is `H(p 1) - H(P 1)`. -/
theorem integral_cellCost [IsProbabilityMeasure μ] (h : IsOrbitDensity T x p μ)
    (hc : Measurable c) : Integrable (cellCost T x p μ c) μ ∧
      ∫ ω, cellCost T x p μ c ω ∂μ = diffEntropy (p 1) - entropy (orbitLaw T (c ∘ x) μ 1) := by
  obtain ⟨h1, h2⟩ := h.integral_neg_log_sample
  obtain ⟨h3, h4⟩ := integral_neg_log_orbitLaw (μ := μ) h.preserving.measurable
    (hc.comp h.measurable_sample) 1
  simp only [orbitBlock_one, Function.comp_apply] at h3 h4
  refine ⟨h1.sub h3, ?_⟩
  unfold cellCost
  rw [integral_sub h1 h3, h2, h4]

/-- `-log` of the density of the cells is `-log` of the probability of the cells plus a sum along
the orbit. -/
theorem ae_neg_log_cellDensity [IsProbabilityMeasure μ] (h : IsOrbitDensity T x p μ)
    (hc : Measurable c) (n : ℕ) : ∀ᵐ ω ∂μ, 0 < cellDensity T x p μ c n (orbitBlock T x n ω) ∧
      -log (cellDensity T x p μ c n (orbitBlock T x n ω)) =
        -log (orbitLaw T (c ∘ x) μ n (orbitBlock T (c ∘ x) n ω)) +
          ∑ j ∈ Finset.range n, cellCost T x p μ c (T^[j] ω) := by
  filter_upwards [h.ae_pos, ae_orbitLaw_pos h.preserving (hc.comp h.measurable_sample)] with ω h1 h2
  have h3 : ∀ j, 0 < p 1 fun _ ↦ x (T^[j] ω) := fun j ↦ by
    have h4 := h1 1 j
    have e : (fun i : Fin 1 ↦ x (T^[j + i] ω)) = fun _ ↦ x (T^[j] ω) := by
      ext i; simp [Fin.eq_zero i]
    rwa [e] at h4
  have h4 : ∀ j, 0 < orbitLaw T (c ∘ x) μ 1 fun _ ↦ c (x (T^[j] ω)) := fun j ↦ by
    simpa only [orbitBlock_one, Function.comp_apply] using h2 1 j
  have h5 : 0 < orbitLaw T (c ∘ x) μ n (orbitBlock T (c ∘ x) n ω) := by simpa using h2 n 0
  have e : cellDensity T x p μ c n (orbitBlock T x n ω) =
      orbitLaw T (c ∘ x) μ n (orbitBlock T (c ∘ x) n ω) * ∏ i : Fin n,
        ((p 1 fun _ ↦ x (T^[i] ω)) / orbitLaw T (c ∘ x) μ 1 fun _ ↦ c (x (T^[i] ω))) := rfl
  have h6 : ∀ i : Fin n, 0 < (p 1 fun _ ↦ x (T^[i] ω)) /
      orbitLaw T (c ∘ x) μ 1 fun _ ↦ c (x (T^[i] ω)) := fun i ↦ div_pos (h3 i) (h4 i)
  have h7 : 0 < ∏ i : Fin n, ((p 1 fun _ ↦ x (T^[i] ω)) /
      orbitLaw T (c ∘ x) μ 1 fun _ ↦ c (x (T^[i] ω))) := Finset.prod_pos fun i _ ↦ h6 i
  rw [e]
  refine ⟨mul_pos h5 h7, ?_⟩
  rw [log_mul h5.ne' h7.ne', neg_add, log_prod fun i _ ↦ (h6 i).ne', ← Finset.sum_neg_distrib,
    Finset.sum_range]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [log_div (h3 i).ne' (h4 i).ne', cellCost]
  ring

end CellDensity

/-- **Equipartition in `L¹` for densities**, without ergodicity: if the block densities `p n` have
finite entropies and `H(p n) / n → H`, then `-log p n / n`, evaluated at the block, converges in
`L¹` to an integrable function that `T` leaves invariant up to a null set, of integral `H`. The
convergence in `L¹`, for densities with respect to the law of a Markov chain, is due to Moy (1961);
Kieffer (1974) has a simple proof.

Proof by a division into small cells. The logarithm of the density of the cells (`cellDensity`),
divided by `n`, converges in `L¹` to an invariant function, by the property for finitely many
letters (`exists_tendsto_integral_abs_orbitLaw`) and the ergodic theorem. The distance in `L¹` of
`-log p n / n` from it is at most the divergence of `p n` from the density of the cells, divided by
`n`, plus `2 / n`; for large `n` this is less than `ε` if the cells are small (`exists_lineCell`).
`exists_tendsto_integral_abs_infoRate_of_blockMixture` has the same conclusion without cells. -/
theorem exists_tendsto_integral_abs_infoRate [IsProbabilityMeasure μ]
    (h : IsOrbitDensity T x p μ)
    (hH : Tendsto (fun n : ℕ ↦ diffEntropy (p n) / n) atTop (𝓝 H)) :
    ∃ G : Ω → ℝ, Integrable G μ ∧ (fun ω ↦ G (T ω)) =ᵐ[μ] G ∧ ∫ ω, G ω ∂μ = H ∧
      Tendsto (fun n ↦ ∫ ω, |infoRate T x p n ω - G ω| ∂μ) atTop (𝓝 0) := by
  have hT := h.preserving
  have hx := h.measurable_sample
  have hri := h.integrable_infoRate
  obtain ⟨G, hG, hGT, hlim⟩ := exists_tendsto_integral_abs_of_invariant hT hri fun ε hε ↦ by
    -- a length `N` and cells for which the divergences are near their limits
    obtain ⟨N, hN1, hN2⟩ := ((hH.eventually
      (gt_mem_nhds (by linarith : H < H + ε / 4))).and (eventually_gt_atTop 0)).exists
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN2
    obtain ⟨m, hm⟩ := h.exists_lineCell N (δ := N * (ε / 4)) (by positivity)
    set c := lineCell m with hcdef
    have hc : Measurable c := measurable_lineCell m
    have ha : Measurable (c ∘ x) := hc.comp hx
    set L := orbitLaw T (c ∘ x) μ with hL
    have hst : IsStationaryLaw L := isStationaryLaw_orbitLaw hT ha
    obtain ⟨K, -, hK⟩ := hst.exists_tendsto
    have hKN : K ≤ entropy (L N) / N := le_of_tendsto hK <| by
      filter_upwards [eventually_ge_atTop N] with n hn
      exact hst.antitone_lawBlockEntropy hN2 hn
    have hsmall : K + (diffEntropy (p 1) - entropy (L 1)) - H < ε / 2 := by
      have h1 : N * (entropy (L N) / N + (diffEntropy (p 1) - entropy (L 1))) <
          N * (diffEntropy (p N) / N + ε / 4) := by
        rw [mul_add, mul_add, mul_div_cancel₀ _ hN'.ne', mul_div_cancel₀ _ hN'.ne']
        linarith
      have h2 := lt_of_mul_lt_mul_left h1 hN'.le
      linarith
    -- the two factors of the density of the cells
    obtain ⟨G₁, hG₁, hG₁T, -, hlim₁⟩ := exists_tendsto_integral_abs_orbitLaw hT ha hK
    obtain ⟨hφ, hφI⟩ := h.integral_cellCost hc
    obtain ⟨G₂, hG₂, hG₂T, hlim₂⟩ := exists_tendsto_orbitAverage hT hφ
    refine ⟨fun ω ↦ G₁ ω + G₂ ω, hG₁.add hG₂, ?_, ?_⟩
    · filter_upwards [hG₁T, hG₂T] with ω h1 h2
      rw [h1, h2]
    have hi := fun n ↦ (integral_neg_log_orbitLaw (μ := μ) hT.measurable ha n).1
    have hI := fun n ↦ (integral_neg_log_orbitLaw (μ := μ) hT.measurable ha n).2
    have hdist : ∀ n : ℕ, 0 < n → ∫ ω, |infoRate T x p n ω - (G₁ ω + G₂ ω)| ∂μ ≤
        (lawBlockEntropy L n + (diffEntropy (p 1) - entropy (L 1)) - diffEntropy (p n) / n +
          2 * (n : ℝ)⁻¹) + (∫ ω, |-log (L n (orbitBlock T (c ∘ x) n ω)) / n - G₁ ω| ∂μ +
            ∫ ω, |orbitAverage T (cellCost T x p μ c) n ω - G₂ ω| ∂μ) := by
      intro n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hA := integrable_orbitAverage hT hφ n
      have hAI := integral_orbitAverage hT hφ hn
      have hin : Integrable (fun ω ↦ -log (L n (orbitBlock T (c ∘ x) n ω)) / n) μ :=
        (hi n).div_const _
      -- `-log` of the density of the cells, per sample
      set S : Ω → ℝ := fun ω ↦ -log (L n (orbitBlock T (c ∘ x) n ω)) / n +
        orbitAverage T (cellCost T x p μ c) n ω with hS
      have hSi : Integrable S μ := hin.add hA
      have hae : ∀ᵐ ω ∂μ, 0 < cellDensity T x p μ c n (orbitBlock T x n ω) ∧
          -log (cellDensity T x p μ c n (orbitBlock T x n ω)) = n * S ω := by
        filter_upwards [h.ae_neg_log_cellDensity hc n] with ω h1
        refine ⟨h1.1, h1.2.trans ?_⟩
        simp only [hS, hL, orbitAverage]
        field_simp
      have h1 := (h.isDensityOf n).integral_abs_neg_log_sub_le (h.measurable_orbitBlock n)
        (h.measurable_cellDensity hc n).aemeasurable (h.cellDensity_nonneg n)
        (h.lintegral_cellDensity_le_one hc n) (hae.mono fun ω h ↦ h.1) (h.integrable n)
        ((hSi.const_mul (n : ℝ)).congr (hae.mono fun ω h ↦ h.2.symm))
      rw [integral_congr_ae (hae.mono fun ω h ↦ h.2), integral_const_mul, hS,
        integral_add hin hA, integral_div, hI, hAI, hφI] at h1
      have h2 : ∫ ω, |infoRate T x p n ω - S ω| ∂μ ≤
          lawBlockEntropy L n + (diffEntropy (p 1) - entropy (L 1)) - diffEntropy (p n) / n +
            2 * (n : ℝ)⁻¹ := by
        have e : ∀ᵐ ω ∂μ, |infoRate T x p n ω - S ω| = (n : ℝ)⁻¹ *
            |-log (p n (orbitBlock T x n ω)) -
              -log (cellDensity T x p μ c n (orbitBlock T x n ω))| := by
          filter_upwards [hae] with ω h3
          have h4 : infoRate T x p n ω - S ω =
              (n : ℝ)⁻¹ * (-log (p n (orbitBlock T x n ω)) - n * S ω) := by
            rw [infoRate]
            field_simp
          rw [h3.2, h4, abs_mul, abs_of_pos (inv_pos.2 hn')]
        rw [integral_congr_ae e, integral_const_mul]
        refine (mul_le_mul_of_nonneg_left h1 (inv_pos.2 hn').le).trans_eq ?_
        rw [lawBlockEntropy, hL]
        field_simp
      have h3 : ∫ ω, |S ω - (G₁ ω + G₂ ω)| ∂μ ≤
          ∫ ω, |-log (L n (orbitBlock T (c ∘ x) n ω)) / n - G₁ ω| ∂μ +
            ∫ ω, |orbitAverage T (cellCost T x p μ c) n ω - G₂ ω| ∂μ := by
        have i1 : Integrable (fun ω ↦ |-log (L n (orbitBlock T (c ∘ x) n ω)) / n - G₁ ω|) μ :=
          (hin.sub hG₁).abs
        have i2 : Integrable (fun ω ↦ |orbitAverage T (cellCost T x p μ c) n ω - G₂ ω|) μ :=
          (hA.sub hG₂).abs
        rw [← integral_add i1 i2]
        refine integral_mono (hSi.sub (hG₁.add hG₂)).abs (i1.add i2) fun ω ↦ ?_
        simp only [hS]
        rw [add_sub_add_comm]
        exact abs_add_le _ _
      exact (integral_abs_sub_le_add (hri n) hSi (hG₁.add hG₂)).trans (add_le_add h2 h3)
    -- the limit of the bound
    have h1 := (((hK.add_const (diffEntropy (p 1) - entropy (L 1))).sub hH).add
      ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2)).add (hlim₁.add hlim₂)
    have hlt : K + (diffEntropy (p 1) - entropy (L 1)) - H + 2 * 0 + (0 + 0) < ε := by linarith
    filter_upwards [h1.eventually (gt_mem_nhds hlt), eventually_gt_atTop 0] with n h2 h3
    exact (hdist n h3).trans_lt h2
  refine ⟨G, hG, hGT, ?_, hlim⟩
  refine tendsto_nhds_unique (tendsto_integral_of_tendsto_integral_abs_sub hri hG hlim) ?_
  simp_rw [h.integral_infoRate]
  exact hH

/-- **Equipartition in probability for the orbits of an ergodic map**: if the block densities `p n`
have finite entropies and `H(p n) / n → H`, the probability that `|-log p n / n - H| ≥ ε` tends to
`0`. The limit in `L¹` that the division into cells gives (`exists_tendsto_integral_abs_infoRate`)
is invariant, hence constant, and its integral is `H`. -/
theorem tendsto_measure_abs_infoRate_sub_of_ergodic [IsProbabilityMeasure μ]
    (h : IsOrbitDensity T x p μ) (hT : Ergodic T μ)
    (hH : Tendsto (fun n : ℕ ↦ diffEntropy (p n) / n) atTop (𝓝 H)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ μ {ω | ε ≤ |infoRate T x p n ω - H|}) atTop (𝓝 0) := by
  obtain ⟨G, hG, hGT, hGH, hlim⟩ := h.exists_tendsto_integral_abs_infoRate hH
  obtain ⟨C, hC⟩ := hT.ae_eq_const_of_ae_eq_comp_ae hG.aestronglyMeasurable hGT
  have hCH : C = H := by
    rw [← hGH, integral_congr_ae hC]
    simp
  refine (tendsto_measure_abs_sub_of_tendsto_integral_abs_sub h.integrable_infoRate hG hlim
    hε).congr fun n ↦ measure_congr ?_
  filter_upwards [hC] with ω hω
  rw [hω, ← hCH]
  rfl

end IsOrbitDensity

end InformationTheory
