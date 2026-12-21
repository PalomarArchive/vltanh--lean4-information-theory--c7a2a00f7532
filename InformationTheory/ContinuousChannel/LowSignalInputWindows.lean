module

public import InformationTheory.ContinuousChannel.AdditiveNoise
public import InformationTheory.RateDistortion.Divergence
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Moments.Basic

/-! # Signals that reach the capacity look like white noise

Let the input laws `μ n` of power at most `P` give, through white Gaussian noise of power `N`, a
rate per sample tending to the capacity `(1/2) log ((P + N) / N)`. The law of `k` successive samples
of the signal sent, averaged over their position in the block of `n` samples, converges weakly to
white Gaussian noise of power `P`, for every `k`.

## Main statements

* `InformationTheory.sampleWindow`: `k` successive samples of a block.
* `InformationTheory.tendsto_windowAverage_of_klDiv`: if the divergence per sample of the laws of
  blocks from white Gaussian noise tends to `0`, the average over the windows of a bounded function
  of `k` successive samples tends to its mean for white Gaussian noise.
* `InformationTheory.tendsto_windowAverage_input`: the statement for the signals sent.

## Proofs

*Received signal.* The windows whose first indices agree modulo `k` are disjoint, so they are
independent under white noise. The variational bound of the divergence `D`, for `t` times the sum of
`f` over these windows, gives `t ∑ E f ≤ D + ∑ log E₀ exp (t f)`, with `E₀` the mean for white
noise, and `log E₀ exp (t f) ≤ t E₀ f + t²` for `|f| ≤ 1`. The sum over the residues modulo `k`,
divided by `n t`, leaves an excess of at most `k D / (n t) + t`, where `D / n → 0` and `t` is
arbitrary.

*Signal sent.* The average law of `k` samples received is that of `k` samples sent, convolved with
white noise of power `N`. The characteristic function of white noise has no zero, so that the
characteristic functions of the average laws sent converge to the quotient, the characteristic
function of white noise of power `P`, and Lévy's convergence theorem applies.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal BoundedContinuousFunction

namespace InformationTheory

variable {n k : ℕ}

/-- The `k` successive samples of a block of `n` samples from the index `i` on (`0` for the indices
past the end of the block). -/
def sampleWindow (k i : ℕ) (x : Fin n → ℝ) : Fin k → ℝ :=
  fun l ↦ if h : i + l < n then x ⟨i + l, h⟩ else 0

theorem measurable_sampleWindow (k i : ℕ) : Measurable (sampleWindow (n := n) k i) :=
  Measurable.of_eval fun l ↦ by
    by_cases h : i + l < n
    · simp only [sampleWindow, h, dite_eq_left]
      exact measurable_pi_apply _
    · simp only [sampleWindow, h, dite_eq_right, not_false_eq_true]
      exact measurable_const

private theorem sampleWindow_add (k i : ℕ) (x y : Fin n → ℝ) :
    sampleWindow k i (x + y) = sampleWindow k i x + sampleWindow k i y := by
  funext l
  simp only [sampleWindow, Pi.add_apply]
  split_ifs <;> simp

private theorem iIndepFun_whiteNoise (n : ℕ) (Q : ℝ) :
    iIndepFun (fun (a : Fin n) (x : Fin n → ℝ) ↦ x a) (whiteNoise n Q) :=
  iIndepFun_pi (X := fun _ x ↦ x) fun _ ↦ aemeasurable_id

/-- The windows of white noise are white noise. -/
theorem map_sampleWindow_whiteNoise (Q : ℝ) {i : ℕ} (h : i + k ≤ n) :
    (whiteNoise n Q).map (sampleWindow k i) = whiteNoise k Q := by
  have hlt : ∀ l : Fin k, i + l < n := fun l ↦ by omega
  have e : (sampleWindow k i : (Fin n → ℝ) → _) = fun x l ↦ x ⟨i + l, hlt l⟩ := by
    funext x l
    simp only [sampleWindow, hlt l, dite_eq_left]
  have hinj : Function.Injective fun l : Fin k ↦ (⟨i + l, hlt l⟩ : Fin n) := fun a b hab ↦ by
    simpa [Fin.ext_iff] using hab
  have h3 := (iIndepFun_iff_map_fun_eq_pi_map fun l : Fin k ↦
    (measurable_pi_apply (⟨i + l, hlt l⟩ : Fin n)).aemeasurable).1
      ((iIndepFun_whiteNoise n Q).precomp hinj)
  rw [e, h3, whiteNoise, whiteNoise]
  congr 1
  funext l
  exact (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 Q.toNNReal) _).map_eq

/-- Functions of disjoint windows of white noise are independent. -/
private theorem integral_prod_sampleWindow (Q : ℝ) {G : (Fin k → ℝ) → ℝ} (hG : Measurable G)
    (A : Finset ℕ) (hA : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → i + k ≤ j ∨ j + k ≤ i) :
    ∫ x : Fin n → ℝ, ∏ i ∈ A, G (sampleWindow k i x) ∂(whiteNoise n Q) =
      ∏ i ∈ A, ∫ x : Fin n → ℝ, G (sampleWindow k i x) ∂(whiteNoise n Q) := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert i A hi ih =>
    -- the coordinates of a window
    set T : ℕ → Finset (Fin n) := fun j ↦ {a | j ≤ a ∧ a < j + k} with hT
    set B : Finset (Fin n) := {a | ∃ j ∈ A, a ∈ T j} with hB
    have hdisj : Disjoint (T i) B := by
      rw [Finset.disjoint_left]
      intro a ha ha'
      simp only [hB, hT, Finset.mem_filter, Finset.mem_univ, true_and] at ha ha'
      obtain ⟨j, hj, h1, h2⟩ := ha'
      have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
      rcases hA i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) hij with h | h <;>
        omega
    -- the block with the coordinates outside `D` replaced by `0`
    let ext0 : (D : Finset (Fin n)) → (D → ℝ) → Fin n → ℝ := fun D u a ↦
      if h : a ∈ D then u ⟨a, h⟩ else 0
    have hextm : ∀ D, Measurable (ext0 D) := fun D ↦ Measurable.of_eval fun a ↦ by
      by_cases h : a ∈ D
      · simp only [ext0, h, dite_eq_left]
        exact measurable_pi_apply _
      · simp only [ext0, h, dite_eq_right, not_false_eq_true]
        exact measurable_const
    have hext : ∀ (D : Finset (Fin n)) (j : ℕ), T j ⊆ D → ∀ x : Fin n → ℝ,
        sampleWindow k j (ext0 D fun a ↦ x a) = sampleWindow k j x := fun D j hj x ↦ by
      funext l
      simp only [sampleWindow]
      split_ifs with h
      · have : (⟨j + l, h⟩ : Fin n) ∈ D := hj (by simp [hT])
        simp only [ext0, this, dite_eq_left]
      · rfl
    have hind := (iIndepFun_whiteNoise n Q).indepFun_finset (T i) B hdisj
      fun a ↦ measurable_pi_apply a
    have hφ : Measurable fun u : T i → ℝ ↦ G (sampleWindow k i (ext0 (T i) u)) :=
      hG.comp ((measurable_sampleWindow k i).comp (hextm _))
    have hψ : Measurable fun u : B → ℝ ↦ ∏ j ∈ A, G (sampleWindow k j (ext0 B u)) :=
      Finset.measurable_prod _ fun j _ ↦ hG.comp ((measurable_sampleWindow k j).comp (hextm _))
    have h1 := hind.comp hφ hψ
    have e1 : ((fun u : T i → ℝ ↦ G (sampleWindow k i (ext0 (T i) u))) ∘
        fun (x : Fin n → ℝ) (a : T i) ↦ x a) = fun x ↦ G (sampleWindow k i x) := by
      funext x
      simp only [Function.comp_apply, hext (T i) i subset_rfl x]
    have e2 : ((fun u : B → ℝ ↦ ∏ j ∈ A, G (sampleWindow k j (ext0 B u))) ∘
        fun (x : Fin n → ℝ) (a : B) ↦ x a) = fun x ↦ ∏ j ∈ A, G (sampleWindow k j x) := by
      funext x
      simp only [Function.comp_apply]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [hext B j (fun a ha ↦ by
        simp only [hB, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨j, hj, ha⟩) x]
    rw [e1, e2] at h1
    simp_rw [Finset.prod_insert hi]
    rw [h1.integral_fun_mul_eq_mul_integral
      (hG.comp (measurable_sampleWindow k i)).aestronglyMeasurable
      (Finset.measurable_prod _ fun j _ ↦
        hG.comp (measurable_sampleWindow k j)).aestronglyMeasurable,
      ih fun a ha b hb ↦ hA a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)]

/-- The variational bound of the divergence for a bounded function of the windows. -/
private theorem mul_sum_window_le {Q : ℝ} {R : Measure (Fin n → ℝ)} [IsProbabilityMeasure R]
    (hD : klDiv R (whiteNoise n Q) ≠ ⊤) (hk : 0 < k) {f : (Fin k → ℝ) → ℝ} (hf : Measurable f)
    (hf1 : ∀ y, |f y| ≤ 1) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∑ i ∈ Finset.range (n + 1 - k), (t * ∫ x, f (sampleWindow k i x) ∂R -
        (t * ∫ y, f y ∂(whiteNoise k Q) + t ^ 2)) ≤
      k * (klDiv R (whiteNoise n Q)).toReal := by
  set m := ∫ y, f y ∂(whiteNoise k Q)
  set D := (klDiv R (whiteNoise n Q)).toReal
  have hwm : ∀ i, Measurable fun x : Fin n → ℝ ↦ f (sampleWindow k i x) := fun i ↦
    hf.comp (measurable_sampleWindow k i)
  have hfi : ∀ (ν : Measure (Fin k → ℝ)) [IsProbabilityMeasure ν], Integrable f ν := fun ν _ ↦
    Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ hf1)
  have hwi : ∀ (ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure ν] (i : ℕ),
      Integrable (fun x ↦ f (sampleWindow k i x)) ν := fun ν _ i ↦
    Integrable.of_bound (hwm i).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ hf1 _)
  -- the mean of `exp (t f)` for white noise
  have hexp : ∫ y, exp (t * f y) ∂(whiteNoise k Q) ≤ exp (t * m + t ^ 2) := by
    have hb : ∀ y, exp (t * f y) ≤ 1 + t * f y + t ^ 2 := fun y ↦ by
      have h0 : |t * f y| ≤ t := by
        rw [abs_mul, abs_of_pos ht0]
        exact mul_le_of_le_one_right ht0.le (hf1 y)
      have h1 := (abs_le.1 (abs_exp_sub_one_sub_id_le (h0.trans ht1))).2
      have h2 : (t * f y) ^ 2 ≤ t ^ 2 := sq_le_sq' (by linarith [(abs_le.1 h0).1])
        (abs_le.1 h0).2
      linarith
    calc ∫ y, exp (t * f y) ∂(whiteNoise k Q)
        ≤ ∫ y, (1 + t * f y + t ^ 2) ∂(whiteNoise k Q) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun y ↦ (exp_pos _).le)
            (((integrable_const _).add ((hfi _).const_mul t)).add (integrable_const _))
            (ae_of_all _ hb)
      _ = t * m + t ^ 2 + 1 := by
          have h1 : Integrable (fun y ↦ 1 + t * f y) (whiteNoise k Q) :=
            (integrable_const _).add ((hfi _).const_mul t)
          rw [integral_add h1 (integrable_const _),
            integral_add (integrable_const _) ((hfi _).const_mul t), integral_const_mul]
          simp
          ring
      _ ≤ _ := add_one_le_exp _
  -- the windows whose first indices agree modulo `k`
  have hres : ∀ r ∈ Finset.range k, ∑ i ∈ Finset.range (n + 1 - k) with i % k = r,
      (t * ∫ x, f (sampleWindow k i x) ∂R - (t * m + t ^ 2)) ≤ D := fun r _ ↦ by
    set A : Finset ℕ := {i ∈ Finset.range (n + 1 - k) | i % k = r} with hA
    have hsep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → i + k ≤ j ∨ j + k ≤ i := fun i hi j hj hij ↦ by
      by_contra hcon
      push Not at hcon
      have h1 : i ≡ j [MOD k] := (Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm
      exact hij (h1.eq_of_abs_lt (abs_lt.2 (by constructor <;> omega)))
    have hle : ∀ i ∈ A, i + k ≤ n := fun i hi ↦ by
      have := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
      omega
    set F : (Fin n → ℝ) → ℝ := fun x ↦ ∑ i ∈ A, t * f (sampleWindow k i x) with hF
    have hFm : Measurable F := Finset.measurable_sum _ fun i _ ↦ (hwm i).const_mul t
    have hFb : ∀ x, |F x| ≤ ∑ _i ∈ A, t := fun x ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul, abs_of_pos ht0]
        exact mul_le_of_le_one_right ht0.le (hf1 _))
    have hmain := integral_le_klDiv_add_log_integral_exp hD
      (Integrable.of_bound hFm.aestronglyMeasurable _ (ae_of_all _ hFb))
      (Integrable.of_bound (C := exp (∑ _i ∈ A, t)) (measurable_exp.comp hFm).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_exp]
          exact exp_le_exp.2 ((le_abs_self _).trans (hFb x))))
    have h1 : ∫ x, F x ∂R = ∑ i ∈ A, t * ∫ x, f (sampleWindow k i x) ∂R := by
      simp only [hF]
      rw [integral_finsetSum _ fun i _ ↦ (hwi R i).const_mul t]
      exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
    have h2 : ∫ x, exp (F x) ∂(whiteNoise n Q) ≤ exp (∑ _i ∈ A, (t * m + t ^ 2)) := by
      simp only [hF, exp_sum]
      have hGm : Measurable fun y ↦ exp (t * f y) := measurable_exp.comp (hf.const_mul t)
      rw [integral_prod_sampleWindow Q hGm A hsep]
      refine Finset.prod_le_prod₀ (fun i _ ↦ integral_nonneg fun x ↦ (exp_pos _).le)
        fun i hi ↦ ?_
      have h3 := integral_map (μ := whiteNoise n Q) (measurable_sampleWindow k i).aemeasurable
        hGm.aestronglyMeasurable
      rw [map_sampleWindow_whiteNoise Q (hle i hi)] at h3
      exact h3 ▸ hexp
    have h3 : log (∫ x, exp (F x) ∂(whiteNoise n Q)) ≤ ∑ _i ∈ A, (t * m + t ^ 2) := by
      rw [← log_exp (∑ _i ∈ A, (t * m + t ^ 2))]
      refine log_le_log (integral_exp_pos ?_) h2
      exact Integrable.of_bound (C := exp (∑ _i ∈ A, t))
        (measurable_exp.comp hFm).aestronglyMeasurable (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_exp]
          exact exp_le_exp.2 ((le_abs_self _).trans (hFb x)))
    rw [Finset.sum_sub_distrib, ← h1]
    linarith
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.range (n + 1 - k)) (t := Finset.range k)
    (g := fun i ↦ i % k) fun i _ ↦ Finset.mem_range.2 (Nat.mod_lt i hk)]
  refine (Finset.sum_le_sum hres).trans_eq ?_
  simp

/-- If the divergence per sample of the laws `R n` of blocks from white Gaussian noise of power `Q`
tends to `0`, the average over the windows of `k` successive samples of a bounded function `f` of
the window tends to the mean of `f` for white Gaussian noise. -/
theorem tendsto_windowAverage_of_klDiv {Q : ℝ} {R : (n : ℕ) → Measure (Fin n → ℝ)}
    [∀ n, IsProbabilityMeasure (R n)]
    (hR : Tendsto (fun n : ℕ ↦ klDiv (R n) (whiteNoise n Q) / n) atTop (𝓝 0)) (hk : 0 < k)
    {f : (Fin k → ℝ) → ℝ} (hf : Measurable f) (hf1 : ∀ y, |f y| ≤ 1) :
    Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range (n + 1 - k), ∫ x, f (sampleWindow k i x) ∂(R n)) /
      (n + 1 - k : ℕ)) atTop (𝓝 (∫ y, f y ∂(whiteNoise k Q))) := by
  have key : ∀ f : (Fin k → ℝ) → ℝ, Measurable f → (∀ y, |f y| ≤ 1) → ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ᶠ n : ℕ in atTop, (∑ i ∈ Finset.range (n + 1 - k), ∫ x, f (sampleWindow k i x) ∂(R n)) /
        (n + 1 - k : ℕ) - ∫ y, f y ∂(whiteNoise k Q) ≤ 2 * t := by
    intro f hf hf1 t ht0 ht1
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hη : 0 < t ^ 2 / (2 * k) := by positivity
    filter_upwards [hR.eventually_lt_const (ENNReal.ofReal_pos.2 hη), eventually_ge_atTop (2 * k)]
      with n hn hn2
    have hn0 : 0 < n := by omega
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hDle : klDiv (R n) (whiteNoise n Q) ≤ ENNReal.ofReal (t ^ 2 / (2 * k) * n) := by
      rw [ENNReal.ofReal_mul hη.le, ENNReal.ofReal_natCast]
      exact ((ENNReal.div_lt_iff (Or.inl (by exact_mod_cast hn0.ne'))
        (Or.inl (ENNReal.natCast_ne_top n))).1 hn).le
    have hDle' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hDle
    rw [ENNReal.toReal_ofReal (by positivity)] at hDle'
    have h := mul_sum_window_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hDle) hk hf hf1 ht0 ht1
    set M : ℕ := n + 1 - k
    have hM : (n : ℝ) / 2 ≤ M := by
      have : n ≤ 2 * M := by omega
      have : (n : ℝ) ≤ 2 * M := by exact_mod_cast this
      linarith
    have hM0 : (0 : ℝ) < M := by linarith
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at h
    set V := ∑ i ∈ Finset.range M, ∫ x, f (sampleWindow k i x) ∂(R n)
    set m := ∫ y, f y ∂(whiteNoise k Q)
    have h1 : k * (klDiv (R n) (whiteNoise n Q)).toReal ≤ M * t ^ 2 := by
      calc _ ≤ k * (t ^ 2 / (2 * k) * n) := mul_le_mul_of_nonneg_left hDle' hk'.le
        _ = n / 2 * t ^ 2 := by field_simp
        _ ≤ M * t ^ 2 := mul_le_mul_of_nonneg_right hM (sq_nonneg t)
    rw [sub_le_iff_le_add, div_le_iff₀ hM0]
    have h2 : t * V ≤ t * ((2 * t + m) * M) := by linarith
    exact le_of_mul_le_mul_left h2 ht0
  rw [Metric.tendsto_nhds]
  intro ε hε
  set t := min (ε / 3) 1 with ht
  have ht0 : 0 < t := lt_min (by linarith) one_pos
  have htε : 2 * t < ε := by linarith [min_le_left (ε / 3) 1]
  filter_upwards [key f hf hf1 t ht0 (min_le_right _ _), key (fun y ↦ -f y) hf.neg
    (fun y ↦ by rw [abs_neg]; exact hf1 y) t ht0 (min_le_right _ _)] with n h1 h2
  simp only [integral_neg, Finset.sum_neg_distrib, neg_div] at h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The character `y ↦ exp (i ∑ yₗ tₗ)`. -/
private noncomputable def windowChar (t y : Fin k → ℝ) : ℂ :=
  Complex.exp ((∑ l, y l * t l : ℝ) * Complex.I)

private theorem continuous_windowChar (t : Fin k → ℝ) : Continuous (windowChar t) := by
  unfold windowChar; fun_prop

private theorem norm_windowChar (t y : Fin k → ℝ) : ‖windowChar t y‖ = 1 := by
  rw [windowChar, Complex.norm_exp_ofReal_mul_I]

private theorem windowChar_add (t y z : Fin k → ℝ) :
    windowChar t (y + z) = windowChar t y * windowChar t z := by
  rw [windowChar, windowChar, windowChar, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
    ← Finset.sum_add_distrib]
  simp [add_mul]

private theorem integral_windowChar (t : Fin k → ℝ) {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] {w : X → Fin k → ℝ} (hw : Measurable w) :
    ∫ x, windowChar t (w x) ∂ν = (∫ x, cos (∑ l, w x l * t l) ∂ν : ℝ) +
      (∫ x, sin (∑ l, w x l * t l) ∂ν : ℝ) * Complex.I := by
  have hm : Measurable fun x ↦ ∑ l, w x l * t l :=
    Finset.measurable_sum _ fun l _ ↦ ((measurable_pi_apply l).comp hw).mul_const _
  have h1 : Integrable (fun x ↦ cos (∑ l, w x l * t l)) ν :=
    Integrable.of_bound (measurable_cos.comp hm).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ abs_cos_le_one _)
  have h2 : Integrable (fun x ↦ sin (∑ l, w x l * t l)) ν :=
    Integrable.of_bound (measurable_sin.comp hm).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ abs_sin_le_one _)
  have e : ∀ x, windowChar t (w x) = ((cos (∑ l, w x l * t l) : ℝ) : ℂ) +
      ((sin (∑ l, w x l * t l) : ℝ) : ℂ) * Complex.I := fun x ↦ by
    rw [windowChar, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  simp_rw [e]
  rw [integral_add h1.ofReal (h2.ofReal.mul_const _), integral_mul_const,
    integral_complex_ofReal, integral_complex_ofReal]

private theorem integral_windowChar_conv (t : Fin k → ℝ) (i : ℕ) (μ ν : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∫ x, windowChar t (sampleWindow k i x) ∂(μ ∗ ν) =
      (∫ x, windowChar t (sampleWindow k i x) ∂μ) * ∫ x, windowChar t (sampleWindow k i x) ∂ν := by
  have hm : Measurable fun x : Fin n → ℝ ↦ windowChar t (sampleWindow k i x) :=
    (continuous_windowChar t).measurable.comp (measurable_sampleWindow k i)
  rw [integral_conv (Integrable.of_bound hm.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ (norm_windowChar t _).le))]
  simp_rw [sampleWindow_add, windowChar_add, integral_const_mul]
  rw [integral_mul_const]

private theorem integral_windowChar_whiteNoise_ne_zero (t : Fin k → ℝ) (N : ℝ) :
    ∫ y, windowChar t y ∂(whiteNoise k N) ≠ 0 := by
  have h := charFun_pi (μ := fun _ : Fin k ↦ gaussianReal 0 N.toNNReal) (WithLp.toLp 2 t)
  rw [charFun_apply, integral_map (WithLp.measurable_toLp 2 _).aemeasurable
    (by fun_prop)] at h
  have e : ∀ y : Fin k → ℝ, Complex.exp ((inner ℝ (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin k))
      (WithLp.toLp 2 t) : ℝ) * Complex.I) = windowChar t y := fun y ↦ by
    rw [windowChar]
    simp [PiLp.inner_apply, mul_comm]
  simp_rw [e] at h
  rw [whiteNoise, h]
  refine Finset.prod_ne_zero_iff.2 fun l _ ↦ ?_
  rw [charFun_gaussianReal]
  exact Complex.exp_ne_zero _

/-- **Signals that reach the capacity look like white noise.** If input laws `μ n` of average power
at most `P` give through white Gaussian noise of power `N` a rate per sample tending to the capacity
`(1/2) log ((P + N) / N)`, the average over the windows of `k` successive samples of a bounded
continuous function of the samples sent tends to its mean for white Gaussian noise of power `P`: the
law of `k` successive samples, averaged over their position, converges weakly to white noise. -/
theorem tendsto_windowAverage_input {P N : ℝ} (hP : 0 ≤ P) (hN : 0 < N)
    {μ : (n : ℕ) → Measure (Fin n → ℝ)} (hμ : ∀ n, μ n ∈ powerConstraint n P)
    (hrate : Tendsto (fun n : ℕ ↦
      mutualInfoMeasure (μ n ⊗ₘ additiveNoiseKernel (whiteNoise n N)) / n) atTop
        (𝓝 (ENNReal.ofReal (1 / 2 * log ((P + N) / N))))) (hk : 0 < k)
    (f : (Fin k → ℝ) →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range (n + 1 - k), ∫ x, f (sampleWindow k i x) ∂(μ n)) /
      (n + 1 - k : ℕ)) atTop (𝓝 (∫ y, f y ∂(whiteNoise k P))) := by
  have hμp : ∀ n, IsProbabilityMeasure (μ n) := fun n ↦ (hμ n).1
  have hD := tendsto_klDiv_whiteNoise_div hP hN hμ hrate
  simp_rw [additiveNoiseKernel_comp_eq_conv] at hD
  -- the characteristic functions of the average laws of the windows
  have hchar : ∀ t : Fin k → ℝ, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range (n + 1 - k),
      ∫ x, windowChar t (sampleWindow k i x) ∂(μ n)) / ((n + 1 - k : ℕ) : ℂ)) atTop
        (𝓝 (∫ y, windowChar t y ∂(whiteNoise k P))) := fun t ↦ by
    have hm : Measurable fun y : Fin k → ℝ ↦ ∑ l, y l * t l :=
      Finset.measurable_sum _ fun l _ ↦ (measurable_pi_apply l).mul_const _
    have hc := tendsto_windowAverage_of_klDiv hD hk (measurable_cos.comp hm)
      fun y ↦ abs_cos_le_one _
    have hs := tendsto_windowAverage_of_klDiv hD hk (measurable_sin.comp hm)
      fun y ↦ abs_sin_le_one _
    have hR := ((Complex.continuous_ofReal.tendsto _).comp hc).add
      (((Complex.continuous_ofReal.tendsto _).comp hs).mul_const Complex.I)
    set c := ∫ y, windowChar t y ∂(whiteNoise k N) with hcdef
    have hc0 : c ≠ 0 := integral_windowChar_whiteNoise_ne_zero t N
    have hlim : ((∫ y, (cos ∘ fun y : Fin k → ℝ ↦ ∑ l, y l * t l) y ∂(whiteNoise k (P + N)) : ℝ) :
        ℂ) + ((∫ y, (sin ∘ fun y : Fin k → ℝ ↦ ∑ l, y l * t l) y ∂(whiteNoise k (P + N)) : ℝ) : ℂ) *
          Complex.I = (∫ y, windowChar t y ∂(whiteNoise k P)) * c := by
      have h1 := integral_windowChar t (whiteNoise k (P + N)) measurable_id
      have h2 := integral_windowChar_conv t 0 (whiteNoise k P) (whiteNoise k N)
      have h3 : ∀ y : Fin k → ℝ, sampleWindow k 0 y = y := fun y ↦ by
        funext l
        simp [sampleWindow]
      simp_rw [h3] at h2
      rw [whiteNoise_conv_whiteNoise hP hN.le] at h2
      rw [hcdef, ← h2]
      exact h1.symm
    rw [hlim] at hR
    have hR' := hR.div_const c
    rw [mul_div_cancel_right₀ _ hc0] at hR'
    refine hR'.congr fun n ↦ ?_
    rw [div_eq_iff hc0]
    simp only [Function.comp_apply, Complex.ofReal_div, Complex.ofReal_natCast]
    rw [div_mul_eq_mul_div, ← add_div, div_mul_eq_mul_div, Finset.sum_mul]
    congr 1
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i + k ≤ n := by
      have := Finset.mem_range.1 hi
      omega
    have h1 := integral_windowChar_conv t i (μ n) (whiteNoise n N)
    have h2 := integral_map (μ := whiteNoise n N) (measurable_sampleWindow k i).aemeasurable
      (continuous_windowChar t).aestronglyMeasurable
    rw [map_sampleWindow_whiteNoise N hin] at h2
    rw [← h2, integral_windowChar t _ (measurable_sampleWindow k i)] at h1
    exact h1
  -- the average laws, on a Euclidean space
  rw [← tendsto_add_atTop_iff_nat k]
  set A : ℕ → Measure (Fin k → ℝ) := fun n ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ •
    ∑ i ∈ Finset.range (n + 1), (μ (n + k)).map (sampleWindow k i) with hA
  have hAp : ∀ n, IsProbabilityMeasure (A n) := fun n ↦ by
    refine ⟨?_⟩
    have h1 : ∀ i, (μ (n + k)).map (sampleWindow k i) Set.univ = 1 := fun i ↦ by
      rw [Measure.map_apply (measurable_sampleWindow k i) MeasurableSet.univ, Set.preimage_univ,
        measure_univ]
    simp only [hA, smul_apply, sum_apply, h1, Finset.sum_const,
      Finset.card_range, smul_eq_mul, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _)
  have hAint : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : (Fin k → ℝ) →ᵇ E)
      (n : ℕ), AEStronglyMeasurable g (A n) → (∀ i, AEStronglyMeasurable g
        ((μ (n + k)).map (sampleWindow k i))) → ∫ y, g y ∂(A n) = ((n + 1 : ℕ) : ℝ)⁻¹ •
          ∑ i ∈ Finset.range (n + 1), ∫ x, g (sampleWindow k i x) ∂(μ (n + k)) := by
    intro E _ _ g n _ hg
    have hpr : ∀ i, IsProbabilityMeasure ((μ (n + k)).map (sampleWindow k i)) := fun i ↦
      (Measure.isProbabilityMeasure_map_iff (measurable_sampleWindow k i).aemeasurable).2
        inferInstance
    simp only [hA]
    rw [integral_smul_measure, integral_finsetSum_measure fun i _ ↦
      Integrable.of_bound (hg i) ‖g‖ (ae_of_all _ fun y ↦ g.norm_coe_le_norm y),
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦
      integral_map (measurable_sampleWindow k i).aemeasurable (hg i)
  have hlp : Measurable (WithLp.toLp 2 : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k)) :=
    WithLp.measurable_toLp 2 _
  have hmapp : ∀ (ν : Measure (Fin k → ℝ)) [IsProbabilityMeasure ν],
      IsProbabilityMeasure (ν.map (WithLp.toLp 2 : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k))) :=
    fun ν _ ↦ (Measure.isProbabilityMeasure_map_iff hlp.aemeasurable).2 inferInstance
  have hcf : ∀ (ν : Measure (Fin k → ℝ)) (t : EuclideanSpace ℝ (Fin k)),
      charFun (ν.map (WithLp.toLp 2 : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k))) t =
        ∫ y, windowChar (WithLp.ofLp t) y ∂ν := fun ν t ↦ by
    rw [charFun_apply, integral_map hlp.aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp [windowChar, PiLp.inner_apply, mul_comm]
  have hweak := (ProbabilityMeasure.tendsto_iff_tendsto_charFun
    (μ := fun n ↦ ⟨(A n).map (WithLp.toLp 2 : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k)),
      hmapp (A n)⟩)
    (μ₀ := ⟨(whiteNoise k P).map (WithLp.toLp 2 : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k)),
      hmapp (whiteNoise k P)⟩)).2 fun t ↦ by
    simp only [ProbabilityMeasure.coe_mk, hcf]
    refine ((tendsto_add_atTop_iff_nat k).2 (hchar (WithLp.ofLp t))).congr fun n ↦ ?_
    have h := hAint (BoundedContinuousFunction.ofNormedAddCommGroup (windowChar (WithLp.ofLp t))
      (continuous_windowChar _) 1 fun y ↦ (norm_windowChar _ y).le) n
      (continuous_windowChar _).aestronglyMeasurable
      fun i ↦ (continuous_windowChar _).aestronglyMeasurable
    simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup] at h
    rw [h, show n + k + 1 - k = n + 1 by omega, div_eq_inv_mul, Complex.real_smul]
    push_cast
    rfl
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hweak
    (f.compContinuous ⟨WithLp.ofLp, PiLp.continuous_ofLp 2 _⟩)
  simp only [ProbabilityMeasure.coe_mk, BoundedContinuousFunction.compContinuous_apply,
    ContinuousMap.coe_mk] at h
  have hback : ∀ ν : Measure (Fin k → ℝ),
      ∫ y, f (WithLp.ofLp y) ∂(ν.map (WithLp.toLp 2 : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k))) =
        ∫ y, f y ∂ν := fun ν ↦
    integral_map hlp.aemeasurable
      (f.continuous.comp (PiLp.continuous_ofLp 2 _)).aestronglyMeasurable
  simp only [hback] at h
  refine h.congr fun n ↦ ?_
  rw [hAint f n f.continuous.aestronglyMeasurable fun i ↦ f.continuous.aestronglyMeasurable,
    show n + k + 1 - k = n + 1 by omega, smul_eq_mul, div_eq_inv_mul]

end InformationTheory
