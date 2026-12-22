module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # Matrices with a positive quadratic form, and changes of some coordinates

If a real matrix `A` satisfies `v ⬝ A v ≥ c |v|²` with `c > 0`, then `|det A| ≥ cⁿ`: the image of
the unit ball contains the ball of radius `c`. The same bound holds for every principal submatrix.
So the map that replaces some of the coordinates of `x` by the same coordinates of `A x`, and keeps
the others, multiplies volumes by at least `cⁿ` when `c ≤ 1`.

## Main statements

* `InformationTheory.pow_card_le_abs_det`
* `InformationTheory.pow_card_le_abs_det_replaceRows`
* `InformationTheory.lintegral_comp_mulVec`: change of variables by a matrix.
* `InformationTheory.lintegral_prod_blocks`: the integral of a product over blocks.
-/

@[expose] public section

open MeasureTheory Matrix

namespace InformationTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A matrix with `v ⬝ A v ≥ c |v|²`, `c > 0`, has `|det A| ≥ cⁿ`. -/
theorem pow_card_le_abs_det {A : Matrix ι ι ℝ} {c : ℝ} (hc : 0 < c)
    (hA : ∀ v : ι → ℝ, c * ∑ i, v i ^ 2 ≤ ∑ i, v i * (A *ᵥ v) i) :
    c ^ Fintype.card ι ≤ |A.det| := by
  let E := EuclideanSpace ℝ ι
  let L : E →ₗ[ℝ] E := Matrix.toLpLin 2 2 A
  have hLA : ∀ v : E, ∀ i, L v i = (A *ᵥ (v : ι → ℝ)) i := fun v i ↦ rfl
  have hnorm : ∀ v : E, c * ‖v‖ ≤ ‖L v‖ := by
    intro v
    have h1 : c * ‖v‖ ^ 2 ≤ inner ℝ v (L v) := by
      rw [EuclideanSpace.norm_sq_eq, PiLp.inner_apply]
      simpa [hLA, mul_comm] using hA v
    have h2 := real_inner_le_norm v (L v)
    rcases (norm_nonneg v).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]; exact norm_nonneg _
    · refine le_of_mul_le_mul_left ?_ h0
      nlinarith
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun v hv ↦ ?_
    have := hnorm v
    rw [hv, norm_zero] at this
    exact norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg v]) (norm_nonneg v))
  have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.1 hinj
  have hdet : LinearMap.det L = A.det := by
    rw [show L = Matrix.toLpLin 2 2 A from rfl]
    exact LinearMap.det_toLpLin _ A
  have hsub : Metric.ball (0 : E) c ⊆ L '' Metric.ball (0 : E) 1 := by
    intro w hw
    obtain ⟨v, rfl⟩ := hsurj w
    refine ⟨v, ?_, rfl⟩
    rw [mem_ball_zero_iff] at hw ⊢
    have := (hnorm v).trans_lt hw
    exact (mul_lt_iff_lt_one_right hc).1 this
  have hv := measure_mono (μ := volume) hsub
  rw [Measure.addHaar_image_linearMap, hdet, Measure.addHaar_ball_of_pos _ _ hc,
    finrank_euclideanSpace] at hv
  have h0 : volume (Metric.ball (0 : E) 1) ≠ 0 := (Metric.measure_ball_pos _ _ one_pos).ne'
  have h1 : volume (Metric.ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).1 ((ENNReal.mul_le_mul_iff_left h0 h1).1 hv)

/-- The matrix whose rows of index in `s` are those of `A` and whose other rows are those of the
identity. -/
def replaceRows (A : Matrix ι ι ℝ) (s : ι → Prop) [DecidablePred s] : Matrix ι ι ℝ :=
  fun i j ↦ if s i then A i j else (1 : Matrix ι ι ℝ) i j

theorem replaceRows_mulVec (A : Matrix ι ι ℝ) (s : ι → Prop) [DecidablePred s] (x : ι → ℝ) (i : ι) :
    (replaceRows A s *ᵥ x) i = if s i then (A *ᵥ x) i else x i := by
  by_cases hi : s i
  · simp [replaceRows, Matrix.mulVec, dotProduct, hi]
  · have : (replaceRows A s *ᵥ x) i = ((1 : Matrix ι ι ℝ) *ᵥ x) i := by
      simp only [replaceRows, Matrix.mulVec, dotProduct, hi, ite_false]
    rw [this, Matrix.one_mulVec]
    simp [hi]

/-- Replacing coordinates of `x` by those of `A x`, for a matrix with `v ⬝ A v ≥ c |v|²` and
`0 < c ≤ 1`, multiplies volumes by at least `cⁿ`. -/
theorem pow_card_le_abs_det_replaceRows {A : Matrix ι ι ℝ} {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hA : ∀ v : ι → ℝ, c * ∑ i, v i ^ 2 ≤ ∑ i, v i * (A *ᵥ v) i) (s : ι → Prop)
    [DecidablePred s] : c ^ Fintype.card ι ≤ |(replaceRows A s).det| := by
  have h1 : (replaceRows A s).det = (toSquareBlockProp (replaceRows A s) s).det *
      (toSquareBlockProp (replaceRows A s) fun i ↦ ¬ s i).det := by
    refine twoBlockTriangular_det _ s fun i hi j hj ↦ ?_
    have : i ≠ j := fun h ↦ hi (h ▸ hj)
    simp [replaceRows, hi, Matrix.one_apply_ne this]
  have h2 : toSquareBlockProp (replaceRows A s) (fun i ↦ ¬ s i) = 1 := by
    ext i j
    have h : toSquareBlockProp (replaceRows A s) (fun i ↦ ¬ s i) i j =
        if s i then A i j else (1 : Matrix ι ι ℝ) i j := rfl
    rw [h, ite_eq_right i.2]
    by_cases hij : i = j
    · rw [hij, Matrix.one_apply_eq, Matrix.one_apply_eq]
    · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne fun h ↦ hij (Subtype.ext h)]
  have h3 := pow_card_le_abs_det (A := toSquareBlockProp (replaceRows A s) s) hc fun v ↦ by
    have h := hA fun i ↦ if h : s i then v ⟨i, h⟩ else 0
    have e1 : ∀ f : ι → ℝ, (∀ i, ¬ s i → f i = 0) → ∑ i, f i = ∑ i : {i // s i}, f i := by
      intro f hf
      rw [← Finset.sum_subtype (Finset.univ.filter s) (by simp) f, Finset.sum_filter_of_ne]
      intro i _ hi
      by_contra h
      exact hi (hf i h)
    rw [e1 _ fun i hi ↦ by simp [hi], e1 _ fun i hi ↦ by simp [hi]] at h
    have e2 : ∀ i : {i // s i}, (A *ᵥ fun i ↦ if h : s i then v ⟨i, h⟩ else 0) i =
        (toSquareBlockProp (replaceRows A s) s *ᵥ v) i := by
      intro i
      simp only [Matrix.mulVec, dotProduct]
      rw [e1 _ fun j hj ↦ by simp [hj]]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [toSquareBlockProp_def, replaceRows, i.2, j.2]
    simpa [e2, Subtype.prop] using h
  rw [h1, h2, det_one, mul_one]
  refine le_trans (pow_le_pow_of_le_one hc.le hc1 ?_) h3
  exact Fintype.card_subtype_le s

/-- Change of variables by an invertible matrix: `|det A| ∫ F(A x) dx = ∫ F(y) dy`. -/
theorem lintegral_comp_mulVec {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) {F : (ι → ℝ) → ENNReal}
    (hF : Measurable F) :
    ENNReal.ofReal |A.det| * ∫⁻ x, F (A *ᵥ x) = ∫⁻ y, F y := by
  have hm : Measurable fun x : ι → ℝ ↦ A *ᵥ x :=
    (Matrix.toLin' A).continuous_of_finiteDimensional.measurable
  have h := Real.map_matrix_volume_pi_eq_smul_volume_pi hA
  have h1 : ∫⁻ x, F (A *ᵥ x) = ENNReal.ofReal |A.det⁻¹| * ∫⁻ y, F y := by
    rw [← lintegral_map hF hm]
    have : Measure.map (fun x : ι → ℝ ↦ A *ᵥ x) volume =
        ENNReal.ofReal |A.det⁻¹| • (volume : Measure (ι → ℝ)) := h
    rw [this, lintegral_smul_measure, smul_eq_mul]
  rw [h1, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, mul_inv_cancel₀ hA]
  simp

/-- A product of functions of integral at most `1`, each of its own variable, has integral at most
`1`. -/
theorem lintegral_prod_le_one {κ E : Type*} [Fintype κ] [MeasureSpace E]
    [SigmaFinite (volume : Measure E)] {τ : κ → E → ℝ} (hm : ∀ a, Measurable (τ a))
    (h0 : ∀ a y, 0 ≤ τ a y) (h1 : ∀ a, ∫⁻ y, ENNReal.ofReal (τ a y) ≤ 1) :
    ∫⁻ z : κ → E, ENNReal.ofReal (∏ a, τ a (z a)) ≤ 1 := by
  have hfin : ∀ a, Integrable (τ a) := fun a ↦ ⟨(hm a).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (h0 a))).2 ((h1 a).trans_lt ENNReal.one_lt_top)⟩
  have hi : Integrable fun z : κ → E ↦ ∏ a, τ a (z a) := Integrable.fintype_prod_dep hfin
  rw [← ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun z ↦ Finset.prod_nonneg fun a _ ↦ h0 a _),
    integral_fintype_prod_volume_eq_prod, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal
    (Finset.prod_le_one₀ (fun a _ ↦ integral_nonneg (h0 a)) fun a _ ↦ ?_)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (h0 a)) (hm a).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1 a)

omit [DecidableEq ι] in
/-- The integral over `ℝ^{κ × ι}` of a product over the blocks `a ∈ κ` of functions of the block. -/
theorem lintegral_prod_blocks {κ : Type*} [Fintype κ] {τ : κ → (ι → ℝ) → ℝ}
    (hm : ∀ a, Measurable (τ a)) (h0 : ∀ a y, 0 ≤ τ a y)
    (h1 : ∀ a, ∫⁻ y, ENNReal.ofReal (τ a y) ≤ 1) :
    ∫⁻ x : κ × ι → ℝ, ENNReal.ofReal (∏ a, τ a fun b ↦ x (a, b)) ≤ 1 := by
  have hcurry : MeasurePreserving (MeasurableEquiv.curry κ ι ℝ) := by
    refine ⟨(MeasurableEquiv.curry κ ι ℝ).measurable, ?_⟩
    symm
    refine Measure.pi_eq_generateFrom (fun _ ↦ generateFrom_pi) (fun _ ↦ isPiSystem_pi)
      (fun _ ↦ Measure.FiniteSpanningSetsIn.pi fun _ ↦
        ((volume : Measure ℝ).toFiniteSpanningSetsIn).mono fun s hs ↦ by simpa using hs)
      fun s hs ↦ ?_
    choose t ht hst using hs
    rw [Measure.map_apply (MeasurableEquiv.curry κ ι ℝ).measurable
      (MeasurableSet.univ_pi fun a ↦ hst a ▸ MeasurableSet.univ_pi fun b ↦ ht a b trivial)]
    have : (MeasurableEquiv.curry κ ι ℝ) ⁻¹' (Set.univ.pi s) =
        Set.univ.pi fun ab : κ × ι ↦ t ab.1 ab.2 := by
      ext x
      simp only [← hst, Set.mem_preimage, Set.mem_univ_pi, Prod.forall]
      rfl
    rw [this, volume_pi_pi, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [← hst a]
    exact (Measure.pi_pi _ _).symm
  have hG : Measurable fun z : κ → ι → ℝ ↦ ENNReal.ofReal (∏ a, τ a (z a)) :=
    (Finset.measurable_fun_prod _ fun a _ ↦ (hm a).comp (measurable_pi_apply a)).ennreal_ofReal
  exact (hcurry.lintegral_comp hG).trans_le (lintegral_prod_le_one hm h0 h1)

end InformationTheory
