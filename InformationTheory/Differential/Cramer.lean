module

public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Group.IntegralConvolution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.ComplexMGF

/-! # Cramér's decomposition theorem on the real line

If the sum of two independent real random variables is Gaussian, each of them is Gaussian, possibly
with variance `0` (Cramér 1936). In terms of laws: if `μ ∗ ν` is Gaussian, so is `ν`, and so is
`μ` by commutativity.

The proof works with the moment generating function `M_ν z = ∫ exp (z x) dν(x)` of a complex
argument. The product `M_μ M_ν` is that of the Gaussian law, `exp (m z + v z² / 2)`. By Fubini both
factors are finite on `ℝ`, hence entire, and they have no zero. Jensen's inequality bounds `M_μ`
from below on `ℝ` by `exp (t E)`, with `E` the mean of `μ`, so
`|M_ν z| ≤ M_ν (Re z) ≤ exp ((m - E) Re z + v (Re z)² / 2)`. An entire function without zeros and
of such a growth is the exponential of a polynomial of degree at most `2`: it has an entire
logarithm, whose real part is at most quadratic, and the theorems of Borel-Carathéodory and
Liouville apply. So `M_ν t = exp (β t + γ t²)` for real `t`, with `β` and `γ` real, and `γ ≥ 0` by
Jensen's inequality at `t = 1` and `t = -1`. This is the moment generating function of the Gaussian
law of mean `β` and variance `2 γ`.

## Main statements

* `InformationTheory.exists_eq_gaussianReal_of_conv_eq_gaussianReal`: Cramér's theorem.
* `InformationTheory.exists_differentiable_exp_eq`: an entire function without zeros has an entire
  logarithm.
* `InformationTheory.exists_eq_polynomial_eval_of_re_le`: an entire function whose real part is at
  most `C (1 + |z| ^ n)` is a polynomial of degree at most `n`.
* `InformationTheory.exists_eq_exp_polynomial_eval_of_norm_le`: Hadamard's factorization for entire
  functions without zeros.
* `InformationTheory.integrable_exp_mul_of_conv`, `InformationTheory.mgf_id_conv`,
  `InformationTheory.complexMGF_id_conv`: moment generating functions of a convolution.
* `InformationTheory.exp_mul_integral_le_mgf`: Jensen's inequality for the moment generating
  function.
* `InformationTheory.measure_ext_of_mgf_id_eq`: a law whose moment generating function is finite
  near `0` is determined by it.

## References

* H. Cramér, *Über eine Eigenschaft der normalen Verteilungsfunktion*, Math. Z. 41 (1936),
  405-414.
* E. Lukacs, *Characteristic Functions*, 2nd ed., Griffin, 1970.
* W. Feller, *An Introduction to Probability Theory and Its Applications*, vol. II, 2nd ed.,
  Wiley, 1971, Section XV.8.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter

namespace InformationTheory

section Entire

/-- An entire function without zeros has an entire logarithm: the primitive of its logarithmic
derivative with the right value at `0`. -/
theorem exists_differentiable_exp_eq {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : ∀ z, f z ≠ 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, Complex.exp (g z) = f z := by
  have hd : Differentiable ℂ fun z ↦ deriv f z / f z :=
    Differentiable.div (fun z ↦ (hf.analyticAt z).deriv.differentiableAt) hf h0
  obtain ⟨g, hg0, hg⟩ := hd.isExactOn_univ.with_val_at 0 (Complex.log (f 0))
  have hg' : ∀ z, HasDerivAt g (deriv f z / f z) z := fun z ↦ hg z (Set.mem_univ z)
  have hq : ∀ z, HasDerivAt (fun z ↦ f z * Complex.exp (-g z)) 0 z := fun z ↦ by
    refine ((hf z).hasDerivAt.mul (hg' z).neg.cexp).congr_deriv ?_
    field_simp [h0 z]
    ring
  refine ⟨g, fun z ↦ (hg' z).differentiableAt, fun z ↦ ?_⟩
  have hc := is_const_of_deriv_eq_zero (fun z ↦ (hq z).differentiableAt)
    (fun z ↦ (hq z).deriv) z 0
  have h1 : f z * Complex.exp (-g z) = 1 := by
    rw [hc, hg0, Complex.exp_neg, Complex.exp_log (h0 0), mul_inv_cancel₀ (h0 0)]
  rw [Complex.exp_neg] at h1
  exact (eq_of_mul_inv_eq_one h1).symm

/-- An entire function whose real part is at most `C (1 + |z| ^ n)` is a polynomial of degree at
most `n`. Proof: by the Borel-Carathéodory theorem on the disk of radius `2 |z|` the function is
`O(|z| ^ n)`, and Liouville's theorem applies. -/
theorem exists_eq_polynomial_eval_of_re_le {g : ℂ → ℂ} (hg : Differentiable ℂ g) {C : ℝ} {n : ℕ}
    (h : ∀ z, (g z).re ≤ C * (1 + ‖z‖ ^ n)) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ n ∧ g = p.eval := by
  refine hg.exists_eq_polynomial_eval_of_isBigO_pow ?_
  refine Asymptotics.IsBigO.of_bound (2 * (|C| + 1) * (1 + 2 ^ n) + 3 * ‖g 0‖) ?_
  filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with z hz
  have hz0 : 0 < ‖z‖ := by linarith
  have hM : 0 < (|C| + 1) * (1 + (2 * ‖z‖) ^ n) := by positivity
  have hB := Complex.borelCaratheodory (f := g) (R := 2 * ‖z‖) (z := z) hM hg.differentiableOn
    (fun w hw ↦ by
      have hw' : ‖w‖ ≤ 2 * ‖z‖ := (mem_ball_zero_iff.mp hw).le
      calc (g w).re ≤ C * (1 + ‖w‖ ^ n) := h w
        _ ≤ (|C| + 1) * (1 + (2 * ‖z‖) ^ n) := by
          gcongr
          linarith [le_abs_self C])
    (by positivity) (by simpa using by linarith)
  have hz1 : 1 ≤ ‖z‖ ^ n := one_le_pow₀ hz
  have e : 2 * ((|C| + 1) * (1 + (2 * ‖z‖) ^ n)) * ‖z‖ / (2 * ‖z‖ - ‖z‖)
      + ‖g 0‖ * (2 * ‖z‖ + ‖z‖) / (2 * ‖z‖ - ‖z‖)
      = 2 * (|C| + 1) * (1 + 2 ^ n * ‖z‖ ^ n) + 3 * ‖g 0‖ := by
    rw [show 2 * ‖z‖ - ‖z‖ = ‖z‖ by ring, mul_pow]
    field_simp
    ring
  rw [e] at hB
  rw [norm_pow]
  calc ‖g z‖ ≤ 2 * (|C| + 1) * (1 + 2 ^ n * ‖z‖ ^ n) + 3 * ‖g 0‖ := hB
    _ ≤ 2 * (|C| + 1) * (‖z‖ ^ n + 2 ^ n * ‖z‖ ^ n) + 3 * ‖g 0‖ * ‖z‖ ^ n :=
      add_le_add (by gcongr) (le_mul_of_one_le_right (by positivity) hz1)
    _ = (2 * (|C| + 1) * (1 + 2 ^ n) + 3 * ‖g 0‖) * ‖z‖ ^ n := by ring

/-- **Hadamard's factorization** for entire functions without zeros: if `f` has no zero and
`|f z| ≤ exp (C (1 + |z| ^ n))`, then `f` is the exponential of a polynomial of degree at most
`n`. -/
theorem exists_eq_exp_polynomial_eval_of_norm_le {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h0 : ∀ z, f z ≠ 0) {C : ℝ} {n : ℕ} (h : ∀ z, ‖f z‖ ≤ rexp (C * (1 + ‖z‖ ^ n))) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ n ∧ ∀ z, f z = Complex.exp (p.eval z) := by
  obtain ⟨g, hg, hgf⟩ := exists_differentiable_exp_eq hf h0
  obtain ⟨p, hp, rfl⟩ := exists_eq_polynomial_eval_of_re_le hg (C := C) (n := n) fun z ↦ by
    have hz := h z
    rwa [← hgf z, Complex.norm_exp, Real.exp_le_exp] at hz
  exact ⟨p, hp, fun z ↦ (hgf z).symm⟩

end Entire

section MomentGeneratingFunction

variable {μ ν : Measure ℝ}

/-- If `exp (t x)` is integrable for the convolution `μ ∗ ν` and `μ ≠ 0`, it is integrable for
`ν`, by Fubini's theorem. -/
theorem integrable_exp_mul_of_conv [NeZero μ] [SFinite ν] {t : ℝ}
    (h : Integrable (fun x ↦ rexp (t * x)) (μ ∗ ν)) : Integrable (fun x ↦ rexp (t * x)) ν := by
  obtain ⟨x, hx⟩ := ((integrable_conv_iff h.aestronglyMeasurable).mp h).1.exists
  refine (hx.const_mul (rexp (-(t * x)))).congr (ae_of_all _ fun y ↦ ?_)
  simp only [← Real.exp_add]
  congr 1
  ring

/-- The moment generating function of a convolution is the product of the moment generating
functions. -/
theorem mgf_id_conv [SFinite μ] [SFinite ν] {t : ℝ}
    (h : Integrable (fun x ↦ rexp (t * x)) (μ ∗ ν)) :
    mgf id (μ ∗ ν) t = mgf id μ t * mgf id ν t := by
  simp only [mgf, id]
  rw [integral_conv h, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [mul_add, Real.exp_add, integral_const_mul]

/-- The complex moment generating function of a convolution is the product of the complex moment
generating functions. -/
theorem complexMGF_id_conv [SFinite μ] [SFinite ν] {z : ℂ}
    (h : Integrable (fun x ↦ rexp (z.re * x)) (μ ∗ ν)) :
    complexMGF id (μ ∗ ν) z = complexMGF id μ z * complexMGF id ν z := by
  have h' : Integrable (fun x : ℝ ↦ Complex.exp (z * x)) (μ ∗ ν) :=
    integrable_cexp_mul_of_re_mem_integrableExpSet (X := id) aemeasurable_id h
  simp only [complexMGF, id]
  rw [integral_conv h', ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [Complex.ofReal_add, mul_add, Complex.exp_add, integral_const_mul]

/-- **Jensen's inequality** for the moment generating function: `exp (t E X) ≤ E exp (t X)`. -/
theorem exp_mul_integral_le_mgf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {t : ℝ} (hX : Integrable X P)
    (h : Integrable (fun ω ↦ rexp (t * X ω)) P) : rexp (t * ∫ ω, X ω ∂P) ≤ mgf X P t := by
  rw [← integral_const_mul]
  exact convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ ↦ Set.mem_univ _) (hX.const_mul t) h

/-- A law whose moment generating function is finite in a neighbourhood of `0` is determined by
its moment generating function. Proof: the complex moment generating functions agree on a strip
that contains the imaginary axis, so the characteristic functions are equal. -/
theorem measure_ext_of_mgf_id_eq [IsProbabilityMeasure μ] [IsFiniteMeasure ν]
    (h0 : 0 ∈ interior (integrableExpSet id μ)) (h : mgf id μ = mgf id ν) : μ = ν := by
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [← complexMGF_id_mul_I, ← complexMGF_id_mul_I]
  exact eqOn_complexMGF_of_mgf h (by simpa using h0)

end MomentGeneratingFunction

/-- **Cramér's theorem** (Cramér 1936) on the real line: if the sum of two independent random
variables is Gaussian, each of them is Gaussian. Proof: the moment generating functions of the two
laws extend to entire functions without zeros, whose product is `exp` of a polynomial of degree at
most `2`; Jensen's inequality for one of them bounds the growth of the other, which by Hadamard's
factorization is `exp` of a polynomial of degree at most `2`, the moment generating function of a
Gaussian law. -/
theorem exists_eq_gaussianReal_of_conv_eq_gaussianReal (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {m : ℝ} {v : NNReal} (h : μ ∗ ν = gaussianReal m v) :
    ∃ (m' : ℝ) (v' : NNReal), ν = gaussianReal m' v' := by
  have hG : ∀ t : ℝ, Integrable (fun x ↦ rexp (t * x)) (μ ∗ ν) := fun t ↦ by
    rw [h]
    exact integrable_exp_mul_gaussianReal t
  have hν : ∀ t : ℝ, Integrable (fun x ↦ rexp (t * x)) ν := fun t ↦
    integrable_exp_mul_of_conv (hG t)
  have hμ : ∀ t : ℝ, Integrable (fun x ↦ rexp (t * x)) μ := fun t ↦
    integrable_exp_mul_of_conv (μ := ν) (by rw [Measure.conv_comm]; exact hG t)
  have hμs : integrableExpSet id μ = Set.univ := Set.eq_univ_of_forall hμ
  have hνs : integrableExpSet id ν = Set.univ := Set.eq_univ_of_forall hν
  have hμ1 : Integrable id μ := integrable_of_mem_interior_integrableExpSet (by simp [hμs])
  have hν1 : Integrable id ν := integrable_of_mem_interior_integrableExpSet (by simp [hνs])
  -- The complex moment generating function of `ν` is entire.
  have hd : Differentiable ℂ (complexMGF id ν) := fun z ↦
    (hasDerivAt_complexMGF (by simp [hνs])).differentiableAt
  -- It has no zero, because its product with that of `μ` has none.
  have h0 : ∀ z, complexMGF id ν z ≠ 0 := fun z hz ↦ by
    have hp := complexMGF_id_conv (μ := μ) (ν := ν) (hG z.re)
    rw [h, complexMGF_id_gaussianReal, hz, mul_zero] at hp
    exact Complex.exp_ne_zero _ hp
  -- Its growth, from Jensen's inequality for `μ`.
  have hb : ∀ t : ℝ, mgf id ν t ≤ rexp ((m - ∫ x, id x ∂μ) * t + v * t ^ 2 / 2) := fun t ↦ by
    have hp := mgf_id_conv (μ := μ) (ν := ν) (hG t)
    rw [h, mgf_id_gaussianReal] at hp
    have hJ := mul_le_mul_of_nonneg_right (exp_mul_integral_le_mgf (t := t) hμ1 (hμ t))
      (mgf_nonneg (X := id) (μ := ν) (t := t))
    rw [← hp] at hJ
    rw [show (m - ∫ x, id x ∂μ) * t + v * t ^ 2 / 2
        = -(t * ∫ x, id x ∂μ) + (m * t + v * t ^ 2 / 2) by ring, Real.exp_add, Real.exp_neg,
      ← div_eq_inv_mul, le_div_iff₀' (Real.exp_pos _)]
    exact hJ
  obtain ⟨p, hp, hpe⟩ := exists_eq_exp_polynomial_eval_of_norm_le hd h0
    (C := |m - ∫ x, id x ∂μ| + v) (n := 2) fun z ↦ by
      refine norm_complexMGF_le_mgf.trans ((hb z.re).trans (Real.exp_le_exp.mpr ?_))
      have hre : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
      have h1 : (m - ∫ x, id x ∂μ) * z.re ≤ |m - ∫ x, id x ∂μ| * (1 + ‖z‖ ^ 2) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        gcongr
        nlinarith [sq_nonneg (‖z‖ - 1)]
      have h2 : (v : ℝ) * z.re ^ 2 / 2 ≤ v * (1 + ‖z‖ ^ 2) := by
        rw [mul_div_assoc]
        gcongr
        nlinarith [sq_le_sq' (abs_le.mp hre).1 (abs_le.mp hre).2, sq_nonneg z.re]
      linarith
  -- On the real line it is `exp` of a real polynomial `β t + γ t²`.
  have hreal : ∀ t : ℝ,
      mgf id ν t = rexp ((p.coeff 0).re + (p.coeff 1).re * t + (p.coeff 2).re * t ^ 2) := fun t ↦ by
    have e : p.eval (t : ℂ) = p.coeff 0 + p.coeff 1 * t + p.coeff 2 * (t ^ 2 : ℝ) := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
      simp [Finset.sum_range_succ]
    have hn := congrArg norm (hpe t)
    rw [complexMGF_ofReal, Complex.norm_real, Real.norm_of_nonneg mgf_nonneg, Complex.norm_exp,
      e] at hn
    simpa only [Complex.add_re, Complex.re_mul_ofReal] using hn
  have hα : (p.coeff 0).re = 0 := by
    have := hreal 0
    simpa [mgf_zero] using this.symm
  have hγ : 0 ≤ (p.coeff 2).re := by
    have h1 := exp_mul_integral_le_mgf (t := 1) hν1 (hν 1)
    have h2 := exp_mul_integral_le_mgf (t := -1) hν1 (hν (-1))
    rw [hreal, Real.exp_le_exp, hα] at h1 h2
    linarith
  refine ⟨(p.coeff 1).re, (2 * (p.coeff 2).re).toNNReal, ?_⟩
  refine measure_ext_of_mgf_id_eq (by simp [hνs]) (funext fun t ↦ ?_)
  rw [hreal, mgf_id_gaussianReal, hα]
  dsimp only
  rw [Real.coe_toNNReal _ (by positivity)]
  congr 1
  ring

end InformationTheory
