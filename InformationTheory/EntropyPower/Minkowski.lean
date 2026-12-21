module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Equality in Minkowski's determinant inequality

For positive definite real matrices `P`, `Q` of size `n > 0`, Minkowski's inequality is
`(det P)^{1/n} + (det Q)^{1/n} ≤ (det (P + Q))^{1/n}`. Equality holds exactly when `P` and `Q` are
proportional. By a change of basis `Q = I`; for the eigenvalues `λᵢ` of `P` the statement is the
equality case of the inequality between the geometric and the arithmetic means of
`λᵢ / (1 + λᵢ)` and of `1 / (1 + λᵢ)`.

## Main statements

* `InformationTheory.det_rpow_add_det_rpow_eq_iff`
-/

@[expose] public section

open Matrix

namespace InformationTheory

variable {n : ℕ}

private theorem eq_of_rpow_prod_add_one_eq (hn : 0 < n) {l : Fin n → ℝ} (hl : ∀ i, 0 < l i)
    (h : (∏ i, l i) ^ (1 / n : ℝ) + 1 = (∏ i, (l i + 1)) ^ (1 / n : ℝ)) (i j : Fin n) :
    l i = l j := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∀ i, 0 < l i + 1 := fun i ↦ by linarith [hl i]
  have hw : ∀ i ∈ Finset.univ, (0 : ℝ) < (fun _ : Fin n ↦ (1 / n : ℝ)) i := fun i _ ↦ by positivity
  have hw1 : ∑ i : Fin n, (fun _ : Fin n ↦ (1 / n : ℝ)) i = 1 := by simp [hn'.ne']
  have ht : ∀ i ∈ Finset.univ, 0 ≤ (fun i ↦ l i / (l i + 1)) i := fun i _ ↦
    (div_pos (hl i) (h1 i)).le
  have hs : ∀ i ∈ Finset.univ, 0 ≤ (fun i ↦ 1 / (l i + 1)) i := fun i _ ↦
    (div_pos one_pos (h1 i)).le
  have a1 := Real.geom_mean_le_arith_mean_weighted Finset.univ _ _ (fun i hi ↦ (hw i hi).le) hw1 ht
  have a2 := Real.geom_mean_le_arith_mean_weighted Finset.univ _ _ (fun i hi ↦ (hw i hi).le) hw1 hs
  have b1 : ∑ i, 1 / (n : ℝ) * (l i / (l i + 1)) + ∑ i, 1 / (n : ℝ) * (1 / (l i + 1)) = 1 := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hw1
    have := (h1 i).ne'
    field_simp
  have hP : 0 < (∏ i, (l i + 1)) ^ (1 / n : ℝ) :=
    Real.rpow_pos_of_pos (Finset.prod_pos fun i _ ↦ h1 i) _
  have b2 : ∏ i, (l i / (l i + 1)) ^ (1 / n : ℝ) + ∏ i, (1 / (l i + 1)) ^ (1 / n : ℝ) = 1 := by
    rw [Real.finsetProd_rpow _ _ fun i hi ↦ ht i hi, Real.finsetProd_rpow _ _ fun i hi ↦ hs i hi,
      Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_const_one,
      Real.div_rpow (Finset.prod_nonneg fun i _ ↦ (hl i).le)
        (Finset.prod_nonneg fun i _ ↦ (h1 i).le),
      Real.div_rpow zero_le_one (Finset.prod_nonneg fun i _ ↦ (h1 i).le), Real.one_rpow,
      ← add_div, h, div_self hP.ne']
  have h2 := (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos Finset.univ _ _ hw hw1 ht).1
    (le_antisymm a1 (by linarith)) i (Finset.mem_univ _) j (Finset.mem_univ _)
  rw [div_eq_div_iff (h1 i).ne' (h1 j).ne'] at h2
  linarith

private theorem det_add_one_eq_prod {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian) :
    (H + 1).det = ∏ i, (hH.eigenvalues i + 1) := by
  have h1 := Matrix.eval_charpoly H (-1)
  rw [hH.charpoly_eq, Polynomial.eval_prod] at h1
  have h2 : (Matrix.scalar (Fin n)) (-1 : ℝ) - H = -(H + 1) := by
    rw [map_neg, map_one]; abel
  rw [h2, Matrix.det_neg, Fintype.card_fin] at h1
  have h3 : ∏ i, Polynomial.eval (-1 : ℝ) (Polynomial.X - Polynomial.C (hH.eigenvalues i)) =
      (-1) ^ n * ∏ i, (hH.eigenvalues i + 1) := by
    have h4 : ((-1 : ℝ)) ^ n = ∏ _i : Fin n, (-1 : ℝ) := by simp
    rw [h4, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp; ring
  have h5 : ((-1 : ℝ)) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  exact mul_left_cancel₀ h5 (h1.symm.trans h3)

private theorem mul_rpow_natCast_inv (hn : 0 < n) {K d : ℝ} (hK : 0 ≤ K) (hd : 0 ≤ d) :
    (K ^ n * d) ^ (1 / n : ℝ) = K * d ^ (1 / n : ℝ) := by
  rw [Real.mul_rpow (pow_nonneg hK _) hd, one_div, Real.pow_rpow_inv_natCast hK hn.ne']

/-- **Equality in Minkowski's determinant inequality**: positive definite matrices `P`, `Q` satisfy
`(det P)^{1/n} + (det Q)^{1/n} = (det (P + Q))^{1/n}` exactly when they are proportional. -/
theorem det_rpow_add_det_rpow_eq_iff (hn : 0 < n) {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) :
    P.det ^ (1 / n : ℝ) + Q.det ^ (1 / n : ℝ) = (P + Q).det ^ (1 / n : ℝ) ↔
      ∃ K : ℝ, 0 < K ∧ P = K • Q := by
  have hQd := hQ.det_pos
  constructor
  · intro h
    obtain ⟨B, hB, hBd⟩ : ∃ B : Matrix (Fin n) (Fin n) ℝ, Q = Bᵀ * B ∧ B.det ≠ 0 := by
      open scoped MatrixOrder in
      obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hQ.posSemidef.nonneg
      have hB' : Q = Bᵀ * B := by
        rw [hB, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      refine ⟨B, hB', fun h ↦ hQd.ne' ?_⟩
      rw [hB', Matrix.det_mul, h, mul_zero]
    have hBu : IsUnit B.det := isUnit_iff_ne_zero.2 hBd
    let H := (B⁻¹)ᵀ * P * B⁻¹
    have hPH : P = Bᵀ * H * B := by
      have h1 : Bᵀ * (B⁻¹)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hBu, Matrix.transpose_one]
      calc P = (Bᵀ * (B⁻¹)ᵀ) * P * (B⁻¹ * B) := by
            rw [h1, Matrix.nonsing_inv_mul _ hBu, one_mul, mul_one]
        _ = _ := by simp only [H, Matrix.mul_assoc]
    have hH : H.PosDef := by
      have h1 := hP.conjTranspose_mul_mul_same (B := B⁻¹)
        (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2
          (Matrix.isUnit_nonsing_inv_det _ hBu)))
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h1
    have hd : ∀ X : Matrix (Fin n) (Fin n) ℝ, (Bᵀ * X * B).det = X.det * Q.det := fun X ↦ by
      rw [hB]; simp only [Matrix.det_mul, Matrix.det_transpose]; ring
    have hPQ : P + Q = Bᵀ * (H + 1) * B := by
      rw [Matrix.mul_add, Matrix.add_mul, ← hPH, mul_one, ← hB]
    have hle : ∀ i, 0 < hH.1.eigenvalues i := hH.eigenvalues_pos
    have hdH : H.det = ∏ i, hH.1.eigenvalues i := by
      simpa using hH.1.det_eq_prod_eigenvalues
    have hq : 0 < Q.det ^ (1 / n : ℝ) := Real.rpow_pos_of_pos hQd _
    have h2 : (∏ i, hH.1.eigenvalues i) ^ (1 / n : ℝ) + 1 =
        (∏ i, (hH.1.eigenvalues i + 1)) ^ (1 / n : ℝ) := by
      have h3 := h
      rw [hPQ, hd, det_add_one_eq_prod hH.1] at h3
      nth_rewrite 1 [hPH] at h3
      rw [hd, hdH, Real.mul_rpow (Finset.prod_nonneg fun i _ ↦ (hle i).le) hQd.le,
        Real.mul_rpow (Finset.prod_nonneg fun i _ ↦ by linarith [hle i]) hQd.le] at h3
      exact mul_right_cancel₀ hq.ne' (by linarith)
    have h3 := eq_of_rpow_prod_add_one_eq hn hle h2
    let i₀ : Fin n := ⟨0, hn⟩
    refine ⟨hH.1.eigenvalues i₀, hle i₀, ?_⟩
    have h4 : H = hH.1.eigenvalues i₀ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      have h5 : Matrix.diagonal (RCLike.ofReal ∘ hH.1.eigenvalues : Fin n → ℝ) =
          hH.1.eigenvalues i₀ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        rw [Matrix.smul_one_eq_diagonal]
        congr 1
        funext i
        exact h3 i i₀
      have h6 := hH.1.spectral_theorem
      rw [h5, map_smul, map_one] at h6
      exact h6
    calc P = Bᵀ * H * B := hPH
      _ = Bᵀ * (hH.1.eigenvalues i₀ • (1 : Matrix (Fin n) (Fin n) ℝ)) * B :=
          congrArg (fun X ↦ Bᵀ * X * B) h4
      _ = _ := by rw [hB]; simp
  · rintro ⟨K, hK, rfl⟩
    have h1 : K • Q + Q = (K + 1) • Q := by rw [add_smul, one_smul]
    rw [h1, Matrix.det_smul, Matrix.det_smul, Fintype.card_fin,
      mul_rpow_natCast_inv hn hK.le hQd.le,
      mul_rpow_natCast_inv hn (by linarith) hQd.le]
    ring

end InformationTheory
