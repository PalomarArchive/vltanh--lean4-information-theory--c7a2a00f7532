module

public import InformationTheory.Channels.HiddenMarkov
public import InformationTheory.Channels.MemorylessProduct
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! # Fano's inequality, letter by letter

Let a block `x` of `n` letters of an alphabet of `m` letters be estimated by `g(w)` from a chance
variable `w`, with `n e` letters wrong on average. Then the conditional entropy of `x` given `w` is
at most `n (h(e) + e log (m - 1))`, `h` the binary entropy (Fano 1952; Cover and Thomas, *Elements
of Information Theory*, Section 2.10). Proof by Gibbs' inequality against the law under which, given
the estimate, each letter is right with probability `1 - e` and each of the `m - 1` wrong letters
has probability `e / (m - 1)`, independently.

## Main results

* `InformationTheory.condEntropy_le_fano`
-/

@[expose] public section

open Finset Real

namespace InformationTheory

variable {W X : Type*} [Fintype W] [Fintype X] [DecidableEq X]

/-- The reference law of a letter given its estimate `b`: `1 - e` for `b`, `e / (m - 1)` for each
other letter. -/
private noncomputable def fanoLetter (e : ℝ) (b a : X) : ℝ :=
  if a = b then 1 - e else e / (Fintype.card X - 1)

private theorem fanoLetter_nonneg {e : ℝ} (he₀ : 0 ≤ e) (he₁ : e ≤ 1) (b a : X) :
    0 ≤ fanoLetter e b a := by
  unfold fanoLetter
  split_ifs
  · linarith
  · rcases Nat.lt_or_ge (Fintype.card X) 1 with h | h
    · have : Fintype.card X = 0 := by omega
      exact ((Fintype.card_eq_zero_iff.mp this).false b).elim
    · have : (1 : ℝ) ≤ Fintype.card X := by exact_mod_cast h
      exact div_nonneg he₀ (by linarith)

private theorem sum_fanoLetter {e : ℝ} (hm : 2 ≤ Fintype.card X ∨ e = 0) (b : X) :
    ∑ a, fanoLetter e b a = 1 := by
  unfold fanoLetter
  rw [sum_ite, filter_eq' univ b, ite_eq_left (mem_univ b), sum_singleton, sum_const]
  have hc : (univ.filter fun a ↦ ¬ a = b).card = Fintype.card X - 1 := by
    rw [filter_ne' univ b, card_erase_of_mem (mem_univ b), card_univ]
  rw [hc, nsmul_eq_mul]
  rcases hm with hm | rfl
  · have h1 : (1 : ℕ) ≤ Fintype.card X := by omega
    rw [Nat.cast_sub h1, Nat.cast_one]
    have : (Fintype.card X : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ Fintype.card X := by exact_mod_cast hm
      linarith
    field_simp
    ring
  · simp

/-- **Fano's inequality, letter by letter.** For a joint law `p` of a chance variable `w` and a block
`x` of `n` letters, and an estimate `g w` of `x` that has `n e` wrong letters on average, the
conditional entropy of `x` given `w` is at most `n (h(e) + e log (m - 1))`, `m` the number of
letters. -/
theorem condEntropy_le_fano {n : ℕ} {p : W × (Fin n → X) → ℝ}
    (hp : (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1) (g : W → Fin n → X) {e : ℝ}
    (he : ∑ a, p a * (#{k | g a.1 k ≠ a.2 k} : ℝ) = n * e) :
    condEntropy p ≤ n * (binEntropy e + e * Real.log (Fintype.card X - 1)) := by
  classical
  set m := Fintype.card X with hm_def
  set c : W × (Fin n → X) → ℝ := fun a ↦ (#{k | g a.1 k ≠ a.2 k} : ℝ) with hc_def
  have hc0 : ∀ a, 0 ≤ c a := fun a ↦ Nat.cast_nonneg _
  have hcn : ∀ a, c a ≤ n := fun a ↦ by
    have h := card_filter_le (univ : Finset (Fin n)) fun k ↦ g a.1 k ≠ a.2 k
    rw [card_univ, Fintype.card_fin] at h
    simp only [hc_def]
    exact_mod_cast h
  have hpw : ∀ a, p a ≤ marginalFst p a.1 := fun a ↦
    single_le_sum (f := fun x ↦ p (a.1, x)) (fun x _ ↦ hp.1 _) (mem_univ a.2)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- one block of no letters: the conditional entropy is zero
    have h0 : condEntropy p = 0 := by
      rw [condEntropy]
      refine neg_eq_zero.2 (sum_eq_zero fun a _ ↦ ?_)
      have : marginalFst p a.1 = p a := by
        simp only [marginalFst]
        rw [Fintype.sum_unique]
        exact congrArg p (Prod.ext rfl (Subsingleton.elim _ _))
      rw [this]
      by_cases ha : p a = 0
      · simp [ha]
      · simp [div_self ha]
    simp [h0]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have he0 : 0 ≤ e := by
    have : 0 ≤ (n : ℝ) * e := he ▸ sum_nonneg fun a _ ↦ mul_nonneg (hp.1 a) (hc0 a)
    exact nonneg_of_mul_nonneg_right (by linarith) hn'
  have he1 : e ≤ 1 := by
    have : (n : ℝ) * e ≤ n * 1 := by
      rw [← he, mul_one, ← one_mul (n : ℝ), ← hp.2, sum_mul]
      exact sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hcn a) (hp.1 a)
    exact le_of_mul_le_mul_left this hn'
  -- the errors of the support
  have herr0 : e = 0 → ∀ a, 0 < p a → c a = 0 := by
    intro h a ha
    have hz : ∑ a, p a * c a = 0 := by rw [he, h, mul_zero]
    have := (sum_eq_zero_iff_of_nonneg fun a _ ↦ mul_nonneg (hp.1 a) (hc0 a)).1 hz a (mem_univ a)
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 ha.ne'
    · exact h1
  have herr1 : e = 1 → ∀ a, 0 < p a → c a = n := by
    intro h a ha
    have hz : ∑ a, p a * (n - c a) = 0 := by
      have h1 : ∑ a, p a * (n - c a) = n * ∑ a, p a - ∑ a, p a * c a := by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun a _ ↦ by ring
      rw [h1, hp.2, show ∑ a, p a * c a = n * e from he, h]
      ring
    have := (sum_eq_zero_iff_of_nonneg fun a _ ↦ mul_nonneg (hp.1 a)
      (sub_nonneg.2 (hcn a))).1 hz a (mem_univ a)
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 ha.ne'
    · linarith
  have hm : 2 ≤ m ∨ e = 0 := by
    by_contra h
    push_neg at h
    have hsub : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have : ∀ a, c a = 0 := fun a ↦ by
      simp only [hc_def, Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
      exact fun k _ h ↦ h (Subsingleton.elim _ _)
    have h3 : (n : ℝ) * e = 0 := by
      rw [← he]
      exact sum_eq_zero fun a _ ↦ by
        rw [show ((#{k | g a.1 k ≠ a.2 k} : ℕ) : ℝ) = c a from rfl, this a, mul_zero]
    rcases mul_eq_zero.1 h3 with h1 | h1
    · linarith
    · exact h.2 h1
  -- the reference law
  set q : (Fin n → X) → (Fin n → X) → ℝ := fun b x ↦ ∏ k, fanoLetter e (b k) (x k) with hq_def
  have hq0 : ∀ b x, 0 ≤ q b x := fun b x ↦
    prod_nonneg fun k _ ↦ fanoLetter_nonneg he0 he1 _ _
  have hq1 : ∀ b, ∑ x, q b x = 1 := fun b ↦ by
    rw [hq_def]
    simp only
    rw [sum_prod_apply]
    exact prod_eq_one fun k _ ↦ sum_fanoLetter hm (b k)
  -- the letters of positive probability have positive reference factors
  have hfac : ∀ a, 0 < p a → ∀ k, 0 < fanoLetter e (g a.1 k) (a.2 k) := by
    intro a ha k
    unfold fanoLetter
    split_ifs with hk
    · rcases lt_or_eq_of_le he1 with h | h
      · linarith
      · -- every letter is wrong, but the letter `k` is right
        exfalso
        have hcn' := herr1 h a ha
        have hlt : c a < n := by
          have : #{k | g a.1 k ≠ a.2 k} < (univ : Finset (Fin n)).card := by
            refine card_lt_card ⟨filter_subset _ _, fun hsub ↦ ?_⟩
            have := hsub (mem_univ k)
            simp only [mem_filter, mem_univ, true_and] at this
            exact this hk.symm
          simp only [card_univ, Fintype.card_fin] at this
          simp only [hc_def]
          exact_mod_cast this
        linarith
    · have hm2 : 2 ≤ m := by
        rcases hm with h | h
        · exact h
        · exfalso
          have hca := herr0 h a ha
          have : k ∈ (univ.filter fun k ↦ g a.1 k ≠ a.2 k) := by
            simp only [mem_filter, mem_univ, true_and]
            exact fun h' ↦ hk h'.symm
          have : (1 : ℝ) ≤ c a := by
            simp only [hc_def]
            exact_mod_cast card_pos.2 ⟨k, this⟩
          linarith
      have he' : 0 < e := by
        rcases lt_or_eq_of_le he0 with h | h
        · exact h
        · exfalso
          have hca := herr0 h.symm a ha
          have : k ∈ (univ.filter fun k ↦ g a.1 k ≠ a.2 k) := by
            simp only [mem_filter, mem_univ, true_and]
            exact fun h' ↦ hk h'.symm
          have : (1 : ℝ) ≤ c a := by
            simp only [hc_def]
            exact_mod_cast card_pos.2 ⟨k, this⟩
          linarith
      have : (1 : ℝ) < m := by exact_mod_cast hm2
      exact div_pos he' (by linarith)
  set r : W × (Fin n → X) → ℝ := fun a ↦ marginalFst p a.1 * q (g a.1) a.2 with hr_def
  have hr : (∀ a, 0 ≤ r a) ∧ ∑ a, r a = 1 := by
    refine ⟨fun a ↦ mul_nonneg ((marginalFst_isProb hp).1 _) (hq0 _ _), ?_⟩
    rw [Fintype.sum_prod_type]
    simp only [hr_def, ← mul_sum, hq1, mul_one]
    exact (marginalFst_isProb hp).2
  have hpr : ∀ a, r a = 0 → p a = 0 := by
    intro a hra
    by_contra hpa
    have hpa' : 0 < p a := lt_of_le_of_ne (hp.1 a) (Ne.symm hpa)
    have h1 : 0 < marginalFst p a.1 := lt_of_lt_of_le hpa' (hpw a)
    have h2 : 0 < q (g a.1) a.2 := prod_pos fun k _ ↦ hfac a hpa' k
    exact (mul_pos h1 h2).ne' hra
  have hgibbs := (entropy_le_neg_sum_mul_log hp hr hpr).1
  -- `-∑ p log r = H(w) - ∑ p log q`
  have hsplit : -∑ a, p a * Real.log (r a) =
      entropy (marginalFst p) - ∑ a, p a * Real.log (q (g a.1) a.2) := by
    have h1 : ∀ a, p a * Real.log (r a) =
        p a * Real.log (marginalFst p a.1) + p a * Real.log (q (g a.1) a.2) := by
      intro a
      rcases eq_or_lt_of_le (hp.1 a) with h | h
      · simp [← h]
      · rw [hr_def]
        simp only
        rw [Real.log_mul (lt_of_lt_of_le h (hpw a)).ne'
          (prod_pos fun k _ ↦ hfac a h k).ne', mul_add]
    have h2 : ∑ a, p a * Real.log (marginalFst p a.1) = -entropy (marginalFst p) := by
      rw [entropy, Fintype.sum_prod_type, ← sum_neg_distrib]
      refine sum_congr rfl fun w _ ↦ ?_
      show ∑ x, p (w, x) * Real.log (marginalFst p w) = _
      rw [← sum_mul, Real.negMulLog]
      simp only [marginalFst]
      ring
    simp only [h1, sum_add_distrib, h2]
    ring
  -- `∑ p log q`, letter by letter
  have hlogq : ∑ a, p a * Real.log (q (g a.1) a.2) =
      (n - n * e) * Real.log (1 - e) + n * e * Real.log (e / (m - 1)) := by
    have h1 : ∀ a, p a * Real.log (q (g a.1) a.2) =
        ∑ k, p a * Real.log (fanoLetter e (g a.1 k) (a.2 k)) := by
      intro a
      rcases eq_or_lt_of_le (hp.1 a) with h | h
      · simp [← h]
      · rw [← mul_sum, hq_def]
        simp only
        rw [Real.log_prod fun k _ ↦ (hfac a h k).ne']
    set L1 := Real.log (e / (m - 1)) with hL1
    set L0 := Real.log (1 - e) with hL0
    have h2 : ∀ a k, p a * Real.log (fanoLetter e (g a.1 k) (a.2 k)) =
        p a * (if g a.1 k ≠ a.2 k then L1 - L0 else 0) + p a * L0 := by
      intro a k
      unfold fanoLetter
      by_cases hk : a.2 k = g a.1 k
      · have h' : ¬ g a.1 k ≠ a.2 k := fun h ↦ h hk.symm
        rw [ite_eq_left hk, ite_eq_right h']
        ring
      · have h' : g a.1 k ≠ a.2 k := fun h ↦ hk h.symm
        rw [ite_eq_right hk, ite_eq_left h']
        ring
    have h3 : ∀ a, ∑ k : Fin n, (if g a.1 k ≠ a.2 k then L1 - L0 else 0) = c a * (L1 - L0) :=
      fun a ↦ by rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
    have h4 : ∑ a, p a * Real.log (q (g a.1) a.2) =
        ∑ a, (p a * c a) * (L1 - L0) + ∑ a, p a * (n * L0) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [h1 a]
      simp only [h2]
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, h3, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    rw [h4, ← sum_mul, ← sum_mul, show ∑ a, p a * c a = n * e from he, hp.2]
    ring
  rw [condEntropy_eq_entropy_sub hp.1]
  calc entropy p - entropy (marginalFst p)
      ≤ -∑ a, p a * Real.log (r a) - entropy (marginalFst p) := by linarith
    _ = -((n - n * e) * Real.log (1 - e) + n * e * Real.log (e / (m - 1))) := by
        rw [hsplit, hlogq]; ring
    _ = n * (binEntropy e + e * Real.log (m - 1)) := by
        rcases eq_or_lt_of_le he0 with h | h
        · simp [← h]
        · rcases hm with hm2 | h0
          · have : (1 : ℝ) < m := by exact_mod_cast hm2
            rw [Real.log_div h.ne' (by linarith)]
            rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog,
              Real.negMulLog]
            ring
          · exact absurd h0 h.ne' 

end InformationTheory
