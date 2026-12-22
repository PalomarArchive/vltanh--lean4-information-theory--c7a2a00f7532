module

public import InformationTheory.Entropy.Basic
public import Mathlib.Analysis.Convex.Birkhoff
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix

/-! # Properties of the entropy of a finite distribution

For a probability vector `p` on a finite type `α`:

* `H(p) = 0` exactly when one outcome has probability one, and `H(p) > 0` otherwise;
* `H(p) ≤ log |α|`, with equality exactly for the uniform law;
* any change toward equalization of two probabilities increases `H`, and so does any doubly
  stochastic averaging `p' = A p`, unless `p'` is a rearrangement of `p`.

For a joint distribution `p` of two chance variables `x` and `y`:

* `H(x, y) ≤ H(x) + H(y)`, with equality exactly when `x` and `y` are independent;
* `H_x(y) = H(x, y) - H(x)`;
* `H_x(y) ≤ H(y)`, with equality exactly when `x` and `y` are independent.

For three chance variables `x`, `y`, `z`:

* `H_x(y, z) = H_x(z) + H_{x, z}(y)`, and `H_x(y) ≤ H_x(y, z)`;
* `H_{x, z}(y) ≥ H_x(y) - H_x(z) ≥ H_x(y) - H(z)`.

The bounds `H(p) ≤ log |α|` and `H(x, y) ≤ H(x) + H(y)` follow from Gibbs' inequality
(`InformationTheory.entropy_le_neg_sum_mul_log`), the property of doubly stochastic averagings from
Jensen's inequality and Birkhoff's theorem.

These properties are due to Shannon (1948); see Cover and Thomas, *Elements of Information Theory*,
Chapter 2.

## Main definitions

* `InformationTheory.entropyMap p f`: the entropy of `f(x)` when `x` has the law `p`.
-/

@[expose] public section

open Real Finset

namespace InformationTheory

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The entropy of the chance variable `f x` when `x` has the law `p`: the entropy of the law
`b ↦ ∑_{f a = b} p a` on the finite set of values of `f`. -/
noncomputable def entropyMap {γ : Type*} [DecidableEq γ] (p : α → ℝ) (f : α → γ) : ℝ :=
  ∑ c ∈ univ.image f, negMulLog (∑ a with f a = c, p a)

private theorem prob_le_one {p : α → ℝ} (hp : (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1) (a : α) :
    p a ≤ 1 :=
  hp.2 ▸ single_le_sum (fun b _ ↦ hp.1 b) (mem_univ a)

private theorem eq_zero_of_eq_one {p : α → ℝ} (hp : (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1) {a b : α}
    (ha : p a = 1) (hb : b ≠ a) : p b = 0 := by
  classical
  have h := add_sum_erase univ p (mem_univ a)
  have hle := single_le_sum (f := p) (s := univ.erase a) (fun c _ ↦ hp.1 c)
    (mem_erase.2 ⟨hb, mem_univ b⟩)
  linarith [hp.1 b, hp.2]

/-- The entropy of a probability vector is nonnegative. -/
theorem entropy_nonneg {p : α → ℝ} (hp : (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1) : 0 ≤ entropy p :=
  sum_nonneg fun a _ ↦ negMulLog_nonneg (hp.1 a) (prob_le_one hp a)

/-- The entropy is invariant under relabelling of the outcomes. -/
theorem entropy_comp_equiv (e : α ≃ β) (p : β → ℝ) : entropy (fun a ↦ p (e a)) = entropy p :=
  e.sum_comp fun b ↦ negMulLog (p b)

/-- Exchanging the two coordinates does not change the entropy of a joint distribution. -/
@[simp]
theorem entropy_swapDist (p : α × β → ℝ) : entropy (swapDist p) = entropy p :=
  entropy_comp_equiv (Equiv.prodComm β α) p

omit [Fintype β] in
@[simp]
theorem marginalFst_swapDist (p : α × β → ℝ) : marginalFst (swapDist p) = marginalSnd p :=
  rfl

omit [Fintype α] in
@[simp]
theorem marginalSnd_swapDist (p : α × β → ℝ) : marginalSnd (swapDist p) = marginalFst p :=
  rfl

/-- The marginal law of the first coordinate is a probability vector. -/
theorem marginalFst_isProb {p : α × β → ℝ} (hp : (∀ ab, 0 ≤ p ab) ∧ ∑ ab, p ab = 1) :
    (∀ a, 0 ≤ marginalFst p a) ∧ ∑ a, marginalFst p a = 1 :=
  ⟨fun a ↦ sum_nonneg fun b _ ↦ hp.1 (a, b), by
    rw [← hp.2, Fintype.sum_prod_type]; rfl⟩

/-- The marginal law of the second coordinate is a probability vector. -/
theorem marginalSnd_isProb {p : α × β → ℝ} (hp : (∀ ab, 0 ≤ p ab) ∧ ∑ ab, p ab = 1) :
    (∀ b, 0 ≤ marginalSnd p b) ∧ ∑ b, marginalSnd p b = 1 :=
  ⟨fun b ↦ sum_nonneg fun a _ ↦ hp.1 (a, b), by
    rw [← hp.2, Fintype.sum_prod_type_right]; rfl⟩

/-- **Gibbs' inequality.** For probability vectors `p` and `q` such that `q a = 0` only where
`p a = 0`, `H(p) ≤ -∑ pₐ log qₐ`, with equality exactly when `p = q`. -/
theorem entropy_le_neg_sum_mul_log {p q : α → ℝ} (hp : (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1)
    (hq : (∀ a, 0 ≤ q a) ∧ ∑ a, q a = 1) (hpq : ∀ a, q a = 0 → p a = 0) :
    entropy p ≤ -∑ a, p a * log (q a) ∧
      (entropy p = -∑ a, p a * log (q a) ↔ ∀ a, p a = q a) := by
  have key : ∀ a, 0 ≤ q a - p a - p a * log (q a) - negMulLog (p a) ∧
      (q a - p a - p a * log (q a) - negMulLog (p a) = 0 ↔ p a = q a) := by
    intro a
    rcases (hp.1 a).eq_or_lt with h | h
    · rw [← h]
      simpa [eq_comm] using hq.1 a
    · have hqa : 0 < q a := (hq.1 a).lt_of_ne fun h' ↦ h.ne' (hpq a h'.symm)
      have hr : 0 < q a / p a := div_pos hqa h
      have he : q a - p a - p a * log (q a) - negMulLog (p a) =
          p a * (q a / p a - 1 - log (q a / p a)) := by
        rw [log_div hqa.ne' h.ne', negMulLog]
        field_simp
        ring
      rw [he]
      refine ⟨mul_nonneg h.le (by linarith [log_le_sub_one_of_pos hr]), ?_⟩
      rw [mul_eq_zero, or_iff_right h.ne']
      constructor
      · intro h0
        by_contra hne
        have h1 : q a / p a ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq h.ne').1 h1).symm
        linarith [log_lt_sub_one_of_pos hr h1]
      · intro h0
        rw [← h0, div_self h.ne']
        simp
  have hsum : ∑ a, (q a - p a - p a * log (q a) - negMulLog (p a)) =
      -∑ a, p a * log (q a) - entropy p := by
    simp only [sum_sub_distrib, hp.2, hq.2, entropy]
    ring
  constructor
  · have := sum_nonneg fun a (_ : a ∈ univ) ↦ (key a).1
    linarith
  · have h0 := sum_eq_zero_iff_of_nonneg fun a (_ : a ∈ univ) ↦ (key a).1
    rw [hsum] at h0
    constructor
    · intro h a
      exact (key a).2.1 (h0.1 (by linarith) a (mem_univ a))
    · intro h
      linarith [h0.2 fun a _ ↦ (key a).2.2 (h a)]

/-- `H = 0` if and only if all the probabilities but one are zero, this one having the value
unity. -/
theorem entropy_eq_zero_iff {p : α → ℝ} (hp : (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1) :
    entropy p = 0 ↔ ∃ a, p a = 1 ∧ ∀ b, b ≠ a → p b = 0 := by
  constructor
  · intro h
    have h0 := (sum_eq_zero_iff_of_nonneg fun a _ ↦ negMulLog_nonneg (hp.1 a)
      (prob_le_one hp a)).1 h
    have h01 : ∀ a, p a = 0 ∨ p a = 1 := fun a ↦ by
      have := h0 a (mem_univ a)
      rw [negMulLog, neg_mul, neg_eq_zero, mul_eq_zero, log_eq_zero] at this
      have := hp.1 a
      grind
    obtain ⟨a, ha⟩ : ∃ a, p a ≠ 0 := by
      by_contra! hne
      simp [hne] at hp
    have ha1 := (h01 a).resolve_left ha
    exact ⟨a, ha1, fun b hb ↦ eq_zero_of_eq_one hp ha1 hb⟩
  · rintro ⟨a, ha, hb⟩
    refine sum_eq_zero fun b _ ↦ ?_
    by_cases h : b = a
    · simp [h, ha]
    · simp [hb b h]

/-- If no outcome is certain, the entropy is positive. -/
theorem entropy_pos {p : α → ℝ} (hp : (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1)
    (h : ¬ ∃ a, p a = 1 ∧ ∀ b, b ≠ a → p b = 0) : 0 < entropy p := by
  exact (entropy_nonneg hp).lt_of_ne fun h0 ↦ h ((entropy_eq_zero_iff hp).1 h0.symm)

/-- The entropy is at most `log |α|`, with equality exactly for the uniform law. -/
theorem entropy_le_log_card {p : α → ℝ} (hp : (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1) :
    entropy p ≤ log (Fintype.card α) ∧
      (entropy p = log (Fintype.card α) ↔ ∀ a, p a = 1 / Fintype.card α) := by
  have hne : Nonempty α := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hp
  have hc : (Fintype.card α : ℝ) ≠ 0 := by simp
  have h := entropy_le_neg_sum_mul_log hp (q := fun _ ↦ 1 / (Fintype.card α : ℝ))
    ⟨fun _ ↦ by positivity, by simp⟩ (fun a h ↦ absurd h (by simp))
  have he : -∑ a, p a * log (1 / (Fintype.card α : ℝ)) = log (Fintype.card α) := by
    rw [← sum_mul, hp.2, one_div, log_inv]
    ring
  rwa [he] at h

/-- The entropy of the uniform law on `α` is `log |α|`. -/
theorem entropy_uniform [Nonempty α] :
    entropy (fun _ : α ↦ 1 / (Fintype.card α : ℝ)) = log (Fintype.card α) := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by simp
  exact (entropy_le_log_card (p := fun _ : α ↦ 1 / (Fintype.card α : ℝ))
    ⟨fun _ ↦ by positivity, by simp⟩).2.2 fun _ ↦ rfl

omit [Fintype α] in
private theorem eq_zero_of_marginalFst {p : α × β → ℝ} (hp : ∀ ab, 0 ≤ p ab) {ab : α × β}
    (h : marginalFst p ab.1 = 0) : p ab = 0 :=
  (sum_eq_zero_iff_of_nonneg fun b _ ↦ hp (ab.1, b)).1 h ab.2 (mem_univ _)

omit [Fintype β] in
private theorem eq_zero_of_marginalSnd {p : α × β → ℝ} (hp : ∀ ab, 0 ≤ p ab) {ab : α × β}
    (h : marginalSnd p ab.2 = 0) : p ab = 0 :=
  (sum_eq_zero_iff_of_nonneg fun a _ ↦ hp (a, ab.2)).1 h ab.1 (mem_univ _)

private theorem sum_mul_log_marginalFst (p : α × β → ℝ) :
    -∑ ab : α × β, p ab * log (marginalFst p ab.1) = entropy (marginalFst p) := by
  rw [Fintype.sum_prod_type]
  simp only [← sum_mul, entropy, negMulLog, neg_mul, sum_neg_distrib]
  rfl

private theorem sum_mul_log_marginalSnd (p : α × β → ℝ) :
    -∑ ab : α × β, p ab * log (marginalSnd p ab.2) = entropy (marginalSnd p) := by
  rw [Fintype.sum_prod_type_right]
  simp only [← sum_mul, entropy, negMulLog, neg_mul, sum_neg_distrib]
  rfl

/-- **Subadditivity.** `H(x, y) ≤ H(x) + H(y)`, with equality exactly when `x` and `y` are
independent. -/
theorem entropy_le_entropy_marginalFst_add {p : α × β → ℝ}
    (hp : (∀ ab, 0 ≤ p ab) ∧ ∑ ab, p ab = 1) :
    entropy p ≤ entropy (marginalFst p) + entropy (marginalSnd p) ∧
      (entropy p = entropy (marginalFst p) + entropy (marginalSnd p) ↔
        ∀ a b, p (a, b) = marginalFst p a * marginalSnd p b) := by
  have h1 := marginalFst_isProb hp
  have h2 := marginalSnd_isProb hp
  have h := entropy_le_neg_sum_mul_log hp
    (q := fun ab ↦ marginalFst p ab.1 * marginalSnd p ab.2)
    ⟨fun ab ↦ mul_nonneg (h1.1 _) (h2.1 _), by
      rw [Fintype.sum_prod_type]
      simp [← mul_sum, h1.2, h2.2]⟩
    (fun ab h0 ↦ (mul_eq_zero.1 h0).elim (eq_zero_of_marginalFst hp.1)
      (eq_zero_of_marginalSnd hp.1))
  have he : -∑ ab : α × β, p ab * log (marginalFst p ab.1 * marginalSnd p ab.2) =
      entropy (marginalFst p) + entropy (marginalSnd p) := by
    rw [← sum_mul_log_marginalFst p, ← sum_mul_log_marginalSnd p, ← neg_add, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun ab _ ↦ ?_
    by_cases h0 : p ab = 0
    · simp [h0]
    · rw [log_mul (fun h ↦ h0 (eq_zero_of_marginalFst hp.1 h))
        (fun h ↦ h0 (eq_zero_of_marginalSnd hp.1 h)), mul_add]
  rw [he] at h
  exact ⟨h.1, h.2.trans ⟨fun h a b ↦ h (a, b), fun h ab ↦ h ab.1 ab.2⟩⟩

/-- Moving an amount `δ` of probability from `b` to `a`, where `p a < p b` and `0 < δ < p b - p a`,
so that the two probabilities become more nearly equal, strictly increases the entropy. -/
theorem entropy_lt_entropy_update [DecidableEq α] {p : α → ℝ}
    (hp : (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1) {a b : α} (hab : a ≠ b) (hlt : p a < p b) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ < p b - p a) :
    entropy p < entropy (Function.update (Function.update p a (p a + δ)) b (p b - δ)) := by
  have hd : 0 < p b - p a := by linarith
  have hsc := strictConcaveOn_negMulLog.2 (Set.mem_Ici.2 (hp.1 a)) (Set.mem_Ici.2 (hp.1 b)) hlt.ne
  have ht : 0 < δ / (p b - p a) := div_pos hδ hd
  have ht' : 0 < 1 - δ / (p b - p a) := by rw [sub_pos, div_lt_one hd]; exact hδ'
  have h1 := hsc ht' ht (by ring)
  have h2 := hsc ht ht' (by ring)
  have e1 : (1 - δ / (p b - p a)) * p a + δ / (p b - p a) * p b = p a + δ := by field_simp; ring
  have e2 : δ / (p b - p a) * p a + (1 - δ / (p b - p a)) * p b = p b - δ := by field_simp; ring
  simp only [smul_eq_mul, e1, e2] at h1 h2
  set q := Function.update (Function.update p a (p a + δ)) b (p b - δ) with hq
  have hqa : q a = p a + δ := by simp [hq, Function.update_of_ne hab]
  have hqb : q b = p b - δ := by simp [hq]
  have hsplit : ∀ r : α → ℝ, entropy r = negMulLog (r a) + (negMulLog (r b) +
      ∑ c ∈ (univ.erase a).erase b, negMulLog (r c)) := fun r ↦ by
    rw [entropy, ← add_sum_erase univ _ (mem_univ a),
      ← add_sum_erase (univ.erase a) _ (mem_erase.2 ⟨hab.symm, mem_univ b⟩)]
  have hrest : ∑ c ∈ (univ.erase a).erase b, negMulLog (q c) =
      ∑ c ∈ (univ.erase a).erase b, negMulLog (p c) := by
    refine sum_congr rfl fun c hc ↦ ?_
    simp only [mem_erase, mem_univ, and_true] at hc
    rw [hq, Function.update_of_ne hc.1, Function.update_of_ne hc.2]
  rw [hsplit p, hsplit q, hrest, hqa, hqb]
  linarith

/-- A doubly stochastic averaging `p'ᵢ = ∑ⱼ aᵢⱼ pⱼ` does not decrease the entropy, and leaves it
unchanged exactly when `p'` is a rearrangement of `p`. -/
theorem entropy_le_entropy_mulVec [DecidableEq α] {p : α → ℝ}
    (hp : (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1) {A : Matrix α α ℝ}
    (hA : A ∈ doublyStochastic ℝ α) :
    entropy p ≤ entropy (A.mulVec p) ∧
      (entropy (A.mulVec p) = entropy p ↔ ∃ σ : Equiv.Perm α, A.mulVec p = p ∘ σ) := by
  have hA' := mem_doublyStochastic_iff_sum.1 hA
  have hJ : ∀ i, ∑ j, A i j * negMulLog (p j) ≤ negMulLog (A.mulVec p i) := fun i ↦ by
    simpa [Matrix.mulVec, dotProduct] using concaveOn_negMulLog.le_map_sum (t := univ)
      (w := A i) (p := p) (fun j _ ↦ hA'.1 i j) (hA'.2.1 i) (fun j _ ↦ Set.mem_Ici.2 (hp.1 j))
  have hsum : ∑ i, ∑ j, A i j * negMulLog (p j) = entropy p := by
    rw [sum_comm]
    simp only [← sum_mul, hA'.2.2, one_mul, entropy]
  refine ⟨hsum ▸ sum_le_sum fun i _ ↦ hJ i, fun h ↦ ?_, ?_⟩
  · have heq := (sum_eq_sum_iff_of_le fun i (_ : i ∈ univ) ↦ hJ i).1 (hsum.trans h.symm)
    have hval : ∀ i j, A i j ≠ 0 → p j = A.mulVec p i := fun i j hij ↦ by
      have := (strictConcaveOn_negMulLog.map_sum_eq_iff' (t := univ) (w := A i) (p := p)
        (fun j _ ↦ hA'.1 i j) (hA'.2.1 i) (fun j _ ↦ Set.mem_Ici.2 (hp.1 j))).1
        (by simpa [Matrix.mulVec, dotProduct] using (heq i (mem_univ i)).symm) j (mem_univ j) hij
      simpa [Matrix.mulVec, dotProduct] using this
    obtain ⟨w, hw0, hw1, hwA⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hA
    obtain ⟨σ, hσ⟩ : ∃ σ, w σ ≠ 0 := by
      by_contra! hne
      simp [hne] at hw1
    refine ⟨σ, funext fun i ↦ (hval i (σ i) ?_).symm⟩
    rw [← hwA, Matrix.sum_apply]
    refine (sum_pos' (fun τ _ ↦ ?_) ⟨σ, mem_univ σ, ?_⟩).ne'
    · simp only [Matrix.smul_apply, smul_eq_mul, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
      exact mul_nonneg (hw0 τ) (by split_ifs <;> simp)
    · simpa [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply] using (hw0 σ).lt_of_ne' hσ
  · rintro ⟨σ, hσ⟩
    rw [hσ]
    exact entropy_comp_equiv σ p

/-- **Chain rule.** `H_x(y) = H(x, y) - H(x)`. -/
theorem condEntropy_eq_entropy_sub {p : α × β → ℝ} (hp : ∀ ab, 0 ≤ p ab) :
    condEntropy p = entropy p - entropy (marginalFst p) := by
  rw [← sum_mul_log_marginalFst p, condEntropy, entropy, sub_neg_eq_add, ← sum_neg_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun ab _ ↦ ?_
  by_cases h0 : p ab = 0
  · simp [h0]
  · rw [log_div h0 (fun h ↦ h0 (eq_zero_of_marginalFst hp h)), negMulLog]
    ring

/-- **Conditioning does not increase entropy.** `H_x(y) ≤ H(y)`, with equality exactly when `x`
and `y` are independent. -/
theorem condEntropy_le_entropy_marginalSnd {p : α × β → ℝ}
    (hp : (∀ ab, 0 ≤ p ab) ∧ ∑ ab, p ab = 1) :
    condEntropy p ≤ entropy (marginalSnd p) ∧
      (condEntropy p = entropy (marginalSnd p) ↔
        ∀ a b, p (a, b) = marginalFst p a * marginalSnd p b) := by
  have h := entropy_le_entropy_marginalFst_add hp
  rw [condEntropy_eq_entropy_sub hp.1]
  refine ⟨by linarith [h.1], Iff.trans ⟨fun h' ↦ ?_, fun h' ↦ ?_⟩ h.2⟩ <;> linarith

/-- The conditional entropy of a nonnegative joint distribution is nonnegative. -/
theorem condEntropy_nonneg {p : α × β → ℝ} (hp : ∀ ab, 0 ≤ p ab) : 0 ≤ condEntropy p := by
  rw [condEntropy, ← sum_neg_distrib]
  refine sum_nonneg fun ab _ ↦ ?_
  have hm : p ab ≤ marginalFst p ab.1 :=
    single_le_sum (f := fun b ↦ p (ab.1, b)) (fun b _ ↦ hp (ab.1, b)) (mem_univ ab.2)
  have := mul_nonpos_of_nonneg_of_nonpos (hp ab)
    (log_nonpos (div_nonneg (hp ab) ((hp ab).trans hm)) (div_le_one_of_le₀ hm ((hp ab).trans hm)))
  linarith

/-- The mutual information is `H(x) + H(y) - H(x, y)`. -/
theorem mutualInfo_eq_entropy_add {p : α × β → ℝ} (hp : ∀ ab, 0 ≤ p ab) :
    mutualInfo p = entropy (marginalFst p) + entropy (marginalSnd p) - entropy p := by
  rw [mutualInfo, condEntropy_eq_entropy_sub (p := swapDist p) fun ba ↦ hp ba.swap,
    entropy_swapDist, marginalFst_swapDist]
  ring

/-- The mutual information of a joint law is nonnegative. -/
theorem mutualInfo_nonneg {p : α × β → ℝ} (hp : (∀ ab, 0 ≤ p ab) ∧ ∑ ab, p ab = 1) :
    0 ≤ mutualInfo p := by
  rw [mutualInfo_eq_entropy_add hp.1]
  linarith [(entropy_le_entropy_marginalFst_add hp).1]

/-- The mutual information is at most the entropy of the first coordinate. -/
theorem mutualInfo_le_entropy_marginalFst {p : α × β → ℝ} (hp : ∀ ab, 0 ≤ p ab) :
    mutualInfo p ≤ entropy (marginalFst p) := by
  rw [mutualInfo]
  linarith [condEntropy_nonneg (p := swapDist p) fun ba ↦ hp ba.swap]

section ThreeVariables

variable {γ : Type*} [Fintype γ] {p : α × β × γ → ℝ}

/-- **Chain rule for three chance variables.** For the joint law `p` of `(x, y, z)`,
`H_x(y, z) = H_x(z) + H_{x, z}(y)`. -/
theorem condEntropy_eq_add (hp : ∀ w, 0 ≤ p w) :
    condEntropy p = condEntropy (fun w : α × γ ↦ ∑ b, p (w.1, b, w.2)) +
      condEntropy (fun w : (α × γ) × β ↦ p (w.1.1, w.2, w.1.2)) := by
  rw [condEntropy_eq_entropy_sub hp, condEntropy_eq_entropy_sub fun w ↦ hp _,
    condEntropy_eq_entropy_sub fun w ↦ sum_nonneg fun b _ ↦ hp _]
  have h1 : entropy (fun w : (α × γ) × β ↦ p (w.1.1, w.2, w.1.2)) = entropy p :=
    entropy_comp_equiv ((Equiv.prodAssoc α γ β).trans
      ((Equiv.refl α).prodCongr (Equiv.prodComm γ β))) p
  have h2 : marginalFst (fun w : α × γ ↦ ∑ b, p (w.1, b, w.2)) = marginalFst p := by
    funext a
    simp only [marginalFst]
    rw [Fintype.sum_prod_type_right]
  have h3 : marginalFst (fun w : (α × γ) × β ↦ p (w.1.1, w.2, w.1.2)) =
      fun w : α × γ ↦ ∑ b, p (w.1, b, w.2) := rfl
  rw [h1, h2, h3]
  ring

/-- Adding a variable does not decrease the conditional entropy: for the joint law `p` of
`(x, y, z)`, `H_x(y) ≤ H_x(y, z)`. -/
theorem condEntropy_sum_le (hp : ∀ w, 0 ≤ p w) :
    condEntropy (fun w : α × β ↦ ∑ c, p (w.1, w.2, c)) ≤ condEntropy p := by
  let e : α × γ × β ≃ α × β × γ := (Equiv.refl α).prodCongr (Equiv.prodComm γ β)
  have h := condEntropy_eq_add (p := fun w : α × γ × β ↦ p (e w)) fun w ↦ hp _
  have h' : condEntropy (fun w : α × γ × β ↦ p (e w)) = condEntropy p := by
    rw [condEntropy_eq_entropy_sub fun w ↦ hp _, condEntropy_eq_entropy_sub hp,
      entropy_comp_equiv e p]
    congr 2
    funext a
    exact (Equiv.prodComm γ β).sum_comp fun w ↦ p (a, w)
  have h0 := condEntropy_nonneg (p := fun w : (α × β) × γ ↦ p (w.1.1, w.1.2, w.2)) fun w ↦ hp _
  rw [h'] at h
  rw [h]
  exact le_add_of_nonneg_right h0

/-- Knowledge of a further variable `z` lowers the conditional entropy by at most its own
conditional entropy: for the joint law `p` of `(x, y, z)`, `H_x(y) - H_x(z) ≤ H_{x, z}(y)`. -/
theorem condEntropy_sub_condEntropy_le (hp : ∀ w, 0 ≤ p w) :
    condEntropy (fun w : α × β ↦ ∑ c, p (w.1, w.2, c)) -
        condEntropy (fun w : α × γ ↦ ∑ b, p (w.1, b, w.2)) ≤
      condEntropy (fun w : (α × γ) × β ↦ p (w.1.1, w.2, w.1.2)) := by
  have h1 := condEntropy_sum_le hp
  have h2 := condEntropy_eq_add hp
  linarith

/-- For the joint law `p` of `(x, y, z)`, `H_x(z) ≤ H(z)`. -/
theorem condEntropy_sum_le_entropy (hp : (∀ w, 0 ≤ p w) ∧ ∑ w, p w = 1) :
    condEntropy (fun w : α × γ ↦ ∑ b, p (w.1, b, w.2)) ≤
      entropy (fun c : γ ↦ ∑ a, ∑ b, p (a, b, c)) :=
  (condEntropy_le_entropy_marginalSnd ⟨fun w ↦ sum_nonneg fun b _ ↦ hp.1 _, by
    rw [← hp.2, Fintype.sum_prod_type, Fintype.sum_prod_type]
    exact sum_congr rfl fun a _ ↦ (Fintype.sum_prod_type_right fun w : β × γ ↦ p (a, w)).symm⟩).1

/-- Knowledge of a further variable `z` lowers the conditional entropy by at most `H(z)`: for the
joint law `p` of `(x, y, z)`, `H_x(y) - H(z) ≤ H_{x, z}(y)`. -/
theorem condEntropy_sub_entropy_le (hp : (∀ w, 0 ≤ p w) ∧ ∑ w, p w = 1) :
    condEntropy (fun w : α × β ↦ ∑ c, p (w.1, w.2, c)) -
        entropy (fun c : γ ↦ ∑ a, ∑ b, p (a, b, c)) ≤
      condEntropy (fun w : (α × γ) × β ↦ p (w.1.1, w.2, w.1.2)) := by
  have h1 := condEntropy_sub_condEntropy_le hp.1
  have h2 := condEntropy_sum_le_entropy hp
  linarith

end ThreeVariables

end InformationTheory
