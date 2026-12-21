module

public import InformationTheory.Channels.HiddenMarkov

/-! # A mixing source of zero entropy repeats one letter

A finite-state source whose chain of states is irreducible with cycles of greatest common divisor 1
has a power `t` of its transition matrix with positive entries. If two letters had a positive
probability, each of them would have, from every state, a probability at least `c > 0` to be the
letter that follows the next `t` ones. Every sequence of `t + 1` letters would have a probability at
most `g < 1` from every state, every sequence of `N (t + 1)` letters a probability at most `g ^ N`,
and the entropy per letter would be at least `log (1 / g) / (t + 1) > 0`. So a source of zero
entropy produces one letter, the same from every state.

The assumption on the cycles is needed: the source that alternates between two letters has zero
entropy, and which letter comes at a given time depends on the start.

## Main results

* `FiniteStateSource.exists_letter_of_entropy_eq_zero`
-/

@[expose] public section

open Filter Topology Finset

namespace InformationTheory

/-- Probabilities all at most `m > 0` have an entropy at least `log m⁻¹`. -/
private theorem log_inv_le_entropy {α : Type*} [Fintype α] {p : α → ℝ}
    (hp : (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1) {m : ℝ} (hm : ∀ a, p a ≤ m) :
    Real.log m⁻¹ ≤ entropy p := by
  calc Real.log m⁻¹ = ∑ a, p a * Real.log m⁻¹ := by rw [← sum_mul, hp.2, one_mul]
    _ ≤ entropy p := sum_le_sum fun a _ ↦ by
        rcases (hp.1 a).eq_or_lt with h | h
        · rw [← h]; simp
        · rw [Real.negMulLog, Real.log_inv]
          have := Real.log_le_log h (hm a)
          nlinarith

namespace HMMKernel

variable {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V] (K : HMMKernel V L)

/-- If every sequence of `t` letters has a probability at most `g` from every state, every sequence
of `N t` letters has a probability at most `g ^ N`. -/
private theorem emitFrom_le_pow {t : ℕ} {g : ℝ} (hg : 0 ≤ g)
    (h : ∀ v (w : List L), w.length = t → K.emitFrom v w ≤ g) (N : ℕ) :
    ∀ v (w : List L), w.length = N * t → K.emitFrom v w ≤ g ^ N := by
  induction N with
  | zero =>
    intro v w hw
    rw [Nat.zero_mul, List.length_eq_zero_iff] at hw
    simp [hw, emitFrom]
  | succ N ih =>
    intro v w hw
    rw [← List.take_append_drop t w, K.emitFrom_append, pow_succ']
    have h1 : (w.take t).length = t := by
      rw [List.length_take, hw]
      exact min_eq_left (Nat.le_mul_of_pos_left t (Nat.succ_pos N))
    have h2 : (w.drop t).length = N * t := by rw [List.length_drop, hw, Nat.succ_mul]; omega
    calc _ ≤ ∑ v', K.emitTo v (w.take t) v' * g ^ N := sum_le_sum fun v' _ ↦
          mul_le_mul_of_nonneg_left (ih v' _ h2) (K.emitTo_nonneg _ _ _)
      _ = K.emitFrom v (w.take t) * g ^ N := by rw [← sum_mul, ← K.emitFrom_eq_sum_emitTo]
      _ ≤ g * g ^ N := mul_le_mul_of_nonneg_right (h v _ h1) (pow_nonneg hg N)

/-- When two different letters have a positive probability and every state leads to every state in
`t` steps, every sequence of `t + 1` letters has a probability at most some `g < 1`, from every
state. -/
private theorem exists_emitFrom_le {t : ℕ} (ht : ∀ v v', 0 < (K.stateMatrix ^ t) v v')
    {v₁ v₁' v₂ v₂' : V} {a a' : L} (haa' : a ≠ a') (h1 : 0 < K.prob v₁ a v₁')
    (h2 : 0 < K.prob v₂ a' v₂') :
    ∃ g : ℝ, 0 < g ∧ g < 1 ∧ ∀ v (w : List L), w.length = t + 1 → K.emitFrom v w ≤ g := by
  classical
  -- the probability that the letter after the next `t` is `l`
  set e : V → L → ℝ := fun v l ↦ ∑ u, (K.stateMatrix ^ t) v u * ∑ v', K.prob u l v' with he
  have hpow : ∀ v u, 0 ≤ (K.stateMatrix ^ t) v u := fun v u ↦ (ht v u).le
  have he0 : ∀ v l, 0 ≤ e v l := fun v l ↦ sum_nonneg fun u _ ↦ mul_nonneg (hpow v u)
    (sum_nonneg fun v' _ ↦ K.prob_nonneg _ _ _)
  have he1 : ∀ v, ∑ l, e v l = 1 := fun v ↦ by
    simp only [he]
    rw [Finset.sum_comm]
    simp only [← mul_sum, K.sum_prob, mul_one]
    simp only [← K.sum_emitTo, ← K.sum_emitFrom v t, K.emitFrom_eq_sum_emitTo]
    exact Finset.sum_comm
  have hepos : ∀ v {u l u'}, 0 < K.prob u l u' → 0 < e v l := fun v u l u' h ↦
    lt_of_lt_of_le (mul_pos (ht v u) (lt_of_lt_of_le h (single_le_sum
      (f := fun v' ↦ K.prob u l v') (fun v' _ ↦ K.prob_nonneg _ _ _) (mem_univ u'))))
      (single_le_sum (f := fun u ↦ (K.stateMatrix ^ t) v u * ∑ v', K.prob u l v')
        (fun u _ ↦ mul_nonneg (hpow v u) (sum_nonneg fun v' _ ↦ K.prob_nonneg _ _ _)) (mem_univ u))
  have hpair : ∀ v, e v a + e v a' ≤ 1 := fun v ↦ by
    rw [← he1 v, ← sum_pair haa']
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun l _ _ ↦ he0 v l
  -- a lower bound for the two letters from all the states
  obtain ⟨v₀, -, hv₀⟩ := exists_min_image univ (fun v ↦ min (e v a) (e v a')) ⟨v₁, mem_univ v₁⟩
  set c := min (e v₀ a) (e v₀ a') with hc
  have hc0 : 0 < c := lt_min (hepos v₀ h1) (hepos v₀ h2)
  have hc1 : c ≤ 1 / 2 := by
    have := hpair v₀
    have h3 := min_le_left (e v₀ a) (e v₀ a')
    have h4 := min_le_right (e v₀ a) (e v₀ a')
    linarith
  refine ⟨1 - c, by linarith, by linarith, fun v w hw ↦ ?_⟩
  -- the last letter of `w` is not `a` or not `a'`
  obtain ⟨w', l, rfl⟩ : ∃ w' l, w = w' ++ [l] := by
    have hne : w ≠ [] := by rintro rfl; simp at hw
    exact ⟨w.dropLast, w.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  have hw' : w'.length = t := by simpa using hw
  have hle : K.emitFrom v (w' ++ [l]) ≤ e v l := by
    rw [K.emitFrom_append]
    refine sum_le_sum fun u _ ↦ ?_
    have h3 : K.emitFrom u [l] = ∑ v', K.prob u l v' := by simp [emitFrom]
    rw [h3]
    refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun v' _ ↦ K.prob_nonneg _ _ _)
    obtain ⟨x, rfl⟩ : ∃ x : Fin t → L, w' = List.ofFn x := by
      subst hw'
      exact ⟨w'.get, (List.ofFn_get w').symm⟩
    rw [← K.sum_emitTo]
    exact single_le_sum (f := fun x : Fin t → L ↦ K.emitTo v (List.ofFn x) u)
      (fun x _ ↦ K.emitTo_nonneg _ _ _) (mem_univ x)
  have hother : ∀ l', l ≠ l' → c ≤ e v l' → e v l ≤ 1 - c := fun l' hl' hcl ↦ by
    have : e v l + e v l' ≤ 1 := by
      rw [← he1 v, ← sum_pair hl']
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun l _ _ ↦ he0 v l
    linarith
  refine hle.trans ?_
  have hmin := hv₀ v (mem_univ v)
  by_cases hla : l = a
  · exact hother a' (hla ▸ haa') (hmin.trans (min_le_right _ _))
  · exact hother a hla (hmin.trans (min_le_left _ _))

end HMMKernel

namespace FiniteStateSource

variable {S E L : Type*} [Fintype S] [Fintype E] [Fintype L] [DecidableEq S] [DecidableEq L]

/-- **A source of zero entropy, with an irreducible chain of states whose cycles have greatest common
divisor 1, produces one letter**, from every state. -/
theorem exists_letter_of_entropy_eq_zero (F : FiniteStateSource S E L)
    (hF : F.stateMatrix.IsIrreducible ∧ F.stateMatrix.IsCircuitGcd 1) {μ : S → ℝ}
    (hμ : MarkovChain.IsStationary F.stateMatrix μ)
    (hH : Tendsto (F.blockEntropy μ) atTop (𝓝 0)) :
    ∃ a : L, ∀ s l s', 0 < F.hmmKernel.prob s l s' → l = a := by
  set K := F.hmmKernel with hK
  have hlaw := fun N ↦ K.law_isProb ⟨hμ.1, hμ.2.1⟩ N
  obtain ⟨s₁, -, -⟩ := exists_ne_zero_of_sum_ne_zero (hμ.2.1.trans_ne one_ne_zero)
  obtain ⟨a, -, ha⟩ := exists_ne_zero_of_sum_ne_zero ((K.sum_prob s₁).trans_ne one_ne_zero)
  obtain ⟨s₁', -, ha'⟩ := exists_ne_zero_of_sum_ne_zero ha
  have h1 : 0 < K.prob s₁ a s₁' := (K.prob_nonneg _ _ _).lt_of_ne' ha'
  refine ⟨a, fun s l s' hl ↦ ?_⟩
  by_contra hne
  haveI : Nonempty S := ⟨s₁⟩
  obtain ⟨-, t, -, ht⟩ := (Matrix.isPrimitive_iff_isIrreducible_and_isCircuitGcd_one fun i j ↦ by
    rw [← F.hmmKernel_stateMatrix]; exact K.stateMatrix_nonneg i j).2 hF
  rw [← F.hmmKernel_stateMatrix, ← hK] at ht
  obtain ⟨g, hg0, hg1, hg⟩ := K.exists_emitFrom_le ht hne hl h1
  -- the entropy per letter stays above `log g⁻¹ / (t + 1)`
  have hpos : 0 < Real.log g⁻¹ / (t + 1 : ℕ) :=
    div_pos (Real.log_pos ((one_lt_inv₀ hg0).2 hg1)) (by positivity)
  have hlim := hH.comp (tendsto_atTop_mono (fun N : ℕ ↦ Nat.le_mul_of_pos_right N (Nat.succ_pos t))
    tendsto_id : Tendsto (fun N : ℕ ↦ N * (t + 1)) atTop atTop)
  refine absurd (ge_of_tendsto hlim ?_) (not_le.2 hpos)
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h3 : Real.log (g ^ N)⁻¹ ≤ entropy (K.law μ (N * (t + 1))) :=
    log_inv_le_entropy (hlaw _) fun w ↦ by
      calc K.law μ (N * (t + 1)) w ≤ ∑ v, μ v * g ^ N := sum_le_sum fun v _ ↦
            mul_le_mul_of_nonneg_left (K.emitFrom_le_pow hg0.le hg N v _ (List.length_ofFn))
              (hμ.1 v)
        _ = g ^ N := by rw [← sum_mul, hμ.2.1, one_mul]
  have h4 : F.blockEntropy μ (N * (t + 1)) =
      entropy (K.law μ (N * (t + 1))) / ((N * (t + 1) : ℕ) : ℝ) := by
    rw [F.blockEntropy_eq]
    congr 2
    exact funext fun w ↦ F.letterLaw_eq_law μ w
  rw [Function.comp_apply, h4, Nat.cast_mul, ← div_div, div_le_div_iff_of_pos_right (by positivity),
    le_div_iff₀ hN']
  rw [Real.log_inv, Real.log_pow] at h3
  rw [Real.log_inv]
  linarith

end FiniteStateSource

end InformationTheory
