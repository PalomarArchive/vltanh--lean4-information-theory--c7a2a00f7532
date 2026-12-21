module

public import InformationTheory.Entropy.Properties
public import InformationTheory.Sources.StationaryLaw

/-! # The entropy of a function of a chance variable

`InformationTheory.entropyMap p f` is the entropy of `f x` when `x` has the law `p`, for a function
`f` from a finite type to any type. It depends on the law of `f x` only; it does not increase when a
function is applied to `f x`, and is unchanged when that function is injective; and the entropy of a
pair `(f x, g x)` is at most the sum of the entropies of `f x` and `g x`.

## Main results

* `InformationTheory.entropyMap.congr`: equal laws have equal entropies.
* `InformationTheory.entropyMap.of_injective`, `InformationTheory.entropyMap.of_injOn`
* `InformationTheory.entropyMap.comp_le`, `InformationTheory.entropyMap.le_entropy`
* `InformationTheory.entropyMap.prodMk_le`
* `InformationTheory.entropyMap.le_log_card`
* `InformationTheory.entropy_le_entropyMap_add_log`: a function that gives the same value to at most
  `K` values of `x` loses at most `log K` of the entropy.
-/

@[expose] public section

open Real Finset

namespace InformationTheory

variable {α β γ δ : Type*} [Fintype α] [Fintype β] [DecidableEq γ] [DecidableEq δ]

/-- The sum that defines `entropyMap p f` may be taken over any finite set that contains the values
of `f`. -/
theorem entropyMap.eq_sum {p : α → ℝ} {f : α → γ} {T : Finset γ} (hT : ∀ a, f a ∈ T) :
    entropyMap p f = ∑ c ∈ T, negMulLog (∑ a with f a = c, p a) := by
  refine sum_subset (image_subset_iff.2 fun a _ ↦ hT a) fun c _ hc ↦ ?_
  rw [filter_eq_empty_iff.2 fun a _ h ↦ hc (mem_image.2 ⟨a, mem_univ a, h⟩), sum_empty,
    negMulLog_zero]

/-- The entropy of a function of a chance variable depends on its law only. -/
theorem entropyMap.congr {p : α → ℝ} {f : α → γ} {q : β → ℝ} {g : β → γ}
    (h : ∀ c, ∑ a with f a = c, p a = ∑ b with g b = c, q b) : entropyMap p f = entropyMap q g := by
  rw [entropyMap.eq_sum (T := univ.image f ∪ univ.image g) fun a ↦ by simp,
    entropyMap.eq_sum (T := univ.image f ∪ univ.image g) fun a ↦ by simp]
  exact sum_congr rfl fun c _ ↦ by rw [h]

theorem entropyMap.of_id [DecidableEq α] (p : α → ℝ) : entropyMap p id = entropy p := by
  rw [entropyMap_eq_entropy]
  simp [Finset.filter_eq']

/-- The entropy of an injective function of `x` is the entropy of `x`. -/
theorem entropyMap.of_injective (p : α → ℝ) {f : α → γ} (hf : Function.Injective f) :
    entropyMap p f = entropy p := by
  classical
  rw [← entropyMap.of_id p]
  exact entropyMap_comp_injective p id hf

private theorem negMulLog_sum_le {ι : Type*} (s : Finset ι) {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) :
    negMulLog (∑ i ∈ s, r i) ≤ ∑ i ∈ s, negMulLog (r i) := by
  rw [negMulLog, neg_mul, sum_mul, ← sum_neg_distrib]
  refine sum_le_sum fun i hi ↦ ?_
  rcases (hr i).eq_or_lt with h | h
  · simp [← h]
  · rw [negMulLog, neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left
      (log_le_log h (single_le_sum (fun j _ ↦ hr j) hi)) h.le)

/-- Applying a function does not increase the entropy. -/
theorem entropyMap.comp_le {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (f : α → γ) (h : γ → δ) :
    entropyMap p (fun a ↦ h (f a)) ≤ entropyMap p f := by
  have h1 : ∀ d, ∑ a with h (f a) = d, p a =
      ∑ c ∈ univ.image f with h c = d, ∑ a with f a = c, p a := fun d ↦ by
    rw [← sum_fiberwise_of_maps_to (t := {c ∈ univ.image f | h c = d}) (g := f)]
    · refine sum_congr rfl fun c hc ↦ sum_congr ?_ fun _ _ ↦ rfl
      ext a
      simp only [mem_filter, mem_univ, true_and] at hc ⊢
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [h]; exact hc.2, h⟩⟩
    · intro a ha
      simpa using ha
  rw [entropyMap]
  calc _ ≤ ∑ d ∈ univ.image fun a ↦ h (f a), ∑ c ∈ univ.image f with h c = d,
        negMulLog (∑ a with f a = c, p a) :=
        sum_le_sum fun d _ ↦ by
          rw [h1]
          exact negMulLog_sum_le _ fun c ↦ sum_nonneg fun a _ ↦ hp a
    _ = _ := sum_fiberwise_of_maps_to (fun c hc ↦ by
        obtain ⟨a, -, rfl⟩ := mem_image.1 hc
        exact mem_image.2 ⟨a, mem_univ a, rfl⟩) _

/-- The entropy of a function of `x` is at most the entropy of `x`. -/
theorem entropyMap.le_entropy {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (f : α → γ) :
    entropyMap p f ≤ entropy p := by
  classical
  rw [← entropyMap.of_id p]
  exact entropyMap.comp_le hp id f

/-- The entropy of a function of `x` that is injective on the values of positive probability is the
entropy of `x`. -/
theorem entropyMap.of_injOn {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) {f : α → γ}
    (hf : Set.InjOn f {a | p a ≠ 0}) : entropyMap p f = entropy p := by
  classical
  refine le_antisymm (entropyMap.le_entropy hp f) ?_
  rcases isEmpty_or_nonempty α with h | h
  · simp [entropy, entropyMap]
  let g : γ → α := Function.invFunOn f {a | p a ≠ 0}
  have h1 : entropyMap p (fun a ↦ g (f a)) = entropy p := by
    rw [← entropyMap.of_id p]
    refine entropyMap.congr fun c ↦ ?_
    rw [sum_filter, sum_filter]
    refine sum_congr rfl fun a _ ↦ ?_
    by_cases ha : p a = 0
    · simp [ha]
    · rw [show g (f a) = a from hf.leftInvOn_invFunOn ha, id]
  rw [← h1]
  exact entropyMap.comp_le hp f g

private theorem law_isProb [Fintype γ] {p : α → ℝ} (hp : (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1)
    (f : α → γ) :
    (∀ c, 0 ≤ ∑ a with f a = c, p a) ∧ ∑ c, ∑ a with f a = c, p a = 1 :=
  ⟨fun _ ↦ sum_nonneg fun a _ ↦ hp.1 a, by rw [sum_fiberwise, hp.2]⟩

/-- The entropy of a function with values in a finite type is at most the logarithm of its size. -/
theorem entropyMap.le_log_card [Fintype γ] {p : α → ℝ} (hp : (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1)
    (f : α → γ) : entropyMap p f ≤ log (Fintype.card γ) := by
  rw [entropyMap_eq_entropy]
  exact (entropy_le_log_card (law_isProb hp f)).1

private theorem entropyMap_codRestrict (p : α → ℝ) (f : α → γ) :
    entropyMap p (fun a ↦ (⟨f a, mem_image_of_mem f (mem_univ a)⟩ : univ.image f)) =
      entropyMap p f :=
  (entropyMap_comp_injective p _ (g := (Subtype.val : univ.image f → γ))
    Subtype.val_injective).symm

/-- **Subadditivity.** The entropy of the pair `(f x, g x)` is at most the sum of the entropies of
`f x` and of `g x`. -/
theorem entropyMap.prodMk_le {p : α → ℝ} (hp : (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1) (f : α → γ)
    (g : α → δ) : entropyMap p (fun a ↦ (f a, g a)) ≤ entropyMap p f + entropyMap p g := by
  let f' : α → univ.image f := fun a ↦ ⟨f a, mem_image_of_mem f (mem_univ a)⟩
  let g' : α → univ.image g := fun a ↦ ⟨g a, mem_image_of_mem g (mem_univ a)⟩
  have hf : entropyMap p f = entropyMap p f' := (entropyMap_codRestrict p f).symm
  have hg : entropyMap p g = entropyMap p g' := (entropyMap_codRestrict p g).symm
  let v : univ.image f × univ.image g → γ × δ := fun c ↦ (c.1, c.2)
  have hv : Function.Injective v := fun c c' h ↦
    Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  have hfg : entropyMap p (fun a ↦ (f a, g a)) = entropyMap p fun a ↦ (f' a, g' a) :=
    entropyMap_comp_injective p (fun a ↦ (f' a, g' a)) hv
  have h := (entropy_le_entropy_marginalFst_add (law_isProb hp fun a ↦ (f' a, g' a))).1
  have h1 : marginalFst (fun c ↦ ∑ a with (f' a, g' a) = c, p a) =
      fun c ↦ ∑ a with f' a = c, p a := by
    funext c
    simp only [marginalFst, sum_filter, Prod.mk.injEq, ite_and]
    rw [sum_comm]
    refine sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> simp
  have h2 : marginalSnd (fun c ↦ ∑ a with (f' a, g' a) = c, p a) =
      fun c ↦ ∑ a with g' a = c, p a := by
    funext c
    simp only [marginalSnd, sum_filter, Prod.mk.injEq, and_comm (b := g' _ = c), ite_and]
    rw [sum_comm]
    refine sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> simp
  rw [h1, h2] at h
  rwa [hf, hg, hfg, entropyMap_eq_entropy, entropyMap_eq_entropy, entropyMap_eq_entropy]

/-- **A function that identifies few values loses little entropy.** If at most `K` values of `x` of
positive probability have the same image under `f`, the entropy of `x` is at most the entropy of
`f x` plus `log K`: the value of `x` is determined by `f x` and by one of `K` labels. -/
theorem entropy_le_entropyMap_add_log {p : α → ℝ} (hp : (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1) (f : α → γ)
    {K : ℕ} (hK : ∀ c, {a | 0 < p a ∧ f a = c}.ncard ≤ K) :
    entropy p ≤ entropyMap p f + log K := by
  classical
  have h1 : ∀ c, Nonempty ({a // 0 < p a ∧ f a = c} ↪ Fin K) := fun c ↦
    Function.Embedding.nonempty_of_card_le <| by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
      exact hK c
  let e := fun c ↦ (h1 c).some
  obtain ⟨a₀, ha₀⟩ : ∃ a, 0 < p a := by
    by_contra! h
    linarith [sum_nonpos fun a (_ : a ∈ univ) ↦ h a, hp.2]
  -- the label of a value among those that have the same image
  let g : α → Fin K := fun a ↦ if h : 0 < p a then e (f a) ⟨a, h, rfl⟩ else e (f a₀) ⟨a₀, ha₀, rfl⟩
  have hg : ∀ a (ha : 0 < p a) c (hc : f a = c), g a = e c ⟨a, ha, hc⟩ := by
    rintro a ha _ rfl
    simp only [g, dite_eq_left ha]
  have hinj : Set.InjOn (fun a ↦ (f a, g a)) {a | p a ≠ 0} := by
    intro a ha b hb hab
    obtain ⟨h2, h3⟩ := Prod.mk.inj hab
    rw [hg a ((hp.1 a).lt_of_ne' ha) (f b) h2, hg b ((hp.1 b).lt_of_ne' hb) (f b) rfl] at h3
    exact congrArg Subtype.val ((e (f b)).injective h3)
  rw [← entropyMap.of_injOn hp.1 hinj]
  refine (entropyMap.prodMk_le hp f g).trans (add_le_add_right ?_ _)
  simpa using entropyMap.le_log_card hp g

end InformationTheory
