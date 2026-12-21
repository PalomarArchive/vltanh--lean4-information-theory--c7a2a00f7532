module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.Linarith

/-! # The number of most probable outcomes that accumulate a given probability

Arrange the outcomes of a finite law `p` in order of decreasing probability, by an enumeration
`e : Fin |α| ≃ α` with `p ∘ e` antitone. `numToAccumulate p e q` is the number of outcomes that must
be taken, starting with the most probable, to accumulate a total probability `q`. It does not
depend on how outcomes of equal probability are ordered: it is the least size of a set of outcomes
of total probability at least `q` (`numToAccumulate_eq_sInf_card`).

## Main definitions

* `InformationTheory.numToAccumulate p e q`
-/

@[expose] public section

open Finset

namespace InformationTheory

variable {α : Type*} [Fintype α]

/-- With the outcomes arranged by `e` (in order of decreasing probability when `p ∘ e` is
antitone), the number of them that must be taken, starting with the first, to accumulate a total
probability at least `q`: the least `k` with `q ≤ ∑_{m < k} p (e m)` (zero if there is none). -/
noncomputable def numToAccumulate (p : α → ℝ) (e : Fin (Fintype.card α) ≃ α) (q : ℝ) : ℕ :=
  sInf {k : ℕ | q ≤ ∑ m : Fin (Fintype.card α) with m.val < k, p (e m)}

/-- The outcomes can be arranged in order of decreasing probability. -/
theorem exists_antitone_equiv (p : α → ℝ) : ∃ e : Fin (Fintype.card α) ≃ α, Antitone (p ∘ e) := by
  let e₀ := (Fintype.equivFin α).symm
  let g : Fin (Fintype.card α) → ℝᵒᵈ := fun m ↦ OrderDual.toDual (p (e₀ m))
  exact ⟨(Tuple.sort g).trans e₀, fun a b hab ↦ Tuple.monotone_sort g hab⟩

/-- A set of `k` indices has at most the sum of the first `k` values of an antitone function. -/
private theorem sum_le_sum_lt_card {n : ℕ} {f : Fin n → ℝ} (hf : Antitone f)
    (s : Finset (Fin n)) : ∑ m ∈ s, f m ≤ ∑ m with m.val < s.card, f m := by
  set T : Finset (Fin n) := {m | m.val < s.card}
  have hs : s.card ≤ n := by simpa using card_le_univ s
  have hT : T.card = s.card := by
    have : T = univ.map (Fin.castLEEmb hs) := by
      ext m
      simp only [T, mem_filter, mem_univ, true_and, mem_map]
      exact ⟨fun h ↦ ⟨⟨m, h⟩, Fin.ext rfl⟩, by rintro ⟨j, rfl⟩; exact j.2⟩
    rw [this, card_map, card_univ, Fintype.card_fin]
  rcases hs.lt_or_eq with hlt | heq
  · have h1 : ∑ m ∈ s \ T, f m ≤ #(s \ T) • f ⟨s.card, hlt⟩ :=
      sum_le_card_nsmul _ _ _ fun m hm ↦ hf (by
        simp only [T, mem_sdiff, mem_filter, mem_univ, true_and, not_lt] at hm
        exact hm.2)
    have h2 : #(T \ s) • f ⟨s.card, hlt⟩ ≤ ∑ m ∈ T \ s, f m :=
      card_nsmul_le_sum _ _ _ fun m hm ↦ hf (by
        simp only [T, mem_sdiff, mem_filter, mem_univ, true_and] at hm
        exact hm.1.le)
    rw [card_sdiff_comm hT] at h2
    rw [← sum_inter_add_sum_sdiff s T, ← sum_inter_add_sum_sdiff T s, inter_comm T s]
    linarith
  · have hsu : s = univ := (card_eq_iff_eq_univ s).1 (by simpa using heq)
    have hTu : T = univ := (card_eq_iff_eq_univ T).1 (by rw [hT]; simpa using heq)
    rw [hsu, hTu]

/-- The number of most probable outcomes needed to accumulate the probability `q` is the least size
of a set of outcomes of total probability at least `q`. -/
theorem numToAccumulate_eq_sInf_card (p : α → ℝ) {e : Fin (Fintype.card α) ≃ α}
    (he : Antitone (p ∘ e)) (q : ℝ) :
    numToAccumulate p e q = sInf {k : ℕ | ∃ s : Finset α, s.card = k ∧ q ≤ ∑ a ∈ s, p a} := by
  have h1 : ∀ k, (∃ s : Finset α, s.card = k ∧ q ≤ ∑ a ∈ s, p a) →
      q ≤ ∑ m : Fin (Fintype.card α) with m.val < k, p (e m) := by
    rintro _ ⟨s, rfl, hs⟩
    refine hs.trans ?_
    have h := sum_le_sum_lt_card he (s.map e.symm.toEmbedding)
    simpa using h
  have h2 : ∀ k, q ≤ ∑ m : Fin (Fintype.card α) with m.val < k, p (e m) →
      ∃ j ≤ k, ∃ s : Finset α, s.card = j ∧ q ≤ ∑ a ∈ s, p a := by
    intro k hk
    refine ⟨_, ?_, ({m : Fin (Fintype.card α) | m.val < k} : Finset _).map e.toEmbedding, rfl, ?_⟩
    · rw [card_map]
      calc #{m : Fin (Fintype.card α) | m.val < k} = #(({m : Fin (Fintype.card α) | m.val < k} :
            Finset _).map Fin.valEmbedding) := (card_map _).symm
        _ ≤ #(range k) := card_le_card fun x hx ↦ by
            simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply] at hx
            obtain ⟨m, hm, rfl⟩ := hx
            exact mem_range.2 hm
        _ = k := card_range k
    · simpa using hk
  rw [numToAccumulate]
  rcases Set.eq_empty_or_nonempty
    {k : ℕ | q ≤ ∑ m : Fin (Fintype.card α) with m.val < k, p (e m)} with h | h
  · have h' : {k : ℕ | ∃ s : Finset α, s.card = k ∧ q ≤ ∑ a ∈ s, p a} = ∅ :=
      Set.eq_empty_of_forall_notMem fun k hk ↦ (h ▸ h1 k hk : k ∈ (∅ : Set ℕ))
    rw [h, h']
  · obtain ⟨j, hj, hs⟩ := h2 _ (Nat.sInf_mem h)
    have hmin := Nat.sInf_mem (s := {k : ℕ | ∃ s : Finset α, s.card = k ∧ q ≤ ∑ a ∈ s, p a})
      ⟨j, hs⟩
    exact le_antisymm (Nat.sInf_le (h1 _ hmin)) ((Nat.sInf_le hs).trans hj)

end InformationTheory
