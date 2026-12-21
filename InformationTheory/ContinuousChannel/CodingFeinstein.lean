module

public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! # Feinstein's lemma

For a channel `κ` and an input law `μ` with output law `κ ∘ₘ μ`, let `B` be a set of pairs
`(x, y)` such that each section `B_x` has probability at most `g` under the output law. As long
as `μ Aᶜ + (μ ⊗ₘ κ) Bᶜ + M g < ε`, there are `M` codewords in `A` with disjoint decoding sets
and error probabilities at most `ε`: the codewords are chosen one after the other, the decoding set
of a codeword being its section of `B` less the decoding sets already chosen, and the choice cannot
stop before `M` codewords (Feinstein 1954). With `B` the pairs of information density above `γ ≥ 0`
one may take `g = exp (-γ)` (`InformationTheory.ae_comp_section_llr_le`).

The codewords of the random association of messages and signals
(`InformationTheory.exists_codewords_of_random_association`) are drawn all together instead, and
satisfy the same bound up to constants.

## Main statements

* `InformationTheory.exists_codewords_of_testSet`: Feinstein's lemma.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal

namespace InformationTheory

section Feinstein

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Feinstein's lemma** (Feinstein 1954), for a set `B` of pairs whose sections have probability
at most `g` under the output law. -/
theorem exists_codewords_of_testSet (κ : Kernel X Y) [IsMarkovKernel κ] (μ : Measure X)
    [IsProbabilityMeasure μ] {A : Set X} (hA : MeasurableSet A) {B : Set (X × Y)}
    (hB : MeasurableSet B) {g ε : ℝ≥0∞} (hε : ε ≤ 1)
    (hg : ∀ x ∈ A, (κ ∘ₘ μ) (Prod.mk x ⁻¹' B) ≤ g) (M : ℕ)
    (h : μ Aᶜ + (μ ⊗ₘ κ) Bᶜ + M * g < ε) :
    ∃ (c : Fin M → X) (D : Fin M → Set Y), (∀ m, MeasurableSet (D m)) ∧
      Pairwise (Function.onFun Disjoint D) ∧ (∀ m, c m ∈ A) ∧ ∀ m, κ (c m) (D m)ᶜ ≤ ε := by
  have hsec : ∀ x, MeasurableSet (Prod.mk x ⁻¹' B) := fun x ↦ measurable_prodMk_left hB
  have hne : Nonempty X := by
    by_contra hX
    rw [not_nonempty_iff] at hX
    have h1 : μ Set.univ = 1 := measure_univ
    rw [Set.eq_empty_of_isEmpty Set.univ, measure_empty] at h1
    exact zero_ne_one h1
  suffices H : ∀ k ≤ M, ∃ (c : ℕ → X) (D : ℕ → Set Y), (∀ m, MeasurableSet (D m)) ∧
      (∀ m < k, ∀ m' < k, m ≠ m' → Disjoint (D m) (D m')) ∧
      (∀ m < k, c m ∈ A) ∧ (∀ m < k, D m ⊆ Prod.mk (c m) ⁻¹' B) ∧
      ∀ m < k, κ (c m) (D m)ᶜ ≤ ε by
    obtain ⟨c, D, h1, h2, h3, -, h5⟩ := H M le_rfl
    exact ⟨fun m ↦ c m, fun m ↦ D m, fun m ↦ h1 m,
      fun m m' hm ↦ h2 m m.2 m' m'.2 (fun e ↦ hm (Fin.ext e)), fun m ↦ h3 m m.2,
      fun m ↦ h5 m m.2⟩
  intro k
  induction k with
  | zero =>
    exact fun _ ↦ ⟨fun _ ↦ hne.some, fun _ ↦ ∅, fun _ ↦ .empty, by simp, by simp, by simp, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨c, D, h1, h2, h3, h4, h5⟩ := ih (Nat.le_of_succ_le hk)
    set U : Set Y := ⋃ m ∈ Finset.range k, D m with hU
    have hUm : MeasurableSet U := Finset.measurableSet_biUnion _ fun m _ ↦ h1 m
    have hUg : (κ ∘ₘ μ) U ≤ k * g := by
      refine (measure_biUnion_finset_le _ _).trans ?_
      calc ∑ m ∈ Finset.range k, (κ ∘ₘ μ) (D m) ≤ ∑ _m ∈ Finset.range k, g :=
            Finset.sum_le_sum fun m hm ↦ (measure_mono (h4 m (Finset.mem_range.1 hm))).trans
              (hg _ (h3 m (Finset.mem_range.1 hm)))
        _ = k * g := by simp
    obtain ⟨x, hxA, hx⟩ : ∃ x ∈ A, κ x (Prod.mk x ⁻¹' B \ U)ᶜ ≤ ε := by
      by_contra hcon
      push Not at hcon
      have hle : ε * μ A ≤ (μ ⊗ₘ κ) Bᶜ + k * g := by
        calc ε * μ A = ∫⁻ _ in A, ε ∂μ := by rw [setLIntegral_const]
          _ ≤ ∫⁻ x in A, (κ x (Prod.mk x ⁻¹' Bᶜ) + κ x U) ∂μ := by
              refine setLIntegral_mono' hA fun x hx ↦ (hcon x hx).le.trans ?_
              rw [Set.sdiff_eq, Set.compl_inter, compl_compl]
              exact measure_union_le _ _
          _ ≤ ∫⁻ x, (κ x (Prod.mk x ⁻¹' Bᶜ) + κ x U) ∂μ := setLIntegral_le_lintegral _ _
          _ = (μ ⊗ₘ κ) Bᶜ + (κ ∘ₘ μ) U := by
              rw [lintegral_add_right _ (κ.measurable_coe hUm), Measure.compProd_apply hB.compl,
                Measure.bind_apply hUm κ.aemeasurable]
          _ ≤ _ := by gcongr
      have h6 : ε ≤ μ Aᶜ + ε * μ A := by
        calc ε = ε * (μ A + μ Aᶜ) := by rw [measure_add_measure_compl hA, measure_univ, mul_one]
          _ = ε * μ A + ε * μ Aᶜ := mul_add _ _ _
          _ ≤ ε * μ A + 1 * μ Aᶜ := by gcongr
          _ = _ := by rw [one_mul, add_comm]
      have h7 : (k : ℝ≥0∞) * g ≤ M * g := by
        gcongr
        exact Nat.le_of_succ_le hk
      refine absurd h (not_lt.2 ?_)
      calc ε ≤ μ Aᶜ + ε * μ A := h6
        _ ≤ μ Aᶜ + ((μ ⊗ₘ κ) Bᶜ + k * g) := by gcongr
        _ ≤ μ Aᶜ + ((μ ⊗ₘ κ) Bᶜ + M * g) := by gcongr
        _ = _ := by rw [add_assoc]
    have hD' : ∀ m < k, Disjoint (D m) (Prod.mk x ⁻¹' B \ U) := fun m hm ↦
      Set.disjoint_left.2 fun y hy hy' ↦
        hy'.2 (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hm)) hy)
    refine ⟨Function.update c k x, Function.update D k (Prod.mk x ⁻¹' B \ U), ?_, ?_, ?_, ?_, ?_⟩
    · intro m
      by_cases hm : m = k
      · subst hm
        simpa using (hsec x).diff hUm
      · simpa [hm] using h1 m
    · intro m hm m' hm' hmm'
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h | rfl <;>
        rcases Nat.lt_succ_iff_lt_or_eq.1 hm' with h' | rfl
      · simpa [h.ne, h'.ne] using h2 m h m' h' hmm'
      · simpa [h.ne] using hD' m h
      · simpa [h'.ne] using (hD' m' h').symm
      · exact absurd rfl hmm'
    all_goals
      intro m hm
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h | rfl
    · simpa [h.ne] using h3 m h
    · simpa using hxA
    · simpa [h.ne] using h4 m h
    · simp
    · simpa [h.ne] using h5 m h
    · simpa using hx

end Feinstein

end InformationTheory
