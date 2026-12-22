module

public import InformationTheory.Channels.Memoryless

/-! # Independent letters sent over a memoryless channel

A source with one state produces each letter independently, with the law `P`, and its letters are
sent over a memoryless channel. The blocks of `N` inputs and outputs have the product law of the
law `J` of a single pair (input, output); their entropies are `N` times those of a single pair, and
the rates per symbol are those of a single symbol.

## Main definitions

* `InformationTheory.pairPi`: the law of `N` independent pairs, as a law of a pair of blocks.

## Main results

* `InformationTheory.entropy_pi`: the entropy of `N` independent letters.
* `InformationTheory.MemorylessChannel.jointLaw_eq_pairPi`
* `InformationTheory.MemorylessChannel.rates_of_unit`: the rates per symbol.
-/

@[expose] public section

open Filter Topology Finset Real

namespace InformationTheory

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The entropy of `N` independent letters of law `p` is `N` times the entropy of one. -/
theorem entropy_pi {p : α → ℝ} (hp : (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1) (N : ℕ) :
    entropy (fun w : Fin N → α ↦ ∏ k, p (w k)) = N * entropy p := by
  have h : ∀ w : Fin N → α, negMulLog (∏ k, p (w k)) = (∏ k, p (w k)) * ∑ k, -log (p (w k)) := by
    intro w
    by_cases h0 : ∏ k, p (w k) = 0
    · simp [h0]
    · have hk : ∀ k ∈ univ, p (w k) ≠ 0 := fun k _ ↦ prod_ne_zero_iff.1 h0 k (mem_univ k)
      rw [negMulLog, Real.log_prod hk, sum_neg_distrib]
      ring
  have hsum := sum_prod_law_mul_sum (p := fun _ : Fin N ↦ p) (fun _ ↦ hp.2)
    (fun _ a ↦ -log (p a))
  rw [entropy, entropy]
  simp_rw [h]
  rw [hsum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  exact sum_congr rfl fun a _ ↦ by rw [negMulLog]; ring

/-- The law of `N` independent pairs of law `J`, as a law of the pair of blocks. -/
def pairPi (J : α × β → ℝ) (N : ℕ) : (Fin N → α) × (Fin N → β) → ℝ :=
  fun xy ↦ ∏ k, J (xy.1 k, xy.2 k)

omit [Fintype α] in
theorem marginalFst_pairPi (J : α × β → ℝ) (N : ℕ) :
    marginalFst (pairPi J N) = fun x ↦ ∏ k, marginalFst J (x k) := by
  funext x
  exact sum_prod_apply (fun k b ↦ J (x k, b))

omit [Fintype β] in
theorem marginalSnd_pairPi (J : α × β → ℝ) (N : ℕ) :
    marginalSnd (pairPi J N) = fun y ↦ ∏ k, marginalSnd J (y k) := by
  funext y
  exact sum_prod_apply (fun k a ↦ J (a, y k))

theorem entropy_pairPi {J : α × β → ℝ} (hJ : (∀ ab, 0 ≤ J ab) ∧ ∑ ab, J ab = 1) (N : ℕ) :
    entropy (pairPi J N) = N * entropy J := by
  rw [← entropy_comp_equiv (Equiv.arrowProdEquivProdArrow (Fin N) (fun _ ↦ α) (fun _ ↦ β)),
    ← entropy_pi hJ N]
  rfl

omit [Fintype α] [Fintype β] in
theorem pairPi_nonneg {J : α × β → ℝ} (hJ : ∀ ab, 0 ≤ J ab) (N : ℕ) (xy) :
    0 ≤ pairPi J N xy :=
  prod_nonneg fun _ _ ↦ hJ _

/-- The entropies of `N` independent pairs: `H(x)`, `H(y)`, `H_y(x)`, `H_x(y)` and `R` are `N`
times those of one pair. -/
theorem entropies_pairPi {J : α × β → ℝ} (hJ : (∀ ab, 0 ≤ J ab) ∧ ∑ ab, J ab = 1) (N : ℕ) :
    entropy (marginalFst (pairPi J N)) = N * entropy (marginalFst J) ∧
      entropy (marginalSnd (pairPi J N)) = N * entropy (marginalSnd J) ∧
      condEntropy (swapDist (pairPi J N)) = N * condEntropy (swapDist J) ∧
      condEntropy (pairPi J N) = N * condEntropy J ∧
      mutualInfo (pairPi J N) = N * mutualInfo J := by
  have h1 : entropy (marginalFst (pairPi J N)) = N * entropy (marginalFst J) := by
    rw [marginalFst_pairPi]; exact entropy_pi (marginalFst_isProb hJ) N
  have h2 : entropy (marginalSnd (pairPi J N)) = N * entropy (marginalSnd J) := by
    rw [marginalSnd_pairPi]; exact entropy_pi (marginalSnd_isProb hJ) N
  have h3 : condEntropy (swapDist (pairPi J N)) = N * condEntropy (swapDist J) := by
    rw [condEntropy_eq_entropy_sub (p := swapDist (pairPi J N))
      fun ba ↦ pairPi_nonneg hJ.1 N ba.swap, condEntropy_eq_entropy_sub (p := swapDist J)
      fun ba ↦ hJ.1 ba.swap, entropy_swapDist, entropy_swapDist, marginalFst_swapDist,
      marginalFst_swapDist, entropy_pairPi hJ, h2]
    ring
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · rw [condEntropy_eq_entropy_sub (pairPi_nonneg hJ.1 N), condEntropy_eq_entropy_sub hJ.1,
      entropy_pairPi hJ, h1]
    ring
  · rw [mutualInfo, mutualInfo, h1, h3]
    ring

namespace MemorylessChannel

variable {X Y : Type*} [Fintype X] [Fintype Y] (ch : MemorylessChannel X Y)

theorem probFrom_unit (src : UnifilarSource Unit X) (l : List X) :
    src.probFrom () l = (l.map (src.prob ())).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [UnifilarSource.probFrom, ih]

/-- The letters of a source with one state, sent over a memoryless channel, form independent pairs
(input, output). -/
theorem jointLaw_eq_pairPi (src : UnifilarSource Unit X) (N : ℕ) :
    ch.toFiniteStateChannel.jointLaw src (fun _ ↦ 1) N = pairPi (ch.jointOf (src.prob ())) N := by
  funext xy
  simp only [FiniteStateChannel.jointLaw, Fintype.sum_prod_type, Fintype.univ_unit, sum_singleton,
    one_mul, blockProb_toFiniteStateChannel, probFrom_unit, List.map_ofFn, List.prod_ofFn, pairPi,
    jointOf, blockProb, prod_mul_distrib]
  rfl

theorem jointOf_isProb {P : X → ℝ} (hP : (∀ i, 0 ≤ P i) ∧ ∑ i, P i = 1) :
    (∀ ij, 0 ≤ ch.jointOf P ij) ∧ ∑ ij, ch.jointOf P ij = 1 := by
  refine ⟨fun ij ↦ mul_nonneg (hP.1 _) (ch.prob_nonneg _ _), ?_⟩
  simp [jointOf, Fintype.sum_prod_type, ← mul_sum, ch.sum_prob, hP.2]

/-- The rates per symbol of a source with one state sent over a memoryless channel are the
entropies of a single pair (input, output). -/
theorem rates_of_unit (src : UnifilarSource Unit X) :
    ch.toFiniteStateChannel.inputEntropyRate src (fun _ ↦ 1) =
        entropy (marginalFst (ch.jointOf (src.prob ()))) ∧
      ch.toFiniteStateChannel.outputEntropyRate src (fun _ ↦ 1) =
        entropy (marginalSnd (ch.jointOf (src.prob ()))) ∧
      ch.toFiniteStateChannel.equivocationRate src (fun _ ↦ 1) =
        condEntropy (swapDist (ch.jointOf (src.prob ()))) ∧
      ch.toFiniteStateChannel.condOutputEntropyRate src (fun _ ↦ 1) =
        condEntropy (ch.jointOf (src.prob ())) ∧
      ch.toFiniteStateChannel.transmissionRate src (fun _ ↦ 1) =
        mutualInfo (ch.jointOf (src.prob ())) := by
  have hJ := ch.jointOf_isProb ⟨src.prob_nonneg (), src.sum_prob ()⟩
  have key : ∀ (g : ℕ → ℝ) (c : ℝ), (∀ N : ℕ, g N = N * c) →
      limUnder atTop (fun N : ℕ ↦ g N / N) = c := fun g c hg ↦ by
    refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [hg, mul_div_cancel_left₀ _ (by exact_mod_cast hN.ne')]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact key _ _ fun N ↦ by rw [jointLaw_eq_pairPi]; exact (entropies_pairPi hJ N).1
  · exact key _ _ fun N ↦ by rw [jointLaw_eq_pairPi]; exact (entropies_pairPi hJ N).2.1
  · exact key _ _ fun N ↦ by rw [jointLaw_eq_pairPi]; exact (entropies_pairPi hJ N).2.2.1
  · exact key _ _ fun N ↦ by rw [jointLaw_eq_pairPi]; exact (entropies_pairPi hJ N).2.2.2.1
  · exact key _ _ fun N ↦ by rw [jointLaw_eq_pairPi]; exact (entropies_pairPi hJ N).2.2.2.2

end MemorylessChannel

end InformationTheory
