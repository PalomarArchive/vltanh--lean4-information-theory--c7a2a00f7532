module

public import InformationTheory.Channels.CodingExistence
public import InformationTheory.Channels.SourceChannel

/-! # Codebooks chosen at random from a source

A finite-state source feeds a finite-state channel, with a joint process that has one reachable
closed class and a rate of transmission that tends to `I₀`. The inputs of `⌈e^{n R}⌉` equally
probable messages are chosen independently with the law of the first `n` letters of the source. For
`R < I₀` the probability of error, averaged over this choice, tends to zero
(`FiniteStateChannel.tendsto_sum_codebook_mul_codeError`): an output is decoded wrongly when the
input sent is not among its reasonable causes, or when the input of another message is, which has a
probability of at most `⌈e^{n R}⌉ e^{-n (I₀ - 3δ)}`. This is the average over the class of all
associations of messages with inputs of Shannon (1948, pp. 412-413), which also shows that almost
all the associations are good.

## Main results

* `FiniteStateChannel.tendsto_sum_codebook_mul_codeError`
-/

@[expose] public section

open Filter Topology Finset

namespace InformationTheory

/-- One message is decoded without errors. -/
private theorem codeError_eq_zero_of_card_eq_one {U V : Type*} [Fintype V] {K : U → V → ℝ}
    (hK : ∀ u, ∑ y, K u y = 1) {M : ℕ} (hM : M = 1) (c : Fin M → U) : codeError K c = 0 := by
  subst hM
  simp [codeError, hK]

namespace FiniteStateChannel

variable {S E Q X Y : Type*} [Fintype S] [Fintype E] [Fintype Q] [Fintype X] [Fintype Y]
  [DecidableEq S] [DecidableEq Q] [DecidableEq X]

/-- **The average over the random codebooks.** Let the finite-state source `F`, with the law `μ` of
its initial state, feed the channel, whose initial state has the law `ρ`, with one reachable closed
class of pairs of states and a rate of transmission that tends to `I₀`. For `R < I₀`, the
probability of error of a code of `⌈e^{n R}⌉` codewords of length `n`, averaged over the codewords
chosen independently with the law of the first `n` letters of `F`, tends to zero. -/
theorem tendsto_sum_codebook_mul_codeError (ch : FiniteStateChannel Q X Y) {ρ : Q → ℝ}
    (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) (F : FiniteStateSource S E X) {μ : S → ℝ}
    (hμ : (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1)
    (herg : MarkovChain.HasOneReachableClass (ch.jointMatrixFS F) (indepLaw μ ρ)) {I₀ : ℝ}
    (hI₀ : Tendsto (fun N : ℕ ↦ mutualInfo (ch.jointLawFS F μ ρ N) / N) atTop (𝓝 I₀)) {R : ℝ}
    (hR : R < I₀) :
    Tendsto (fun n : ℕ ↦ ∑ c : Fin ⌈Real.exp (n * R)⌉₊ → Fin n → X,
      (∏ m, F.letterLaw μ (c m)) * codeError (fun x y ↦ ∑ α, ρ α * ch.blockProb α x y) c)
        atTop (𝓝 0) := by
  classical
  -- the channel of the blocks, and the law of the inputs
  set W : (n : ℕ) → (Fin n → X) → (Fin n → Y) → ℝ := fun n x y ↦ ∑ α, ρ α * ch.blockProb α x y
    with hW
  have hW₀ : ∀ n x y, 0 ≤ W n x y := fun n x y ↦
    sum_nonneg fun α _ ↦ mul_nonneg (hρ.1 α) (ch.blockProb_nonneg _ _ _)
  have hW₁ : ∀ n x, ∑ y, W n x y = 1 := fun n x ↦ by
    simp only [hW]
    rw [Finset.sum_comm]
    simp only [← mul_sum, ch.sum_blockProb, mul_one, hρ.2]
  have hlaw := fun N ↦ F.hmmKernel.law_isProb hμ N
  simp_rw [← F.letterLaw_eq_law] at hlaw
  have herr₀ : ∀ {n M : ℕ} (c : Fin M → Fin n → X),
      0 ≤ (∏ m, F.letterLaw μ (c m)) * codeError (W n) c := fun c ↦
    mul_nonneg (prod_nonneg fun m _ ↦ (hlaw _).1 _) (codeError_nonneg (hW₀ _) (hW₁ _) c)
  rcases lt_or_ge R 0 with hR0 | hR0
  · -- there is one message
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hM : ⌈Real.exp (n * R)⌉₊ = 1 := by
      rw [Nat.ceil_eq_iff one_ne_zero]
      refine ⟨by simpa using Real.exp_pos _, ?_⟩
      rw [Nat.cast_one, Real.exp_le_one_iff]
      exact (mul_neg_of_pos_of_neg hn' hR0).le
    refine (sum_eq_zero fun c _ ↦ ?_).symm
    rw [codeError_eq_zero_of_card_eq_one (hW₁ n) hM, mul_zero]
  -- the fans of the reasonable causes
  have hν : (∀ z, 0 ≤ indepLaw μ ρ z) ∧ ∑ z, indepLaw μ ρ z = 1 :=
    ⟨fun z ↦ mul_nonneg (hμ.1 _) (hρ.1 _), by
      simp [indepLaw, Fintype.sum_prod_type, ← mul_sum, hρ.2, hμ.2]⟩
  rw [← ch.feedKernel_hmmKernel_stateMatrix] at herg
  obtain ⟨π, hπ, huniq⟩ := herg
  obtain ⟨z₁, -, -⟩ := exists_ne_zero_of_sum_ne_zero (hν.2.trans_ne one_ne_zero)
  have hXY := (ch.feedKernel F.hmmKernel).nonempty_letters z₁
  have hX : Nonempty X := hXY.map Prod.fst
  have hY : Nonempty Y := hXY.map Prod.snd
  obtain ⟨Hx, Hy, Hxy, hAEP⟩ := (ch.feedKernel F.hmmKernel).exists_isEquipartitioned_pairLaw hπ.1
  obtain ⟨hE1, hE2, hE3, hlim, -⟩ := hAEP _ hν huniq
  simp only [← ch.jointLawFS_eq_pairLaw] at hE1 hE2 hE3 hlim
  have hIeq : I₀ = Hx + Hy - Hxy := tendsto_nhds_unique hI₀ hlim
  set J : (N : ℕ) → (Fin N → X) × (Fin N → Y) → ℝ := fun N ↦ ch.jointLawFS F μ ρ N with hJ
  have hJ₀ : ∀ N xy, 0 ≤ J N xy := fun N ↦ (ch.jointLawFS_isProb F hμ hρ N).1
  have hJfst : ∀ N, marginalFst (J N) = fun x ↦ F.letterLaw μ x := fun N ↦ by
    funext x
    simp only [marginalFst, hJ, jointLawFS, ← mul_sum]
    rw [hW₁ N x, mul_one]
  set δ := (I₀ - R) / 4 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set ζ : ℕ → ℝ := fun N ↦ ∑ xy with xy.1 ∉ causeFan J Hx Hy Hxy δ N xy.2, J N xy with hζ
  have hζ0 : Tendsto ζ atTop (𝓝 0) := (tendsto_sum_notMem_causeFan hJ₀ hE1 hE2 hE3 hδ0).congr
    fun N ↦ sum_congr (by ext xy; simp only [mem_filter]) fun _ _ ↦ rfl
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-(n * δ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hδ0)
  have hbound : Tendsto (fun n : ℕ ↦ ζ n + 2 * Real.exp (-(n * δ))) atTop (𝓝 0) := by
    simpa using hζ0.add (hexp.const_mul 2)
  refine squeeze_zero' (.of_forall fun n ↦ sum_nonneg fun c _ ↦ herr₀ c) ?_ hbound
  filter_upwards [eventually_gt_atTop 0] with n hn
  set M := ⌈Real.exp (n * R)⌉₊ with hMdef
  have hM : 0 < M := Nat.ceil_pos.2 (Real.exp_pos _)
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set β := Real.exp (-(n * (Hx + Hy - Hxy - 3 * δ))) with hβdef
  have hβ : ∀ y, ∑ x ∈ causeFan J Hx Hy Hxy δ n y, F.letterLaw μ x ≤ β := fun y ↦ by
    have := sum_causeFan_le (Hx := Hx) (Hy := Hy) (Hxy := Hxy) (δ := δ) (hJ₀ n) hn y
    simpa only [hJfst] using this
  -- the message `m` in the average over the codebooks
  have hmsg : ∀ m : Fin M, ∑ c : Fin M → Fin n → X, (∏ j, F.letterLaw μ (c j)) *
      ∑ y, W n (c m) y * (if fanDecoder (causeFan J Hx Hy Hxy δ n) univ id ⟨0, hM⟩ c y = m
        then 0 else 1) ≤ ζ n + M * β := fun m ↦ by
    have h := sum_codebook_mul_fanError_le (p := fun (_ : Fin M) x ↦ F.letterLaw μ x)
      (fun _ ↦ (hlaw n).1) (fun _ ↦ (hlaw n).2) (hW₀ n) (hW₁ n) (causeFan J Hx Hy Hxy δ n)
      (fun _ ↦ hβ) univ id ⟨0, hM⟩ (mem_univ m)
    rw [card_univ, Fintype.card_fin] at h
    have h1 : ∑ x, F.letterLaw μ x * ∑ y with x ∉ causeFan J Hx Hy Hxy δ n y, W n x y = ζ n := by
      simp only [hζ, sum_filter, Fintype.sum_prod_type, mul_sum, mul_ite, mul_zero]
      rfl
    refine le_trans (le_of_eq ?_) (h.trans (add_le_add_left (le_of_eq ?_) _))
    · refine sum_congr rfl fun c _ ↦ congrArg₂ _ rfl (sum_congr rfl fun y _ ↦ ?_)
      simp only [id_eq]
    · rw [← h1]
      refine sum_congr rfl fun x _ ↦ congrArg₂ _ rfl (sum_congr ?_ fun _ _ ↦ rfl)
      ext y
      simp only [mem_filter]
  have hMβ : M * β ≤ 2 * Real.exp (-(n * δ)) := by
    have h1 : (M : ℝ) ≤ 2 * Real.exp (n * R) := by
      have h2 := (Nat.ceil_lt_add_one (Real.exp_pos (n * R)).le).le
      have h3 : 1 ≤ Real.exp (n * R) := Real.one_le_exp (by positivity)
      linarith
    calc M * β ≤ 2 * Real.exp (n * R) * β := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 2 * Real.exp (n * R + -(n * (I₀ - 3 * δ))) := by
          rw [mul_assoc, hβdef, ← Real.exp_add, hIeq]
      _ = _ := by
          congr 2
          rw [hδ]
          ring
  calc _ ≤ ∑ c : Fin M → Fin n → X, (∏ j, F.letterLaw μ (c j)) *
        ((∑ m, ∑ y, W n (c m) y * (if fanDecoder (causeFan J Hx Hy Hxy δ n) univ id ⟨0, hM⟩ c y = m
          then 0 else 1)) / M) := sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
            (codeError_le_of_decoder (hW₁ n) hM c _) (prod_nonneg fun m _ ↦ (hlaw _).1 _)
    _ = (∑ m, ∑ c : Fin M → Fin n → X, (∏ j, F.letterLaw μ (c j)) *
        ∑ y, W n (c m) y * (if fanDecoder (causeFan J Hx Hy Hxy δ n) univ id ⟨0, hM⟩ c y = m
          then 0 else 1)) / M := by
        rw [Finset.sum_comm, sum_div]
        refine sum_congr rfl fun c _ ↦ ?_
        rw [← mul_sum, mul_div_assoc]
    _ ≤ (∑ _m : Fin M, (ζ n + M * β)) / M :=
        div_le_div_of_nonneg_right (sum_le_sum fun m _ ↦ hmsg m) hM'.le
    _ = ζ n + M * β := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ hM'.ne']
    _ ≤ _ := by linarith

end FiniteStateChannel

end InformationTheory
