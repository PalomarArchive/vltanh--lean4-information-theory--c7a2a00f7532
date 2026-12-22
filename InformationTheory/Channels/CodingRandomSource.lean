module

public import InformationTheory.Channels.CodingExistence
public import InformationTheory.Channels.SourceChannel

/-! # Codebooks chosen at random from a group of high probability

A finite-state source feeds a finite-state channel, with a joint process that has one reachable
closed class and a rate of transmission that tends to `I₀`. The first `n` letters of the source,
of entropy `H(x)` per letter, fall into a high probability group and a rest of small total
probability. The group `G n` is the high probability group without the inputs whose output is
outside its fan of reasonable causes with a probability that is not small; its probability tends to
one, and it has about `e^{n H(x)}` members. The inputs of `⌈e^{n R}⌉` equally probable messages are
chosen independently, equally likely in `G n`. For `R < I₀` the probability of error, averaged over
this choice, tends to zero (`FiniteStateChannel.exists_group_tendsto_codeError`): an output is
decoded wrongly when the input sent is not among its reasonable causes, or when the input of another
message is, which has a probability of at most `2 ⌈e^{n R}⌉ e^{-n (I₀ - 3δ)}`. This is the average
over the class of all associations of messages with inputs of Shannon (1948, pp. 412-413), which
also shows that almost all the associations are good.

## Main results

* `FiniteStateChannel.exists_group_tendsto_codeError`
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
its initial state and the entropy `Hx` per letter, feed the channel, whose initial state has the law
`ρ`, with one reachable closed class of pairs of states and a rate of transmission that tends to
`I₀`. For `0 < δ` and `R + 4 δ ≤ I₀`, there is a group `G n` of the inputs of `n` letters of
probability between `e^{-n (Hx + δ)}` and `e^{-n (Hx - δ)}`, whose probability tends to one, such
that the probability of error of the codes of `⌈e^{n R}⌉` codewords in `G n`, averaged over all
these codes, tends to zero. -/
theorem exists_group_tendsto_codeError (ch : FiniteStateChannel Q X Y) {ρ : Q → ℝ}
    (hρ : (∀ α, 0 ≤ ρ α) ∧ ∑ α, ρ α = 1) (F : FiniteStateSource S E X) {μ : S → ℝ}
    (hμ : (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1)
    (herg : MarkovChain.HasOneReachableClass (ch.jointMatrixFS F) (indepLaw μ ρ)) {Hx I₀ : ℝ}
    (hHx : Tendsto (F.blockEntropy μ) atTop (𝓝 Hx))
    (hI₀ : Tendsto (fun N : ℕ ↦ mutualInfo (ch.jointLawFS F μ ρ N) / N) atTop (𝓝 I₀)) {R δ : ℝ}
    (hδ : 0 < δ) (hR : R + 4 * δ ≤ I₀) :
    ∃ G : (n : ℕ) → Finset (Fin n → X),
      (∀ n, G n ⊆ typicalSet (fun _ x ↦ F.letterLaw μ x) Hx δ n) ∧
      Tendsto (fun n ↦ ∑ x ∈ G n, F.letterLaw μ x) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ (∑ c ∈ Fintype.piFinset fun _ : Fin ⌈Real.exp (n * R)⌉₊ ↦ G n,
        codeError (fun x y ↦ ∑ α, ρ α * ch.blockProb α x y) c) /
          #(Fintype.piFinset fun _ : Fin ⌈Real.exp (n * R)⌉₊ ↦ G n)) atTop (𝓝 0) := by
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
  obtain ⟨Hx', Hy, Hxy, hAEP⟩ := (ch.feedKernel F.hmmKernel).exists_isEquipartitioned_pairLaw hπ.1
  obtain ⟨hE1, hE2, hE3, hlim, -⟩ := hAEP _ hν huniq
  simp only [← ch.jointLawFS_eq_pairLaw] at hE1 hE2 hE3 hlim
  set J : (N : ℕ) → (Fin N → X) × (Fin N → Y) → ℝ := fun N ↦ ch.jointLawFS F μ ρ N with hJ
  have hJ₀ : ∀ N xy, 0 ≤ J N xy := fun N ↦ (ch.jointLawFS_isProb F hμ hρ N).1
  have hJfst : ∀ N, marginalFst (J N) = fun x ↦ F.letterLaw μ x := fun N ↦ by
    funext x
    simp only [marginalFst, hJ, jointLawFS, ← mul_sum]
    rw [hW₁ N x, mul_one]
  have hE1' : IsEquipartitioned (fun N (x : Fin N → X) ↦ F.letterLaw μ x) Hx' := by
    change IsEquipartitioned (fun N ↦ marginalFst (J N)) Hx' at hE1
    simpa only [hJfst] using hE1
  obtain rfl : Hx' = Hx := tendsto_nhds_unique
    ((hE1'.tendsto_lawBlockEntropy (fun N ↦ (hlaw N).1) fun N ↦ (hlaw N).2).congr
      fun N ↦ F.lawBlockEntropy_letterLaw μ N) hHx
  have hIeq : I₀ = Hx' + Hy - Hxy := tendsto_nhds_unique hI₀ hlim
  set ζ : ℕ → ℝ := fun N ↦ ∑ xy with xy.1 ∉ causeFan J Hx' Hy Hxy δ N xy.2, J N xy with hζ
  have hζ0 : Tendsto ζ atTop (𝓝 0) := (tendsto_sum_notMem_causeFan hJ₀ hE1 hE2 hE3 hδ).congr
    fun N ↦ sum_congr (by ext xy; simp only [mem_filter]) fun _ _ ↦ rfl
  have hζs : Tendsto (fun n ↦ √(ζ n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto _).comp hζ0
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-(n * δ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)
  -- the group: its members have an output outside its fan with a small probability
  set T : (N : ℕ) → Finset (Fin N → X) := fun N ↦ typicalSet (fun N x ↦ F.letterLaw μ x) Hx' δ N
    with hT
  set bad : (n : ℕ) → (Fin n → X) → ℝ := fun n x ↦
    ∑ y with x ∉ causeFan J Hx' Hy Hxy δ n y, W n x y with hbad
  have hbadsum : ∀ n, ∑ x, F.letterLaw μ x * bad n x = ζ n := fun n ↦ by
    simp only [hζ, hbad, sum_filter, Fintype.sum_prod_type, mul_sum, mul_ite, mul_zero]
    rfl
  set G : (n : ℕ) → Finset (Fin n → X) := fun n ↦
    (T n).filter fun x ↦ 0 < F.letterLaw μ x ∧ bad n x ≤ √(ζ n) with hG
  have hGle : ∀ n, ∑ x ∈ T n, F.letterLaw μ x - √(ζ n) ≤ ∑ x ∈ G n, F.letterLaw μ x := fun n ↦ by
    have := sub_sqrt_le_sum_group (hlaw n).1 (fun x ↦ sum_nonneg fun y _ ↦ hW₀ n x y)
      (hbadsum n).le (T n)
    convert this using 3
  have hGlim : Tendsto (fun n ↦ ∑ x ∈ G n, F.letterLaw μ x) atTop (𝓝 1) := by
    have hTlim : Tendsto (fun n ↦ ∑ x ∈ T n, F.letterLaw μ x - √(ζ n)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n ↦ 1 - (∑ x with x ∉ T n, F.letterLaw μ x) - √(ζ n)) atTop
          (𝓝 (1 - 0 - 0)) := (((hE1' δ hδ).congr fun N ↦ sum_congr
            (by ext w; simp only [mem_filter, hT]) fun _ _ ↦ rfl).const_sub 1).sub hζs
      rw [sub_zero, sub_zero] at h1
      refine h1.congr fun n ↦ ?_
      have h2 := sum_filter_add_sum_filter_not univ (fun x ↦ x ∈ T n)
        fun x : Fin n → X ↦ F.letterLaw μ x
      rw [(hlaw n).2, filter_mem_eq_inter, univ_inter] at h2
      linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hTlim tendsto_const_nhds hGle fun n ↦
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ ↦ (hlaw n).1 x).trans (hlaw n).2.le
  refine ⟨G, fun n ↦ filter_subset _ _, hGlim, ?_⟩
  have herr₀ : ∀ {n M : ℕ} (c : Fin M → Fin n → X), 0 ≤ codeError (W n) c :=
    fun c ↦ codeError_nonneg (hW₀ _) (hW₁ _) c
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
    rw [sum_eq_zero fun c _ ↦ codeError_eq_zero_of_card_eq_one (hW₁ n) hM c, zero_div]
  have hbound : Tendsto (fun n : ℕ ↦ √(ζ n) + 4 * Real.exp (-(n * δ))) atTop (𝓝 0) := by
    simpa using hζs.add (hexp.const_mul 4)
  refine squeeze_zero' (.of_forall fun n ↦ div_nonneg (sum_nonneg fun c _ ↦ herr₀ c)
    (Nat.cast_nonneg _)) ?_ hbound
  filter_upwards [eventually_gt_atTop 0,
    hGlim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn hG2
  set M := ⌈Real.exp (n * R)⌉₊ with hMdef
  have hM : 0 < M := Nat.ceil_pos.2 (Real.exp_pos _)
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hGne : (G n).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.1 h, sum_empty] at hG2
    norm_num at hG2
  obtain ⟨hp₀, hp₁⟩ := uniformLaw_isProb hGne
  set p := uniformLaw (G n) with hp
  -- the probability of a fan among the members of the group
  set β := 2 * Real.exp (-(n * (Hx' + Hy - Hxy - 3 * δ))) with hβdef
  have hβ : ∀ y, ∑ x ∈ causeFan J Hx' Hy Hxy δ n y, p x ≤ β := fun y ↦ by
    refine (sum_uniformLaw_le hG2.le (fun x hx ↦ (exp_lt_of_mem_typicalSet hn
      (mem_filter.1 hx).1).2.le) (card_causeFan_le (hJ₀ n) hn y)).trans_eq ?_
    rw [hβdef, mul_assoc, ← Real.exp_add]
    congr 2; ring
  -- the message `m` in the average over the codebooks
  have hmsg : ∀ m : Fin M, ∑ c : Fin M → Fin n → X, (∏ j, p (c j)) *
      ∑ y, W n (c m) y * (if fanDecoder (causeFan J Hx' Hy Hxy δ n) univ id ⟨0, hM⟩ c y = m
        then 0 else 1) ≤ √(ζ n) + M * β := fun m ↦ by
    have h := sum_codebook_mul_fanError_le (p := fun (_ : Fin M) x ↦ p x)
      (fun _ ↦ hp₀) (fun _ ↦ hp₁) (hW₀ n) (hW₁ n) (causeFan J Hx' Hy Hxy δ n)
      (fun _ ↦ hβ) univ id ⟨0, hM⟩ (mem_univ m)
    rw [card_univ, Fintype.card_fin] at h
    have h1 : ∑ x, p x * ∑ y with x ∉ causeFan J Hx' Hy Hxy δ n y, W n x y ≤ √(ζ n) := by
      calc _ ≤ ∑ x, p x * √(ζ n) := sum_le_sum fun x _ ↦ by
            by_cases hx : x ∈ G n
            · refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (mem_filter.1 hx).2.2)
                (hp₀ x)
              simp only [hbad]
            · rw [hp, uniformLaw, ite_eq_right hx, zero_mul, zero_mul]
        _ = _ := by rw [← sum_mul, hp₁, one_mul]
    refine le_trans (le_of_eq ?_) (h.trans (add_le_add_left (le_trans (le_of_eq ?_) h1) _))
    · refine sum_congr rfl fun c _ ↦ congrArg₂ _ rfl (sum_congr rfl fun y _ ↦ ?_)
      simp only [id_eq]
    · refine sum_congr rfl fun x _ ↦ congrArg₂ _ rfl (sum_congr ?_ fun _ _ ↦ rfl)
      ext y
      simp only [mem_filter]
  have hMβ : M * β ≤ 4 * Real.exp (-(n * δ)) := by
    have h1 : (M : ℝ) ≤ 2 * Real.exp (n * R) := by
      have h2 := (Nat.ceil_lt_add_one (Real.exp_pos (n * R)).le).le
      have h3 : 1 ≤ Real.exp (n * R) := Real.one_le_exp (by positivity)
      linarith
    calc M * β ≤ 2 * Real.exp (n * R) * β := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 4 * Real.exp (n * R + -(n * (I₀ - 3 * δ))) := by
          rw [hβdef, hIeq, Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
          have := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg (α := ℝ) n)
          linarith)) (by norm_num)
  rw [← sum_prod_uniformLaw_mul]
  calc _ ≤ ∑ c : Fin M → Fin n → X, (∏ j, p (c j)) *
        ((∑ m, ∑ y, W n (c m) y * (if fanDecoder (causeFan J Hx' Hy Hxy δ n) univ id ⟨0, hM⟩ c y = m
          then 0 else 1)) / M) := sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
            (codeError_le_of_decoder (hW₁ n) hM c _) (prod_nonneg fun m _ ↦ hp₀ _)
    _ = (∑ m, ∑ c : Fin M → Fin n → X, (∏ j, p (c j)) *
        ∑ y, W n (c m) y * (if fanDecoder (causeFan J Hx' Hy Hxy δ n) univ id ⟨0, hM⟩ c y = m
          then 0 else 1)) / M := by
        rw [Finset.sum_comm, sum_div]
        refine sum_congr rfl fun c _ ↦ ?_
        rw [← mul_sum, mul_div_assoc]
    _ ≤ (∑ _m : Fin M, (√(ζ n) + M * β)) / M :=
        div_le_div_of_nonneg_right (sum_le_sum fun m _ ↦ hmsg m) hM'.le
    _ = √(ζ n) + M * β := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ hM'.ne']
    _ ≤ _ := by linarith

end FiniteStateChannel

end InformationTheory
