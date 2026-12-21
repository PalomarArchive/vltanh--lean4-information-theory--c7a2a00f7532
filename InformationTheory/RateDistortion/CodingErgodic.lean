module

public import InformationTheory.RateDistortion.CodingFans

/-! # Source codes from the fans of points chosen at random

The encoder of a message transmits the number of a chosen word whose fan contains the message, the
first of them if there are several, and one more number when there is none; the decoder reconstructs
the word, or the reference letters for the last number. The average distance of this system is at
most that of the fans, plus the contribution of the samples that are in no block, whose proportion
tends to `0`, plus that of the messages that are not covered, which is small because the distance
of a sample from the reference letter is integrable and has the same law at every time
(`eventually_exists_code_of_kernel`).

For a source of rate `R` per unit of time for the fidelity `v`, the system used is one, for some
long block, whose rate is within a small amount of the greatest lower bound `R`. When `R` equals the
capacity `C > 0`, the code is used for a proportion `1 - s` of the samples only, near `1`, and the
other samples are recovered as the reference letter: the rate is below `C`, and the evaluation
changes by at most `s` times the average distance from the reference letter
(`exists_lt_eventually_exists_sourceCode`).

## Main statements

* `InformationTheory.exists_measurable_encoder`
* `InformationTheory.eventually_exists_code_of_kernel`
* `InformationTheory.exists_lt_eventually_exists_sourceCode`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal

namespace InformationTheory

/-- Given finitely many measurable sets `A m`, each point is assigned measurably the number of a set
that contains it, and one more number when there is none. -/
theorem exists_measurable_encoder {X : Type*} [MeasurableSpace X] {M : ℕ} (A : Fin M → Set X)
    (hA : ∀ m, MeasurableSet (A m)) :
    ∃ f : X → Fin (M + 1), Measurable f ∧ ∀ x,
      (∃ m : Fin M, f x = m.castSucc ∧ x ∈ A m) ∨ (f x = Fin.last M ∧ ∀ m, x ∉ A m) := by
  classical
  let p : X → ℕ → Prop := fun x k ↦ (∃ h : k < M, x ∈ A ⟨k, h⟩) ∨ k = M
  have hp : ∀ x, ∃ k, p x k := fun x ↦ ⟨M, Or.inr rfl⟩
  have hm : ∀ k, MeasurableSet {x | p x k} := fun k ↦ by
    by_cases hk : k < M
    · have e : {x | p x k} = A ⟨k, hk⟩ := by ext x; simp [p, hk, hk.ne]
      rw [e]; exact hA _
    · by_cases hk' : k = M
      · have e : {x | p x k} = Set.univ := by ext x; simp [p, hk']
        rw [e]; exact .univ
      · have e : {x | p x k} = ∅ := by ext x; simp [p, hk, hk']
        rw [e]; exact .empty
  have hle : ∀ x, Nat.find (hp x) ≤ M := fun x ↦ Nat.find_min' (hp x) (Or.inr rfl)
  refine ⟨fun x ↦ Fin.ofNat (M + 1) (Nat.find (hp x)),
    (measurable_of_countable fun n : ℕ ↦ Fin.ofNat (M + 1) n).comp (measurable_find hp hm),
    fun x ↦ ?_⟩
  have hv : ((Fin.ofNat (M + 1) (Nat.find (hp x)) : Fin (M + 1)) : ℕ) = Nat.find (hp x) :=
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hle x))
  rcases (hle x).lt_or_eq with h | h
  · refine Or.inl ⟨⟨_, h⟩, Fin.ext (by simpa using hv), ?_⟩
    rcases Nat.find_spec (hp x) with ⟨_, h2⟩ | h2
    · exact h2
    · exact absurd h2 h.ne
  · refine Or.inr ⟨Fin.ext (by rw [hv, h]; simp), fun m hmx ↦ ?_⟩
    have h1 : Nat.find (hp x) ≤ m := Nat.find_min' (hp x) (Or.inl ⟨m.isLt, hmx⟩)
    rw [h] at h1
    exact absurd m.isLt (not_lt.2 h1)

/-- The part of an integrable nonnegative function above a high level has a small integral. -/
theorem exists_integral_max_sub_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {a : X → ℝ}
    (ha : Integrable a μ) (ha₀ : ∀ x, 0 ≤ a x) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℕ, ∫ x, max (a x - H) 0 ∂μ ≤ ε := by
  have h : Tendsto (fun H : ℕ ↦ ∫ x, max (a x - H) 0 ∂μ) atTop (𝓝 (∫ _, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence a (fun H ↦ ?_) ha (fun H ↦ ?_) ?_
    · exact ((ha.1.sub aestronglyMeasurable_const).sup aestronglyMeasurable_const)
    · refine ae_of_all _ fun x ↦ ?_
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [(Nat.cast_nonneg H : (0 : ℝ) ≤ H)]) (ha₀ x)
    · refine ae_of_all _ fun x ↦ tendsto_const_nhds.congr' ?_
      obtain ⟨m, hm⟩ := exists_nat_ge (a x)
      filter_upwards [eventually_ge_atTop m] with H hH
      have : (m : ℝ) ≤ H := by exact_mod_cast hH
      exact (max_eq_right (by linarith)).symm
  rw [integral_zero] at h
  exact (h.eventually (ge_mem_nhds hε)).exists

variable {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
  {X : ℤ → Ω → ℝ} {d : ℝ → ℝ → ℝ}

omit [IsProbabilityMeasure prob] in
/-- Each sample of a message has the law of the first one. -/
theorem measurePreserving_sample (hX : ∀ k, Measurable (X k))
    (hstat : IsStationarySequence X prob) {N : ℕ} (i : Fin N) :
    MeasurePreserving (fun x : Fin N → ℝ ↦ x i) (prob.map (sampleBlock X N))
      (prob.map (X 0)) := by
  refine ⟨measurable_pi_apply _, ?_⟩
  rw [Measure.map_map (measurable_pi_apply _) (measurable_sampleBlock hX N)]
  exact (IsStationarySequence.identDistrib_apply hX hstat i).map_eq

/-- **Codes from the fans.** For a system of transmission `κ` of the blocks of `n` samples of a
stationary ergodic source, of finite mutual information `I` and finite evaluation `v`, for a
continuous nonnegative distance with a reference letter: for every `ε > 0` and every large `N`,
there is a code of the messages of `N` samples into at most `exp (N (I / n + ε))` numbers whose
evaluation is at most `v + ε`, all its recovered letters lying in a finite set `F` that does not
depend on `N`. -/
theorem eventually_exists_code_of_kernel (hX : ∀ k, Measurable (X k))
    (herg : IsErgodicSequence X prob) (hd : Continuous (Function.uncurry d))
    (hd₀ : ∀ x y, 0 ≤ d x y) {y₀ : ℝ} (href : Integrable (fun ω ↦ d (X 0 ω) y₀) prob) {n : ℕ}
    (hn : 0 < n) {κ : Kernel (Fin n → ℝ) (Fin n → ℝ)} [IsMarkovKernel κ]
    (hκ : Integrable (fun z ↦ blockDistortion d z.1 z.2) (prob.map (sampleBlock X n) ⊗ₘ κ))
    (hI : mutualInfoMeasure (prob.map (sampleBlock X n) ⊗ₘ κ) ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset ℝ, ∀ᶠ N : ℕ in atTop,
      ∃ (M : ℕ) (f : (Fin N → ℝ) → Fin M) (g : Fin M → Fin N → ℝ),
      (M : ℝ) ≤
        exp (N * ((mutualInfoMeasure (prob.map (sampleBlock X n) ⊗ₘ κ)).toReal / n + ε)) ∧
      Measurable f ∧ (∀ m i, g m i ∈ F) ∧
      Integrable (fun x ↦ blockDistortion d x (g (f x))) (prob.map (sampleBlock X N)) ∧
      ∫ x, blockDistortion d x (g (f x)) ∂(prob.map (sampleBlock X N)) ≤
        ∫ z, blockDistortion d z.1 z.2 ∂(prob.map (sampleBlock X n) ⊗ₘ κ) + ε := by
  classical
  have hprob := isProbabilityMeasure_map_sampleBlock (prob := prob) hX
  have hstat : IsStationarySequence X prob := herg.toMeasurePreserving
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set I := (mutualInfoMeasure (prob.map (sampleBlock X n) ⊗ₘ κ)).toReal with hIdef
  set v := ∫ z, blockDistortion d z.1 z.2 ∂(prob.map (sampleBlock X n) ⊗ₘ κ) with hv
  have hI0 : 0 ≤ I := ENNReal.toReal_nonneg
  have hv0 : 0 ≤ v := integral_nonneg fun z ↦
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ hd₀ _ _) hn'.le
  -- the distance from the reference letter
  let a : ℝ → ℝ := fun t ↦ d t y₀
  have ha₀ : ∀ t, 0 ≤ a t := fun t ↦ hd₀ t y₀
  have ham : Measurable a := (hd.comp (Continuous.prodMk_left y₀)).measurable
  have hai : Integrable a (prob.map (X 0)) :=
    (integrable_map_measure ham.aestronglyMeasurable (hX 0).aemeasurable).2 href
  have hprob0 : IsProbabilityMeasure (prob.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).2 inferInstance
  set A := ∫ t, a t ∂(prob.map (X 0)) with hA
  have hA0 : 0 ≤ A := integral_nonneg ha₀
  have hxi : ∀ (N : ℕ) (i : Fin N), Integrable (fun x : Fin N → ℝ ↦ a (x i))
      (prob.map (sampleBlock X N)) := fun N i ↦
    (measurePreserving_sample hX hstat i).integrable_comp_of_integrable hai
  have hxA : ∀ (N : ℕ) (i : Fin N), ∫ x, a (x i) ∂(prob.map (sampleBlock X N)) = A :=
    fun N i ↦ integral_comp_of_preserving (measurePreserving_sample hX hstat i) hai.1
  have href' : Integrable (fun x : Fin n → ℝ ↦ blockDistortion d x fun _ ↦ y₀)
      (prob.map (sampleBlock X n)) :=
    (integrable_finsetSum _ fun i _ ↦ hxi n i).div_const _
  obtain ⟨H, hH⟩ := exists_integral_max_sub_le hai ha₀ (ε := ε / 4) (by positivity)
  -- the words
  set η := ε / 12 with hηdef
  have hη : 0 < η := by positivity
  set ξ := ε / (4 * (H + 1)) with hξdef
  have hξ : 0 < ξ := by positivity
  obtain ⟨F, hwords⟩ := eventually_exists_words hX herg hd hd₀ hn href' hκ hI hη hξ
  refine ⟨insert y₀ F, ?_⟩
  have hKN : Tendsto (fun N : ℕ ↦ N / (n * n) - 1) atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp (Nat.tendsto_div_const_atTop (by positivity))
  have hlarge1 : ∀ᶠ N : ℕ in atTop, 2 * (n : ℝ) ^ 2 * A / N ≤ ε / 4 :=
    (tendsto_const_div_atTop_nhds_zero_nat _).eventually (ge_mem_nhds (by positivity))
  have hlarge2 : ∀ᶠ N : ℕ in atTop, log 2 / N ≤ ε / 2 :=
    (tendsto_const_div_atTop_nhds_zero_nat _).eventually (ge_mem_nhds (by positivity))
  filter_upwards [hKN.eventually hwords, hlarge1, hlarge2, eventually_ge_atTop (n * n),
    eventually_gt_atTop 0] with N hw h1 h2 h3 hN0
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  set K := N / (n * n) - 1 with hK
  have hnn : 0 < n * n := by positivity
  have hdiv : 1 ≤ N / (n * n) := (Nat.one_le_div_iff hnn).2 h3
  have hK1 : K + 1 = N / (n * n) := Nat.sub_add_cancel hdiv
  have hN : n * (n * (K + 1)) ≤ N := by
    rw [← mul_assoc, hK1]
    exact Nat.mul_div_le N _
  have hN2 : N < n * n * (K + 2) := by
    have := Nat.lt_mul_div_succ N hnn
    rwa [← hK1] at this
  set νN := prob.map (sampleBlock X N) with hνN
  let M := ⌊exp (n * K * (I + 4 * η))⌋₊
  obtain ⟨c, hcF, hc⟩ : ∃ c : Fin M → Fin n × Fin K → Fin n → ℝ, (∀ m a j, c m a j ∈ F) ∧
      νN.real {x | ∀ m, ¬ ∑ b, blockDistortion d (messageBlock hN b x) (c m b) ≤
        n * K * (v + 3 * η)} ≤ ξ := hw N hN
  have hbm : ∀ u : Fin n → ℝ, Measurable fun x ↦ blockDistortion d x u := fun u ↦
    (measurable_uncurry_blockDistortion hd n).comp measurable_prodMk_right
  let Fan : Fin M → Set (Fin N → ℝ) := fun m ↦
    {x | ∑ b, blockDistortion d (messageBlock hN b x) (c m b) ≤ n * K * (v + 3 * η)}
  have hFan : ∀ m, MeasurableSet (Fan m) := fun m ↦
    measurableSet_le (Finset.measurable_sum _ fun b _ ↦
      (hbm (c m b)).comp (measurable_messageBlock hN b)) measurable_const
  obtain ⟨f, hf, hfs⟩ := exists_measurable_encoder Fan hFan
  let g : Fin (M + 1) → Fin N → ℝ :=
    Fin.snoc (α := fun _ ↦ Fin N → ℝ) (fun m ↦ recoveredWord hN y₀ (c m)) fun _ ↦ y₀
  -- the messages that are not covered
  let U : Set (Fin N → ℝ) := {x | ∀ m, x ∉ Fan m}
  have hUm : MeasurableSet U := by
    have : U = ⋂ m, (Fan m)ᶜ := by ext x; simp [U]
    rw [this]
    exact MeasurableSet.iInter fun m ↦ (hFan m).compl
  have hUc : νN.real U ≤ ξ := hc
  let J : Finset (Fin N) := (Finset.univ.map ⟨blockIndex hN, blockIndex_injective hN⟩)ᶜ
  have hJ : (J.card : ℝ) ≤ 2 * n ^ 2 := by
    have h4 : J.card + n * K * n = N := by
      have := Finset.card_add_card_compl
        (Finset.univ.map ⟨blockIndex hN, blockIndex_injective hN⟩)
      simp only [Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at this
      simp only [J]
      omega
    have h5 : J.card ≤ 2 * n ^ 2 := by nlinarith
    exact_mod_cast h5
  -- the distance of the system for each message
  have hpt : ∀ x : Fin N → ℝ, ∑ i, d (x i) (g (f x) i) ≤
      n * (n * K * (v + 3 * η)) + ∑ i ∈ J, a (x i) +
        ∑ i, (max (a (x i) - H) 0 + H * U.indicator (fun _ ↦ 1) x) := by
    intro x
    have hJ0 : 0 ≤ ∑ i ∈ J, a (x i) := Finset.sum_nonneg fun _ _ ↦ ha₀ _
    have hind : 0 ≤ U.indicator (fun _ ↦ (1 : ℝ)) x :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    rcases hfs x with ⟨m, hm, hxm⟩ | ⟨hl, hxm⟩
    · have hg : g (f x) = recoveredWord hN y₀ (c m) := by
        rw [hm]; exact Fin.snoc_castSucc (α := fun _ ↦ Fin N → ℝ) _ _ _
      rw [hg, sum_recoveredWord hN hn]
      have h4 : 0 ≤ ∑ i, (max (a (x i) - H) 0 + H * U.indicator (fun _ ↦ (1 : ℝ)) x) :=
        Finset.sum_nonneg fun i _ ↦ add_nonneg (le_max_right _ _)
          (mul_nonneg (Nat.cast_nonneg _) hind)
      have h5 : (n : ℝ) * ∑ b, blockDistortion d (messageBlock hN b x) (c m b) ≤
          n * (n * K * (v + 3 * η)) := mul_le_mul_of_nonneg_left hxm hn'.le
      simp only [J, a] at *
      linarith
    · have hg : g (f x) = fun _ ↦ y₀ := by
        rw [hl]; exact Fin.snoc_last (α := fun _ ↦ Fin N → ℝ) _ _
      rw [hg]
      have hxU : x ∈ U := hxm
      have h4 : ∑ i, a (x i) ≤
          ∑ i, (max (a (x i) - H) 0 + H * U.indicator (fun _ ↦ (1 : ℝ)) x) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Set.indicator_of_mem hxU, mul_one]
        linarith [le_max_left (a (x i) - H) 0]
      have h5 : 0 ≤ (n : ℝ) * (n * K * (v + 3 * η)) := by positivity
      simp only [a] at h4 hJ0 ⊢
      linarith
  have hmaxi : ∀ i : Fin N, Integrable (fun x : Fin N → ℝ ↦ max (a (x i) - H) 0) νN := fun i ↦
    ((hxi N i).sub (integrable_const _)).sup (integrable_const _)
  have hUi : Integrable (fun x ↦ (H : ℝ) * U.indicator (fun _ ↦ (1 : ℝ)) x) νN :=
    ((integrable_const _).indicator hUm).const_mul _
  have hs1 : Integrable (fun x : Fin N → ℝ ↦ ∑ i ∈ J, a (x i)) νN :=
    integrable_finsetSum _ fun i _ ↦ hxi N i
  have hmU : ∀ i : Fin N, Integrable (fun x : Fin N → ℝ ↦
      max (a (x i) - H) 0 + H * U.indicator (fun _ ↦ (1 : ℝ)) x) νN := fun i ↦
    (hmaxi i).add hUi
  have hs2 : Integrable (fun x : Fin N → ℝ ↦
      ∑ i, (max (a (x i) - H) 0 + H * U.indicator (fun _ ↦ (1 : ℝ)) x)) νN :=
    integrable_finsetSum _ fun i _ ↦ hmU i
  have hbound : Integrable (fun x : Fin N → ℝ ↦ (n * (n * K * (v + 3 * η)) + ∑ i ∈ J, a (x i) +
        ∑ i, (max (a (x i) - H) 0 + H * U.indicator (fun _ ↦ 1) x)) / N) νN :=
    (((integrable_const _).add hs1).add hs2).div_const _
  have hle : ∀ x, blockDistortion d x (g (f x)) ≤
      (n * (n * K * (v + 3 * η)) + ∑ i ∈ J, a (x i) +
        ∑ i, (max (a (x i) - H) 0 + H * U.indicator (fun _ ↦ 1) x)) / N := fun x ↦
    div_le_div_of_nonneg_right (hpt x) hN'.le
  have hgm : Measurable fun x ↦ blockDistortion d x (g (f x)) :=
    (measurable_uncurry_blockDistortion hd N).comp
      (measurable_id.prodMk ((measurable_of_finite g).comp hf))
  have hint : Integrable (fun x ↦ blockDistortion d x (g (f x))) νN := by
    refine hbound.mono' hgm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have h0 : 0 ≤ blockDistortion d x (g (f x)) :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ hd₀ _ _) hN'.le
    rw [Real.norm_of_nonneg h0]
    exact hle x
  have hgF : ∀ m i, g m i ∈ insert y₀ F := fun m i ↦ by
    induction m using Fin.lastCases with
    | last =>
      simp only [g, Fin.snoc_last]
      exact Finset.mem_insert_self _ _
    | cast m =>
      simp only [g, Fin.snoc_castSucc]
      by_cases hi : ∃ z, blockIndex hN z = i
      · obtain ⟨z, rfl⟩ := hi
        rw [recoveredWord, (blockIndex_injective hN).extend_apply]
        exact Finset.mem_insert_of_mem (hcF _ _ _)
      · rw [recoveredWord, Function.extend_apply' _ _ _ hi]
        exact Finset.mem_insert_self _ _
  refine ⟨M + 1, f, g, ?_, hf, hgF, hint, ?_⟩
  · -- the number of messages
    have hnK : (n : ℝ) * K ≤ N / n := by
      rw [le_div_iff₀ hn']
      have h4 : n * K * n ≤ N := by nlinarith
      exact_mod_cast h4
    have h5 : log 2 ≤ N * (ε / 2) := by
      rw [div_le_iff₀ hN'] at h2; linarith
    have h6 : (M : ℝ) ≤ exp (n * K * (I + 4 * η)) := Nat.floor_le (exp_pos _).le
    have h7 : 1 ≤ exp (n * K * (I + 4 * η)) := one_le_exp (by positivity)
    have h8 : (n : ℝ) * K * (I + 4 * η) + log 2 ≤ N * (I / n + ε) := by
      have h9 : (n : ℝ) * K * (I + 4 * η) ≤ N / n * (I + 4 * η) :=
        mul_le_mul_of_nonneg_right hnK (by positivity)
      have h10 : (N : ℝ) / n * (4 * η) ≤ N * (4 * η) := by
        refine mul_le_mul_of_nonneg_right (div_le_self hN'.le ?_) (by positivity)
        exact_mod_cast hn
      have h11 : (N : ℝ) / n * I = N * (I / n) := by ring
      have h12 : (N : ℝ) * (4 * η) = N * (ε / 3) := by rw [hηdef]; ring
      have h13 : 0 < (N : ℝ) * ε := by positivity
      linarith
    calc ((M + 1 : ℕ) : ℝ) ≤ 2 * exp (n * K * (I + 4 * η)) := by push_cast; linarith
      _ = exp (n * K * (I + 4 * η) + log 2) := by
          rw [exp_add, exp_log (by norm_num), mul_comm]
      _ ≤ _ := exp_le_exp.2 h8
  · -- the evaluation
    have hi1 : ∫ x, ∑ i ∈ J, a (x i) ∂νN = J.card * A := by
      rw [integral_finsetSum _ fun i _ ↦ hxi N i, Finset.sum_congr rfl fun i _ ↦ hxA N i]
      simp
    have hi2 : ∫ x, ∑ i, (max (a (x i) - H) 0 + H * U.indicator (fun _ ↦ (1 : ℝ)) x) ∂νN ≤
        N * (ε / 4 + H * ξ) := by
      rw [integral_finsetSum _ fun i _ ↦ hmU i]
      calc ∑ i : Fin N, ∫ x, (max (a (x i) - H) 0 + H * U.indicator (fun _ ↦ (1 : ℝ)) x) ∂νN
          ≤ ∑ _i : Fin N, (ε / 4 + H * ξ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [integral_add (hmaxi i) hUi, integral_const_mul, integral_indicator_const _ hUm,
              smul_eq_mul, mul_one]
            refine add_le_add ?_ (mul_le_mul_of_nonneg_left hUc (Nat.cast_nonneg _))
            refine le_trans (le_of_eq ?_) hH
            exact integral_comp_of_preserving (measurePreserving_sample hX hstat i)
              (f := fun t ↦ max (a t - H) 0)
              ((ham.sub_const _).max measurable_const).aestronglyMeasurable
        _ = N * (ε / 4 + H * ξ) := by simp [mul_add]
    have hHξ : H * ξ ≤ ε / 4 := by
      rw [hξdef, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [(Nat.cast_nonneg H : (0 : ℝ) ≤ H)]
    calc ∫ x, blockDistortion d x (g (f x)) ∂νN
        ≤ ∫ x, (n * (n * K * (v + 3 * η)) + ∑ i ∈ J, a (x i) +
          ∑ i, (max (a (x i) - H) 0 + H * U.indicator (fun _ ↦ 1) x)) / N ∂νN :=
          integral_mono hint hbound hle
      _ = (n * (n * K * (v + 3 * η)) + J.card * A + ∫ x, ∑ i,
          (max (a (x i) - H) 0 + H * U.indicator (fun _ ↦ (1 : ℝ)) x) ∂νN) / N := by
          rw [integral_div]
          have e1 := integral_add ((integrable_const (μ := νN)
            ((n : ℝ) * (n * K * (v + 3 * η)))).add hs1) hs2
          have e2 := integral_add (integrable_const (μ := νN)
            ((n : ℝ) * (n * K * (v + 3 * η)))) hs1
          simp only [Pi.add_apply] at e1
          rw [e1, e2, hi1]
          simp
      _ ≤ (N * (v + 3 * η) + 2 * n ^ 2 * A + N * (ε / 4 + ε / 4)) / N := by
          refine div_le_div_of_nonneg_right ?_ hN'.le
          have h4 : (n : ℝ) * (n * K) ≤ N := by
            have h5 : n * (n * K) ≤ N := by nlinarith
            exact_mod_cast h5
          have h6 : (n : ℝ) * (n * K * (v + 3 * η)) ≤ N * (v + 3 * η) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right h4 (by positivity)
          have h7 : (J.card : ℝ) * A ≤ 2 * n ^ 2 * A := mul_le_mul_of_nonneg_right hJ hA0
          have h8 : (N : ℝ) * (ε / 4 + H * ξ) ≤ N * (ε / 4 + ε / 4) := by gcongr
          linarith
      _ = v + 3 * η + 2 * n ^ 2 * A / N + ε / 2 := by field_simp; ring
      _ ≤ v + ε := by rw [hηdef]; linarith

/-- **Codes at a rate below the capacity.** For a stationary ergodic source of rate `R` per unit of
time for the fidelity `v`, with a continuous nonnegative distance and a reference letter, and
`0 < C` with `R ≤ C`: for every `δ > 0` there is `C' < C` such that, for all large `T`, a code of
the messages of the time `T` into at most `exp (C' T)` numbers has an evaluation at most `v + δ`.
The recovered letters of these codes lie in a finite set `F` that does not depend on `T`. -/
theorem exists_lt_eventually_exists_sourceCode (hX : ∀ k, Measurable (X k))
    (herg : IsErgodicSequence X prob) (hd : Continuous (Function.uncurry d))
    (hd₀ : ∀ x y, 0 ≤ d x y) (href : ∃ y₀, Integrable (fun ω ↦ d (X 0 ω) y₀) prob) {W v R C : ℝ}
    (hW : 0 < W)
    (hR : HasRatePerTime (fun n ↦ prob.map (sampleBlock X n)) (fun _ ↦ blockDistortion d) W v R)
    (hC : 0 < C) (hRC : R ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C' < C, ∃ F : Finset ℝ, ∀ᶠ T in atTop, ∃ (M : ℕ) (f : (Fin ⌊2 * W * T⌋₊ → ℝ) → Fin M)
      (g : Fin M → Fin ⌊2 * W * T⌋₊ → ℝ),
      (M : ℝ) ≤ exp (C' * T) ∧ Measurable f ∧ (∀ m i, g m i ∈ F) ∧
      Integrable (fun x ↦ blockDistortion d x (g (f x))) (prob.map (sampleBlock X ⌊2 * W * T⌋₊)) ∧
      ∫ x, blockDistortion d x (g (f x)) ∂(prob.map (sampleBlock X ⌊2 * W * T⌋₊)) ≤ v + δ := by
  classical
  obtain ⟨y₀, href⟩ := href
  have hprob := isProbabilityMeasure_map_sampleBlock (prob := prob) hX
  have hstat : IsStationarySequence X prob := herg.toMeasurePreserving
  have h2W : 0 < 2 * W := by positivity
  let a : ℝ → ℝ := fun t ↦ d t y₀
  have ha₀ : ∀ t, 0 ≤ a t := fun t ↦ hd₀ t y₀
  have ham : Measurable a := (hd.comp (Continuous.prodMk_left y₀)).measurable
  have hai : Integrable a (prob.map (X 0)) :=
    (integrable_map_measure ham.aestronglyMeasurable (hX 0).aemeasurable).2 href
  set A := ∫ t, a t ∂(prob.map (X 0)) with hA
  have hA0 : 0 ≤ A := integral_nonneg ha₀
  -- the proportion of the samples that are recovered as the reference letter
  obtain ⟨s, hs0, hs1, hsA⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ s * A ≤ δ / 4 := by
    refine ⟨min (1 / 2) (δ / (4 * (A + 1))), lt_min (by norm_num) (by positivity),
      (min_le_left _ _).trans_lt (by norm_num), ?_⟩
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hA0).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨ε, hε, hεδ, hεC⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ / 2 ∧
      (1 - s) * (R + ε + 2 * W * ε) < C := by
    have h1 : (1 - s) * R < C := by
      have : (1 - s) * R ≤ (1 - s) * C := mul_le_mul_of_nonneg_left hRC (by linarith)
      nlinarith
    have h2 : Tendsto (fun ε : ℝ ↦ (1 - s) * (R + ε + 2 * W * ε)) (𝓝[>] 0)
        (𝓝 ((1 - s) * R)) := by
      have h3 : Continuous fun ε : ℝ ↦ (1 - s) * (R + ε + 2 * W * ε) := by fun_prop
      have h4 := (h3.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using h4
    obtain ⟨ε, h3, h4, h5⟩ := ((h2.eventually (gt_mem_nhds h1)).and
      ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).and
        (nhdsWithin_le_nhds (ge_mem_nhds (by positivity : 0 < δ / 2))))).exists
    exact ⟨ε, h4, h5, h3⟩
  -- a system of transmission of a long block whose rate is near the greatest lower bound
  obtain ⟨n, hn, κ, hκM, hκi, hκv, hκI⟩ : ∃ (n : ℕ) (_ : 0 < n)
      (κ : Kernel (Fin n → ℝ) (Fin n → ℝ)) (_ : IsMarkovKernel κ)
      (_ : Integrable (fun z ↦ blockDistortion d z.1 z.2) (prob.map (sampleBlock X n) ⊗ₘ κ))
      (_ : ∫ z, blockDistortion d z.1 z.2 ∂(prob.map (sampleBlock X n) ⊗ₘ κ) = v),
      mutualInfoMeasure (prob.map (sampleBlock X n) ⊗ₘ κ) <
        ENNReal.ofReal ((R + ε) * (n / (2 * W))) := by
    have hTn : Tendsto (fun n : ℕ ↦ (n : ℝ) / (2 * W)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_div_const h2W
    have h1 := hR.2.comp hTn
    have h2 : ENNReal.ofReal R < ENNReal.ofReal (R + ε) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith [hR.1])).2 (by linarith)
    obtain ⟨n, h3, hn⟩ := ((h1.eventually (gt_mem_nhds h2)).and (eventually_gt_atTop 0)).exists
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hfl : ⌊2 * W * ((n : ℝ) / (2 * W))⌋₊ = n := by
      rw [mul_div_cancel₀ _ h2W.ne', Nat.floor_natCast]
    simp only [Function.comp_apply] at h3
    rw [hfl] at h3
    have hT0 : 0 < (n : ℝ) / (2 * W) := by positivity
    rw [ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.2 hT0).ne')
      (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul (by linarith [hR.1])] at h3
    simp only [rateAtFidelity, iInf_lt_iff] at h3
    obtain ⟨κ, hκM, hκi, hκv, hκI⟩ := h3
    exact ⟨n, hn, κ, hκM, hκi, hκv, hκI⟩
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hI : mutualInfoMeasure (prob.map (sampleBlock X n) ⊗ₘ κ) ≠ ⊤ :=
    (hκI.trans ENNReal.ofReal_lt_top).ne
  obtain ⟨F, hcode⟩ := eventually_exists_code_of_kernel hX herg hd hd₀ href hn hκi hI hε
  rw [hκv] at hcode
  set I := (mutualInfoMeasure (prob.map (sampleBlock X n) ⊗ₘ κ)).toReal with hIdef
  have hIR : I / n ≤ (R + ε) / (2 * W) := by
    have h1 : I ≤ (R + ε) * (n / (2 * W)) :=
      ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by linarith [hR.1]) (by positivity)) hκI.le
    rw [div_le_iff₀ hn']
    exact h1.trans_eq (by ring)
  have hv0 : 0 ≤ v := by
    rw [← hκv]
    exact integral_nonneg fun z ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦ hd₀ _ _) hn'.le
  refine ⟨(1 - s) * (R + ε + 2 * W * ε), hεC, insert y₀ F, ?_⟩
  have hNT : Tendsto (fun T : ℝ ↦ ⌊2 * W * T⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop h2W)
  have hN'T : Tendsto (fun N : ℕ ↦ ⌊(1 - s) * N⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith : 0 < 1 - s))
  have hlarge : ∀ᶠ N : ℕ in atTop, A / N ≤ δ / 4 :=
    (tendsto_const_div_atTop_nhds_zero_nat _).eventually (ge_mem_nhds (by positivity))
  filter_upwards [hNT.eventually (hN'T.eventually hcode), hNT.eventually hlarge,
    hNT.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with T hT hTA hTN hT0
  set N := ⌊2 * W * T⌋₊ with hNdef
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hTN
  set N' := ⌊(1 - s) * N⌋₊ with hN'def
  have hsN : 0 ≤ (1 - s) * (N : ℝ) := mul_nonneg (by linarith) hN'.le
  have hN'le : (N' : ℝ) ≤ (1 - s) * N := Nat.floor_le hsN
  have hN'ge : (1 - s) * N - 1 < N' := Nat.sub_one_lt_floor _
  have hN'N : N' ≤ N := by
    have : (N' : ℝ) ≤ N := hN'le.trans (by nlinarith)
    exact_mod_cast this
  obtain ⟨M, f, g, hM, hf, hgF, hint, hval⟩ := hT
  -- the first `N'` samples
  let p : (Fin N → ℝ) → Fin N' → ℝ := fun x j ↦ x (Fin.castLE hN'N j)
  have hpm : Measurable p := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hp : MeasurePreserving p (prob.map (sampleBlock X N)) (prob.map (sampleBlock X N')) := by
    refine ⟨hpm, ?_⟩
    rw [Measure.map_map hpm (measurable_sampleBlock hX N)]
    rfl
  let g' : Fin M → Fin N → ℝ := fun m i ↦ if h : (i : ℕ) < N' then g m ⟨i, h⟩ else y₀
  let J : Finset (Fin N) := Finset.univ.filter fun i ↦ ¬ (i : ℕ) < N'
  have hsum : ∀ (m : Fin M) (x : Fin N → ℝ), ∑ i, d (x i) (g' m i) =
      ∑ j, d (p x j) (g m j) + ∑ i ∈ J, a (x i) := fun m x ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ fun i : Fin N ↦ (i : ℕ) < N']
    congr 1
    · refine (Finset.sum_bij (fun j _ ↦ Fin.castLE hN'N j) (fun j _ ↦ ?_) (fun j _ j' _ h ↦ ?_)
        (fun i hi ↦ ?_) fun j _ ↦ ?_).symm
      · simp
      · exact Fin.castLE_injective hN'N h
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
      · simp [g', p]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have : ¬ (i : ℕ) < N' := (Finset.mem_filter.1 hi).2
      simp [g', this, a]
  have hJ : (J.card : ℝ) ≤ s * N + 1 := by
    have h1 : J.card + N' = N := by
      have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
        fun i ↦ (i : ℕ) < N'
      have h3 : (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < N').card = N' := by
        rw [Fin.card_filter_val_lt]
        exact min_eq_right hN'N
      rw [h3, Finset.card_univ, Fintype.card_fin] at h2
      simp only [J]
      omega
    have h4 : (J.card : ℝ) + N' = N := by exact_mod_cast h1
    linarith
  have hxi : ∀ i : Fin N, Integrable (fun x : Fin N → ℝ ↦ a (x i))
      (prob.map (sampleBlock X N)) := fun i ↦
    (measurePreserving_sample hX hstat i).integrable_comp_of_integrable hai
  have hJi : Integrable (fun x : Fin N → ℝ ↦ ∑ i ∈ J, a (x i)) (prob.map (sampleBlock X N)) :=
    integrable_finsetSum _ fun i _ ↦ hxi i
  have hJA : ∫ x, ∑ i ∈ J, a (x i) ∂(prob.map (sampleBlock X N)) = J.card * A := by
    rw [integral_finsetSum _ fun i _ ↦ hxi i, Finset.sum_congr rfl fun i _ ↦
      integral_comp_of_preserving (measurePreserving_sample hX hstat i) hai.1]
    rw [Finset.sum_const, nsmul_eq_mul]
  have hsum' : ∀ (m : Fin M) (x : Fin N → ℝ), blockDistortion d x (g' m) =
      N' / N * blockDistortion d (p x) (g m) + (∑ i ∈ J, a (x i)) / N := fun m x ↦ by
    rw [blockDistortion, hsum, add_div, blockDistortion]
    congr 1
    rcases Nat.eq_zero_or_pos N' with h0 | h0
    · have : ∑ j, d (p x j) (g m j) = 0 := by
        have : IsEmpty (Fin N') := by rw [h0]; infer_instance
        exact Finset.sum_of_isEmpty _
      rw [this]; simp
    · have h0' : (N' : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
      field_simp
  have hi1 : Integrable (fun x ↦ (N' : ℝ) / N * blockDistortion d (p x) (g (f (p x))))
      (prob.map (sampleBlock X N)) :=
    (hp.integrable_comp_of_integrable hint).const_mul _
  have hgF' : ∀ m i, g' m i ∈ insert y₀ F := fun m i ↦ by
    simp only [g']
    split_ifs with h
    · exact Finset.mem_insert_of_mem (hgF _ _)
    · exact Finset.mem_insert_self _ _
  refine ⟨M, fun x ↦ f (p x), g', ?_, hf.comp hpm, hgF', ?_, ?_⟩
  · refine hM.trans (exp_le_exp.2 ?_)
    have h1 : I / n + ε ≤ (R + ε + 2 * W * ε) / (2 * W) := by
      refine (add_le_add_left hIR ε).trans_eq ?_
      field_simp
    have h2 : (N' : ℝ) ≤ (1 - s) * (2 * W * T) :=
      hN'le.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by linarith))
    have h3 : 0 ≤ I / n + ε := add_nonneg (div_nonneg ENNReal.toReal_nonneg hn'.le) hε.le
    calc (N' : ℝ) * (I / n + ε) ≤ (1 - s) * (2 * W * T) * ((R + ε + 2 * W * ε) / (2 * W)) :=
          mul_le_mul h2 h1 h3 (mul_nonneg (by linarith) (by positivity))
      _ = (1 - s) * (R + ε + 2 * W * ε) * T := by field_simp
  · simp only [hsum']
    exact hi1.add (hJi.div_const _)
  · simp only [hsum']
    rw [integral_add hi1 (hJi.div_const _), integral_const_mul, integral_div, hJA]
    have h1 : ∫ x, blockDistortion d (p x) (g (f (p x))) ∂(prob.map (sampleBlock X N)) ≤ v + ε := by
      rw [integral_comp_of_preserving hp (f := fun x ↦ blockDistortion d x (g (f x))) hint.1]
      exact hval
    have h2 : (N' : ℝ) / N ≤ 1 := by
      rw [div_le_one hN']; exact_mod_cast hN'N
    have h3 : (N' : ℝ) / N * ∫ x, blockDistortion d (p x) (g (f (p x)))
        ∂(prob.map (sampleBlock X N)) ≤ v + ε := by
      calc _ ≤ (N' : ℝ) / N * (v + ε) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ 1 * (v + ε) := mul_le_mul_of_nonneg_right h2 (by linarith)
        _ = v + ε := one_mul _
    have h4 : (J.card : ℝ) * A / N ≤ s * A + A / N := by
      calc (J.card : ℝ) * A / N ≤ (s * N + 1) * A / N := by gcongr
        _ = s * A + A / N := by field_simp
    linarith

end InformationTheory
