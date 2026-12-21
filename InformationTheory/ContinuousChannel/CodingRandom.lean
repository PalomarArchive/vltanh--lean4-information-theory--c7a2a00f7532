module

public import InformationTheory.ContinuousChannel.CodingFeinstein
public import InformationTheory.ContinuousChannel.CodingGaussian
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.SubGaussian

/-! # Random codes for white Gaussian noise

Codewords are drawn independently from white Gaussian noise of power `P`, sent through white
Gaussian noise of power `N`, and decoded by minimum distance. With `c = (1/2) log ((P + N) / N)`:

* at a rate below `c` per sample the frequency of errors of the code drawn tends to `0` almost
  surely. An error happens only if the likelihood ratio at the codeword sent is small or if it is
  large at another codeword; the second event has a mean probability exponentially small, and the
  first a probability that is a function of the codeword sent, whose average over the codewords
  is near its mean by Hoeffding's inequality;
* at a rate above `c` per sample the frequency of errors tends to `1` almost surely, for all
  numbers of codewords at once: the probability of correct decoding is compared with white
  Gaussian noise of power `P + N`, under which the disjoint decoding sets have total probability
  at most `1`.

Both use the Borel–Cantelli lemma.

## Main statements

* `InformationTheory.ae_eventually_random_error_le`
* `InformationTheory.ae_eventually_forall_le_random_error`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal

namespace InformationTheory

section Tools

/-- The Borel–Cantelli lemma for events of probability at most `C exp (-(a n))`. -/
theorem ae_eventually_notMem_of_le_exp {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω}
    {s : ℕ → Set Ω} {C a : ℝ} (ha : 0 < a)
    (h : ∀ n, prob (s n) ≤ ENNReal.ofReal (C * exp (-(a * n)))) :
    ∀ᵐ ω ∂prob, ∀ᶠ n in atTop, ω ∉ s n := by
  refine ae_eventually_notMem (ne_top_of_le_ne_top ?_ (tsum_le_tsum h))
  have hs : Summable fun n : ℕ ↦ C * exp (-(a * n)) := by
    refine Summable.mul_left _ ?_
    have : (fun n : ℕ ↦ exp (-(a * n))) = fun n : ℕ ↦ exp (-a) ^ n := by
      funext n; rw [← exp_natCast_mul]; ring_nf
    rw [this]
    exact summable_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.2 (by linarith))
  exact hs.tsum_ofReal_ne_top

/-- Hoeffding's inequality for the mean of a function with values in `[0, 1]` of independent
variables of the same law. -/
theorem measure_sum_range_ge_le_exp {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {prob : Measure Ω} [IsProbabilityMeasure prob] {μ : Measure E} {X : ℕ → Ω → E}
    (hX : ∀ k, Measurable (X k)) (hind : iIndepFun X prob) (hlaw : ∀ k, prob.map (X k) = μ)
    {f : E → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) {s : ℝ}
    (hs : 0 ≤ s) (M : ℕ) :
    prob {ω | (∫ x, f x ∂μ + s) * M ≤ ∑ m ∈ Finset.range M, f (X m ω)} ≤
      ENNReal.ofReal (exp (-(2 * s ^ 2 * M))) := by
  have hmean : ∀ k, ∫ ω, f (X k ω) ∂prob = ∫ x, f x ∂μ := fun k ↦ by
    rw [← hlaw k, integral_map (hX k).aemeasurable hf.aestronglyMeasurable]
  have hsub : ∀ k, HasSubgaussianMGF (fun ω ↦ f (X k ω) - ∫ x, f x ∂μ) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2)
      prob := fun k ↦ by
    have := hasSubgaussianMGF_of_mem_Icc (μ := prob) (X := fun ω ↦ f (X k ω)) (a := 0) (b := 1)
      (hf.comp (hX k)).aemeasurable (Eventually.of_forall fun ω ↦ ⟨hf0 _, hf1 _⟩)
    rwa [hmean] at this
  have hind' : iIndepFun (fun k ω ↦ f (X k ω) - ∫ x, f x ∂μ) prob :=
    hind.comp (fun _ x ↦ f x - ∫ x, f x ∂μ) fun _ ↦ hf.sub_const _
  have h := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hind' (n := M)
    (fun i _ ↦ hsub i) (ε := s * M) (by positivity)
  have hset : {ω | (∫ x, f x ∂μ + s) * M ≤ ∑ m ∈ Finset.range M, f (X m ω)} =
      {ω | s * M ≤ ∑ m ∈ Finset.range M, (f (X m ω) - ∫ x, f x ∂μ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    constructor <;> intro h <;> linarith
  rw [hset, ← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (h.trans (exp_le_exp.2 (le_of_eq ?_)))
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    simp only [sub_zero, nnNorm_one, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat]
    field_simp

end Tools

variable {n : ℕ} {P N : ℝ}

/-- The logarithm of the likelihood ratio at the received signal `y` of the signal `x` sent through
white Gaussian noise of power `N`, with respect to white Gaussian noise of power `P + N`. -/
noncomputable def whiteInfo (P N : ℝ) (x y : Fin n → ℝ) : ℝ :=
  ∑ i, gaussianInfo N (P + N) (x i) (y i)

theorem measurable_whiteInfo : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦
    whiteInfo P N z.1 z.2 := by
  unfold whiteInfo gaussianInfo; fun_prop

theorem measurableSet_le_whiteInfo (x : Fin n → ℝ) (γ : ℝ) :
    MeasurableSet {y : Fin n → ℝ | γ ≤ whiteInfo P N x y} := by
  unfold whiteInfo gaussianInfo
  exact measurableSet_le measurable_const (by fun_prop)

/-- The likelihood ratio decreases with the distance of the received signal from the signal
sent. -/
theorem whiteInfo_le_whiteInfo (hN : 0 < N) {x x' y : Fin n → ℝ}
    (h : ∑ i, (y i - x' i) ^ 2 ≤ ∑ i, (y i - x i) ^ 2) :
    whiteInfo P N x y ≤ whiteInfo P N x' y := by
  have h1 : ∀ x : Fin n → ℝ, whiteInfo P N x y =
      ∑ i, (1 / 2 * log ((P + N) / N) + 1 / 2 * (y i ^ 2 / (P + N))) -
        1 / (2 * N) * ∑ i, (y i - x i) ^ 2 := by
    intro x
    rw [whiteInfo, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [gaussianInfo]
    field_simp
    ring
  rw [h1, h1]
  gcongr

/-- For white Gaussian signals of power `P`, the received signal is white Gaussian of power
`P + N`. -/
theorem whiteNoise_comp (hP : 0 ≤ P) (hN : 0 < N) :
    additiveNoiseKernel (whiteNoise n N) ∘ₘ whiteNoise n P = whiteNoise n (P + N) := by
  have h := additiveNoiseKernel_pi_gaussianReal_comp (n := n) (a := fun _ ↦ N) (k := fun _ ↦ P)
    (fun _ ↦ hN) fun _ ↦ hP
  rw [add_comm N P] at h
  exact h

theorem whiteNoise_section_le (hP : 0 ≤ P) (hN : 0 < N) (x : Fin n → ℝ) (γ : ℝ) :
    whiteNoise n (P + N) {y | γ ≤ whiteInfo P N x y} ≤ ENNReal.ofReal (exp (-γ)) :=
  pi_gaussian_section_le (a := fun _ ↦ N) (b := fun _ ↦ P + N) (fun _ ↦ hN)
    (fun _ ↦ by linarith) x γ

theorem whiteNoise_joint_le (hP : 0 ≤ P) (hN : 0 < N) {t : ℝ} (ht : 0 < t) :
    (whiteNoise n P ⊗ₘ additiveNoiseKernel (whiteNoise n N))
        {z | whiteInfo P N z.1 z.2 ≤ n / 2 * log ((P + N) / N) - t} ≤
      ENNReal.ofReal (n * gaussianFourthMoment / t ^ 2) := by
  have h := pi_gaussian_joint_le (n := n) (a := fun _ ↦ N) (k := fun _ ↦ P) (fun _ ↦ hN)
    (fun _ ↦ hP) ht
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    add_comm N P] at h
  rw [← mul_assoc, one_div_mul_eq_div] at h
  exact h

theorem whiteNoise_joint_ge_le (hP : 0 ≤ P) (hN : 0 < N) {t : ℝ} (ht : 0 < t) :
    (whiteNoise n P ⊗ₘ additiveNoiseKernel (whiteNoise n N))
        {z | n / 2 * log ((P + N) / N) + t ≤ whiteInfo P N z.1 z.2} ≤
      ENNReal.ofReal (n * gaussianFourthMoment / t ^ 2) := by
  have h := pi_gaussian_joint_ge_le (n := n) (a := fun _ ↦ N) (k := fun _ ↦ P) (fun _ ↦ hN)
    (fun _ ↦ hP) ht
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    add_comm N P] at h
  rw [← mul_assoc, one_div_mul_eq_div] at h
  exact h

/-- The strong converse bound for white Gaussian noise. -/
theorem whiteNoise_sum_correct_le (hP : 0 ≤ P) (hN : 0 < N) {M : ℕ} (c : Fin M → Fin n → ℝ)
    {D : Fin M → Set (Fin n → ℝ)} (hD : ∀ m, MeasurableSet (D m))
    (hdisj : Pairwise (Function.onFun Disjoint D)) (γ : ℝ) :
    ∑ m, additiveNoiseKernel (whiteNoise n N) (c m) (D m) ≤
      ∑ m, additiveNoiseKernel (whiteNoise n N) (c m) {y | γ ≤ whiteInfo P N (c m) y} +
        ENNReal.ofReal (exp γ) :=
  sum_correct_le (a := fun _ ↦ N) (b := fun _ ↦ P + N) (fun _ ↦ hN) (fun _ ↦ by linarith) c hD
    hdisj γ

/-- The received signals strictly nearer to the codeword `cw m` than to the others. -/
def nearestSet {M : ℕ} (cw : Fin M → Fin n → ℝ) (m : Fin M) : Set (Fin n → ℝ) :=
  {y | ∀ m', m' ≠ m → ∑ i, (y i - cw m i) ^ 2 < ∑ i, (y i - cw m' i) ^ 2}

theorem measurableSet_nearestSet {M : ℕ} (cw : Fin M → Fin n → ℝ) (m : Fin M) :
    MeasurableSet (nearestSet cw m) := by
  have : nearestSet cw m =
      ⋂ m', ⋂ (_ : m' ≠ m), {y | ∑ i, (y i - cw m i) ^ 2 < ∑ i, (y i - cw m' i) ^ 2} := by
    ext y; simp [nearestSet]
  rw [this]
  exact .iInter fun m' ↦ .iInter fun _ ↦ measurableSet_lt (by fun_prop) (by fun_prop)

theorem pairwise_disjoint_nearestSet {M : ℕ} (cw : Fin M → Fin n → ℝ) :
    Pairwise (Function.onFun Disjoint (nearestSet cw)) := by
  intro m m' hmm'
  rw [Function.onFun, Set.disjoint_left]
  intro y hy hy'
  exact lt_asymm (hy m' (Ne.symm hmm')) (hy' m hmm')

/-- An error of the minimum distance decoder needs a likelihood ratio at most `exp γ` at the
codeword sent, or at least `exp γ` at another one. -/
theorem nearestSet_compl_le (hN : 0 < N) {M : ℕ} (cw : Fin M → Fin n → ℝ) (m : Fin M) (γ : ℝ)
    (μ : Measure (Fin n → ℝ)) :
    μ (nearestSet cw m)ᶜ ≤ μ {y | whiteInfo P N (cw m) y ≤ γ} +
      ∑ m', if m' = m then 0 else μ {y | γ ≤ whiteInfo P N (cw m') y} := by
  have hsub : (nearestSet cw m)ᶜ ⊆ {y | whiteInfo P N (cw m) y ≤ γ} ∪
      ⋃ m' ∈ Finset.univ.filter (· ≠ m), {y | γ ≤ whiteInfo P N (cw m') y} := by
    intro y hy
    simp only [nearestSet, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt] at hy
    obtain ⟨m', hm', hle⟩ := hy
    rcases le_total (whiteInfo P N (cw m) y) γ with h | h
    · exact Or.inl h
    · refine Or.inr (Set.mem_biUnion (x := m') (by simp [hm']) ?_)
      exact h.trans (whiteInfo_le_whiteInfo hN hle)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  gcongr
  refine (measure_biUnion_finset_le _ _).trans (le_of_eq ?_)
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun m' _ ↦ by by_cases h : m' = m <;> simp [h]

section Random

variable {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]

/-- The probability, when `x` is sent, that the likelihood ratio at another signal `x'` is at least
`exp γ` is a measurable function of the two signals. -/
theorem measurable_confusion (γ : ℝ) : Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
    additiveNoiseKernel (whiteNoise n N) p.1 {y | γ ≤ whiteInfo P N p.2 y} := by
  have hT : MeasurableSet {z : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) |
      γ ≤ whiteInfo P N z.1.2 (z.1.1 + z.2)} := by
    refine measurableSet_le measurable_const ?_
    unfold whiteInfo gaussianInfo
    simp only [Pi.add_apply]
    fun_prop
  have h : (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
      additiveNoiseKernel (whiteNoise n N) p.1 {y | γ ≤ whiteInfo P N p.2 y}) =
      fun p ↦ whiteNoise n N (Prod.mk p ⁻¹' {z : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) |
        γ ≤ whiteInfo P N z.1.2 (z.1.1 + z.2)}) := by
    funext p
    rw [additiveNoiseKernel_apply, Measure.map_apply (measurable_const_add p.1)
      (measurableSet_le_whiteInfo p.2 γ)]
    rfl
  rw [h]
  exact measurable_measure_prodMk_left hT

/-- The mean, over two independent codewords, of the probability that the likelihood ratio at the
one not sent is at least `exp γ`, is at most `exp (-γ)`. -/
theorem lintegral_confusion_le (hP : 0 ≤ P) (hN : 0 < N) {X X' : Ω → Fin n → ℝ}
    (hX : Measurable X) (hX' : Measurable X') (hind : IndepFun X X' prob)
    (hlaw : prob.map X = whiteNoise n P) (hlaw' : prob.map X' = whiteNoise n P) (γ : ℝ) :
    ∫⁻ ω, additiveNoiseKernel (whiteNoise n N) (X ω) {y | γ ≤ whiteInfo P N (X' ω) y} ∂prob ≤
      ENNReal.ofReal (exp (-γ)) := by
  have hm := measurable_confusion (n := n) (P := P) (N := N) γ
  have hpair : prob.map (fun ω ↦ (X ω, X' ω)) = (whiteNoise n P).prod (whiteNoise n P) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hX'.aemeasurable).1 hind, hlaw,
      hlaw']
  obtain ⟨F, hF⟩ : ∃ F : (Fin n → ℝ) × (Fin n → ℝ) → ℝ≥0∞, F = fun p ↦
      additiveNoiseKernel (whiteNoise n N) p.1 {y | γ ≤ whiteInfo P N p.2 y} := ⟨_, rfl⟩
  rw [← hF] at hm
  have h1 : ∫⁻ ω, F (X ω, X' ω) ∂prob = ∫⁻ x', ∫⁻ x, F (x, x') ∂whiteNoise n P ∂whiteNoise n P := by
    rw [← lintegral_prod_symm' _ hm, ← hpair, lintegral_map hm (hX.prodMk hX')]
  have h2 : ∀ x', ∫⁻ x, F (x, x') ∂whiteNoise n P ≤ ENNReal.ofReal (exp (-γ)) := by
    intro x'
    refine le_trans (le_of_eq ?_) (whiteNoise_section_le hP hN x' γ)
    rw [← whiteNoise_comp hP hN, Measure.bind_apply (measurableSet_le_whiteInfo x' γ)
      (Kernel.aemeasurable _), hF]
  have h3 : ∫⁻ ω, F (X ω, X' ω) ∂prob ≤ ENNReal.ofReal (exp (-γ)) := by
    rw [h1]
    calc _ ≤ ∫⁻ _, ENNReal.ofReal (exp (-γ)) ∂whiteNoise n P := lintegral_mono h2
      _ = _ := by simp
  rw [hF] at h3
  exact h3

variable {cw : (n : ℕ) → ℕ → Ω → Fin n → ℝ}

/-- The average of a function `f n` with values in `[0, 1]` and of mean tending to `0`, over the
first `M` codewords, is at most `η` for all `M ≥ exp (n r)`, for all large `n`, almost surely. -/
theorem ae_eventually_forall_average_le {μ : (n : ℕ) → Measure (Fin n → ℝ)}
    (hcw : ∀ n k, Measurable (cw n k)) (hind : ∀ n, iIndepFun (cw n) prob)
    (hlaw : ∀ n k, prob.map (cw n k) = μ n) {f : (n : ℕ) → (Fin n → ℝ) → ℝ}
    (hf : ∀ n, Measurable (f n)) (hf0 : ∀ n x, 0 ≤ f n x) (hf1 : ∀ n x, f n x ≤ 1)
    (hlim : Tendsto (fun n ↦ ∫ x, f n x ∂μ n) atTop (𝓝 0)) {r η : ℝ} (hr : 0 < r) (hη : 0 < η) :
    ∀ᵐ ω ∂prob, ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, exp (n * r) ≤ M →
      ∑ m ∈ Finset.range M, f n (cw n m ω) ≤ η * M := by
  set s := η / 2 with hs
  have hs0 : 0 < s := by positivity
  set ρ := exp (-(2 * s ^ 2)) with hρ
  have hρ1 : ρ < 1 := exp_lt_one_iff.2 (by have := pow_pos hs0 2; linarith)
  have hρ0 : 0 < ρ := exp_pos _
  have hbound : ∀ n : ℕ, prob (⋃ M : ℕ, ⋃ (_ : exp (n * r) ≤ M),
      {ω | (∫ x, f n x ∂μ n + s) * M ≤ ∑ m ∈ Finset.range M, f n (cw n m ω)}) ≤
      ENNReal.ofReal ((1 - ρ)⁻¹ * (2 * s ^ 2)⁻¹ * exp (-(r * n))) := by
    intro n
    set M₀ := ⌈exp (n * r)⌉₊ with hM₀
    calc _ ≤ prob (⋃ j : ℕ, {ω | (∫ x, f n x ∂μ n + s) * (M₀ + j : ℕ) ≤
            ∑ m ∈ Finset.range (M₀ + j), f n (cw n m ω)}) := by
          refine measure_mono (Set.iUnion₂_subset fun M hM ω hω ↦ ?_)
          have h1 : M₀ ≤ M := Nat.ceil_le.2 hM
          refine Set.mem_iUnion.2 ⟨M - M₀, ?_⟩
          rw [Nat.add_sub_cancel' h1]
          exact hω
      _ ≤ ∑' j : ℕ, ENNReal.ofReal (ρ ^ M₀ * ρ ^ j) := by
          refine (measure_iUnion_le _).trans (tsum_le_tsum fun j ↦ ?_)
          refine (measure_sum_range_ge_le_exp (hcw n) (hind n) (hlaw n) (hf n) (hf0 n) (hf1 n)
            hs0.le (M₀ + j)).trans (le_of_eq ?_)
          rw [← pow_add, hρ, ← exp_natCast_mul]
          ring_nf
      _ = ENNReal.ofReal (ρ ^ M₀ * (1 - ρ)⁻¹) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity)
            ((summable_geometric_of_lt_one hρ0.le hρ1).mul_left _), tsum_mul_left,
            tsum_geometric_of_lt_one hρ0.le hρ1]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : 0 < 1 - ρ := by linarith
          have h2 : ρ ^ M₀ ≤ (2 * s ^ 2)⁻¹ * exp (-(r * n)) := by
            have h3 : exp (n * r) ≤ M₀ := Nat.le_ceil _
            rw [hρ, ← exp_natCast_mul]
            have h4 : 2 * s ^ 2 * exp (n * r) ≤ exp (2 * s ^ 2 * M₀) := by
              calc 2 * s ^ 2 * exp (n * r) ≤ 2 * s ^ 2 * M₀ := by gcongr
                _ ≤ 2 * s ^ 2 * M₀ + 1 := by linarith
                _ ≤ _ := add_one_le_exp _
            rw [show (M₀ : ℝ) * -(2 * s ^ 2) = -(2 * s ^ 2 * M₀) by ring, exp_neg,
              show -(r * (n : ℝ)) = -(n * r) by ring, exp_neg, ← mul_inv]
            exact inv_anti₀ (by positivity) h4
          calc ρ ^ M₀ * (1 - ρ)⁻¹ ≤ (2 * s ^ 2)⁻¹ * exp (-(r * n)) * (1 - ρ)⁻¹ := by gcongr
            _ = _ := by ring
  filter_upwards [ae_eventually_notMem_of_le_exp hr hbound] with ω hω
  filter_upwards [hω, hlim.eventually_lt_const hs0] with n hn hn' M hM
  simp only [Set.mem_iUnion, not_exists] at hn
  have h1 : ¬ ((∫ x, f n x ∂μ n + s) * M ≤ ∑ m ∈ Finset.range M, f n (cw n m ω)) := hn M hM
  rw [not_le] at h1
  refine h1.le.trans ?_
  gcongr
  linarith

/-- The probability, given the signal `x`, that the likelihood ratio meets `S`, as a function of
`x`: its mean is the joint probability. -/
private theorem integral_toReal_kernel {S : Set ((Fin n → ℝ) × (Fin n → ℝ))}
    (hS : MeasurableSet S) :
    Measurable (fun x ↦ (additiveNoiseKernel (whiteNoise n N) x (Prod.mk x ⁻¹' S)).toReal) ∧
      ∫ x, (additiveNoiseKernel (whiteNoise n N) x (Prod.mk x ⁻¹' S)).toReal ∂whiteNoise n P =
        ((whiteNoise n P ⊗ₘ additiveNoiseKernel (whiteNoise n N)) S).toReal := by
  have hm : Measurable fun x ↦ additiveNoiseKernel (whiteNoise n N) x (Prod.mk x ⁻¹' S) :=
    Kernel.measurable_kernel_prodMk_left hS
  refine ⟨hm.ennreal_toReal, ?_⟩
  rw [integral_toReal hm.aemeasurable (Eventually.of_forall fun x ↦ measure_lt_top _ _),
    Measure.compProd_apply hS]

private theorem tendsto_joint {δ : ℝ} (hδ : 0 < δ)
    {S : (n : ℕ) → Set ((Fin n → ℝ) × (Fin n → ℝ))}
    (h : ∀ n : ℕ, 0 < n → (whiteNoise n P ⊗ₘ additiveNoiseKernel (whiteNoise n N)) (S n) ≤
      ENNReal.ofReal (n * gaussianFourthMoment / (n * δ) ^ 2)) :
    Tendsto (fun n ↦ ((whiteNoise n P ⊗ₘ additiveNoiseKernel (whiteNoise n N)) (S n)).toReal)
      atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n ↦ ENNReal.toReal_nonneg) ?_
    (tendsto_natCast_mul_div_sq gaussianFourthMoment hδ)
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine ENNReal.toReal_le_of_le_ofReal ?_ (h n hn)
  have := gaussianFourthMoment_nonneg
  positivity

/-- **Random codes below the capacity**: with `⌈exp (n (c - δ))⌉` codewords drawn from white
Gaussian noise of power `P`, `c = (1/2) log ((P + N) / N)`, the frequency of errors of the minimum
distance decoder is at most `η` for all large `n`, almost surely. -/
theorem ae_eventually_random_error_le (hP : 0 ≤ P) (hN : 0 < N)
    (hcw : ∀ n k, Measurable (cw n k)) (hind : ∀ n, iIndepFun (cw n) prob)
    (hlaw : ∀ n k, prob.map (cw n k) = whiteNoise n P) {δ η : ℝ} (hδ : 0 < δ)
    (hδ' : δ < 1 / 2 * log ((P + N) / N)) (hη : 0 < η) :
    ∀ᵐ ω ∂prob, ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, M = ⌈exp (n * (1 / 2 * log ((P + N) / N) - δ))⌉₊ →
      (∑ m : Fin M, additiveNoiseKernel (whiteNoise n N) (cw n m ω)
        (nearestSet (fun k : Fin M ↦ cw n k ω) m)ᶜ) / M ≤ ENNReal.ofReal η := by
  set c := 1 / 2 * log ((P + N) / N) with hc
  set γ : ℕ → ℝ := fun n ↦ n * (c - δ / 2) with hγ
  set S : (n : ℕ) → Set ((Fin n → ℝ) × (Fin n → ℝ)) := fun n ↦ {z | whiteInfo P N z.1 z.2 ≤ γ n}
  have hS : ∀ n, MeasurableSet (S n) := fun n ↦
    measurableSet_le measurable_whiteInfo measurable_const
  set f : (n : ℕ) → (Fin n → ℝ) → ℝ := fun n x ↦
    (additiveNoiseKernel (whiteNoise n N) x (Prod.mk x ⁻¹' S n)).toReal with hf
  have hflim : Tendsto (fun n ↦ ∫ x, f n x ∂whiteNoise n P) atTop (𝓝 0) := by
    simp only [hf, (integral_toReal_kernel (hS _)).2]
    refine tendsto_joint (δ := δ / 2) (by positivity) fun n hn ↦ ?_
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h := whiteNoise_joint_le (n := n) hP hN (t := n * (δ / 2)) (by positivity)
    rwa [show (n : ℝ) / 2 * log ((P + N) / N) - n * (δ / 2) = γ n by simp only [hγ, hc]; ring] at h
  have h1 := ae_eventually_forall_average_le hcw hind hlaw
    (fun n ↦ (integral_toReal_kernel (N := N) (P := P) (hS n)).1)
    (fun n x ↦ ENNReal.toReal_nonneg)
    (fun n x ↦ ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))
    hflim (r := c - δ) (η := η / 2) (by linarith) (by positivity)
  -- the mean probability of a confusion with a codeword not sent
  set G : (n : ℕ) → ℕ → Ω → ℝ≥0∞ := fun n M ω ↦ ∑ m : Fin M, ∑ m' : Fin M, if m' = m then 0 else
    additiveNoiseKernel (whiteNoise n N) (cw n m ω) {y | γ n ≤ whiteInfo P N (cw n m' ω) y} with hG
  have hterm : ∀ n M (m m' : Fin M), Measurable fun ω ↦ if m' = m then (0 : ℝ≥0∞) else
      additiveNoiseKernel (whiteNoise n N) (cw n m ω)
        {y | γ n ≤ whiteInfo P N (cw n m' ω) y} := by
    intro n M m m'
    by_cases hmm : m' = m
    · simp [hmm]
    · simp only [hmm, ite_false]
      have h := (measurable_confusion (n := n) (P := P) (N := N) (γ n)).comp
        ((hcw n m).prodMk (hcw n m'))
      exact h
  have hGm : ∀ n M, Measurable (G n M) := fun n M ↦
    Finset.measurable_sum _ fun m _ ↦ Finset.measurable_sum _ fun m' _ ↦ hterm n M m m'
  have hGint : ∀ n M, ∫⁻ ω, G n M ω ∂prob ≤ M * (M * ENNReal.ofReal (exp (-γ n))) := by
    intro n M
    simp only [hG]
    rw [lintegral_finsetSum _ fun m _ ↦ Finset.measurable_sum _ fun m' _ ↦ hterm n M m m']
    calc _ ≤ ∑ _m : Fin M, ∑ _m' : Fin M, ENNReal.ofReal (exp (-γ n)) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          rw [lintegral_finsetSum _ fun m' _ ↦ hterm n M m m']
          refine Finset.sum_le_sum fun m' _ ↦ ?_
          by_cases hmm : m' = m
          · simp [hmm]
          · simp only [hmm, ite_false]
            exact lintegral_confusion_le hP hN (hcw n m) (hcw n m')
              ((hind n).indepFun fun h ↦ hmm (Fin.ext h.symm)) (hlaw n m) (hlaw n m') _
      _ = _ := by simp
  have hbound : ∀ n : ℕ, prob {ω | ENNReal.ofReal (η / 2) * (⌈exp (n * (c - δ))⌉₊ : ℝ≥0∞) ≤
      G n ⌈exp (n * (c - δ))⌉₊ ω} ≤ ENNReal.ofReal (2 / (η / 2) * exp (-(δ / 2 * n))) := by
    intro n
    set M := ⌈exp (n * (c - δ))⌉₊ with hM
    have hM0 : 0 < M := Nat.ceil_pos.2 (exp_pos _)
    have hMle : (M : ℝ) ≤ 2 * exp (n * (c - δ)) := by
      have h1 : (M : ℝ) < exp (n * (c - δ)) + 1 := Nat.ceil_lt_add_one (exp_pos _).le
      have h2 : 1 ≤ exp (n * (c - δ)) :=
        one_le_exp (mul_nonneg (Nat.cast_nonneg _) (by linarith))
      linarith
    have hMne : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast hM0.ne'
    have hηne : ENNReal.ofReal (η / 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    refine (meas_ge_le_lintegral_div (hGm n M).aemeasurable (mul_ne_zero hηne hMne)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _))).trans ?_
    calc _ ≤ (M * (M * ENNReal.ofReal (exp (-γ n)))) / (ENNReal.ofReal (η / 2) * M) := by
          gcongr; exact hGint n M
      _ = (M * ENNReal.ofReal (exp (-γ n))) / ENNReal.ofReal (η / 2) := by
          rw [mul_comm (ENNReal.ofReal (η / 2)),
            ENNReal.mul_div_mul_left _ _ hMne (ENNReal.natCast_ne_top _)]
      _ = ENNReal.ofReal (M * exp (-γ n) / (η / 2)) := by
          rw [ENNReal.ofReal_div_of_pos (y := η / 2) (by positivity),
            ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have : (M : ℝ) * exp (-γ n) ≤ 2 * exp (-(δ / 2 * n)) := by
            calc (M : ℝ) * exp (-γ n) ≤ 2 * exp (n * (c - δ)) * exp (-γ n) := by gcongr
              _ = _ := by
                rw [mul_assoc, ← exp_add]
                congr 2
                simp only [hγ]
                ring
          calc (M : ℝ) * exp (-γ n) / (η / 2) ≤ 2 * exp (-(δ / 2 * n)) / (η / 2) := by gcongr
            _ = _ := by ring
  filter_upwards [h1, ae_eventually_notMem_of_le_exp (by positivity : 0 < δ / 2) hbound]
    with ω h2 h3
  filter_upwards [h2, h3] with n h4 h5 M hM
  have h6 : G n M ω ≤ ENNReal.ofReal (η / 2) * M := by
    rw [hM]
    exact (not_le.1 h5).le
  have hM0 : 0 < M := hM ▸ Nat.ceil_pos.2 (exp_pos _)
  have h7 := h4 M (hM ▸ Nat.le_ceil _)
  have h8 : ∑ m : Fin M, additiveNoiseKernel (whiteNoise n N) (cw n m ω)
      (Prod.mk (cw n m ω) ⁻¹' S n) ≤ ENNReal.ofReal (η / 2) * M := by
    rw [← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_mul (by positivity)]
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h7)
    rw [← Fin.sum_univ_eq_sum_range (fun m ↦ f n (cw n m ω)),
      ENNReal.ofReal_sum_of_nonneg fun m _ ↦ ENNReal.toReal_nonneg]
    exact Finset.sum_congr rfl fun m _ ↦ (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  refine ENNReal.div_le_of_le_mul ?_
  calc _ ≤ ∑ m : Fin M, (additiveNoiseKernel (whiteNoise n N) (cw n m ω)
          (Prod.mk (cw n m ω) ⁻¹' S n) + ∑ m' : Fin M, if m' = m then 0 else
          additiveNoiseKernel (whiteNoise n N) (cw n m ω)
            {y | γ n ≤ whiteInfo P N (cw n m' ω) y}) :=
        Finset.sum_le_sum fun m _ ↦
          nearestSet_compl_le hN (fun k : Fin M ↦ cw n k ω) m (γ n) _
    _ ≤ ENNReal.ofReal (η / 2) * M + ENNReal.ofReal (η / 2) * M := by
        rw [Finset.sum_add_distrib]
        exact add_le_add h8 h6
    _ = ENNReal.ofReal η * M := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- **Random codes above the capacity**: for all large `n`, almost surely, all the codes made of the
first `M ≥ exp (n (c + δ))` codewords drawn from white Gaussian noise of power `P`,
`c = (1/2) log ((P + N) / N)`, have a frequency of errors at least `1 - η` with the minimum distance
decoder. -/
theorem ae_eventually_forall_le_random_error (hP : 0 ≤ P) (hN : 0 < N)
    (hcw : ∀ n k, Measurable (cw n k)) (hind : ∀ n, iIndepFun (cw n) prob)
    (hlaw : ∀ n k, prob.map (cw n k) = whiteNoise n P) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᵐ ω ∂prob, ∀ᶠ n : ℕ in atTop, ∀ M : ℕ,
      exp (n * (1 / 2 * log ((P + N) / N) + δ)) ≤ M →
      ENNReal.ofReal (1 - η) ≤ (∑ m : Fin M, additiveNoiseKernel (whiteNoise n N) (cw n m ω)
        (nearestSet (fun k : Fin M ↦ cw n k ω) m)ᶜ) / M := by
  set c := 1 / 2 * log ((P + N) / N) with hc
  have hc0 : 0 ≤ c := by
    refine mul_nonneg (by norm_num) (log_nonneg ?_)
    rw [le_div_iff₀ hN]; linarith
  set γ : ℕ → ℝ := fun n ↦ n * (c + δ / 2) with hγ
  set S : (n : ℕ) → Set ((Fin n → ℝ) × (Fin n → ℝ)) := fun n ↦ {z | γ n ≤ whiteInfo P N z.1 z.2}
  have hS : ∀ n, MeasurableSet (S n) := fun n ↦
    measurableSet_le measurable_const measurable_whiteInfo
  set f : (n : ℕ) → (Fin n → ℝ) → ℝ := fun n x ↦
    (additiveNoiseKernel (whiteNoise n N) x (Prod.mk x ⁻¹' S n)).toReal with hf
  have hflim : Tendsto (fun n ↦ ∫ x, f n x ∂whiteNoise n P) atTop (𝓝 0) := by
    simp only [hf, (integral_toReal_kernel (hS _)).2]
    refine tendsto_joint (δ := δ / 2) (by positivity) fun n hn ↦ ?_
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h := whiteNoise_joint_ge_le (n := n) hP hN (t := n * (δ / 2)) (by positivity)
    rwa [show (n : ℝ) / 2 * log ((P + N) / N) + n * (δ / 2) = γ n by simp only [hγ, hc]; ring] at h
  have h1 := ae_eventually_forall_average_le hcw hind hlaw
    (fun n ↦ (integral_toReal_kernel (N := N) (P := P) (hS n)).1)
    (fun n x ↦ ENNReal.toReal_nonneg)
    (fun n x ↦ ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))
    hflim (r := c + δ) (η := η / 2) (by linarith) (by positivity)
  have h2 : Tendsto (fun n : ℕ ↦ exp (-(δ / 2 * n))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
  filter_upwards [h1] with ω h3
  filter_upwards [h3, h2.eventually_lt_const (by positivity : 0 < η / 2)] with n h4 h5 M hM
  have hM0' : (0 : ℝ) < M := (exp_pos _).trans_le hM
  have hM0 : 0 < M := by exact_mod_cast hM0'
  have h7 := h4 M hM
  set D := nearestSet (fun k : Fin M ↦ cw n k ω) with hD
  have h8 : ∑ m : Fin M, additiveNoiseKernel (whiteNoise n N) (cw n m ω) (D m) ≤
      ENNReal.ofReal (η * M) := by
    refine (whiteNoise_sum_correct_le hP hN (fun k : Fin M ↦ cw n k ω)
      (measurableSet_nearestSet _) (pairwise_disjoint_nearestSet _) (γ n)).trans ?_
    have h9 : ∑ m : Fin M, additiveNoiseKernel (whiteNoise n N) (cw n m ω)
        {y | γ n ≤ whiteInfo P N (cw n m ω) y} ≤ ENNReal.ofReal (η / 2 * M) := by
      refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h7)
      rw [← Fin.sum_univ_eq_sum_range (fun m ↦ f n (cw n m ω)),
        ENNReal.ofReal_sum_of_nonneg fun m _ ↦ ENNReal.toReal_nonneg]
      exact Finset.sum_congr rfl fun m _ ↦ (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    have h10 : exp (γ n) ≤ η / 2 * M := by
      calc exp (γ n) = exp (-(δ / 2 * n)) * exp (n * (c + δ)) := by
            rw [← exp_add]; congr 1; simp only [hγ]; ring
        _ ≤ η / 2 * M := by gcongr
    calc _ ≤ ENNReal.ofReal (η / 2 * M) + ENNReal.ofReal (η / 2 * M) :=
          add_le_add h9 (ENNReal.ofReal_le_ofReal h10)
      _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  exact ofReal_one_sub_le_error_of_sum_correct_le (additiveNoiseKernel (whiteNoise n N)) hM0
    (c := fun k : Fin M ↦ cw n k ω) (measurableSet_nearestSet _) hη.le h8

end Random

end InformationTheory
