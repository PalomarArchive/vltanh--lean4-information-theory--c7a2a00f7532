module

public import ConstrainedChannels.Defs
public import InformationTheory.Constrained.MaxEntropy
public import MarkovChains.Stationary.Basic

/-!
# Solution: noiseless channels with constraints

The statements of `palomar/ConstrainedChannels/Challenge.lean`, word for word, proved from the
library. The definitions of the Challenge are in `palomar/ConstrainedChannels/Defs.lean`, and are
related to those of the library in the first section.
-/

@[expose] public section

open Filter Topology

namespace ConstrainedChannels.Channel

/-! ### The definitions of the Challenge and those of the library -/

variable {Q A : Type*} (ch : Channel Q A)

/-- The channel as a channel of the library. -/
def toLib : InformationTheory.ConstrainedChannel Q A := ⟨ch.dur, ch.dur_pos, ch.next⟩

theorem run_eq (i : Q) (w : List A) : ch.run i w = ch.toLib.runFrom i w := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih =>
    simp only [run, List.foldlM_cons] at ih ⊢
    simp only [InformationTheory.ConstrainedChannel.runFrom, ← ih]
    rfl

theorem signalsFrom_eq (i : Q) (T : ℝ) :
    ch.signalsFrom i T = {w | ch.toLib.IsAllowedFrom i w ∧ ch.toLib.duration w ≤ T} := by
  simp only [signalsFrom, run_eq]
  rfl

theorem signals_eq (T : ℝ) :
    ch.signals T = {w | ch.toLib.IsAllowed w ∧ ch.toLib.duration w ≤ T} := by
  ext w
  simp only [signals, signalsFrom_eq, Set.mem_iUnion, Set.mem_ofPred_eq,
    InformationTheory.ConstrainedChannel.IsAllowed]
  exact ⟨fun ⟨i, h, h'⟩ ↦ ⟨⟨i, h⟩, h'⟩, fun ⟨⟨i, h⟩, h'⟩ ↦ ⟨i, h, h'⟩⟩

theorem hasCapacity_iff (C : ℝ) : ch.HasCapacity C ↔ ch.toLib.HasCapacity C := by
  simp only [HasCapacity, signals_eq]
  rfl

theorem hasCycle_iff : ch.HasCycle ↔ ch.toLib.HasCycle := by
  simp only [HasCycle, run_eq]
  rfl

theorem isStronglyConnected_iff : ch.IsStronglyConnected ↔ ch.toLib.IsStronglyConnected := by
  simp only [IsStronglyConnected, run_eq]
  rfl

variable [Fintype Q] [Fintype A]

theorem entropyPerTime_eq (p : Q → A → ℝ) (P : Q → ℝ) :
    ch.entropyPerTime p P = ch.toLib.entropyPerTime p P := rfl

variable [DecidableEq Q]

theorem isSource_iff (p : Q → A → ℝ) (P : Q → ℝ) :
    ch.IsSource p P ↔ ch.toLib.IsLineProb p ∧
      MarkovChain.IsStationary (ch.toLib.lineStateMatrix p) P := by
  have h : (∀ j, ∑ i, ∑ a with ch.next i a = some j, P i * p i a = P j) ↔
      Matrix.vecMul P (ch.toLib.lineStateMatrix p) = P := by
    rw [funext_iff]
    simp only [Matrix.vecMul, dotProduct, InformationTheory.ConstrainedChannel.lineStateMatrix,
      Finset.mul_sum]
    rfl
  exact ⟨fun hs ↦ ⟨⟨hs.nonneg, hs.eq_zero, hs.sum_eq_one⟩, hs.law_nonneg, hs.law_sum_eq_one,
    h.1 hs.stationary⟩, fun hs ↦ ⟨hs.1.1, hs.1.2.1, hs.1.2.2, hs.2.1, hs.2.2.1, h.2 hs.2.2.2⟩⟩

theorem sum_mul_eq_mulVec (W : ℝ) (B : Q → ℝ) (i : Q) :
    ∑ a, ∑ j with ch.toLib.next i a = some j, B j * W ^ (-ch.toLib.dur a) =
      (ch.durationMatrix W).mulVec B i := by
  rw [← ch.toLib.sum_durationMatrix_mul]
  rfl

theorem sum_mul_eq_vecMul (W : ℝ) (γ : Q → ℝ) (j : Q) :
    ∑ i, ∑ a with ch.toLib.next i a = some j, γ i * W ^ (-ch.toLib.dur a) =
      Matrix.vecMul γ (ch.durationMatrix W) j := by
  rw [← ch.toLib.sum_mul_durationMatrix]
  rfl

end ConstrainedChannels.Channel

namespace ConstrainedChannelsChallenge

open ConstrainedChannels
open scoped Matrix

/-! ### The theorems -/

theorem finite_signals {Q A : Type*} [Finite A] (ch : Channel Q A) (T : ℝ) :
    (ch.signals T).Finite := by
  rw [ch.signals_eq]
  exact (ch.toLib.finite_setOf_duration_le T).subset fun w hw ↦ hw.2

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] [Fintype A]

theorem exists_hasCapacity (ch : Channel Q A) : ∃ C, 0 ≤ C ∧ ch.HasCapacity C := by
  obtain ⟨C, hC⟩ := ch.toLib.exists_hasCapacity
  exact ⟨C, hC.nonneg, (ch.hasCapacity_iff C).2 hC⟩

theorem hasCapacity_log_isGreatest (ch : Channel Q A) (hcyc : ch.HasCycle) :
    ∃ W : ℝ, 1 ≤ W ∧ IsGreatest {x : ℝ | 0 < x ∧ (ch.durationMatrix x - 1).det = 0} W ∧
      ch.HasCapacity (Real.log W) := by
  obtain ⟨W, hW, h1⟩ := ch.toLib.exists_isGreatest_det (ch.hasCycle_iff.1 hcyc)
  exact ⟨W, h1, hW, (ch.hasCapacity_iff _).2
    (ch.toLib.hasCapacity_log (ch.hasCycle_iff.1 hcyc) hW)⟩

theorem hasCapacity_zero (ch : Channel Q A) (hcyc : ¬ ch.HasCycle) : ch.HasCapacity 0 := by
  obtain ⟨C, hC⟩ := ch.toLib.exists_hasCapacity
  rcases hC.nonneg.eq_or_lt with h | h
  · rw [ch.hasCapacity_iff, h]
    exact hC
  · exact absurd (ch.hasCycle_iff.2 (hC.hasCycle h)) hcyc

theorem tendsto_log_ncard_signalsFrom (ch : Channel Q A) {C : ℝ} (hC : ch.HasCapacity C) {i : Q}
    (hi : ∀ j, ∃ w, ch.run i w = some j) :
    Tendsto (fun T : ℝ ↦ Real.log (ch.signalsFrom i T).ncard / T) atTop (𝓝 C) := by
  by_cases hcyc : ch.HasCycle
  · have hC' := (ch.hasCapacity_iff C).1 hC
    have hcyc' := ch.hasCycle_iff.1 hcyc
    have h := ch.toLib.tendsto_log_numSignalsFrom hcyc' (hC'.isGreatest_exp hcyc') (q := i)
      (by simpa only [ch.run_eq] using hi)
    simp only [ch.signalsFrom_eq]
    rwa [Real.log_exp] at h
  · obtain rfl : C = 0 := tendsto_nhds_unique hC (hasCapacity_zero ch hcyc)
    refine squeeze_zero' ?_ ?_ hC
    · filter_upwards [eventually_ge_atTop 0] with T hT
      exact div_nonneg (Real.log_natCast_nonneg _) hT
    · filter_upwards [eventually_ge_atTop 0] with T hT
      have hfin : (ch.signalsFrom i T).Finite :=
        (finite_signals ch T).subset (Set.subset_iUnion (fun i ↦ ch.signalsFrom i T) i)
      have hne : (ch.signalsFrom i T).Nonempty :=
        ⟨[], by simp [Channel.run], by simpa [Channel.duration] using hT⟩
      have hpos := (Set.ncard_pos hfin).2 hne
      gcongr
      · exact finite_signals ch T
      · exact Set.subset_iUnion (fun i ↦ ch.signalsFrom i T) i

theorem hasCapacity_unconstrained {Q A : Type*} [Nonempty Q] [Fintype A] (ch : Channel Q A)
    (hch : ∀ i a, ch.next i a ≠ none) {X : ℝ} (hX : 0 < X) (hsum : ∑ a, X ^ (-ch.dur a) = 1) :
    ch.HasCapacity (Real.log X) := by
  have hA : Nonempty A := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hsum
  have hrun (w : List A) : ∀ i, (ch.run i w).isSome := by
    induction w with
    | nil => exact fun i ↦ rfl
    | cons a w ih =>
      intro i
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hch i a)
      simpa [Channel.run, hj] using ih j
  -- The channel has the same signals as the one with a single state.
  let u : Channel Unit A := ⟨ch.dur, ch.dur_pos, fun _ _ ↦ some ()⟩
  have hrun' (w : List A) : u.run () w = some () := by
    induction w with
    | nil => rfl
    | cons a w ih => simpa [Channel.run, u] using ih
  have hsig (T : ℝ) : ch.signals T = u.signals T := by
    ext w
    simp [Channel.signals, Channel.signalsFrom, hrun, hrun', Channel.duration, u]
  have hu : u.HasCapacity (Real.log X) := by
    have hcyc : u.HasCycle := ⟨(), [Classical.arbitrary A], by simp, hrun' _⟩
    obtain ⟨W, -, hW, hC⟩ := hasCapacity_log_isGreatest u hcyc
    have hdet (x : ℝ) : (u.durationMatrix x - 1).det = 0 ↔ ∑ a, x ^ (-ch.dur a) = 1 := by
      simp [Channel.durationMatrix, u, sub_eq_zero]
    have hlt {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
        ∑ a, y ^ (-ch.dur a) < ∑ a, x ^ (-ch.dur a) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ ↦
        Real.rpow_lt_rpow_of_neg hx hxy (neg_neg_of_pos (ch.dur_pos a))
    have h1 := (hdet W).1 hW.1.2
    rcases lt_trichotomy W X with h | h | h
    · exact absurd (hlt hW.1.1 h) (by rw [h1, hsum]; exact lt_irrefl _)
    · rwa [← h]
    · exact absurd (hlt hX h) (by rw [h1, hsum]; exact lt_irrefl _)
  simpa only [Channel.HasCapacity, hsig] using hu

theorem hasCapacity_goldenRatio (ch : Channel Bool Bool) (hdur : ∀ a, ch.dur a = 1)
    (h0 : ∀ i, ch.next i false = some false) (h1 : ch.next false true = some true)
    (h11 : ch.next true true = none) : ch.HasCapacity (Real.log Real.goldenRatio) := by
  have hcyc : ch.HasCycle := ⟨false, [false], by simp, by simp [Channel.run, h0]⟩
  obtain ⟨W, h1W, hW, hC⟩ := hasCapacity_log_isGreatest ch hcyc
  have hW0 : 0 < W := hW.1.1
  have hdet := hW.1.2
  have hff : ch.durationMatrix W false false = W⁻¹ := by
    simp [Channel.durationMatrix, Finset.sum_filter, h0, h1, hdur, Real.rpow_neg_one,
      -Finset.sum_const]
  have hft : ch.durationMatrix W false true = W⁻¹ := by
    simp [Channel.durationMatrix, Finset.sum_filter, h0, h1, hdur, Real.rpow_neg_one,
      -Finset.sum_const]
  have htf : ch.durationMatrix W true false = W⁻¹ := by
    simp [Channel.durationMatrix, Finset.sum_filter, h0, h11, hdur, Real.rpow_neg_one,
      -Finset.sum_const]
  have htt : ch.durationMatrix W true true = 0 := by
    simp [Channel.durationMatrix, Finset.sum_filter, h0, h11]
  have hsq : W ^ 2 = W + 1 := by
    rw [← Matrix.det_submatrix_equiv_self finTwoEquiv, Matrix.det_fin_two] at hdet
    simp [finTwoEquiv, hff, hft, htf, htt] at hdet
    field_simp at hdet
    linarith
  have hmul : (W - Real.goldenRatio) * (W - Real.goldenConj) = 0 := by
    linear_combination hsq - W * Real.goldenRatio_add_goldenConj +
      Real.goldenRatio_mul_goldenConj
  rcases mul_eq_zero.1 hmul with h | h
  · rwa [← sub_eq_zero.1 h]
  · linarith [Real.goldenConj_neg]

theorem isGreatest_entropyPerTime (ch : Channel Q A) [Nonempty Q]
    (hout : ∀ i, ∃ a, ch.next i a ≠ none) {C : ℝ} (hC : ch.HasCapacity C) :
    IsGreatest {h : ℝ | ∃ p P, ch.IsSource p P ∧ ch.entropyPerTime p P = h} C := by
  have h := ch.toLib.isGreatest_entropyPerTime ((ch.hasCapacity_iff C).1 hC)
    fun i ↦ (hout i).imp fun _ ↦ Option.isSome_iff_ne_none.2
  convert h using 1
  ext x
  simp only [ch.isSource_iff, Set.mem_ofPred_eq, and_assoc, ch.entropyPerTime_eq, eq_comm (a := x)]

theorem exists_pos_eigenvectors (ch : Channel Q A) [Nonempty Q] (hsc : ch.IsStronglyConnected)
    {W : ℝ} (hW : 0 < W) (hC : ch.HasCapacity (Real.log W)) :
    ∃ B γ : Q → ℝ, (∀ i, 0 < B i) ∧ (∀ i, 0 < γ i) ∧ ch.durationMatrix W *ᵥ B = B ∧
      γ ᵥ* ch.durationMatrix W = γ ∧ ∑ i, B i * γ i = 1 := by
  have hsc' := ch.isStronglyConnected_iff.1 hsc
  have hC' := (ch.hasCapacity_iff _).1 hC
  obtain ⟨B, hB, hBW⟩ := ch.toLib.exists_pos_maxEntropicVector hsc' hC'
  obtain ⟨γ, hγ, hγW⟩ := ch.toLib.exists_pos_maxEntropicCovector hsc' hC'
  simp only [Real.exp_log hW, ch.sum_mul_eq_mulVec] at hBW
  simp only [Real.exp_log hW, ch.sum_mul_eq_vecMul] at hγW
  have hs : 0 < ∑ i, B i * γ i :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hB i) (hγ i)) Finset.univ_nonempty
  refine ⟨(∑ i, B i * γ i)⁻¹ • B, γ, fun i ↦ mul_pos (inv_pos.2 hs) (hB i), hγ, ?_,
    (funext hγW).symm, ?_⟩
  · rw [Matrix.mulVec_smul, ← funext hBW]
  · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hs.ne'

/-- If the matrix `D(W)` of a strongly connected graph has positive right and left eigenvectors for
the eigenvalue one, the capacity is `log W`. -/
theorem hasCapacity_log_of_eigenvectors (ch : Channel Q A) (hsc : ch.IsStronglyConnected)
    {W : ℝ} (hW : 0 < W) {B γ : Q → ℝ} (hB : ∀ i, 0 < B i) (hγ : ∀ i, 0 < γ i)
    (hBW : ch.durationMatrix W *ᵥ B = B) (hγW : γ ᵥ* ch.durationMatrix W = γ)
    (hBγ : ∑ i, B i * γ i = 1) : ch.HasCapacity (Real.log W) := by
  have hQ : Nonempty Q := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hBγ
  obtain ⟨C, hC⟩ := ch.toLib.exists_hasCapacity
  obtain ⟨B', γ', hB', hγ', hBC, hγC, -⟩ := exists_pos_eigenvectors ch hsc (Real.exp_pos C)
    (by rw [Real.log_exp]; exact (ch.hasCapacity_iff C).2 hC)
  -- The entries of `D(x)` decrease strictly in `x`, so that `D(x)` has the eigenvalue one, with a
  -- positive left and a positive right eigenvector, for one `x` at most.
  have key {x y : ℝ} (hx : 0 < x) (hxy : x < y) {g b : Q → ℝ} (hg : ∀ i, 0 < g i)
      (hb : ∀ i, 0 < b i) (hgx : g ᵥ* ch.durationMatrix x = g)
      (hby : ch.durationMatrix y *ᵥ b = b) : False := by
    have hle (i j : Q) : ch.durationMatrix y i j ≤ ch.durationMatrix x i j :=
      Finset.sum_le_sum fun a _ ↦ Real.rpow_le_rpow_of_nonpos hx hxy.le
        (neg_nonpos.2 (ch.dur_pos a).le)
    obtain ⟨i₀⟩ := hQ
    obtain ⟨j₀, hj₀⟩ : ∃ j, ch.durationMatrix y i₀ j ≠ 0 := by
      by_contra! h
      have := congrFun hby i₀
      simp only [Matrix.mulVec, dotProduct, h, zero_mul, Finset.sum_const_zero] at this
      exact (hb i₀).ne this
    have hlt : ch.durationMatrix y i₀ j₀ < ch.durationMatrix x i₀ j₀ :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_of_sum_ne_zero hj₀) fun a _ ↦
        Real.rpow_lt_rpow_of_neg hx hxy (neg_neg_of_pos (ch.dur_pos a))
    have h1 : g ⬝ᵥ (ch.durationMatrix x *ᵥ b) = g ⬝ᵥ (ch.durationMatrix y *ᵥ b) := by
      rw [Matrix.dotProduct_mulVec, hgx, hby]
    refine h1.not_gt ?_
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ _, ?_⟩
    · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (hle i j) (hb j).le) (hg i).le
    · exact mul_lt_mul_of_pos_left (Finset.sum_lt_sum (fun j _ ↦
        mul_le_mul_of_nonneg_right (hle i₀ j) (hb j).le) ⟨j₀, Finset.mem_univ _,
          mul_lt_mul_of_pos_right hlt (hb j₀)⟩) (hg i₀)
  rw [ch.hasCapacity_iff]
  rcases lt_trichotomy W (Real.exp C) with h | h | h
  · exact (key hW h hγ hB' hγW hBC).elim
  · rwa [h, Real.log_exp]
  · exact (key (Real.exp_pos C) h hγ' hB hγC hBW).elim

theorem maximal_source_unique (ch : Channel Q A) (hsc : ch.IsStronglyConnected)
    {W : ℝ} (hW : 0 < W) {B γ : Q → ℝ} (hB : ∀ i, 0 < B i) (hγ : ∀ i, 0 < γ i)
    (hBW : ch.durationMatrix W *ᵥ B = B) (hγW : γ ᵥ* ch.durationMatrix W = γ)
    (hBγ : ∑ i, B i * γ i = 1) :
    ch.HasCapacity (Real.log W) ∧
      ∃ p : Q → A → ℝ, (∀ i a j, ch.next i a = some j → p i a = W ^ (-ch.dur a) * B j / B i) ∧
        ch.IsSource p (fun i ↦ B i * γ i) ∧
        ch.entropyPerTime p (fun i ↦ B i * γ i) = Real.log W ∧
        ∀ p' P', ch.IsSource p' P' → ch.entropyPerTime p' P' = Real.log W →
          p' = p ∧ P' = fun i ↦ B i * γ i := by
  have hsc' := ch.isStronglyConnected_iff.1 hsc
  have hBeq (i : Q) : B i = ∑ a, ∑ j with ch.toLib.next i a = some j,
      B j * Real.exp (Real.log W) ^ (-ch.toLib.dur a) := by
    rw [Real.exp_log hW, ch.sum_mul_eq_mulVec, hBW]
  have hγeq (j : Q) : γ j = ∑ i, ∑ a with ch.toLib.next i a = some j,
      γ i * Real.exp (Real.log W) ^ (-ch.toLib.dur a) := by
    rw [Real.exp_log hW, ch.sum_mul_eq_vecMul, hγW]
  have hline := ch.toLib.isLineProb_maxEntropicProb hB hBeq
  have hst := ch.toLib.isStationary_maxEntropicProb hB hγ hγeq hBγ
  have hform {i j : Q} {a : A} (h : ch.next i a = some j) :
      ch.toLib.maxEntropicProb (Real.exp (Real.log W)) B i a = W ^ (-ch.dur a) * B j / B i := by
    rw [Real.exp_log hW, ch.toLib.maxEntropicProb_of_eq_some h, mul_comm, mul_div_assoc]
    rfl
  refine ⟨hasCapacity_log_of_eigenvectors ch hsc hW hB hγ hBW hγW hBγ,
    ch.toLib.maxEntropicProb (Real.exp (Real.log W)) B, fun i a j h ↦ hform h,
    (ch.isSource_iff _ _).2 ⟨hline, hst⟩, ch.toLib.entropyPerTime_maxEntropicProb hB hBeq hst,
    fun p' P' hs h ↦ ?_⟩
  obtain ⟨hp', hP'⟩ := (ch.isSource_iff _ _).1 hs
  obtain rfl := ch.toLib.eq_maxEntropicProb_of_entropyPerTime_eq hsc' hB hBeq hp' hP' h
  -- The chain of the states is irreducible: its matrix is similar to `D(W)` by a diagonal matrix.
  set M := ch.toLib.lineStateMatrix (ch.toLib.maxEntropicProb (Real.exp (Real.log W)) B) with hM
  have hMD (i j : Q) : M i j = B j / B i * ch.durationMatrix W i j := by
    simp only [hM, InformationTheory.ConstrainedChannel.lineStateMatrix, Channel.durationMatrix,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [hform (Finset.mem_filter.1 ha).2]
    ring
  have hpow (k : ℕ) : ∀ i j, (M ^ k) i j = B j / B i * (ch.durationMatrix W ^ k) i j := by
    induction k with
    | zero =>
      intro i j
      rcases eq_or_ne i j with rfl | hij
      · simp [(hB i).ne']
      · simp [hij]
    | succ k ih =>
      intro i j
      simp only [pow_succ, Matrix.mul_apply, ih, hMD, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      field_simp [(hB l).ne', (hB i).ne']
  have hsum := (ch.toLib.lineSource hline).stateMatrix_mem_rowStochastic
  rw [ch.toLib.lineSource_stateMatrix hline] at hsum
  refine ⟨rfl, hP'.eq_of_isIrreducible hsum ?_ hst⟩
  have hirr := (ch.toLib.isStronglyConnected_iff_isIrreducible hW).1 hsc'
  rw [Matrix.isIrreducible_iff_exists_pow_pos (Matrix.mem_rowStochastic_iff_sum.1 hsum).1]
  intro i j
  obtain ⟨k, hk, hpos⟩ :=
    (Matrix.isIrreducible_iff_exists_pow_pos (ch.toLib.durationMatrix_nonneg hW.le)).1 hirr i j
  exact ⟨k, hk, by rw [hpow]; exact mul_pos (div_pos (hB j) (hB i)) hpos⟩

end ConstrainedChannelsChallenge
