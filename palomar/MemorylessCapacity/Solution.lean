module

public import MemorylessCapacity.Defs
public import InformationTheory.Channels.Memoryless

/-!
# Solution: the capacity of a memoryless channel

The statements of `palomar/MemorylessCapacity/Challenge.lean`, word for word, proved from the
library. The definitions of the Challenge are in `palomar/MemorylessCapacity/Defs.lean`, and are
related to those of the library in the first section.
-/

@[expose] public section

open Filter Topology
open scoped Matrix

namespace MemorylessCapacity

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-! ### The definitions of the Challenge and those of the library -/

/-- The channel as a channel of the library. -/
def IsChannel.toLib {W : Matrix X Y ℝ} (hW : IsChannel W) :
    InformationTheory.MemorylessChannel X Y :=
  ⟨W, fun x ↦ (hW x).1, fun x ↦ (hW x).2⟩

theorem IsLaw.nonempty {p : X → ℝ} (hp : IsLaw p) : Nonempty X := by
  by_contra h
  rw [not_nonempty_iff] at h
  simpa using hp.2

theorem IsChannel.vecMul_nonneg {W : Matrix X Y ℝ} (hW : IsChannel W) {P : X → ℝ} (hP : IsLaw P)
    (y : Y) : 0 ≤ (P ᵥ* W) y :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (hP.1 x) ((hW x).1 y)

/-- An output that an input of positive probability reaches has positive probability. -/
theorem IsChannel.vecMul_pos {W : Matrix X Y ℝ} (hW : IsChannel W) {P : X → ℝ} (hP : IsLaw P)
    {x : X} {y : Y} (h : P x * W x y ≠ 0) : 0 < (P ᵥ* W) y :=
  Finset.sum_pos' (fun x _ ↦ mul_nonneg (hP.1 x) ((hW x).1 y))
    ⟨x, Finset.mem_univ _, lt_of_le_of_ne (mul_nonneg (hP.1 x) ((hW x).1 y)) h.symm⟩

theorem mutualInfo_eq_sum_sub {W : Matrix X Y ℝ} (hW : IsChannel W) {P : X → ℝ} (hP : IsLaw P) :
    mutualInfo P W = ∑ x, ∑ y, P x * W x y * Real.log (W x y) -
      ∑ x, ∑ y, P x * W x y * Real.log ((P ᵥ* W) y) := by
  simp only [mutualInfo, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases h : P x * W x y = 0
  · simp [h]
  · rw [Real.log_div (right_ne_zero_of_mul h) (hW.vecMul_pos hP h).ne', mul_sub]

theorem mutualInfo_eq_toLib {W : Matrix X Y ℝ} (hW : IsChannel W) {P : X → ℝ} (hP : IsLaw P) :
    mutualInfo P W = hW.toLib.mutualInfoOf P := by
  rw [mutualInfo_eq_sum_sub hW hP, hW.toLib.mutualInfoOf_eq hP]
  rfl

theorem inputRates_eq {W : Matrix X Y ℝ} (hW : IsChannel W) :
    hW.toLib.inputRates = {r | ∃ P, IsLaw P ∧ mutualInfo P W = r} := by
  ext r
  constructor
  · rintro ⟨P, h0, h1, rfl⟩
    exact ⟨P, ⟨h0, h1⟩, mutualInfo_eq_toLib hW ⟨h0, h1⟩⟩
  · rintro ⟨P, hP, rfl⟩
    exact ⟨P, hP.1, hP.2, mutualInfo_eq_toLib hW hP⟩

theorem isGreatest_toLib [Nonempty X] {W : Matrix X Y ℝ} (hW : IsChannel W) :
    IsGreatest hW.toLib.inputRates (capacity W) := by
  obtain ⟨C, hC⟩ := hW.toLib.exists_isGreatest_inputRates
  have h : capacity W = C := by
    rw [capacity, ← inputRates_eq hW]
    exact hC.csSup_eq
  rwa [h]

theorem isGreatest_toLib_iff [Nonempty X] {W : Matrix X Y ℝ} (hW : IsChannel W) {C : ℝ} :
    IsGreatest hW.toLib.inputRates C ↔ capacity W = C :=
  ⟨fun h ↦ (isGreatest_toLib hW).unique h, fun h ↦ h ▸ isGreatest_toLib hW⟩

omit [Fintype X] in
theorem IsChannel.block {W : Matrix X Y ℝ} (hW : IsChannel W) (n : ℕ) :
    IsChannel (MemorylessCapacity.block W n) := fun x ↦
  ⟨(hW.toLib.blockChannel n).prob_nonneg x, (hW.toLib.blockChannel n).sum_prob x⟩

/-! ### Block diagonal channels -/

section BlockDiagonal

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X Y : ι → Type*} [∀ i, Fintype (X i)]
  [∀ i, Fintype (Y i)] {W : ∀ i, Matrix (X i) (Y i) ℝ}

omit [DecidableEq ι] in
/-- A sum over all the inputs, for a function that vanishes outside the group `n`. -/
theorem sum_sigma_eq_of_eq_zero (n : ι) (f : (Σ i, X i) → ℝ) (hf : ∀ x, x.1 ≠ n → f x = 0) :
    ∑ x, f x = ∑ x : X n, f ⟨n, x⟩ := by
  rw [Fintype.sum_sigma]
  exact Fintype.sum_eq_single n fun i hi ↦ Finset.sum_eq_zero fun x _ ↦ hf _ hi

omit [∀ i, Fintype (X i)] in
theorem isChannel_blockDiagonal' (hW : ∀ i, IsChannel (W i)) :
    IsChannel (Matrix.blockDiagonal' W) := by
  rintro ⟨i, x⟩
  constructor
  · rintro ⟨j, y⟩
    by_cases h : i = j
    · subst h
      rw [Matrix.blockDiagonal'_apply_eq]
      exact (hW i x).1 y
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h]
  · rw [sum_sigma_eq_of_eq_zero i _ fun y hy ↦ Matrix.blockDiagonal'_apply_ne W x y.2 (Ne.symm hy)]
    simp only [Matrix.blockDiagonal'_apply_eq]
    exact (hW i x).2

/-- For an input in the group `n`, the mutual information is that of the channel `W n`. -/
theorem mutualInfo_blockDiagonal' (n : ι) (P : (Σ i, X i) → ℝ) (hP : ∀ x, x.1 ≠ n → P x = 0) :
    mutualInfo P (Matrix.blockDiagonal' W) = mutualInfo (fun x ↦ P ⟨n, x⟩) (W n) := by
  have hout (y : Y n) : (P ᵥ* Matrix.blockDiagonal' W) ⟨n, y⟩ = ((fun x ↦ P ⟨n, x⟩) ᵥ* W n) y := by
    simp only [Matrix.vecMul, dotProduct]
    rw [sum_sigma_eq_of_eq_zero n _ fun x hx ↦ by rw [hP x hx, zero_mul]]
    simp only [Matrix.blockDiagonal'_apply_eq]
  rw [mutualInfo, sum_sigma_eq_of_eq_zero n _ fun x hx ↦ by simp [hP x hx], mutualInfo]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [sum_sigma_eq_of_eq_zero n _ fun y hy ↦ by
    simp [Matrix.blockDiagonal'_apply_ne W x y.2 (Ne.symm hy)]]
  simp only [Matrix.blockDiagonal'_apply_eq, hout]

end BlockDiagonal

/-! ### Codes -/

omit [Fintype X] in
/-- The average probability of error in terms of the probability of a correct decoding. -/
theorem sum_errorProb_eq {W : Matrix X Y ℝ} (hW : IsChannel W) {M : ℕ} (c : Fin M → X)
    (g : Y → Fin M) : ∑ m, errorProb W c g m = M - ∑ y, W (c (g y)) y := by
  have h (m : Fin M) : errorProb W c g m = 1 - ∑ y with g y = m, W (c (g y)) y := by
    rw [← (hW (c m)).2, ← Finset.sum_filter_not_add_sum_filter _ fun y ↦ g y = m, errorProb,
      add_sub_assoc, left_eq_add, sub_eq_zero]
    exact Finset.sum_congr rfl fun y hy ↦ by rw [(Finset.mem_filter.1 hy).2]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Finset.sum_fiberwise]

omit [Fintype X] in
/-- The probability of a correct decoding by the receiver `g` that selects one of the blocks of
`S`. -/
theorem decodingErrorProb_eq [DecidableEq X] {W : Matrix X Y ℝ} (hW : IsChannel W) {n : ℕ}
    {S : Finset (Fin n → X)} {g : (Fin n → Y) → Fin n → X} (hg : ∀ y, g y ∈ S) :
    hW.toLib.decodingErrorProb S g =
      1 - (∑ y, MemorylessCapacity.block W n (g y) y) / S.card := by
  rw [InformationTheory.MemorylessChannel.decodingErrorProb]
  congr 2
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S) (g := g) fun y _ ↦ hg y]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y hy ↦ ?_
  rw [(Finset.mem_filter.1 hy).2]
  rfl

/-- The number of signals `N(n, q)` of the library is at least the size of every set of blocks that
are decoded with an average probability of error at most `q`. -/
theorem card_le_maxReliableSignals [DecidableEq X] {W : Matrix X Y ℝ} (hW : IsChannel W) {n : ℕ}
    {S : Finset (Fin n → X)} {g : (Fin n → Y) → Fin n → X} (hg : hW.toLib.IsMLDecoder S g) {q : ℝ}
    (hq : hW.toLib.decodingErrorProb S g ≤ q) : S.card ≤ hW.toLib.maxReliableSignals n q :=
  le_csSup ⟨Fintype.card (Fin n → X), by rintro m ⟨S, g, rfl, -⟩; exact S.card_le_univ⟩
    ⟨S, g, rfl, hg, hq⟩

/-- Some set of blocks, decoded by maximum likelihood, has `N(n, q)` elements and an average
probability of error at most `q`, and `N(n, q) ≥ 1`. -/
theorem exists_card_eq_maxReliableSignals [DecidableEq X] [Nonempty X] {W : Matrix X Y ℝ}
    (hW : IsChannel W) (n : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    1 ≤ hW.toLib.maxReliableSignals n q ∧
      ∃ (S : Finset (Fin n → X)) (g : (Fin n → Y) → Fin n → X),
        S.card = hW.toLib.maxReliableSignals n q ∧ hW.toLib.IsMLDecoder S g ∧
          hW.toLib.decodingErrorProb S g ≤ q := by
  let x : Fin n → X := fun _ ↦ Classical.arbitrary X
  have hx : hW.toLib.IsMLDecoder {x} fun _ ↦ x := fun y ↦ by simp
  have hx' : hW.toLib.decodingErrorProb {x} (fun _ ↦ x) ≤ q := by
    rw [decodingErrorProb_eq hW fun y ↦ by simp]
    simpa [(hW.block n x).2] using hq
  exact ⟨card_le_maxReliableSignals hW hx hx',
    Nat.sSup_mem (s := {m | ∃ (S : Finset (Fin n → X)) (g : (Fin n → Y) → Fin n → X),
      S.card = m ∧ hW.toLib.IsMLDecoder S g ∧ hW.toLib.decodingErrorProb S g ≤ q})
      ⟨_, {x}, fun _ ↦ x, rfl, hx, hx'⟩
      ⟨Fintype.card (Fin n → X), by rintro m ⟨S, g, rfl, -⟩; exact S.card_le_univ⟩⟩

end MemorylessCapacity

namespace MemorylessCapacityChallenge

open MemorylessCapacity

/-! ### The theorems -/

variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem mutualInfo_eq_sub {W : Matrix X Y ℝ} (hW : IsChannel W) {P : X → ℝ} (hP : IsLaw P) :
    mutualInfo P W =
      ∑ y, Real.negMulLog ((P ᵥ* W) y) - ∑ x, P x * ∑ y, Real.negMulLog (W x y) := by
  have h1 : ∑ y, Real.negMulLog ((P ᵥ* W) y) =
      -∑ x, ∑ y, P x * W x y * Real.log ((P ᵥ* W) y) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_mul, Real.negMulLog, neg_mul]
    rfl
  have h2 : ∑ x, P x * ∑ y, Real.negMulLog (W x y) =
      -∑ x, ∑ y, P x * W x y * Real.log (W x y) := by
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.negMulLog]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  rw [mutualInfo_eq_sum_sub hW hP, h1, h2]
  ring

theorem isGreatest_capacity [Nonempty X] {W : Matrix X Y ℝ} (hW : IsChannel W) :
    IsGreatest {r | ∃ P, IsLaw P ∧ mutualInfo P W = r} (capacity W) := by
  rw [← inputRates_eq hW]
  exact isGreatest_toLib hW

theorem capacity_iff_kkt {W : Matrix X Y ℝ} (hW : IsChannel W) {P : X → ℝ} (hP : IsLaw P)
    {C : ℝ} :
    (mutualInfo P W = C ∧ capacity W = C) ↔
      ∀ x, (0 < P x → ∑ y, W x y * Real.log (W x y / (P ᵥ* W) y) = C) ∧
        (P x = 0 → (∀ y, 0 < W x y → 0 < (P ᵥ* W) y) ∧
          ∑ y, W x y * Real.log (W x y / (P ᵥ* W) y) ≤ C) := by
  have := hP.nonempty
  rw [and_comm, ← isGreatest_toLib_iff hW, mutualInfo_eq_toLib hW hP]
  exact hW.toLib.isGreatest_iff_kkt hP

theorem capacity_of_symmetric {W : Matrix X Y ℝ} (hW : IsChannel W)
    (hrow : ∀ x x', ∃ σ : Equiv.Perm Y, ∀ y, W x' y = W x (σ y))
    (hcol : ∀ y y', ∃ τ : Equiv.Perm X, ∀ x, W x y' = W (τ x) y) (x₀ : X) :
    capacity W = Real.log (Fintype.card Y) - ∑ y, Real.negMulLog (W x₀ y) := by
  have : Nonempty X := ⟨x₀⟩
  exact (isGreatest_toLib_iff hW).1 (hW.toLib.isGreatest_of_symmetric x₀ hrow hcol).2.2

theorem capacity_binarySymmetric {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    capacity (fun x y : Bool ↦ if x = y then 1 - p else p) = Real.log 2 - Real.binEntropy p := by
  have hW : IsChannel (fun x y : Bool ↦ if x = y then 1 - p else p) := fun x ↦
    ⟨fun y ↦ by dsimp only; split_ifs <;> linarith, by cases x <;> simp⟩
  have hperm (x x' : Bool) : ∃ σ : Equiv.Perm Bool, ∀ y, (x' = y ↔ x = σ y) := by
    by_cases h : x = x'
    · exact ⟨Equiv.refl _, fun y ↦ by simp [h]⟩
    · refine ⟨Equiv.swap true false, fun y ↦ ?_⟩
      cases x <;> cases x' <;> cases y <;> simp_all
  rw [capacity_of_symmetric hW (fun x x' ↦ ?_) (fun y y' ↦ ?_) true]
  · rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp [add_comm]
  · obtain ⟨σ, hσ⟩ := hperm x x'
    exact ⟨σ, fun y ↦ by simp only [hσ y]⟩
  · obtain ⟨σ, hσ⟩ := hperm y y'
    exact ⟨σ, fun x ↦ by simp only [@eq_comm _ x, @eq_comm _ (σ x), hσ x]⟩

theorem exp_capacity_blockDiagonal {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Nonempty (X i)]
    {W : ∀ i, Matrix (X i) (Y i) ℝ} (hW : ∀ i, IsChannel (W i)) :
    Real.exp (capacity (Matrix.blockDiagonal' W)) = ∑ i, Real.exp (capacity (W i)) := by
  have hB : IsChannel (Matrix.blockDiagonal' W) := isChannel_blockDiagonal' hW
  have hgr (n : ι) : IsGreatest {r | ∃ P : (Σ i, X i) → ℝ, (∀ i, 0 ≤ P i) ∧ ∑ i, P i = 1 ∧
      (∀ i, i.1 ≠ n → P i = 0) ∧ r = hB.toLib.mutualInfoOf P} (capacity (W n)) := by
    constructor
    · obtain ⟨Q, h0, h1, hQ⟩ := (isGreatest_toLib (hW n)).1
      have hQ' : IsLaw Q := ⟨h0, h1⟩
      let P : (Σ i, X i) → ℝ := fun x ↦ if h : x.1 = n then Q (h ▸ x.2) else 0
      have hPn (x : X n) : P ⟨n, x⟩ = Q x := by simp [P]
      have hP0 (x : Σ i, X i) (hx : x.1 ≠ n) : P x = 0 := by simp [P, hx]
      have hP : IsLaw P := by
        refine ⟨fun x ↦ ?_, ?_⟩
        · by_cases hx : x.1 = n
          · obtain ⟨i, x⟩ := x
            obtain rfl : i = n := hx
            rw [hPn]
            exact h0 x
          · rw [hP0 x hx]
        · rw [sum_sigma_eq_of_eq_zero n P hP0]
          simp only [hPn, h1]
      refine ⟨P, hP.1, hP.2, hP0, ?_⟩
      rw [← mutualInfo_eq_toLib hB hP, mutualInfo_blockDiagonal' n P hP0, hQ,
        ← mutualInfo_eq_toLib (hW n) hQ']
      simp only [hPn]
    · rintro r ⟨P, h0, h1, hP0, rfl⟩
      rw [← mutualInfo_eq_toLib hB ⟨h0, h1⟩, mutualInfo_blockDiagonal' n P hP0]
      have hP : IsLaw fun x ↦ P ⟨n, x⟩ :=
        ⟨fun x ↦ h0 _, by rw [← h1, sum_sigma_eq_of_eq_zero n P hP0]⟩
      exact (isGreatest_toLib (hW n)).2 ⟨_, hP.1, hP.2, mutualInfo_eq_toLib (hW n) hP⟩
  have : Nonempty (Σ i, X i) := ⟨⟨Classical.arbitrary ι, Classical.arbitrary _⟩⟩
  have h := (hB.toLib.isGreatest_of_groups Sigma.fst Sigma.fst (fun i j hij ↦
    Matrix.blockDiagonal'_apply_ne W i.2 j.2 hij) _ hgr).1
  rw [(isGreatest_toLib_iff hB).1 h,
    Real.exp_log (Finset.sum_pos (fun i _ ↦ Real.exp_pos _) Finset.univ_nonempty)]

theorem capacity_block [Nonempty X] {W : Matrix X Y ℝ} (hW : IsChannel W) (n : ℕ) :
    capacity (block W n) = n * capacity W := by
  obtain ⟨P, h0, h1, hPC⟩ := (isGreatest_toLib hW).1
  exact (isGreatest_toLib_iff (hW.block n)).1
    (hW.toLib.isGreatest_blockChannel ⟨h0, h1⟩ (isGreatest_toLib hW) hPC.symm n).1

theorem exists_code [Nonempty X] {W : Matrix X Y ℝ} (hW : IsChannel W) {R : ℝ}
    (hR : R < capacity W) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ (M : ℕ) (c : Fin M → Fin n → X) (g : (Fin n → Y) → Fin M),
      Real.exp (n * R) ≤ M ∧ ∀ m, errorProb (block W n) c g m ≤ δ := by
  classical
  wlog hδ1 : δ < 1 generalizing δ
  · filter_upwards [this one_half_pos one_half_lt_one] with n ⟨M, c, g, hM, h⟩
    exact ⟨M, c, g, hM, fun m ↦ (h m).trans (by linarith)⟩
  obtain ⟨R', hRR', hR'⟩ := exists_between hR
  have hlim := hW.toLib.tendsto_log_maxReliableSignals (isGreatest_toLib hW) (half_pos hδ)
    (by linarith)
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (n * (R' - R))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 hRR'))
  filter_upwards [hlim.eventually_const_lt hR', hexp.eventually_ge_atTop 2, eventually_gt_atTop 0]
    with n hn h2 hn0
  obtain ⟨hN, S, gS, hS, hML, herr⟩ := exists_card_eq_maxReliableSignals hW n (half_pos hδ).le
  rw [← hS] at hN hn
  have hS0 : (0 : ℝ) < S.card := by exact_mod_cast hN
  have hcard : 2 * Real.exp (n * R) ≤ S.card := by
    have h1 : Real.exp (n * R') ≤ S.card := by
      rw [← Real.le_log_iff_exp_le hS0, mul_comm]
      exact ((lt_div_iff₀ (by positivity)).1 hn).le
    refine le_trans ?_ h1
    rw [show (n : ℝ) * R' = n * (R' - R) + n * R by ring, Real.exp_add]
    gcongr
  -- Half of the blocks at least are decoded wrongly with probability at most `δ`.
  let E (x : Fin n → X) : ℝ := ∑ y with gS y ≠ x, block W n x y
  have hE0 (x : Fin n → X) : 0 ≤ E x := Finset.sum_nonneg fun y _ ↦ (hW.block n x).1 y
  have hEsum : ∑ x ∈ S, E x ≤ S.card * (δ / 2) := by
    have h1 (x : Fin n → X) : E x = 1 - ∑ y with gS y = x, block W n x y := by
      rw [← (hW.block n x).2, ← Finset.sum_filter_not_add_sum_filter _ fun y ↦ gS y = x,
        add_sub_cancel_right]
    have h2 := herr
    rw [InformationTheory.MemorylessChannel.decodingErrorProb, sub_le_comm,
      le_div_iff₀ hS0] at h2
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    change (1 - δ / 2) * S.card ≤ ∑ x ∈ S, ∑ y with gS y = x, block W n x y at h2
    linarith
  let S' : Finset (Fin n → X) := S.filter fun x ↦ E x ≤ δ
  have hS' : (S.card : ℝ) / 2 ≤ S'.card := by
    have h1 : (S.filter fun x ↦ ¬ E x ≤ δ).card * δ ≤ ∑ x ∈ S, E x := by
      rw [← nsmul_eq_mul]
      exact (Finset.card_nsmul_le_sum _ _ _ fun x hx ↦
        (not_le.1 (Finset.mem_filter.1 hx).2).le).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ ↦ hE0 x)
    have h2 : (S'.card : ℝ) + (S.filter fun x ↦ ¬ E x ≤ δ).card = S.card := by
      exact_mod_cast Finset.card_filter_add_card_filter_not _
    have h3 := h1.trans hEsum
    have h4 : ((S.filter fun x ↦ ¬ E x ≤ δ).card : ℝ) ≤ S.card / 2 := by
      refine le_of_mul_le_mul_right ?_ hδ
      linarith
    linarith
  have hM : Real.exp (n * R) ≤ S'.card := by linarith
  have hM0 : 0 < S'.card := by exact_mod_cast (Real.exp_pos _).trans_le hM
  let e := S'.equivFin
  let g (y : Fin n → Y) : Fin S'.card := if h : gS y ∈ S' then e ⟨gS y, h⟩ else ⟨0, hM0⟩
  refine ⟨S'.card, fun m ↦ (e.symm m).1, g, hM, fun m ↦ ?_⟩
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun y hy ↦ ?_) fun y _ _ ↦
    (hW.block n _).1 y) (Finset.mem_filter.1 (e.symm m).2).2
  rw [Finset.mem_filter] at hy ⊢
  refine ⟨hy.1, fun h ↦ hy.2 ?_⟩
  have h' : gS y ∈ S' := h ▸ (e.symm m).2
  simp only [g, dite_eq_left h']
  rw [← e.symm.injective.eq_iff, Equiv.symm_apply_apply]
  exact Subtype.ext h

theorem strong_converse [Nonempty X] {W : Matrix X Y ℝ} (hW : IsChannel W) {R : ℝ}
    (hR : capacity W < R) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (M : ℕ) (c : Fin M → Fin n → X) (g : (Fin n → Y) → Fin M),
      Real.exp (n * R) ≤ M → 1 - δ ≤ (∑ m, errorProb (block W n) c g m) / M := by
  classical
  wlog hδ1 : δ < 1 generalizing δ
  · filter_upwards [this one_half_pos one_half_lt_one] with n h M c g hM
    exact le_trans (by linarith) (h M c g hM)
  obtain ⟨R', hR', hRR'⟩ := exists_between hR
  have hlim := hW.toLib.tendsto_log_maxReliableSignals (isGreatest_toLib hW) (sub_pos.2 hδ1)
    (by linarith)
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (n * (R - R'))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 hRR'))
  filter_upwards [hlim.eventually_lt_const hR', hexp.eventually_ge_atTop δ⁻¹,
    eventually_gt_atTop 0] with n hn hδn hn0 M c g hM
  have hM0 : (0 : ℝ) < M := (Real.exp_pos _).trans_le hM
  by_contra! hlt
  rw [sum_errorProb_eq (hW.block n), sub_div, div_self hM0.ne', sub_lt_sub_iff_left,
    lt_div_iff₀ hM0] at hlt
  -- The set of the blocks that the code uses, decoded by maximum likelihood.
  let S : Finset (Fin n → X) := Finset.univ.image c
  have hSne : S.Nonempty := by
    have : Nonempty (Fin M) := ⟨⟨0, by exact_mod_cast hM0⟩⟩
    exact Finset.univ_nonempty.image c
  choose gS hgS hmax using fun y ↦ S.exists_max_image (fun x ↦ block W n x y) hSne
  have hS0 : (0 : ℝ) < S.card := by exact_mod_cast hSne.card_pos
  have hSM : (S.card : ℝ) ≤ M := by
    exact_mod_cast Finset.card_image_le.trans_eq (by simp)
  have hge : δ * M < ∑ y, block W n (gS y) y := hlt.trans_le
    (Finset.sum_le_sum fun y _ ↦ hmax y _ (Finset.mem_image_of_mem c (Finset.mem_univ _)))
  have hcard : ∑ y, block W n (gS y) y ≤ S.card := by
    have h0 : 0 ≤ hW.toLib.decodingErrorProb S gS := by
      rw [InformationTheory.MemorylessChannel.decodingErrorProb, sub_nonneg, div_le_one hS0]
      refine (Finset.sum_le_sum fun x _ ↦ (Finset.sum_le_univ_sum_of_nonneg
        (hW.block n x).1).trans_eq (hW.block n x).2).trans_eq (by simp)
    rwa [decodingErrorProb_eq hW hgS, sub_nonneg, div_le_one hS0] at h0
  have herr : hW.toLib.decodingErrorProb S gS ≤ 1 - δ := by
    rw [decodingErrorProb_eq hW hgS, sub_le_sub_iff_left, le_div_iff₀ hS0]
    exact (mul_le_mul_of_nonneg_left hSM hδ.le).trans hge.le
  have hN := card_le_maxReliableSignals hW (S := S) (g := gS)
    (fun y ↦ ⟨hgS y, hmax y⟩) herr
  have hN' : (S.card : ℝ) ≤ Real.exp (n * R') := by
    refine (Nat.cast_le.2 hN).trans ?_
    have h1 : (1 : ℝ) ≤ hW.toLib.maxReliableSignals n (1 - δ) := by
      exact_mod_cast hSne.card_pos.trans_le hN
    rw [← Real.log_le_iff_le_exp (by linarith), mul_comm]
    exact ((div_lt_iff₀ (by positivity)).1 hn).le
  have h3 : Real.exp (n * R') ≤ δ * M := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hM hδ.le)
    rw [show (n : ℝ) * R = n * (R - R') + n * R' by ring, Real.exp_add, ← mul_assoc]
    exact le_mul_of_one_le_left (Real.exp_pos _).le ((inv_le_iff_one_le_mul₀' hδ).1 hδn)
  linarith

open Classical in
theorem tendsto_random_code {W : Matrix X Y ℝ} (hW : IsChannel W) {P : X → ℝ} (hP : IsLaw P)
    (hPC : mutualInfo P W = capacity W) {R : ℝ} (hR : R < capacity W) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ ∑ c : Fin ⌈Real.exp (n * R)⌉₊ → Fin n → X with
      ∀ g : (Fin n → Y) → Fin ⌈Real.exp (n * R)⌉₊,
        δ < (∑ m, errorProb (block W n) c g m) / ⌈Real.exp (n * R)⌉₊,
      ∏ m, ∏ k, P (c m k)) atTop (𝓝 0) := by
  have := hP.nonempty
  refine squeeze_zero (fun n ↦ Finset.sum_nonneg fun c _ ↦ Finset.prod_nonneg fun m _ ↦
    Finset.prod_nonneg fun k _ ↦ hP.1 _) (fun n ↦ ?_)
    (hW.toLib.tendsto_randomCodebook_errorProb (isGreatest_toLib hW) hP
      ((mutualInfo_eq_toLib hW hP).symm.trans hPC) hR hδ)
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun c hc ↦ ?_) fun c _ _ ↦
    Finset.prod_nonneg fun m _ ↦ Finset.prod_nonneg fun k _ ↦ hP.1 _
  rw [Finset.mem_filter] at hc ⊢
  refine ⟨hc.1, ?_⟩
  have hM : 0 < ⌈Real.exp (n * R)⌉₊ := Nat.ceil_pos.2 (Real.exp_pos _)
  have : Nonempty (Fin ⌈Real.exp (n * R)⌉₊) := ⟨⟨0, hM⟩⟩
  -- The receiver that selects the most probable cause.
  choose g hg using fun y : Fin n → Y ↦ Finite.exists_max fun m ↦ block W n (c m) y
  refine (hc.2 g).trans_eq ?_
  rw [sum_errorProb_eq (hW.block n), sub_div, div_self (by positivity),
    InformationTheory.MemorylessChannel.codebookErrorProb]
  congr 2
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  exact le_antisymm (le_ciSup (Set.finite_range fun m ↦ block W n (c m) y).bddAbove (g y))
    (ciSup_le (hg y))

end MemorylessCapacityChallenge
