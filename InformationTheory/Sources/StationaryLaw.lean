module

public import InformationTheory.Entropy.Properties
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Data.Fin.Tuple.Basic

/-! # Laws of the letters of a sequence and their entropies per letter

A family `p` gives, for every `N`, the probability `p N w` of each block `w` of `N` letters of a
finite alphabet. It is consistent (`IsConsistentLaw`) when `p N` is the law of the first `N` letters
under `p (N + 1)`, and stationary (`IsStationaryLaw`) when it is also the law of the last `N`.

The entropy of a letter given the `N - 1` letters before it, `F_N`, and the entropy of a block
divided by its length, `G_N`, satisfy `F_N = N G_N - (N - 1) G_{N-1}`, hence
`G_N = (1/N) ∑_{n=1}^{N} F_n`. For a stationary family `F_N` does not increase, since a further
known letter cannot increase a conditional entropy; hence `F_N ≤ G_N`, `G_N` does not increase, and
the two have the same limit. The argument is Shannon's (1948).

## Main definitions

* `InformationTheory.IsConsistentLaw`, `InformationTheory.IsStationaryLaw`
* `InformationTheory.lawBlockEntropy p N`: `G_N`.
* `InformationTheory.lawCondEntropy p N`: `F_N`.

## Main results

* `InformationTheory.condEntropy_le_condEntropy_sum`: knowing one more variable does not increase a
  conditional entropy.
* `IsConsistentLaw.lawCondEntropy_eq`, `IsConsistentLaw.lawBlockEntropy_eq_sum`
* `IsStationaryLaw.antitone_lawCondEntropy`, `IsStationaryLaw.antitone_lawBlockEntropy`,
  `IsStationaryLaw.lawCondEntropy_le_lawBlockEntropy`
* `IsStationaryLaw.exists_tendsto`: the common limit of `F_N` and `G_N`.
* `IsStationaryLaw.sum_mul_window`: the letters at any places in succession have the law of the
  first ones.
* `IsStationaryLaw.map`: the image of a stationary family of laws under a map of the letters.
-/

@[expose] public section

open Filter Topology Finset

namespace InformationTheory

section Blocks

variable {A M : Type*} [Fintype A] [AddCommMonoid M]

/-- A sum over the blocks of `n + 1` letters, by the first letter. -/
theorem sum_block_cons {n : ℕ} (f : (Fin (n + 1) → A) → M) :
    ∑ x, f x = ∑ a, ∑ w : Fin n → A, f (Fin.cons a w) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) ↦ A).sum_comp, Fintype.sum_prod_type]
  rfl

/-- A sum over the blocks of `n + 1` letters, by the last letter. -/
theorem sum_block_snoc {n : ℕ} (f : (Fin (n + 1) → A) → M) :
    ∑ x, f x = ∑ w : Fin n → A, ∑ a, f (Fin.snoc w a) := by
  rw [← (Fin.snocEquiv fun _ : Fin (n + 1) ↦ A).sum_comp, Fintype.sum_prod_type, sum_comm]
  rfl

end Blocks

/-- **Knowing one more variable does not increase a conditional entropy**: for nonnegative weights
`q c a b`, the entropy of `b` given `(c, a)` is at most the entropy of `b` given `a`. Proof from
`log y ≥ 1 - 1 / y`. -/
theorem condEntropy_le_condEntropy_sum {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {q : γ → α → β → ℝ} (hq : ∀ c a b, 0 ≤ q c a b) :
    condEntropy (fun w : (γ × α) × β ↦ q w.1.1 w.1.2 w.2) ≤
      condEntropy (fun w : α × β ↦ ∑ c, q c w.1 w.2) := by
  set M : α → β → ℝ := fun a b ↦ ∑ c, q c a b with hM
  set K : γ → α → ℝ := fun c a ↦ ∑ b, q c a b with hK
  set T : α → ℝ := fun a ↦ ∑ b, M a b with hT
  have hM0 : ∀ a b, 0 ≤ M a b := fun a b ↦ sum_nonneg fun c _ ↦ hq c a b
  have hK0 : ∀ c a, 0 ≤ K c a := fun c a ↦ sum_nonneg fun b _ ↦ hq c a b
  have hT0 : ∀ a, 0 ≤ T a := fun a ↦ sum_nonneg fun b _ ↦ hM0 a b
  have hTK : ∀ a, ∑ c, K c a = T a := fun a ↦ sum_comm
  have hL : condEntropy (fun w : (γ × α) × β ↦ q w.1.1 w.1.2 w.2) =
      -∑ a, ∑ b, ∑ c, q c a b * Real.log (q c a b / K c a) := by
    rw [condEntropy, Fintype.sum_prod_type, Fintype.sum_prod_type_right]
    congr 1
    exact sum_congr rfl fun a _ ↦ sum_comm
  have hR : condEntropy (fun w : α × β ↦ ∑ c, q c w.1 w.2) =
      -∑ a, ∑ b, ∑ c, q c a b * Real.log (M a b / T a) := by
    rw [condEntropy, Fintype.sum_prod_type]
    congr 1
    exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ sum_mul _ _ _
  have key : ∀ a b c, q c a b - K c a * M a b / T a ≤
      q c a b * Real.log (q c a b / K c a) - q c a b * Real.log (M a b / T a) := by
    intro a b c
    rcases (hq c a b).eq_or_lt with h | h
    · rw [← h]
      have := div_nonneg (mul_nonneg (hK0 c a) (hM0 a b)) (hT0 a)
      simpa using this
    · have h1 : 0 < K c a :=
        h.trans_le (single_le_sum (f := fun b ↦ q c a b) (fun b _ ↦ hq c a b) (mem_univ b))
      have h2 : 0 < M a b :=
        h.trans_le (single_le_sum (f := fun c ↦ q c a b) (fun c _ ↦ hq c a b) (mem_univ c))
      have h3 : 0 < T a :=
        h2.trans_le (single_le_sum (f := fun b ↦ M a b) (fun b _ ↦ hM0 a b) (mem_univ b))
      have h4 := Real.one_sub_inv_le_log_of_pos (x := (q c a b / K c a) / (M a b / T a))
        (by positivity)
      rw [Real.log_div (by positivity) (by positivity)] at h4
      have h5 := mul_le_mul_of_nonneg_left h4 h.le
      rw [mul_sub, mul_sub] at h5
      refine le_trans (le_of_eq ?_) h5
      field_simp
  have hsum : ∑ a, ∑ b, ∑ c, (q c a b - K c a * M a b / T a) = 0 := by
    refine sum_eq_zero fun a _ ↦ ?_
    simp only [sum_sub_distrib]
    have : ∑ b, ∑ c, K c a * M a b / T a = T a := by
      simp only [← sum_div, ← sum_mul, ← mul_sum, hTK]
      exact mul_self_div_self (T a)
    rw [this]
    exact sub_self _
  rw [hL, hR, neg_le_neg_iff, ← sub_nonneg]
  simp only [← sum_sub_distrib]
  rw [← hsum]
  exact sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ sum_le_sum fun c _ ↦ key a b c

variable {A : Type*} [Fintype A]

/-- A family of laws of the blocks of `N` letters, `p N` being the law of the first `N` letters
under `p (N + 1)`. -/
structure IsConsistentLaw (p : (N : ℕ) → (Fin N → A) → ℝ) : Prop where
  nonneg : ∀ N w, 0 ≤ p N w
  zero : ∀ w, p 0 w = 1
  sum_snoc : ∀ N (w : Fin N → A), ∑ a, p (N + 1) (Fin.snoc w a) = p N w

/-- A consistent family of laws in which `p N` is also the law of the last `N` letters under
`p (N + 1)`. -/
structure IsStationaryLaw (p : (N : ℕ) → (Fin N → A) → ℝ) : Prop extends IsConsistentLaw p where
  sum_cons : ∀ N (w : Fin N → A), ∑ a, p (N + 1) (Fin.cons a w) = p N w

/-- `G_N`: the entropy of a block of `N` letters divided by `N`. -/
noncomputable def lawBlockEntropy (p : (N : ℕ) → (Fin N → A) → ℝ) (N : ℕ) : ℝ :=
  entropy (p N) / N

/-- `F_N`: the entropy of the `N`-th letter given the `N - 1` letters before it (for `N ≥ 1`). -/
noncomputable def lawCondEntropy (p : (N : ℕ) → (Fin N → A) → ℝ) (N : ℕ) : ℝ :=
  condEntropy fun Ba : (Fin (N - 1) → A) × A ↦ p (N - 1 + 1) (Fin.snoc Ba.1 Ba.2)

variable {p : (N : ℕ) → (Fin N → A) → ℝ}

namespace IsConsistentLaw

theorem sum_eq_one (hp : IsConsistentLaw p) (N : ℕ) : ∑ w, p N w = 1 := by
  induction N with
  | zero => simp [hp.zero]
  | succ N ih => rw [sum_block_snoc, ← ih]; exact sum_congr rfl fun w _ ↦ hp.sum_snoc N w

theorem le_one (hp : IsConsistentLaw p) (N : ℕ) (w : Fin N → A) : p N w ≤ 1 :=
  hp.sum_eq_one N ▸ single_le_sum (fun w _ ↦ hp.nonneg N w) (mem_univ w)

theorem entropy_nonneg (hp : IsConsistentLaw p) (N : ℕ) : 0 ≤ entropy (p N) :=
  InformationTheory.entropy_nonneg ⟨hp.nonneg N, hp.sum_eq_one N⟩

theorem mul_lawBlockEntropy (hp : IsConsistentLaw p) (N : ℕ) :
    N * lawBlockEntropy p N = entropy (p N) := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp [entropy, hp.zero]
  · have : (N : ℝ) ≠ 0 := by positivity
    rw [lawBlockEntropy]
    field_simp

theorem lawCondEntropy_succ (hp : IsConsistentLaw p) (n : ℕ) :
    lawCondEntropy p (n + 1) = entropy (p (n + 1)) - entropy (p n) := by
  rw [lawCondEntropy, condEntropy_eq_entropy_sub fun _ ↦ hp.nonneg _ _]
  congr 1
  · rw [entropy, entropy, Fintype.sum_prod_type, sum_block_snoc]
    rfl
  · congr 1
    funext w
    exact hp.sum_snoc n w

theorem lawCondEntropy_nonneg (hp : IsConsistentLaw p) (N : ℕ) : 0 ≤ lawCondEntropy p N :=
  condEntropy_nonneg fun _ ↦ hp.nonneg _ _

/-- `F_N = N G_N - (N - 1) G_{N-1}`. -/
theorem lawCondEntropy_eq (hp : IsConsistentLaw p) {N : ℕ} (hN : 1 ≤ N) :
    lawCondEntropy p N =
      N * lawBlockEntropy p N - (N - 1 : ℕ) * lawBlockEntropy p (N - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [hp.mul_lawBlockEntropy, hp.mul_lawBlockEntropy]
  exact hp.lawCondEntropy_succ n

/-- `G_N = (1/N) ∑_{n=1}^{N} F_n`: the sum of the relations `F_n = n G_n - (n - 1) G_{n-1}`. -/
theorem lawBlockEntropy_eq_sum (hp : IsConsistentLaw p) (N : ℕ) :
    lawBlockEntropy p N = (∑ n ∈ Icc 1 N, lawCondEntropy p n) / N := by
  have h : ∑ n ∈ Icc 1 N, lawCondEntropy p n = entropy (p N) := by
    induction N with
    | zero => simp [entropy, hp.zero]
    | succ N ih => rw [sum_Icc_succ_top (by omega), ih, hp.lawCondEntropy_succ]; ring
  rw [h, lawBlockEntropy]

end IsConsistentLaw

namespace IsStationaryLaw

/-- `F_{N+1} ≤ F_N`: a further known letter does not increase the conditional entropy. -/
theorem lawCondEntropy_succ_le (hp : IsStationaryLaw p) (n : ℕ) :
    lawCondEntropy p (n + 1 + 1) ≤ lawCondEntropy p (n + 1) := by
  have h := condEntropy_le_condEntropy_sum
    (q := fun (c : A) (w : Fin n → A) (a : A) ↦ p (n + 1 + 1) (Fin.cons c (Fin.snoc w a)))
    fun _ _ _ ↦ hp.nonneg _ _
  have h1 : lawCondEntropy p (n + 1) = condEntropy (fun w : (Fin n → A) × A ↦
      ∑ c, p (n + 1 + 1) (Fin.cons c (Fin.snoc w.1 w.2 : Fin (n + 1) → A))) := by
    rw [lawCondEntropy]
    congr 1
    funext w
    exact (hp.sum_cons (n + 1) _).symm
  have h2 : lawCondEntropy p (n + 1 + 1) = condEntropy (fun w : (A × (Fin n → A)) × A ↦
      p (n + 1 + 1) (Fin.cons w.1.1 (Fin.snoc w.1.2 w.2 : Fin (n + 1) → A))) := by
    simp only [Fin.cons_snoc_eq_snoc_cons]
    have hm : marginalFst (fun w : (A × (Fin n → A)) × A ↦
        p (n + 1 + 1) (Fin.snoc (Fin.cons w.1.1 w.1.2 : Fin (n + 1) → A) w.2)) =
        fun x : A × (Fin n → A) ↦ p (n + 1) (Fin.cons x.1 x.2) :=
      funext fun x ↦ hp.sum_snoc (n + 1) (Fin.cons x.1 x.2)
    rw [hp.lawCondEntropy_succ, condEntropy_eq_entropy_sub fun _ ↦ hp.nonneg _ _, hm]
    congr 1
    · rw [entropy, entropy, Fintype.sum_prod_type, Fintype.sum_prod_type, sum_block_snoc,
        sum_block_cons]
    · rw [entropy, entropy, Fintype.sum_prod_type, sum_block_cons]
  rw [h1, h2]
  exact h

/-- `F_N` does not increase. -/
theorem antitone_lawCondEntropy (hp : IsStationaryLaw p) {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    lawCondEntropy p M ≤ lawCondEntropy p N := by
  induction M, hNM using Nat.le_induction with
  | base => exact le_rfl
  | succ M hM ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (hN.trans hM)
    exact (hp.lawCondEntropy_succ_le n).trans ih

/-- `F_N ≤ G_N`. -/
theorem lawCondEntropy_le_lawBlockEntropy (hp : IsStationaryLaw p) {N : ℕ} (hN : 1 ≤ N) :
    lawCondEntropy p N ≤ lawBlockEntropy p N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [hp.lawBlockEntropy_eq_sum, le_div_iff₀ hN']
  have h := card_nsmul_le_sum (Icc 1 N) (lawCondEntropy p) (lawCondEntropy p N) fun n hn ↦
    hp.antitone_lawCondEntropy (mem_Icc.1 hn).1 (mem_Icc.1 hn).2
  simpa [mul_comm] using h

/-- `G_N` does not increase. -/
theorem antitone_lawBlockEntropy (hp : IsStationaryLaw p) {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    lawBlockEntropy p M ≤ lawBlockEntropy p N := by
  induction M, hNM using Nat.le_induction with
  | base => exact le_rfl
  | succ M hM ih =>
    refine le_trans ?_ ih
    have h1 := hp.lawCondEntropy_eq (N := M + 1) (by omega)
    have h2 := hp.lawCondEntropy_le_lawBlockEntropy (N := M + 1) (by omega)
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hN.trans hM
    simp only [Nat.add_sub_cancel] at h1
    push_cast at h1
    have h3 : (M : ℝ) * lawBlockEntropy p (M + 1) ≤ M * lawBlockEntropy p M := by linarith
    exact le_of_mul_le_mul_left h3 hM0

/-- `F_N` and `G_N` have the same limit. -/
theorem exists_tendsto (hp : IsStationaryLaw p) :
    ∃ H : ℝ, Tendsto (lawCondEntropy p) atTop (𝓝 H) ∧ Tendsto (lawBlockEntropy p) atTop (𝓝 H) := by
  have hanti : Antitone fun n ↦ lawCondEntropy p (n + 1) :=
    antitone_nat_of_succ_le hp.lawCondEntropy_succ_le
  have hbdd : BddBelow (Set.range fun n ↦ lawCondEntropy p (n + 1)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact hp.lawCondEntropy_nonneg _⟩
  have h := tendsto_atTop_ciInf hanti hbdd
  refine ⟨_, (tendsto_add_atTop_iff_nat 1).1 h, h.cesaro.congr fun N ↦ ?_⟩
  rw [hp.lawBlockEntropy_eq_sum, div_eq_inv_mul, range_eq_Ico,
    sum_Ico_add' (lawCondEntropy p) 0 N 1]
  rfl

/-- The limit of `G_N` is at most `G_N`, for every `N ≥ 1`. -/
theorem le_lawBlockEntropy (hp : IsStationaryLaw p) {H : ℝ}
    (hH : Tendsto (lawBlockEntropy p) atTop (𝓝 H)) {N : ℕ} (hN : 1 ≤ N) :
    H ≤ lawBlockEntropy p N :=
  le_of_tendsto hH ((eventually_ge_atTop N).mono fun _ hM ↦ hp.antitone_lawBlockEntropy hN hM)

/-- The `n` letters that follow the first `k` letters have the law `p n` of the first `n`. -/
theorem sum_mul_window (hp : IsStationaryLaw p) {n M : ℕ} (k : ℕ) (h : k + n ≤ M)
    (f : (Fin n → A) → ℝ) :
    ∑ w : Fin M → A, p M w * f (fun i ↦ w ⟨k + i, by omega⟩) = ∑ v, p n v * f v := by
  induction M generalizing k with
  | zero =>
    obtain ⟨rfl, rfl⟩ : k = 0 ∧ n = 0 := by omega
    exact sum_congr rfl fun w _ ↦ by congr 2; exact Subsingleton.elim _ _
  | succ M ih =>
    rcases k with _ | k
    · rcases (show n ≤ M + 1 by omega).eq_or_lt with rfl | hn
      · exact sum_congr rfl fun w _ ↦ by simp
      · rw [sum_block_snoc, ← ih 0 (by omega)]
        refine sum_congr rfl fun w _ ↦ ?_
        rw [← hp.sum_snoc M w, sum_mul]
        refine sum_congr rfl fun a _ ↦ ?_
        congr 2
        funext i
        exact Fin.snoc_castSucc (α := fun _ ↦ A) a w ⟨0 + i, by omega⟩
    · rw [sum_block_cons, sum_comm, ← ih k (by omega)]
      refine sum_congr rfl fun w _ ↦ ?_
      rw [← hp.sum_cons M w, sum_mul]
      refine sum_congr rfl fun a _ ↦ ?_
      congr 2
      funext i
      rw [show (⟨k + 1 + i, by omega⟩ : Fin (M + 1)) = Fin.succ ⟨k + i, by omega⟩ from
        Fin.ext (by simp; omega), Fin.cons_succ]

/-- Letters that occur in a block of positive probability, one after another, form a block of
positive probability. -/
theorem pos_window (hp : IsStationaryLaw p) {n M : ℕ} (k : ℕ) (h : k + n ≤ M) {w : Fin M → A}
    (hw : 0 < p M w) : 0 < p n fun i ↦ w ⟨k + i, by omega⟩ := by
  classical
  set v : Fin n → A := fun i ↦ w ⟨k + i, by omega⟩
  have h1 := hp.sum_mul_window k h fun u ↦ if u = v then 1 else 0
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at h1
  rw [← h1]
  refine hw.trans_le ?_
  have h2 := single_le_sum (f := fun u : Fin M → A ↦
    if (fun i : Fin n ↦ u ⟨k + i, by omega⟩) = v then p M u else 0)
    (fun u _ ↦ by split_ifs; exacts [hp.nonneg M u, le_rfl]) (mem_univ w)
  simpa [v] using h2

end IsStationaryLaw

section Map

variable {E L : Type*} [Fintype E] [Fintype L] [DecidableEq L] {p : (N : ℕ) → (Fin N → E) → ℝ}

/-- The letters `f e` of a sequence with a stationary family of laws have a stationary family of
laws. -/
theorem IsStationaryLaw.map (hp : IsStationaryLaw p) (f : E → L) :
    IsStationaryLaw fun N (w : Fin N → L) ↦ ∑ l with f ∘ l = w, p N l where
  nonneg N w := sum_nonneg fun l _ ↦ hp.nonneg N l
  zero w := by
    rw [filter_true_of_mem fun l _ ↦ Subsingleton.elim _ _]
    simp [hp.zero]
  sum_snoc N w := by
    simp only [sum_filter, sum_block_snoc (A := E)]
    rw [sum_comm]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [sum_comm, ← hp.sum_snoc N l]
    have h : ∀ e a, (f ∘ (Fin.snoc l e : Fin (N + 1) → E) = Fin.snoc w a) ↔
        f ∘ l = w ∧ f e = a := fun e a ↦ by
      rw [Fin.comp_snoc, Fin.snoc_inj]
    simp only [h, ite_and]
    by_cases hl : f ∘ l = w <;> simp [hl]
  sum_cons N w := by
    simp only [sum_filter, sum_block_cons (A := E)]
    rw [sum_comm]
    simp only [sum_comm (γ := L)]
    rw [sum_comm]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [← hp.sum_cons N l]
    have h : ∀ e a, (f ∘ (Fin.cons e l : Fin (N + 1) → E) = Fin.cons a w) ↔
        f e = a ∧ f ∘ l = w := fun e a ↦ by
      rw [Fin.comp_cons, Fin.cons_inj]
    simp only [h, ite_and]
    by_cases hl : f ∘ l = w <;> simp [hl]

end Map

/-- The entropy of the image of a law under `f`, as the entropy of the law of the image. -/
theorem entropyMap_eq_entropy {α γ : Type*} [Fintype α] [Fintype γ] [DecidableEq γ] (p : α → ℝ)
    (f : α → γ) : entropyMap p f = entropy fun c ↦ ∑ a with f a = c, p a := by
  refine sum_subset (subset_univ _) fun c _ hc ↦ ?_
  rw [filter_eq_empty_iff.2, sum_empty, Real.negMulLog_zero]
  exact fun a _ h ↦ hc (mem_image.2 ⟨a, mem_univ a, h⟩)

/-- The entropy of the image under `f` does not change under an injective relabelling. -/
theorem entropyMap_comp_injective {α γ δ : Type*} [Fintype α] [DecidableEq γ] [DecidableEq δ]
    (p : α → ℝ) (f : α → γ) {g : γ → δ} (hg : Function.Injective g) :
    entropyMap p (fun a ↦ g (f a)) = entropyMap p f := by
  have h : univ.image (fun a ↦ g (f a)) = (univ.image f).image g := by
    rw [image_image]
    rfl
  rw [entropyMap, h, sum_image hg.injOn]
  simp only [hg.eq_iff]
  rfl

end InformationTheory
