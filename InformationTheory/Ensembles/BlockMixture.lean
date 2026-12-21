module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Mixtures of products of block densities

Let `p l` be a density on `ℝˡ` for each `l`. A sequence of `n` real numbers can be cut into
successive blocks of lengths `l₁, …, l_k`; to each way of cutting belongs the product density
`p l₁ ⊗ ⋯ ⊗ p l_k`. The mixture `blockMixture p n` of all of them, a block of length `l` having the
weight `1 / (l (l + 1))`, has integral at most `1`. It is bounded below by each of its terms, so
`-log` of the mixture is at most the sum over the blocks of `-log p l` and of `log (l (l + 1))`, for
the best way of cutting, which may depend on the sequence.

## Main definitions

* `InformationTheory.blockMixture`

## Main statements

* `InformationTheory.lintegral_blockMixture_le_one`
* `InformationTheory.neg_log_blockMixture_le`: the bound by one block and the rest.
* `InformationTheory.neg_log_blockMixture_le_cover`: the bound by a cover with blocks of small cost.
* `InformationTheory.neg_log_blockMixture_le_periodic`: the bound by blocks of one length.
-/

@[expose] public section

open MeasureTheory Real

namespace InformationTheory

/-- Extension of a vector by `0` to a sequence. -/
def extendZero {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  if h : k < n then x ⟨k, h⟩ else 0

theorem measurable_extendZero_apply {n : ℕ} (k : ℕ) :
    Measurable fun x : Fin n → ℝ ↦ extendZero x k := by
  unfold extendZero
  split_ifs with h
  · exact measurable_pi_apply _
  · exact measurable_const

theorem measurable_extendZero {n : ℕ} : Measurable (extendZero (n := n)) :=
  Measurable.of_eval measurable_extendZero_apply

/-- Fubini's theorem for a function of the first `l` coordinates times a function of the last `m`
coordinates. -/
theorem lintegral_mul_castAdd_natAdd (l m : ℕ) {F : (Fin l → ℝ) → ENNReal}
    {G : (Fin m → ℝ) → ENNReal} (hF : Measurable F) (hG : Measurable G) :
    ∫⁻ x : Fin (l + m) → ℝ, F (fun i ↦ x (Fin.castAdd m i)) * G (fun i ↦ x (Fin.natAdd l i)) =
      (∫⁻ x, F x) * ∫⁻ x, G x := by
  have h1 := volume_measurePreserving_piCongrLeft (fun _ : Fin (l + m) ↦ ℝ) finSumFinEquiv
  have h2 := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin l ⊕ Fin m ↦ ℝ)
  have h3 := h1.comp h2
  have hm : Measurable fun x : Fin (l + m) → ℝ ↦
      F (fun i ↦ x (Fin.castAdd m i)) * G (fun i ↦ x (Fin.natAdd l i)) :=
    (hF.comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)).mul
      (hG.comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _))
  rw [← h3.lintegral_comp hm, ← lintegral_prod_mul hF.aemeasurable hG.aemeasurable]
  refine lintegral_congr fun z ↦ ?_
  congr 2
  · ext i
    have := Equiv.piCongrLeft_apply_apply (fun _ : Fin (l + m) ↦ ℝ) finSumFinEquiv
      ((MeasurableEquiv.sumPiEquivProdPi fun _ : Fin l ⊕ Fin m ↦ ℝ).symm z) (Sum.inl i)
    exact this
  · ext i
    have := Equiv.piCongrLeft_apply_apply (fun _ : Fin (l + m) ↦ ℝ) finSumFinEquiv
      ((MeasurableEquiv.sumPiEquivProdPi fun _ : Fin l ⊕ Fin m ↦ ℝ).symm z) (Sum.inr i)
    exact this

/-- The mixture of the product densities over all ways of cutting `n` successive numbers into
blocks, a block of length `l` having the density `p l` and the weight `1 / (l (l + 1))`; the
function depends on the first `n` terms of the sequence. -/
noncomputable def blockMixture (p : (n : ℕ) → (Fin n → ℝ) → ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 1
  | n + 1, x => ∑ l : Fin (n + 1), ((l + 1 : ℝ) * (l + 2))⁻¹ * p (l + 1) (fun i ↦ x i) *
      blockMixture p (n - l) (fun j ↦ x (l + 1 + j))
  decreasing_by omega

variable {p : (n : ℕ) → (Fin n → ℝ) → ℝ}

theorem blockMixture_nonneg (hp : ∀ n x, 0 ≤ p n x) (n : ℕ) (x : ℕ → ℝ) :
    0 ≤ blockMixture p n x := by
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    cases n with
    | zero => simp [blockMixture]
    | succ n =>
      rw [blockMixture]
      exact Finset.sum_nonneg fun l _ ↦
        mul_nonneg (mul_nonneg (by positivity) (hp _ _)) (ih _ (by omega) _)

theorem blockMixture_congr (n : ℕ) {x y : ℕ → ℝ} (h : ∀ k < n, x k = y k) :
    blockMixture p n x = blockMixture p n y := by
  induction n using Nat.strong_induction_on generalizing x y with
  | _ n ih =>
    cases n with
    | zero => simp [blockMixture]
    | succ n =>
      rw [blockMixture, blockMixture]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have e1 : (fun i : Fin (l + 1 : ℕ) ↦ x i) = fun i : Fin (l + 1 : ℕ) ↦ y i := by
        ext i
        exact h _ (by omega)
      rw [e1, ih (n - l) (by omega) (fun k hk ↦ h (l + 1 + k) (by omega))]

theorem measurable_blockMixture (hp : ∀ n, Measurable (p n)) (n : ℕ) :
    Measurable (blockMixture p n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      have : blockMixture p 0 = fun _ ↦ 1 := by ext x; simp [blockMixture]
      rw [this]
      exact measurable_const
    | succ n =>
      have : blockMixture p (n + 1) = fun x ↦ ∑ l : Fin (n + 1), ((l + 1 : ℝ) * (l + 2))⁻¹ *
          p (l + 1) (fun i ↦ x i) * blockMixture p (n - l) (fun j ↦ x (l + 1 + j)) := by
        ext x; rw [blockMixture]
      rw [this]
      refine Finset.measurable_fun_sum _ fun l _ ↦ (measurable_const.mul ((hp _).comp ?_)).mul
        ((ih (n - l) (by omega)).comp ?_)
      · exact Measurable.of_eval fun _ ↦ measurable_pi_apply _
      · exact Measurable.of_eval fun _ ↦ measurable_pi_apply _

private theorem sum_weight_le_one (n : ℕ) :
    ∑ l : Fin n, ((l + 1 : ℝ) * (l + 2))⁻¹ ≤ 1 := by
  have h : ∀ n : ℕ, ∑ l ∈ Finset.range n, ((l + 1 : ℝ) * (l + 2))⁻¹ = 1 - 1 / (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring
  rw [Fin.sum_univ_eq_sum_range fun l : ℕ ↦ ((l + 1 : ℝ) * (l + 2))⁻¹, h]
  have : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  linarith

/-- The mixture has integral at most `1`. -/
theorem lintegral_blockMixture_le_one (hpm : ∀ n, Measurable (p n)) (hp : ∀ n x, 0 ≤ p n x)
    (hp1 : ∀ n, ∫⁻ x, ENNReal.ofReal (p n x) ≤ 1) (n : ℕ) :
    ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (blockMixture p n (extendZero x)) ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [blockMixture, volume_pi]
    | succ n =>
      have hb : ∀ l : Fin (n + 1), ∫⁻ x : Fin (n + 1) → ℝ, ENNReal.ofReal
          (((l + 1 : ℝ) * (l + 2))⁻¹ * p (l + 1) (fun i ↦ extendZero x i) *
            blockMixture p (n - l) (fun j ↦ extendZero x (l + 1 + j))) ≤
          ENNReal.ofReal ((l + 1 : ℝ) * (l + 2))⁻¹ := by
        intro l
        obtain ⟨m, hm⟩ : ∃ m, n + 1 = (l + 1 : ℕ) + m := ⟨n - l, by omega⟩
        have hm' : n - l = m := by omega
        rw [hm']
        suffices ∀ N, N = (l + 1 : ℕ) + m → ∫⁻ x : Fin N → ℝ, ENNReal.ofReal
            (((l + 1 : ℝ) * (l + 2))⁻¹ * p (l + 1) (fun i ↦ extendZero x i) *
              blockMixture p m (fun j ↦ extendZero x (l + 1 + j))) ≤
            ENNReal.ofReal ((l + 1 : ℝ) * (l + 2))⁻¹ from this _ hm
        rintro N rfl
        have hF : Measurable fun y : Fin (l + 1 : ℕ) → ℝ ↦ ENNReal.ofReal (p (l + 1) y) :=
          (hpm _).ennreal_ofReal
        have hG : Measurable fun y : Fin m → ℝ ↦
            ENNReal.ofReal (blockMixture p m (extendZero y)) :=
          ((measurable_blockMixture hpm m).comp measurable_extendZero).ennreal_ofReal
        have hxe : ∀ x : Fin ((l + 1 : ℕ) + m) → ℝ, ENNReal.ofReal
            (((l + 1 : ℝ) * (l + 2))⁻¹ * p (l + 1) (fun i ↦ extendZero x i) *
              blockMixture p m (fun j ↦ extendZero x (l + 1 + j))) =
            ENNReal.ofReal ((l + 1 : ℝ) * (l + 2))⁻¹ *
              (ENNReal.ofReal (p (l + 1) (fun i ↦ x (Fin.castAdd m i))) *
                ENNReal.ofReal (blockMixture p m (extendZero fun i ↦ x (Fin.natAdd _ i)))) := by
          intro x
          rw [mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (hp _ _)]
          have e1 : (fun i : Fin (l + 1 : ℕ) ↦ extendZero x i) = fun i ↦ x (Fin.castAdd m i) := by
            ext i
            have : (i : ℕ) < (l + 1 : ℕ) + m := by omega
            simp only [extendZero, this, dite_eq_left]
            rfl
          have e2 : blockMixture p m (fun j ↦ extendZero x (l + 1 + j)) =
              blockMixture p m (extendZero fun i ↦ x (Fin.natAdd (l + 1 : ℕ) i)) := by
            refine blockMixture_congr m fun k hk ↦ ?_
            have : (l : ℕ) + 1 + k < (l + 1 : ℕ) + m := by omega
            simp only [extendZero, this, hk, dite_eq_left]
            rfl
          rw [e1, e2]
        simp_rw [hxe]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_mul_castAdd_natAdd _ _ hF hG]
        calc _ ≤ ENNReal.ofReal ((l + 1 : ℝ) * (l + 2))⁻¹ * (1 * 1) := by
              gcongr
              · exact hp1 _
              · exact ih m (by omega)
          _ = _ := by simp
      have hnn : ∀ (x : Fin (n + 1) → ℝ) (l : Fin (n + 1)), 0 ≤ ((l + 1 : ℝ) * (l + 2))⁻¹ *
          p (l + 1) (fun i ↦ extendZero x i) *
            blockMixture p (n - l) (fun j ↦ extendZero x (l + 1 + j)) := fun x l ↦
        mul_nonneg (mul_nonneg (by positivity) (hp _ _)) (blockMixture_nonneg hp _ _)
      simp_rw [blockMixture, ENNReal.ofReal_sum_of_nonneg fun l _ ↦ hnn _ l]
      rw [lintegral_finsetSum _ fun l _ ↦ ?_]
      · refine (Finset.sum_le_sum fun l _ ↦ hb l).trans ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun l _ ↦ by positivity, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (sum_weight_le_one _)
      · refine Measurable.ennreal_ofReal ((measurable_const.mul ((hpm _).comp ?_)).mul
          ((measurable_blockMixture hpm _).comp ?_))
        · exact Measurable.of_eval fun _ ↦ measurable_extendZero_apply _
        · exact Measurable.of_eval fun _ ↦ measurable_extendZero_apply _

/-- The mixture is at least the term of a first block of length `l + 1`. -/
theorem le_blockMixture (hp : ∀ n x, 0 ≤ p n x) (l m : ℕ) (x : ℕ → ℝ) :
    ((l + 1 : ℝ) * (l + 2))⁻¹ * p (l + 1) (fun i ↦ x i) *
      blockMixture p m (fun j ↦ x (l + 1 + j)) ≤ blockMixture p (l + 1 + m) x := by
  rw [show l + 1 + m = l + m + 1 by omega, blockMixture]
  have h := Finset.single_le_sum (f := fun l' : Fin (l + m + 1) ↦
    ((l' + 1 : ℝ) * (l' + 2))⁻¹ * p (l' + 1) (fun i ↦ x i) *
      blockMixture p (l + m - l') (fun j ↦ x (l' + 1 + j)))
    (fun l' _ ↦ mul_nonneg (mul_nonneg (by positivity) (hp _ _)) (blockMixture_nonneg hp _ _))
    (Finset.mem_univ ⟨l, by omega⟩)
  simpa using h

theorem blockMixture_pos (hp : ∀ n x, 0 ≤ p n x) (m : ℕ) {x : ℕ → ℝ}
    (h1 : ∀ j, 0 < p 1 fun i ↦ x (j + i)) (j : ℕ) :
    0 < blockMixture p m fun i ↦ x (j + i) := by
  induction m generalizing j with
  | zero => simp [blockMixture]
  | succ m ih =>
    have h := le_blockMixture hp 0 m fun i ↦ x (j + i)
    rw [show 0 + 1 + m = m + 1 by omega] at h
    refine lt_of_lt_of_le ?_ h
    refine mul_pos (mul_pos (by positivity) (h1 j)) ?_
    simpa [add_assoc] using ih (j + 1)

/-- `-log` of the mixture is at most the cost of a first block of length `l > 0` and `-log` of the
mixture for the rest. -/
theorem neg_log_blockMixture_le (hp : ∀ n x, 0 ≤ p n x) {l : ℕ} (hl : 0 < l) (m : ℕ) {x : ℕ → ℝ}
    (h1 : ∀ j, 0 < p 1 fun i ↦ x (j + i)) (j : ℕ) (hj : 0 < p l fun i ↦ x (j + i)) :
    -log (blockMixture p (l + m) fun i ↦ x (j + i)) ≤
      log (l * (l + 1)) + -log (p l fun i ↦ x (j + i)) +
        -log (blockMixture p m fun i ↦ x (j + l + i)) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  have h := le_blockMixture hp l m fun i ↦ x (j + i)
  have e : (fun i ↦ x (j + (l + 1) + i)) = fun i ↦ x (j + (l + 1 + i)) := by
    ext i; rw [add_assoc]
  have hpos : 0 < blockMixture p m fun i ↦ x (j + (l + 1 + i)) := by
    rw [← e]; exact blockMixture_pos hp m h1 _
  have h2 := log_le_log (mul_pos (mul_pos (by positivity) hj) hpos) h
  rw [log_mul (mul_pos (by positivity) hj).ne' hpos.ne', log_mul (by positivity) hj.ne', log_inv]
    at h2
  simp only [Nat.succ_eq_add_one] at *
  rw [e]
  push_cast
  rw [show (l : ℝ) + 1 + 1 = l + 2 by ring]
  linarith

/-- If from every good position starts a block of length at most `L` whose cost, `-log p l` and the
logarithm of its weight, is at most `c` per term, then `-log` of the mixture is at most `c` per term,
plus the costs `ψ` of the positions that are not good and of the last `L` positions, covered by
blocks of length `1`. -/
theorem neg_log_blockMixture_le_cover (hp : ∀ n x, 0 ≤ p n x) {x : ℕ → ℝ} {c : ℝ} {L : ℕ}
    {good : ℕ → Prop} [DecidablePred good] {ψ : ℕ → ℝ} (hψ : ∀ j, 0 ≤ ψ j)
    (h1 : ∀ j, 0 < p 1 fun i ↦ x (j + i))
    (hψ1 : ∀ j, log 2 + -log (p 1 fun i ↦ x (j + i)) ≤ c + ψ j)
    (hgood : ∀ j, good j → ∃ l, 0 < l ∧ l ≤ L ∧ 0 < (p l fun i ↦ x (j + i)) ∧
      log (l * (l + 1)) + -log (p l fun i ↦ x (j + i)) ≤ c * l) (n j : ℕ) :
    -log (blockMixture p n fun i ↦ x (j + i)) ≤
      c * n + ∑ i ∈ Finset.range n, if ¬ good (j + i) ∨ n ≤ i + L then ψ (j + i) else 0 := by
  induction n using Nat.strong_induction_on generalizing j with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [blockMixture]
    -- a first block of length `l`, the rest being bounded by the induction hypothesis
    have hstep : ∀ l, 0 < l → l ≤ n → ∀ C, 0 < (p l fun i ↦ x (j + i)) →
        log (l * (l + 1)) + -log (p l fun i ↦ x (j + i)) ≤ C →
        C ≤ c * l + ∑ i ∈ Finset.range l, (if ¬ good (j + i) ∨ n ≤ i + L then ψ (j + i) else 0) →
        -log (blockMixture p n fun i ↦ x (j + i)) ≤ c * n +
          ∑ i ∈ Finset.range n, if ¬ good (j + i) ∨ n ≤ i + L then ψ (j + i) else 0 := by
      intro l hl hln C hpl hC hC'
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hln
      have h2 := neg_log_blockMixture_le hp hl m h1 j hpl
      have h3 := ih m (by omega) (j + l)
      rw [Finset.sum_range_add]
      have h4 : ∑ i ∈ Finset.range m,
          (if ¬ good (j + l + i) ∨ m ≤ i + L then ψ (j + l + i) else 0) =
          ∑ i ∈ Finset.range m,
            if ¬ good (j + (l + i)) ∨ l + m ≤ l + i + L then ψ (j + (l + i)) else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have : (m ≤ i + L) ↔ (l + m ≤ l + i + L) := by omega
        rw [add_assoc j l i]
        simp only [this]
      rw [h4] at h3
      push_cast
      linarith
    have hsingle : (¬ good j ∨ n ≤ L) → -log (blockMixture p n fun i ↦ x (j + i)) ≤ c * n +
        ∑ i ∈ Finset.range n, if ¬ good (j + i) ∨ n ≤ i + L then ψ (j + i) else 0 := by
      intro h
      refine hstep 1 one_pos hn (c + ψ j) (h1 j) ?_ ?_
      · have := hψ1 j
        norm_num at this ⊢
        exact this
      · have h' : ¬ good (j + 0) ∨ n ≤ 0 + L := by simpa using h
        rw [Finset.sum_range_one, ite_eq_left h']
        simp
    by_cases hg : good j
    · obtain ⟨l, hl, hlL, hpl, hc⟩ := hgood j hg
      by_cases hln : l ≤ n
      · refine hstep l hl hln _ hpl hc (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ ?_))
        split_ifs
        · exact hψ _
        · exact le_rfl
      · exact hsingle (Or.inr (by omega))
    · exact hsingle (Or.inl hg)

/-- `-log` of the mixture is at most the cost of `r` blocks of length `1`, `k` blocks of length `N`,
and `e` blocks of length `1`. -/
theorem neg_log_blockMixture_le_periodic (hp : ∀ n x, 0 ≤ p n x) {x : ℕ → ℝ} {N : ℕ} (hN : 0 < N)
    (h1 : ∀ j, 0 < p 1 fun i ↦ x (j + i)) (hpN : ∀ j, 0 < p N fun i ↦ x (j + i)) (r k e : ℕ) :
    -log (blockMixture p (r + (k * N + e)) x) ≤
      (∑ i ∈ Finset.range r, (log 2 + -log (p 1 fun a ↦ x (i + a)))) +
      ((∑ i ∈ Finset.range k, (log (N * (N + 1)) + -log (p N fun a ↦ x (r + i * N + a)))) +
        ∑ i ∈ Finset.range e, (log 2 + -log (p 1 fun a ↦ x (r + k * N + i + a)))) := by
  have hs : ∀ e m j, -log (blockMixture p (e + m) fun i ↦ x (j + i)) ≤
      (∑ i ∈ Finset.range e, (log 2 + -log (p 1 fun a ↦ x (j + i + a)))) +
        -log (blockMixture p m fun i ↦ x (j + e + i)) := by
    intro e m j
    induction e generalizing j with
    | zero => simp
    | succ e ih =>
      have h2 := neg_log_blockMixture_le hp one_pos (e + m) h1 j (h1 j)
      have h3 := ih (j + 1)
      rw [Finset.sum_range_succ', show e + 1 + m = 1 + (e + m) by omega,
        show j + (e + 1) = j + 1 + e by omega]
      have h4 : ∑ i ∈ Finset.range e, (log 2 + -log (p 1 fun a ↦ x (j + (i + 1) + a))) =
          ∑ i ∈ Finset.range e, (log 2 + -log (p 1 fun a ↦ x (j + 1 + i + a))) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [show j + (i + 1) = j + 1 + i by omega]
      have h5 : log (((1 : ℕ) : ℝ) * ((1 : ℕ) + 1)) = log 2 := by norm_num
      rw [h5] at h2
      rw [h4]
      simp only [add_zero]
      linarith
  have hk : ∀ k m j, -log (blockMixture p (k * N + m) fun i ↦ x (j + i)) ≤
      (∑ i ∈ Finset.range k, (log (N * (N + 1)) + -log (p N fun a ↦ x (j + i * N + a)))) +
        -log (blockMixture p m fun i ↦ x (j + k * N + i)) := by
    intro k m j
    induction k generalizing j with
    | zero => simp
    | succ k ih =>
      have h2 := neg_log_blockMixture_le hp hN (k * N + m) h1 j (hpN j)
      have h3 := ih (j + N)
      rw [Finset.sum_range_succ', show (k + 1) * N + m = N + (k * N + m) by ring,
        show j + (k + 1) * N = j + N + k * N by ring]
      have h4 : ∑ i ∈ Finset.range k,
          (log (N * (N + 1)) + -log (p N fun a ↦ x (j + (i + 1) * N + a))) =
          ∑ i ∈ Finset.range k,
            (log (N * (N + 1)) + -log (p N fun a ↦ x (j + N + i * N + a))) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [show j + (i + 1) * N = j + N + i * N by ring]
      rw [h4]
      simp only [zero_mul, add_zero]
      linarith
  have a1 := hs r (k * N + e) 0
  have a2 := hk k e r
  have a3 := hs e 0 (r + k * N)
  simp only [zero_add, add_zero, blockMixture, log_one, neg_zero] at a1 a2 a3
  linarith

end InformationTheory
